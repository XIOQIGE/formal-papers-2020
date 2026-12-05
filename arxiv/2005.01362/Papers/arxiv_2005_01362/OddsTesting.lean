module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. van Waaij, B. J. K. Kleijn, "Uncertainty
   quantification in the stochastic block model with an unknown number of classes",
   arXiv:2005.01362 (arXiv:2005.01362v1), https://arxiv.org/abs/2005.01362. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2005_01362.ClassSelection
public import Papers.arxiv_2005_01362.CredibleTesting

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Order.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Order.Partition.Finpartition

/-!
# Consistent Bayesian Hypothesis Testing for the Number of Communities

This module formalizes Section 6.1 of van Waaij and Kleijn (`arXiv:2005.01362v1`) under standard
Lean axioms, establishing finite-sample Type I error, Type II error, and frequentist test power
bounds—together with Erdős–Rényi null specializations and asymptotic testing consistency—for
posterior-odds testing of $H_0 : \theta_0 \in \Theta_{n,\ell_0}$ against
$H_1 : \theta_0 \in \Theta_n \setminus \Theta_{n,\ell_0}$ across the dense, Chernoff–Hellinger,
and Kesten–Stigum sparsity regimes.

## Main declarations

- `Papers.arxiv_2005_01362.sbmLevelOdds`,
  `Papers.arxiv_2005_01362.sbmLevelOdds_eq_posteriorOdds_compl`, and
  `Papers.arxiv_2005_01362.sbmLevelOdds_pos`.
- `Papers.arxiv_2005_01362.prob_sbmLevelOdds_gt_le`,
  `Papers.arxiv_2005_01362.prob_sbmLevelOdds_lt_le`,
  `Papers.arxiv_2005_01362.prob_inv_sbmLevelOdds_gt_le`, and
  `Papers.arxiv_2005_01362.prob_sbmLevelOdds_gt_ge`.
- `Papers.arxiv_2005_01362.prob_sbmLevelOdds_gt_dense_le`,
  `Papers.arxiv_2005_01362.prob_sbmLevelOdds_gt_ch_le`, and
  `Papers.arxiv_2005_01362.prob_sbmLevelOdds_gt_ks_le` (plus Type II error and power bounds).
- `Papers.arxiv_2005_01362.prob_erdosRenyi_sbmLevelOdds_gt_dense_le`,
  `Papers.arxiv_2005_01362.tendsto_erdosRenyi_typeI_dense`, and
  `Papers.arxiv_2005_01362.tendsto_sbmLevelOdds_typeII_and_power_dense` (and CH/KS analogues).

## Source correspondence

- `hierarchicalprior.tex`: Section 6 (line 1203) and Section 6.1 (Examples 6.2–6.4,
  lines 1260–1306).
-/

public section

namespace Papers.arxiv_2005_01362

open Finset Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped Topology

/-! ### 1. Level-testing posterior odds -/

section LevelOdds

/-- Posterior odds $F_n(G) = \Pi_n(\Theta_n \setminus \Theta_{n,\ell_0} \mid G) /
\Pi_n(\Theta_{n,\ell_0} \mid G)$ for testing $H_0 : \theta_0 \in \Theta_{n,\ell_0}$ against
$H_1 : \theta_0 \in \Theta_n \setminus \Theta_{n,\ell_0}$ in the stochastic block model. -/
noncomputable def sbmLevelOdds (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ))
    (π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ) (p q : unitInterval) (ℓ₀ : ℕ)
    (G : SimpleGraph (Fin n)) : ℝ :=
  posteriorOdds π (sbmLikelihood p q) (thetaAtLevel n M ℓ₀ : Set _)
    ((thetaTotal n M \ thetaAtLevel n M ℓ₀ : Finset _) : Set _) G

/-- Definitional unfolding of `sbmLevelOdds`. -/
theorem sbmLevelOdds_def (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ))
    (π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ) (p q : unitInterval) (ℓ₀ : ℕ)
    (G : SimpleGraph (Fin n)) :
    sbmLevelOdds n M π p q ℓ₀ G = posteriorOdds π (sbmLikelihood p q) (thetaAtLevel n M ℓ₀ : Set _)
      ((thetaTotal n M \ thetaAtLevel n M ℓ₀ : Finset _) : Set _) G := by rfl

/-- Ratio representation of `sbmLevelOdds` in terms of `sbmPosterior`. -/
theorem sbmLevelOdds_eq_div_sbmPosterior (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ))
    (π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ) (p q : unitInterval) (ℓ₀ : ℕ)
    (G : SimpleGraph (Fin n)) :
    sbmLevelOdds n M π p q ℓ₀ G =
      sbmPosterior π p q ((thetaTotal n M \ thetaAtLevel n M ℓ₀ : Finset _) : Set _) G /
        sbmPosterior π p q (thetaAtLevel n M ℓ₀ : Set _) G := by
  rw [sbmLevelOdds_def, posteriorOdds_def, ← sbmPosterior_def, ← sbmPosterior_def]

variable {n ℓ₀ : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
  {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ} {p q : unitInterval}

/-- Under a positive prior on `thetaTotal n M`, `sbmLevelOdds` coincides with `posteriorOdds`
against the full set complement `(thetaAtLevel n M ℓ₀ : Set _)ᶜ`. -/
theorem sbmLevelOdds_eq_posteriorOdds_compl (hπ : IsPositivePriorOn (thetaTotal n M) π)
    (p q : unitInterval) (ℓ₀ : ℕ) (G : SimpleGraph (Fin n)) :
    sbmLevelOdds n M π p q ℓ₀ G = posteriorOdds π (sbmLikelihood p q)
      (thetaAtLevel n M ℓ₀ : Set _) (thetaAtLevel n M ℓ₀ : Set _)ᶜ G := by
  rw [sbmLevelOdds_eq_div_sbmPosterior, posteriorOdds_def, ← sbmPosterior_def, ← sbmPosterior_def,
    sbmPosterior_compl_thetaAtLevel_eq hπ]

private lemma sbmPosterior_level_and_sdiff_pos (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    (hπ : IsPositivePriorOn (thetaTotal n M) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ activeLevels n M)
    (hex_alt : ∃ ℓ ∈ activeLevels n M, ℓ ≠ ℓ₀) (G : SimpleGraph (Fin n)) :
    0 < sbmPosterior π p q (thetaAtLevel n M ℓ₀ : Set _) G ∧
      0 < sbmPosterior π p q ((thetaTotal n M \ thetaAtLevel n M ℓ₀ : Finset _) : Set _) G := by
  obtain ⟨P₀, hP₀⟩ := nonempty_thetaAtLevel hM h₀
  obtain ⟨ℓ, hℓ, hne⟩ := hex_alt
  obtain ⟨P₁, hP₁⟩ := nonempty_thetaAtLevel hM hℓ
  have hP₁Θ := thetaAtLevel_subset_thetaTotal hℓ hP₁
  exact ⟨sbmPosterior_pos hπ hp0 hp1 hq0 hq1 ⟨P₀, hP₀, thetaAtLevel_subset_thetaTotal h₀ hP₀⟩ G,
    sbmPosterior_pos hπ hp0 hp1 hq0 hq1 ⟨P₁, Finset.mem_coe.mpr
      (Finset.mem_sdiff.mpr ⟨hP₁Θ, Finset.disjoint_left.mp (disjoint_thetaAtLevel hM hne) hP₁⟩),
      hP₁Θ⟩ G⟩

/-- Strict positivity of `sbmLevelOdds` for every graph `G` when `π` is a positive prior on
`thetaTotal n M`, `p, q ∈ (0, 1)`, `ℓ₀` is active, and at least one alternative level is active. -/
theorem sbmLevelOdds_pos (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    (hπ : IsPositivePriorOn (thetaTotal n M) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ activeLevels n M)
    (hex_alt : ∃ ℓ ∈ activeLevels n M, ℓ ≠ ℓ₀) (G : SimpleGraph (Fin n)) :
    0 < sbmLevelOdds n M π p q ℓ₀ G := by
  obtain ⟨hA, hB⟩ := sbmPosterior_level_and_sdiff_pos hM hπ hp0 hp1 hq0 hq1 h₀ hex_alt G
  rw [sbmLevelOdds_eq_div_sbmPosterior]; exact div_pos hB hA

end LevelOdds

/-! ### 2. General SBM level-testing error and power bounds -/

section GeneralLevelTesting

variable {n ℓ₀ : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
  {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
  {P₀ : Finpartition (Finset.univ : Finset (Fin n))} {p q : unitInterval}

private lemma integral_ge_one_sub_of_add_eq_one (P : Measure (SimpleGraph (Fin n)))
    [IsProbabilityMeasure P] {f g : SimpleGraph (Fin n) → ℝ} (hfg : ∀ G, f G + g G = 1) {a : ℝ}
    (hg : ∫ G, g G ∂P ≤ a) : 1 - a ≤ ∫ G, f G ∂P := by
  have hsum := (integral_add (μ := P) (f := f) (g := g)
    Integrable.of_finite Integrable.of_finite).symm
  simp_rw [hfg, integral_const, probReal_univ, smul_eq_mul, mul_one] at hsum
  linarith

/-- Non-strict SBM Type I error bound when expected complement posterior mass is at most `a`. -/
theorem prob_sbmLevelOdds_ge_le (hπ : IsPositivePriorOn (thetaTotal n M) π)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) {a r : ℝ}
    (hr : 0 < r)
    (hcompl : ∫ G, sbmPosterior π p q (thetaAtLevel n M ℓ₀ : Set _)ᶜ G ∂(sbmMeasure p q P₀) ≤ a) :
    (sbmMeasure p q P₀).real {G | r ≤ sbmLevelOdds n M π p q ℓ₀ G} ≤ 2 * a * (1 + 1 / r) := by
  have hdisj := Finset.disjoint_coe.mpr
    (Finset.disjoint_sdiff (s := thetaAtLevel n M ℓ₀) (t := thetaTotal n M))
  have hA : 1 - a ≤ ∫ G, sbmPosterior π p q (thetaAtLevel n M ℓ₀ : Set _) G ∂(sbmMeasure p q P₀) :=
    integral_ge_one_sub_of_add_eq_one (sbmMeasure p q P₀) (fun G ↦ by
      rw [sbmPosterior_compl_eq_sdiff_thetaTotal hπ p q]
      exact sbmPosterior_add_sdiff_thetaTotal_eq_one hπ hp0 hp1 hq0 hq1 _ G) hcompl
  simp_rw [sbmPosterior_def] at hA
  simpa only [sbmLevelOdds_def] using prob_posteriorOdds_ge_le (sbmMeasure p q P₀) hπ.nonneg
    (sbmLikelihood_nonneg p q) hdisj hr hA

/-- Strict SBM Type I error bound: under the hypotheses of `prob_sbmLevelOdds_ge_le`,
`(sbmMeasure p q P₀).real {G | r < sbmLevelOdds n M π p q ℓ₀ G} ≤ 2 * a * (1 + 1 / r)`. -/
theorem prob_sbmLevelOdds_gt_le (hπ : IsPositivePriorOn (thetaTotal n M) π)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) {a r : ℝ}
    (hr : 0 < r)
    (hcompl : ∫ G, sbmPosterior π p q (thetaAtLevel n M ℓ₀ : Set _)ᶜ G ∂(sbmMeasure p q P₀) ≤ a) :
    (sbmMeasure p q P₀).real {G | r < sbmLevelOdds n M π p q ℓ₀ G} ≤ 2 * a * (1 + 1 / r) :=
  (measureReal_mono fun G hG ↦ le_of_lt (show r < sbmLevelOdds n M π p q ℓ₀ G from hG)).trans
    (prob_sbmLevelOdds_ge_le hπ hp0 hp1 hq0 hq1 hr hcompl)

/-- Non-strict SBM Type II error bound when expected posterior mass on `thetaAtLevel n M ℓ₀` is at
most `ε`. -/
theorem prob_sbmLevelOdds_le_le (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    (hπ : IsPositivePriorOn (thetaTotal n M) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ activeLevels n M)
    (hex_alt : ∃ ℓ ∈ activeLevels n M, ℓ ≠ ℓ₀) {ε r : ℝ} (hr : 0 < r)
    (hlevel : ∫ G, sbmPosterior π p q (thetaAtLevel n M ℓ₀ : Set _) G ∂(sbmMeasure p q P₀) ≤ ε) :
    (sbmMeasure p q P₀).real {G | sbmLevelOdds n M π p q ℓ₀ G ≤ r} ≤ 2 * (1 + r) * ε := by
  have hpos := fun G ↦ sbmPosterior_level_and_sdiff_pos hM hπ hp0 hp1 hq0 hq1 h₀ hex_alt G
  have hA_pos : ∀ G, 0 < posteriorMass π (sbmLikelihood p q) (thetaAtLevel n M ℓ₀ : Set _) G :=
    fun G ↦ sbmPosterior_def π p q _ G ▸ (hpos G).1
  have hB_pos : ∀ G, 0 < posteriorMass π (sbmLikelihood p q)
      ((thetaTotal n M \ thetaAtLevel n M ℓ₀ : Finset _) : Set _) G :=
    fun G ↦ sbmPosterior_def π p q _ G ▸ (hpos G).2
  have hB : 1 - ε ≤ ∫ G, sbmPosterior π p q
      ((thetaTotal n M \ thetaAtLevel n M ℓ₀ : Finset _) : Set _) G ∂(sbmMeasure p q P₀) :=
    integral_ge_one_sub_of_add_eq_one (sbmMeasure p q P₀) (fun G ↦ by
      rw [Finset.coe_sdiff, add_comm]
      exact sbmPosterior_add_sdiff_thetaTotal_eq_one hπ hp0 hp1 hq0 hq1 _ G) hlevel
  simp_rw [sbmPosterior_def] at hlevel hB
  simpa only [sbmLevelOdds_def] using (prob_posteriorOdds_le_le_of_both (sbmMeasure p q P₀)
    hπ.nonneg (sbmLikelihood_nonneg p q) hA_pos hB_pos hr hB hlevel).trans_eq (by ring)

/-- Strict SBM Type II error bound: under the hypotheses of `prob_sbmLevelOdds_le_le`,
`(sbmMeasure p q P₀).real {G | sbmLevelOdds n M π p q ℓ₀ G < r} ≤ 2 * (1 + r) * ε`. -/
theorem prob_sbmLevelOdds_lt_le (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    (hπ : IsPositivePriorOn (thetaTotal n M) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ activeLevels n M)
    (hex_alt : ∃ ℓ ∈ activeLevels n M, ℓ ≠ ℓ₀) {ε r : ℝ} (hr : 0 < r)
    (hlevel : ∫ G, sbmPosterior π p q (thetaAtLevel n M ℓ₀ : Set _) G ∂(sbmMeasure p q P₀) ≤ ε) :
    (sbmMeasure p q P₀).real {G | sbmLevelOdds n M π p q ℓ₀ G < r} ≤ 2 * (1 + r) * ε :=
  (measureReal_mono fun G hG ↦ le_of_lt (show sbmLevelOdds n M π p q ℓ₀ G < r from hG)).trans
    (prob_sbmLevelOdds_le_le hM hπ hp0 hp1 hq0 hq1 h₀ hex_alt hr hlevel)

/-- Reciprocal-odds SBM Type II error bound: under the hypotheses of `prob_sbmLevelOdds_lt_le`,
`(sbmMeasure p q P₀).real {G | r⁻¹ < (sbmLevelOdds n M π p q ℓ₀ G)⁻¹} ≤ 2 * (1 + r) * ε`. -/
theorem prob_inv_sbmLevelOdds_gt_le (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    (hπ : IsPositivePriorOn (thetaTotal n M) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ activeLevels n M)
    (hex_alt : ∃ ℓ ∈ activeLevels n M, ℓ ≠ ℓ₀) {ε r : ℝ} (hr : 0 < r)
    (hlevel : ∫ G, sbmPosterior π p q (thetaAtLevel n M ℓ₀ : Set _) G ∂(sbmMeasure p q P₀) ≤ ε) :
    (sbmMeasure p q P₀).real {G | r⁻¹ < (sbmLevelOdds n M π p q ℓ₀ G)⁻¹} ≤ 2 * (1 + r) * ε := by
  have hset : {G | r⁻¹ < (sbmLevelOdds n M π p q ℓ₀ G)⁻¹} =
      {G | sbmLevelOdds n M π p q ℓ₀ G < r} := by
    ext G; exact inv_lt_inv₀ hr (sbmLevelOdds_pos hM hπ hp0 hp1 hq0 hq1 h₀ hex_alt G)
  rw [hset]; exact prob_sbmLevelOdds_lt_le hM hπ hp0 hp1 hq0 hq1 h₀ hex_alt hr hlevel

/-- General SBM test power lower bound: under the hypotheses of `prob_sbmLevelOdds_le_le`,
`1 - 2 * (1 + r) * ε ≤ (sbmMeasure p q P₀).real {G | r < sbmLevelOdds n M π p q ℓ₀ G}`. -/
theorem prob_sbmLevelOdds_gt_ge (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    (hπ : IsPositivePriorOn (thetaTotal n M) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ activeLevels n M)
    (hex_alt : ∃ ℓ ∈ activeLevels n M, ℓ ≠ ℓ₀) {ε r : ℝ} (hr : 0 < r)
    (hlevel : ∫ G, sbmPosterior π p q (thetaAtLevel n M ℓ₀ : Set _) G ∂(sbmMeasure p q P₀) ≤ ε) :
    1 - 2 * (1 + r) * ε ≤ (sbmMeasure p q P₀).real {G | r < sbmLevelOdds n M π p q ℓ₀ G} := by
  let S : Set (SimpleGraph (Fin n)) := {G | r < sbmLevelOdds n M π p q ℓ₀ G}
  have hSc : Sᶜ = {G | sbmLevelOdds n M π p q ℓ₀ G ≤ r} := by ext G; simp [S]
  have hle := prob_sbmLevelOdds_le_le hM hπ hp0 hp1 hq0 hq1 h₀ hex_alt hr hlevel
  rw [← hSc, probReal_compl_eq_one_sub (Set.toFinite S).measurableSet] at hle
  linarith

private lemma balanced_alt_bound {L : ℕ} (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaTotal n (balancedClassSizes n L) \ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    {ε r : ℝ} (hr : 0 < r)
    (hε : ∀ ℓ₁ ∈ Finset.Icc 1 L, ℓ₀ ≠ ℓ₁ → P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₁ →
      ∫ G, sbmPosterior π p q (thetaAtLevel n (balancedClassSizes n L) ℓ₀ : Set _) G
        ∂(sbmMeasure p q P₀) ≤ ε) :
    (sbmMeasure p q P₀).real {G | sbmLevelOdds n (balancedClassSizes n L) π p q ℓ₀ G < r} ≤
        2 * (1 + r) * ε ∧
      (sbmMeasure p q P₀).real
          {G | r⁻¹ < (sbmLevelOdds n (balancedClassSizes n L) π p q ℓ₀ G)⁻¹} ≤ 2 * (1 + r) * ε ∧
      1 - 2 * (1 + r) * ε ≤
        (sbmMeasure p q P₀).real {G | r < sbmLevelOdds n (balancedClassSizes n L) π p q ℓ₀ G} := by
  have hact := activeLevels_balancedClassSizes_eq (by omega) hLn
  obtain ⟨hP_tot, hP_not⟩ := Finset.mem_sdiff.mp hP₀
  obtain ⟨ℓ₁, hℓ₁_act, hP₁⟩ := mem_thetaTotal_iff.mp hP_tot
  have hne : ℓ₀ ≠ ℓ₁ := fun hEq ↦ hP_not (hEq ▸ hP₁)
  have h₀_act : ℓ₀ ∈ activeLevels n (balancedClassSizes n L) := hact ▸ h₀
  have hex : ∃ ℓ ∈ activeLevels n (balancedClassSizes n L), ℓ ≠ ℓ₀ := ⟨ℓ₁, hℓ₁_act, hne.symm⟩
  have hM : ∀ ℓ, ∀ m ∈ balancedClassSizes n L ℓ, IsClassSizeVector n ℓ m :=
    fun _ _ hm ↦ isClassSizeVector_of_mem_balancedClassSizes hm
  have hlvl := hε ℓ₁ (hact ▸ hℓ₁_act) hne hP₁
  exact ⟨prob_sbmLevelOdds_lt_le hM hπ.isPositivePriorOn hp0 hp1 hq0 hq1 h₀_act hex hr hlvl,
    prob_inv_sbmLevelOdds_gt_le hM hπ.isPositivePriorOn hp0 hp1 hq0 hq1 h₀_act hex hr hlvl,
    prob_sbmLevelOdds_gt_ge hM hπ.isPositivePriorOn hp0 hp1 hq0 hq1 h₀_act hex hr hlvl⟩

end GeneralLevelTesting

/-! ### 3. Dense, Chernoff–Hellinger, and Kesten–Stigum level tests -/

section RegimeTests

variable {n L ℓ₀ : ℕ} {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
  {P₀ : Finpartition (Finset.univ : Finset (Fin n))} {p q : unitInterval}

/-- Dense-regime Type I error bound for `sbmLevelOdds` under $H_0 : P_0 \in \Theta_{n,\ell_0}$. -/
theorem prob_sbmLevelOdds_gt_dense_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀) {b r : ℝ}
    (hb : b = -Real.log (bernoulliHellingerAffinity p q))
    (hcond : 12 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (n : ℝ) * b) (hr : 0 < r) :
    (sbmMeasure p q P₀).real {G | r < sbmLevelOdds n (balancedClassSizes n L) π p q ℓ₀ G} ≤
      2 * (L : ℝ) * (1 + 1 / r) * Real.exp (-b * (n : ℝ) ^ 2 / (12 * (L : ℝ) ^ 2)) :=
  (prob_sbmLevelOdds_gt_le hπ.isPositivePriorOn hp0 hp1 hq0 hq1 hr
    (integral_sbmPosterior_compl_dense_le hL hLn hπ h₀ hP₀
      (bernoulliHellingerAffinity_pos hp0 hq0) hb hcond)).trans_eq (by ring)

/-- Dense-regime Type I error bound at the unit posterior-odds threshold `r = 1`. -/
theorem prob_sbmLevelOdds_gt_one_dense_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀) {b : ℝ}
    (hb : b = -Real.log (bernoulliHellingerAffinity p q))
    (hcond : 12 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (n : ℝ) * b) :
    (sbmMeasure p q P₀).real {G | 1 < sbmLevelOdds n (balancedClassSizes n L) π p q ℓ₀ G} ≤
      4 * (L : ℝ) * Real.exp (-b * (n : ℝ) ^ 2 / (12 * (L : ℝ) ^ 2)) :=
  (prob_sbmLevelOdds_gt_dense_le hL hLn hπ hp0 hp1 hq0 hq1 h₀ hP₀ hb hcond zero_lt_one).trans_eq
    (by ring)

/-- Dense-regime Type II error bound under $H_1 : P_0 \in \Theta_n \setminus \Theta_{n,\ell_0}$. -/
theorem prob_sbmLevelOdds_lt_dense_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaTotal n (balancedClassSizes n L) \ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    {b r : ℝ} (hb : b = -Real.log (bernoulliHellingerAffinity p q))
    (hcond : 12 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (n : ℝ) * b) (hr : 0 < r) :
    (sbmMeasure p q P₀).real {G | sbmLevelOdds n (balancedClassSizes n L) π p q ℓ₀ G < r} ≤
      2 * (1 + r) * Real.exp (-b * (n : ℝ) ^ 2 / (12 * (L : ℝ) ^ 2)) :=
  (balanced_alt_bound hL hLn hπ hp0 hp1 hq0 hq1 h₀ hP₀ hr fun _ hℓ₁ hne hP₁ ↦
    integral_sbmPosterior_thetaAtLevel_dense_le hL hLn hπ hℓ₁ h₀ hne hP₁
      (bernoulliHellingerAffinity_pos hp0 hq0) hb hcond).1

/-- Dense-regime Type II error bound at the unit posterior-odds threshold `r = 1`. -/
theorem prob_sbmLevelOdds_lt_one_dense_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaTotal n (balancedClassSizes n L) \ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    {b : ℝ} (hb : b = -Real.log (bernoulliHellingerAffinity p q))
    (hcond : 12 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (n : ℝ) * b) :
    (sbmMeasure p q P₀).real {G | sbmLevelOdds n (balancedClassSizes n L) π p q ℓ₀ G < 1} ≤
      4 * Real.exp (-b * (n : ℝ) ^ 2 / (12 * (L : ℝ) ^ 2)) :=
  (prob_sbmLevelOdds_lt_dense_le hL hLn hπ hp0 hp1 hq0 hq1 h₀ hP₀ hb hcond zero_lt_one).trans_eq
    (by ring)

/-- Dense-regime test power bound under $H_1 : P_0 \in \Theta_n \setminus \Theta_{n,\ell_0}$. -/
theorem prob_sbmLevelOdds_gt_dense_ge (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaTotal n (balancedClassSizes n L) \ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    {b r : ℝ} (hb : b = -Real.log (bernoulliHellingerAffinity p q))
    (hcond : 12 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (n : ℝ) * b) (hr : 0 < r) :
    1 - 2 * (1 + r) * Real.exp (-b * (n : ℝ) ^ 2 / (12 * (L : ℝ) ^ 2)) ≤
      (sbmMeasure p q P₀).real {G | r < sbmLevelOdds n (balancedClassSizes n L) π p q ℓ₀ G} :=
  (balanced_alt_bound hL hLn hπ hp0 hp1 hq0 hq1 h₀ hP₀ hr fun _ hℓ₁ hne hP₁ ↦
    integral_sbmPosterior_thetaAtLevel_dense_le hL hLn hπ hℓ₁ h₀ hne hP₁
      (bernoulliHellingerAffinity_pos hp0 hq0) hb hcond).2.2

/-- Dense-regime test power lower bound at the unit posterior-odds threshold `r = 1`. -/
theorem prob_sbmLevelOdds_gt_one_dense_ge (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaTotal n (balancedClassSizes n L) \ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    {b : ℝ} (hb : b = -Real.log (bernoulliHellingerAffinity p q))
    (hcond : 12 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (n : ℝ) * b) :
    1 - 4 * Real.exp (-b * (n : ℝ) ^ 2 / (12 * (L : ℝ) ^ 2)) ≤
      (sbmMeasure p q P₀).real {G | 1 < sbmLevelOdds n (balancedClassSizes n L) π p q ℓ₀ G} :=
  (show 1 - 4 * Real.exp (-b * (n : ℝ) ^ 2 / (12 * (L : ℝ) ^ 2)) =
    1 - 2 * (1 + (1 : ℝ)) * Real.exp (-b * (n : ℝ) ^ 2 / (12 * (L : ℝ) ^ 2)) by ring).trans_le
    (prob_sbmLevelOdds_gt_dense_ge hL hLn hπ hp0 hp1 hq0 hq1 h₀ hP₀ hb hcond zero_lt_one)

private lemma ch_coeff_nonneg (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n) {a : ℝ} (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) = a * Real.log (n : ℝ) / (n : ℝ)) : 0 ≤ a := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by nlinarith : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by nlinarith : 1 < n))
  exact ((mul_pos_iff_of_pos_right hlog_pos).mp
    ((div_pos_iff_of_pos_right hn_pos).mp (hp ▸ hp0))).le

/-- Chernoff–Hellinger Type I error bound under $H_0 : P_0 \in \Theta_{n,\ell_0}$. -/
theorem prob_sbmLevelOdds_gt_ch_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀) {a b r : ℝ}
    (hp : (p : ℝ) = a * Real.log (n : ℝ) / (n : ℝ))
    (hq : (q : ℝ) = b * Real.log (n : ℝ) / (n : ℝ))
    (hab : a * b * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√a - √b) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (√a - √b) ^ 2 * Real.log (n : ℝ))
    (hr : 0 < r) :
    (sbmMeasure p q P₀).real {G | r < sbmLevelOdds n (balancedClassSizes n L) π p q ℓ₀ G} ≤
      2 * (L : ℝ) * (1 + 1 / r) *
        Real.exp (-(√a - √b) ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (48 * (L : ℝ) ^ 2)) :=
  (prob_sbmLevelOdds_gt_le hπ.isPositivePriorOn hp0 hp1 hq0 hq1 hr
    (integral_sbmPosterior_compl_ch_le hL hLn hπ h₀ hP₀ (ch_coeff_nonneg hL hLn hp0 hp)
      (ch_coeff_nonneg hL hLn hq0 hq) hp hq hab hcond)).trans_eq (by ring)

/-- Chernoff–Hellinger Type II error under $H_1 : P_0 \in \Theta_n \setminus \Theta_{n,\ell_0}$. -/
theorem prob_sbmLevelOdds_lt_ch_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaTotal n (balancedClassSizes n L) \ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    {a b r : ℝ} (hp : (p : ℝ) = a * Real.log (n : ℝ) / (n : ℝ))
    (hq : (q : ℝ) = b * Real.log (n : ℝ) / (n : ℝ))
    (hab : a * b * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√a - √b) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (√a - √b) ^ 2 * Real.log (n : ℝ))
    (hr : 0 < r) :
    (sbmMeasure p q P₀).real {G | sbmLevelOdds n (balancedClassSizes n L) π p q ℓ₀ G < r} ≤
      2 * (1 + r) *
        Real.exp (-(√a - √b) ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (48 * (L : ℝ) ^ 2)) :=
  (balanced_alt_bound hL hLn hπ hp0 hp1 hq0 hq1 h₀ hP₀ hr fun _ hℓ₁ hne hP₁ ↦
    integral_sbmPosterior_thetaAtLevel_ch_le hL hLn hπ hℓ₁ h₀ hne hP₁
      (ch_coeff_nonneg hL hLn hp0 hp) (ch_coeff_nonneg hL hLn hq0 hq) hp hq hab hcond).1

/-- Chernoff–Hellinger reciprocal-odds Type II error bound under
$H_1 : P_0 \in \Theta_n \setminus \Theta_{n,\ell_0}$. -/
theorem prob_inv_sbmLevelOdds_gt_ch_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaTotal n (balancedClassSizes n L) \ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    {a b r : ℝ} (hp : (p : ℝ) = a * Real.log (n : ℝ) / (n : ℝ))
    (hq : (q : ℝ) = b * Real.log (n : ℝ) / (n : ℝ))
    (hab : a * b * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√a - √b) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (√a - √b) ^ 2 * Real.log (n : ℝ))
    (hr : 0 < r) :
    (sbmMeasure p q P₀).real
        {G | r⁻¹ < (sbmLevelOdds n (balancedClassSizes n L) π p q ℓ₀ G)⁻¹} ≤
      2 * (1 + r) *
        Real.exp (-(√a - √b) ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (48 * (L : ℝ) ^ 2)) :=
  (balanced_alt_bound hL hLn hπ hp0 hp1 hq0 hq1 h₀ hP₀ hr fun _ hℓ₁ hne hP₁ ↦
    integral_sbmPosterior_thetaAtLevel_ch_le hL hLn hπ hℓ₁ h₀ hne hP₁
      (ch_coeff_nonneg hL hLn hp0 hp) (ch_coeff_nonneg hL hLn hq0 hq) hp hq hab hcond).2.1

/-- Chernoff–Hellinger power bound under $H_1 : P_0 \in \Theta_n \setminus \Theta_{n,\ell_0}$. -/
theorem prob_sbmLevelOdds_gt_ch_ge (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaTotal n (balancedClassSizes n L) \ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    {a b r : ℝ} (hp : (p : ℝ) = a * Real.log (n : ℝ) / (n : ℝ))
    (hq : (q : ℝ) = b * Real.log (n : ℝ) / (n : ℝ))
    (hab : a * b * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√a - √b) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (√a - √b) ^ 2 * Real.log (n : ℝ))
    (hr : 0 < r) :
    1 - 2 * (1 + r) *
        Real.exp (-(√a - √b) ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (48 * (L : ℝ) ^ 2)) ≤
      (sbmMeasure p q P₀).real {G | r < sbmLevelOdds n (balancedClassSizes n L) π p q ℓ₀ G} :=
  (balanced_alt_bound hL hLn hπ hp0 hp1 hq0 hq1 h₀ hP₀ hr fun _ hℓ₁ hne hP₁ ↦
    integral_sbmPosterior_thetaAtLevel_ch_le hL hLn hπ hℓ₁ h₀ hne hP₁
      (ch_coeff_nonneg hL hLn hp0 hp) (ch_coeff_nonneg hL hLn hq0 hq) hp hq hab hcond).2.2

private lemma ks_coeff_nonneg (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n) {c : ℝ} (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) = c / (n : ℝ)) : 0 ≤ c := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by nlinarith : 0 < n)
  exact ((div_pos_iff_of_pos_right hn_pos).mp (hp ▸ hp0)).le

/-- Kesten–Stigum Type I error bound under $H_0 : P_0 \in \Theta_{n,\ell_0}$. -/
theorem prob_sbmLevelOdds_gt_ks_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀) {c d r : ℝ}
    (hp : (p : ℝ) = c / (n : ℝ)) (hq : (q : ℝ) = d / (n : ℝ))
    (hcd : c * d / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√c - √d) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (√c - √d) ^ 2) (hr : 0 < r) :
    (sbmMeasure p q P₀).real {G | r < sbmLevelOdds n (balancedClassSizes n L) π p q ℓ₀ G} ≤
      2 * (L : ℝ) * (1 + 1 / r) * Real.exp (-(√c - √d) ^ 2 * (n : ℝ) / (48 * (L : ℝ) ^ 2)) :=
  (prob_sbmLevelOdds_gt_le hπ.isPositivePriorOn hp0 hp1 hq0 hq1 hr
    (integral_sbmPosterior_compl_ks_le hL hLn hπ h₀ hP₀ (ks_coeff_nonneg hL hLn hp0 hp)
      (ks_coeff_nonneg hL hLn hq0 hq) hp hq hcd hcond)).trans_eq (by ring)

/-- Kesten–Stigum Type II error bound under $H_1 : P_0 \in \Theta_n \setminus \Theta_{n,\ell_0}$. -/
theorem prob_sbmLevelOdds_lt_ks_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaTotal n (balancedClassSizes n L) \ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    {c d r : ℝ} (hp : (p : ℝ) = c / (n : ℝ)) (hq : (q : ℝ) = d / (n : ℝ))
    (hcd : c * d / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√c - √d) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (√c - √d) ^ 2) (hr : 0 < r) :
    (sbmMeasure p q P₀).real {G | sbmLevelOdds n (balancedClassSizes n L) π p q ℓ₀ G < r} ≤
      2 * (1 + r) * Real.exp (-(√c - √d) ^ 2 * (n : ℝ) / (48 * (L : ℝ) ^ 2)) :=
  (balanced_alt_bound hL hLn hπ hp0 hp1 hq0 hq1 h₀ hP₀ hr fun _ hℓ₁ hne hP₁ ↦
    integral_sbmPosterior_thetaAtLevel_ks_le hL hLn hπ hℓ₁ h₀ hne hP₁
      (ks_coeff_nonneg hL hLn hp0 hp) (ks_coeff_nonneg hL hLn hq0 hq) hp hq hcd hcond).1

/-- Kesten–Stigum test power bound under $H_1 : P_0 \in \Theta_n \setminus \Theta_{n,\ell_0}$. -/
theorem prob_sbmLevelOdds_gt_ks_ge (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaTotal n (balancedClassSizes n L) \ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    {c d r : ℝ} (hp : (p : ℝ) = c / (n : ℝ)) (hq : (q : ℝ) = d / (n : ℝ))
    (hcd : c * d / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√c - √d) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (√c - √d) ^ 2) (hr : 0 < r) :
    1 - 2 * (1 + r) * Real.exp (-(√c - √d) ^ 2 * (n : ℝ) / (48 * (L : ℝ) ^ 2)) ≤
      (sbmMeasure p q P₀).real {G | r < sbmLevelOdds n (balancedClassSizes n L) π p q ℓ₀ G} :=
  (balanced_alt_bound hL hLn hπ hp0 hp1 hq0 hq1 h₀ hP₀ hr fun _ hℓ₁ hne hP₁ ↦
    integral_sbmPosterior_thetaAtLevel_ks_le hL hLn hπ hℓ₁ h₀ hne hP₁
      (ks_coeff_nonneg hL hLn hp0 hp) (ks_coeff_nonneg hL hLn hq0 hq) hp hq hcd hcond).2.2

end RegimeTests

/-! ### 4. Erdős–Rényi versus SBM testing ($\ell_0 = 1$) and asymptotic consistency -/

section ErdosRenyiAndAsymptotics

/-- When `1 ∈ activeLevels n M` and `M` consists of valid class-size vectors, `thetaAtLevel n M 1`
equals `{⊤}`. -/
theorem thetaAtLevel_one_eq_singleton_top {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) (h₁ : 1 ∈ activeLevels n M) :
    thetaAtLevel n M 1 = {(⊤ : Finpartition (Finset.univ : Finset (Fin n)))} := by
  obtain ⟨P₀, hP₀⟩ := nonempty_thetaAtLevel hM h₁
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (mem_activeLevels_iff.mp h₁).1).2
  have hne : (Finset.univ : Finset (Fin n)) ≠ ⊥ := by
    rw [Finset.bot_eq_empty, ne_eq, Finset.univ_eq_empty_iff, Fin.isEmpty_iff]; omega
  have htop := (Finpartition.card_parts_eq_one_iff hne).mp (card_parts_of_mem_thetaAtLevel hM hP₀)
  exact htop ▸ thetaAtLevel_one_eq_singleton hM h₁ hP₀

/-- Every parameter `P₀ ∈ thetaAtLevel n M 1` (`1 ∈ activeLevels n M`) induces the canonical
Erdős–Rényi random graph measure `G(Fin n, p)`. -/
theorem sbmMeasure_eq_binomialRandom_of_mem_thetaAtLevel_one {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) (h₁ : 1 ∈ activeLevels n M)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} (hP₀ : P₀ ∈ thetaAtLevel n M 1)
    (p q : unitInterval) : sbmMeasure p q P₀ = G(Fin n, p) := by
  rw [thetaAtLevel_one_eq_singleton_top hM h₁, Finset.mem_singleton] at hP₀
  rw [hP₀, sbmMeasure_top_eq_binomialRandom]

private lemma top_mem_thetaAtLevel_one_balancedClassSizes {n L : ℕ} (hL : 2 ≤ L)
    (hLn : 4 * L ^ 2 ≤ n) :
    (⊤ : Finpartition (Finset.univ : Finset (Fin n))) ∈
      thetaAtLevel n (balancedClassSizes n L) 1 := by
  have h₁ := mem_activeLevels_balancedClassSizes_of_four_mul_sq_le le_rfl (by omega) hLn
  rw [thetaAtLevel_one_eq_singleton_top
    (fun _ _ hm ↦ isClassSizeVector_of_mem_balancedClassSizes hm) h₁]
  exact Finset.mem_singleton_self _

/-- Dense-regime Type I error under the Erdős–Rényi null law `G(Fin n, p)` (`ℓ₀ = 1`). -/
theorem prob_erdosRenyi_sbmLevelOdds_gt_dense_le {n L : ℕ} (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) {b r : ℝ}
    (hb : b = -Real.log (bernoulliHellingerAffinity p q))
    (hcond : 12 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (n : ℝ) * b) (hr : 0 < r) :
    (G(Fin n, p)).real {G | r < sbmLevelOdds n (balancedClassSizes n L) π p q 1 G} ≤
      2 * (L : ℝ) * (1 + 1 / r) * Real.exp (-b * (n : ℝ) ^ 2 / (12 * (L : ℝ) ^ 2)) := by
  rw [← sbmMeasure_top_eq_binomialRandom p q]
  exact prob_sbmLevelOdds_gt_dense_le hL hLn hπ hp0 hp1 hq0 hq1
    (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (top_mem_thetaAtLevel_one_balancedClassSizes hL hLn)
    hb hcond hr

/-- Chernoff–Hellinger Type I error under the Erdős–Rényi null law `G(Fin n, p)` (`ℓ₀ = 1`). -/
theorem prob_erdosRenyi_sbmLevelOdds_gt_ch_le {n L : ℕ} (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) {a b r : ℝ}
    (hp : (p : ℝ) = a * Real.log (n : ℝ) / (n : ℝ))
    (hq : (q : ℝ) = b * Real.log (n : ℝ) / (n : ℝ))
    (hab : a * b * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√a - √b) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (√a - √b) ^ 2 * Real.log (n : ℝ))
    (hr : 0 < r) :
    (G(Fin n, p)).real {G | r < sbmLevelOdds n (balancedClassSizes n L) π p q 1 G} ≤
      2 * (L : ℝ) * (1 + 1 / r) *
        Real.exp (-(√a - √b) ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (48 * (L : ℝ) ^ 2)) := by
  rw [← sbmMeasure_top_eq_binomialRandom p q]
  exact prob_sbmLevelOdds_gt_ch_le hL hLn hπ hp0 hp1 hq0 hq1
    (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (top_mem_thetaAtLevel_one_balancedClassSizes hL hLn)
    hp hq hab hcond hr

/-- Kesten–Stigum Type I error under the Erdős–Rényi null law `G(Fin n, p)` (`ℓ₀ = 1`). -/
theorem prob_erdosRenyi_sbmLevelOdds_gt_ks_le {n L : ℕ} (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) {c d r : ℝ}
    (hp : (p : ℝ) = c / (n : ℝ)) (hq : (q : ℝ) = d / (n : ℝ))
    (hcd : c * d / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√c - √d) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (√c - √d) ^ 2) (hr : 0 < r) :
    (G(Fin n, p)).real {G | r < sbmLevelOdds n (balancedClassSizes n L) π p q 1 G} ≤
      2 * (L : ℝ) * (1 + 1 / r) * Real.exp (-(√c - √d) ^ 2 * (n : ℝ) / (48 * (L : ℝ) ^ 2)) := by
  rw [← sbmMeasure_top_eq_binomialRandom p q]
  exact prob_sbmLevelOdds_gt_ks_le hL hLn hπ hp0 hp1 hq0 hq1
    (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (top_mem_thetaAtLevel_one_balancedClassSizes hL hLn)
    hp hq hcd hcond hr

private lemma exp_le_zpow_of_neg {n L : ℕ} (hL : 2 ≤ L) {Y : ℝ}
    (hY : Y ≤ -((n : ℝ) * Real.log (L : ℝ))) : Real.exp Y ≤ (L : ℝ) ^ ((1 : ℤ) - (n : ℤ)) := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have h1L : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  calc Real.exp Y ≤ (L : ℝ) * Real.exp Y := le_mul_of_one_le_left (Real.exp_pos _).le h1L
    _ ≤ (L : ℝ) * Real.exp (-((n : ℝ) * Real.log (L : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hY) hL_pos.le
    _ = (L : ℝ) ^ ((1 : ℤ) - (n : ℤ)) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hL_pos, ← zpow_natCast, ← zpow_neg]
        nth_rw 1 [← zpow_one (L : ℝ)]; rw [← zpow_add₀ hL_pos.ne', sub_eq_add_neg]

private lemma tendsto_zero_of_eventually_le_four_mul_zpow {f : ℕ → ℝ} (L : ℕ → ℕ)
    (h : ∀ᶠ n in atTop, 1 ≤ n ∧ 2 ≤ L n ∧ 0 ≤ f n ∧
      f n ≤ 4 * (L n : ℝ) ^ ((1 : ℤ) - (n : ℤ))) : Tendsto f atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (8 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul 8
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (h.mono fun _ hn ↦ hn.2.2.1) (h.mono fun n ⟨hn1, hL2, _, hfn⟩ ↦ hfn.trans ?_)
  have hz : (L n : ℝ) ^ ((1 : ℤ) - (n : ℤ)) ≤ 2 * (1 / 2 : ℝ) ^ n := by
    calc (L n : ℝ) ^ ((1 : ℤ) - (n : ℤ)) = ((L n : ℝ) ^ (n - 1))⁻¹ := by
          rw [show (1 : ℤ) - (n : ℤ) = -((n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      _ ≤ ((2 : ℝ) ^ (n - 1))⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hL2) (n - 1))
      _ = 2 * (1 / 2 : ℝ) ^ n := by
          rw [← inv_pow, one_div]; conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
          ring
  linarith

variable {L ℓ₀ : ℕ → ℕ} {p q : ℕ → unitInterval}
  {π : ∀ n, Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
  {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))}

private lemma tendsto_erdosRenyi_typeI_of_compl_zpow
    (h : ∀ᶠ n in atTop, 2 ≤ L n ∧ 4 * (L n) ^ 2 ≤ n ∧
      IsStandardSbmPrior n (balancedClassSizes n (L n)) (π n) ∧
      0 < (p n : ℝ) ∧ (p n : ℝ) < 1 ∧ 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 ∧
      ∫ G, sbmPosterior (π n) (p n) (q n)
        (thetaAtLevel n (balancedClassSizes n (L n)) 1 : Set _)ᶜ G
        ∂(sbmMeasure (p n) (q n) ⊤) ≤ (L n : ℝ) ^ ((1 : ℤ) - (n : ℤ))) :
    Tendsto (fun n ↦ (G(Fin n, p n)).real
      {G | 1 < sbmLevelOdds n (balancedClassSizes n (L n)) (π n) (p n) (q n) 1 G}) atTop (𝓝 0) :=
  tendsto_zero_of_eventually_le_four_mul_zpow L <|
    h.mono fun n ⟨hL, hLn, hπ, hp0, hp1, hq0, hq1, hcompl⟩ ↦ by
      rw [← sbmMeasure_top_eq_binomialRandom (p n) (q n)]
      exact ⟨by nlinarith, hL, measureReal_nonneg,
        (prob_sbmLevelOdds_gt_le hπ.isPositivePriorOn hp0 hp1 hq0 hq1 zero_lt_one hcompl).trans_eq
          (by ring)⟩

private lemma tendsto_typeII_and_power_of_exp_le (Y : ℕ → ℝ)
    (h : ∀ᶠ n in atTop, 2 ≤ L n ∧ 4 * (L n) ^ 2 ≤ n ∧ Y n ≤ -((n : ℝ) * Real.log (L n : ℝ)) ∧
      1 - 2 * (1 + (1 : ℝ)) * Real.exp (Y n) ≤ (sbmMeasure (p n) (q n) (P₀ n)).real
        {G | 1 < sbmLevelOdds n (balancedClassSizes n (L n)) (π n) (p n) (q n) (ℓ₀ n) G}) :
    Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real
      {G | sbmLevelOdds n (balancedClassSizes n (L n)) (π n) (p n) (q n) (ℓ₀ n) G < 1})
      atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real
      {G | 1 < sbmLevelOdds n (balancedClassSizes n (L n)) (π n) (p n) (q n) (ℓ₀ n) G})
      atTop (𝓝 1) := by
  let f := fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real
    {G | 1 < sbmLevelOdds n (balancedClassSizes n (L n)) (π n) (p n) (q n) (ℓ₀ n) G}
  have h1mf : Tendsto (fun n ↦ (1 : ℝ) - f n) atTop (𝓝 0) :=
    tendsto_zero_of_eventually_le_four_mul_zpow L <| h.mono fun n ⟨hL, hLn, hY, hpwr⟩ ↦
      ⟨by nlinarith, hL,
        sub_nonneg.mpr ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ),
        by linarith [exp_le_zpow_of_neg hL hY]⟩
  have hpwr : Tendsto f atTop (𝓝 1) := by
    simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1mf
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1mf
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_, hpwr⟩
  rw [show (1 : ℝ) - f n = (sbmMeasure (p n) (q n) (P₀ n)).real
    {G | 1 < sbmLevelOdds n (balancedClassSizes n (L n)) (π n) (p n) (q n) (ℓ₀ n) G}ᶜ from
    (probReal_compl_eq_one_sub (Set.toFinite _).measurableSet).symm]
  exact measureReal_mono fun _ (hG : _ < 1) (hgt : 1 < _) ↦ (hG.trans hgt).false

/-- Dense-regime asymptotic convergence to `0` of Type I error at `r = 1` under `G(Fin n, p n)`. -/
theorem tendsto_erdosRenyi_typeI_dense
    (h : ∀ᶠ n in atTop, 2 ≤ L n ∧ 4 * (L n) ^ 2 ≤ n ∧
      IsStandardSbmPrior n (balancedClassSizes n (L n)) (π n) ∧
      0 < (p n : ℝ) ∧ (p n : ℝ) < 1 ∧ 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 ∧
      12 * (L n : ℝ) ^ 2 * Real.log (L n : ℝ) ≤
        (n : ℝ) * (-Real.log (bernoulliHellingerAffinity (p n) (q n)))) :
    Tendsto (fun n ↦ (G(Fin n, p n)).real
      {G | 1 < sbmLevelOdds n (balancedClassSizes n (L n)) (π n) (p n) (q n) 1 G}) atTop (𝓝 0) :=
  tendsto_erdosRenyi_typeI_of_compl_zpow <|
    h.mono fun n ⟨hL, hLn, hπ, hp0, hp1, hq0, hq1, hcond⟩ ↦
      ⟨hL, hLn, hπ, hp0, hp1, hq0, hq1, integral_sbmPosterior_compl_dense_le_zpow hL hLn hπ
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (top_mem_thetaAtLevel_one_balancedClassSizes hL hLn)
        (bernoulliHellingerAffinity_pos hp0 hq0) rfl hcond⟩

/-- Dense-regime asymptotic convergence of Type II error to `0` and test power to `1` at `r = 1`. -/
theorem tendsto_sbmLevelOdds_typeII_and_power_dense
    (h : ∀ᶠ n in atTop, 2 ≤ L n ∧ 4 * (L n) ^ 2 ≤ n ∧
      IsStandardSbmPrior n (balancedClassSizes n (L n)) (π n) ∧ ℓ₀ n ∈ Finset.Icc 1 (L n) ∧
      0 < (p n : ℝ) ∧ (p n : ℝ) < 1 ∧ 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 ∧
      P₀ n ∈ thetaTotal n (balancedClassSizes n (L n)) \
        thetaAtLevel n (balancedClassSizes n (L n)) (ℓ₀ n) ∧
      12 * (L n : ℝ) ^ 2 * Real.log (L n : ℝ) ≤
        (n : ℝ) * (-Real.log (bernoulliHellingerAffinity (p n) (q n)))) :
    Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real
      {G | sbmLevelOdds n (balancedClassSizes n (L n)) (π n) (p n) (q n) (ℓ₀ n) G < 1})
      atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real
      {G | 1 < sbmLevelOdds n (balancedClassSizes n (L n)) (π n) (p n) (q n) (ℓ₀ n) G})
      atTop (𝓝 1) :=
  tendsto_typeII_and_power_of_exp_le
    (fun n ↦ -(-Real.log (bernoulliHellingerAffinity (p n) (q n))) * (n : ℝ) ^ 2 /
      (12 * (L n : ℝ) ^ 2)) <|
    h.mono fun n ⟨hL, hLn, hπ, h₀, hp0, hp1, hq0, hq1, hP₀, hcond⟩ ↦
      ⟨hL, hLn, by rw [div_le_iff₀ (by positivity)]; nlinarith
        [mul_le_mul_of_nonneg_right hcond (Nat.cast_nonneg (α := ℝ) n)],
        prob_sbmLevelOdds_gt_dense_ge hL hLn hπ hp0 hp1 hq0 hq1 h₀ hP₀ rfl hcond zero_lt_one⟩

/-- Chernoff–Hellinger asymptotic convergence to `0` of Type I error at `r = 1` under
`G(Fin n, p n)`. -/
theorem tendsto_erdosRenyi_typeI_ch {a b : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, 2 ≤ L n ∧ 4 * (L n) ^ 2 ≤ n ∧
      IsStandardSbmPrior n (balancedClassSizes n (L n)) (π n) ∧
      0 < (p n : ℝ) ∧ (p n : ℝ) < 1 ∧ 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 ∧
      (p n : ℝ) = a n * Real.log (n : ℝ) / (n : ℝ) ∧
      (q n : ℝ) = b n * Real.log (n : ℝ) / (n : ℝ) ∧
      a n * b n * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√(a n) - √(b n)) ^ 2 ∧
      48 * (L n : ℝ) ^ 2 * Real.log (L n : ℝ) ≤ (√(a n) - √(b n)) ^ 2 * Real.log (n : ℝ)) :
    Tendsto (fun n ↦ (G(Fin n, p n)).real
      {G | 1 < sbmLevelOdds n (balancedClassSizes n (L n)) (π n) (p n) (q n) 1 G}) atTop (𝓝 0) :=
  tendsto_erdosRenyi_typeI_of_compl_zpow <|
    h.mono fun n ⟨hL, hLn, hπ, hp0, hp1, hq0, hq1, hp, hq, hab, hcond⟩ ↦
      ⟨hL, hLn, hπ, hp0, hp1, hq0, hq1, integral_sbmPosterior_compl_ch_le_zpow hL hLn hπ
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (top_mem_thetaAtLevel_one_balancedClassSizes hL hLn)
        (ch_coeff_nonneg hL hLn hp0 hp) (ch_coeff_nonneg hL hLn hq0 hq) hp hq hab hcond⟩

/-- Chernoff–Hellinger asymptotic convergence of Type II error to `0` and test power to `1` at
`r = 1`. -/
theorem tendsto_sbmLevelOdds_typeII_and_power_ch {a b : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, 2 ≤ L n ∧ 4 * (L n) ^ 2 ≤ n ∧
      IsStandardSbmPrior n (balancedClassSizes n (L n)) (π n) ∧ ℓ₀ n ∈ Finset.Icc 1 (L n) ∧
      0 < (p n : ℝ) ∧ (p n : ℝ) < 1 ∧ 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 ∧
      P₀ n ∈ thetaTotal n (balancedClassSizes n (L n)) \
        thetaAtLevel n (balancedClassSizes n (L n)) (ℓ₀ n) ∧
      (p n : ℝ) = a n * Real.log (n : ℝ) / (n : ℝ) ∧
      (q n : ℝ) = b n * Real.log (n : ℝ) / (n : ℝ) ∧
      a n * b n * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√(a n) - √(b n)) ^ 2 ∧
      48 * (L n : ℝ) ^ 2 * Real.log (L n : ℝ) ≤ (√(a n) - √(b n)) ^ 2 * Real.log (n : ℝ)) :
    Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real
      {G | sbmLevelOdds n (balancedClassSizes n (L n)) (π n) (p n) (q n) (ℓ₀ n) G < 1})
      atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real
      {G | 1 < sbmLevelOdds n (balancedClassSizes n (L n)) (π n) (p n) (q n) (ℓ₀ n) G})
      atTop (𝓝 1) :=
  tendsto_typeII_and_power_of_exp_le
    (fun n ↦ -(√(a n) - √(b n)) ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (48 * (L n : ℝ) ^ 2)) <|
    h.mono fun n ⟨hL, hLn, hπ, h₀, hp0, hp1, hq0, hq1, hP₀, hp, hq, hab, hcond⟩ ↦
      ⟨hL, hLn, by rw [div_le_iff₀ (by positivity)]; nlinarith
        [mul_le_mul_of_nonneg_right hcond (Nat.cast_nonneg (α := ℝ) n)],
        prob_sbmLevelOdds_gt_ch_ge hL hLn hπ hp0 hp1 hq0 hq1 h₀ hP₀ hp hq hab hcond zero_lt_one⟩

/-- Kesten–Stigum asymptotic convergence to `0` of Type I error at `r = 1` under `G(Fin n, p n)`. -/
theorem tendsto_erdosRenyi_typeI_ks {c d : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, 2 ≤ L n ∧ 4 * (L n) ^ 2 ≤ n ∧
      IsStandardSbmPrior n (balancedClassSizes n (L n)) (π n) ∧
      0 < (p n : ℝ) ∧ (p n : ℝ) < 1 ∧ 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 ∧
      (p n : ℝ) = c n / (n : ℝ) ∧ (q n : ℝ) = d n / (n : ℝ) ∧
      c n * d n / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√(c n) - √(d n)) ^ 2 ∧
      48 * (L n : ℝ) ^ 2 * Real.log (L n : ℝ) ≤ (√(c n) - √(d n)) ^ 2) :
    Tendsto (fun n ↦ (G(Fin n, p n)).real
      {G | 1 < sbmLevelOdds n (balancedClassSizes n (L n)) (π n) (p n) (q n) 1 G}) atTop (𝓝 0) :=
  tendsto_erdosRenyi_typeI_of_compl_zpow <|
    h.mono fun n ⟨hL, hLn, hπ, hp0, hp1, hq0, hq1, hp, hq, hcd, hcond⟩ ↦
      ⟨hL, hLn, hπ, hp0, hp1, hq0, hq1, integral_sbmPosterior_compl_ks_le_zpow hL hLn hπ
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (top_mem_thetaAtLevel_one_balancedClassSizes hL hLn)
        (ks_coeff_nonneg hL hLn hp0 hp) (ks_coeff_nonneg hL hLn hq0 hq) hp hq hcd hcond⟩

/-- Kesten–Stigum asymptotic convergence of Type II error to `0` and power to `1` at `r = 1`. -/
theorem tendsto_sbmLevelOdds_typeII_and_power_ks {c d : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, 2 ≤ L n ∧ 4 * (L n) ^ 2 ≤ n ∧
      IsStandardSbmPrior n (balancedClassSizes n (L n)) (π n) ∧ ℓ₀ n ∈ Finset.Icc 1 (L n) ∧
      0 < (p n : ℝ) ∧ (p n : ℝ) < 1 ∧ 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 ∧
      P₀ n ∈ thetaTotal n (balancedClassSizes n (L n)) \
        thetaAtLevel n (balancedClassSizes n (L n)) (ℓ₀ n) ∧
      (p n : ℝ) = c n / (n : ℝ) ∧ (q n : ℝ) = d n / (n : ℝ) ∧
      c n * d n / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√(c n) - √(d n)) ^ 2 ∧
      48 * (L n : ℝ) ^ 2 * Real.log (L n : ℝ) ≤ (√(c n) - √(d n)) ^ 2) :
    Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real
      {G | sbmLevelOdds n (balancedClassSizes n (L n)) (π n) (p n) (q n) (ℓ₀ n) G < 1})
      atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real
      {G | 1 < sbmLevelOdds n (balancedClassSizes n (L n)) (π n) (p n) (q n) (ℓ₀ n) G})
      atTop (𝓝 1) :=
  tendsto_typeII_and_power_of_exp_le
    (fun n ↦ -(√(c n) - √(d n)) ^ 2 * (n : ℝ) / (48 * (L n : ℝ) ^ 2)) <|
    h.mono fun n ⟨hL, hLn, hπ, h₀, hp0, hp1, hq0, hq1, hP₀, hp, hq, hcd, hcond⟩ ↦
      ⟨hL, hLn, by rw [div_le_iff₀ (by positivity)]; nlinarith
        [mul_le_mul_of_nonneg_right hcond (Nat.cast_nonneg (α := ℝ) n)],
        prob_sbmLevelOdds_gt_ks_ge hL hLn hπ hp0 hp1 hq0 hq1 h₀ hP₀ hp hq hcd hcond zero_lt_one⟩

end ErdosRenyiAndAsymptotics

end Papers.arxiv_2005_01362
