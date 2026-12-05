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

public import Papers.arxiv_2005_01362.OddsTesting
public import Papers.arxiv_2005_01362.PointConcentration

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Order.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Order.Partition.Finpartition

/-!
# Frequentist Coverage of Credible Sets Across Exact-Recovery Regimes

This module formalizes the frequentist coverage bounds for Bayesian credible sets in the dense and
Chernoff–Hellinger exact-recovery phases from Section 5 of van Waaij and Kleijn
(`arXiv:2005.01362v1`) under standard Lean axioms, together with modal credible-set constructions,
bridges to `ProbabilityTheory.IsConfidenceRegion`, asymptotic coverage consistency, and concrete
joint non-vacuity witnesses across the dense, Chernoff–Hellinger, and Kesten–Stigum regimes.

## Main declarations

- `Papers.arxiv_2005_01362.sbmModalCredibleSet`,
  `Papers.arxiv_2005_01362.sbmModalCredibleSet_subset_thetaTotal`, and
  `Papers.arxiv_2005_01362.one_sub_le_sbmPosterior_sbmModalCredibleSet`.
- `Papers.arxiv_2005_01362.prob_mem_credibleSet_dense_ge_sharp`,
  `Papers.arxiv_2005_01362.prob_mem_credibleSet_dense_ge`,
  `Papers.arxiv_2005_01362.isConfidenceRegion_credibleSet_dense`, and
  `Papers.arxiv_2005_01362.tendsto_prob_mem_credibleSet_dense`.
- `Papers.arxiv_2005_01362.prob_mem_credibleSet_ch_sub_ge_sharp`,
  `Papers.arxiv_2005_01362.prob_mem_credibleSet_ch_sub_ge`,
  `Papers.arxiv_2005_01362.prob_mem_credibleSet_ch_add_ge`,
  `Papers.arxiv_2005_01362.isConfidenceRegion_credibleSet_ch`, and
  `Papers.arxiv_2005_01362.tendsto_prob_mem_credibleSet_ch`.
- `Papers.arxiv_2005_01362.nonvacuous_dense_sbm_inference`,
  `Papers.arxiv_2005_01362.nonvacuous_ch_sbm_inference`, and
  `Papers.arxiv_2005_01362.nonvacuous_ks_sbm_selection_and_testing`.

## Source correspondence

- `hierarchicalprior.tex`: Section 5 (Examples 5.3 and 5.4, lines 1143–1155).
-/

public section

namespace Papers.arxiv_2005_01362

open Finset Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped Topology

/-! ### 1. Modal credible sets and general SBM exact-contraction coverage -/

section SbmCredibleGeneral

/-- Data-dependent modal `(1 - α)`-credible set on `thetaTotal n M`: returns the singleton MAP
partition `{sbmMapEstimator n M π p q G}` whenever its posterior mass is at least `1 - α`, and
falls back to `(thetaTotal n M : Set _)` otherwise. -/
noncomputable def sbmModalCredibleSet (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ))
    (π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ) (p q : unitInterval) (α : ℝ)
    (G : SimpleGraph (Fin n)) : Set (Finpartition (Finset.univ : Finset (Fin n))) :=
  if 1 - α ≤ sbmPosterior π p q {sbmMapEstimator n M π p q G} G then
    {sbmMapEstimator n M π p q G}
  else
    (thetaTotal n M : Set _)

/-- Definitional unfolding of `sbmModalCredibleSet`. -/
theorem sbmModalCredibleSet_def (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ))
    (π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ) (p q : unitInterval) (α : ℝ)
    (G : SimpleGraph (Fin n)) :
    sbmModalCredibleSet n M π p q α G =
      if 1 - α ≤ sbmPosterior π p q {sbmMapEstimator n M π p q G} G then
        {sbmMapEstimator n M π p q G}
      else
        (thetaTotal n M : Set _) := by rfl

section ModalProperties

/-- When `thetaTotal n M` is nonempty, `sbmModalCredibleSet n M π p q α G` is contained in
`thetaTotal n M` for every graph `G`. -/
theorem sbmModalCredibleSet_subset_thetaTotal {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hne : (thetaTotal n M).Nonempty)
    (π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ) (p q : unitInterval) (α : ℝ)
    (G : SimpleGraph (Fin n)) :
    sbmModalCredibleSet n M π p q α G ⊆ (thetaTotal n M : Set _) := by
  rw [sbmModalCredibleSet_def]
  split_ifs
  · exact Set.singleton_subset_iff.mpr (sbmMapEstimator_mem_thetaTotal hne π p q G)
  · exact Set.Subset.rfl

/-- For `0 ≤ α`, `p, q ∈ (0, 1)`, and a positive prior on `thetaTotal n M`,
`sbmModalCredibleSet n M π p q α` has posterior mass at least `1 - α` at every graph `G`. -/
theorem one_sub_le_sbmPosterior_sbmModalCredibleSet {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ} {p q : unitInterval} {α : ℝ}
    (hπ : IsPositivePriorOn (thetaTotal n M) π)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hα0 : 0 ≤ α) (G : SimpleGraph (Fin n)) :
    1 - α ≤ sbmPosterior π p q (sbmModalCredibleSet n M π p q α G) G := by
  rw [sbmModalCredibleSet_def]
  split_ifs with h
  · exact h
  · rw [sbmPosterior_thetaTotal_eq_one hπ hp0 hp1 hq0 hq1 G]; linarith

end ModalProperties

private lemma prob_mem_sbmCredibleSet_ge_of_singleton_ge {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ} (hπ : ∀ P, 0 ≤ π P)
    {p q : unitInterval} {P₀ : Finpartition (Finset.univ : Finset (Fin n))}
    {D : SimpleGraph (Fin n) → Set (Finpartition (Finset.univ : Finset (Fin n)))}
    {α x_n : ℝ} (hα1 : α < 1) (hcred : ∀ G, 1 - α ≤ sbmPosterior π p q (D G) G)
    (hpost : 1 - x_n ≤ ∫ G, sbmPosterior π p q {P₀} G ∂(sbmMeasure p q P₀)) :
    1 - (1 / (1 - α)) * x_n ≤ (sbmMeasure p q P₀).real {G | P₀ ∈ D G} := by
  simp_rw [sbmPosterior_def] at hcred hpost
  have h := prob_mem_credibleSet_ge_of_exact_contraction (sbmMeasure p q P₀) hπ
    (sbmLikelihood_nonneg p q) P₀ D hα1 hcred hpost
  linarith [show (1 / (1 - α)) * x_n = x_n / (1 - α) by ring]

private lemma tendsto_prob_mem_sbmCredibleSet_of_le {p q : ℕ → unitInterval}
    {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))}
    {D : ∀ n, SimpleGraph (Fin n) → Set (Finpartition (Finset.univ : Finset (Fin n)))}
    {err : ℕ → ℝ} (herr : Tendsto err atTop (𝓝 0))
    (hcov : ∀ᶠ n in atTop, 1 - err n ≤ (sbmMeasure (p n) (q n) (P₀ n)).real {G | P₀ n ∈ D n G}) :
    Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real {G | P₀ n ∈ D n G}) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n ↦ 1 - err n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub herr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds hcov
    (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

end SbmCredibleGeneral

/-! ### 2. Dense-regime credible-set coverage -/

section DenseCredibleCoverage

section FiniteSample

variable {n L ℓ₀ : ℕ} {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
  {P₀ : Finpartition (Finset.univ : Finset (Fin n))} {p q : unitInterval} {b α : ℝ}
  {D : SimpleGraph (Fin n) → Set (Finpartition (Finset.univ : Finset (Fin n)))}

/-- Sharp finite-sample frequentist coverage lower bound for a `(1 - α)`-credible set in the dense
stochastic block model, with punctured prefactor $\sqrt{e}$. -/
theorem prob_mem_credibleSet_dense_ge_sharp (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hb : b = -Real.log (bernoulliHellingerAffinity p q))
    (hcond : 8 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) * Real.log (2 * (n : ℝ)) ≤ (n : ℝ) * b)
    (hα1 : α < 1) (hcred : ∀ G, 1 - α ≤ sbmPosterior π p q (D G) G) :
    1 - (1 / (1 - α)) * ((L : ℝ) * Real.exp (-b * (n : ℝ) ^ 2 / (12 * (L : ℝ) ^ 2)) +
        √(Real.exp 1) * Real.exp (-(n : ℝ) * b / (8 * (L : ℝ)))) ≤
      (sbmMeasure p q P₀).real {G | P₀ ∈ D G} :=
  prob_mem_sbmCredibleSet_ge_of_singleton_ge hπ.isPositivePriorOn.nonneg hα1 hcred <| by
    linarith [
      integral_sbmPosterior_singleton_dense_ge_sharp hL hLn hπ h₀ hP₀ hp0 hp1 hq0 hq1 hb hcond]

/-- Finite-sample frequentist coverage lower bound for a `(1 - α)`-credible set in the dense
stochastic block model. -/
theorem prob_mem_credibleSet_dense_ge (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hb : b = -Real.log (bernoulliHellingerAffinity p q))
    (hcond : 8 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) * Real.log (2 * (n : ℝ)) ≤ (n : ℝ) * b)
    (hα1 : α < 1) (hcred : ∀ G, 1 - α ≤ sbmPosterior π p q (D G) G) :
    1 - (1 / (1 - α)) * ((L : ℝ) * Real.exp (-b * (n : ℝ) ^ 2 / (12 * (L : ℝ) ^ 2)) +
        2 * √(Real.exp 1) * Real.exp (-(n : ℝ) * b / (8 * (L : ℝ)))) ≤
      (sbmMeasure p q P₀).real {G | P₀ ∈ D G} :=
  prob_mem_sbmCredibleSet_ge_of_singleton_ge hπ.isPositivePriorOn.nonneg hα1 hcred <| by
    linarith [integral_sbmPosterior_singleton_dense_ge hL hLn hπ h₀ hP₀ hp0 hp1 hq0 hq1 hb hcond]

/-- Uniform frequentist confidence-region guarantee across `thetaTotal n (balancedClassSizes n L)`
for any `(1 - α)`-credible subset `D` in the dense stochastic block model. -/
theorem isConfidenceRegion_credibleSet_dense (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hb : b = -Real.log (bernoulliHellingerAffinity p q))
    (hcond : 8 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) * Real.log (2 * (n : ℝ)) ≤ (n : ℝ) * b)
    (hD_sub : ∀ G, D G ⊆ (thetaTotal n (balancedClassSizes n L) : Set _))
    (hα1 : α < 1) (hcred : ∀ G, 1 - α ≤ sbmPosterior π p q (D G) G) :
    IsConfidenceRegion (sbmMeasure p q) (thetaTotal n (balancedClassSizes n L) : Set _) D
      ((1 / (1 - α)) * ((L : ℝ) * Real.exp (-b * (n : ℝ) ^ 2 / (12 * (L : ℝ) ^ 2)) +
        2 * √(Real.exp 1) * Real.exp (-(n : ℝ) * b / (8 * (L : ℝ))))) := by
  rw [isConfidenceRegion_iff]
  refine ⟨hD_sub, fun P₀ hP₀ ↦ ?_⟩
  obtain ⟨ℓ₀, hℓ₀, hP₀ℓ⟩ := mem_thetaTotal_iff.mp (Finset.mem_coe.mp hP₀)
  rw [activeLevels_balancedClassSizes_eq (by omega) hLn] at hℓ₀
  exact prob_mem_credibleSet_dense_ge hL hLn hπ hℓ₀ hP₀ℓ hp0 hp1 hq0 hq1 hb hcond hα1 hcred

end FiniteSample

/-- Asymptotic frequentist coverage tending to `1` for `(1 - α n)`-credible sets in the dense
stochastic block model when the scaled contraction remainder tends to `0`. -/
theorem tendsto_prob_mem_credibleSet_dense {L ℓ₀ : ℕ → ℕ} {p q : ℕ → unitInterval} {α : ℕ → ℝ}
    {π : ∀ n, Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))}
    {D : ∀ n, SimpleGraph (Fin n) → Set (Finpartition (Finset.univ : Finset (Fin n)))}
    (h : ∀ᶠ n in atTop, 2 ≤ L n ∧ 4 * (L n) ^ 2 ≤ n ∧
      IsStandardSbmPrior n (balancedClassSizes n (L n)) (π n) ∧ ℓ₀ n ∈ Finset.Icc 1 (L n) ∧
      P₀ n ∈ thetaAtLevel n (balancedClassSizes n (L n)) (ℓ₀ n) ∧
      0 < (p n : ℝ) ∧ (p n : ℝ) < 1 ∧ 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 ∧
      8 * (L n : ℝ) ^ 2 * ((L n : ℝ) - 1) * Real.log (2 * (n : ℝ)) ≤
        (n : ℝ) * (-Real.log (bernoulliHellingerAffinity (p n) (q n))) ∧
      α n < 1 ∧ ∀ G, 1 - α n ≤ sbmPosterior (π n) (p n) (q n) (D n G) G)
    (hlim : Tendsto (fun n ↦ (1 - α n)⁻¹ *
      ((L n : ℝ) * Real.exp (-(-Real.log (bernoulliHellingerAffinity (p n) (q n))) *
          (n : ℝ) ^ 2 / (12 * (L n : ℝ) ^ 2)) +
        2 * √(Real.exp 1) * Real.exp (-(n : ℝ) *
          (-Real.log (bernoulliHellingerAffinity (p n) (q n))) / (8 * (L n : ℝ)))))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real {G | P₀ n ∈ D n G}) atTop (𝓝 1) :=
  tendsto_prob_mem_sbmCredibleSet_of_le hlim <|
    h.mono fun n ⟨hL, hLn, hπ, h₀, hP₀, hp0, hp1, hq0, hq1, hcond, hα1, hcred⟩ ↦ by
      simpa only [one_div] using prob_mem_credibleSet_dense_ge hL hLn hπ h₀ hP₀ hp0 hp1 hq0 hq1
        rfl hcond hα1 hcred

end DenseCredibleCoverage

/-! ### 3. Chernoff–Hellinger credible-set coverage -/

section ChernoffHellingerCredibleCoverage

section FiniteSample

variable {n L ℓ₀ : ℕ} {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
  {P₀ : Finpartition (Finset.univ : Finset (Fin n))} {p q : unitInterval} {a b α : ℝ}
  {D : SimpleGraph (Fin n) → Set (Finpartition (Finset.univ : Finset (Fin n)))}

private lemma ch_compl_term_le_sqrt_exp_mul_rpow (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hcond : 48 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) ≤ (√a - √b) ^ 2) :
    (L : ℝ) * Real.exp (-(√a - √b) ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (48 * (L : ℝ) ^ 2)) ≤
      √(Real.exp 1) * (n : ℝ) ^ (-(√a - √b) ^ 2 / (32 * (L : ℝ))) := by
  have hL_real : (2 : ℝ) ≤ L := mod_cast hL
  have hL_pos : (0 : ℝ) < L := by linarith
  have hn_ge : (4 : ℝ) * (L : ℝ) ^ 2 ≤ n := mod_cast hLn
  have hn_pos : (0 : ℝ) < n := by nlinarith
  have hlogL_le : Real.log (L : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hL_pos (by nlinarith)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by nlinarith)
  set Δ : ℝ := (√a - √b) ^ 2
  have hΔ_ge : 48 * (L : ℝ) ^ 2 ≤ Δ := (by nlinarith : 48 * (L : ℝ) ^ 2 ≤
    48 * (L : ℝ) ^ 2 * ((L : ℝ) - 1)).trans hcond
  have hprod : 96 * (L : ℝ) ^ 2 ≤ (2 * (n : ℝ) - 3 * (L : ℝ)) * Δ := by
    nlinarith [mul_le_mul (by nlinarith : 2 ≤ 2 * (n : ℝ) - 3 * (L : ℝ)) hΔ_ge
      (by positivity) (by nlinarith)]
  have hexp_ineq : Real.log (L : ℝ) + (-Δ * (n : ℝ) * Real.log (n : ℝ) / (48 * (L : ℝ) ^ 2)) ≤
      Real.log (n : ℝ) * (-Δ / (32 * (L : ℝ))) := by
    have hmul_log : 96 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤
        (2 * (n : ℝ) - 3 * (L : ℝ)) * Δ * Real.log (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hlogL_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right hprod hlogn_nn)
    rw [← mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 96 * (L : ℝ) ^ 2)]
    have hL_eq : 96 * (L : ℝ) ^ 2 *
        (Real.log (L : ℝ) + (-Δ * (n : ℝ) * Real.log (n : ℝ) / (48 * (L : ℝ) ^ 2))) =
        96 * (L : ℝ) ^ 2 * Real.log (L : ℝ) - 2 * (n : ℝ) * Δ * Real.log (n : ℝ) := by
      field_simp [hL_pos.ne']; ring
    have hR_eq : 96 * (L : ℝ) ^ 2 * (Real.log (n : ℝ) * (-Δ / (32 * (L : ℝ)))) =
        -3 * (L : ℝ) * Δ * Real.log (n : ℝ) := by field_simp [hL_pos.ne']; ring
    linarith
  calc (L : ℝ) * Real.exp (-Δ * (n : ℝ) * Real.log (n : ℝ) / (48 * (L : ℝ) ^ 2))
      = Real.exp (Real.log (L : ℝ) + (-Δ * (n : ℝ) * Real.log (n : ℝ) / (48 * (L : ℝ) ^ 2))) := by
        rw [Real.exp_add, Real.exp_log hL_pos]
    _ ≤ Real.exp (Real.log (n : ℝ) * (-Δ / (32 * (L : ℝ)))) := Real.exp_le_exp.mpr hexp_ineq
    _ = 1 * (n : ℝ) ^ (-Δ / (32 * (L : ℝ))) := by rw [one_mul, Real.rpow_def_of_pos hn_pos]
    _ ≤ √(Real.exp 1) * (n : ℝ) ^ (-Δ / (32 * (L : ℝ))) :=
        mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr (Real.one_le_exp zero_le_one))
          (Real.rpow_nonneg hn_pos.le _)

/-- Sharp finite-sample frequentist coverage lower bound for a `(1 - α)`-credible set in the
Chernoff–Hellinger stochastic block model, with punctured prefactor $\sqrt{e}$. -/
theorem prob_mem_credibleSet_ch_sub_ge_sharp (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hp : (p : ℝ) = a * Real.log (n : ℝ) / (n : ℝ))
    (hq : (q : ℝ) = b * Real.log (n : ℝ) / (n : ℝ))
    (hab : a * b * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√a - √b) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) ≤ (√a - √b) ^ 2)
    (hα1 : α < 1) (hcred : ∀ G, 1 - α ≤ sbmPosterior π p q (D G) G) :
    1 - (1 / (1 - α)) *
        ((L : ℝ) * Real.exp (-(√a - √b) ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (48 * (L : ℝ) ^ 2)) +
          √(Real.exp 1) * (n : ℝ) ^ (-(√a - √b) ^ 2 / (32 * (L : ℝ)))) ≤
      (sbmMeasure p q P₀).real {G | P₀ ∈ D G} :=
  prob_mem_sbmCredibleSet_ge_of_singleton_ge hπ.isPositivePriorOn.nonneg hα1 hcred <| by
    linarith [
      integral_sbmPosterior_singleton_ch_ge_sharp hL hLn hπ h₀ hP₀ hp0 hp1 hq0 hq1 hp hq hab hcond]

/-- Finite-sample frequentist coverage lower bound for a `(1 - α)`-credible set in the
Chernoff–Hellinger stochastic block model with $(\sqrt{a} - \sqrt{b})^2$ in the wrong-level term. -/
theorem prob_mem_credibleSet_ch_sub_ge (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hp : (p : ℝ) = a * Real.log (n : ℝ) / (n : ℝ))
    (hq : (q : ℝ) = b * Real.log (n : ℝ) / (n : ℝ))
    (hab : a * b * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√a - √b) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) ≤ (√a - √b) ^ 2)
    (hα1 : α < 1) (hcred : ∀ G, 1 - α ≤ sbmPosterior π p q (D G) G) :
    1 - (1 / (1 - α)) *
        ((L : ℝ) * Real.exp (-(√a - √b) ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (48 * (L : ℝ) ^ 2)) +
          2 * √(Real.exp 1) * (n : ℝ) ^ (-(√a - √b) ^ 2 / (32 * (L : ℝ)))) ≤
      (sbmMeasure p q P₀).real {G | P₀ ∈ D G} :=
  prob_mem_sbmCredibleSet_ge_of_singleton_ge hπ.isPositivePriorOn.nonneg hα1 hcred <| by
    linarith [
      integral_sbmPosterior_singleton_ch_ge hL hLn hπ h₀ hP₀ hp0 hp1 hq0 hq1 hp hq hab hcond]

/-- Finite-sample frequentist coverage lower bound for a `(1 - α)`-credible set in the
Chernoff–Hellinger stochastic block model with $(\sqrt{a} + \sqrt{b})^2$ in the wrong-level term. -/
theorem prob_mem_credibleSet_ch_add_ge (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hp : (p : ℝ) = a * Real.log (n : ℝ) / (n : ℝ))
    (hq : (q : ℝ) = b * Real.log (n : ℝ) / (n : ℝ))
    (hab : a * b * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√a - √b) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) ≤ (√a - √b) ^ 2)
    (hα1 : α < 1) (hcred : ∀ G, 1 - α ≤ sbmPosterior π p q (D G) G) :
    1 - (1 / (1 - α)) *
        ((L : ℝ) * Real.exp (-(√a + √b) ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (48 * (L : ℝ) ^ 2)) +
          2 * √(Real.exp 1) * (n : ℝ) ^ (-(√a - √b) ^ 2 / (32 * (L : ℝ)))) ≤
      (sbmMeasure p q P₀).real {G | P₀ ∈ D G} :=
  prob_mem_sbmCredibleSet_ge_of_singleton_ge hπ.isPositivePriorOn.nonneg hα1 hcred <| by
    linarith [
      integral_sbmPosterior_singleton_ch_ge_sharp hL hLn hπ h₀ hP₀ hp0 hp1 hq0 hq1 hp hq hab hcond,
      ch_compl_term_le_sqrt_exp_mul_rpow hL hLn hcond,
      show 0 ≤ (L : ℝ) * Real.exp (-(√a + √b) ^ 2 * (n : ℝ) * Real.log (n : ℝ) /
        (48 * (L : ℝ) ^ 2)) by positivity]

/-- Uniform frequentist confidence-region guarantee across `thetaTotal n (balancedClassSizes n L)`
for any `(1 - α)`-credible subset `D` in the Chernoff–Hellinger stochastic block model. -/
theorem isConfidenceRegion_credibleSet_ch (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hp : (p : ℝ) = a * Real.log (n : ℝ) / (n : ℝ))
    (hq : (q : ℝ) = b * Real.log (n : ℝ) / (n : ℝ))
    (hab : a * b * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√a - √b) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * ((L : ℝ) - 1) ≤ (√a - √b) ^ 2)
    (hD_sub : ∀ G, D G ⊆ (thetaTotal n (balancedClassSizes n L) : Set _))
    (hα1 : α < 1) (hcred : ∀ G, 1 - α ≤ sbmPosterior π p q (D G) G) :
    IsConfidenceRegion (sbmMeasure p q) (thetaTotal n (balancedClassSizes n L) : Set _) D
      ((1 / (1 - α)) *
        ((L : ℝ) * Real.exp (-(√a - √b) ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (48 * (L : ℝ) ^ 2)) +
          2 * √(Real.exp 1) * (n : ℝ) ^ (-(√a - √b) ^ 2 / (32 * (L : ℝ))))) := by
  rw [isConfidenceRegion_iff]
  refine ⟨hD_sub, fun P₀ hP₀ ↦ ?_⟩
  obtain ⟨ℓ₀, hℓ₀, hP₀ℓ⟩ := mem_thetaTotal_iff.mp (Finset.mem_coe.mp hP₀)
  rw [activeLevels_balancedClassSizes_eq (by omega) hLn] at hℓ₀
  exact prob_mem_credibleSet_ch_sub_ge hL hLn hπ hℓ₀ hP₀ℓ hp0 hp1 hq0 hq1 hp hq hab hcond hα1 hcred

end FiniteSample

/-- Asymptotic frequentist coverage tending to `1` for `(1 - α n)`-credible sets in the
Chernoff–Hellinger stochastic block model when the scaled contraction remainder tends to `0`. -/
theorem tendsto_prob_mem_credibleSet_ch {L ℓ₀ : ℕ → ℕ} {p q : ℕ → unitInterval} {a b α : ℕ → ℝ}
    {π : ∀ n, Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))}
    {D : ∀ n, SimpleGraph (Fin n) → Set (Finpartition (Finset.univ : Finset (Fin n)))}
    (h : ∀ᶠ n in atTop, 2 ≤ L n ∧ 4 * (L n) ^ 2 ≤ n ∧
      IsStandardSbmPrior n (balancedClassSizes n (L n)) (π n) ∧ ℓ₀ n ∈ Finset.Icc 1 (L n) ∧
      P₀ n ∈ thetaAtLevel n (balancedClassSizes n (L n)) (ℓ₀ n) ∧
      0 < (p n : ℝ) ∧ (p n : ℝ) < 1 ∧ 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 ∧
      (p n : ℝ) = a n * Real.log (n : ℝ) / (n : ℝ) ∧
      (q n : ℝ) = b n * Real.log (n : ℝ) / (n : ℝ) ∧
      a n * b n * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√(a n) - √(b n)) ^ 2 ∧
      48 * (L n : ℝ) ^ 2 * ((L n : ℝ) - 1) ≤ (√(a n) - √(b n)) ^ 2 ∧
      α n < 1 ∧ ∀ G, 1 - α n ≤ sbmPosterior (π n) (p n) (q n) (D n G) G)
    (hlim : Tendsto (fun n ↦ (1 - α n)⁻¹ *
      ((L n : ℝ) * Real.exp (-(√(a n) - √(b n)) ^ 2 * (n : ℝ) * Real.log (n : ℝ) /
          (48 * (L n : ℝ) ^ 2)) +
        2 * √(Real.exp 1) * (n : ℝ) ^ (-(√(a n) - √(b n)) ^ 2 / (32 * (L n : ℝ)))))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real {G | P₀ n ∈ D n G}) atTop (𝓝 1) :=
  tendsto_prob_mem_sbmCredibleSet_of_le hlim <|
    h.mono fun n ⟨hL, hLn, hπ, h₀, hP₀, hp0, hp1, hq0, hq1, hp, hq, hab, hcond, hα1, hcred⟩ ↦ by
      simpa only [one_div] using prob_mem_credibleSet_ch_sub_ge hL hLn hπ h₀ hP₀ hp0 hp1 hq0 hq1
        hp hq hab hcond hα1 hcred

end ChernoffHellingerCredibleCoverage

/-! ### 4. Concrete joint non-vacuity witnesses across density regimes -/

section JointNonVacuityWitnesses

private noncomputable def witnessTwoBlockPartition (n : ℕ) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical exact if h : 16 ≤ n then
    (nonempty_thetaAtLevel (fun _ _ hm ↦ isClassSizeVector_of_mem_balancedClassSizes hm)
      (mem_activeLevels_balancedClassSizes_of_four_mul_sq_le (by decide : 1 ≤ 2) le_rfl
        (by omega : 4 * 2 ^ 2 ≤ n))).choose else ⊤

private lemma witnessTwoBlockPartition_mem {n : ℕ} (hn : 16 ≤ n) :
    witnessTwoBlockPartition n ∈ thetaAtLevel n (balancedClassSizes n 2) 2 ∧
      witnessTwoBlockPartition n ∈
        thetaTotal n (balancedClassSizes n 2) \ thetaAtLevel n (balancedClassSizes n 2) 1 := by
  have hact : 2 ∈ activeLevels n (balancedClassSizes n 2) :=
    mem_activeLevels_balancedClassSizes_of_four_mul_sq_le (by decide) le_rfl (by omega)
  have hP : witnessTwoBlockPartition n ∈ thetaAtLevel n (balancedClassSizes n 2) 2 := by
    classical simp only [witnessTwoBlockPartition, hn, ↓reduceDIte]
    exact (nonempty_thetaAtLevel (fun _ _ hm ↦ isClassSizeVector_of_mem_balancedClassSizes hm)
      hact).choose_spec
  exact ⟨hP, Finset.mem_sdiff.mpr ⟨thetaAtLevel_subset_thetaTotal hact hP,
    Finset.disjoint_left.mp (disjoint_thetaAtLevel
      (fun _ _ hm ↦ isClassSizeVector_of_mem_balancedClassSizes hm) (by decide : 2 ≠ 1)) hP⟩⟩

private lemma isStandardSbmPrior_two_of_hier_or_unif {n : ℕ} (hn : 16 ≤ n)
    {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    (hπ : π = sbmHierarchicalPrior n (balancedClassSizes n 2) ∨
      π = sbmUniformPrior n (balancedClassSizes n 2)) :
    IsStandardSbmPrior n (balancedClassSizes n 2) π := by
  have hM : ∀ ℓ, ∀ m ∈ balancedClassSizes n 2 ℓ, IsClassSizeVector n ℓ m :=
    fun _ _ hm ↦ isClassSizeVector_of_mem_balancedClassSizes hm
  have hact : 2 ∈ activeLevels n (balancedClassSizes n 2) :=
    mem_activeLevels_balancedClassSizes_of_four_mul_sq_le (by decide) le_rfl (by omega)
  rcases hπ with rfl | rfl
  · exact isStandardSbmPrior_sbmHierarchicalPrior hM ⟨2, hact⟩
  · exact isStandardSbmPrior_sbmUniformPrior hM ⟨2, hact⟩

private noncomputable def clampUnitInterval (x : ℝ) : unitInterval := by
  classical exact if h : 0 ≤ x ∧ x ≤ 1 then ⟨x, h.1, h.2⟩ else ⟨1 / 2, by norm_num, by norm_num⟩

private lemma clampUnitInterval_coe_of_mem_Ioo (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (clampUnitInterval x : ℝ) = x ∧ 0 < (clampUnitInterval x : ℝ) ∧
      (clampUnitInterval x : ℝ) < 1 := by
  classical
  have h : 0 ≤ x ∧ x ≤ 1 := ⟨hx0.le, hx1.le⟩
  have hcoe : (clampUnitInterval x : ℝ) = x := by simp [clampUnitInterval, h]
  exact ⟨hcoe, by linarith, by linarith⟩

private lemma log_lt_two_mul_sqrt_of_pos {x : ℝ} (hx : 0 < x) : Real.log x < 2 * √x := by
  have hlog_sq : Real.log x = 2 * Real.log (√x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le, Real.log_pow]
    ring
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)]

private lemma sq_sqrt_four_hundred_sub_four : (√(400 : ℝ) - √(4 : ℝ)) ^ 2 = 324 := by
  rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

private lemma tendsto_const_mul_inv_nat_zero (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C * (n : ℝ)⁻¹) atTop (𝓝 0) := by
  simpa [mul_zero] using
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).const_mul C

/-- Concrete intended-domain dense SBM witness (`L = 2`, `p = 3 / 4`, `q = 1 / 4`, balanced
`2`-block partitions on `SimpleGraph (Fin n)`, and both `sbmHierarchicalPrior` and
`sbmUniformPrior`) simultaneously inhabiting class selection, singleton posterior contraction,
exact MAP recovery, `95%` modal credible-set coverage, and consistent posterior-odds testing. -/
theorem nonvacuous_dense_sbm_inference :
    ∃ (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))) (p q : unitInterval),
      (p : ℝ) = 3 / 4 ∧ (q : ℝ) = 1 / 4 ∧
      0 < bernoulliHellingerAffinity p q ∧ bernoulliHellingerAffinity p q < 1 ∧
      (∀ n, 16 ≤ n → P₀ n ∈ thetaAtLevel n (balancedClassSizes n 2) 2 ∧
        P₀ n ∈ thetaTotal n (balancedClassSizes n 2) \ thetaAtLevel n (balancedClassSizes n 2) 1) ∧
      ∀ π : ∀ n, Finpartition (Finset.univ : Finset (Fin n)) → ℝ,
        (∀ n, π n = sbmHierarchicalPrior n (balancedClassSizes n 2) ∨
          π n = sbmUniformPrior n (balancedClassSizes n 2)) →
        (∀ n, 16 ≤ n → ∀ G,
          sbmModalCredibleSet n (balancedClassSizes n 2) (π n) p q (1 / 20) G ⊆
            (thetaTotal n (balancedClassSizes n 2) : Set _) ∧
          1 - (1 / 20 : ℝ) ≤ sbmPosterior (π n) p q
            (sbmModalCredibleSet n (balancedClassSizes n 2) (π n) p q (1 / 20) G) G) ∧
        Tendsto (fun n ↦ ∫ G, sbmPosterior (π n) p q
          (thetaAtLevel n (balancedClassSizes n 2) 2 : Set _)ᶜ G
          ∂(sbmMeasure p q (P₀ n))) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∫ G, sbmPosterior (π n) p q {P₀ n} G
          ∂(sbmMeasure p q (P₀ n))) atTop (𝓝 1) ∧
        RecoversExactly (fun _ ↦ p) (fun _ ↦ q) P₀
          (fun n ↦ sbmMapEstimator n (balancedClassSizes n 2) (π n) p q) ∧
        Tendsto (fun n ↦ (sbmMeasure p q (P₀ n)).real
          {G | P₀ n ∈ sbmModalCredibleSet n (balancedClassSizes n 2) (π n) p q (1 / 20) G})
          atTop (𝓝 1) ∧
        Tendsto (fun n ↦ (G(Fin n, p)).real
          {G | 1 < sbmLevelOdds n (balancedClassSizes n 2) (π n) p q 1 G}) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (sbmMeasure p q (P₀ n)).real
          {G | sbmLevelOdds n (balancedClassSizes n 2) (π n) p q 1 G < 1}) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (sbmMeasure p q (P₀ n)).real
          {G | 1 < sbmLevelOdds n (balancedClassSizes n 2) (π n) p q 1 G}) atTop (𝓝 1) := by
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hp0 : 0 < (p : ℝ) := by change (0 : ℝ) < 3 / 4; norm_num
  have hp1 : (p : ℝ) < 1 := by change (3 / 4 : ℝ) < 1; norm_num
  have hq0 : 0 < (q : ℝ) := by change (0 : ℝ) < 1 / 4; norm_num
  have hq1 : (q : ℝ) < 1 := by change (1 / 4 : ℝ) < 1; norm_num
  have hρ0 : 0 < bernoulliHellingerAffinity p q := bernoulliHellingerAffinity_pos hp0 hq0
  have hρ1 : bernoulliHellingerAffinity p q < 1 := bernoulliHellingerAffinity_lt_one_of_ne fun h ↦
    by have := congrArg Subtype.val h; change (3 / 4 : ℝ) = 1 / 4 at this; norm_num at this
  set b : ℝ := -Real.log (bernoulliHellingerAffinity p q)
  have hb_pos : 0 < b := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  refine ⟨witnessTwoBlockPartition, p, q, rfl, rfl, hρ0, hρ1,
    fun _ hn ↦ witnessTwoBlockPartition_mem hn, fun π hπ ↦ ?_⟩
  have hev : ∀ᶠ n : ℕ in atTop, 16 ≤ n ∧
      8 * (2 : ℝ) ^ 2 * ((2 : ℝ) - 1) * Real.log (2 * (n : ℝ)) ≤ (n : ℝ) * b ∧
      12 * (2 : ℝ) ^ 2 * Real.log (2 : ℝ) ≤ (n : ℝ) * b := by
    rw [eventually_atTop]; refine ⟨max 16 (Nat.ceil (8192 / b ^ 2)), fun n hn ↦ ?_⟩
    have hn16 : 16 ≤ n := (le_max_left _ _).trans hn
    have hnb : 8192 / b ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (mod_cast (le_max_right 16 _).trans hn)
    have h64 : 64 * √(2 * (n : ℝ)) ≤ (n : ℝ) * b :=
      le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) <| by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith [(div_le_iff₀ (pow_pos hb_pos 2)).mp hnb]
    have h32 : 8 * (2 : ℝ) ^ 2 * ((2 : ℝ) - 1) * Real.log (2 * (n : ℝ)) ≤ (n : ℝ) * b := by
      linarith [log_lt_two_mul_sqrt_of_pos (x := 2 * (n : ℝ))
        (mul_pos two_pos (Nat.cast_pos.mpr (by omega)))]
    have h2log2 : 2 * Real.log (2 : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
      rw [← show Real.log ((2 : ℝ) ^ 2) = 2 * Real.log (2 : ℝ) by rw [Real.log_pow]; ring]
      exact Real.log_le_log (by positivity) (by linarith [show (16 : ℝ) ≤ n from mod_cast hn16])
    exact ⟨hn16, h32, by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]⟩
  have hlim_cred : Tendsto (fun n : ℕ ↦ (1 - (1 / 20 : ℝ))⁻¹ *
      ((2 : ℝ) * Real.exp (-b * (n : ℝ) ^ 2 / (12 * (2 : ℝ) ^ 2)) +
        2 * √(Real.exp 1) * Real.exp (-(n : ℝ) * b / (8 * (2 : ℝ))))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_mul_inv_nat_zero ((20 / 19 : ℝ) * (2 + 2 * √(Real.exp 1))))
      (Eventually.of_forall fun _ ↦ by positivity) (hev.mono fun n ⟨hn16, h32, _⟩ ↦ ?_)
    have hn_pos : (0 : ℝ) < n := mod_cast (by omega : 0 < n)
    have hlogn : Real.log (n : ℝ) ≤ (n : ℝ) * b / 16 := by
      linarith [Real.log_le_log hn_pos (by linarith : (n : ℝ) ≤ 2 * (n : ℝ)),
        Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ n))]
    have hexp1 : Real.exp (-(n : ℝ) * b / (8 * (2 : ℝ))) ≤ (n : ℝ)⁻¹ := by
      conv_rhs => rw [← Real.exp_log hn_pos, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    have hexp2 : Real.exp (-b * (n : ℝ) ^ 2 / (12 * (2 : ℝ) ^ 2)) ≤ (n : ℝ)⁻¹ := by
      conv_rhs => rw [← Real.exp_log hn_pos, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by
        nlinarith [show (3 : ℝ) ≤ n from mod_cast (by omega : 3 ≤ n), mul_pos hb_pos hn_pos])
    rw [show (1 - (1 / 20 : ℝ))⁻¹ = (20 / 19 : ℝ) by norm_num]
    nlinarith [Real.sqrt_nonneg (Real.exp 1)]
  have hodds := tendsto_sbmLevelOdds_typeII_and_power_dense (L := fun _ ↦ 2) (ℓ₀ := fun _ ↦ 1)
    (p := fun _ ↦ p) (q := fun _ ↦ q) (P₀ := witnessTwoBlockPartition)
    (hev.mono fun n ⟨hn16, _, h12⟩ ↦ ⟨le_rfl, by nlinarith,
      isStandardSbmPrior_two_of_hier_or_unif hn16 (hπ n), Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩,
      hp0, hp1, hq0, hq1, (witnessTwoBlockPartition_mem hn16).2, h12⟩)
  exact ⟨fun n hn G ↦ ⟨sbmModalCredibleSet_subset_thetaTotal
      ⟨witnessTwoBlockPartition n, Finset.sdiff_subset (witnessTwoBlockPartition_mem hn).2⟩
      (π n) p q (1 / 20) G,
      one_sub_le_sbmPosterior_sbmModalCredibleSet
        (isStandardSbmPrior_two_of_hier_or_unif hn (hπ n)).isPositivePriorOn hp0 hp1 hq0 hq1
        (by norm_num) G⟩,
    tendsto_integral_sbmPosterior_compl_dense (hev.mono fun n ⟨hn16, _, h12⟩ ↦
      ⟨le_rfl, by nlinarith, isStandardSbmPrior_two_of_hier_or_unif hn16 (hπ n),
        Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩, (witnessTwoBlockPartition_mem hn16).1, hρ0, h12⟩),
    tendsto_integral_sbmPosterior_singleton_dense (hev.mono fun n ⟨hn16, h32, _⟩ ↦
      ⟨le_rfl, by nlinarith, isStandardSbmPrior_two_of_hier_or_unif hn16 (hπ n),
        Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩, (witnessTwoBlockPartition_mem hn16).1,
        hp0, hp1, hq0, hq1, h32⟩),
    recoversExactly_sbmMapEstimator_dense (hev.mono fun n ⟨hn16, h32, _⟩ ↦
      ⟨le_rfl, by nlinarith, isStandardSbmPrior_two_of_hier_or_unif hn16 (hπ n),
        Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩, (witnessTwoBlockPartition_mem hn16).1,
        hp0, hp1, hq0, hq1, h32⟩),
    tendsto_prob_mem_credibleSet_dense (hev.mono fun n ⟨hn16, h32, _⟩ ↦ by
      have hπn := isStandardSbmPrior_two_of_hier_or_unif hn16 (hπ n)
      exact ⟨le_rfl, by nlinarith, hπn, Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩,
        (witnessTwoBlockPartition_mem hn16).1, hp0, hp1, hq0, hq1, h32, by norm_num,
        fun G ↦ one_sub_le_sbmPosterior_sbmModalCredibleSet hπn.isPositivePriorOn
          hp0 hp1 hq0 hq1 (by norm_num) G⟩) hlim_cred,
    tendsto_erdosRenyi_typeI_dense (L := fun _ ↦ 2) (p := fun _ ↦ p) (q := fun _ ↦ q)
      (hev.mono fun n ⟨hn16, _, h12⟩ ↦ ⟨le_rfl, by nlinarith,
        isStandardSbmPrior_two_of_hier_or_unif hn16 (hπ n), hp0, hp1, hq0, hq1, h12⟩),
    hodds.1, hodds.2⟩

/-- Concrete intended-domain Chernoff–Hellinger SBM witness (`L = 2`, `a = 400`, `b = 4`, balanced
`2`-block partitions on `SimpleGraph (Fin n)`, and both `sbmHierarchicalPrior` and
`sbmUniformPrior`) simultaneously inhabiting class selection, exact MAP recovery, `95%` modal
credible-set coverage, and consistent posterior-odds testing. -/
theorem nonvacuous_ch_sbm_inference :
    ∃ (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))) (p q : ℕ → unitInterval),
      (∀ᶠ n in atTop, (p n : ℝ) = 400 * Real.log (n : ℝ) / (n : ℝ) ∧
        (q n : ℝ) = 4 * Real.log (n : ℝ) / (n : ℝ)) ∧
      (∀ n, 16 ≤ n → P₀ n ∈ thetaAtLevel n (balancedClassSizes n 2) 2 ∧
        P₀ n ∈ thetaTotal n (balancedClassSizes n 2) \ thetaAtLevel n (balancedClassSizes n 2) 1) ∧
      ∀ π : ∀ n, Finpartition (Finset.univ : Finset (Fin n)) → ℝ,
        (∀ n, π n = sbmHierarchicalPrior n (balancedClassSizes n 2) ∨
          π n = sbmUniformPrior n (balancedClassSizes n 2)) →
        Tendsto (fun n ↦ ∫ G, sbmPosterior (π n) (p n) (q n)
          (thetaAtLevel n (balancedClassSizes n 2) 2 : Set _)ᶜ G
          ∂(sbmMeasure (p n) (q n) (P₀ n))) atTop (𝓝 0) ∧
        RecoversExactly p q P₀
          (fun n ↦ sbmMapEstimator n (balancedClassSizes n 2) (π n) (p n) (q n)) ∧
        Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real
          {G | P₀ n ∈ sbmModalCredibleSet n (balancedClassSizes n 2) (π n) (p n) (q n) (1 / 20) G})
          atTop (𝓝 1) ∧
        Tendsto (fun n ↦ (G(Fin n, p n)).real
          {G | 1 < sbmLevelOdds n (balancedClassSizes n 2) (π n) (p n) (q n) 1 G}) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real
          {G | sbmLevelOdds n (balancedClassSizes n 2) (π n) (p n) (q n) 1 G < 1}) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real
          {G | 1 < sbmLevelOdds n (balancedClassSizes n 2) (π n) (p n) (q n) 1 G})
          atTop (𝓝 1) := by
  let p : ℕ → unitInterval := fun n ↦ clampUnitInterval (400 * Real.log (n : ℝ) / (n : ℝ))
  let q : ℕ → unitInterval := fun n ↦ clampUnitInterval (4 * Real.log (n : ℝ) / (n : ℝ))
  have hev : ∀ᶠ n : ℕ in atTop, 640000 ≤ n ∧
      0 < (p n : ℝ) ∧ (p n : ℝ) < 1 ∧ 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 ∧
      (p n : ℝ) = 400 * Real.log (n : ℝ) / (n : ℝ) ∧
      (q n : ℝ) = 4 * Real.log (n : ℝ) / (n : ℝ) ∧
      (400 : ℝ) * 4 * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤
        (1 / 4 : ℝ) * (√(400 : ℝ) - √(4 : ℝ)) ^ 2 ∧
      48 * (2 : ℝ) ^ 2 * ((2 : ℝ) - 1) ≤ (√(400 : ℝ) - √(4 : ℝ)) ^ 2 ∧
      48 * (2 : ℝ) ^ 2 * Real.log (2 : ℝ) ≤ (√(400 : ℝ) - √(4 : ℝ)) ^ 2 * Real.log (n : ℝ) := by
    rw [eventually_atTop]; refine ⟨640000, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (mod_cast (by omega : 1 < n))
    have hsqrt_ge : (800 : ℝ) ≤ √(n : ℝ) := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 800)) ▸
      Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hn)
    have h400_lt : 400 * Real.log (n : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr <| by
      nlinarith [log_lt_two_mul_sqrt_of_pos hn_pos, Real.mul_self_sqrt hn_pos.le,
        Real.sqrt_nonneg (n : ℝ)]
    have h4_lt : 4 * Real.log (n : ℝ) / (n : ℝ) < 1 :=
      (div_le_div_of_nonneg_right (by linarith) hn_pos.le).trans_lt h400_lt
    obtain ⟨hp_eq, hp0, hp1⟩ := clampUnitInterval_coe_of_mem_Ioo _ (by positivity) h400_lt
    obtain ⟨hq_eq, hq0, hq1⟩ := clampUnitInterval_coe_of_mem_Ioo _ (by positivity) h4_lt
    have h324 := sq_sqrt_four_hundred_sub_four
    have hab : (400 : ℝ) * 4 * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤
        (1 / 4 : ℝ) * (√(400 : ℝ) - √(4 : ℝ)) ^ 2 := by
      rw [h324, show (400 : ℝ) * 4 * Real.log (n : ℝ) / (4 * (n : ℝ)) =
        400 * Real.log (n : ℝ) / (n : ℝ) by ring]; linarith
    exact ⟨hn, hp0, hp1, hq0, hq1, hp_eq, hq_eq, hab, by rw [h324]; norm_num,
      by rw [h324]; nlinarith [Real.log_le_log two_pos (show (2 : ℝ) ≤ n from mod_cast (by omega)),
        Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]⟩
  refine ⟨witnessTwoBlockPartition, p, q,
    hev.mono fun _ hn ↦ ⟨hn.2.2.2.2.2.1, hn.2.2.2.2.2.2.1⟩,
    fun _ hn ↦ witnessTwoBlockPartition_mem hn, fun π hπ ↦ ?_⟩
  have hlim_cred : Tendsto (fun n : ℕ ↦ (1 - (1 / 20 : ℝ))⁻¹ *
      ((2 : ℝ) * Real.exp (-(√(400 : ℝ) - √(4 : ℝ)) ^ 2 * (n : ℝ) * Real.log (n : ℝ) /
          (48 * (2 : ℝ) ^ 2)) +
        2 * √(Real.exp 1) * (n : ℝ) ^ (-(√(400 : ℝ) - √(4 : ℝ)) ^ 2 / (32 * (2 : ℝ)))))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_mul_inv_nat_zero ((20 / 19 : ℝ) * (2 + 2 * √(Real.exp 1))))
      (Eventually.of_forall fun _ ↦ by positivity) (hev.mono fun n ⟨hn, _⟩ ↦ ?_)
    have hn_pos : (0 : ℝ) < n := mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ n := mod_cast (by omega : 1 ≤ n)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have h324 := sq_sqrt_four_hundred_sub_four
    have hexp_le : Real.exp (-(√(400 : ℝ) - √(4 : ℝ)) ^ 2 * (n : ℝ) * Real.log (n : ℝ) /
        (48 * (2 : ℝ) ^ 2)) ≤ (n : ℝ)⁻¹ := by
      conv_rhs => rw [← Real.exp_log hn_pos, ← Real.exp_neg]
      rw [h324, Real.exp_le_exp]; nlinarith
    have hrpow_le : (n : ℝ) ^ (-(√(400 : ℝ) - √(4 : ℝ)) ^ 2 / (32 * (2 : ℝ))) ≤ (n : ℝ)⁻¹ := by
      rw [h324, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    rw [show (1 - (1 / 20 : ℝ))⁻¹ = (20 / 19 : ℝ) by norm_num]
    nlinarith [Real.sqrt_nonneg (Real.exp 1)]
  have hodds := tendsto_sbmLevelOdds_typeII_and_power_ch (L := fun _ ↦ 2) (ℓ₀ := fun _ ↦ 1)
    (a := fun _ ↦ 400) (b := fun _ ↦ 4) (P₀ := witnessTwoBlockPartition)
    (hev.mono fun n ⟨hn, hp0, hp1, hq0, hq1, hp_eq, hq_eq, hab, _, hsel⟩ ↦
      ⟨le_rfl, by nlinarith, isStandardSbmPrior_two_of_hier_or_unif (by omega) (hπ n),
        Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩, hp0, hp1, hq0, hq1,
        (witnessTwoBlockPartition_mem (by omega)).2, hp_eq, hq_eq, hab, hsel⟩)
  exact ⟨tendsto_integral_sbmPosterior_compl_ch (a := fun _ ↦ 400) (b := fun _ ↦ 4)
      (hev.mono fun n ⟨hn, _, _, _, _, hp_eq, hq_eq, hab, _, hsel⟩ ↦
        ⟨le_rfl, by nlinarith, isStandardSbmPrior_two_of_hier_or_unif (by omega) (hπ n),
          Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩, (witnessTwoBlockPartition_mem (by omega)).1,
          by norm_num, by norm_num, hp_eq, hq_eq, hab, hsel⟩),
    recoversExactly_sbmMapEstimator_ch (a := fun _ ↦ 400) (b := fun _ ↦ 4)
      (hev.mono fun n ⟨hn, hp0, hp1, hq0, hq1, hp_eq, hq_eq, hab, hpt, _⟩ ↦
        ⟨le_rfl, by nlinarith, isStandardSbmPrior_two_of_hier_or_unif (by omega) (hπ n),
          Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩, (witnessTwoBlockPartition_mem (by omega)).1,
          hp0, hp1, hq0, hq1, hp_eq, hq_eq, hab, hpt⟩),
    tendsto_prob_mem_credibleSet_ch (a := fun _ ↦ 400) (b := fun _ ↦ 4) (α := fun _ ↦ 1 / 20)
      (hev.mono fun n ⟨hn, hp0, hp1, hq0, hq1, hp_eq, hq_eq, hab, hpt, _⟩ ↦ by
        have hπn := isStandardSbmPrior_two_of_hier_or_unif (by omega) (hπ n)
        exact ⟨le_rfl, by nlinarith, hπn, Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩,
          (witnessTwoBlockPartition_mem (by omega)).1, hp0, hp1, hq0, hq1,
          hp_eq, hq_eq, hab, hpt, by norm_num, fun G ↦
            one_sub_le_sbmPosterior_sbmModalCredibleSet hπn.isPositivePriorOn hp0 hp1 hq0 hq1
              (by norm_num) G⟩) hlim_cred,
    tendsto_erdosRenyi_typeI_ch (a := fun _ ↦ 400) (b := fun _ ↦ 4)
      (hev.mono fun n ⟨hn, hp0, hp1, hq0, hq1, hp_eq, hq_eq, hab, _, hsel⟩ ↦
        ⟨le_rfl, by nlinarith, isStandardSbmPrior_two_of_hier_or_unif (by omega) (hπ n),
          hp0, hp1, hq0, hq1, hp_eq, hq_eq, hab, hsel⟩),
    hodds.1, hodds.2⟩

/-- Concrete intended-domain Kesten–Stigum SBM witness (`L = 2`, `c = 400`, `d = 4`, balanced
`2`-block partitions on `SimpleGraph (Fin n)`, and both `sbmHierarchicalPrior` and
`sbmUniformPrior`) simultaneously inhabiting class selection, consistent posterior-odds testing,
and the `(1 / 14)` product-absorption bound for all `n ≥ 22`. -/
theorem nonvacuous_ks_sbm_selection_and_testing :
    ∃ (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))) (p q : ℕ → unitInterval),
      (∀ n : ℕ, 22 ≤ n →
        (400 : ℝ) * 4 / (4 * (n : ℝ)) ≤ (1 / 14 : ℝ) * (√(400 : ℝ) - √(4 : ℝ)) ^ 2) ∧
      (∀ᶠ n in atTop, (p n : ℝ) = 400 / (n : ℝ) ∧ (q n : ℝ) = 4 / (n : ℝ)) ∧
      (∀ n, 16 ≤ n → P₀ n ∈ thetaAtLevel n (balancedClassSizes n 2) 2 ∧
        P₀ n ∈ thetaTotal n (balancedClassSizes n 2) \ thetaAtLevel n (balancedClassSizes n 2) 1) ∧
      ∀ π : ∀ n, Finpartition (Finset.univ : Finset (Fin n)) → ℝ,
        (∀ n, π n = sbmHierarchicalPrior n (balancedClassSizes n 2) ∨
          π n = sbmUniformPrior n (balancedClassSizes n 2)) →
        Tendsto (fun n ↦ ∫ G, sbmPosterior (π n) (p n) (q n)
          (thetaAtLevel n (balancedClassSizes n 2) 2 : Set _)ᶜ G
          ∂(sbmMeasure (p n) (q n) (P₀ n))) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (G(Fin n, p n)).real
          {G | 1 < sbmLevelOdds n (balancedClassSizes n 2) (π n) (p n) (q n) 1 G}) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real
          {G | sbmLevelOdds n (balancedClassSizes n 2) (π n) (p n) (q n) 1 G < 1}) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real
          {G | 1 < sbmLevelOdds n (balancedClassSizes n 2) (π n) (p n) (q n) 1 G})
          atTop (𝓝 1) := by
  let p : ℕ → unitInterval := fun n ↦ clampUnitInterval (400 / (n : ℝ))
  let q : ℕ → unitInterval := fun n ↦ clampUnitInterval (4 / (n : ℝ))
  have h14 : ∀ n : ℕ, 22 ≤ n →
      (400 : ℝ) * 4 / (4 * (n : ℝ)) ≤ (1 / 14 : ℝ) * (√(400 : ℝ) - √(4 : ℝ)) ^ 2 := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := mod_cast (by omega : 0 < n)
    rw [sq_sqrt_four_hundred_sub_four, div_le_iff₀ (by positivity)]
    linarith [show (22 : ℝ) ≤ n from mod_cast hn]
  have hev : ∀ᶠ n : ℕ in atTop, 401 ≤ n ∧
      0 < (p n : ℝ) ∧ (p n : ℝ) < 1 ∧ 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 ∧
      (p n : ℝ) = 400 / (n : ℝ) ∧ (q n : ℝ) = 4 / (n : ℝ) ∧
      (400 : ℝ) * 4 / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√(400 : ℝ) - √(4 : ℝ)) ^ 2 ∧
      48 * (2 : ℝ) ^ 2 * Real.log (2 : ℝ) ≤ (√(400 : ℝ) - √(4 : ℝ)) ^ 2 := by
    rw [eventually_atTop]; refine ⟨401, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := mod_cast (by omega : 0 < n)
    have hn401 : (401 : ℝ) ≤ n := mod_cast hn
    obtain ⟨hp_eq, hp0, hp1⟩ := clampUnitInterval_coe_of_mem_Ioo (400 / (n : ℝ)) (by positivity)
      ((div_lt_one hn_pos).mpr (by linarith))
    obtain ⟨hq_eq, hq0, hq1⟩ := clampUnitInterval_coe_of_mem_Ioo (4 / (n : ℝ)) (by positivity)
      ((div_lt_one hn_pos).mpr (by linarith))
    have hcd : (400 : ℝ) * 4 / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√(400 : ℝ) - √(4 : ℝ)) ^ 2 :=
      (h14 n (by omega)).trans (by rw [sq_sqrt_four_hundred_sub_four]; norm_num)
    exact ⟨hn, hp0, hp1, hq0, hq1, hp_eq, hq_eq, hcd,
      by rw [sq_sqrt_four_hundred_sub_four]; linarith [Real.log_le_sub_one_of_pos two_pos]⟩
  refine ⟨witnessTwoBlockPartition, p, q, h14,
    hev.mono fun _ hn ↦ ⟨hn.2.2.2.2.2.1, hn.2.2.2.2.2.2.1⟩,
    fun _ hn ↦ witnessTwoBlockPartition_mem hn, fun π hπ ↦ ?_⟩
  have hodds := tendsto_sbmLevelOdds_typeII_and_power_ks (L := fun _ ↦ 2) (ℓ₀ := fun _ ↦ 1)
    (c := fun _ ↦ 400) (d := fun _ ↦ 4) (P₀ := witnessTwoBlockPartition)
    (hev.mono fun n ⟨hn, hp0, hp1, hq0, hq1, hp_eq, hq_eq, hcd, hcond⟩ ↦
      ⟨le_rfl, by nlinarith, isStandardSbmPrior_two_of_hier_or_unif (by omega) (hπ n),
        Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩, hp0, hp1, hq0, hq1,
        (witnessTwoBlockPartition_mem (by omega)).2, hp_eq, hq_eq, hcd, hcond⟩)
  exact ⟨tendsto_integral_sbmPosterior_compl_ks (c := fun _ ↦ 400) (d := fun _ ↦ 4)
      (hev.mono fun n ⟨hn, _, _, _, _, hp_eq, hq_eq, hcd, hcond⟩ ↦
        ⟨le_rfl, by nlinarith, isStandardSbmPrior_two_of_hier_or_unif (by omega) (hπ n),
          Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩, (witnessTwoBlockPartition_mem (by omega)).1,
          by norm_num, by norm_num, hp_eq, hq_eq, hcd, hcond⟩),
    tendsto_erdosRenyi_typeI_ks (c := fun _ ↦ 400) (d := fun _ ↦ 4)
      (hev.mono fun n ⟨hn, hp0, hp1, hq0, hq1, hp_eq, hq_eq, hcd, hcond⟩ ↦
        ⟨le_rfl, by nlinarith, isStandardSbmPrior_two_of_hier_or_unif (by omega) (hπ n),
          hp0, hp1, hq0, hq1, hp_eq, hq_eq, hcd, hcond⟩),
    hodds.1, hodds.2⟩

end JointNonVacuityWitnesses

end Papers.arxiv_2005_01362
