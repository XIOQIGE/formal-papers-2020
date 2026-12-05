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

public import Papers.arxiv_2005_01362.BalancedPartitions
public import Papers.arxiv_2005_01362.DiscrepancyBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Order.Basic

/-!
# Model Selection for the Number of Communities Across Density Regimes

This module formalizes Section 3 of van Waaij and Kleijn (`arXiv:2005.01362v1`) under standard Lean
axioms, proving finite-sample and asymptotic posterior contraction onto the true number of
communities $\Theta_{n,\ell_0}$ in the planted multi-section stochastic block model across general
ordered block-size hierarchies, hierarchical and uniform priors, balanced class-size families, and
the dense, Chernoff–Hellinger, and Kesten–Stigum sparsity phases.

## Main declarations

- `Papers.arxiv_2005_01362.integral_sbmPosterior_thetaAtLevel_le` and
  `Papers.arxiv_2005_01362.integral_sbmPosterior_compl_thetaAtLevel_le`.
- `Papers.arxiv_2005_01362.sbmHierarchicalPrior`, `Papers.arxiv_2005_01362.sbmUniformPrior`,
  `Papers.arxiv_2005_01362.IsStandardSbmPrior`, and
  `Papers.arxiv_2005_01362.integral_sbmPosterior_thetaAtLevel_le_of_isStandardSbmPrior`.
- `Papers.arxiv_2005_01362.integral_sbmPosterior_balancedClassSizes_le` and
  `Papers.arxiv_2005_01362.bernoulliHellingerAffinity_rpow_le_exp_of_sq_sqrt`.
- `Papers.arxiv_2005_01362.integral_sbmPosterior_thetaAtLevel_dense_le`,
  `Papers.arxiv_2005_01362.tendsto_integral_sbmPosterior_compl_dense`,
  `Papers.arxiv_2005_01362.integral_sbmPosterior_thetaAtLevel_ch_le`,
  `Papers.arxiv_2005_01362.tendsto_integral_sbmPosterior_compl_ch`,
  `Papers.arxiv_2005_01362.integral_sbmPosterior_thetaAtLevel_ks_le`, and
  `Papers.arxiv_2005_01362.tendsto_integral_sbmPosterior_compl_ks`.

## Source correspondence

- `hierarchicalprior.tex`: Section 3 (Proposition 3.1, Equation (4)) and Section 3.1
  (Examples 3.2–3.6, Equations (6)–(8), (12), and (13)).
-/

public section

namespace Papers.arxiv_2005_01362

open Finset Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped Topology

/-! ### 1. General posterior contraction onto the true number of classes -/

section GeneralSelection

variable {n ℓ₀ ℓ : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
  {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
  {P₀ : Finpartition (Finset.univ : Finset (Fin n))}

private lemma integral_sbmMeasure_sum {ι : Type*} (s : Finset ι)
    (f : ι → SimpleGraph (Fin n) → ℝ) (p q : unitInterval)
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) :
    ∫ G, (∑ i ∈ s, f i G) ∂(sbmMeasure p q P₀) = ∑ i ∈ s, ∫ G, f i G ∂(sbmMeasure p q P₀) := by
  simp_rw [integral_sbmMeasure, Finset.mul_sum]; exact Finset.sum_comm

private lemma thetaTotal_sdiff_thetaAtLevel_eq_biUnion
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) (ℓ₀ : ℕ) :
    thetaTotal n M \ thetaAtLevel n M ℓ₀ =
      ((activeLevels n M).erase ℓ₀).biUnion (thetaAtLevel n M) := by
  ext P; simp only [Finset.mem_sdiff, mem_thetaTotal_iff, Finset.mem_biUnion, Finset.mem_erase]
  refine ⟨fun ⟨⟨ℓ, hℓ, hP⟩, hnot⟩ ↦ ⟨ℓ, ⟨fun hEq ↦ hnot (hEq ▸ hP), hℓ⟩, hP⟩, ?_⟩
  exact fun ⟨ℓ, ⟨hne, hℓ⟩, hP⟩ ↦
    ⟨⟨ℓ, hℓ, hP⟩, Finset.disjoint_left.mp (disjoint_thetaAtLevel hM hne) hP⟩

private lemma sbmPosterior_sdiff_thetaAtLevel_eq_sum
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    (π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ) (p q : unitInterval)
    (ℓ₀ : ℕ) (G : SimpleGraph (Fin n)) :
    sbmPosterior π p q ((thetaTotal n M \ thetaAtLevel n M ℓ₀ : Finset _) : Set _) G =
      ∑ ℓ ∈ (activeLevels n M).erase ℓ₀, sbmPosterior π p q (thetaAtLevel n M ℓ : Set _) G := by
  have hdisj : (((activeLevels n M).erase ℓ₀ : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun ℓ ↦ (thetaAtLevel n M ℓ : Set (Finpartition (Finset.univ : Finset (Fin n))))) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_coe.mpr (disjoint_thetaAtLevel hM hne)
  rw [thetaTotal_sdiff_thetaAtLevel_eq_biUnion hM ℓ₀, Finset.coe_biUnion]
  exact sbmPosterior_biUnion ((activeLevels n M).erase ℓ₀) _ hdisj π p q G

/-- Under a positive prior on `thetaTotal n M`, `sbmPosterior` on `(thetaAtLevel n M ℓ₀ : Set _)ᶜ`
equals `sbmPosterior` on `thetaTotal n M \ thetaAtLevel n M ℓ₀`. -/
theorem sbmPosterior_compl_thetaAtLevel_eq (hπ : IsPositivePriorOn (thetaTotal n M) π)
    (p q : unitInterval) (ℓ₀ : ℕ) (G : SimpleGraph (Fin n)) :
    sbmPosterior π p q (thetaAtLevel n M ℓ₀ : Set _)ᶜ G =
      sbmPosterior π p q ((thetaTotal n M \ thetaAtLevel n M ℓ₀ : Finset _) : Set _) G := by
  rw [Finset.coe_sdiff]; exact sbmPosterior_compl_eq_sdiff_thetaTotal hπ p q _ G

/-- Expected posterior mass on `(thetaAtLevel n M ℓ₀ : Set _)ᶜ` equals that on
`thetaTotal n M \ thetaAtLevel n M ℓ₀` whenever `π` is supported on `thetaTotal n M`. -/
theorem integral_sbmPosterior_compl_thetaAtLevel_eq (hπ : IsPositivePriorOn (thetaTotal n M) π)
    (p q : unitInterval) (ℓ₀ : ℕ) (P₀ : Finpartition (Finset.univ : Finset (Fin n))) :
    ∫ G, sbmPosterior π p q (thetaAtLevel n M ℓ₀ : Set _)ᶜ G ∂(sbmMeasure p q P₀) =
      ∫ G, sbmPosterior π p q ((thetaTotal n M \ thetaAtLevel n M ℓ₀ : Finset _) : Set _) G
        ∂(sbmMeasure p q P₀) :=
  integral_congr_ae (ae_of_all _ (sbmPosterior_compl_thetaAtLevel_eq hπ p q ℓ₀))

/-- Expected posterior mass upper bound on an incorrect class-count model `thetaAtLevel n M ℓ`
(`ℓ ≠ ℓ₀`) under `IsOrderedBlockSizes` and `IsPositivePriorOn`. -/
theorem integral_sbmPosterior_thetaAtLevel_le (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    (hord : IsOrderedBlockSizes n M) (hπ : IsPositivePriorOn (thetaTotal n M) π)
    (h₀ : ℓ₀ ∈ activeLevels n M) (hℓ : ℓ ∈ activeLevels n M) (hne : ℓ ≠ ℓ₀)
    (hP₀ : P₀ ∈ thetaAtLevel n M ℓ₀) (p q : unitInterval) :
    ∫ G, sbmPosterior π p q (thetaAtLevel n M ℓ : Set _) G ∂(sbmMeasure p q P₀) ≤
      2 * max ((∑ P ∈ thetaAtLevel n M ℓ, π P) / π P₀) ((thetaAtLevel n M ℓ).card : ℝ) *
        bernoulliHellingerAffinity p q ^
          ((1 / 2 : ℝ) * (n : ℝ) *
            ((minClassSize M (min ℓ₀ ℓ) (min_mem_activeLevels h₀ hℓ) : ℝ) -
              (maxClassSize M (max ℓ₀ ℓ) (max_mem_activeLevels h₀ hℓ) : ℝ))) := by
  have hsub : thetaAtLevel n M ℓ ⊆ (thetaTotal n M).erase P₀ := fun P hP ↦
    Finset.mem_erase.mpr
      ⟨fun hEq ↦ Finset.disjoint_left.mp (disjoint_thetaAtLevel hM hne) hP (hEq ▸ hP₀),
        thetaAtLevel_subset_thetaTotal hℓ hP⟩
  have hgap : (maxClassSize M (max ℓ₀ ℓ) (max_mem_activeLevels h₀ hℓ) : ℝ) ≤
      (minClassSize M (min ℓ₀ ℓ) (min_mem_activeLevels h₀ hℓ) : ℝ) := by
    exact_mod_cast maxClassSize_max_le_minClassSize_min_of_isOrdered hord h₀ hℓ hne.symm
  have hB : 0 ≤ (1 / 2 : ℝ) * (n : ℝ) *
      ((minClassSize M (min ℓ₀ ℓ) (min_mem_activeLevels h₀ hℓ) : ℝ) -
        (maxClassSize M (max ℓ₀ ℓ) (max_mem_activeLevels h₀ hℓ) : ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (sub_nonneg.mpr hgap)
  exact integral_sbmPosterior_le_of_nonneg_discrepancy_ge hπ
    (thetaAtLevel_subset_thetaTotal h₀ hP₀) hsub p q hB
    fun P hP ↦ card_sameToDiff_union_diffToSame_ge hM h₀ hℓ hP₀ hP

/-- Expected posterior mass upper bound on `thetaTotal n M \ thetaAtLevel n M ℓ₀` obtained by
summing the wrong-level Hellinger bounds over all active `ℓ ≠ ℓ₀`. -/
theorem integral_sbmPosterior_compl_thetaAtLevel_le (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    (hord : IsOrderedBlockSizes n M) (hπ : IsPositivePriorOn (thetaTotal n M) π)
    (h₀ : ℓ₀ ∈ activeLevels n M) (hP₀ : P₀ ∈ thetaAtLevel n M ℓ₀) (p q : unitInterval) :
    ∫ G, sbmPosterior π p q ((thetaTotal n M \ thetaAtLevel n M ℓ₀ : Finset _) : Set _) G
        ∂(sbmMeasure p q P₀) ≤
      ∑ ℓ ∈ ((activeLevels n M).erase ℓ₀).attach,
        2 * max ((∑ P ∈ thetaAtLevel n M ℓ.1, π P) / π P₀) ((thetaAtLevel n M ℓ.1).card : ℝ) *
          bernoulliHellingerAffinity p q ^
            ((1 / 2 : ℝ) * (n : ℝ) *
              ((minClassSize M (min ℓ₀ ℓ.1)
                  (min_mem_activeLevels h₀ (Finset.mem_of_mem_erase ℓ.2)) : ℝ) -
                (maxClassSize M (max ℓ₀ ℓ.1)
                  (max_mem_activeLevels h₀ (Finset.mem_of_mem_erase ℓ.2)) : ℝ))) := by
  simp_rw [sbmPosterior_sdiff_thetaAtLevel_eq_sum hM π p q ℓ₀]
  rw [integral_sbmMeasure_sum, ← Finset.sum_attach]
  exact Finset.sum_le_sum fun ℓ _ ↦ integral_sbmPosterior_thetaAtLevel_le hM hord hπ h₀
    (Finset.mem_of_mem_erase ℓ.2) (Finset.ne_of_mem_erase ℓ.2) hP₀ p q

private lemma integral_sbmPosterior_sdiff_le_of_forall
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) {p q : unitInterval} {B : ℝ}
    (hB : ∀ ℓ ∈ activeLevels n M, ℓ ≠ ℓ₀ →
      ∫ G, sbmPosterior π p q (thetaAtLevel n M ℓ : Set _) G ∂(sbmMeasure p q P₀) ≤ B) :
    ∫ G, sbmPosterior π p q ((thetaTotal n M \ thetaAtLevel n M ℓ₀ : Finset _) : Set _) G
        ∂(sbmMeasure p q P₀) ≤ (((activeLevels n M).erase ℓ₀).card : ℝ) * B := by
  simp_rw [sbmPosterior_sdiff_thetaAtLevel_eq_sum hM π p q ℓ₀]; rw [integral_sbmMeasure_sum]
  refine (Finset.sum_le_sum fun ℓ hℓ ↦
    hB ℓ (Finset.mem_of_mem_erase hℓ) (Finset.ne_of_mem_erase hℓ)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]

end GeneralSelection

/-! ### 2. Hierarchical and uniform SBM priors -/

section StandardPriors

/-- Hierarchical SBM prior uniform over `activeLevels n M` and conditionally uniform on each
`thetaAtLevel n M ℓ`. -/
noncomputable def sbmHierarchicalPrior (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ)) :
    Finpartition (Finset.univ : Finset (Fin n)) → ℝ :=
  hierarchicalPriorOn (activeLevels n M) (thetaAtLevel n M) (fun P ↦ P.parts.card)

/-- Definitional unfolding of `sbmHierarchicalPrior`. -/
theorem sbmHierarchicalPrior_def (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ)) :
    sbmHierarchicalPrior n M =
      hierarchicalPriorOn (activeLevels n M) (thetaAtLevel n M) (fun P ↦ P.parts.card) := by rfl

/-- Uniform SBM prior assigning mass `1 / |thetaTotal n M|` on `thetaTotal n M`. -/
noncomputable def sbmUniformPrior (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ)) :
    Finpartition (Finset.univ : Finset (Fin n)) → ℝ :=
  uniformPriorOn (thetaTotal n M)

/-- Definitional unfolding of `sbmUniformPrior`. -/
theorem sbmUniformPrior_def (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ)) :
    sbmUniformPrior n M = uniformPriorOn (thetaTotal n M) := by rfl

/-- Structural prior predicate shared by `sbmHierarchicalPrior` and `sbmUniformPrior`: `π` is a
positive prior on `thetaTotal n M`, constant on each level `thetaAtLevel n M ℓ`, and satisfies
`π(thetaAtLevel n M ℓ) / π(P₀) ≤ max_{ℓ'} |thetaAtLevel n M ℓ'|` across active levels. -/
def IsStandardSbmPrior (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ))
    (π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ) : Prop :=
  IsPositivePriorOn (thetaTotal n M) π ∧
  (∀ ℓ ∈ activeLevels n M, ∀ P ∈ thetaAtLevel n M ℓ, ∀ Q ∈ thetaAtLevel n M ℓ, π P = π Q) ∧
  (∀ ℓ₀ ∈ activeLevels n M, ∀ P₀ ∈ thetaAtLevel n M ℓ₀, ∀ ℓ ∈ activeLevels n M,
    (∑ P ∈ thetaAtLevel n M ℓ, π P) / π P₀ ≤
      (((activeLevels n M).sup fun ℓ' ↦ (thetaAtLevel n M ℓ').card : ℕ) : ℝ))

/-- Definitional unfolding of `IsStandardSbmPrior`. -/
theorem isStandardSbmPrior_def (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ))
    (π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ) :
    IsStandardSbmPrior n M π = (IsPositivePriorOn (thetaTotal n M) π ∧
      (∀ ℓ ∈ activeLevels n M, ∀ P ∈ thetaAtLevel n M ℓ, ∀ Q ∈ thetaAtLevel n M ℓ, π P = π Q) ∧
      (∀ ℓ₀ ∈ activeLevels n M, ∀ P₀ ∈ thetaAtLevel n M ℓ₀, ∀ ℓ ∈ activeLevels n M,
        (∑ P ∈ thetaAtLevel n M ℓ, π P) / π P₀ ≤
          (((activeLevels n M).sup fun ℓ' ↦ (thetaAtLevel n M ℓ').card : ℕ) : ℝ))) := by rfl

section PriorProperties

variable {n ℓ₀ ℓ : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
  {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
  {P₀ P Q : Finpartition (Finset.univ : Finset (Fin n))}

/-- Evaluation of `sbmHierarchicalPrior n M` on `P ∈ thetaAtLevel n M ℓ` for active `ℓ`. -/
theorem sbmHierarchicalPrior_of_mem (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    (hℓ : ℓ ∈ activeLevels n M) (hP : P ∈ thetaAtLevel n M ℓ) :
    sbmHierarchicalPrior n M P =
      1 / (((activeLevels n M).card : ℝ) * ((thetaAtLevel n M ℓ).card : ℝ)) :=
  hierarchicalPriorOn_of_mem hℓ hP (card_parts_of_mem_thetaAtLevel hM hP)

/-- `sbmHierarchicalPrior n M` is a positive prior on `thetaTotal n M` when `activeLevels n M` is
nonempty. -/
theorem isPositivePriorOn_sbmHierarchicalPrior (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    (hL : (activeLevels n M).Nonempty) :
    IsPositivePriorOn (thetaTotal n M) (sbmHierarchicalPrior n M) :=
  isPositivePriorOn_hierarchicalPriorOn (activeLevels n M) (thetaAtLevel n M)
    (fun P ↦ P.parts.card) (fun _ ↦ mem_thetaTotal_iff) hL (fun _ hℓ ↦ nonempty_thetaAtLevel hM hℓ)
    (fun _ _ _ _ hne ↦ disjoint_thetaAtLevel hM hne)
    (fun _ _ _ hP ↦ card_parts_of_mem_thetaAtLevel hM hP)

/-- Evaluation of `sbmUniformPrior n M` on `P ∈ thetaTotal n M`. -/
theorem sbmUniformPrior_of_mem (hP : P ∈ thetaTotal n M) :
    sbmUniformPrior n M P = 1 / ((thetaTotal n M).card : ℝ) :=
  uniformPriorOn_of_mem hP

/-- `sbmUniformPrior n M` is a positive prior on `thetaTotal n M` when `activeLevels n M` is
nonempty. -/
theorem isPositivePriorOn_sbmUniformPrior (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    (hL : (activeLevels n M).Nonempty) :
    IsPositivePriorOn (thetaTotal n M) (sbmUniformPrior n M) := by
  obtain ⟨ℓ, hℓ⟩ := hL; obtain ⟨P, hP⟩ := nonempty_thetaAtLevel hM hℓ
  exact isPositivePriorOn_uniformPriorOn (thetaTotal n M) ⟨P, thetaAtLevel_subset_thetaTotal hℓ hP⟩

@[simp, grind =]
theorem isStandardSbmPrior_iff :
    IsStandardSbmPrior n M π ↔ IsPositivePriorOn (thetaTotal n M) π ∧
      (∀ ℓ ∈ activeLevels n M, ∀ P ∈ thetaAtLevel n M ℓ, ∀ Q ∈ thetaAtLevel n M ℓ, π P = π Q) ∧
      (∀ ℓ₀ ∈ activeLevels n M, ∀ P₀ ∈ thetaAtLevel n M ℓ₀, ∀ ℓ ∈ activeLevels n M,
        (∑ P ∈ thetaAtLevel n M ℓ, π P) / π P₀ ≤
          (((activeLevels n M).sup fun ℓ' ↦ (thetaAtLevel n M ℓ').card : ℕ) : ℝ)) := by rfl

/-- Every `IsStandardSbmPrior` is a positive prior on `thetaTotal n M`. -/
theorem IsStandardSbmPrior.isPositivePriorOn (hπ : IsStandardSbmPrior n M π) :
    IsPositivePriorOn (thetaTotal n M) π := hπ.1

/-- An `IsStandardSbmPrior` assigns equal mass to any two partitions at the same active level. -/
theorem IsStandardSbmPrior.eq_on_level (hπ : IsStandardSbmPrior n M π)
    (hℓ : ℓ ∈ activeLevels n M) (hP : P ∈ thetaAtLevel n M ℓ) (hQ : Q ∈ thetaAtLevel n M ℓ) :
    π P = π Q := hπ.2.1 ℓ hℓ P hP Q hQ

/-- Within any active level, `π P / π Q ≤ 1` for an `IsStandardSbmPrior`. -/
theorem IsStandardSbmPrior.div_le_one_on_level (hπ : IsStandardSbmPrior n M π)
    (hℓ : ℓ ∈ activeLevels n M) (hP : P ∈ thetaAtLevel n M ℓ) (hQ : Q ∈ thetaAtLevel n M ℓ) :
    π P / π Q ≤ 1 := by
  have hQ_pos := (isPositivePriorOn_iff.mp hπ.1).1 Q (thetaAtLevel_subset_thetaTotal hℓ hQ)
  rw [hπ.eq_on_level hℓ hP hQ, div_self hQ_pos.ne']

/-- Cross-level prior ratio bound for `IsStandardSbmPrior`. -/
theorem IsStandardSbmPrior.level_ratio_le_sup (hπ : IsStandardSbmPrior n M π)
    (h₀ : ℓ₀ ∈ activeLevels n M) (hP₀ : P₀ ∈ thetaAtLevel n M ℓ₀) (hℓ : ℓ ∈ activeLevels n M) :
    (∑ P ∈ thetaAtLevel n M ℓ, π P) / π P₀ ≤
      (((activeLevels n M).sup fun ℓ' ↦ (thetaAtLevel n M ℓ').card : ℕ) : ℝ) :=
  hπ.2.2 ℓ₀ h₀ P₀ hP₀ ℓ hℓ

/-- `sbmHierarchicalPrior n M` satisfies `IsStandardSbmPrior n M` when `activeLevels n M` is
nonempty. -/
theorem isStandardSbmPrior_sbmHierarchicalPrior (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    (hL : (activeLevels n M).Nonempty) : IsStandardSbmPrior n M (sbmHierarchicalPrior n M) := by
  refine ⟨isPositivePriorOn_sbmHierarchicalPrior hM hL, fun ℓ hℓ P hP Q hQ ↦ ?_,
    fun ℓ₀ h₀ P₀ hP₀ ℓ hℓ ↦ ?_⟩
  · rw [sbmHierarchicalPrior_of_mem hM hℓ hP, sbmHierarchicalPrior_of_mem hM hℓ hQ]
  · have hL_ne : ((activeLevels n M).card : ℝ) ≠ 0 := by exact_mod_cast hL.card_pos.ne'
    have hT_ne : ((thetaAtLevel n M ℓ).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (nonempty_thetaAtLevel hM hℓ).card_pos.ne'
    have hT0_ne : ((thetaAtLevel n M ℓ₀).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (nonempty_thetaAtLevel hM h₀).card_pos.ne'
    have hsum : ∑ P ∈ thetaAtLevel n M ℓ, sbmHierarchicalPrior n M P =
        1 / ((activeLevels n M).card : ℝ) := by
      rw [Finset.sum_congr rfl fun P hP ↦ sbmHierarchicalPrior_of_mem hM hℓ hP, Finset.sum_const,
        nsmul_eq_mul]; field_simp [hL_ne, hT_ne]
    rw [hsum, sbmHierarchicalPrior_of_mem hM h₀ hP₀,
      show (1 / ((activeLevels n M).card : ℝ)) /
        (1 / (((activeLevels n M).card : ℝ) * ((thetaAtLevel n M ℓ₀).card : ℝ))) =
        ((thetaAtLevel n M ℓ₀).card : ℝ) by field_simp [hL_ne, hT0_ne]]
    exact_mod_cast Finset.le_sup (f := fun ℓ' ↦ (thetaAtLevel n M ℓ').card) h₀

/-- `sbmUniformPrior n M` satisfies `IsStandardSbmPrior n M` when `activeLevels n M` is nonempty. -/
theorem isStandardSbmPrior_sbmUniformPrior (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    (hL : (activeLevels n M).Nonempty) : IsStandardSbmPrior n M (sbmUniformPrior n M) := by
  refine ⟨isPositivePriorOn_sbmUniformPrior hM hL, fun ℓ hℓ P hP Q hQ ↦ ?_,
    fun ℓ₀ h₀ P₀ hP₀ ℓ hℓ ↦ ?_⟩
  · rw [sbmUniformPrior_of_mem (thetaAtLevel_subset_thetaTotal hℓ hP),
      sbmUniformPrior_of_mem (thetaAtLevel_subset_thetaTotal hℓ hQ)]
  · have hP0_tot : P₀ ∈ thetaTotal n M := thetaAtLevel_subset_thetaTotal h₀ hP₀
    have htot_ne : ((thetaTotal n M).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨P₀, hP0_tot⟩).ne'
    have hsum : ∑ P ∈ thetaAtLevel n M ℓ, sbmUniformPrior n M P =
        ((thetaAtLevel n M ℓ).card : ℝ) / ((thetaTotal n M).card : ℝ) := by
      rw [Finset.sum_congr rfl fun P hP ↦
        sbmUniformPrior_of_mem (thetaAtLevel_subset_thetaTotal hℓ hP), Finset.sum_const,
        nsmul_eq_mul, mul_one_div]
    rw [hsum, sbmUniformPrior_of_mem hP0_tot,
      show (((thetaAtLevel n M ℓ).card : ℝ) / ((thetaTotal n M).card : ℝ)) /
        (1 / ((thetaTotal n M).card : ℝ)) = ((thetaAtLevel n M ℓ).card : ℝ) by field_simp [htot_ne]]
    exact_mod_cast Finset.le_sup (f := fun ℓ' ↦ (thetaAtLevel n M ℓ').card) hℓ

/-- Expected wrong-level posterior upper bound under any `IsStandardSbmPrior`, replacing the prior
odds factor by `max_{ℓ' ∈ activeLevels n M} |thetaAtLevel n M ℓ'|`. -/
theorem integral_sbmPosterior_thetaAtLevel_le_of_isStandardSbmPrior
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) (hord : IsOrderedBlockSizes n M)
    (hπ : IsStandardSbmPrior n M π)
    (h₀ : ℓ₀ ∈ activeLevels n M) (hℓ : ℓ ∈ activeLevels n M) (hne : ℓ ≠ ℓ₀)
    (hP₀ : P₀ ∈ thetaAtLevel n M ℓ₀) (p q : unitInterval) :
    ∫ G, sbmPosterior π p q (thetaAtLevel n M ℓ : Set _) G ∂(sbmMeasure p q P₀) ≤
      2 * (((activeLevels n M).sup fun ℓ' ↦ (thetaAtLevel n M ℓ').card : ℕ) : ℝ) *
        bernoulliHellingerAffinity p q ^
          ((1 / 2 : ℝ) * (n : ℝ) *
            ((minClassSize M (min ℓ₀ ℓ) (min_mem_activeLevels h₀ hℓ) : ℝ) -
              (maxClassSize M (max ℓ₀ ℓ) (max_mem_activeLevels h₀ hℓ) : ℝ))) := by
  refine (integral_sbmPosterior_thetaAtLevel_le hM hord hπ.isPositivePriorOn h₀ hℓ hne hP₀
    p q).trans ?_
  have hmax : max ((∑ P ∈ thetaAtLevel n M ℓ, π P) / π P₀) ((thetaAtLevel n M ℓ).card : ℝ) ≤
      (((activeLevels n M).sup fun ℓ' ↦ (thetaAtLevel n M ℓ').card : ℕ) : ℝ) :=
    max_le (hπ.level_ratio_le_sup h₀ hP₀ hℓ)
      (by exact_mod_cast Finset.le_sup (f := fun ℓ' ↦ (thetaAtLevel n M ℓ').card) hℓ)
  exact mul_le_mul_of_nonneg_right (by linarith)
    (Real.rpow_nonneg (bernoulliHellingerAffinity_nonneg p q) _)

end PriorProperties

end StandardPriors

/-! ### 3. Posterior contraction for the balanced class-size family -/

section BalancedModel

private lemma bernoulliHellingerAffinity_rpow_anti (p q : unitInterval) {A B : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) :
    bernoulliHellingerAffinity p q ^ B ≤ bernoulliHellingerAffinity p q ^ A := by
  rcases (bernoulliHellingerAffinity_nonneg p q).eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (hA.trans_le hAB).ne', Real.zero_rpow hA.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hpos (bernoulliHellingerAffinity_le_one p q) hAB

private lemma cast_sup_nat_le {α : Type*} (s : Finset α) (f : α → ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x ∈ s, (f x : ℝ) ≤ B) : ((s.sup f : ℕ) : ℝ) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert a t _ ih =>
    rw [Finset.sup_insert]; rcases le_total (f a) (t.sup f) with h | h
    · rw [sup_eq_right.mpr h]; exact ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    · rw [sup_eq_left.mpr h]; exact hf a (Finset.mem_insert_self a t)

/-- Expected posterior mass upper bound $\exp(2 n \log L) \, \rho(p, q)^{n^2 / (4 L^2)}$ on a
wrong class-count level `ℓ ≠ ℓ₀` in `balancedClassSizes n L` when `2 ≤ L` and `4 * L ^ 2 ≤ n`. -/
theorem integral_sbmPosterior_balancedClassSizes_le {n L ℓ₀ ℓ : ℕ} (hL : 2 ≤ L)
    (hLn : 4 * L ^ 2 ≤ n) {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π)
    (h₀ : ℓ₀ ∈ Finset.Icc 1 L) (hℓ : ℓ ∈ Finset.Icc 1 L) (hne : ℓ ≠ ℓ₀)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))}
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀) (p q : unitInterval) :
    ∫ G, sbmPosterior π p q (thetaAtLevel n (balancedClassSizes n L) ℓ : Set _) G
        ∂(sbmMeasure p q P₀) ≤
      Real.exp (2 * (n : ℝ) * Real.log (L : ℝ)) *
        bernoulliHellingerAffinity p q ^ ((n : ℝ) ^ 2 / (4 * (L : ℝ) ^ 2)) := by
  have hL1 : 1 ≤ L := by omega
  have hn4 : 4 ≤ n := by nlinarith
  have hact := activeLevels_balancedClassSizes_eq hL1 hLn
  have h₀' : ℓ₀ ∈ activeLevels n (balancedClassSizes n L) := hact ▸ h₀
  have hℓ' : ℓ ∈ activeLevels n (balancedClassSizes n L) := hact ▸ hℓ
  refine (integral_sbmPosterior_thetaAtLevel_le_of_isStandardSbmPrior
    (fun _ _ hm ↦ isClassSizeVector_of_mem_balancedClassSizes hm)
    (isOrderedBlockSizes_balancedClassSizes n L hL1) hπ h₀' hℓ' hne hP₀ p q).trans ?_
  have hsup := cast_sup_nat_le (activeLevels n (balancedClassSizes n L))
    (fun k ↦ (thetaAtLevel n (balancedClassSizes n L) k).card) (by positivity) fun k hk ↦
    card_thetaAtLevel_balancedClassSizes_le hn4 hL (by nlinarith)
      (Finset.mem_Icc.mp (hact ▸ hk)).1 (Finset.mem_Icc.mp (hact ▸ hk)).2
  have hgap := minClassSize_sub_maxClassSize_balancedClassSizes hL1
    (min_mem_activeLevels h₀' hℓ') (max_mem_activeLevels h₀' hℓ') (by omega : min ℓ₀ ℓ < max ℓ₀ ℓ)
  have hexp_ge : (n : ℝ) ^ 2 / (4 * (L : ℝ) ^ 2) ≤ (1 / 2 : ℝ) * (n : ℝ) *
      ((minClassSize (balancedClassSizes n L) (min ℓ₀ ℓ) (min_mem_activeLevels h₀' hℓ') : ℝ) -
        (maxClassSize (balancedClassSizes n L) (max ℓ₀ ℓ) (max_mem_activeLevels h₀' hℓ') : ℝ)) := by
    rw [show (n : ℝ) ^ 2 / (4 * (L : ℝ) ^ 2) = (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) / (2 * (L : ℝ) ^ 2))
      by ring]
    exact mul_le_mul_of_nonneg_left hgap (by positivity)
  exact mul_le_mul (by linarith) (bernoulliHellingerAffinity_rpow_anti p q (by positivity) hexp_ge)
    (Real.rpow_nonneg (bernoulliHellingerAffinity_nonneg p q) _) (Real.exp_pos _).le

private lemma compl_balancedClassSizes_le_of_level_le {n L ℓ₀ : ℕ} (hL1 : 1 ≤ L)
    (hLn : 4 * L ^ 2 ≤ n) {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} {p q : unitInterval} {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ ℓ ∈ Finset.Icc 1 L, ℓ ≠ ℓ₀ →
      ∫ G, sbmPosterior π p q (thetaAtLevel n (balancedClassSizes n L) ℓ : Set _) G
          ∂(sbmMeasure p q P₀) ≤ B) :
    ∫ G, sbmPosterior π p q (thetaAtLevel n (balancedClassSizes n L) ℓ₀ : Set _)ᶜ G
        ∂(sbmMeasure p q P₀) ≤ (L : ℝ) * B := by
  have hact := activeLevels_balancedClassSizes_eq hL1 hLn
  rw [integral_sbmPosterior_compl_thetaAtLevel_eq hπ.isPositivePriorOn]
  refine (integral_sbmPosterior_sdiff_le_of_forall
    (fun _ _ hm ↦ isClassSizeVector_of_mem_balancedClassSizes hm)
    (fun ℓ hℓ hne ↦ hB ℓ (hact ▸ hℓ) hne)).trans ?_
  have hcard : ((activeLevels n (balancedClassSizes n L)).erase ℓ₀).card ≤ L := by
    rw [hact]; exact Finset.card_erase_le.trans (by rw [Nat.card_Icc]; omega)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB_nn

private lemma mul_exp_neg_le_zpow {n L : ℕ} (hL : 2 ≤ L) {X : ℝ}
    (hX : (n : ℝ) * Real.log (L : ℝ) ≤ X) :
    (L : ℝ) * Real.exp (-X) ≤ (L : ℝ) ^ ((1 : ℤ) - (n : ℤ)) := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  calc (L : ℝ) * Real.exp (-X)
      ≤ (L : ℝ) * Real.exp (-((n : ℝ) * Real.log (L : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hL_pos.le
    _ = (L : ℝ) ^ ((1 : ℤ) - (n : ℤ)) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hL_pos, ← zpow_natCast, ← zpow_neg]
        nth_rw 1 [← zpow_one (L : ℝ)]
        rw [← zpow_add₀ hL_pos.ne', sub_eq_add_neg]

private lemma tendsto_nhds_zero_of_eventually_le_zpow {f : ℕ → ℝ} {L : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, 1 ≤ n ∧ 2 ≤ L n ∧ 0 ≤ f n ∧ f n ≤ (L n : ℝ) ^ ((1 : ℤ) - (n : ℤ))) :
    Tendsto f atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (h.mono fun _ hn ↦ hn.2.2.1) (h.mono fun n ⟨hn1, hL2, _, hfn⟩ ↦ hfn.trans ?_)
  calc (L n : ℝ) ^ ((1 : ℤ) - (n : ℤ))
      = ((L n : ℝ) ^ (n - 1))⁻¹ := by
        rw [show (1 : ℤ) - (n : ℤ) = -((n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    _ ≤ ((2 : ℝ) ^ (n - 1))⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hL2) (n - 1))
    _ = (2 : ℝ) * (1 / 2 : ℝ) ^ n := by
        rw [← inv_pow, one_div]; conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        ring

end BalancedModel

/-! ### 4. Dense regime posterior selection -/

section DensePhase

section FiniteSample

variable {n L ℓ₀ ℓ : ℕ} {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
  {P₀ : Finpartition (Finset.univ : Finset (Fin n))} {p q : unitInterval} {b : ℝ}

/-- Non-asymptotic wrong-level posterior bound $\exp(-b n^2 / (12 L^2))$ in the dense regime when
`b = -Real.log (bernoulliHellingerAffinity p q)` and `12 * L ^ 2 * Real.log L ≤ n * b`. -/
theorem integral_sbmPosterior_thetaAtLevel_dense_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π)
    (h₀ : ℓ₀ ∈ Finset.Icc 1 L) (hℓ : ℓ ∈ Finset.Icc 1 L) (hne : ℓ ≠ ℓ₀)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    (hρ : 0 < bernoulliHellingerAffinity p q) (hb : b = -Real.log (bernoulliHellingerAffinity p q))
    (hcond : 12 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (n : ℝ) * b) :
    ∫ G, sbmPosterior π p q (thetaAtLevel n (balancedClassSizes n L) ℓ : Set _) G
        ∂(sbmMeasure p q P₀) ≤ Real.exp (-b * (n : ℝ) ^ 2 / (12 * (L : ℝ) ^ 2)) := by
  refine (integral_sbmPosterior_balancedClassSizes_le hL hLn hπ h₀ hℓ hne hP₀ p q).trans ?_
  rw [Real.rpow_def_of_pos hρ, ← Real.exp_add, show Real.log (bernoulliHellingerAffinity p q) = -b
    by linarith]
  apply Real.exp_le_exp.mpr
  have hlog_le : 2 * (n : ℝ) * Real.log (L : ℝ) ≤ b * (n : ℝ) ^ 2 / (6 * (L : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hcond (Nat.cast_nonneg (α := ℝ) n)]
  linarith [show -b * ((n : ℝ) ^ 2 / (4 * (L : ℝ) ^ 2)) =
    -(b * (n : ℝ) ^ 2 / (4 * (L : ℝ) ^ 2)) by ring,
    show b * (n : ℝ) ^ 2 / (6 * (L : ℝ) ^ 2) - b * (n : ℝ) ^ 2 / (4 * (L : ℝ) ^ 2) =
      -b * (n : ℝ) ^ 2 / (12 * (L : ℝ) ^ 2) by ring]

/-- Non-asymptotic complement posterior bound $L \exp(-b n^2 / (12 L^2))$ in the dense regime. -/
theorem integral_sbmPosterior_compl_dense_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    (hρ : 0 < bernoulliHellingerAffinity p q) (hb : b = -Real.log (bernoulliHellingerAffinity p q))
    (hcond : 12 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (n : ℝ) * b) :
    ∫ G, sbmPosterior π p q (thetaAtLevel n (balancedClassSizes n L) ℓ₀ : Set _)ᶜ G
        ∂(sbmMeasure p q P₀) ≤ (L : ℝ) * Real.exp (-b * (n : ℝ) ^ 2 / (12 * (L : ℝ) ^ 2)) :=
  compl_balancedClassSizes_le_of_level_le (by omega) hLn hπ (Real.exp_pos _).le fun _ hℓ hne ↦
    integral_sbmPosterior_thetaAtLevel_dense_le hL hLn hπ h₀ hℓ hne hP₀ hρ hb hcond

/-- Non-asymptotic polynomial-exponential complement bound $L^{1 - n}$ in the dense regime. -/
theorem integral_sbmPosterior_compl_dense_le_zpow (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    (hρ : 0 < bernoulliHellingerAffinity p q) (hb : b = -Real.log (bernoulliHellingerAffinity p q))
    (hcond : 12 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (n : ℝ) * b) :
    ∫ G, sbmPosterior π p q (thetaAtLevel n (balancedClassSizes n L) ℓ₀ : Set _)ᶜ G
        ∂(sbmMeasure p q P₀) ≤ (L : ℝ) ^ ((1 : ℤ) - (n : ℤ)) := by
  refine (integral_sbmPosterior_compl_dense_le hL hLn hπ h₀ hP₀ hρ hb hcond).trans ?_
  have hX : (n : ℝ) * Real.log (L : ℝ) ≤ b * (n : ℝ) ^ 2 / (12 * (L : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hcond (Nat.cast_nonneg (α := ℝ) n)]
  simpa only [neg_div, neg_mul] using mul_exp_neg_le_zpow hL hX

end FiniteSample

/-- Asymptotic posterior consistency for selecting the true number of classes in the dense
regime. -/
theorem tendsto_integral_sbmPosterior_compl_dense {L ℓ₀ : ℕ → ℕ} {p q : ℕ → unitInterval}
    {π : ∀ n, Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))}
    (h : ∀ᶠ n in atTop, 2 ≤ L n ∧ 4 * (L n) ^ 2 ≤ n ∧
      IsStandardSbmPrior n (balancedClassSizes n (L n)) (π n) ∧ ℓ₀ n ∈ Finset.Icc 1 (L n) ∧
      P₀ n ∈ thetaAtLevel n (balancedClassSizes n (L n)) (ℓ₀ n) ∧
      0 < bernoulliHellingerAffinity (p n) (q n) ∧
      12 * (L n : ℝ) ^ 2 * Real.log (L n : ℝ) ≤
        (n : ℝ) * (-Real.log (bernoulliHellingerAffinity (p n) (q n)))) :
    Tendsto (fun n ↦ ∫ G, sbmPosterior (π n) (p n) (q n)
      (thetaAtLevel n (balancedClassSizes n (L n)) (ℓ₀ n) : Set _)ᶜ G
      ∂(sbmMeasure (p n) (q n) (P₀ n))) atTop (𝓝 0) :=
  tendsto_nhds_zero_of_eventually_le_zpow <| h.mono fun n ⟨hL, hLn, hπ, h₀, hP₀, hρ, hcond⟩ ↦
    ⟨by nlinarith, hL,
      integral_nonneg fun G ↦ (sbmPosterior_mem_Icc hπ.isPositivePriorOn.nonneg _ _ _ G).1,
      integral_sbmPosterior_compl_dense_le_zpow hL hLn hπ h₀ hP₀ hρ rfl hcond⟩

end DensePhase

/-! ### 5. Sparse Hellinger power bound and Chernoff–Hellinger regime -/

section ChernoffHellingerPhase

/-- Exponential upper bound on powers of `bernoulliHellingerAffinity`: for all `p, q ∈ [0, 1]` and
`0 ≤ E`, $\rho(p, q)^E \le \exp\bigl(-E (\frac{1}{2}(\sqrt{p} - \sqrt{q})^2 - \frac{p q}{4})\bigr)$.
-/
theorem bernoulliHellingerAffinity_rpow_le_exp_of_sq_sqrt (p q : unitInterval) {E : ℝ}
    (hE : 0 ≤ E) :
    bernoulliHellingerAffinity p q ^ E ≤
      Real.exp (-E * ((1 / 2 : ℝ) * (√(p : ℝ) - √(q : ℝ)) ^ 2 - (p : ℝ) * (q : ℝ) / 4)) := by
  let x : ℝ := -((1 / 2 : ℝ) * (√(p : ℝ) - √(q : ℝ)) ^ 2 - (p : ℝ) * (q : ℝ) / 4)
  have hρ_le : bernoulliHellingerAffinity p q ≤ 1 + x / 1 := by
    dsimp [x]; linarith [bernoulliHellingerAffinity_le_one_sub_half_sq_sqrt_sub p q]
  calc bernoulliHellingerAffinity p q ^ E
      ≤ (1 + x / 1) ^ E := Real.rpow_le_rpow (bernoulliHellingerAffinity_nonneg p q) hρ_le hE
    _ ≤ Real.exp (E * x / 1) :=
        one_add_div_rpow_le_exp zero_lt_one hE (by linarith [bernoulliHellingerAffinity_nonneg p q])
    _ = Real.exp (-E * ((1 / 2 : ℝ) * (√(p : ℝ) - √(q : ℝ)) ^ 2 - (p : ℝ) * (q : ℝ) / 4)) := by
        dsimp [x]; ring_nf

section FiniteSample

variable {n L ℓ₀ ℓ : ℕ} {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
  {P₀ : Finpartition (Finset.univ : Finset (Fin n))} {p q : unitInterval}

private lemma scaled_sparse_level_bound (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π)
    (h₀ : ℓ₀ ∈ Finset.Icc 1 L) (hℓ : ℓ ∈ Finset.Icc 1 L) (hne : ℓ ≠ ℓ₀)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀)
    {u v s : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 ≤ s)
    (hp : (p : ℝ) = u * s / (n : ℝ)) (hq : (q : ℝ) = v * s / (n : ℝ))
    (huv : u * v * s / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√u - √v) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (√u - √v) ^ 2 * s) :
    ∫ G, sbmPosterior π p q (thetaAtLevel n (balancedClassSizes n L) ℓ : Set _) G
        ∂(sbmMeasure p q P₀) ≤
      Real.exp (-(√u - √v) ^ 2 * (n : ℝ) * s / (48 * (L : ℝ) ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by nlinarith : 0 < n)
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hsn_nn : 0 ≤ s / (n : ℝ) := div_nonneg hs hn_pos.le
  have hsp : √(p : ℝ) = √u * √(s / (n : ℝ)) := by rw [hp, mul_div_assoc, Real.sqrt_mul hu]
  have hsq : √(q : ℝ) = √v * √(s / (n : ℝ)) := by rw [hq, mul_div_assoc, Real.sqrt_mul hv]
  have hdiff_sq : (√(p : ℝ) - √(q : ℝ)) ^ 2 = (√u - √v) ^ 2 * (s / (n : ℝ)) := by
    rw [hsp, hsq, ← sub_mul, mul_pow, Real.sq_sqrt hsn_nn]
  have hprod : (p : ℝ) * (q : ℝ) / 4 = (u * v * s / (4 * (n : ℝ))) * (s / (n : ℝ)) := by
    rw [hp, hq]; field_simp [hn_pos.ne']
  have hD_ge : (1 / 4 : ℝ) * (√u - √v) ^ 2 * (s / (n : ℝ)) ≤
      (1 / 2 : ℝ) * (√(p : ℝ) - √(q : ℝ)) ^ 2 - (p : ℝ) * (q : ℝ) / 4 := by
    rw [hdiff_sq, hprod]; nlinarith
  let E : ℝ := (n : ℝ) ^ 2 / (4 * (L : ℝ) ^ 2)
  have hE_nn : 0 ≤ E := by positivity
  have hED_ge : (√u - √v) ^ 2 * (n : ℝ) * s / (16 * (L : ℝ) ^ 2) ≤
      E * ((1 / 2 : ℝ) * (√(p : ℝ) - √(q : ℝ)) ^ 2 - (p : ℝ) * (q : ℝ) / 4) := by
    calc (√u - √v) ^ 2 * (n : ℝ) * s / (16 * (L : ℝ) ^ 2)
        = E * ((1 / 4 : ℝ) * (√u - √v) ^ 2 * (s / (n : ℝ))) := by
          dsimp [E]; field_simp [hn_pos.ne', hL_pos.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hD_ge hE_nn
  refine (integral_sbmPosterior_balancedClassSizes_le hL hLn hπ h₀ hℓ hne hP₀ p q).trans ?_
  refine (mul_le_mul_of_nonneg_left (bernoulliHellingerAffinity_rpow_le_exp_of_sq_sqrt p q hE_nn)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlog_le : 2 * (n : ℝ) * Real.log (L : ℝ) ≤
      (√u - √v) ^ 2 * (n : ℝ) * s / (24 * (L : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hcond (Nat.cast_nonneg (α := ℝ) n)]
  linarith [show -E * ((1 / 2 : ℝ) * (√(p : ℝ) - √(q : ℝ)) ^ 2 - (p : ℝ) * (q : ℝ) / 4) =
      -(E * ((1 / 2 : ℝ) * (√(p : ℝ) - √(q : ℝ)) ^ 2 - (p : ℝ) * (q : ℝ) / 4)) by ring,
    show (√u - √v) ^ 2 * (n : ℝ) * s / (24 * (L : ℝ) ^ 2) -
        (√u - √v) ^ 2 * (n : ℝ) * s / (16 * (L : ℝ) ^ 2) =
      -(√u - √v) ^ 2 * (n : ℝ) * s / (48 * (L : ℝ) ^ 2) by ring]

/-- Non-asymptotic wrong-level posterior bound
$\exp\bigl(-(\sqrt{a} - \sqrt{b})^2 n \log n / (48 L^2)\bigr)$ in the Chernoff–Hellinger regime. -/
theorem integral_sbmPosterior_thetaAtLevel_ch_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π)
    (h₀ : ℓ₀ ∈ Finset.Icc 1 L) (hℓ : ℓ ∈ Finset.Icc 1 L) (hne : ℓ ≠ ℓ₀)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : (p : ℝ) = a * Real.log (n : ℝ) / (n : ℝ)) (hq : (q : ℝ) = b * Real.log (n : ℝ) / (n : ℝ))
    (hab : a * b * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√a - √b) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (√a - √b) ^ 2 * Real.log (n : ℝ)) :
    ∫ G, sbmPosterior π p q (thetaAtLevel n (balancedClassSizes n L) ℓ : Set _) G
        ∂(sbmMeasure p q P₀) ≤
      Real.exp (-(√a - √b) ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (48 * (L : ℝ) ^ 2)) :=
  scaled_sparse_level_bound hL hLn hπ h₀ hℓ hne hP₀ ha hb
    (Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ n))) hp hq hab hcond

/-- Non-asymptotic complement posterior bound
$L \exp\bigl(-(\sqrt{a} - \sqrt{b})^2 n \log n / (48 L^2)\bigr)$ in the Chernoff–Hellinger
regime. -/
theorem integral_sbmPosterior_compl_ch_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : (p : ℝ) = a * Real.log (n : ℝ) / (n : ℝ)) (hq : (q : ℝ) = b * Real.log (n : ℝ) / (n : ℝ))
    (hab : a * b * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√a - √b) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (√a - √b) ^ 2 * Real.log (n : ℝ)) :
    ∫ G, sbmPosterior π p q (thetaAtLevel n (balancedClassSizes n L) ℓ₀ : Set _)ᶜ G
        ∂(sbmMeasure p q P₀) ≤
      (L : ℝ) * Real.exp (-(√a - √b) ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (48 * (L : ℝ) ^ 2)) :=
  compl_balancedClassSizes_le_of_level_le (by omega) hLn hπ (Real.exp_pos _).le fun _ hℓ hne ↦
    integral_sbmPosterior_thetaAtLevel_ch_le hL hLn hπ h₀ hℓ hne hP₀ ha hb hp hq hab hcond

/-- Non-asymptotic polynomial-exponential complement bound $L^{1 - n}$ in the Chernoff–Hellinger
regime. -/
theorem integral_sbmPosterior_compl_ch_le_zpow (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : (p : ℝ) = a * Real.log (n : ℝ) / (n : ℝ)) (hq : (q : ℝ) = b * Real.log (n : ℝ) / (n : ℝ))
    (hab : a * b * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√a - √b) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (√a - √b) ^ 2 * Real.log (n : ℝ)) :
    ∫ G, sbmPosterior π p q (thetaAtLevel n (balancedClassSizes n L) ℓ₀ : Set _)ᶜ G
        ∂(sbmMeasure p q P₀) ≤ (L : ℝ) ^ ((1 : ℤ) - (n : ℤ)) := by
  refine (integral_sbmPosterior_compl_ch_le hL hLn hπ h₀ hP₀ ha hb hp hq hab hcond).trans ?_
  have hX : (n : ℝ) * Real.log (L : ℝ) ≤
      (√a - √b) ^ 2 * (n : ℝ) * Real.log (n : ℝ) / (48 * (L : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hcond (Nat.cast_nonneg (α := ℝ) n)]
  simpa only [neg_div, neg_mul] using mul_exp_neg_le_zpow hL hX

end FiniteSample

/-- Asymptotic posterior consistency for selecting the true number of classes in the
Chernoff–Hellinger regime. -/
theorem tendsto_integral_sbmPosterior_compl_ch {L ℓ₀ : ℕ → ℕ} {p q : ℕ → unitInterval}
    {a b : ℕ → ℝ} {π : ∀ n, Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))}
    (h : ∀ᶠ n in atTop, 2 ≤ L n ∧ 4 * (L n) ^ 2 ≤ n ∧
      IsStandardSbmPrior n (balancedClassSizes n (L n)) (π n) ∧ ℓ₀ n ∈ Finset.Icc 1 (L n) ∧
      P₀ n ∈ thetaAtLevel n (balancedClassSizes n (L n)) (ℓ₀ n) ∧ 0 ≤ a n ∧ 0 ≤ b n ∧
      (p n : ℝ) = a n * Real.log (n : ℝ) / (n : ℝ) ∧
      (q n : ℝ) = b n * Real.log (n : ℝ) / (n : ℝ) ∧
      a n * b n * Real.log (n : ℝ) / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√(a n) - √(b n)) ^ 2 ∧
      48 * (L n : ℝ) ^ 2 * Real.log (L n : ℝ) ≤ (√(a n) - √(b n)) ^ 2 * Real.log (n : ℝ)) :
    Tendsto (fun n ↦ ∫ G, sbmPosterior (π n) (p n) (q n)
      (thetaAtLevel n (balancedClassSizes n (L n)) (ℓ₀ n) : Set _)ᶜ G
      ∂(sbmMeasure (p n) (q n) (P₀ n))) atTop (𝓝 0) :=
  tendsto_nhds_zero_of_eventually_le_zpow <|
    h.mono fun n ⟨hL, hLn, hπ, h₀, hP₀, ha, hb, hp, hq, hab, hcond⟩ ↦
      ⟨by nlinarith, hL,
        integral_nonneg fun G ↦ (sbmPosterior_mem_Icc hπ.isPositivePriorOn.nonneg _ _ _ G).1,
        integral_sbmPosterior_compl_ch_le_zpow hL hLn hπ h₀ hP₀ ha hb hp hq hab hcond⟩

end ChernoffHellingerPhase

/-! ### 6. Kesten–Stigum regime posterior selection -/

section KestenStigumPhase

section FiniteSample

variable {n L ℓ₀ ℓ : ℕ} {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
  {P₀ : Finpartition (Finset.univ : Finset (Fin n))} {p q : unitInterval} {c d : ℝ}

/-- Non-asymptotic wrong-level posterior bound
$\exp\bigl(-(\sqrt{c} - \sqrt{d})^2 n / (48 L^2)\bigr)$ in the Kesten–Stigum regime. -/
theorem integral_sbmPosterior_thetaAtLevel_ks_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π)
    (h₀ : ℓ₀ ∈ Finset.Icc 1 L) (hℓ : ℓ ∈ Finset.Icc 1 L) (hne : ℓ ≠ ℓ₀)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : (p : ℝ) = c / (n : ℝ)) (hq : (q : ℝ) = d / (n : ℝ))
    (hcd : c * d / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√c - √d) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (√c - √d) ^ 2) :
    ∫ G, sbmPosterior π p q (thetaAtLevel n (balancedClassSizes n L) ℓ : Set _) G
        ∂(sbmMeasure p q P₀) ≤ Real.exp (-(√c - √d) ^ 2 * (n : ℝ) / (48 * (L : ℝ) ^ 2)) := by
  simpa only [mul_one] using scaled_sparse_level_bound hL hLn hπ h₀ hℓ hne hP₀ hc hd zero_le_one
    (by simpa only [mul_one] using hp) (by simpa only [mul_one] using hq)
    (by simpa only [mul_one] using hcd) (by simpa only [mul_one] using hcond)

/-- Non-asymptotic complement posterior bound
$L \exp\bigl(-(\sqrt{c} - \sqrt{d})^2 n / (48 L^2)\bigr)$ in the Kesten–Stigum regime. -/
theorem integral_sbmPosterior_compl_ks_le (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : (p : ℝ) = c / (n : ℝ)) (hq : (q : ℝ) = d / (n : ℝ))
    (hcd : c * d / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√c - √d) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (√c - √d) ^ 2) :
    ∫ G, sbmPosterior π p q (thetaAtLevel n (balancedClassSizes n L) ℓ₀ : Set _)ᶜ G
        ∂(sbmMeasure p q P₀) ≤
      (L : ℝ) * Real.exp (-(√c - √d) ^ 2 * (n : ℝ) / (48 * (L : ℝ) ^ 2)) :=
  compl_balancedClassSizes_le_of_level_le (by omega) hLn hπ (Real.exp_pos _).le fun _ hℓ hne ↦
    integral_sbmPosterior_thetaAtLevel_ks_le hL hLn hπ h₀ hℓ hne hP₀ hc hd hp hq hcd hcond

/-- Non-asymptotic polynomial-exponential complement bound $L^{1 - n}$ in the Kesten–Stigum
regime. -/
theorem integral_sbmPosterior_compl_ks_le_zpow (hL : 2 ≤ L) (hLn : 4 * L ^ 2 ≤ n)
    (hπ : IsStandardSbmPrior n (balancedClassSizes n L) π) (h₀ : ℓ₀ ∈ Finset.Icc 1 L)
    (hP₀ : P₀ ∈ thetaAtLevel n (balancedClassSizes n L) ℓ₀) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : (p : ℝ) = c / (n : ℝ)) (hq : (q : ℝ) = d / (n : ℝ))
    (hcd : c * d / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√c - √d) ^ 2)
    (hcond : 48 * (L : ℝ) ^ 2 * Real.log (L : ℝ) ≤ (√c - √d) ^ 2) :
    ∫ G, sbmPosterior π p q (thetaAtLevel n (balancedClassSizes n L) ℓ₀ : Set _)ᶜ G
        ∂(sbmMeasure p q P₀) ≤ (L : ℝ) ^ ((1 : ℤ) - (n : ℤ)) := by
  refine (integral_sbmPosterior_compl_ks_le hL hLn hπ h₀ hP₀ hc hd hp hq hcd hcond).trans ?_
  have hX : (n : ℝ) * Real.log (L : ℝ) ≤ (√c - √d) ^ 2 * (n : ℝ) / (48 * (L : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hcond (Nat.cast_nonneg (α := ℝ) n)]
  simpa only [neg_div, neg_mul] using mul_exp_neg_le_zpow hL hX

end FiniteSample

/-- Asymptotic posterior consistency for selecting the true number of classes in the Kesten–Stigum
regime. -/
theorem tendsto_integral_sbmPosterior_compl_ks {L ℓ₀ : ℕ → ℕ} {p q : ℕ → unitInterval}
    {c d : ℕ → ℝ} {π : ∀ n, Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))}
    (h : ∀ᶠ n in atTop, 2 ≤ L n ∧ 4 * (L n) ^ 2 ≤ n ∧
      IsStandardSbmPrior n (balancedClassSizes n (L n)) (π n) ∧ ℓ₀ n ∈ Finset.Icc 1 (L n) ∧
      P₀ n ∈ thetaAtLevel n (balancedClassSizes n (L n)) (ℓ₀ n) ∧ 0 ≤ c n ∧ 0 ≤ d n ∧
      (p n : ℝ) = c n / (n : ℝ) ∧ (q n : ℝ) = d n / (n : ℝ) ∧
      c n * d n / (4 * (n : ℝ)) ≤ (1 / 4 : ℝ) * (√(c n) - √(d n)) ^ 2 ∧
      48 * (L n : ℝ) ^ 2 * Real.log (L n : ℝ) ≤ (√(c n) - √(d n)) ^ 2) :
    Tendsto (fun n ↦ ∫ G, sbmPosterior (π n) (p n) (q n)
      (thetaAtLevel n (balancedClassSizes n (L n)) (ℓ₀ n) : Set _)ᶜ G
      ∂(sbmMeasure (p n) (q n) (P₀ n))) atTop (𝓝 0) :=
  tendsto_nhds_zero_of_eventually_le_zpow <|
    h.mono fun n ⟨hL, hLn, hπ, h₀, hP₀, hc, hd, hp, hq, hcd, hcond⟩ ↦
      ⟨by nlinarith, hL,
        integral_nonneg fun G ↦ (sbmPosterior_mem_Icc hπ.isPositivePriorOn.nonneg _ _ _ G).1,
        integral_sbmPosterior_compl_ks_le_zpow hL hLn hπ h₀ hP₀ hc hd hp hq hcd hcond⟩

end KestenStigumPhase

end Papers.arxiv_2005_01362
