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

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Discrete Bayesian Disintegration, Priors, Hellinger Affinity, and Analytic Bounds

This module formalizes Appendix A, the prior constructions of Sections 2 and 3.1,
the Bernoulli Hellinger affinity of Section 3, and the auxiliary analytic inequalities of
Appendix C in van Waaij and Kleijn (`arXiv:2005.01362v1`) under standard Lean axioms:

1. **Prior predictive, disintegration posterior, and Kleijn's Lemma**:
   `priorPredictive`, `priorPredictiveProb`, `IsPosteriorVersion`, `posteriorMass`,
   `isPosteriorVersion_posteriorMass`, and `kleijn_posterior_test_bound`.
2. **Priors on finite parameter spaces**:
   `IsPositivePriorOn`, `hierarchicalPriorOn`, and `uniformPriorOn`.
3. **Bernoulli Hellinger affinity and analytic inequalities**:
   `bernoulliHellingerAffinity` bridged to `InformationTheory.hellingerAffinity`,
   `sqrt_one_sub_le_one_sub_half`, `bernoulliHellingerAffinity_le_one_sub_half_sq_sqrt_sub`,
   `one_add_div_pow_le_exp`, `one_add_div_rpow_le_exp`, and `exp_neg_mul_div_one_sub_exp_neg_le`.

## Main declarations

- `Papers.arxiv_2005_01362.priorPredictive`,
  `Papers.arxiv_2005_01362.priorPredictiveProb`,
  `Papers.arxiv_2005_01362.IsPosteriorVersion`,
  `Papers.arxiv_2005_01362.posteriorMass`,
  `Papers.arxiv_2005_01362.kleijn_posterior_test_bound`.
- `Papers.arxiv_2005_01362.IsPositivePriorOn`,
  `Papers.arxiv_2005_01362.hierarchicalPriorOn`,
  `Papers.arxiv_2005_01362.uniformPriorOn`.
- `Papers.arxiv_2005_01362.bernoulliHellingerAffinity`,
  `Papers.arxiv_2005_01362.bernoulliHellingerAffinity_eq_hellingerAffinity`,
  `Papers.arxiv_2005_01362.sqrt_one_sub_le_one_sub_half`,
  `Papers.arxiv_2005_01362.one_add_div_pow_le_exp`,
  `Papers.arxiv_2005_01362.exp_neg_mul_div_one_sub_exp_neg_le`.

## Source correspondence

- `hierarchicalprior.tex`: Appendix A (Definitions A.1–A.2, Equations (22)–(24), Lemma A.3),
  Section 2 (Assumption 2.4), Section 3 and Section 3.1 (Example 3.2, Equations (6)–(7)), and
  Appendix C (Lemmas C.1–C.3).
-/

public section

namespace Papers.arxiv_2005_01362

open Finset InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### 1. Finite Bayesian disintegration and Kleijn's posterior test lemma -/

section DiscreteBayes

variable {Θ 𝒳 : Type*} [Fintype Θ]

/-- Prior predictive mass function $p^{\Pi}(x) = \sum_{\theta \in \Theta} \pi(\theta) p_\theta(x)$
associated with a prior mass function `π` and likelihood family `p`. -/
def priorPredictive (π : Θ → ℝ) (p : Θ → 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  ∑ θ : Θ, π θ * p θ x

/-- Definitional unfolding of `priorPredictive`. -/
theorem priorPredictive_def (π : Θ → ℝ) (p : Θ → 𝒳 → ℝ) (x : 𝒳) :
    priorPredictive π p x = ∑ θ : Θ, π θ * p θ x := by rfl

/-- Prior predictive probability $P^{\Pi}(A) = \sum_{x \in A} p^{\Pi}(x)$ of an event
`A : Set 𝒳` on a finite sample space. -/
noncomputable def priorPredictiveProb [Fintype 𝒳] (π : Θ → ℝ) (p : Θ → 𝒳 → ℝ)
    (A : Set 𝒳) : ℝ := by
  classical
  exact ∑ x : 𝒳, if x ∈ A then priorPredictive π p x else 0

/-- Definitional unfolding of `priorPredictiveProb`. -/
theorem priorPredictiveProb_def [Fintype 𝒳] (π : Θ → ℝ) (p : Θ → 𝒳 → ℝ) (A : Set 𝒳) :
    priorPredictiveProb π p A =
      (by classical exact ∑ x : 𝒳, if x ∈ A then priorPredictive π p x else 0) := by rfl

/-- Fubini/integral identity expressing `priorPredictiveProb` as the prior-integrated event
probability $\sum_{\theta \in \Theta} \pi(\theta) \sum_{x \in A} p_\theta(x)$. -/
theorem priorPredictiveProb_eq_sum_prior [Fintype 𝒳] (π : Θ → ℝ) (p : Θ → 𝒳 → ℝ) (A : Set 𝒳) :
    priorPredictiveProb π p A =
      ∑ θ : Θ, π θ * ∑ x : 𝒳, A.indicator (p θ) x := by
  classical
  simp only [priorPredictiveProb_def, priorPredictive_def, Set.indicator_apply]
  calc (∑ x : 𝒳, if x ∈ A then ∑ θ : Θ, π θ * p θ x else 0)
      = ∑ x : 𝒳, ∑ θ : Θ, if x ∈ A then π θ * p θ x else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
    _ = ∑ θ : Θ, ∑ x : 𝒳, if x ∈ A then π θ * p θ x else 0 := Finset.sum_comm
    _ = ∑ θ : Θ, π θ * ∑ x : 𝒳, if x ∈ A then p θ x else 0 :=
        Finset.sum_congr rfl fun θ _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring

/-- Predicate that $Q : \mathcal{P}(\Theta) \times \mathcal{X} \to [0, 1]$ is a version of the
posterior distribution satisfying the Bayes disintegration identity
$\sum_{x \in A} Q(V, x) p^{\Pi}(x) = \sum_{\theta \in V} \pi(\theta) \sum_{x \in A} p_\theta(x)$.
-/
def IsPosteriorVersion [Fintype 𝒳] (π : Θ → ℝ) (p : Θ → 𝒳 → ℝ) (Q : Set Θ → 𝒳 → ℝ) : Prop :=
  (∀ V x, Q V x ∈ Icc (0 : ℝ) 1) ∧
  ∀ (A : Set 𝒳) (V : Set Θ),
    (∑ x : 𝒳, A.indicator (fun x ↦ Q V x * priorPredictive π p x) x) =
    ∑ θ : Θ, V.indicator (fun θ ↦ π θ * ∑ x : 𝒳, A.indicator (p θ) x) θ

/-- Canonical posterior mass fraction
$\Pi(V \mid x) = \bigl(\sum_{\theta \in V} \pi(\theta) p_\theta(x)\bigr) / p^{\Pi}(x)$. -/
noncomputable def posteriorMass (π : Θ → ℝ) (p : Θ → 𝒳 → ℝ) (V : Set Θ) (x : 𝒳) : ℝ := by
  classical
  exact (∑ θ : Θ, if θ ∈ V then π θ * p θ x else 0) / priorPredictive π p x

/-- Definitional unfolding of `posteriorMass`. -/
theorem posteriorMass_def (π : Θ → ℝ) (p : Θ → 𝒳 → ℝ) (V : Set Θ) (x : 𝒳) :
    posteriorMass π p V x =
      (by classical exact ∑ θ : Θ, if θ ∈ V then π θ * p θ x else 0) /
        priorPredictive π p x := by rfl

/-- `posteriorMass` takes values in `[0, 1]` whenever `π` and `p` are nonnegative. -/
theorem posteriorMass_mem_Icc {π : Θ → ℝ} {p : Θ → 𝒳 → ℝ}
    (hπ : ∀ θ, 0 ≤ π θ) (hp : ∀ θ x, 0 ≤ p θ x) (V : Set Θ) (x : 𝒳) :
    posteriorMass π p V x ∈ Icc (0 : ℝ) 1 := by
  classical
  rw [posteriorMass_def, priorPredictive_def]
  have hnum_nn : 0 ≤ ∑ θ : Θ, if θ ∈ V then π θ * p θ x else 0 :=
    Finset.sum_nonneg fun θ _ ↦ by split_ifs <;> [exact mul_nonneg (hπ θ) (hp θ x); exact le_rfl]
  have hden_nn : 0 ≤ ∑ θ : Θ, π θ * p θ x :=
    Finset.sum_nonneg fun θ _ ↦ mul_nonneg (hπ θ) (hp θ x)
  have hle : (∑ θ : Θ, if θ ∈ V then π θ * p θ x else 0) ≤ ∑ θ : Θ, π θ * p θ x :=
    Finset.sum_le_sum fun θ _ ↦ by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hπ θ) (hp θ x)
  refine ⟨div_nonneg hnum_nn hden_nn, ?_⟩
  rcases hden_nn.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr hle

/-- `posteriorMass π p ∅ x = 0`. -/
@[simp]
theorem posteriorMass_empty (π : Θ → ℝ) (p : Θ → 𝒳 → ℝ) (x : 𝒳) :
    posteriorMass π p ∅ x = 0 := by
  simp [posteriorMass_def]

/-- The canonical posterior fraction `posteriorMass` satisfies `IsPosteriorVersion` whenever `π`
and `p` are nonnegative. -/
theorem isPosteriorVersion_posteriorMass [Fintype 𝒳] {π : Θ → ℝ} {p : Θ → 𝒳 → ℝ}
    (hπ : ∀ θ, 0 ≤ π θ) (hp : ∀ θ x, 0 ≤ p θ x) :
    IsPosteriorVersion π p (posteriorMass π p) := by
  classical
  refine ⟨fun V x ↦ posteriorMass_mem_Icc hπ hp V x, fun A V ↦ ?_⟩
  simp only [Set.indicator_apply]
  have hterm : ∀ x : 𝒳, posteriorMass π p V x * priorPredictive π p x =
      ∑ θ : Θ, if θ ∈ V then π θ * p θ x else 0 := by
    intro x
    rw [posteriorMass_def]
    have hden_nn : 0 ≤ priorPredictive π p x :=
      Finset.sum_nonneg fun θ _ ↦ mul_nonneg (hπ θ) (hp θ x)
    rcases hden_nn.eq_or_lt with h0 | hpos
    · have hzero : ∀ θ : Θ, π θ * p θ x = 0 := fun θ ↦ by
        have hle := Finset.single_le_sum (f := fun θ' ↦ π θ' * p θ' x)
          (fun θ' _ ↦ mul_nonneg (hπ θ') (hp θ' x)) (Finset.mem_univ θ)
        rw [← priorPredictive_def, ← h0] at hle
        exact le_antisymm hle (mul_nonneg (hπ θ) (hp θ x))
      rw [← h0, mul_zero]
      symm
      exact Finset.sum_eq_zero fun θ _ ↦ by split_ifs <;> simp [hzero θ]
    · exact div_mul_cancel₀ _ hpos.ne'
  calc ∑ x : 𝒳, (if x ∈ A then posteriorMass π p V x * priorPredictive π p x else 0)
      = ∑ x : 𝒳, ∑ θ : Θ, if x ∈ A ∧ θ ∈ V then π θ * p θ x else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x ∈ A
        · simp only [hx, true_and, ↓reduceIte, hterm x]
        · simp [hx]
    _ = ∑ θ : Θ, ∑ x : 𝒳, if x ∈ A ∧ θ ∈ V then π θ * p θ x else 0 := Finset.sum_comm
    _ = ∑ θ : Θ, (if θ ∈ V then π θ * ∑ x : 𝒳, (if x ∈ A then p θ x else 0) else 0) := by
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        by_cases hθ : θ ∈ V
        · simp only [hθ, and_true, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
        · simp [hθ]

/-- Monotonicity of `posteriorMass` in the parameter subset `V ⊆ W`. -/
theorem posteriorMass_mono {π : Θ → ℝ} {p : Θ → 𝒳 → ℝ}
    (hπ : ∀ θ, 0 ≤ π θ) (hp : ∀ θ x, 0 ≤ p θ x) {V W : Set Θ} (hVW : V ⊆ W) (x : 𝒳) :
    posteriorMass π p V x ≤ posteriorMass π p W x := by
  classical
  simp only [posteriorMass_def]
  have hden_nn : 0 ≤ priorPredictive π p x :=
    Finset.sum_nonneg fun θ _ ↦ mul_nonneg (hπ θ) (hp θ x)
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ ↦ ?_) hden_nn
  by_cases hV : θ ∈ V
  · simp [hV, hVW hV]
  · by_cases hW : θ ∈ W <;> simp [hV, hW, mul_nonneg (hπ θ) (hp θ x)]

/-- Finite additivity of `posteriorMass` over disjoint parameter sets `V` and `W`. -/
theorem posteriorMass_union_of_disjoint {π : Θ → ℝ} {p : Θ → 𝒳 → ℝ}
    {V W : Set Θ} (hdisj : Disjoint V W) (x : 𝒳) :
    posteriorMass π p (V ∪ W) x = posteriorMass π p V x + posteriorMass π p W x := by
  classical
  simp only [posteriorMass_def, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  by_cases hV : θ ∈ V
  · have hW : θ ∉ W := Set.disjoint_left.mp hdisj hV
    simp [hV, hW]
  · by_cases hW : θ ∈ W <;> simp [hV, hW]

/-- Finite additivity of `posteriorMass` over a `PairwiseDisjoint` family of parameter sets. -/
theorem posteriorMass_biUnion {ι : Type*} (I : Finset ι) (T : ι → Set Θ)
    (hdisj : (I : Set ι).PairwiseDisjoint T) (π : Θ → ℝ) (p : Θ → 𝒳 → ℝ) (x : 𝒳) :
    posteriorMass π p (⋃ i ∈ I, T i) x = ∑ i ∈ I, posteriorMass π p (T i) x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs_disj : (s : Set ι).PairwiseDisjoint T :=
      hdisj.subset (Finset.subset_insert a s)
    have ha_disj : Disjoint (T a) (⋃ i ∈ s, T i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun heq ↦ ha (heq ▸ hi))
    rw [Finset.set_biUnion_insert, posteriorMass_union_of_disjoint ha_disj,
      Finset.sum_insert ha, ih hs_disj]

/-- `posteriorMass π p Set.univ x = 1` whenever `0 < priorPredictive π p x`. -/
theorem posteriorMass_univ {π : Θ → ℝ} {p : Θ → 𝒳 → ℝ} {x : 𝒳}
    (hpos : 0 < priorPredictive π p x) :
    posteriorMass π p Set.univ x = 1 := by
  classical
  simp only [posteriorMass_def, Set.mem_univ, ↓reduceIte, ← priorPredictive_def]
  exact div_self hpos.ne'

/-- Sum of `posteriorMass` on disjoint sets `S` and `T` is at most `1` when `π, p ≥ 0`. -/
theorem posteriorMass_add_le_one_of_disjoint {π : Θ → ℝ} {p : Θ → 𝒳 → ℝ}
    (hπ : ∀ θ, 0 ≤ π θ) (hp : ∀ θ x, 0 ≤ p θ x) {S T : Set Θ} (hdisj : Disjoint S T) (x : 𝒳) :
    posteriorMass π p S x + posteriorMass π p T x ≤ 1 := by
  rw [← posteriorMass_union_of_disjoint hdisj]
  exact (posteriorMass_mem_Icc hπ hp (S ∪ T) x).2

/-- `posteriorMass π p S x + posteriorMass π p Sᶜ x = 1` whenever `0 < priorPredictive π p x`. -/
theorem posteriorMass_add_compl_eq_one {π : Θ → ℝ} {p : Θ → 𝒳 → ℝ}
    (S : Set Θ) {x : 𝒳} (hpos : 0 < priorPredictive π p x) :
    posteriorMass π p S x + posteriorMass π p Sᶜ x = 1 := by
  rw [← posteriorMass_union_of_disjoint disjoint_compl_right, Set.union_compl_self,
    posteriorMass_univ hpos]

/-- Strict positivity of `posteriorMass π p S x` when `π, p ≥ 0` and some `θ ∈ S` satisfies
`0 < π θ * p θ x`. -/
theorem posteriorMass_pos {π : Θ → ℝ} {p : Θ → 𝒳 → ℝ}
    (hπ : ∀ θ, 0 ≤ π θ) (hp : ∀ θ x, 0 ≤ p θ x) {S : Set Θ} {x : 𝒳}
    (hex : ∃ θ ∈ S, 0 < π θ * p θ x) :
    0 < posteriorMass π p S x := by
  classical
  obtain ⟨θ₀, hθ₀S, hθ₀pos⟩ := hex
  rw [posteriorMass_def, priorPredictive_def]
  have hnum_pos : 0 < ∑ θ : Θ, if θ ∈ S then π θ * p θ x else 0 := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun θ _ ↦ ?_) (Finset.mem_univ θ₀))
    · simpa [hθ₀S] using hθ₀pos
    · split_ifs
      · exact mul_nonneg (hπ θ) (hp θ x)
      · exact le_rfl
  have hden_pos : 0 < ∑ θ : Θ, π θ * p θ x := by
    refine lt_of_lt_of_le hθ₀pos (Finset.single_le_sum (fun θ _ ↦ mul_nonneg (hπ θ) (hp θ x))
      (Finset.mem_univ θ₀))
  exact div_pos hnum_pos hden_pos

/-- Kleijn's posterior test inequality: for any `B, V : Set Θ` with positive prior mass on `B` and
any test function `φ : 𝒳 → [0, 1]`, the conditional prior expectation on `B` of `Π(V | X)` is at
most the Type I test expectation on `B` plus `Π(B)⁻¹` times the prior-integrated Type II error on
`V`. -/
theorem kleijn_posterior_test_bound [Fintype 𝒳] {π : Θ → ℝ} {p : Θ → 𝒳 → ℝ}
    (hπ : ∀ θ, 0 ≤ π θ) (hp : ∀ θ x, 0 ≤ p θ x)
    (B V : Set Θ)
    (hB_pos : 0 < ∑ θ : Θ, B.indicator π θ)
    {φ : 𝒳 → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
    let probB := ∑ θ : Θ, B.indicator π θ
    (∑ θ : Θ, B.indicator (fun θ ↦ π θ * ∑ x : 𝒳, p θ x * posteriorMass π p V x) θ) / probB ≤
      (∑ θ : Θ, B.indicator (fun θ ↦ π θ * ∑ x : 𝒳, p θ x * φ x) θ) / probB +
      (∑ θ : Θ, V.indicator (fun θ ↦ π θ * ∑ x : 𝒳, p θ x * (1 - φ x)) θ) / probB := by
  classical
  simp only [Set.indicator_apply] at hB_pos ⊢
  have hpred_nn : ∀ x, 0 ≤ priorPredictive π p x := fun x ↦
    Finset.sum_nonneg fun θ _ ↦ mul_nonneg (hπ θ) (hp θ x)
  have hsplit : ∀ (W : Set Θ) (g : 𝒳 → ℝ),
      (∑ θ : Θ, if θ ∈ W then π θ * ∑ x : 𝒳, p θ x * g x else 0) =
      ∑ x : 𝒳, g x * posteriorMass π p W x * priorPredictive π p x := by
    intro W g
    have hterm : ∀ x : 𝒳, posteriorMass π p W x * priorPredictive π p x =
        ∑ θ : Θ, if θ ∈ W then π θ * p θ x else 0 := by
      intro x
      rw [posteriorMass_def]
      rcases (hpred_nn x).eq_or_lt with h0 | hpos
      · have hz : ∀ θ : Θ, π θ * p θ x = 0 := fun θ ↦ by
          have hle := Finset.single_le_sum (f := fun θ' ↦ π θ' * p θ' x)
            (fun θ' _ ↦ mul_nonneg (hπ θ') (hp θ' x)) (Finset.mem_univ θ)
          rw [← priorPredictive_def, ← h0] at hle
          exact le_antisymm hle (mul_nonneg (hπ θ) (hp θ x))
        rw [← h0, mul_zero]; symm; exact Finset.sum_eq_zero fun θ _ ↦ by split_ifs <;> simp [hz θ]
      · exact div_mul_cancel₀ _ hpos.ne'
    calc (∑ θ : Θ, if θ ∈ W then π θ * ∑ x : 𝒳, p θ x * g x else 0)
        = ∑ θ : Θ, ∑ x : 𝒳, if θ ∈ W then g x * (π θ * p θ x) else 0 := by
          refine Finset.sum_congr rfl fun θ _ ↦ ?_
          by_cases hθ : θ ∈ W
          · simp only [hθ, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
          · simp [hθ]
      _ = ∑ x : 𝒳, ∑ θ : Θ, if θ ∈ W then g x * (π θ * p θ x) else 0 := Finset.sum_comm
      _ = ∑ x : 𝒳, g x * (∑ θ : Θ, if θ ∈ W then π θ * p θ x else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun θ _ ↦ by split_ifs <;> simp
      _ = ∑ x : 𝒳, g x * posteriorMass π p W x * priorPredictive π p x := by
          refine Finset.sum_congr rfl fun x _ ↦ by rw [← hterm x, mul_assoc]
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hB_pos.le
  have hLHS : (∑ θ : Θ, if θ ∈ B then π θ * ∑ x : 𝒳, p θ x * posteriorMass π p V x else 0) =
      ∑ x : 𝒳, posteriorMass π p V x * posteriorMass π p B x * priorPredictive π p x :=
    hsplit B (posteriorMass π p V)
  have hRHS1 : (∑ θ : Θ, if θ ∈ B then π θ * ∑ x : 𝒳, p θ x * φ x else 0) =
      ∑ x : 𝒳, φ x * posteriorMass π p B x * priorPredictive π p x := hsplit B φ
  have hRHS2 : (∑ θ : Θ, if θ ∈ V then π θ * ∑ x : 𝒳, p θ x * (1 - φ x) else 0) =
      ∑ x : 𝒳, (1 - φ x) * posteriorMass π p V x * priorPredictive π p x :=
    hsplit V (fun x ↦ 1 - φ x)
  rw [hLHS, hRHS1, hRHS2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hV_Icc := posteriorMass_mem_Icc hπ hp V x
  have hB_Icc := posteriorMass_mem_Icc hπ hp B x
  have hφ_Icc := hφ x
  have h2 : φ x * (posteriorMass π p V x * posteriorMass π p B x) ≤
      φ x * posteriorMass π p B x := by
    gcongr
    · exact hφ_Icc.1
    · exact mul_le_of_le_one_left hB_Icc.1 hV_Icc.2
  have h3 : (1 - φ x) * (posteriorMass π p V x * posteriorMass π p B x) ≤
      (1 - φ x) * posteriorMass π p V x := by
    gcongr
    · linarith [hφ_Icc.2]
    · exact mul_le_of_le_one_right hV_Icc.1 hB_Icc.2
  have hcomb : posteriorMass π p V x * posteriorMass π p B x ≤
      φ x * posteriorMass π p B x + (1 - φ x) * posteriorMass π p V x := by linarith
  calc posteriorMass π p V x * posteriorMass π p B x * priorPredictive π p x
      ≤ (φ x * posteriorMass π p B x + (1 - φ x) * posteriorMass π p V x) *
          priorPredictive π p x := mul_le_mul_of_nonneg_right hcomb (hpred_nn x)
    _ = φ x * posteriorMass π p B x * priorPredictive π p x +
          (1 - φ x) * posteriorMass π p V x * priorPredictive π p x := by ring

end DiscreteBayes

/-! ### 2. Strictly positive priors on finite parameter spaces -/

section Priors

/-- Predicate that a prior mass function `π : Θ → ℝ` is a probability mass function supported on
`S : Finset Θ` with strictly positive mass at every `θ ∈ S`. -/
def IsPositivePriorOn {Θ : Type*} (S : Finset Θ) (π : Θ → ℝ) : Prop :=
  (∀ θ ∈ S, 0 < π θ) ∧ (∀ θ ∉ S, π θ = 0) ∧ ∑ θ ∈ S, π θ = 1

/-- Definitional unfolding of `IsPositivePriorOn`. -/
theorem isPositivePriorOn_def {Θ : Type*} (S : Finset Θ) (π : Θ → ℝ) :
    IsPositivePriorOn S π =
      ((∀ θ ∈ S, 0 < π θ) ∧ (∀ θ ∉ S, π θ = 0) ∧ ∑ θ ∈ S, π θ = 1) := by rfl

@[simp, grind =]
theorem isPositivePriorOn_iff {Θ : Type*} {S : Finset Θ} {π : Θ → ℝ} :
    IsPositivePriorOn S π ↔ (∀ θ ∈ S, 0 < π θ) ∧ (∀ θ ∉ S, π θ = 0) ∧ ∑ θ ∈ S, π θ = 1 := by
  rfl

/-- Every `IsPositivePriorOn S π` is globally nonnegative. -/
theorem IsPositivePriorOn.nonneg {Θ : Type*} {S : Finset Θ} {π : Θ → ℝ}
    (h : IsPositivePriorOn S π) (θ : Θ) : 0 ≤ π θ := by
  by_cases hθ : θ ∈ S
  · exact (h.1 θ hθ).le
  · exact (h.2.1 θ hθ).ge

/-- Hierarchical prior on a finite disjoint union $\Theta = \bigsqcup_{\ell \in L} T_\ell$,
uniform on `L` and conditionally uniform on `T ℓ`. -/
noncomputable def hierarchicalPriorOn {Θ ι : Type*} (L : Finset ι)
    (T : ι → Finset Θ) (ℓOf : Θ → ι) (θ : Θ) : ℝ := by
  classical
  exact if ∃ ℓ ∈ L, θ ∈ T ℓ then 1 / ((L.card : ℝ) * ((T (ℓOf θ)).card : ℝ)) else 0

/-- Evaluation of `hierarchicalPriorOn` on a parameter `θ ∈ T ℓ` for `ℓ ∈ L`. -/
theorem hierarchicalPriorOn_of_mem {Θ ι : Type*} {L : Finset ι} {T : ι → Finset Θ}
    {ℓOf : Θ → ι} {ℓ : ι} {θ : Θ} (hℓL : ℓ ∈ L) (hθT : θ ∈ T ℓ) (hℓ : ℓOf θ = ℓ) :
    hierarchicalPriorOn L T ℓOf θ = 1 / ((L.card : ℝ) * ((T ℓ).card : ℝ)) := by
  classical
  have hex : ∃ ℓ' ∈ L, θ ∈ T ℓ' := ⟨ℓ, hℓL, hθT⟩
  simp [hierarchicalPriorOn, hex, hℓ]

/-- Uniform prior mass function on a finite parameter set `S : Finset Θ`. -/
noncomputable def uniformPriorOn {Θ : Type*} (S : Finset Θ) (θ : Θ) : ℝ := by
  classical
  exact if θ ∈ S then 1 / (S.card : ℝ) else 0

/-- Evaluation of `uniformPriorOn` on `θ ∈ S`. -/
theorem uniformPriorOn_of_mem {Θ : Type*} {S : Finset Θ} {θ : Θ} (hθ : θ ∈ S) :
    uniformPriorOn S θ = 1 / (S.card : ℝ) := by
  classical
  simp [uniformPriorOn, hθ]

/-- `hierarchicalPriorOn` satisfies `IsPositivePriorOn` on `S` whenever `S` is the disjoint union
of nonempty levels `T ℓ` over `ℓ ∈ L`. -/
theorem isPositivePriorOn_hierarchicalPriorOn {Θ ι : Type*}
    {S : Finset Θ} (L : Finset ι) (T : ι → Finset Θ) (ℓOf : Θ → ι)
    (hS : ∀ θ, θ ∈ S ↔ ∃ ℓ ∈ L, θ ∈ T ℓ)
    (hL : L.Nonempty) (hTne : ∀ ℓ ∈ L, (T ℓ).Nonempty)
    (hdisj : (L : Set ι).PairwiseDisjoint T)
    (hℓ : ∀ ℓ ∈ L, ∀ θ ∈ T ℓ, ℓOf θ = ℓ) :
    IsPositivePriorOn S (hierarchicalPriorOn L T ℓOf) := by
  classical
  have hbi : S = L.biUnion T := by
    ext θ; simp [hS]
  rw [isPositivePriorOn_iff]
  refine ⟨fun θ hθ ↦ ?_, fun θ hθ ↦ ?_, ?_⟩
  · obtain ⟨ℓ, hℓL, hθT⟩ := (hS θ).mp hθ
    rw [hierarchicalPriorOn_of_mem hℓL hθT (hℓ ℓ hℓL θ hθT)]
    have hL_pos : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
    have hT_pos : (0 : ℝ) < (T ℓ).card := by exact_mod_cast Finset.card_pos.mpr ⟨θ, hθT⟩
    positivity
  · have hnot : ¬ ∃ ℓ ∈ L, θ ∈ T ℓ := fun hex ↦ hθ ((hS θ).mpr hex)
    simp [hierarchicalPriorOn, hnot]
  · rw [hbi, Finset.sum_biUnion hdisj]
    have hL_pos : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
    calc ∑ ℓ ∈ L, ∑ θ ∈ T ℓ, hierarchicalPriorOn L T ℓOf θ
        = ∑ ℓ ∈ L, ∑ _θ ∈ T ℓ, (1 : ℝ) / (L.card * (T ℓ).card : ℝ) :=
          Finset.sum_congr rfl fun ℓ hℓL ↦ Finset.sum_congr rfl fun θ hθT ↦
            hierarchicalPriorOn_of_mem hℓL hθT (hℓ ℓ hℓL θ hθT)
      _ = ∑ ℓ ∈ L, (1 : ℝ) / (L.card : ℝ) := by
          refine Finset.sum_congr rfl fun ℓ hℓL ↦ ?_
          have hT_ne : ((T ℓ).card : ℝ) ≠ 0 := by exact_mod_cast (hTne ℓ hℓL).card_pos.ne'
          simp only [Finset.sum_const, nsmul_eq_mul]
          field_simp [hL_pos.ne', hT_ne]
      _ = 1 := by simp only [Finset.sum_const, nsmul_eq_mul]; field_simp [hL_pos.ne']

/-- `uniformPriorOn` satisfies `IsPositivePriorOn` on any nonempty `S : Finset Θ`. -/
theorem isPositivePriorOn_uniformPriorOn {Θ : Type*} (S : Finset Θ)
    (hS : S.Nonempty) : IsPositivePriorOn S (uniformPriorOn S) := by
  classical
  have hS_pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [isPositivePriorOn_iff]
  refine ⟨fun θ hθ ↦ ?_, fun θ hθ ↦ ?_, ?_⟩
  · rw [uniformPriorOn_of_mem hθ]; positivity
  · simp [uniformPriorOn, hθ]
  · calc ∑ θ ∈ S, uniformPriorOn S θ
        = ∑ _θ ∈ S, (1 : ℝ) / S.card :=
          Finset.sum_congr rfl fun θ hθ ↦ uniformPriorOn_of_mem hθ
      _ = 1 := by simp only [Finset.sum_const, nsmul_eq_mul]; field_simp [hS_pos.ne']

end Priors

/-! ### 3. Bernoulli Hellinger affinity and auxiliary analytic bounds -/

section HellingerAndAux

/-- Hellinger affinity $\rho(p, q) = \sqrt{pq} + \sqrt{(1-p)(1-q)}$ between Bernoulli($p$) and
Bernoulli($q$). -/
noncomputable def bernoulliHellingerAffinity (p q : unitInterval) : ℝ :=
  √((p : ℝ) * (q : ℝ)) + √((1 - (p : ℝ)) * (1 - (q : ℝ)))

/-- Definitional unfolding of `bernoulliHellingerAffinity`. -/
theorem bernoulliHellingerAffinity_def (p q : unitInterval) :
    bernoulliHellingerAffinity p q =
      √((p : ℝ) * (q : ℝ)) + √((1 - (p : ℝ)) * (1 - (q : ℝ))) := by rfl

/-- Bridge between `bernoulliHellingerAffinity` and `InformationTheory.hellingerAffinity` on
`ProbabilityTheory.bernoulliMeasure`. -/
theorem bernoulliHellingerAffinity_eq_hellingerAffinity (p q : unitInterval) :
    bernoulliHellingerAffinity p q =
      InformationTheory.hellingerAffinity
        (ProbabilityTheory.bernoulliMeasure true false p)
        (ProbabilityTheory.bernoulliMeasure true false q) := by
  let ξ : Measure Bool := Measure.count
  have hac : ∀ r : unitInterval, ProbabilityTheory.bernoulliMeasure true false r ≪ ξ := by
    intro r s hs
    have h0 : s = ∅ := by
      by_contra hne
      obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have := measure_mono_null (Set.singleton_subset_iff.mpr hb) hs
      simp [ξ] at this
    subst h0; simp
  rw [InformationTheory.hellingerAffinity_eq_integral_of_ac (hac p) (hac q),
    integral_fintype Integrable.of_finite]
  have hrn : ∀ (r : unitInterval) (b : Bool),
      ((ProbabilityTheory.bernoulliMeasure true false r).rnDeriv ξ b).toReal =
        (ProbabilityTheory.bernoulliMeasure true false r).real {b} := by
    intro r b
    have hset := Measure.setIntegral_toReal_rnDeriv (hac r) {b}
    simpa [ξ, Measure.real] using hset
  simp only [Fintype.sum_bool, smul_eq_mul, measureReal_def, ξ, Measure.count_singleton,
    ENNReal.toReal_one, one_mul]
  rw [hrn p true, hrn q true, hrn p false, hrn q false]
  have hpT : (ProbabilityTheory.bernoulliMeasure true false p).real {true} = (p : ℝ) :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)
  have hqT : (ProbabilityTheory.bernoulliMeasure true false q).real {true} = (q : ℝ) :=
    bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)
  have hpF : (ProbabilityTheory.bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
    bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl
  have hqF : (ProbabilityTheory.bernoulliMeasure true false q).real {false} = 1 - (q : ℝ) :=
    bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl
  rw [hpT, hqT, hpF, hqF, bernoulliHellingerAffinity_def]

/-- `bernoulliHellingerAffinity p q` is nonnegative. -/
theorem bernoulliHellingerAffinity_nonneg (p q : unitInterval) :
    0 ≤ bernoulliHellingerAffinity p q := by
  rw [bernoulliHellingerAffinity_def]
  positivity

/-- `bernoulliHellingerAffinity p q` is strictly positive whenever `0 < p` and `0 < q`. -/
theorem bernoulliHellingerAffinity_pos {p q : unitInterval} (hp0 : 0 < (p : ℝ))
    (hq0 : 0 < (q : ℝ)) : 0 < bernoulliHellingerAffinity p q := by
  rw [bernoulliHellingerAffinity_def]
  have h1 : 0 < √((p : ℝ) * (q : ℝ)) := Real.sqrt_pos.mpr (mul_pos hp0 hq0)
  linarith [Real.sqrt_nonneg ((1 - (p : ℝ)) * (1 - (q : ℝ)))]

/-- `bernoulliHellingerAffinity p q ≤ 1`. -/
theorem bernoulliHellingerAffinity_le_one (p q : unitInterval) :
    bernoulliHellingerAffinity p q ≤ 1 := by
  rw [bernoulliHellingerAffinity_eq_hellingerAffinity]
  exact InformationTheory.hellingerAffinity_le_one _ _

/-- `bernoulliHellingerAffinity p q < 1` whenever `p ≠ q`. -/
theorem bernoulliHellingerAffinity_lt_one_of_ne {p q : unitInterval} (hpq : p ≠ q) :
    bernoulliHellingerAffinity p q < 1 := by
  have hle := bernoulliHellingerAffinity_le_one p q
  refine lt_of_le_of_ne hle fun heq ↦ hpq ?_
  have hsq : InformationTheory.hellingerSq
      (ProbabilityTheory.bernoulliMeasure true false p)
      (ProbabilityTheory.bernoulliMeasure true false q) = 0 := by
    rw [InformationTheory.hellingerSq_eq_two_mul_one_sub_hellingerAffinity,
      ← bernoulliHellingerAffinity_eq_hellingerAffinity, heq]
    ring
  rw [InformationTheory.hellingerSq_eq_zero_iff] at hsq
  have hreal := congrArg (fun m : Measure Bool ↦ m.real {true}) hsq
  have hpT : (ProbabilityTheory.bernoulliMeasure true false p).real {true} = (p : ℝ) :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)
  have hqT : (ProbabilityTheory.bernoulliMeasure true false q).real {true} = (q : ℝ) :=
    bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)
  rw [hpT, hqT] at hreal
  exact Subtype.ext hreal

/-- Concave upper bound $\sqrt{1 - x} \le 1 - x / 2$ for all $x \le 1$. -/
theorem sqrt_one_sub_le_one_sub_half {x : ℝ} (hx1 : x ≤ 1) :
    √(1 - x) ≤ 1 - x / 2 := by
  rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - x / 2)]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])

/-- Sparse-regime upper bound on Bernoulli Hellinger affinity:
$\rho(p, q) \le 1 - \frac{1}{2}(\sqrt{p} - \sqrt{q})^2 + \frac{p q}{4}$. -/
theorem bernoulliHellingerAffinity_le_one_sub_half_sq_sqrt_sub (p q : unitInterval) :
    bernoulliHellingerAffinity p q ≤
      1 - (1 / 2 : ℝ) * (√(p : ℝ) - √(q : ℝ)) ^ 2 + (p : ℝ) * (q : ℝ) / 4 := by
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hq0 : 0 ≤ (q : ℝ) := q.2.1
  have hq1 : (q : ℝ) ≤ 1 := q.2.2
  have hsp : √(1 - (p : ℝ)) ≤ 1 - (p : ℝ) / 2 := sqrt_one_sub_le_one_sub_half hp1
  have hsq : √(1 - (q : ℝ)) ≤ 1 - (q : ℝ) / 2 := sqrt_one_sub_le_one_sub_half hq1
  rw [bernoulliHellingerAffinity_def, Real.sqrt_mul hp0, Real.sqrt_mul (sub_nonneg.mpr hp1)]
  have hmul : √(1 - (p : ℝ)) * √(1 - (q : ℝ)) ≤ (1 - (p : ℝ) / 2) * (1 - (q : ℝ) / 2) :=
    mul_le_mul hsp hsq (Real.sqrt_nonneg _) (by linarith)
  have hsub_sq :
      (√(p : ℝ) - √(q : ℝ)) ^ 2 = (p : ℝ) + (q : ℝ) - 2 * (√(p : ℝ) * √(q : ℝ)) := by
    rw [sub_sq, Real.sq_sqrt hp0, Real.sq_sqrt hq0]; ring
  linarith

/-- Compound-exponential upper bound $(1 + x / r)^r \le e^x$ for $r \ge 1$ and $x \ge -r$. -/
theorem one_add_div_pow_le_exp {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : -(r : ℝ) ≤ x) :
    (1 + x / r) ^ r ≤ Real.exp x := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hbase_nn : 0 ≤ 1 + x / r := by
    rw [show 1 + x / r = (r + x) / r by field_simp [hr_pos.ne']]
    exact div_nonneg (by linarith) hr_pos.le
  have h1 : 1 + x / r ≤ Real.exp (x / r) := by linarith [Real.add_one_le_exp (x / r)]
  calc (1 + x / r) ^ r ≤ (Real.exp (x / r)) ^ r := pow_le_pow_left₀ hbase_nn h1 r
    _ = Real.exp ((r : ℝ) * (x / r)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp x := by field_simp [hr_pos.ne']

/-- Real-exponent compound-exponential upper bound $(1 + x / r)^s \le \exp(s x / r)$ for
$0 < r$, $0 \le s$, and $-r \le x$. -/
theorem one_add_div_rpow_le_exp {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) {x : ℝ} (hx : -r ≤ x) :
    (1 + x / r) ^ s ≤ Real.exp (s * x / r) := by
  have hbase_nn : 0 ≤ 1 + x / r := by
    rw [show 1 + x / r = (r + x) / r by field_simp [hr.ne']]
    exact div_nonneg (by linarith) hr.le
  have h1 : 1 + x / r ≤ Real.exp (x / r) := by linarith [Real.add_one_le_exp (x / r)]
  calc (1 + x / r) ^ s ≤ (Real.exp (x / r)) ^ s := Real.rpow_le_rpow hbase_nn h1 hs
    _ = Real.exp (x / r * s) := (Real.exp_mul (x / r) s).symm
    _ = Real.exp (s * x / r) := by congr 1; ring

/-- Geometric-tail bound $\frac{e^{-C x}}{1 - e^{-x}} \le e^{-C x / 4}$ for $C \ge 2$ and
$x \ge \sqrt{2 / C}$. -/
theorem exp_neg_mul_div_one_sub_exp_neg_le {C x : ℝ} (hC : 2 ≤ C)
    (hx : Real.sqrt (2 / C) ≤ x) :
    Real.exp (-C * x) / (1 - Real.exp (-x)) ≤ Real.exp (-C * x / 4) := by
  have hC_pos : 0 < C := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos (by norm_num) hC_pos)) hx
  have h1mx : x * Real.exp (-x) ≤ 1 - Real.exp (-x) := by
    have hexp_ge : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hmul : (1 + x) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos (-x)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have hC_step : Real.exp (-(C - 1) * x) ≤ Real.exp (-C * x / 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hCx_lb : 2 / x ≤ C * x := by
    have hsq : 2 / C ≤ x ^ 2 := by
      calc 2 / C = (Real.sqrt (2 / C)) ^ 2 := by
            rw [Real.sq_sqrt (div_nonneg (by norm_num) hC_pos.le)]
        _ ≤ x ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
    rw [div_le_iff₀ hx_pos]
    calc (2 : ℝ) = C * (2 / C) := by field_simp [hC_pos.ne']
      _ ≤ C * x ^ 2 := mul_le_mul_of_nonneg_left hsq hC_pos.le
      _ = C * x * x := by ring
  have hCx4_lb : 1 / (2 * x) ≤ C * x / 4 := by
    have hmul : (2 : ℝ) ≤ C * x * x := (div_le_iff₀ hx_pos).mp hCx_lb
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hy_bound : ∀ y : ℝ, 0 < y → y * Real.exp (-y / 2) ≤ 1 := by
    intro y hy
    have hexp_ge : 1 + (y / 2 - 1) ≤ Real.exp (y / 2 - 1) := by
      linarith [Real.add_one_le_exp (y / 2 - 1)]
    have he1 : Real.exp 1 * (y / 2) ≤ Real.exp (y / 2) := by
      have := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos 1).le
      rw [← Real.exp_add, add_sub_cancel] at this
      linarith
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hy_le : y ≤ Real.exp (y / 2) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hy_le (Real.exp_pos (-y / 2)).le
    rw [← Real.exp_add, show y / 2 + -y / 2 = 0 by ring, Real.exp_zero] at hmul
    exact hmul
  have hxinv_exp : (1 / x) * Real.exp (-C * x / 4) ≤ 1 := by
    have h1 := hy_bound (1 / x) (one_div_pos.mpr hx_pos)
    have h2 : Real.exp (-C * x / 4) ≤ Real.exp (-(1 / x) / 2) := by
      apply Real.exp_le_exp.mpr
      have : -(1 / x) / 2 = -(1 / (2 * x)) := by ring
      linarith
    calc (1 / x) * Real.exp (-C * x / 4)
        ≤ (1 / x) * Real.exp (-(1 / x) / 2) :=
          mul_le_mul_of_nonneg_left h2 (one_div_pos.mpr hx_pos).le
      _ ≤ 1 := h1
  calc Real.exp (-C * x) / (1 - Real.exp (-x))
      ≤ Real.exp (-C * x) / (x * Real.exp (-x)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos hx_pos (Real.exp_pos _)) h1mx
    _ = (1 / x) * Real.exp (-(C - 1) * x) := by
        rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, neg_neg]
        calc Real.exp (-C * x) * (x⁻¹ * Real.exp x)
            = x⁻¹ * (Real.exp (-C * x) * Real.exp x) := by ring
          _ = (1 / x) * Real.exp (-(C - 1) * x) := by
              rw [one_div, ← Real.exp_add]; congr 2; ring
    _ ≤ (1 / x) * Real.exp (-C * x / 2) :=
        mul_le_mul_of_nonneg_left hC_step (one_div_pos.mpr hx_pos).le
    _ = ((1 / x) * Real.exp (-C * x / 4)) * Real.exp (-C * x / 4) := by
        have : -C * x / 2 = -C * x / 4 + -C * x / 4 := by ring
        rw [this, Real.exp_add]; ring
    _ ≤ 1 * Real.exp (-C * x / 4) :=
        mul_le_mul_of_nonneg_right hxinv_exp (Real.exp_pos _).le
    _ = Real.exp (-C * x / 4) := one_mul _

end HellingerAndAux

end Papers.arxiv_2005_01362
