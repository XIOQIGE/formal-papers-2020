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

public import PaperLib.Statistics.InferentialModel.Calibration
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2005_01362.PosteriorDisintegration

import Mathlib.MeasureTheory.Measure.Real

/-!
# Credible-to-Confidence Conversion and Posterior-Odds Hypothesis Testing

This module formalizes the frequentist coverage conversion lemmas of Section 5 and the
posterior-odds hypothesis testing theorem (along with Type I, Type II, and power bounds) of
Section 6 in van Waaij and Kleijn (`arXiv:2005.01362v1`) under standard Lean axioms:

1. **Posterior tail probability and exact credible-set coverage**:
   `prob_posterior_ge_one_sub_of_expectation_ge` (Markov lower bound on posterior concentration
   events), `prob_mem_credibleSet_ge_of_exact_contraction`, and its bridge
   `isConfidenceRegion_of_exact_posterior_contraction` to `ProbabilityTheory.IsConfidenceRegion`.
2. **Posterior-odds testing**:
   `posteriorOdds`, Type I error tail bounds `prob_posteriorOdds_gt_le_of_both` and
   `prob_posteriorOdds_gt_le`, non-strict threshold variants `prob_posteriorOdds_ge_le_of_both`
   and `prob_posteriorOdds_ge_le`, Type II error bound `prob_posteriorOdds_lt_le_of_both`, and
   test power lower bound `prob_posteriorOdds_gt_ge_of_both`.

## Main declarations

- `Papers.arxiv_2005_01362.prob_posterior_ge_one_sub_of_expectation_ge`,
  `Papers.arxiv_2005_01362.prob_mem_credibleSet_ge_of_exact_contraction`,
  `Papers.arxiv_2005_01362.isConfidenceRegion_of_exact_posterior_contraction`.
- `Papers.arxiv_2005_01362.posteriorOdds`,
  `Papers.arxiv_2005_01362.prob_posteriorOdds_gt_le_of_both`,
  `Papers.arxiv_2005_01362.prob_posteriorOdds_gt_le`,
  `Papers.arxiv_2005_01362.prob_posteriorOdds_lt_le_of_both`,
  `Papers.arxiv_2005_01362.prob_posteriorOdds_gt_ge_of_both`.

## Source correspondence

- `hierarchicalprior.tex`: Section 5 (Lemmas 5.1 and 5.2) and Section 6 (Theorem 6.1,
  lines 1249–1253).
-/

public section

namespace Papers.arxiv_2005_01362

open MeasureTheory ProbabilityTheory Set

/-! ### 1. Markov bound for posterior concentration and exact credible-set coverage -/

/-- Markov lower bound on posterior concentration probability: if $x \mapsto \Pi_n(B_n(x) \mid x)$
is bounded above by `1` with expectation at least `1 - a`, then for every `0 < r`,
$P(\Pi_n(B_n(X) \mid X) \ge 1 - r) \ge 1 - a / r$. -/
theorem prob_posterior_ge_one_sub_of_expectation_ge {𝒳 : Type*} [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    (postMap : 𝒳 → ℝ) (h_le_one : ∀ x, postMap x ≤ 1)
    {a r : ℝ} (hr : 0 < r) (hexp : 1 - a ≤ ∫ x, postMap x ∂P) :
    1 - a / r ≤ P.real {x | 1 - r ≤ postMap x} := by
  let E : Set 𝒳 := {x | 1 - r ≤ postMap x}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hcompl : P.real Eᶜ = 1 - P.real E := probReal_compl_eq_one_sub hE
  have hint1 : Integrable postMap P := Integrable.of_finite
  have hint2 : Integrable (fun x ↦ if x ∈ E then (1 : ℝ) else 1 - r) P := Integrable.of_finite
  have hpt : ∀ x, postMap x ≤ if x ∈ E then (1 : ℝ) else 1 - r := by
    intro x
    by_cases hx : x ∈ E
    · simpa [hx] using h_le_one x
    · have hnot : postMap x < 1 - r := by
        have hx' : ¬ (1 - r ≤ postMap x) := hx
        linarith
      simpa [hx] using hnot.le
  have hbound : ∫ x, postMap x ∂P ≤ P.real E + (1 - r) * P.real Eᶜ := by
    calc ∫ x, postMap x ∂P
        ≤ ∫ x, (if x ∈ E then (1 : ℝ) else 1 - r) ∂P := integral_mono hint1 hint2 hpt
      _ = ∫ x, (E.indicator (1 : 𝒳 → ℝ) x + (1 - r) * Eᶜ.indicator (1 : 𝒳 → ℝ) x) ∂P := by
          refine integral_congr_ae (ae_of_all P fun x ↦ ?_)
          by_cases hx : x ∈ E
          · simp [hx, Set.indicator_of_mem, Set.indicator_of_notMem]
          · simp [hx, Set.indicator_of_mem, Set.indicator_of_notMem]
      _ = P.real E + (1 - r) * P.real Eᶜ := by
          rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
            integral_indicator_one hE, integral_indicator_one hE.compl]
  rw [hcompl] at hbound
  have hrP : r - a ≤ r * P.real E := by linarith
  rw [← mul_le_mul_iff_right₀ hr]
  calc r * (1 - a / r) = r - a := by field_simp [hr.ne']
    _ ≤ r * P.real E := hrP

/-- Frequentist coverage of credible sets under singleton posterior contraction: if `π, p ≥ 0`,
`D` is a `(1 - α)`-credible set (`α < 1`) with respect to `posteriorMass π p`, and
`1 - x_n ≤ ∫ x, posteriorMass π p {θ₀} x ∂P`, then
`1 - x_n / (1 - α) ≤ P.real {x | θ₀ ∈ D x}`. -/
theorem prob_mem_credibleSet_ge_of_exact_contraction {Θ 𝒳 : Type*} [Fintype Θ] [Finite 𝒳]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {π : Θ → ℝ} {p : Θ → 𝒳 → ℝ} (hπ : ∀ θ, 0 ≤ π θ) (hp : ∀ θ x, 0 ≤ p θ x)
    (θ₀ : Θ) (D : 𝒳 → Set Θ) {α x_n : ℝ} (hα1 : α < 1)
    (hcred : ∀ x, 1 - α ≤ posteriorMass π p (D x) x)
    (hpost : 1 - x_n ≤ ∫ x, posteriorMass π p {θ₀} x ∂P) :
    1 - x_n / (1 - α) ≤ P.real {x | θ₀ ∈ D x} := by
  have hr_pos : 0 < 1 - α := sub_pos.mpr hα1
  by_contra hlt
  push Not at hlt
  let gap : ℝ := (1 - x_n / (1 - α)) - P.real {x | θ₀ ∈ D x}
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hlim : ∃ r ∈ Ioo α 1, P.real {x | θ₀ ∈ D x} < 1 - x_n / (1 - r) := by
    rcases le_or_gt x_n 0 with hx0 | hxpos
    · refine ⟨(α + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have hpos2 : 0 < 1 - (α + 1) / 2 := by linarith
      have hle2 : 1 - (α + 1) / 2 ≤ 1 - α := by linarith
      have hneg : (-x_n) / (1 - α) ≤ (-x_n) / (1 - (α + 1) / 2) :=
        div_le_div_of_nonneg_left (neg_nonneg.mpr hx0) hpos2 hle2
      have hneg1 : (-x_n) / (1 - α) = -(x_n / (1 - α)) := by ring
      have hneg2 : (-x_n) / (1 - (α + 1) / 2) = -(x_n / (1 - (α + 1) / 2)) := by ring
      linarith
    · let δ := (1 - α) ^ 2 * (gap / 2) / (x_n + (1 - α) * (gap / 2))
      have hden_pos : 0 < x_n + (1 - α) * (gap / 2) := by positivity
      have hδ_pos : 0 < δ := by positivity
      have hδ_lt : δ < 1 - α := by
        rw [div_lt_iff₀ hden_pos]
        have : (1 - α) ^ 2 * (gap / 2) < (1 - α) * (x_n + (1 - α) * (gap / 2)) := by nlinarith
        linarith
      refine ⟨α + δ, ⟨by linarith, by linarith⟩, ?_⟩
      have hdiff : x_n / (1 - (α + δ)) - x_n / (1 - α) ≤ gap / 2 := by
        have h1mr : 1 - (α + δ) = (1 - α) - δ := by ring
        rw [h1mr, div_sub_div _ _ (by linarith : (1 - α) - δ ≠ 0) hr_pos.ne']
        rw [div_le_iff₀ (mul_pos (by linarith : 0 < (1 - α) - δ) hr_pos)]
        have hmul_eq : δ * (x_n + (1 - α) * (gap / 2)) = (1 - α) ^ 2 * (gap / 2) :=
          div_mul_cancel₀ _ hden_pos.ne'
        nlinarith
      linarith [show gap = (1 - x_n / (1 - α)) - P.real {x | θ₀ ∈ D x} from rfl]
  obtain ⟨r, hr, hcontra⟩ := hlim
  have hr_pos' : 0 < 1 - r := sub_pos.mpr hr.2
  have hmr := prob_posterior_ge_one_sub_of_expectation_ge P (posteriorMass π p {θ₀})
    (fun x ↦ (posteriorMass_mem_Icc hπ hp {θ₀} x).2) (a := x_n) (r := 1 - r) hr_pos' hpost
  have hsubr : {x | 1 - (1 - r) ≤ posteriorMass π p {θ₀} x} ⊆ {x | θ₀ ∈ D x} := by
    intro x hx
    change 1 - (1 - r) ≤ posteriorMass π p {θ₀} x at hx
    by_contra hnot
    have hdisj : Disjoint {θ₀} (D x) := Set.disjoint_singleton_left.mpr hnot
    have hsum := posteriorMass_add_le_one_of_disjoint hπ hp hdisj x
    linarith [hcred x, hr.1]
  have hPm := measureReal_mono (μ := P) hsubr
  linarith

/-- Bridge to `ProbabilityTheory.IsConfidenceRegion`: a `(1 - α)`-credible region `D(x) ⊆ Θ₀` is a
`(1 - x_n / (1 - α))`-confidence region whenever every `θ₀ ∈ Θ₀` has expected singleton posterior
mass at least `1 - x_n`. -/
theorem isConfidenceRegion_of_exact_posterior_contraction {Θ 𝒳 : Type*} [Fintype Θ] [Finite 𝒳]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (P : Θ → Measure 𝒳) [∀ θ, IsProbabilityMeasure (P θ)]
    {π : Θ → ℝ} {p : Θ → 𝒳 → ℝ} (hπ : ∀ θ, 0 ≤ π θ) (hp : ∀ θ x, 0 ≤ p θ x)
    (Θ₀ : Set Θ) (D : 𝒳 → Set Θ) (hD_sub : ∀ x, D x ⊆ Θ₀) {α x_n : ℝ} (hα1 : α < 1)
    (hcred : ∀ x, 1 - α ≤ posteriorMass π p (D x) x)
    (hpost : ∀ θ₀ ∈ Θ₀, 1 - x_n ≤ ∫ x, posteriorMass π p {θ₀} x ∂(P θ₀)) :
    IsConfidenceRegion P Θ₀ D (x_n / (1 - α)) := by
  rw [isConfidenceRegion_iff]
  exact ⟨hD_sub, fun θ₀ hθ₀ ↦ prob_mem_credibleSet_ge_of_exact_contraction (P θ₀) hπ hp θ₀ D
    hα1 hcred (hpost θ₀ hθ₀)⟩

/-! ### 2. Posterior-odds testing, Type I/II error bounds, and test power -/

/-- Posterior odds $F(x) = \Pi(B \mid x) / \Pi(A \mid x)$ for testing $H_0 : \theta_0 \in A$
against $H_1 : \theta_0 \in B$. -/
noncomputable def posteriorOdds {Θ 𝒳 : Type*} [Fintype Θ]
    (π : Θ → ℝ) (p : Θ → 𝒳 → ℝ) (A B : Set Θ) (x : 𝒳) : ℝ :=
  posteriorMass π p B x / posteriorMass π p A x

/-- Definitional unfolding of `posteriorOdds`. -/
theorem posteriorOdds_def {Θ 𝒳 : Type*} [Fintype Θ]
    (π : Θ → ℝ) (p : Θ → 𝒳 → ℝ) (A B : Set Θ) (x : 𝒳) :
    posteriorOdds π p A B x = posteriorMass π p B x / posteriorMass π p A x := by rfl

/-- Posterior-odds tail bound with separate null and alternative posterior expectations: if
`1 - a ≤ ∫ x, posteriorMass π p A x ∂P`, `∫ x, posteriorMass π p B x ∂P ≤ b`, and `0 < r`, then
`P.real {x | r < posteriorOdds π p A B x} ≤ 2 * a + 2 * b / r`. -/
theorem prob_posteriorOdds_gt_le_of_both {Θ 𝒳 : Type*} [Fintype Θ] [Finite 𝒳]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {π : Θ → ℝ} {p : Θ → 𝒳 → ℝ} (hπ : ∀ θ, 0 ≤ π θ) (hp : ∀ θ x, 0 ≤ p θ x)
    (A B : Set Θ) {a b r : ℝ} (hr : 0 < r)
    (hA : 1 - a ≤ ∫ x, posteriorMass π p A x ∂P)
    (hB : ∫ x, posteriorMass π p B x ∂P ≤ b) :
    P.real {x | r < posteriorOdds π p A B x} ≤ 2 * a + 2 * b / r := by
  let E : Set 𝒳 := {x | 1 / 2 ≤ posteriorMass π p A x}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hmarkov := prob_posterior_ge_one_sub_of_expectation_ge P (posteriorMass π p A)
    (fun x ↦ (posteriorMass_mem_Icc hπ hp A x).2) (a := a) (r := 1 / 2) (by norm_num) hA
  have hEc : P.real Eᶜ ≤ 2 * a := by
    rw [probReal_compl_eq_one_sub hE]; linarith
  let F : Set 𝒳 := {x | r < posteriorOdds π p A B x}
  let G : Set 𝒳 := {x | r / 2 ≤ posteriorMass π p B x}
  have hF_sub : F ⊆ Eᶜ ∪ G := by
    intro x hx
    change r < posteriorMass π p B x / posteriorMass π p A x at hx
    by_cases hxE : x ∈ E
    · right
      change r / 2 ≤ posteriorMass π p B x
      have hA_ge : 1 / 2 ≤ posteriorMass π p A x := hxE
      have hA_pos : 0 < posteriorMass π p A x := lt_of_lt_of_le (by norm_num) hA_ge
      have hmul : r * posteriorMass π p A x < posteriorMass π p B x := (lt_div_iff₀ hA_pos).mp hx
      nlinarith
    · exact Or.inl hxE
  have hG_le : P.real G ≤ 2 * b / r := by
    have hpt : ∀ x, (r / 2) * G.indicator (1 : 𝒳 → ℝ) x ≤ posteriorMass π p B x := by
      intro x
      by_cases hxG : x ∈ G
      · simpa [hxG, G] using (show r / 2 ≤ posteriorMass π p B x from hxG)
      · simpa [hxG] using (posteriorMass_mem_Icc hπ hp B x).1
    have hint : (r / 2) * P.real G ≤ ∫ x, posteriorMass π p B x ∂P := by
      rw [← integral_indicator_one (Set.toFinite G).measurableSet, ← integral_const_mul]
      exact integral_mono Integrable.of_finite Integrable.of_finite hpt
    have hmul : (r / 2) * P.real G ≤ b := hint.trans hB
    rw [le_div_iff₀ hr]; linarith
  exact (measureReal_mono hF_sub).trans ((measureReal_union_le Eᶜ G).trans (add_le_add hEc hG_le))

/-- Posterior-odds Type I error bound for disjoint hypotheses `A` and `B`: if
`1 - a ≤ ∫ x, posteriorMass π p A x ∂P` and `0 < r`, then
`P.real {x | r < posteriorOdds π p A B x} ≤ 2 * a * (1 + 1 / r)`. -/
theorem prob_posteriorOdds_gt_le {Θ 𝒳 : Type*} [Fintype Θ] [Finite 𝒳]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {π : Θ → ℝ} {p : Θ → 𝒳 → ℝ} (hπ : ∀ θ, 0 ≤ π θ) (hp : ∀ θ x, 0 ≤ p θ x)
    {A B : Set Θ} (hAB : Disjoint A B) {a r : ℝ} (hr : 0 < r)
    (hA : 1 - a ≤ ∫ x, posteriorMass π p A x ∂P) :
    P.real {x | r < posteriorOdds π p A B x} ≤ 2 * a * (1 + 1 / r) := by
  have hB : ∫ x, posteriorMass π p B x ∂P ≤ a := by
    have hpt : ∀ x, posteriorMass π p B x ≤ 1 - posteriorMass π p A x := fun x ↦ by
      linarith [posteriorMass_add_le_one_of_disjoint hπ hp hAB x]
    have hint : ∫ x, posteriorMass π p B x ∂P ≤ ∫ x, (1 - posteriorMass π p A x) ∂P :=
      integral_mono Integrable.of_finite Integrable.of_finite hpt
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
      smul_eq_mul, mul_one] at hint
    linarith
  have h := prob_posteriorOdds_gt_le_of_both P hπ hp A B hr hA hB
  linarith [show 2 * a + 2 * a / r = 2 * a * (1 + 1 / r) by ring]

/-- Non-strict threshold variant of `prob_posteriorOdds_gt_le_of_both`: for `0 < r`,
`P.real {x | r ≤ posteriorOdds π p A B x} ≤ 2 * a + 2 * b / r` (and in fact on the division-free
rejection event `{x | r * posteriorMass π p A x ≤ posteriorMass π p B x}`). -/
theorem prob_posteriorOdds_ge_le_of_both {Θ 𝒳 : Type*} [Fintype Θ] [Finite 𝒳]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {π : Θ → ℝ} {p : Θ → 𝒳 → ℝ} (hπ : ∀ θ, 0 ≤ π θ) (hp : ∀ θ x, 0 ≤ p θ x)
    (A B : Set Θ) {a b r : ℝ} (hr : 0 < r)
    (hA : 1 - a ≤ ∫ x, posteriorMass π p A x ∂P)
    (hB : ∫ x, posteriorMass π p B x ∂P ≤ b) :
    P.real {x | r ≤ posteriorOdds π p A B x} ≤ 2 * a + 2 * b / r := by
  let E : Set 𝒳 := {x | 1 / 2 ≤ posteriorMass π p A x}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hmarkov := prob_posterior_ge_one_sub_of_expectation_ge P (posteriorMass π p A)
    (fun x ↦ (posteriorMass_mem_Icc hπ hp A x).2) (a := a) (r := 1 / 2) (by norm_num) hA
  have hEc : P.real Eᶜ ≤ 2 * a := by
    rw [probReal_compl_eq_one_sub hE]; linarith
  let F : Set 𝒳 := {x | r ≤ posteriorOdds π p A B x}
  let G : Set 𝒳 := {x | r / 2 ≤ posteriorMass π p B x}
  have hF_sub : F ⊆ Eᶜ ∪ G := by
    intro x hx
    change r ≤ posteriorMass π p B x / posteriorMass π p A x at hx
    by_cases hxE : x ∈ E
    · right
      change r / 2 ≤ posteriorMass π p B x
      have hA_ge : 1 / 2 ≤ posteriorMass π p A x := hxE
      have hA_pos : 0 < posteriorMass π p A x := lt_of_lt_of_le (by norm_num) hA_ge
      have hmul : r * posteriorMass π p A x ≤ posteriorMass π p B x := (le_div_iff₀ hA_pos).mp hx
      nlinarith
    · exact Or.inl hxE
  have hG_le : P.real G ≤ 2 * b / r := by
    have hpt : ∀ x, (r / 2) * G.indicator (1 : 𝒳 → ℝ) x ≤ posteriorMass π p B x := by
      intro x
      by_cases hxG : x ∈ G
      · simpa [hxG, G] using (show r / 2 ≤ posteriorMass π p B x from hxG)
      · simpa [hxG] using (posteriorMass_mem_Icc hπ hp B x).1
    have hint : (r / 2) * P.real G ≤ ∫ x, posteriorMass π p B x ∂P := by
      rw [← integral_indicator_one (Set.toFinite G).measurableSet, ← integral_const_mul]
      exact integral_mono Integrable.of_finite Integrable.of_finite hpt
    have hmul : (r / 2) * P.real G ≤ b := hint.trans hB
    rw [le_div_iff₀ hr]; linarith
  exact (measureReal_mono hF_sub).trans ((measureReal_union_le Eᶜ G).trans (add_le_add hEc hG_le))

/-- Non-strict threshold variant of `prob_posteriorOdds_gt_le` for disjoint `A` and `B`. -/
theorem prob_posteriorOdds_ge_le {Θ 𝒳 : Type*} [Fintype Θ] [Finite 𝒳]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {π : Θ → ℝ} {p : Θ → 𝒳 → ℝ} (hπ : ∀ θ, 0 ≤ π θ) (hp : ∀ θ x, 0 ≤ p θ x)
    {A B : Set Θ} (hAB : Disjoint A B) {a r : ℝ} (hr : 0 < r)
    (hA : 1 - a ≤ ∫ x, posteriorMass π p A x ∂P) :
    P.real {x | r ≤ posteriorOdds π p A B x} ≤ 2 * a * (1 + 1 / r) := by
  have hB : ∫ x, posteriorMass π p B x ∂P ≤ a := by
    have hpt : ∀ x, posteriorMass π p B x ≤ 1 - posteriorMass π p A x := fun x ↦ by
      linarith [posteriorMass_add_le_one_of_disjoint hπ hp hAB x]
    have hint : ∫ x, posteriorMass π p B x ∂P ≤ ∫ x, (1 - posteriorMass π p A x) ∂P :=
      integral_mono Integrable.of_finite Integrable.of_finite hpt
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
      smul_eq_mul, mul_one] at hint
    linarith
  have h := prob_posteriorOdds_ge_le_of_both P hπ hp A B hr hA hB
  linarith [show 2 * a + 2 * a / r = 2 * a * (1 + 1 / r) by ring]

/-- Type II error bound under the alternative (`θ₀ ∈ B`): when `0 < posteriorMass π p B x` and
`0 < posteriorMass π p A x` for all `x`, `1 - a ≤ ∫ x, posteriorMass π p B x ∂P`, and
`∫ x, posteriorMass π p A x ∂P ≤ b`, the non-rejection probability `P.real {x | F(x) ≤ r}` (and
hence `P.real {x | F(x) < r}`) is at most `2 * a + 2 * b * r`. -/
theorem prob_posteriorOdds_le_le_of_both {Θ 𝒳 : Type*} [Fintype Θ] [Finite 𝒳]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {π : Θ → ℝ} {p : Θ → 𝒳 → ℝ} (hπ : ∀ θ, 0 ≤ π θ) (hp : ∀ θ x, 0 ≤ p θ x)
    {A B : Set Θ} (hA_pos : ∀ x, 0 < posteriorMass π p A x)
    (hB_pos : ∀ x, 0 < posteriorMass π p B x)
    {a b r : ℝ} (hr : 0 < r)
    (hB : 1 - a ≤ ∫ x, posteriorMass π p B x ∂P)
    (hA : ∫ x, posteriorMass π p A x ∂P ≤ b) :
    P.real {x | posteriorOdds π p A B x ≤ r} ≤ 2 * a + 2 * b * r := by
  have hrec := prob_posteriorOdds_ge_le_of_both P hπ hp B A (one_div_pos.mpr hr) hB hA
  have hset : {x | posteriorOdds π p A B x ≤ r} = {x | 1 / r ≤ posteriorOdds π p B A x} := by
    ext x
    simp only [Set.mem_ofPred_eq, posteriorOdds_def]
    rw [div_le_iff₀ (hA_pos x), le_div_iff₀ (hB_pos x), one_div_mul_eq_div, div_le_iff₀ hr,
      mul_comm]
  rw [hset]
  exact hrec.trans_eq (by field_simp [hr.ne'])

/-- Strict Type II error bound `P.real {x | posteriorOdds π p A B x < r} ≤ 2 * a + 2 * b * r` under
the alternative. -/
theorem prob_posteriorOdds_lt_le_of_both {Θ 𝒳 : Type*} [Fintype Θ] [Finite 𝒳]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {π : Θ → ℝ} {p : Θ → 𝒳 → ℝ} (hπ : ∀ θ, 0 ≤ π θ) (hp : ∀ θ x, 0 ≤ p θ x)
    {A B : Set Θ} (hA_pos : ∀ x, 0 < posteriorMass π p A x)
    (hB_pos : ∀ x, 0 < posteriorMass π p B x)
    {a b r : ℝ} (hr : 0 < r)
    (hB : 1 - a ≤ ∫ x, posteriorMass π p B x ∂P)
    (hA : ∫ x, posteriorMass π p A x ∂P ≤ b) :
    P.real {x | posteriorOdds π p A B x < r} ≤ 2 * a + 2 * b * r := by
  refine (measureReal_mono (μ := P) ?_).trans
    (prob_posteriorOdds_le_le_of_both P hπ hp hA_pos hB_pos hr hB hA)
  intro x hx
  change posteriorOdds π p A B x < r at hx
  change posteriorOdds π p A B x ≤ r
  exact le_of_lt hx

/-- Test power lower bound under the alternative:
`1 - (2 * a + 2 * b * r) ≤ P.real {x | r < posteriorOdds π p A B x}`. -/
theorem prob_posteriorOdds_gt_ge_of_both {Θ 𝒳 : Type*} [Fintype Θ] [Finite 𝒳]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {π : Θ → ℝ} {p : Θ → 𝒳 → ℝ} (hπ : ∀ θ, 0 ≤ π θ) (hp : ∀ θ x, 0 ≤ p θ x)
    {A B : Set Θ} (hA_pos : ∀ x, 0 < posteriorMass π p A x)
    (hB_pos : ∀ x, 0 < posteriorMass π p B x)
    {a b r : ℝ} (hr : 0 < r)
    (hB : 1 - a ≤ ∫ x, posteriorMass π p B x ∂P)
    (hA : ∫ x, posteriorMass π p A x ∂P ≤ b) :
    1 - (2 * a + 2 * b * r) ≤ P.real {x | r < posteriorOdds π p A B x} := by
  let S : Set 𝒳 := {x | r < posteriorOdds π p A B x}
  have hS : MeasurableSet S := (Set.toFinite S).measurableSet
  have hSc : Sᶜ = {x | posteriorOdds π p A B x ≤ r} := by
    ext x; simp [S]
  have hcompl : P.real Sᶜ = 1 - P.real S := probReal_compl_eq_one_sub hS
  have hle := prob_posteriorOdds_le_le_of_both P hπ hp hA_pos hB_pos hr hB hA
  rw [← hSc, hcompl] at hle
  linarith

end Papers.arxiv_2005_01362
