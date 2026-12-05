module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Shalev, Amichai Painsky, Irad
   Ben-Gal, "Neural Joint Entropy Estimation", arXiv:2012.11197 (v1),
   https://arxiv.org/abs/2012.11197v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11197.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Independence.InfinitePi

/-!
# Neural Joint Entropy Estimation: Compact Uniform Law of Large Numbers

Continuity-only Newey–McFadden (1994) compact uniform law of large numbers without Lipschitz
hypotheses, uniform almost-sure and in-probability convergence of the empirical classifier
cross-entropy estimator `empiricalClassifierCE` and its infimum over compact parameter sets, and a
non-vacuity witness on a compact parameter box with an i.i.d. `Measure.infinitePi` Bernoulli
process.

## Main declarations

- `integrable_comp_of_dominated`, `continuousOn_integral_of_dominated`: integrability and
  population-expectation continuity under dominated parameter-continuous integrands.
- `ae_forall_abs_empMean_sub_integral_lt_of_isCompact`,
  `ae_tendsto_sSup_empMean_sub_integral_of_isCompact`,
  `measurable_sSup_abs_empMean_sub_integral_of_isCompact`,
  `measurable_sInf_empMean_of_isCompact`,
  `tendstoInMeasure_sSup_empMean_sub_integral_of_isCompact`,
  `tendsto_measure_sSup_empMean_sub_integral_ge`, `uniformLLN_of_isCompact`: continuity-only
  compact uniform law of large numbers (almost surely and in probability).
- `abs_sInf_image_sub_sInf_image_le`, `abs_sInf_image_sub_sInf_image_le_sSup`: uniform stability
  of `sInf` over nonempty compact sets.
- `continuousOn_classifierCE_paramProb`,
  `ae_forall_abs_empiricalClassifierCE_sub_classifierCE_le_half`,
  `ae_tendsto_sSup_empiricalClassifierCE_sub_classifierCE`,
  `tendstoInMeasure_sSup_empiricalClassifierCE_sub_classifierCE`,
  `measurable_sInf_empiricalClassifierCE_paramProb`,
  `ae_tendsto_sInf_empiricalClassifierCE_paramProb`,
  `tendstoInMeasure_sInf_empiricalClassifierCE_paramProb`,
  `empiricalClassifierCE_uniform_convergence_sigmoid`: uniform convergence of
  `empiricalClassifierCE` and its empirical infimum over compact parameter sets.
- `exists_nontrivial_empiricalClassifierCE_uniform_convergence`: concrete non-vacuity witness on a
  compact `paramBox` and a non-degenerate i.i.d. `Measure.infinitePi` Bernoulli process.

## Source correspondence (`main.tex`)

- : `continuousOn_integral_of_dominated`,
  `ae_forall_abs_empMean_sub_integral_lt_of_isCompact`,
  `ae_tendsto_sSup_empMean_sub_integral_of_isCompact`,
  `tendstoInMeasure_sSup_empMean_sub_integral_of_isCompact`, `uniformLLN_of_isCompact`.
- : `ae_forall_abs_empiricalClassifierCE_sub_classifierCE_le_half`,
  `ae_tendsto_sSup_empiricalClassifierCE_sub_classifierCE`,
  `tendstoInMeasure_sSup_empiricalClassifierCE_sub_classifierCE`,
  `ae_tendsto_sInf_empiricalClassifierCE_paramProb`,
  `tendstoInMeasure_sInf_empiricalClassifierCE_paramProb`,
  `empiricalClassifierCE_uniform_convergence_sigmoid`.

## Formalization Notes

In `arXiv:2012.11197v1`, the literal finite-sample probability-1 statement at
 does not hold in general for fixed finite `n` (counterexamples live in a
separate module). This module formalizes the asymptotic uniform convergence (almost surely and in
probability) and the corresponding convergence of empirical infima over compact parameter sets.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2012_11197

/-! ### Compact Continuity-Only Uniform Law of Large Numbers -/

section CompactULLN

private lemma exists_countable_dense_subset_of_isCompact {P : Type*} [PseudoMetricSpace P]
    {Θ : Set P} (hΘ : IsCompact Θ) :
    ∃ D : Set P, D ⊆ Θ ∧ D.Countable ∧ Θ ⊆ closure D := by
  have htb : TotallyBounded Θ := hΘ.totallyBounded
  have hex : ∀ k : ℕ, ∃ t : Set P, t ⊆ Θ ∧ t.Finite ∧
      Θ ⊆ ⋃ y ∈ t, Metric.ball y ((k : ℝ) + 1)⁻¹ :=
    fun k ↦ Metric.finite_approx_of_totallyBounded htb ((k : ℝ) + 1)⁻¹ (by positivity)
  choose t ht_sub ht_fin ht_cov using hex
  refine ⟨⋃ k : ℕ, t k, Set.iUnion_subset ht_sub,
    Set.countable_iUnion fun k ↦ (ht_fin k).countable,
    fun θ hθ ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hmem := ht_cov k hθ
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨y, hy_mem, hy_ball⟩ := hmem
  refine ⟨y, Set.mem_iUnion.mpr ⟨k, hy_mem⟩, ?_⟩
  rw [Metric.mem_ball] at hy_ball
  exact hy_ball.trans (by simpa [one_div] using hk)

private lemma mem_closure_inter_ball_of_mem_closure {P : Type*} [PseudoMetricSpace P]
    {D : Set P} {θ θ₀ : P} {r : ℝ} (hθ_cl : θ ∈ closure D) (hθ_ball : θ ∈ Metric.ball θ₀ r) :
    θ ∈ closure (D ∩ Metric.ball θ₀ r) := by
  rw [Metric.mem_closure_iff] at hθ_cl ⊢
  intro ε hε
  have hr_pos : 0 < r - dist θ θ₀ := sub_pos.mpr (Metric.mem_ball.mp hθ_ball)
  obtain ⟨d, hdD, hd_dist⟩ := hθ_cl (min ε (r - dist θ θ₀)) (lt_min hε hr_pos)
  refine ⟨d, ⟨hdD, Metric.mem_ball.mpr ?_⟩, hd_dist.trans_le (min_le_left _ _)⟩
  have htri : dist d θ₀ ≤ dist d θ + dist θ θ₀ := dist_triangle d θ θ₀
  rw [dist_comm d θ] at htri
  linarith [hd_dist.trans_le (min_le_right ε (r - dist θ θ₀))]

private def upperBracket {P E : Type*} [PseudoMetricSpace P] (f : P → E → ℝ) (D : Set P)
    (θ₀ : P) (m : ℕ) (e : E) : ℝ :=
  sSup ((fun θ ↦ f θ e) '' (D ∩ Metric.ball θ₀ ((m : ℝ) + 1)⁻¹))

private def lowerBracket {P E : Type*} [PseudoMetricSpace P] (f : P → E → ℝ) (D : Set P)
    (θ₀ : P) (m : ℕ) (e : E) : ℝ :=
  sInf ((fun θ ↦ f θ e) '' (D ∩ Metric.ball θ₀ ((m : ℝ) + 1)⁻¹))

private lemma localNet_nonempty {P : Type*} [PseudoMetricSpace P] {Θ D : Set P}
    (hΘ_cl : Θ ⊆ closure D) {θ₀ : P} (hθ₀ : θ₀ ∈ Θ) (m : ℕ) :
    (D ∩ Metric.ball θ₀ ((m : ℝ) + 1)⁻¹).Nonempty := by
  have hcl := Metric.mem_closure_iff.mp (hΘ_cl hθ₀) ((m : ℝ) + 1)⁻¹ (by positivity)
  obtain ⟨d, hdD, hd⟩ := hcl
  exact ⟨d, hdD, Metric.mem_ball.mpr (by simpa [dist_comm] using hd)⟩

private lemma bddAbove_localNet_image {P E : Type*} [PseudoMetricSpace P] {Θ D : Set P}
    (hD_sub : D ⊆ Θ) {f : P → E → ℝ} {η : E → ℝ} (hf_bound : ∀ θ ∈ Θ, ∀ e, |f θ e| ≤ η e)
    (θ₀ : P) (m : ℕ) (e : E) :
    BddAbove ((fun θ ↦ f θ e) '' (D ∩ Metric.ball θ₀ ((m : ℝ) + 1)⁻¹)) :=
  ⟨η e, fun _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ (abs_le.mp (hf_bound θ (hD_sub hθ.1) e)).2⟩

private lemma bddBelow_localNet_image {P E : Type*} [PseudoMetricSpace P] {Θ D : Set P}
    (hD_sub : D ⊆ Θ) {f : P → E → ℝ} {η : E → ℝ} (hf_bound : ∀ θ ∈ Θ, ∀ e, |f θ e| ≤ η e)
    (θ₀ : P) (m : ℕ) (e : E) :
    BddBelow ((fun θ ↦ f θ e) '' (D ∩ Metric.ball θ₀ ((m : ℝ) + 1)⁻¹)) :=
  ⟨-η e, fun _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ (abs_le.mp (hf_bound θ (hD_sub hθ.1) e)).1⟩

private lemma abs_upperBracket_le {P E : Type*} [PseudoMetricSpace P] {Θ D : Set P}
    (hD_sub : D ⊆ Θ) (hΘ_cl : Θ ⊆ closure D) {f : P → E → ℝ} {η : E → ℝ}
    (hf_bound : ∀ θ ∈ Θ, ∀ e, |f θ e| ≤ η e) {θ₀ : P} (hθ₀ : θ₀ ∈ Θ) (m : ℕ) (e : E) :
    |upperBracket f D θ₀ m e| ≤ η e := by
  have hne : ((fun θ ↦ f θ e) '' (D ∩ Metric.ball θ₀ ((m : ℝ) + 1)⁻¹)).Nonempty :=
    (localNet_nonempty hΘ_cl hθ₀ m).image _
  refine abs_le.mpr ⟨?_, csSup_le hne fun _ ⟨θ, hθ, hEq⟩ ↦
    hEq ▸ (abs_le.mp (hf_bound θ (hD_sub hθ.1) e)).2⟩
  obtain ⟨y, hy⟩ := hne
  obtain ⟨θ, hθ, rfl⟩ := hy
  exact (abs_le.mp (hf_bound θ (hD_sub hθ.1) e)).1.trans
    (le_csSup (bddAbove_localNet_image hD_sub hf_bound θ₀ m e) ⟨θ, hθ, rfl⟩)

private lemma abs_lowerBracket_le {P E : Type*} [PseudoMetricSpace P] {Θ D : Set P}
    (hD_sub : D ⊆ Θ) (hΘ_cl : Θ ⊆ closure D) {f : P → E → ℝ} {η : E → ℝ}
    (hf_bound : ∀ θ ∈ Θ, ∀ e, |f θ e| ≤ η e) {θ₀ : P} (hθ₀ : θ₀ ∈ Θ) (m : ℕ) (e : E) :
    |lowerBracket f D θ₀ m e| ≤ η e := by
  have hne : ((fun θ ↦ f θ e) '' (D ∩ Metric.ball θ₀ ((m : ℝ) + 1)⁻¹)).Nonempty :=
    (localNet_nonempty hΘ_cl hθ₀ m).image _
  refine abs_le.mpr ⟨le_csInf hne fun _ ⟨θ, hθ, hEq⟩ ↦
    hEq ▸ (abs_le.mp (hf_bound θ (hD_sub hθ.1) e)).1, ?_⟩
  obtain ⟨y, hy⟩ := hne
  obtain ⟨θ, hθ, rfl⟩ := hy
  exact (csInf_le (bddBelow_localNet_image hD_sub hf_bound θ₀ m e) ⟨θ, hθ, rfl⟩).trans
    (abs_le.mp (hf_bound θ (hD_sub hθ.1) e)).2

private lemma lowerBracket_le_and_le_upperBracket {P E : Type*} [PseudoMetricSpace P]
    {Θ D : Set P} (hD_sub : D ⊆ Θ) (hΘ_cl : Θ ⊆ closure D) {f : P → E → ℝ}
    (hf_cont : ∀ e, ContinuousOn (fun θ ↦ f θ e) Θ) {η : E → ℝ}
    (hf_bound : ∀ θ ∈ Θ, ∀ e, |f θ e| ≤ η e) {θ₀ θ : P} (hθ : θ ∈ Θ)
    {m : ℕ} (hball : θ ∈ Metric.ball θ₀ ((m : ℝ) + 1)⁻¹) (e : E) :
    lowerBracket f D θ₀ m e ≤ f θ e ∧ f θ e ≤ upperBracket f D θ₀ m e := by
  set S : Set P := D ∩ Metric.ball θ₀ ((m : ℝ) + 1)⁻¹
  have hS_sub : S ⊆ Θ := Set.inter_subset_left.trans hD_sub
  have hcl : θ ∈ closure S := mem_closure_inter_ball_of_mem_closure (hΘ_cl hθ) hball
  have hneBot : (𝓝[S] θ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hlim : Tendsto (fun θ' ↦ f θ' e) (𝓝[S] θ) (𝓝 (f θ e)) :=
    (hf_cont e θ hθ).mono_left (nhdsWithin_mono θ hS_sub)
  have hlo : ∀ᶠ θ' in 𝓝[S] θ, lowerBracket f D θ₀ m e ≤ f θ' e :=
    eventually_nhdsWithin_of_forall fun θ' hθ' ↦
      csInf_le (bddBelow_localNet_image hD_sub hf_bound θ₀ m e) ⟨θ', hθ', rfl⟩
  have hhi : ∀ᶠ θ' in 𝓝[S] θ, f θ' e ≤ upperBracket f D θ₀ m e :=
    eventually_nhdsWithin_of_forall fun θ' hθ' ↦
      le_csSup (bddAbove_localNet_image hD_sub hf_bound θ₀ m e) ⟨θ', hθ', rfl⟩
  exact ⟨ge_of_tendsto hlim hlo, le_of_tendsto hlim hhi⟩

private lemma measurable_upperBracket {P E : Type*} [MeasurableSpace E] [PseudoMetricSpace P]
    {Θ D : Set P} (hD_sub : D ⊆ Θ) (hD_count : D.Countable) {f : P → E → ℝ}
    (hf_meas : ∀ θ ∈ Θ, Measurable (f θ)) (θ₀ : P) (m : ℕ) :
    Measurable (upperBracket f D θ₀ m) :=
  Measurable.sSup (hD_count.mono Set.inter_subset_left) fun θ hθ ↦
    hf_meas θ (hD_sub hθ.1)

private lemma measurable_lowerBracket {P E : Type*} [MeasurableSpace E] [PseudoMetricSpace P]
    {Θ D : Set P} (hD_sub : D ⊆ Θ) (hD_count : D.Countable) {f : P → E → ℝ}
    (hf_meas : ∀ θ ∈ Θ, Measurable (f θ)) (θ₀ : P) (m : ℕ) :
    Measurable (lowerBracket f D θ₀ m) :=
  Measurable.sInf (hD_count.mono Set.inter_subset_left) fun θ hθ ↦
    hf_meas θ (hD_sub hθ.1)

private lemma tendsto_upperBracket {P E : Type*} [PseudoMetricSpace P] {Θ D : Set P}
    (hD_sub : D ⊆ Θ) (hΘ_cl : Θ ⊆ closure D) {f : P → E → ℝ}
    (hf_cont : ∀ e, ContinuousOn (fun θ ↦ f θ e) Θ) {η : E → ℝ}
    (hf_bound : ∀ θ ∈ Θ, ∀ e, |f θ e| ≤ η e) {θ₀ : P} (hθ₀ : θ₀ ∈ Θ) (e : E) :
    Tendsto (fun m : ℕ ↦ upperBracket f D θ₀ m e) atTop (𝓝 (f θ₀ e)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.continuousWithinAt_iff.mp (hf_cont e θ₀ hθ₀) (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hr_pos
  refine ⟨M, fun m hm ↦ ?_⟩
  have hS_ne : ((fun θ ↦ f θ e) '' (D ∩ Metric.ball θ₀ ((m : ℝ) + 1)⁻¹)).Nonempty :=
    (localNet_nonempty hΘ_cl hθ₀ m).image _
  have hm_lt : ((m : ℝ) + 1)⁻¹ < r := by
    have hle : ((m : ℝ) + 1)⁻¹ ≤ ((M : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    exact hle.trans_lt (by simpa [one_div] using hM)
  have hup_le : upperBracket f D θ₀ m e ≤ f θ₀ e + ε / 2 := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨θ, ⟨hθD, hθ_ball⟩, rfl⟩
    have hdist := hr (hD_sub hθD) ((Metric.mem_ball.mp hθ_ball).trans hm_lt)
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).2]
  have hlo_le : f θ₀ e ≤ upperBracket f D θ₀ m e :=
    (lowerBracket_le_and_le_upperBracket hD_sub hΘ_cl hf_cont hf_bound hθ₀
      (Metric.mem_ball_self (by positivity)) e).2
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo_le)]
  linarith

private lemma tendsto_lowerBracket {P E : Type*} [PseudoMetricSpace P] {Θ D : Set P}
    (hD_sub : D ⊆ Θ) (hΘ_cl : Θ ⊆ closure D) {f : P → E → ℝ}
    (hf_cont : ∀ e, ContinuousOn (fun θ ↦ f θ e) Θ) {η : E → ℝ}
    (hf_bound : ∀ θ ∈ Θ, ∀ e, |f θ e| ≤ η e) {θ₀ : P} (hθ₀ : θ₀ ∈ Θ) (e : E) :
    Tendsto (fun m : ℕ ↦ lowerBracket f D θ₀ m e) atTop (𝓝 (f θ₀ e)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.continuousWithinAt_iff.mp (hf_cont e θ₀ hθ₀) (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hr_pos
  refine ⟨M, fun m hm ↦ ?_⟩
  have hS_ne : ((fun θ ↦ f θ e) '' (D ∩ Metric.ball θ₀ ((m : ℝ) + 1)⁻¹)).Nonempty :=
    (localNet_nonempty hΘ_cl hθ₀ m).image _
  have hm_lt : ((m : ℝ) + 1)⁻¹ < r := by
    have hle : ((m : ℝ) + 1)⁻¹ ≤ ((M : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    exact hle.trans_lt (by simpa [one_div] using hM)
  have hlo_ge : f θ₀ e - ε / 2 ≤ lowerBracket f D θ₀ m e := by
    refine le_csInf hS_ne ?_
    rintro _ ⟨θ, ⟨hθD, hθ_ball⟩, rfl⟩
    have hdist := hr (hD_sub hθD) ((Metric.mem_ball.mp hθ_ball).trans hm_lt)
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1]
  have hhi_ge : lowerBracket f D θ₀ m e ≤ f θ₀ e :=
    (lowerBracket_le_and_le_upperBracket hD_sub hΘ_cl hf_cont hf_bound hθ₀
      (Metric.mem_ball_self (by positivity)) e).1
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hhi_ge)]
  linarith

private lemma sSup_image_eq_sSup_dense_image {P : Type*} [TopologicalSpace P]
    {Θ D : Set P} (hΘ : IsCompact Θ) (hΘ_ne : Θ.Nonempty) (hD_sub : D ⊆ Θ) (hΘ_cl : Θ ⊆ closure D)
    {g : P → ℝ} (hg : ContinuousOn g Θ) :
    sSup (g '' Θ) = sSup (g '' D) := by
  have hD_ne : D.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    obtain ⟨θ, hθ⟩ := hΘ_ne
    have hcl := hΘ_cl hθ
    rw [h, closure_empty] at hcl
    exact hcl
  have hbddΘ : BddAbove (g '' Θ) := (hΘ.image_of_continuousOn hg).bddAbove
  have hbddD : BddAbove (g '' D) := hbddΘ.mono (Set.image_mono hD_sub)
  refine le_antisymm (csSup_le (hΘ_ne.image g) ?_) (csSup_le_csSup hbddΘ (hD_ne.image g)
    (Set.image_mono hD_sub))
  rintro _ ⟨θ, hθ, rfl⟩
  have hneBot : (𝓝[D] θ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hΘ_cl hθ)
  exact le_of_tendsto ((hg θ hθ).mono_left (nhdsWithin_mono θ hD_sub))
    (eventually_nhdsWithin_of_forall fun d hd ↦ le_csSup hbddD ⟨d, hd, rfl⟩)

private lemma sInf_image_eq_sInf_dense_image {P : Type*} [TopologicalSpace P]
    {Θ D : Set P} (hΘ : IsCompact Θ) (hΘ_ne : Θ.Nonempty) (hD_sub : D ⊆ Θ) (hΘ_cl : Θ ⊆ closure D)
    {g : P → ℝ} (hg : ContinuousOn g Θ) :
    sInf (g '' Θ) = sInf (g '' D) := by
  have hD_ne : D.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    obtain ⟨θ, hθ⟩ := hΘ_ne
    have hcl := hΘ_cl hθ
    rw [h, closure_empty] at hcl
    exact hcl
  have hbddΘ : BddBelow (g '' Θ) := (hΘ.image_of_continuousOn hg).bddBelow
  have hbddD : BddBelow (g '' D) := hbddΘ.mono (Set.image_mono hD_sub)
  refine le_antisymm (csInf_le_csInf hbddΘ (hD_ne.image g) (Set.image_mono hD_sub))
    (le_csInf (hΘ_ne.image g) ?_)
  rintro _ ⟨θ, hθ, rfl⟩
  have hneBot : (𝓝[D] θ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hΘ_cl hθ)
  exact ge_of_tendsto ((hg θ hθ).mono_left (nhdsWithin_mono θ hD_sub))
    (eventually_nhdsWithin_of_forall fun d hd ↦ csInf_le hbddD ⟨d, hd, rfl⟩)

/-- A measurable function dominated in absolute value by an integrable function is integrable. -/
theorem integrable_comp_of_dominated {Ω E P : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {Θ : Set P} {Z : Ω → E} (hZ : Measurable Z) {f : P → E → ℝ}
    (hf_meas : ∀ θ ∈ Θ, Measurable (f θ)) {η : E → ℝ} (hf_bound : ∀ θ ∈ Θ, ∀ e, |f θ e| ≤ η e)
    (hη_int : Integrable (fun ω ↦ η (Z ω)) μ) {θ : P} (hθ : θ ∈ Θ) :
    Integrable (fun ω ↦ f θ (Z ω)) μ :=
  hη_int.mono' ((hf_meas θ hθ).comp hZ).aestronglyMeasurable
    (ae_of_all μ fun ω ↦ by simpa [Real.norm_eq_abs] using hf_bound θ hθ (Z ω))

/-- Continuity of the population expectation `θ ↦ ∫ ω, f θ (Z ω) ∂μ` on a parameter set `Θ`
when `θ ↦ f θ e` is continuous on `Θ` and uniformly dominated by an integrable envelope `η`. -/
theorem continuousOn_integral_of_dominated {Ω E P : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [TopologicalSpace P] [FirstCountableTopology P] {μ : Measure Ω} {Θ : Set P}
    {Z : Ω → E} (hZ : Measurable Z) {f : P → E → ℝ}
    (hf_cont : ∀ e, ContinuousOn (fun θ ↦ f θ e) Θ) (hf_meas : ∀ θ ∈ Θ, Measurable (f θ))
    {η : E → ℝ} (hf_bound : ∀ θ ∈ Θ, ∀ e, |f θ e| ≤ η e)
    (hη_int : Integrable (fun ω ↦ η (Z ω)) μ) :
    ContinuousOn (fun θ ↦ ∫ ω, f θ (Z ω) ∂μ) Θ :=
  MeasureTheory.continuousOn_of_dominated
    (fun θ hθ ↦ ((hf_meas θ hθ).comp hZ).aestronglyMeasurable)
    (fun θ hθ ↦ ae_of_all μ fun ω ↦ by simpa [Real.norm_eq_abs] using hf_bound θ hθ (Z ω))
    hη_int (ae_of_all μ fun ω ↦ hf_cont (Z ω))

/-- **Newey–McFadden Compact Uniform Law of Large Numbers** (pointwise event form, continuity-only):
if `Θ` is compact, `θ ↦ f θ e` is continuous on `Θ`, `f θ` is measurable for each `θ ∈ Θ`,
`|f θ e| ≤ η e` with `η ∘ Z 0` integrable, and `Z` is pairwise independent and identically
distributed, then almost surely the empirical averages converge uniformly on `Θ` to the population
expectations. -/
theorem ae_forall_abs_empMean_sub_integral_lt_of_isCompact {Ω E P : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [PseudoMetricSpace P] {μ : Measure Ω} {Θ : Set P} (hΘ : IsCompact Θ)
    {Z : ℕ → Ω → E} (hZ_meas : ∀ k, Measurable (Z k))
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ) {f : P → E → ℝ}
    (hf_cont : ∀ e, ContinuousOn (fun θ ↦ f θ e) Θ) (hf_meas : ∀ θ ∈ Θ, Measurable (f θ))
    {η : E → ℝ} (hf_bound : ∀ θ ∈ Θ, ∀ e, |f θ e| ≤ η e)
    (hη_int : Integrable (fun ω ↦ η (Z 0 ω)) μ) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Θ,
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω) - ∫ ω', f θ (Z 0 ω') ∂μ| < ε := by
  classical
  rcases Θ.eq_empty_or_nonempty with rfl | _
  · exact ae_of_all μ fun _ _ _ ↦ Eventually.of_forall fun _ _ hθ ↦ False.elim hθ
  obtain ⟨D, hD_sub, hD_count, hΘ_cl⟩ := exists_countable_dense_subset_of_isCompact hΘ
  let Q : P → ℝ := fun θ ↦ ∫ ω', f θ (Z 0 ω') ∂μ
  have hQ_cont : ContinuousOn Q Θ :=
    continuousOn_integral_of_dominated (hZ_meas 0) hf_cont hf_meas hf_bound hη_int
  have hU_int : ∀ θ₀ ∈ Θ, ∀ m : ℕ, Integrable (fun ω ↦ upperBracket f D θ₀ m (Z 0 ω)) μ :=
    fun θ₀ hθ₀ m ↦ hη_int.mono'
      ((measurable_upperBracket hD_sub hD_count hf_meas θ₀ m).comp (hZ_meas 0)).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_upperBracket_le hD_sub hΘ_cl hf_bound hθ₀ m (Z 0 ω))
  have hL_int : ∀ θ₀ ∈ Θ, ∀ m : ℕ, Integrable (fun ω ↦ lowerBracket f D θ₀ m (Z 0 ω)) μ :=
    fun θ₀ hθ₀ m ↦ hη_int.mono'
      ((measurable_lowerBracket hD_sub hD_count hf_meas θ₀ m).comp (hZ_meas 0)).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_lowerBracket_le hD_sub hΘ_cl hf_bound hθ₀ m (Z 0 ω))
  have hU_lim : ∀ θ₀ ∈ Θ,
      Tendsto (fun m : ℕ ↦ ∫ ω, upperBracket f D θ₀ m (Z 0 ω) ∂μ) atTop (𝓝 (Q θ₀)) := by
    intro θ₀ hθ₀
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun ω ↦ η (Z 0 ω))
      (fun m ↦ ((measurable_upperBracket hD_sub hD_count hf_meas θ₀ m).comp
        (hZ_meas 0)).aestronglyMeasurable)
      hη_int
      (fun m ↦ ae_of_all μ fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_upperBracket_le hD_sub hΘ_cl hf_bound hθ₀ m (Z 0 ω))
      (ae_of_all μ fun ω ↦ tendsto_upperBracket hD_sub hΘ_cl hf_cont hf_bound hθ₀ (Z 0 ω))
  have hL_lim : ∀ θ₀ ∈ Θ,
      Tendsto (fun m : ℕ ↦ ∫ ω, lowerBracket f D θ₀ m (Z 0 ω) ∂μ) atTop (𝓝 (Q θ₀)) := by
    intro θ₀ hθ₀
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun ω ↦ η (Z 0 ω))
      (fun m ↦ ((measurable_lowerBracket hD_sub hD_count hf_meas θ₀ m).comp
        (hZ_meas 0)).aestronglyMeasurable)
      hη_int
      (fun m ↦ ae_of_all μ fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_lowerBracket_le hD_sub hΘ_cl hf_bound hθ₀ m (Z 0 ω))
      (ae_of_all μ fun ω ↦ tendsto_lowerBracket hD_sub hΘ_cl hf_cont hf_bound hθ₀ (Z 0 ω))
  have hae_k : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Θ,
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω) - Q θ| < ((k : ℝ) + 1)⁻¹ := by
    intro k
    let εk : ℝ := ((k : ℝ) + 1)⁻¹
    have hεk_pos : 0 < εk := by dsimp [εk]; positivity
    have hchoose : ∀ θ₀ : P, θ₀ ∈ Θ → ∃ m : ℕ,
        (∀ θ ∈ Θ, θ ∈ Metric.ball θ₀ ((m : ℝ) + 1)⁻¹ → |Q θ - Q θ₀| < εk / 3) ∧
        |∫ ω, upperBracket f D θ₀ m (Z 0 ω) ∂μ - Q θ₀| < εk / 3 ∧
        |∫ ω, lowerBracket f D θ₀ m (Z 0 ω) ∂μ - Q θ₀| < εk / 3 := by
      intro θ₀ hθ₀
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp (hQ_cont θ₀ hθ₀)
        (εk / 3) (by positivity)
      obtain ⟨M₁, hM₁⟩ := exists_nat_one_div_lt hr_pos
      obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp (hU_lim θ₀ hθ₀) (εk / 3) (by positivity)
      obtain ⟨M₃, hM₃⟩ := Metric.tendsto_atTop.mp (hL_lim θ₀ hθ₀) (εk / 3) (by positivity)
      let m : ℕ := max M₁ (max M₂ M₃)
      refine ⟨m, fun θ hθ hball ↦ ?_, ?_, ?_⟩
      · have hm_lt : ((m : ℝ) + 1)⁻¹ < r := by
          have hle : ((m : ℝ) + 1)⁻¹ ≤ ((M₁ : ℝ) + 1)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1)
          exact hle.trans_lt (by simpa [one_div] using hM₁)
        simpa [Real.dist_eq] using hr hθ ((Metric.mem_ball.mp hball).trans hm_lt)
      · simpa [Real.dist_eq] using hM₂ m (le_trans (le_max_left _ _) (le_max_right _ _))
      · simpa [Real.dist_eq] using hM₃ m (le_trans (le_max_right _ _) (le_max_right _ _))
    let mOf : P → ℕ := fun θ₀ ↦ if hθ₀ : θ₀ ∈ Θ then (hchoose θ₀ hθ₀).choose else 0
    have hmOf_spec : ∀ θ₀ ∈ Θ,
        (∀ θ ∈ Θ, θ ∈ Metric.ball θ₀ ((mOf θ₀ : ℝ) + 1)⁻¹ → |Q θ - Q θ₀| < εk / 3) ∧
        |∫ ω, upperBracket f D θ₀ (mOf θ₀) (Z 0 ω) ∂μ - Q θ₀| < εk / 3 ∧
        |∫ ω, lowerBracket f D θ₀ (mOf θ₀) (Z 0 ω) ∂μ - Q θ₀| < εk / 3 := fun θ₀ hθ₀ ↦ by
      have hm : mOf θ₀ = (hchoose θ₀ hθ₀).choose := by simp [mOf, hθ₀]
      rw [hm]
      exact (hchoose θ₀ hθ₀).choose_spec
    obtain ⟨b', hb'_sub, hb'_fin, hb'_cov⟩ := hΘ.elim_finite_subcover_image
      (b := Θ) (c := fun θ₀ ↦ Metric.ball θ₀ ((mOf θ₀ : ℝ) + 1)⁻¹)
      (fun _ _ ↦ Metric.isOpen_ball) (fun θ hθ ↦ Set.mem_iUnion₂.mpr
        ⟨θ, hθ, Metric.mem_ball_self (by positivity)⟩)
    let s : Finset P := hb'_fin.toFinset
    have hs_sub : ∀ θ₀ ∈ s, θ₀ ∈ Θ := fun θ₀ hθ₀ ↦ hb'_sub (hb'_fin.mem_toFinset.mp hθ₀)
    have hs_cov : Θ ⊆ ⋃ θ₀ ∈ s, Metric.ball θ₀ ((mOf θ₀ : ℝ) + 1)⁻¹ := by
      simpa [s, hb'_fin.coe_toFinset] using hb'_cov
    have hsl_s : ∀ θ₀ ∈ s, ∀ᵐ ω ∂μ,
        Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, upperBracket f D θ₀ (mOf θ₀) (Z i ω)) / n)
          atTop (𝓝 (∫ ω', upperBracket f D θ₀ (mOf θ₀) (Z 0 ω') ∂μ)) ∧
        Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, lowerBracket f D θ₀ (mOf θ₀) (Z i ω)) / n)
          atTop (𝓝 (∫ ω', lowerBracket f D θ₀ (mOf θ₀) (Z 0 ω') ∂μ)) := by
      intro θ₀ hθ₀
      have hθ₀Θ : θ₀ ∈ Θ := hs_sub θ₀ hθ₀
      have hUm := measurable_upperBracket hD_sub hD_count hf_meas θ₀ (mOf θ₀)
      have hLm := measurable_lowerBracket hD_sub hD_count hf_meas θ₀ (mOf θ₀)
      have hslU := ProbabilityTheory.strong_law_ae_real
        (fun i ω ↦ upperBracket f D θ₀ (mOf θ₀) (Z i ω)) (hU_int θ₀ hθ₀Θ (mOf θ₀))
        (fun i j hij ↦ (hindep hij).comp hUm hUm) (fun i ↦ (hident i).comp hUm)
      have hslL := ProbabilityTheory.strong_law_ae_real
        (fun i ω ↦ lowerBracket f D θ₀ (mOf θ₀) (Z i ω)) (hL_int θ₀ hθ₀Θ (mOf θ₀))
        (fun i j hij ↦ (hindep hij).comp hLm hLm) (fun i ↦ (hident i).comp hLm)
      exact hslU.and hslL
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr hsl_s] with ω hω
    have hev_s : ∀ θ₀ ∈ s, ∀ᶠ n : ℕ in atTop,
        |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, upperBracket f D θ₀ (mOf θ₀) (Z i ω) -
          ∫ ω', upperBracket f D θ₀ (mOf θ₀) (Z 0 ω') ∂μ| < εk / 3 ∧
        |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, lowerBracket f D θ₀ (mOf θ₀) (Z i ω) -
          ∫ ω', lowerBracket f D θ₀ (mOf θ₀) (Z 0 ω') ∂μ| < εk / 3 := by
      intro θ₀ hθ₀
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hω θ₀ hθ₀).1 (εk / 3) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hω θ₀ hθ₀).2 (εk / 3) (by positivity)
      refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hnU := hN₁ n (le_trans (le_max_left _ _) hn)
      have hnL := hN₂ n (le_trans (le_max_right _ _) hn)
      simp only [Real.dist_eq, div_eq_inv_mul] at hnU hnL ⊢
      exact ⟨hnU, hnL⟩
    filter_upwards [(Filter.eventually_all_finset s).mpr hev_s] with n hn θ hθ
    have hcov := hs_cov hθ
    simp only [Set.mem_iUnion, exists_prop] at hcov
    obtain ⟨θ₀, hθ₀s, hθ_ball⟩ := hcov
    have hθ₀Θ := hs_sub θ₀ hθ₀s
    obtain ⟨hQ_err, hU_err, hL_err⟩ := hmOf_spec θ₀ hθ₀Θ
    have hQ_near := hQ_err θ hθ hθ_ball
    obtain ⟨hnU, hnL⟩ := hn θ₀ hθ₀s
    have hsand : ∀ i,
        lowerBracket f D θ₀ (mOf θ₀) (Z i ω) ≤ f θ (Z i ω) ∧
        f θ (Z i ω) ≤ upperBracket f D θ₀ (mOf θ₀) (Z i ω) :=
      fun i ↦ lowerBracket_le_and_le_upperBracket hD_sub hΘ_cl hf_cont hf_bound hθ hθ_ball (Z i ω)
    have hsum_lo : ∑ i ∈ Finset.range n, lowerBracket f D θ₀ (mOf θ₀) (Z i ω) ≤
        ∑ i ∈ Finset.range n, f θ (Z i ω) :=
      Finset.sum_le_sum fun i _ ↦ (hsand i).1
    have hsum_hi : ∑ i ∈ Finset.range n, f θ (Z i ω) ≤
        ∑ i ∈ Finset.range n, upperBracket f D θ₀ (mOf θ₀) (Z i ω) :=
      Finset.sum_le_sum fun i _ ↦ (hsand i).2
    have hinv_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hmean_lo := mul_le_mul_of_nonneg_left hsum_lo hinv_nn
    have hmean_hi := mul_le_mul_of_nonneg_left hsum_hi hinv_nn
    have hup_bd : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω) - Q θ < εk := by
      linarith [(abs_lt.mp hnU).2, (abs_lt.mp hU_err).2, (abs_lt.mp hQ_near).1]
    have hlo_bd : -εk < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω) - Q θ := by
      linarith [(abs_lt.mp hnL).1, (abs_lt.mp hL_err).1, (abs_lt.mp hQ_near).2]
    exact abs_lt.mpr ⟨hlo_bd, hup_bd⟩
  filter_upwards [ae_all_iff.mpr hae_k] with ω hω ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k] with n hn θ hθ using (hn θ hθ).trans (by simpa [one_div] using hk)

/-- **Newey–McFadden Compact Uniform Law of Large Numbers** (almost-sure supremum form):
almost surely, `sup_{θ ∈ Θ} |n⁻¹ ∑_{i < n} f θ (Z i ω) - ∫ f θ (Z 0)| → 0`. -/
theorem ae_tendsto_sSup_empMean_sub_integral_of_isCompact {Ω E P : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [PseudoMetricSpace P] {μ : Measure Ω} {Θ : Set P} (hΘ : IsCompact Θ)
    {Z : ℕ → Ω → E} (hZ_meas : ∀ k, Measurable (Z k))
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ) {f : P → E → ℝ}
    (hf_cont : ∀ e, ContinuousOn (fun θ ↦ f θ e) Θ) (hf_meas : ∀ θ ∈ Θ, Measurable (f θ))
    {η : E → ℝ} (hf_bound : ∀ θ ∈ Θ, ∀ e, |f θ e| ≤ η e)
    (hη_int : Integrable (fun ω ↦ η (Z 0 ω)) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup ((fun θ ↦
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω) -
        ∫ ω', f θ (Z 0 ω') ∂μ|) '' Θ)) atTop (𝓝 0) := by
  rcases Θ.eq_empty_or_nonempty with rfl | hΘ_ne
  · exact ae_of_all μ fun _ ↦ by simp
  filter_upwards [ae_forall_abs_empMean_sub_integral_lt_of_isCompact hΘ hZ_meas hindep hident
    hf_cont hf_meas hf_bound hη_int] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn' := hN n hn
  obtain ⟨θ₀, hθ₀⟩ := hΘ_ne
  have hS_ne : ((fun θ ↦
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω) -
        ∫ ω', f θ (Z 0 ω') ∂μ|) '' Θ).Nonempty := ⟨_, θ₀, hθ₀, rfl⟩
  have hS_bdd : BddAbove ((fun θ ↦
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω) -
        ∫ ω', f θ (Z 0 ω') ∂μ|) '' Θ) :=
    ⟨ε / 2, by rintro _ ⟨θ, hθ, rfl⟩; exact (hn' θ hθ).le⟩
  have hsup_le : sSup ((fun θ ↦
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω) -
        ∫ ω', f θ (Z 0 ω') ∂μ|) '' Θ) ≤ ε / 2 :=
    csSup_le hS_ne (by rintro _ ⟨θ, hθ, rfl⟩; exact (hn' θ hθ).le)
  have hsup_nn : 0 ≤ sSup ((fun θ ↦
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω) -
        ∫ ω', f θ (Z 0 ω') ∂μ|) '' Θ) :=
    (abs_nonneg _).trans (le_csSup hS_bdd ⟨θ₀, hθ₀, rfl⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  linarith

/-- Measurability of the uniform deviation supremum `ω ↦ sup_{θ ∈ Θ} |n⁻¹ ∑ f θ (Z i ω) - E[f θ]|`
when `Θ` is compact and `θ ↦ f θ e` is continuous on `Θ`, proved via restriction to a countable
dense subset `D ⊆ Θ`. -/
theorem measurable_sSup_abs_empMean_sub_integral_of_isCompact {Ω E P : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [PseudoMetricSpace P] {μ : Measure Ω} {Θ : Set P} (hΘ : IsCompact Θ)
    {Z : ℕ → Ω → E} (hZ_meas : ∀ k, Measurable (Z k)) {f : P → E → ℝ}
    (hf_cont : ∀ e, ContinuousOn (fun θ ↦ f θ e) Θ) (hf_meas : ∀ θ ∈ Θ, Measurable (f θ))
    {η : E → ℝ} (hf_bound : ∀ θ ∈ Θ, ∀ e, |f θ e| ≤ η e)
    (hη_int : Integrable (fun ω ↦ η (Z 0 ω)) μ) (n : ℕ) :
    Measurable (fun ω ↦ sSup ((fun θ ↦
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω) -
        ∫ ω', f θ (Z 0 ω') ∂μ|) '' Θ)) := by
  rcases Θ.eq_empty_or_nonempty with rfl | hΘ_ne
  · simp [measurable_const]
  obtain ⟨D, hD_sub, hD_count, hΘ_cl⟩ := exists_countable_dense_subset_of_isCompact hΘ
  have hQ_cont : ContinuousOn (fun θ ↦ ∫ ω', f θ (Z 0 ω') ∂μ) Θ :=
    continuousOn_integral_of_dominated (hZ_meas 0) hf_cont hf_meas hf_bound hη_int
  have hD_eq : (fun ω ↦ sSup ((fun θ ↦
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω) -
        ∫ ω', f θ (Z 0 ω') ∂μ|) '' Θ)) =
      fun ω ↦ sSup ((fun θ ↦
        |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω) -
          ∫ ω', f θ (Z 0 ω') ∂μ|) '' D) := by
    ext ω
    refine sSup_image_eq_sSup_dense_image hΘ hΘ_ne hD_sub hΘ_cl ?_
    have hsum_cont : ContinuousOn (fun θ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω)) Θ :=
      continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦ hf_cont (Z i ω))
    exact (hsum_cont.sub hQ_cont).abs
  rw [hD_eq]
  refine Measurable.sSup hD_count fun θ hθD ↦ ?_
  have hfθ := hf_meas θ (hD_sub hθD)
  have hsum_meas : Measurable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω)) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hfθ.comp (hZ_meas i))
  exact continuous_abs.measurable.comp (hsum_meas.sub measurable_const)

/-- Measurability of the empirical infimum `ω ↦ inf_{θ ∈ Θ} n⁻¹ ∑ f θ (Z i ω)` when `Θ` is
compact and `θ ↦ f θ e` is continuous on `Θ`, proved via restriction to a countable dense subset
`D ⊆ Θ`. -/
theorem measurable_sInf_empMean_of_isCompact {Ω E P : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [PseudoMetricSpace P] {Θ : Set P} (hΘ : IsCompact Θ) {Z : ℕ → Ω → E}
    (hZ_meas : ∀ k, Measurable (Z k)) {f : P → E → ℝ}
    (hf_cont : ∀ e, ContinuousOn (fun θ ↦ f θ e) Θ) (hf_meas : ∀ θ ∈ Θ, Measurable (f θ))
    (n : ℕ) :
    Measurable (fun ω ↦ sInf ((fun θ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω)) '' Θ)) := by
  rcases Θ.eq_empty_or_nonempty with rfl | hΘ_ne
  · simp [measurable_const]
  obtain ⟨D, hD_sub, hD_count, hΘ_cl⟩ := exists_countable_dense_subset_of_isCompact hΘ
  have hD_eq : (fun ω ↦ sInf ((fun θ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω)) '' Θ)) =
      fun ω ↦ sInf ((fun θ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω)) '' D) := by
    ext ω
    exact sInf_image_eq_sInf_dense_image hΘ hΘ_ne hD_sub hΘ_cl
      (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦ hf_cont (Z i ω)))
  rw [hD_eq]
  refine Measurable.sInf hD_count fun θ hθD ↦ ?_
  exact measurable_const.mul
    (Finset.measurable_sum _ fun i _ ↦ (hf_meas θ (hD_sub hθD)).comp (hZ_meas i))

/-- **Newey–McFadden Compact Uniform Law of Large Numbers** (convergence in probability):
on a probability space, the uniform supremum `sup_{θ ∈ Θ} |n⁻¹ ∑ f θ (Z i ω) - E[f θ]|`
converges in `μ`-measure to `0`. -/
theorem tendstoInMeasure_sSup_empMean_sub_integral_of_isCompact {Ω E P : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [PseudoMetricSpace P] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Θ : Set P} (hΘ : IsCompact Θ) {Z : ℕ → Ω → E}
    (hZ_meas : ∀ k, Measurable (Z k)) (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ) {f : P → E → ℝ}
    (hf_cont : ∀ e, ContinuousOn (fun θ ↦ f θ e) Θ) (hf_meas : ∀ θ ∈ Θ, Measurable (f θ))
    {η : E → ℝ} (hf_bound : ∀ θ ∈ Θ, ∀ e, |f θ e| ≤ η e)
    (hη_int : Integrable (fun ω ↦ η (Z 0 ω)) μ) :
    TendstoInMeasure μ (fun (n : ℕ) ω ↦ sSup ((fun θ ↦
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω) -
        ∫ ω', f θ (Z 0 ω') ∂μ|) '' Θ)) atTop (fun _ ↦ 0) :=
  MeasureTheory.tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (measurable_sSup_abs_empMean_sub_integral_of_isCompact hΘ hZ_meas hf_cont hf_meas
      hf_bound hη_int n).aestronglyMeasurable)
    (ae_tendsto_sSup_empMean_sub_integral_of_isCompact hΘ hZ_meas hindep hident hf_cont hf_meas
      hf_bound hη_int)

/-- Tail-measure form of convergence in probability for the uniform deviation supremum. -/
theorem tendsto_measure_sSup_empMean_sub_integral_ge {Ω E P : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [PseudoMetricSpace P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Θ : Set P} (hΘ : IsCompact Θ) {Z : ℕ → Ω → E} (hZ_meas : ∀ k, Measurable (Z k))
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ) {f : P → E → ℝ}
    (hf_cont : ∀ e, ContinuousOn (fun θ ↦ f θ e) Θ) (hf_meas : ∀ θ ∈ Θ, Measurable (f θ))
    {η : E → ℝ} (hf_bound : ∀ θ ∈ Θ, ∀ e, |f θ e| ≤ η e)
    (hη_int : Integrable (fun ω ↦ η (Z 0 ω)) μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ μ {ω | ε ≤ dist (sSup ((fun θ ↦
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω) -
        ∫ ω', f θ (Z 0 ω') ∂μ|) '' Θ)) 0}) atTop (𝓝 0) :=
  MeasureTheory.tendstoInMeasure_iff_dist.mp
    (tendstoInMeasure_sSup_empMean_sub_integral_of_isCompact hΘ hZ_meas hindep hident hf_cont
      hf_meas hf_bound hη_int) ε hε

/-- Bundled Newey–McFadden compact continuity-only uniform law of large numbers combining
population-expectation continuity, uniform almost-sure convergence, almost-sure supremum
convergence, and convergence in probability. -/
theorem uniformLLN_of_isCompact {Ω E P : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [PseudoMetricSpace P] {μ : Measure Ω} [IsProbabilityMeasure μ] {Θ : Set P}
    (hΘ : IsCompact Θ) {Z : ℕ → Ω → E} (hZ_meas : ∀ k, Measurable (Z k))
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ) {f : P → E → ℝ}
    (hf_cont : ∀ e, ContinuousOn (fun θ ↦ f θ e) Θ) (hf_meas : ∀ θ ∈ Θ, Measurable (f θ))
    {η : E → ℝ} (hf_bound : ∀ θ ∈ Θ, ∀ e, |f θ e| ≤ η e)
    (hη_int : Integrable (fun ω ↦ η (Z 0 ω)) μ) :
    ContinuousOn (fun θ ↦ ∫ ω, f θ (Z 0 ω) ∂μ) Θ ∧
    (∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Θ,
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω) - ∫ ω', f θ (Z 0 ω') ∂μ| < ε) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup ((fun θ ↦
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω) -
        ∫ ω', f θ (Z 0 ω') ∂μ|) '' Θ)) atTop (𝓝 0)) ∧
    TendstoInMeasure μ (fun (n : ℕ) ω ↦ sSup ((fun θ ↦
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f θ (Z i ω) -
        ∫ ω', f θ (Z 0 ω') ∂μ|) '' Θ)) atTop (fun _ ↦ 0) :=
  ⟨continuousOn_integral_of_dominated (hZ_meas 0) hf_cont hf_meas hf_bound hη_int,
   ae_forall_abs_empMean_sub_integral_lt_of_isCompact hΘ hZ_meas hindep hident hf_cont hf_meas
     hf_bound hη_int,
   ae_tendsto_sSup_empMean_sub_integral_of_isCompact hΘ hZ_meas hindep hident hf_cont hf_meas
     hf_bound hη_int,
   tendstoInMeasure_sSup_empMean_sub_integral_of_isCompact hΘ hZ_meas hindep hident hf_cont hf_meas
     hf_bound hη_int⟩

end CompactULLN

/-! ### Empirical Cross-Entropy Uniform Convergence and Empirical Infima -/

section EmpiricalCEConvergence

/-- Uniform perturbation bound on infima: if `Θ` is nonempty and `|A θ - B θ| ≤ ε` on `Θ` with
both `A '' Θ` and `B '' Θ` bounded below, then `|sInf (A '' Θ) - sInf (B '' Θ)| ≤ ε`. -/
theorem abs_sInf_image_sub_sInf_image_le {P : Type*} {Θ : Set P} (hΘ : Θ.Nonempty)
    {A B : P → ℝ} (hA : BddBelow (A '' Θ)) (hB : BddBelow (B '' Θ)) {ε : ℝ}
    (hAB : ∀ θ ∈ Θ, |A θ - B θ| ≤ ε) :
    |sInf (A '' Θ) - sInf (B '' Θ)| ≤ ε := by
  have h1 : sInf (A '' Θ) - ε ≤ sInf (B '' Θ) := by
    refine le_csInf (hΘ.image B) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    have hle := csInf_le hA ⟨θ, hθ, rfl⟩
    linarith [(abs_sub_le_iff.mp (hAB θ hθ)).1]
  have h2 : sInf (B '' Θ) - ε ≤ sInf (A '' Θ) := by
    refine le_csInf (hΘ.image A) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    have hle := csInf_le hB ⟨θ, hθ, rfl⟩
    linarith [(abs_sub_le_iff.mp (hAB θ hθ)).2]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- For continuous functions `A` and `B` on a nonempty compact set `Θ`,
`|inf_{θ ∈ Θ} A(θ) - inf_{θ ∈ Θ} B(θ)| ≤ sup_{θ ∈ Θ} |A(θ) - B(θ)|`. -/
theorem abs_sInf_image_sub_sInf_image_le_sSup {P : Type*} [TopologicalSpace P] {Θ : Set P}
    (hΘ : IsCompact Θ) (hΘ_ne : Θ.Nonempty) {A B : P → ℝ} (hA : ContinuousOn A Θ)
    (hB : ContinuousOn B Θ) :
    |sInf (A '' Θ) - sInf (B '' Θ)| ≤ sSup ((fun θ ↦ |A θ - B θ|) '' Θ) := by
  have hA_bdd : BddBelow (A '' Θ) := (hΘ.image_of_continuousOn hA).bddBelow
  have hB_bdd : BddBelow (B '' Θ) := (hΘ.image_of_continuousOn hB).bddBelow
  have hS_bdd : BddAbove ((fun θ ↦ |A θ - B θ|) '' Θ) :=
    (hΘ.image_of_continuousOn (hA.sub hB).abs).bddAbove
  exact abs_sInf_image_sub_sInf_image_le hΘ_ne hA_bdd hB_bdd
    fun θ hθ ↦ le_csSup hS_bdd ⟨θ, hθ, rfl⟩

private lemma continuous_neg_log_paramProb_of_pair {α : Type*} {d N a_y : ℕ} [NeZero a_y]
    {act : ℝ → ℝ} (ha : Continuous act) (φ : α → Fin d → ℝ) (z : α × Fin a_y) :
    Continuous (fun θ : Fin (SoftmaxClassifierNet.paramDim d N a_y) → ℝ ↦
      -Real.log (SoftmaxClassifierNet.paramProb d N a_y act θ (φ z.1) z.2)) :=
  (((SoftmaxClassifierNet.continuous_paramProb_apply d N a_y ha z.2).comp
    (continuous_id.prodMk continuous_const)).log fun θ ↦
      ((SoftmaxClassifierNet.ofParam d N a_y θ).prob_pos act (φ z.1) z.2).ne').neg

private lemma uniform_abs_neg_log_paramProb_bound {α : Type*} [Finite α] {d N a_y : ℕ}
    [NeZero a_y] {act : ℝ → ℝ} (ha : Continuous act) (φ : α → Fin d → ℝ)
    {Θ : Set (Fin (SoftmaxClassifierNet.paramDim d N a_y) → ℝ)} (hΘ : IsCompact Θ) :
    ∃ η₀ : ℝ, ∀ θ ∈ Θ, ∀ z : α × Fin a_y,
      |-Real.log (SoftmaxClassifierNet.paramProb d N a_y act θ (φ z.1) z.2)| ≤ η₀ := by
  obtain ⟨η₀, hbd⟩ := exists_uniformLogLossBound_of_isCompact d N a_y ha hΘ
    (Set.finite_range φ).isCompact
  refine ⟨η₀, fun θ hθ z ↦ ?_⟩
  have hnn : 0 ≤ -Real.log (SoftmaxClassifierNet.paramProb d N a_y act θ (φ z.1) z.2) := by
    rw [SoftmaxClassifierNet.paramProb_def, SoftmaxClassifierNet.prob_def]
    exact neg_log_univ_softmax_nonneg _ z.2
  rw [abs_of_nonneg hnn]
  exact (isUniformLogLossBounded_iff Θ (Set.range φ)
    (SoftmaxClassifierNet.paramProb d N a_y act) η₀).mp hbd θ hθ (φ z.1)
    (Set.mem_range_self z.1) z.2

/-- Continuity of the population classifier cross-entropy `θ ↦ CE(G_θ(Y | φ ∘ U))` on any
compact parameter set `Θ` for any continuous activation `act`. -/
theorem continuousOn_classifierCE_paramProb {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {d N a_y : ℕ} [NeZero a_y] {act : ℝ → ℝ}
    (ha : Continuous act) {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → α}
    {Y : Ω → Fin a_y} (hU : Measurable U) (hY : Measurable Y) (φ : α → Fin d → ℝ)
    {Θ : Set (Fin (SoftmaxClassifierNet.paramDim d N a_y) → ℝ)} (hΘ : IsCompact Θ) :
    ContinuousOn (fun θ ↦
      classifierCE μ (φ ∘ U) Y (SoftmaxClassifierNet.paramProb d N a_y act θ)) Θ := by
  obtain ⟨η₀, hbd⟩ := uniform_abs_neg_log_paramProb_bound ha φ hΘ
  simpa only [classifierCE_def, Function.comp_apply] using
    continuousOn_integral_of_dominated (hU.prodMk hY)
      (f := fun θ (z : α × Fin a_y) ↦
        -Real.log (SoftmaxClassifierNet.paramProb d N a_y act θ (φ z.1) z.2))
      (fun z ↦ (continuous_neg_log_paramProb_of_pair ha φ z).continuousOn)
      (fun _ _ ↦ Measurable.of_discrete) hbd (integrable_const η₀)

private lemma empiricalClassifierCE_ulln {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {d N a_y : ℕ} [NeZero a_y] {act : ℝ → ℝ}
    (ha : Continuous act) {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → Ω → α}
    {Y : ℕ → Ω → Fin a_y} (hU_meas : ∀ k, Measurable (U k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (U i ω, Y i ω)) (fun ω ↦ (U j ω, Y j ω)) μ)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (U k ω, Y k ω)) (fun ω ↦ (U 0 ω, Y 0 ω)) μ μ)
    (φ : α → Fin d → ℝ) {Θ : Set (Fin (SoftmaxClassifierNet.paramDim d N a_y) → ℝ)}
    (hΘ : IsCompact Θ) :
    (∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Θ,
      |empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
          (SoftmaxClassifierNet.paramProb d N a_y act θ) n -
        classifierCE μ (φ ∘ U 0) (Y 0) (SoftmaxClassifierNet.paramProb d N a_y act θ)| < ε) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup ((fun θ ↦
      |empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
          (SoftmaxClassifierNet.paramProb d N a_y act θ) n -
        classifierCE μ (φ ∘ U 0) (Y 0)
          (SoftmaxClassifierNet.paramProb d N a_y act θ)|) '' Θ)) atTop (𝓝 0)) ∧
    TendstoInMeasure μ (fun (n : ℕ) ω ↦ sSup ((fun θ ↦
      |empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
          (SoftmaxClassifierNet.paramProb d N a_y act θ) n -
        classifierCE μ (φ ∘ U 0) (Y 0)
          (SoftmaxClassifierNet.paramProb d N a_y act θ)|) '' Θ)) atTop (fun _ ↦ 0) := by
  obtain ⟨η₀, hbd⟩ := uniform_abs_neg_log_paramProb_bound ha φ hΘ
  simpa only [empiricalClassifierCE_def, classifierCE_def, Function.comp_apply] using
    (uniformLLN_of_isCompact hΘ (fun k ↦ (hU_meas k).prodMk (hY_meas k)) hindep hident
      (f := fun θ (z : α × Fin a_y) ↦
        -Real.log (SoftmaxClassifierNet.paramProb d N a_y act θ (φ z.1) z.2))
      (fun z ↦ (continuous_neg_log_paramProb_of_pair ha φ z).continuousOn)
      (fun _ _ ↦ Measurable.of_discrete) hbd (integrable_const η₀)).2

/-- Uniform almost-sure `ε / 2`-approximation of population `classifierCE` by
`empiricalClassifierCE` over a compact parameter set `Θ`. -/
theorem ae_forall_abs_empiricalClassifierCE_sub_classifierCE_le_half {Ω α : Type*}
    [MeasurableSpace Ω] [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {d N a_y : ℕ} [NeZero a_y] {act : ℝ → ℝ} (ha : Continuous act) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℕ → Ω → α} {Y : ℕ → Ω → Fin a_y}
    (hU_meas : ∀ k, Measurable (U k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (U i ω, Y i ω)) (fun ω ↦ (U j ω, Y j ω)) μ)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (U k ω, Y k ω)) (fun ω ↦ (U 0 ω, Y 0 ω)) μ μ)
    (φ : α → Fin d → ℝ) {Θ : Set (Fin (SoftmaxClassifierNet.paramDim d N a_y) → ℝ)}
    (hΘ : IsCompact Θ) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Θ,
      |empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
          (SoftmaxClassifierNet.paramProb d N a_y act θ) n -
        classifierCE μ (φ ∘ U 0) (Y 0) (SoftmaxClassifierNet.paramProb d N a_y act θ)| ≤
        ε / 2 := by
  filter_upwards [(empiricalClassifierCE_ulln ha hU_meas hY_meas hindep hident φ hΘ).1]
    with ω hω ε hε
  filter_upwards [hω (ε / 2) (half_pos hε)] with n hn θ hθ using (hn θ hθ).le

/-- Uniform almost-sure supremum convergence of `empiricalClassifierCE` to `classifierCE` over a
compact parameter set `Θ`. -/
theorem ae_tendsto_sSup_empiricalClassifierCE_sub_classifierCE {Ω α : Type*}
    [MeasurableSpace Ω] [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {d N a_y : ℕ} [NeZero a_y] {act : ℝ → ℝ} (ha : Continuous act) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℕ → Ω → α} {Y : ℕ → Ω → Fin a_y}
    (hU_meas : ∀ k, Measurable (U k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (U i ω, Y i ω)) (fun ω ↦ (U j ω, Y j ω)) μ)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (U k ω, Y k ω)) (fun ω ↦ (U 0 ω, Y 0 ω)) μ μ)
    (φ : α → Fin d → ℝ) {Θ : Set (Fin (SoftmaxClassifierNet.paramDim d N a_y) → ℝ)}
    (hΘ : IsCompact Θ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup ((fun θ ↦
      |empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
          (SoftmaxClassifierNet.paramProb d N a_y act θ) n -
        classifierCE μ (φ ∘ U 0) (Y 0)
          (SoftmaxClassifierNet.paramProb d N a_y act θ)|) '' Θ)) atTop (𝓝 0) :=
  (empiricalClassifierCE_ulln ha hU_meas hY_meas hindep hident φ hΘ).2.1

/-- Uniform convergence in probability of `empiricalClassifierCE` to `classifierCE` over a
compact parameter set `Θ`. -/
theorem tendstoInMeasure_sSup_empiricalClassifierCE_sub_classifierCE {Ω α : Type*}
    [MeasurableSpace Ω] [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {d N a_y : ℕ} [NeZero a_y] {act : ℝ → ℝ} (ha : Continuous act) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℕ → Ω → α} {Y : ℕ → Ω → Fin a_y}
    (hU_meas : ∀ k, Measurable (U k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (U i ω, Y i ω)) (fun ω ↦ (U j ω, Y j ω)) μ)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (U k ω, Y k ω)) (fun ω ↦ (U 0 ω, Y 0 ω)) μ μ)
    (φ : α → Fin d → ℝ) {Θ : Set (Fin (SoftmaxClassifierNet.paramDim d N a_y) → ℝ)}
    (hΘ : IsCompact Θ) :
    TendstoInMeasure μ (fun (n : ℕ) ω ↦ sSup ((fun θ ↦
      |empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
          (SoftmaxClassifierNet.paramProb d N a_y act θ) n -
        classifierCE μ (φ ∘ U 0) (Y 0)
          (SoftmaxClassifierNet.paramProb d N a_y act θ)|) '' Θ)) atTop (fun _ ↦ 0) :=
  (empiricalClassifierCE_ulln ha hU_meas hY_meas hindep hident φ hΘ).2.2

/-- Measurability of the empirical infimum `ω ↦ inf_{θ ∈ Θ} CÊ_n(G_θ(Y | φ ∘ U))` over a
compact parameter set `Θ`. -/
theorem measurable_sInf_empiricalClassifierCE_paramProb {Ω α : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] {d N a_y : ℕ} [NeZero a_y]
    {act : ℝ → ℝ} (ha : Continuous act) {U : ℕ → Ω → α} {Y : ℕ → Ω → Fin a_y}
    (hU_meas : ∀ k, Measurable (U k)) (hY_meas : ∀ k, Measurable (Y k))
    (φ : α → Fin d → ℝ) {Θ : Set (Fin (SoftmaxClassifierNet.paramDim d N a_y) → ℝ)}
    (hΘ : IsCompact Θ) (n : ℕ) :
    Measurable (fun ω ↦ sInf ((fun θ ↦ empiricalClassifierCE (fun i ↦ φ (U i ω))
      (fun i ↦ Y i ω) (SoftmaxClassifierNet.paramProb d N a_y act θ) n) '' Θ)) := by
  simpa only [empiricalClassifierCE_def] using
    measurable_sInf_empMean_of_isCompact hΘ (fun k ↦ (hU_meas k).prodMk (hY_meas k))
      (f := fun θ (z : α × Fin a_y) ↦
        -Real.log (SoftmaxClassifierNet.paramProb d N a_y act θ (φ z.1) z.2))
      (fun z ↦ (continuous_neg_log_paramProb_of_pair ha φ z).continuousOn)
      (fun _ _ ↦ Measurable.of_discrete) n

/-- Almost-sure convergence of the empirical infimum `inf_{θ ∈ Θ} CÊ_n(G_θ(Y | φ ∘ U))` to the
population infimum `inf_{θ ∈ Θ} CE(G_θ(Y | φ ∘ U))` over a nonempty compact parameter set `Θ`. -/
theorem ae_tendsto_sInf_empiricalClassifierCE_paramProb {Ω α : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] {d N a_y : ℕ} [NeZero a_y]
    {act : ℝ → ℝ} (ha : Continuous act) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : ℕ → Ω → α} {Y : ℕ → Ω → Fin a_y} (hU_meas : ∀ k, Measurable (U k))
    (hY_meas : ∀ k, Measurable (Y k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (U i ω, Y i ω)) (fun ω ↦ (U j ω, Y j ω)) μ)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (U k ω, Y k ω)) (fun ω ↦ (U 0 ω, Y 0 ω)) μ μ)
    (φ : α → Fin d → ℝ) {Θ : Set (Fin (SoftmaxClassifierNet.paramDim d N a_y) → ℝ)}
    (hΘ : IsCompact Θ) (hΘ_ne : Θ.Nonempty) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sInf ((fun θ ↦
      empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
        (SoftmaxClassifierNet.paramProb d N a_y act θ) n) '' Θ)) atTop
      (𝓝 (sInf ((fun θ ↦ classifierCE μ (φ ∘ U 0) (Y 0)
        (SoftmaxClassifierNet.paramProb d N a_y act θ)) '' Θ))) := by
  have hpop_cont := continuousOn_classifierCE_paramProb (μ := μ) ha (hU_meas 0) (hY_meas 0) φ hΘ
  filter_upwards [ae_tendsto_sSup_empiricalClassifierCE_sub_classifierCE ha hU_meas hY_meas
    hindep hident φ hΘ] with ω hω
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    hω)
  simpa only [Real.norm_eq_abs] using abs_sInf_image_sub_sInf_image_le_sSup hΘ hΘ_ne
    (continuous_empiricalClassifierCE_param ha _ _ n).continuousOn hpop_cont

/-- Convergence in probability of the empirical infimum `inf_{θ ∈ Θ} CÊ_n(G_θ(Y | φ ∘ U))` to
the population infimum `inf_{θ ∈ Θ} CE(G_θ(Y | φ ∘ U))` over a nonempty compact parameter set
`Θ`. -/
theorem tendstoInMeasure_sInf_empiricalClassifierCE_paramProb {Ω α : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] {d N a_y : ℕ} [NeZero a_y]
    {act : ℝ → ℝ} (ha : Continuous act) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : ℕ → Ω → α} {Y : ℕ → Ω → Fin a_y} (hU_meas : ∀ k, Measurable (U k))
    (hY_meas : ∀ k, Measurable (Y k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (U i ω, Y i ω)) (fun ω ↦ (U j ω, Y j ω)) μ)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (U k ω, Y k ω)) (fun ω ↦ (U 0 ω, Y 0 ω)) μ μ)
    (φ : α → Fin d → ℝ) {Θ : Set (Fin (SoftmaxClassifierNet.paramDim d N a_y) → ℝ)}
    (hΘ : IsCompact Θ) (hΘ_ne : Θ.Nonempty) :
    TendstoInMeasure μ (fun (n : ℕ) ω ↦ sInf ((fun θ ↦
      empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
        (SoftmaxClassifierNet.paramProb d N a_y act θ) n) '' Θ)) atTop
      (fun _ ↦ sInf ((fun θ ↦ classifierCE μ (φ ∘ U 0) (Y 0)
        (SoftmaxClassifierNet.paramProb d N a_y act θ)) '' Θ)) :=
  MeasureTheory.tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (measurable_sInf_empiricalClassifierCE_paramProb ha hU_meas hY_meas φ hΘ
      n).aestronglyMeasurable)
    (ae_tendsto_sInf_empiricalClassifierCE_paramProb ha hU_meas hY_meas hindep hident φ hΘ hΘ_ne)

/-- Bundled uniform convergence theorem for `empiricalClassifierCE` and its empirical infimum
with `Real.sigmoid` activation on a nonempty compact parameter set `Θ`. -/
theorem empiricalClassifierCE_uniform_convergence_sigmoid {Ω α : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] {d N a_y : ℕ} [NeZero a_y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → Ω → α} {Y : ℕ → Ω → Fin a_y}
    (hU_meas : ∀ k, Measurable (U k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (U i ω, Y i ω)) (fun ω ↦ (U j ω, Y j ω)) μ)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (U k ω, Y k ω)) (fun ω ↦ (U 0 ω, Y 0 ω)) μ μ)
    (φ : α → Fin d → ℝ) {Θ : Set (Fin (SoftmaxClassifierNet.paramDim d N a_y) → ℝ)}
    (hΘ : IsCompact Θ) (hΘ_ne : Θ.Nonempty) :
    ContinuousOn (fun θ ↦ classifierCE μ (φ ∘ U 0) (Y 0)
      (SoftmaxClassifierNet.paramProb d N a_y Real.sigmoid θ)) Θ ∧
    (∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Θ,
      |empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
          (SoftmaxClassifierNet.paramProb d N a_y Real.sigmoid θ) n -
        classifierCE μ (φ ∘ U 0) (Y 0)
          (SoftmaxClassifierNet.paramProb d N a_y Real.sigmoid θ)| ≤ ε / 2) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup ((fun θ ↦
      |empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
          (SoftmaxClassifierNet.paramProb d N a_y Real.sigmoid θ) n -
        classifierCE μ (φ ∘ U 0) (Y 0)
          (SoftmaxClassifierNet.paramProb d N a_y Real.sigmoid θ)|) '' Θ)) atTop (𝓝 0)) ∧
    TendstoInMeasure μ (fun (n : ℕ) ω ↦ sSup ((fun θ ↦
      |empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
          (SoftmaxClassifierNet.paramProb d N a_y Real.sigmoid θ) n -
        classifierCE μ (φ ∘ U 0) (Y 0)
          (SoftmaxClassifierNet.paramProb d N a_y Real.sigmoid θ)|) '' Θ)) atTop (fun _ ↦ 0) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sInf ((fun θ ↦
      empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
        (SoftmaxClassifierNet.paramProb d N a_y Real.sigmoid θ) n) '' Θ)) atTop
      (𝓝 (sInf ((fun θ ↦ classifierCE μ (φ ∘ U 0) (Y 0)
        (SoftmaxClassifierNet.paramProb d N a_y Real.sigmoid θ)) '' Θ)))) ∧
    TendstoInMeasure μ (fun (n : ℕ) ω ↦ sInf ((fun θ ↦
      empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
        (SoftmaxClassifierNet.paramProb d N a_y Real.sigmoid θ) n) '' Θ)) atTop
      (fun _ ↦ sInf ((fun θ ↦ classifierCE μ (φ ∘ U 0) (Y 0)
        (SoftmaxClassifierNet.paramProb d N a_y Real.sigmoid θ)) '' Θ)) :=
  let ha : Continuous Real.sigmoid := (NeuralNetwork.contDiff_sigmoid' (k := 0)).continuous
  ⟨continuousOn_classifierCE_paramProb ha (hU_meas 0) (hY_meas 0) φ hΘ,
   ae_forall_abs_empiricalClassifierCE_sub_classifierCE_le_half ha hU_meas hY_meas hindep hident
     φ hΘ,
   ae_tendsto_sSup_empiricalClassifierCE_sub_classifierCE ha hU_meas hY_meas hindep hident φ hΘ,
   tendstoInMeasure_sSup_empiricalClassifierCE_sub_classifierCE ha hU_meas hY_meas hindep hident
     φ hΘ,
   ae_tendsto_sInf_empiricalClassifierCE_paramProb ha hU_meas hY_meas hindep hident φ hΘ hΘ_ne,
   tendstoInMeasure_sInf_empiricalClassifierCE_paramProb ha hU_meas hY_meas hindep hident φ hΘ
     hΘ_ne⟩

end EmpiricalCEConvergence

/-! ### Non-Vacuity Witness on a Compact Parameter Box and Bernoulli Process -/

section Witness

/-- Concrete non-vacuity witness instantiating the uniform convergence of `empiricalClassifierCE`
and its empirical infimum on the compact parameter box `paramBox (paramDim 2 3 2) 1` and a
non-degenerate i.i.d. `Measure.infinitePi` product-Bernoulli process `(U_i, Y_i)`. -/
theorem exists_nontrivial_empiricalClassifierCE_uniform_convergence :
    let Θ : Set (Fin (SoftmaxClassifierNet.paramDim 2 3 2) → ℝ) :=
      paramBox (SoftmaxClassifierNet.paramDim 2 3 2) 1
    let pU : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let pY : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
    let Q : Measure (Fin 2 × Fin 2) :=
      (ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 pU).prod
        (ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 pY)
    let μ : Measure (ℕ → Fin 2 × Fin 2) := Measure.infinitePi fun _ : ℕ ↦ Q
    let U : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun i ω ↦ (ω i).1
    let Y : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun i ω ↦ (ω i).2
    let φ : Fin 2 → Fin 2 → ℝ := fun u j ↦ if j = 0 then (u : ℝ) else 1 - (u : ℝ)
    IsProbabilityMeasure μ ∧ IsCompact Θ ∧ Θ.Nontrivial ∧
      0 < μ {ω | U 0 ω = 0} ∧ 0 < μ {ω | U 0 ω = 1} ∧
      0 < μ {ω | Y 0 ω = 0} ∧ 0 < μ {ω | Y 0 ω = 1} ∧
      ContinuousOn (fun θ ↦ classifierCE μ (φ ∘ U 0) (Y 0)
        (SoftmaxClassifierNet.paramProb 2 3 2 Real.sigmoid θ)) Θ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sSup ((fun θ ↦
        |empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
            (SoftmaxClassifierNet.paramProb 2 3 2 Real.sigmoid θ) n -
          classifierCE μ (φ ∘ U 0) (Y 0)
            (SoftmaxClassifierNet.paramProb 2 3 2 Real.sigmoid θ)|) '' Θ)) atTop (𝓝 0)) ∧
      TendstoInMeasure μ (fun (n : ℕ) ω ↦ sSup ((fun θ ↦
        |empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
            (SoftmaxClassifierNet.paramProb 2 3 2 Real.sigmoid θ) n -
          classifierCE μ (φ ∘ U 0) (Y 0)
            (SoftmaxClassifierNet.paramProb 2 3 2 Real.sigmoid θ)|) '' Θ)) atTop (fun _ ↦ 0) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sInf ((fun θ ↦
        empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
          (SoftmaxClassifierNet.paramProb 2 3 2 Real.sigmoid θ) n) '' Θ)) atTop
        (𝓝 (sInf ((fun θ ↦ classifierCE μ (φ ∘ U 0) (Y 0)
          (SoftmaxClassifierNet.paramProb 2 3 2 Real.sigmoid θ)) '' Θ)))) ∧
      TendstoInMeasure μ (fun (n : ℕ) ω ↦ sInf ((fun θ ↦
        empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
          (SoftmaxClassifierNet.paramProb 2 3 2 Real.sigmoid θ) n) '' Θ)) atTop
        (fun _ ↦ sInf ((fun θ ↦ classifierCE μ (φ ∘ U 0) (Y 0)
          (SoftmaxClassifierNet.paramProb 2 3 2 Real.sigmoid θ)) '' Θ)) := by
  let Θ : Set (Fin (SoftmaxClassifierNet.paramDim 2 3 2) → ℝ) :=
    paramBox (SoftmaxClassifierNet.paramDim 2 3 2) 1
  let pU : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let pY : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let Q : Measure (Fin 2 × Fin 2) :=
    (ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 pU).prod
      (ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 pY)
  let μ : Measure (ℕ → Fin 2 × Fin 2) := Measure.infinitePi fun _ : ℕ ↦ Q
  let U : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun i ω ↦ (ω i).1
  let Y : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun i ω ↦ (ω i).2
  let φ : Fin 2 → Fin 2 → ℝ := fun u j ↦ if j = 0 then (u : ℝ) else 1 - (u : ℝ)
  have hΘ : IsCompact Θ := isCompact_paramBox _ 1
  have hΘ_ne : Θ.Nonempty := nonempty_paramBox _ zero_le_one
  have hΘ_nt : Θ.Nontrivial := ⟨0, mem_paramBox_of_le (R := 1) fun _ ↦ by norm_num,
    fun _ ↦ 1, mem_paramBox_of_le (R := 1) fun _ ↦ by norm_num,
    fun h ↦ by
      have := congrFun h ⟨0, by simp [SoftmaxClassifierNet.paramDim_def]⟩
      norm_num at this⟩
  have hU_meas : ∀ k, Measurable (U k) := fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦ measurable_snd.comp (measurable_pi_apply k)
  have hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (U i ω, Y i ω)) (fun ω ↦ (U j ω, Y j ω)) μ :=
    fun _ _ hij ↦ (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q)).indepFun hij
  have hident : ∀ k,
      IdentDistrib (fun ω ↦ (U k ω, Y k ω)) (fun ω ↦ (U 0 ω, Y 0 ω)) μ μ :=
    fun k ↦ Measure.identDistrib_eval_infinitePi Q k 0
  have heval0 : μ.map (fun ω : ℕ → Fin 2 × Fin 2 ↦ ω 0) = Q :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ Q) 0
  have hmap0 : ∀ s : Set (Fin 2 × Fin 2), MeasurableSet s →
      μ ((fun ω : ℕ → Fin 2 × Fin 2 ↦ ω 0) ⁻¹' s) = Q s := fun s hs ↦ by
    rw [← Measure.map_apply (measurable_pi_apply (X := fun _ : ℕ ↦ Fin 2 × Fin 2) 0) hs, heval0]
  have hU0_pos : 0 < μ {ω | U 0 ω = 0} := by
    have hset : {ω : ℕ → Fin 2 × Fin 2 | U 0 ω = 0} =
        (fun ω ↦ ω 0) ⁻¹' (({0} : Set (Fin 2)) ×ˢ (Set.univ : Set (Fin 2))) := by
      ext ω; simp [U]
    rw [hset, hmap0 _ ((measurableSet_singleton (0 : Fin 2)).prod MeasurableSet.univ),
      Measure.prod_prod, measure_univ, mul_one,
      ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem pU
        (measurableSet_singleton (0 : Fin 2)) rfl (by decide)]
    exact ENNReal.coe_pos.mpr (by rw [← NNReal.coe_pos]; norm_num [pU])
  have hU1_pos : 0 < μ {ω | U 0 ω = 1} := by
    have hset : {ω : ℕ → Fin 2 × Fin 2 | U 0 ω = 1} =
        (fun ω ↦ ω 0) ⁻¹' (({1} : Set (Fin 2)) ×ˢ (Set.univ : Set (Fin 2))) := by
      ext ω; simp [U]
    rw [hset, hmap0 _ ((measurableSet_singleton (1 : Fin 2)).prod MeasurableSet.univ),
      Measure.prod_prod, measure_univ, mul_one,
      ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem pU
        (measurableSet_singleton (1 : Fin 2)) (by decide) rfl]
    exact ENNReal.coe_pos.mpr (by rw [← NNReal.coe_pos]; norm_num [pU, unitInterval.coe_symm_eq])
  have hY0_pos : 0 < μ {ω | Y 0 ω = 0} := by
    have hset : {ω : ℕ → Fin 2 × Fin 2 | Y 0 ω = 0} =
        (fun ω ↦ ω 0) ⁻¹' ((Set.univ : Set (Fin 2)) ×ˢ ({0} : Set (Fin 2))) := by
      ext ω; simp [Y]
    rw [hset, hmap0 _ (MeasurableSet.univ.prod (measurableSet_singleton (0 : Fin 2))),
      Measure.prod_prod, measure_univ, one_mul,
      ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem pY
        (measurableSet_singleton (0 : Fin 2)) rfl (by decide)]
    exact ENNReal.coe_pos.mpr (by rw [← NNReal.coe_pos]; norm_num [pY])
  have hY1_pos : 0 < μ {ω | Y 0 ω = 1} := by
    have hset : {ω : ℕ → Fin 2 × Fin 2 | Y 0 ω = 1} =
        (fun ω ↦ ω 0) ⁻¹' ((Set.univ : Set (Fin 2)) ×ˢ ({1} : Set (Fin 2))) := by
      ext ω; simp [Y]
    rw [hset, hmap0 _ (MeasurableSet.univ.prod (measurableSet_singleton (1 : Fin 2))),
      Measure.prod_prod, measure_univ, one_mul,
      ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem pY
        (measurableSet_singleton (1 : Fin 2)) (by decide) rfl]
    exact ENNReal.coe_pos.mpr (by rw [← NNReal.coe_pos]; norm_num [pY, unitInterval.coe_symm_eq])
  obtain ⟨hcont, _, hsSup_ae, hsSup_prob, hsInf_ae, hsInf_prob⟩ :=
    empiricalClassifierCE_uniform_convergence_sigmoid hU_meas hY_meas hindep hident φ hΘ hΘ_ne
  exact ⟨inferInstance, hΘ, hΘ_nt, hU0_pos, hU1_pos, hY0_pos, hY1_pos,
    hcont, hsSup_ae, hsSup_prob, hsInf_ae, hsInf_prob⟩

end Witness

end Papers.arxiv_2012_11197

end
