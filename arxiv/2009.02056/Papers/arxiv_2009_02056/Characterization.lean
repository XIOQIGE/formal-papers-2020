module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osman Kamari, Francesco Buono, "On extropy
   of past lifetime distribution", arXiv:2009.02056v1, https://arxiv.org/abs/2009.02056, DOI:
   https://doi.org/10.1007/s11587-020-00488-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_02056.Examples
public import Papers.arxiv_2009_02056.OrderStatistics
public import Papers.arxiv_2009_02056.PastExtropyProperties

import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Exponential.Quantile

/-!
# Order-Statistic Characterizations and Joint Non-Vacuity Witnesses

This module formalizes Lemma 3.1 and Theorem 3.3 from Section 3 of Kamari and Buono
(`arXiv:2009.02056v1`, *On extropy of past lifetime distribution*), together with joint
non-vacuity witnesses inhabiting the main theorems across the paper on genuine continuous
distributions:

- `Papers.arxiv_2009_02056.counterexample_extropy_maxOrderStatMeasure_eq_of_nonneg`: regular
  density-verified counterexample (`uniformMeasure 0 1` vs `uniformMeasure 1 2`) demonstrating that
  assuming `X, Y ≥ 0` and equality of maximum order-statistic extropies determines the
  distribution only up to a location shift unless the lower support endpoints coincide.
- `Papers.arxiv_2009_02056.eq_map_add_const_of_forall_extropy_maxOrderStatMeasure_eq` and
  `Papers.arxiv_2009_02056.eq_of_forall_extropy_maxOrderStatMeasure_eq_of_nonneg`: sharp
  shift-uniqueness and equal-endpoint nonnegative uniqueness characterizations from
  `extropy (maxOrderStatMeasure n _)` for all `n ≥ 1`.
- `Papers.arxiv_2009_02056.eq_iff_forall_pastExtropy_maxOrderStatMeasure_eq_of_nonneg` and
  `Papers.arxiv_2009_02056.eq_iff_forall_pastExtropy_maxOrderStatMeasure_eq`: full equivalence
  characterizations via past extropy of maximum order statistics for nonnegative (and general
  bounded-below) lifetimes, complemented by
  `exists_ne_forall_pastExtropy_maxOrderStatMeasure_eq_of_not_bddBelow` from `PaperLib`.
- Joint non-vacuity witnesses on genuine distributions: `expMeasure 1`, `wideTwoTentMeasure` (a
  continuous bimodal tent law strictly decreasing in past extropy on `(10 + 1 / 10, 10 + 1 / 2)`),
  `weibullMeasure 2 1`, and `(uniformMeasure 0 1, uniformMeasure 1 2)`.

## Main declarations

- `Papers.arxiv_2009_02056.counterexample_extropy_maxOrderStatMeasure_eq_of_nonneg`
- `Papers.arxiv_2009_02056.eq_map_add_const_of_forall_extropy_maxOrderStatMeasure_eq`
- `Papers.arxiv_2009_02056.eq_of_forall_extropy_maxOrderStatMeasure_eq_of_nonneg`
- `Papers.arxiv_2009_02056.eq_iff_forall_pastExtropy_maxOrderStatMeasure_eq_of_nonneg`
- `Papers.arxiv_2009_02056.eq_iff_forall_pastExtropy_maxOrderStatMeasure_eq`
- `Papers.arxiv_2009_02056.wideTwoTentDensity`, `Papers.arxiv_2009_02056.wideTwoTentMeasure`
- `Papers.arxiv_2009_02056.continuous_wideTwoTentDensity`,
  `Papers.arxiv_2009_02056.wideTwoTentDensity_nonneg`
- `Papers.arxiv_2009_02056.isProbabilityMeasure_wideTwoTentMeasure`
- `Papers.arxiv_2009_02056.nonvacuity_expMeasure_theorems`
- `Papers.arxiv_2009_02056.nonvacuity_wideTwoTentMeasure_decreasing`
- `Papers.arxiv_2009_02056.nonvacuity_orderStats_characterizations`

## Source correspondence

- `kamaribuono.tex` (`arXiv:2009.02056v1`, Section 3): Lemma 3.1 and Theorem 3.3.
-/

public section

open Filter PaperLib.InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2009_02056

/-! ### Characterizations by Maximum Order Statistics and Refutation -/

section Characterizations

private lemma uniformMeasure_Ioo_props {a b : ℝ} (hab : a < b) :
    let μ := TauCeti.Probability.uniformMeasure a b
    let f := TauCeti.Probability.uniformPDFReal a b
    IsProbabilityMeasure μ ∧
      μ = (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ∧
      AEMeasurable f ∧ 0 ≤ᵐ[volume] f ∧ Integrable (fun x ↦ f x ^ 2) volume ∧
      (∀ᵐ x ∂μ, x ∈ Set.Ioo a b) ∧ ContinuousOn f (Set.Ioo a b) ∧
      (∀ x ∈ Set.Ioo a b, 0 < f x) := by
  let μ := TauCeti.Probability.uniformMeasure a b
  let f := TauCeti.Probability.uniformPDFReal a b
  have _ : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x) := by
    dsimp [μ, f]
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    congr 1; funext x
    exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal x
  have hnn : 0 ≤ᵐ[volume] f := ae_of_all _ fun x ↦ by
    change 0 ≤ TauCeti.Probability.uniformPDFReal a b x
    by_cases hx : x ∈ Set.Ioc a b
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hx]
      exact inv_nonneg.mpr (sub_pos.mpr hab).le
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx]
  have hsq : Integrable (fun x ↦ f x ^ 2) volume := by
    refine (integrableOn_iff_integrable_of_support_subset (s := Set.Ioc a b) fun x hx ↦
      ?_).mp ((integrableOn_const (C := (b - a)⁻¹ ^ 2)
        (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun x hx ↦ by
          dsimp only [f]
          rw [TauCeti.Probability.uniformPDFReal_of_mem hx]) measurableSet_Ioc)
    by_contra hnot
    exact hx (by
      dsimp only [f]
      rw [TauCeti.Probability.uniformPDFReal_of_notMem hnot, zero_pow two_ne_zero])
  have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  have hμ_I : ∀ᵐ x ∂μ, x ∈ Set.Ioo a b := by
    rw [ae_iff]
    have hsub : (Set.Ioo a b)ᶜ ⊆ (Set.Ioc a b)ᶜ ∪ ({b} : Set ℝ) := fun x hx ↦ by
      by_cases hxb : x = b
      · exact Or.inr hxb
      · exact Or.inl fun hmem ↦ hx ⟨hmem.1, lt_of_le_of_ne hmem.2 hxb⟩
    have hIoc_null : μ (Set.Ioc a b)ᶜ = 0 := by
      have hemp : (Set.Ioc a b)ᶜ ∩ Set.Ioc a b = ∅ := Set.compl_inter_self _
      rw [show μ = TauCeti.Probability.uniformMeasure a b from rfl,
        TauCeti.Probability.uniformMeasure_apply, hemp, measure_empty, mul_zero]
    exact measure_mono_null hsub (measure_union_null hIoc_null (measure_singleton b))
  have hf_cont : ContinuousOn f (Set.Ioo a b) :=
    continuousOn_const.congr fun x hx ↦ by
      dsimp only [f]
      rw [TauCeti.Probability.uniformPDFReal_of_mem ⟨hx.1, hx.2.le⟩]
  have hf_pos : ∀ x ∈ Set.Ioo a b, 0 < f x := fun x hx ↦ by
    dsimp only [f]
    rw [TauCeti.Probability.uniformPDFReal_of_mem ⟨hx.1, hx.2.le⟩]
    exact inv_pos.mpr (sub_pos.mpr hab)
  exact ⟨inferInstance, hμ, TauCeti.Probability.measurable_uniformPDFReal.aemeasurable, hnn, hsq,
    hμ_I, hf_cont, hf_pos⟩

/-- **Regularity-verified counterexample to unguarded uniqueness from extropies of sample maxima:**
`uniformMeasure 0 1` and `uniformMeasure 1 2` are distinct nonnegative probability measures
satisfying all smooth open-interval density hypotheses and having identical maximum order-statistic
extropies for every `n ≥ 1` (since `uniformMeasure 1 2 = (uniformMeasure 0 1).map (· + 1)`). -/
theorem counterexample_extropy_maxOrderStatMeasure_eq_of_nonneg :
    ∃ μ ν : Measure ℝ, ∃ f g : ℝ → ℝ, ∃ I₁ I₂ : Set ℝ,
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ = (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ∧ AEMeasurable f ∧
      0 ≤ᵐ[volume] f ∧ Integrable (fun x ↦ f x ^ 2) volume ∧
      IsOpen I₁ ∧ I₁.OrdConnected ∧ (∀ᵐ x ∂μ, x ∈ I₁) ∧
      ContinuousOn f I₁ ∧ (∀ x ∈ I₁, 0 < f x) ∧ μ (Set.Iio 0) = 0 ∧
      ν = (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) ∧ AEMeasurable g ∧
      0 ≤ᵐ[volume] g ∧ Integrable (fun x ↦ g x ^ 2) volume ∧
      IsOpen I₂ ∧ I₂.OrdConnected ∧ (∀ᵐ x ∂ν, x ∈ I₂) ∧
      ContinuousOn g I₂ ∧ (∀ x ∈ I₂, 0 < g x) ∧ ν (Set.Iio 0) = 0 ∧
      (∀ n : ℕ, 1 ≤ n →
        extropy (maxOrderStatMeasure n μ) = extropy (maxOrderStatMeasure n ν)) ∧
      μ ≠ ν := by
  let μ := TauCeti.Probability.uniformMeasure 0 1
  let ν := TauCeti.Probability.uniformMeasure 1 2
  let f := TauCeti.Probability.uniformPDFReal 0 1
  let g := TauCeti.Probability.uniformPDFReal 1 2
  obtain ⟨_, hμ, hfm, hnn, hsq₁, hμ_I₁, hf_cont, hf_pos⟩ := uniformMeasure_Ioo_props zero_lt_one
  obtain ⟨_, hν, hgm, gnn, hsq₂, hν_I₂, hg_cont, hg_pos⟩ := uniformMeasure_Ioo_props one_lt_two
  have hμ0 : μ (Set.Iio 0) = 0 := by
    dsimp [μ]
    rw [TauCeti.Probability.uniformMeasure_Iio zero_lt_one zero_le_one]
    simp
  have hν0 : ν (Set.Iio 0) = 0 := by
    dsimp [ν]
    rw [TauCeti.Probability.uniformMeasure_Iio one_lt_two (by norm_num)]
    simp; norm_num
  have hJ : ∀ n : ℕ, 1 ≤ n →
      extropy (maxOrderStatMeasure n μ) = extropy (maxOrderStatMeasure n ν) := fun n hn ↦ by
    dsimp [μ, ν]
    rw [extropy_maxOrderStatMeasure_uniformMeasure hn zero_lt_one,
      extropy_maxOrderStatMeasure_uniformMeasure hn one_lt_two]
    norm_num
  have hne : μ ≠ ν := by
    intro h
    have hcdf : cdf μ 1 = cdf ν 1 := by rw [h]
    dsimp [μ, ν] at hcdf
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one 1,
      TauCeti.Probability.cdf_uniformMeasure one_lt_two 1] at hcdf
    norm_num at hcdf
  exact ⟨μ, ν, f, g, Set.Ioo 0 1, Set.Ioo 1 2, inferInstance, inferInstance,
    hμ, hfm, hnn, hsq₁, isOpen_Ioo, ordConnected_Ioo, hμ_I₁, hf_cont, hf_pos, hμ0,
    hν, hgm, gnn, hsq₂, isOpen_Ioo, ordConnected_Ioo, hν_I₂, hg_cont, hg_pos, hν0, hJ, hne⟩

private lemma subset_Ici_zero_of_Iio_zero {μ : Measure ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (h0 : μ (Set.Iio 0) = 0) (hI_open : IsOpen I) (hf_pos : ∀ x ∈ I, 0 < f x) :
    I ⊆ Set.Ici 0 := by
  intro x hx
  by_contra hx0
  have hx_lt : x ∈ Set.Iio 0 := not_le.mp hx0
  have hU_open : IsOpen (I ∩ Set.Iio 0) := hI_open.inter isOpen_Iio
  have hU_pos : 0 < volume (I ∩ Set.Iio 0) := hU_open.measure_pos volume ⟨x, hx, hx_lt⟩
  have hμ_pos : 0 < μ (I ∩ Set.Iio 0) := by
    rw [hμ, withDensity_apply _ hU_open.measurableSet, pos_iff_ne_zero]
    intro hzero
    have hae0 := (setLIntegral_eq_zero_iff' hU_open.measurableSet
      hfm.ennreal_ofReal.restrict).mp hzero
    have hae_pos : ∀ᵐ y ∂volume, y ∈ I ∩ Set.Iio 0 → ENNReal.ofReal (f y) ≠ 0 :=
      ae_of_all _ fun y hy ↦ (ENNReal.ofReal_pos.mpr (hf_pos y hy.1)).ne'
    have hnull : ∀ᵐ y ∂volume, y ∉ I ∩ Set.Iio 0 := by
      filter_upwards [hae0, hae_pos] with y h1 h2 hy
      exact h2 hy (h1 hy)
    have hvol0 : volume (I ∩ Set.Iio 0) = 0 := by
      rw [show (I ∩ Set.Iio 0) = {y | ¬y ∉ I ∩ Set.Iio 0} from by ext y; simp]
      exact ae_iff.mp hnull
    exact hU_pos.ne' hvol0
  exact (not_le_of_gt hμ_pos) (h0 ▸ measure_mono Set.inter_subset_right)

/-- **Shift-uniqueness characterization via extropy of the sample maximum** (sharp repair of
Lemma 3.1 of `kamaribuono.tex:392-395`): under open-interval continuous positive density
regularity, equality of `extropy (maxOrderStatMeasure n _)` for all `n ≥ 1` determines the
distribution uniquely up to translation (`∃ C : ℝ, ν = μ.map (· + C)`). -/
theorem eq_map_add_const_of_forall_extropy_maxOrderStatMeasure_eq
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : ℝ → ℝ} {I₁ I₂ : Set ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq₁ : Integrable (fun x ↦ f x ^ 2) volume)
    (hI₁_open : IsOpen I₁) (hI₁_ord : I₁.OrdConnected) (hμ_I₁ : ∀ᵐ x ∂μ, x ∈ I₁)
    (hf_cont : ContinuousOn f I₁) (hf_pos : ∀ x ∈ I₁, 0 < f x)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (gnn : 0 ≤ᵐ[volume] g) (hsq₂ : Integrable (fun x ↦ g x ^ 2) volume)
    (hI₂_open : IsOpen I₂) (hI₂_ord : I₂.OrdConnected) (hν_I₂ : ∀ᵐ x ∂ν, x ∈ I₂)
    (hg_cont : ContinuousOn g I₂) (hg_pos : ∀ x ∈ I₂, 0 < g x)
    (hJ : ∀ n : ℕ, 1 ≤ n →
      extropy (maxOrderStatMeasure n μ) = extropy (maxOrderStatMeasure n ν)) :
    ∃ C : ℝ, ν = μ.map (· + C) :=
  PaperLib.InformationTheory.eq_map_add_const_of_forall_extropy_maxOrderStatMeasure_eq
    hμ hfm hnn hsq₁ hI₁_open hI₁_ord hμ_I₁ hf_cont hf_pos
    hν hgm gnn hsq₂ hI₂_open hI₂_ord hν_I₂ hg_cont hg_pos hJ

/-- **Nonnegative uniqueness characterization via extropy of the sample maximum.** Under
`μ (Iio 0) = 0` and `ν (Iio 0) = 0`, equality of `extropy (maxOrderStatMeasure n _)` for all
`n ≥ 1` together with matching lower support endpoints `sInf I₁ = sInf I₂` implies `μ = ν`. -/
theorem eq_of_forall_extropy_maxOrderStatMeasure_eq_of_nonneg
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : ℝ → ℝ} {I₁ I₂ : Set ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq₁ : Integrable (fun x ↦ f x ^ 2) volume)
    (hI₁_open : IsOpen I₁) (hI₁_ord : I₁.OrdConnected) (hμ_I₁ : ∀ᵐ x ∂μ, x ∈ I₁)
    (hf_cont : ContinuousOn f I₁) (hf_pos : ∀ x ∈ I₁, 0 < f x) (hμ0 : μ (Set.Iio 0) = 0)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (gnn : 0 ≤ᵐ[volume] g) (hsq₂ : Integrable (fun x ↦ g x ^ 2) volume)
    (hI₂_open : IsOpen I₂) (hI₂_ord : I₂.OrdConnected) (hν_I₂ : ∀ᵐ x ∂ν, x ∈ I₂)
    (hg_cont : ContinuousOn g I₂) (hg_pos : ∀ x ∈ I₂, 0 < g x) (hν0 : ν (Set.Iio 0) = 0)
    (hsInf : sInf I₁ = sInf I₂)
    (hJ : ∀ n : ℕ, 1 ≤ n →
      extropy (maxOrderStatMeasure n μ) = extropy (maxOrderStatMeasure n ν)) :
    μ = ν :=
  eq_of_forall_extropy_maxOrderStatMeasure_eq
    hμ hfm hnn hsq₁ hI₁_open hI₁_ord hμ_I₁ hf_cont hf_pos
    ⟨0, fun _ hx ↦ subset_Ici_zero_of_Iio_zero hμ hfm hμ0 hI₁_open hf_pos hx⟩
    hν hgm gnn hsq₂ hI₂_open hI₂_ord hν_I₂ hg_cont hg_pos
    ⟨0, fun _ hx ↦ subset_Ici_zero_of_Iio_zero hν hgm hν0 hI₂_open hg_pos hx⟩
    hsInf hJ

/-- **Full equivalence characterization via past extropy of the sample maximum for nonnegative
lifetimes.** Under smooth open-interval density regularity and `μ (Iio 0) = ν (Iio 0) = 0`,
`μ = ν` holds if and only if `pastExtropy (maxOrderStatMeasure n μ) t = pastExtropy
(maxOrderStatMeasure n ν) t` for all `t ≥ 0` and `n ≥ 1`. -/
theorem eq_iff_forall_pastExtropy_maxOrderStatMeasure_eq_of_nonneg
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : ℝ → ℝ} {I₁ I₂ : Set ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hμ0 : μ (Set.Iio 0) = 0)
    (hsq₁ : ∀ t : ℝ, 0 ≤ t → IntegrableOn (fun x ↦ f x ^ 2) (Set.Iio t) volume)
    (hI₁_open : IsOpen I₁) (hI₁_ord : I₁.OrdConnected) (hμ_I₁ : ∀ᵐ x ∂μ, x ∈ I₁)
    (hf_cont : ContinuousOn f I₁) (hf_pos : ∀ x ∈ I₁, 0 < f x)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (gnn : 0 ≤ᵐ[volume] g) (hν0 : ν (Set.Iio 0) = 0)
    (hsq₂ : ∀ t : ℝ, 0 ≤ t → IntegrableOn (fun x ↦ g x ^ 2) (Set.Iio t) volume)
    (hI₂_open : IsOpen I₂) (hI₂_ord : I₂.OrdConnected) (hν_I₂ : ∀ᵐ x ∂ν, x ∈ I₂)
    (hg_cont : ContinuousOn g I₂) (hg_pos : ∀ x ∈ I₂, 0 < g x) :
    μ = ν ↔ ∀ t : ℝ, 0 ≤ t → ∀ n : ℕ, 1 ≤ n →
      pastExtropy (maxOrderStatMeasure n μ) t = pastExtropy (maxOrderStatMeasure n ν) t :=
  ⟨by rintro rfl _ _ _ _; rfl,
   eq_of_forall_pastExtropy_maxOrderStatMeasure_eq_of_nonneg
     hμ hfm hnn hμ0 hsq₁ hI₁_open hI₁_ord hμ_I₁ hf_cont hf_pos
     hν hgm gnn hν0 hsq₂ hI₂_open hI₂_ord hν_I₂ hg_cont hg_pos⟩

/-- **Full equivalence characterization via past extropy of the sample maximum (general
bounded-below support).** -/
theorem eq_iff_forall_pastExtropy_maxOrderStatMeasure_eq
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : ℝ → ℝ} {I₁ I₂ : Set ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq₁ : ∀ t : ℝ, IntegrableOn (fun x ↦ f x ^ 2) (Set.Iio t) volume)
    (hI₁_open : IsOpen I₁) (hI₁_ord : I₁.OrdConnected) (hμ_I₁ : ∀ᵐ x ∂μ, x ∈ I₁)
    (hf_cont : ContinuousOn f I₁) (hf_pos : ∀ x ∈ I₁, 0 < f x) (hI₁_bdd : BddBelow I₁)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (gnn : 0 ≤ᵐ[volume] g) (hsq₂ : ∀ t : ℝ, IntegrableOn (fun x ↦ g x ^ 2) (Set.Iio t) volume)
    (hI₂_open : IsOpen I₂) (hI₂_ord : I₂.OrdConnected) (hν_I₂ : ∀ᵐ x ∂ν, x ∈ I₂)
    (hg_cont : ContinuousOn g I₂) (hg_pos : ∀ x ∈ I₂, 0 < g x) (hI₂_bdd : BddBelow I₂) :
    μ = ν ↔ ∀ t : ℝ, ∀ n : ℕ, 1 ≤ n →
      pastExtropy (maxOrderStatMeasure n μ) t = pastExtropy (maxOrderStatMeasure n ν) t :=
  ⟨by rintro rfl _ _ _; rfl,
   eq_of_forall_pastExtropy_maxOrderStatMeasure_eq
     hμ hfm hnn hsq₁ hI₁_open hI₁_ord hμ_I₁ hf_cont hf_pos hI₁_bdd
     hν hgm gnn hsq₂ hI₂_open hI₂_ord hν_I₂ hg_cont hg_pos hI₂_bdd⟩

end Characterizations

/-! ### Non-Vacuity Witnesses Across Main Theorems -/

section NonVacuity

private lemma tent_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    max (1 - |2 * x - 1|) 0 = 0 := by
  rw [max_eq_right_iff]
  rcases not_and_or.mp hx with hx0 | hx1
  · rw [not_le] at hx0
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [not_le] at hx1
    rw [abs_of_pos (by linarith)]
    linarith

private lemma integral_tent_zero_one :
    ∫ x in (0 : ℝ)..1, max (1 - |2 * x - 1|) 0 = 1 / 2 := by
  have hc : Continuous fun x : ℝ ↦ max (1 - |2 * x - 1|) 0 := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 2))
    (hc.intervalIntegrable (1 / 2) 1)]
  have h1 :
      ∫ x in (0 : ℝ)..(1 / 2), max (1 - |2 * x - 1|) 0 = ∫ x in (0 : ℝ)..(1 / 2), 2 * x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hx
    rw [abs_of_nonpos (by linarith [hx.2]), max_eq_left (by linarith [hx.1])]
    ring
  have h2 : ∫ x in (1 / 2 : ℝ)..1, max (1 - |2 * x - 1|) 0 =
      ∫ x in (1 / 2 : ℝ)..1, 2 - 2 * x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hx
    rw [abs_of_nonneg (by linarith [hx.1]), max_eq_left (by linarith [hx.2])]
    ring
  have hd1 : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x :=
    fun x _ ↦ (hasDerivAt_pow 2 x).congr_deriv (by simp)
  have hd2 : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1, HasDerivAt (fun y : ℝ ↦ -(1 - y) ^ 2) (2 - 2 * x) x :=
    fun x _ ↦ (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 2).neg.congr_deriv
      (by simp; ring)
  rw [h1, h2, intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
      ((continuous_const.mul continuous_id).intervalIntegrable 0 (1 / 2)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable (1 / 2) 1)]
  norm_num

/-- Continuous bimodal tent density on `[0, 10] ∪ [10, 11]` (total mass `1 / 2` on each lobe,
vanishing outside `(0, 11)`), providing an intended-domain witness with strictly decreasing past
extropy on `(10 + 1 / 10, 10 + 1 / 2)`. -/
noncomputable def wideTwoTentDensity (x : ℝ) : ℝ :=
  max (1 - |x / 5 - 1|) 0 / 10 + max (1 - |2 * x - 21|) 0

/-- Definitional unfolding of `wideTwoTentDensity`. -/
theorem wideTwoTentDensity_def (x : ℝ) :
    wideTwoTentDensity x = max (1 - |x / 5 - 1|) 0 / 10 + max (1 - |2 * x - 21|) 0 := by rfl

/-- Bimodal continuous probability measure whose past extropy is strictly decreasing on
`(10 + 1 / 10, 10 + 1 / 2)`. -/
noncomputable def wideTwoTentMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (wideTwoTentDensity x)

/-- Definitional unfolding of `wideTwoTentMeasure`. -/
theorem wideTwoTentMeasure_def :
    wideTwoTentMeasure = volume.withDensity fun x ↦ ENNReal.ofReal (wideTwoTentDensity x) := by rfl

/-- `wideTwoTentDensity` is continuous on `ℝ`. -/
theorem continuous_wideTwoTentDensity : Continuous wideTwoTentDensity := by
  have hfun : wideTwoTentDensity =
      fun x ↦ max (1 - |x / 5 - 1|) 0 / 10 + max (1 - |2 * x - 21|) 0 :=
    funext wideTwoTentDensity_def
  rw [hfun]
  fun_prop

/-- `wideTwoTentDensity` is everywhere nonnegative. -/
theorem wideTwoTentDensity_nonneg (x : ℝ) : 0 ≤ wideTwoTentDensity x := by
  rw [wideTwoTentDensity_def]
  positivity

private lemma wideTwoTent_lobe1_eq (x : ℝ) :
    max (1 - |x / 5 - 1|) 0 / 10 = max (1 - |2 * (x / 10) - 1|) 0 / 10 := by
  have h : x / 5 - 1 = 2 * (x / 10) - 1 := by ring
  rw [h]

private lemma wideTwoTent_lobe2_eq (x : ℝ) :
    max (1 - |2 * x - 21|) 0 = max (1 - |2 * (x - 10) - 1|) 0 := by
  have h : 2 * x - 21 = 2 * (x - 10) - 1 := by ring
  rw [h]

private lemma integral_wideTwoTent_lobe1 :
    ∫ x in (0 : ℝ)..10, max (1 - |x / 5 - 1|) 0 / 10 = 1 / 2 := by
  have hcongr : ∫ x in (0 : ℝ)..10, max (1 - |x / 5 - 1|) 0 / 10 =
      (1 / 10 : ℝ) * ∫ x in (0 : ℝ)..10, max (1 - |2 * (x / 10) - 1|) 0 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [wideTwoTent_lobe1_eq]; ring
  rw [hcongr, intervalIntegral.integral_comp_div (fun y : ℝ ↦ max (1 - |2 * y - 1|) 0)
    (by norm_num : (10 : ℝ) ≠ 0)]
  norm_num [integral_tent_zero_one]

/-- `wideTwoTentMeasure` is a probability measure on `ℝ` assigning no mass to `(-∞, 0)`. -/
theorem isProbabilityMeasure_wideTwoTentMeasure :
    IsProbabilityMeasure wideTwoTentMeasure ∧ wideTwoTentMeasure (Set.Iio 0) = 0 := by
  have hint_tent : Integrable (fun x : ℝ ↦ max (1 - |2 * x - 1|) 0) volume := by
    refine (integrableOn_iff_integrable_of_support_subset (s := Set.Icc (0 : ℝ) 1) fun x hx ↦
      ?_).mp (by fun_prop : Continuous fun x : ℝ ↦ max (1 - |2 * x - 1|) 0).integrableOn_Icc
    by_contra hnot
    exact hx (tent_eq_zero_of_notMem hnot)
  have hint_tent_val : ∫ x : ℝ, max (1 - |2 * x - 1|) 0 = 1 / 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (0 : ℝ) 1)
        fun _ hx ↦ tent_eq_zero_of_notMem hx,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_tent_zero_one]
  have hint1 : Integrable (fun x : ℝ ↦ max (1 - |x / 5 - 1|) 0 / 10) volume := by
    have hfun : (fun x : ℝ ↦ max (1 - |x / 5 - 1|) 0 / 10) =
        fun x ↦ (1 / 10 : ℝ) * max (1 - |2 * (x * (10 : ℝ)⁻¹) - 1|) 0 := by
      funext x
      rw [show x / 5 - 1 = 2 * (x * (10 : ℝ)⁻¹) - 1 by ring]
      ring
    rw [hfun]
    exact (hint_tent.comp_mul_right' (by norm_num : (10 : ℝ)⁻¹ ≠ 0)).const_mul _
  have hint1_val : ∫ x : ℝ, max (1 - |x / 5 - 1|) 0 / 10 = 1 / 2 := by
    have hfun : (fun x : ℝ ↦ max (1 - |x / 5 - 1|) 0 / 10) =
        fun x ↦ (1 / 10 : ℝ) * max (1 - |2 * (x * (10 : ℝ)⁻¹) - 1|) 0 := by
      funext x
      rw [show x / 5 - 1 = 2 * (x * (10 : ℝ)⁻¹) - 1 by ring]
      ring
    rw [hfun, integral_const_mul,
      Measure.integral_comp_mul_right (fun y : ℝ ↦ max (1 - |2 * y - 1|) 0) (10 : ℝ)⁻¹]
    norm_num [hint_tent_val]
  have hint2 : Integrable (fun x : ℝ ↦ max (1 - |2 * x - 21|) 0) volume := by
    have hfun : (fun x : ℝ ↦ max (1 - |2 * x - 21|) 0) =
        fun x ↦ max (1 - |2 * (x - 10) - 1|) 0 := funext wideTwoTent_lobe2_eq
    rw [hfun]
    exact hint_tent.comp_sub_right 10
  have hint2_val : ∫ x : ℝ, max (1 - |2 * x - 21|) 0 = 1 / 2 := by
    have hfun : (fun x : ℝ ↦ max (1 - |2 * x - 21|) 0) =
        fun x ↦ max (1 - |2 * (x - 10) - 1|) 0 := funext wideTwoTent_lobe2_eq
    rw [hfun, MeasureTheory.integral_sub_right_eq_self
      (fun y : ℝ ↦ max (1 - |2 * y - 1|) 0) (10 : ℝ), hint_tent_val]
  have hint_full : Integrable wideTwoTentDensity volume := by
    have hfun : wideTwoTentDensity =
        fun x ↦ max (1 - |x / 5 - 1|) 0 / 10 + max (1 - |2 * x - 21|) 0 :=
      funext wideTwoTentDensity_def
    rw [hfun]
    exact hint1.add hint2
  have hint_one : ∫ x, wideTwoTentDensity x = 1 := by
    have hfun : wideTwoTentDensity =
        fun x ↦ max (1 - |x / 5 - 1|) 0 / 10 + max (1 - |2 * x - 21|) 0 :=
      funext wideTwoTentDensity_def
    rw [hfun, integral_add hint1 hint2, hint1_val, hint2_val]
    norm_num
  have hprob : IsProbabilityMeasure wideTwoTentMeasure := by
    refine ⟨?_⟩
    rw [wideTwoTentMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_full (ae_of_all _ wideTwoTentDensity_nonneg),
      hint_one, ENNReal.ofReal_one]
  refine ⟨hprob, ?_⟩
  rw [wideTwoTentMeasure_def, withDensity_apply _ measurableSet_Iio]
  refine setLIntegral_eq_zero measurableSet_Iio fun x (hx : x < 0) ↦ ?_
  have h1 : x / 10 ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ not_le_of_gt hx (by linarith [h.1])
  have h2 : x - 10 ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ not_le_of_gt hx (by linarith [h.1])
  rw [wideTwoTentDensity_def, wideTwoTent_lobe1_eq, wideTwoTent_lobe2_eq,
    tent_eq_zero_of_notMem h1, tent_eq_zero_of_notMem h2]
  simp

private lemma wideTwoTent_on_lobe2 {x : ℝ} (hx : x ∈ Set.Icc (10 : ℝ) (10 + 1 / 2)) :
    wideTwoTentDensity x = 2 * (x - 10) := by
  have hlobe1 : max (1 - |x / 5 - 1|) 0 = 0 := by
    rw [max_eq_right_iff, abs_of_nonneg (by linarith [hx.1])]
    linarith [hx.1]
  rw [wideTwoTentDensity_def, hlobe1, zero_div, zero_add, wideTwoTent_lobe2_eq,
    abs_of_nonpos (by linarith [hx.2]), max_eq_left (by linarith [hx.1])]
  ring

private lemma wideTwoTent_lobe2_eq_zero_of_le {x : ℝ} (hx : x ≤ 10) :
    max (1 - |2 * x - 21|) 0 = 0 := by
  rw [max_eq_right_iff, abs_of_neg (by linarith)]
  linarith

private lemma wideTwoTent_cdf_and_pastExtropy {t : ℝ}
    (ht : t ∈ Set.Ioo (10 + 1 / 10 : ℝ) (10 + 1 / 2)) :
    0 < cdf wideTwoTentMeasure t ∧
      cdf wideTwoTentMeasure t = 1 / 2 + (t - 10) ^ 2 ∧
      pastExtropy wideTwoTentMeasure t =
        -(1 / (2 * (1 / 2 + (t - 10) ^ 2) ^ 2)) * (1 / 30 + 4 * (t - 10) ^ 3 / 3) := by
  obtain ⟨hprob, h0⟩ := isProbabilityMeasure_wideTwoTentMeasure
  have _ : NullSingletonClass wideTwoTentMeasure := by
    rw [wideTwoTentMeasure_def]; infer_instance
  have ht10 : 10 < t := by linarith [ht.1]
  have hcdf0 : cdf wideTwoTentMeasure 0 = 0 := by
    rw [cdf_eq_real, measureReal_congr (Iio_ae_eq_Iic' (measure_singleton 0)).symm,
      measureReal_def, h0, ENNReal.toReal_zero]
  have hsub := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity
    wideTwoTentMeasure_def continuous_wideTwoTentDensity.aemeasurable
    (ae_of_all _ wideTwoTentDensity_nonneg) 0 t
  rw [hcdf0, sub_zero] at hsub
  have h_lobe1 : ∫ x in (0 : ℝ)..10, wideTwoTentDensity x = 1 / 2 := by
    have hcongr : ∫ x in (0 : ℝ)..10, wideTwoTentDensity x =
        ∫ x in (0 : ℝ)..10, max (1 - |x / 5 - 1|) 0 / 10 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hx
      rw [wideTwoTentDensity_def, wideTwoTent_lobe2_eq_zero_of_le hx.2, add_zero]
    rw [hcongr, integral_wideTwoTent_lobe1]
  have h_lobe2 : ∫ x in (10 : ℝ)..t, wideTwoTentDensity x = (t - 10) ^ 2 := by
    have hcongr : ∫ x in (10 : ℝ)..t, wideTwoTentDensity x =
        ∫ x in (10 : ℝ)..t, 2 * (x - 10) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le ht10.le] at hx
      exact wideTwoTent_on_lobe2 ⟨hx.1, hx.2.trans ht.2.le⟩
    have hd : ∀ x ∈ Set.uIcc (10 : ℝ) t,
        HasDerivAt (fun y : ℝ ↦ (y - 10) ^ 2) (2 * (x - 10)) x :=
      fun x _ ↦ (((hasDerivAt_id x).sub_const 10).pow 2).congr_deriv (by simp)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable 10 t)]
    ring
  have hcdf_eq : cdf wideTwoTentMeasure t = 1 / 2 + (t - 10) ^ 2 := by
    rw [hsub, ← intervalIntegral.integral_add_adjacent_intervals
        (continuous_wideTwoTentDensity.intervalIntegrable 0 10)
        (continuous_wideTwoTentDensity.intervalIntegrable 10 t),
      h_lobe1, h_lobe2]
  have h_sq_0_10 : ∫ x in (0 : ℝ)..10, wideTwoTentDensity x ^ 2 = 1 / 30 := by
    have hcongr : ∫ x in (0 : ℝ)..10, wideTwoTentDensity x ^ 2 =
        (1 / 100 : ℝ) * ∫ x in (0 : ℝ)..10, (max (1 - |2 * (x / 10) - 1|) 0) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hx
      rw [wideTwoTentDensity_def, wideTwoTent_lobe2_eq_zero_of_le hx.2, add_zero,
        wideTwoTent_lobe1_eq]
      ring
    have hc : Continuous fun x : ℝ ↦ (max (1 - |2 * x - 1|) 0) ^ 2 := by fun_prop
    have h_sq01 : ∫ x in (0 : ℝ)..1, (max (1 - |2 * x - 1|) 0) ^ 2 = 1 / 3 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 2))
        (hc.intervalIntegrable (1 / 2) 1)]
      have h1 : ∫ x in (0 : ℝ)..(1 / 2), (max (1 - |2 * x - 1|) 0) ^ 2 =
          ∫ x in (0 : ℝ)..(1 / 2), 4 * x ^ 2 := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le (by norm_num)] at hx
        rw [abs_of_nonpos (by linarith [hx.2]), max_eq_left (by linarith [hx.1])]
        ring
      have h2 : ∫ x in (1 / 2 : ℝ)..1, (max (1 - |2 * x - 1|) 0) ^ 2 =
          ∫ x in (1 / 2 : ℝ)..1, 4 * (1 - x) ^ 2 := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le (by norm_num)] at hx
        rw [abs_of_nonneg (by linarith [hx.1]), max_eq_left (by linarith [hx.2])]
        ring
      have hd1 : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2),
          HasDerivAt (fun y : ℝ ↦ 4 / 3 * y ^ 3) (4 * x ^ 2) x := fun x _ ↦
        ((hasDerivAt_pow 3 x).const_mul (4 / 3 : ℝ)).congr_deriv (by ring)
      have hd2 : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1,
          HasDerivAt (fun y : ℝ ↦ -(4 / 3 : ℝ) * (1 - y) ^ 3) (4 * (1 - x) ^ 2) x := fun x _ ↦
        ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 3).const_mul
          (-(4 / 3 : ℝ))).congr_deriv (by simp; ring)
      rw [h1, h2, intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
          ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 (1 / 2)),
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
          ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable
            (1 / 2) 1)]
      norm_num
    rw [hcongr, intervalIntegral.integral_comp_div
      (fun y : ℝ ↦ (max (1 - |2 * y - 1|) 0) ^ 2) (by norm_num : (10 : ℝ) ≠ 0)]
    norm_num [h_sq01]
  have h_sq_10_t : ∫ x in (10 : ℝ)..t, wideTwoTentDensity x ^ 2 = 4 * (t - 10) ^ 3 / 3 := by
    have hcongr : ∫ x in (10 : ℝ)..t, wideTwoTentDensity x ^ 2 =
        ∫ x in (10 : ℝ)..t, 4 * (x - 10) ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le ht10.le] at hx
      rw [wideTwoTent_on_lobe2 ⟨hx.1, hx.2.trans ht.2.le⟩]
      ring
    have hd : ∀ x ∈ Set.uIcc (10 : ℝ) t,
        HasDerivAt (fun y : ℝ ↦ 4 / 3 * (y - 10) ^ 3) (4 * (x - 10) ^ 2) x := fun x _ ↦
      ((((hasDerivAt_id x).sub_const 10).pow 3).const_mul (4 / 3 : ℝ)).congr_deriv (by simp; ring)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable
        10 t)]
    ring
  refine ⟨by rw [hcdf_eq]; positivity, hcdf_eq, ?_⟩
  have hcont_sq : Continuous fun x : ℝ ↦ wideTwoTentDensity x ^ 2 :=
    continuous_wideTwoTentDensity.pow 2
  rw [pastExtropy_eq_intervalIntegral_of_eq_withDensity wideTwoTentMeasure_def
      continuous_wideTwoTentDensity.aemeasurable (ae_of_all _ wideTwoTentDensity_nonneg) h0
      (by linarith),
    hcdf_eq, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_sq.intervalIntegrable 0 10) (hcont_sq.intervalIntegrable 10 t),
    h_sq_0_10, h_sq_10_t]

private lemma exponentialPDFReal_one_of_pos {x : ℝ} (hx : 0 < x) :
    exponentialPDFReal 1 x = Real.exp (-x) := by
  rw [exponentialPDFReal, gammaPDFReal, ite_eq_left hx.le, rpow_one, Gamma_one, div_one,
    sub_self, rpow_zero, mul_one, one_mul, one_mul]

private lemma expMeasure_one_sq_integrable :
    Integrable (fun x ↦ exponentialPDFReal 1 x ^ 2) volume := by
  have hfun : (fun x ↦ exponentialPDFReal 1 x ^ 2) =
      Set.indicator (Set.Ici 0) (fun x ↦ Real.exp (-(2 : ℝ) * x)) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem hx, exponentialPDFReal, gammaPDFReal, ite_eq_left hx, rpow_one,
        Gamma_one, div_one, sub_self, rpow_zero, mul_one, one_mul, one_mul, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    · rw [Set.indicator_of_notMem hx, exponentialPDFReal, gammaPDFReal, ite_eq_right hx,
        zero_pow two_ne_zero]
  rw [hfun, integrable_indicator_iff measurableSet_Ici,
    integrableOn_congr_set_ae Ioi_ae_eq_Ici.symm]
  exact integrableOn_exp_mul_Ioi (by norm_num : -(2 : ℝ) < 0) 0

private lemma weibullPDFReal_one_one_of_pos {x : ℝ} (hx : 0 < x) :
    TauCeti.Probability.weibullPDFReal 1 1 x = Real.exp (-x) := by
  rw [TauCeti.Probability.weibullPDFReal_of_pos one_pos one_pos hx]
  simp

private lemma weibull_one_one_ae_eq_exp :
    TauCeti.Probability.weibullPDFReal 1 1 =ᵐ[volume] exponentialPDFReal 1 := by
  filter_upwards [volume.ae_ne 0] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [TauCeti.Probability.weibullPDFReal_of_nonpos hlt.le, exponentialPDFReal, gammaPDFReal,
      ite_eq_right (not_le.mpr hlt)]
  · rw [weibullPDFReal_one_one_of_pos hgt, exponentialPDFReal_one_of_pos hgt]

/-- **Joint non-vacuity for Theorems 2.1 (increasing), 2.2, and 2.3:** `expMeasure 1` jointly
satisfies every hypothesis of `isIncreasingPastExtropyOn_iff_le_neg_quarter_reversedHazardRate`,
`pastExtropy_eq_intervalIntegral_reversedHazardRate`,
`pastExtropy_eq_of_reversedHazardRate_ae_eq_Ioi`, and
`isIncreasingPastExtropyOn_Ioi_zero_of_antitoneOn_comp_quantile` on `Set.Ioi 0`. -/
theorem nonvacuity_expMeasure_theorems :
    let μ := expMeasure (1 : ℝ)
    let f := exponentialPDFReal (1 : ℝ)
    (IsIncreasingPastExtropyOn μ (Set.Ioi 0) ↔
      ∀ t ∈ Set.Ioi (0 : ℝ), pastExtropy μ t ≤ -(1 / 4 : ℝ) * reversedHazardRate μ f t) ∧
    (pastExtropy μ 2 =
      Real.exp (-2 * ∫ s in (1 : ℝ)..2, reversedHazardRate μ f s) *
        (pastExtropy μ 1 -
          ∫ s in (1 : ℝ)..2, (1 / 2 : ℝ) * reversedHazardRate μ f s ^ 2 *
            Real.exp (2 * ∫ y in (1 : ℝ)..s, reversedHazardRate μ f y))) ∧
    IsIncreasingPastExtropyOn μ (Set.Ioi 0) := by
  let μ := expMeasure (1 : ℝ)
  let f := exponentialPDFReal (1 : ℝ)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
  have hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x) := rfl
  have hfm : AEMeasurable f := (measurable_exponentialPDFReal 1).aemeasurable
  have hnn : 0 ≤ᵐ[volume] f := ae_of_all _ (exponentialPDFReal_nonneg one_pos)
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < cdf μ t := fun t ht ↦ by
    dsimp [μ]
    rw [cdf_expMeasure_eq one_pos t, ite_eq_left ht.out.le, one_mul]
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht.out)]
  have hcont : ∀ t ∈ Set.Ioi (0 : ℝ), ContinuousAt f t := fun t ht ↦ by
    have hev : (fun x : ℝ ↦ Real.exp (-x)) =ᶠ[𝓝 t] f := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
      exact (exponentialPDFReal_one_of_pos hx).symm
    exact ((Real.continuous_exp.comp continuous_neg).continuousAt).congr hev
  have hanti : AntitoneOn (fun u ↦ f (μ.quantile u)) (Set.Ioo 0 1) := by
    intro u₁ hu₁ u₂ hu₂ h12
    have hq_val : ∀ u ∈ Set.Ioo (0 : ℝ) 1, f (μ.quantile u) = 1 - u := fun u hu ↦ by
      have hq : μ.quantile u = -Real.log (1 - u) := by
        dsimp [μ]
        rw [TauCeti.Probability.quantile_expMeasure one_pos hu, div_one]
      have hpos : 0 < -Real.log (1 - u) :=
        neg_pos.mpr (Real.log_neg (by linarith [hu.2]) (by linarith [hu.1]))
      dsimp [f]
      rw [hq, exponentialPDFReal_one_of_pos hpos, neg_neg, Real.exp_log (by linarith [hu.2])]
    dsimp only
    rw [hq_val u₁ hu₁, hq_val u₂ hu₂]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · exact isIncreasingPastExtropyOn_iff_le_neg_quarter_reversedHazardRate hμ hfm hnn
      expMeasure_one_sq_integrable (convex_Ioi 0) ⟨1, by norm_num, 2, by norm_num, by norm_num⟩
      hF hcont
  · exact pastExtropy_eq_intervalIntegral_reversedHazardRate hμ hfm hnn
      expMeasure_one_sq_integrable (hF 1 (by norm_num)) (by norm_num)
  · exact isIncreasingPastExtropyOn_Ioi_zero_of_antitoneOn_comp_quantile hμ hfm hnn
      expMeasure_one_sq_integrable hF hanti

/-- **Joint non-vacuity for Theorem 2.1 (decreasing branch with positivity guard):**
`wideTwoTentMeasure` jointly satisfies all hypotheses of
`isDecreasingPastExtropyOn_iff_neg_quarter_reversedHazardRate_le` on `D = Set.Ioo (10 + 1 / 10)
(10 + 1 / 2)` (`0 < cdf`, `0 < f`, continuous density), is strictly decreasing in past extropy on
`D`, and satisfies `-(1 / 4) * τ(t) ≤ J({}_t X)` on `D`. -/
theorem nonvacuity_wideTwoTentMeasure_decreasing :
    let D := Set.Ioo (10 + 1 / 10 : ℝ) (10 + 1 / 2)
    (IsDecreasingPastExtropyOn wideTwoTentMeasure D ↔
      ∀ t ∈ D, -(1 / 4 : ℝ) * reversedHazardRate wideTwoTentMeasure wideTwoTentDensity t ≤
        pastExtropy wideTwoTentMeasure t) ∧
    IsDecreasingPastExtropyOn wideTwoTentMeasure D ∧
    pastExtropy wideTwoTentMeasure (10 + 2 / 5) <
      pastExtropy wideTwoTentMeasure (10 + 1 / 5) := by
  let D := Set.Ioo (10 + 1 / 10 : ℝ) (10 + 1 / 2)
  obtain ⟨hprob, h0⟩ := isProbabilityMeasure_wideTwoTentMeasure
  have hsq : Integrable (fun x ↦ wideTwoTentDensity x ^ 2) volume := by
    refine (integrableOn_iff_integrable_of_support_subset (s := Set.Icc (0 : ℝ) 11) fun x hx ↦
      ?_).mp (continuous_wideTwoTentDensity.pow 2).integrableOn_Icc
    by_contra hnot
    have h1 : x / 10 ∉ Set.Icc (0 : ℝ) 1 := by
      intro h; exact hnot ⟨by linarith [h.1], by linarith [h.2]⟩
    have h2 : x - 10 ∉ Set.Icc (0 : ℝ) 1 := by
      intro h; exact hnot ⟨by linarith [h.1], by linarith [h.2]⟩
    exact hx (by
      dsimp only
      rw [wideTwoTentDensity_def, wideTwoTent_lobe1_eq, wideTwoTent_lobe2_eq,
        tent_eq_zero_of_notMem h1, tent_eq_zero_of_notMem h2]
      norm_num)
  have hF : ∀ t ∈ D, 0 < cdf wideTwoTentMeasure t := fun t ht ↦
    (wideTwoTent_cdf_and_pastExtropy ht).1
  have hcont : ∀ t ∈ D, ContinuousAt wideTwoTentDensity t := fun t _ ↦
    continuous_wideTwoTentDensity.continuousAt
  have hf_pos : ∀ t ∈ D, 0 < wideTwoTentDensity t := fun t ht ↦ by
    rw [wideTwoTent_on_lobe2 ⟨by linarith [ht.1], ht.2.le⟩]
    linarith [ht.1]
  have hiff := isDecreasingPastExtropyOn_iff_neg_quarter_reversedHazardRate_le
    wideTwoTentMeasure_def continuous_wideTwoTentDensity.aemeasurable
    (ae_of_all _ wideTwoTentDensity_nonneg) hsq (convex_Ioo _ _)
    ⟨10 + 1 / 5, ⟨by norm_num, by norm_num⟩, 10 + 2 / 5, ⟨by norm_num, by norm_num⟩, by norm_num⟩
    hF hcont hf_pos
  have hineq : ∀ t ∈ D,
      -(1 / 4 : ℝ) * reversedHazardRate wideTwoTentMeasure wideTwoTentDensity t ≤
        pastExtropy wideTwoTentMeasure t := by
    intro t ht
    obtain ⟨_, hcdf_eq, hJ_eq⟩ := wideTwoTent_cdf_and_pastExtropy ht
    rw [hJ_eq, reversedHazardRate_def, hcdf_eq,
      wideTwoTent_on_lobe2 ⟨by linarith [ht.1], ht.2.le⟩]
    let u := t - 10
    have hu1 : 1 / 10 < u := by dsimp [u]; linarith [ht.1]
    have hu2 : u < 1 / 2 := by dsimp [u]; linarith [ht.2]
    have hden_pos : 0 < 1 / 2 + u ^ 2 := by positivity
    have hpoly : 1 ≤ 15 * u - 10 * u ^ 3 := by
      have hmul : 10 * u * (3 / 2 - u ^ 2) ≥ 10 * (1 / 10) * (3 / 2 - (1 / 2) ^ 2) := by
        have hu_sq : u ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith
        nlinarith
      linarith
    have hnum_le : 1 / 30 + 4 * u ^ 3 / 3 ≤ u * (1 / 2 + u ^ 2) := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum_le (show 0 ≤ 2 * (1 / 2 + u ^ 2) ^ 2 by positivity)
    have hL : (-(1 / 4 : ℝ) * (2 * u / (1 / 2 + u ^ 2))) =
        -(u * (1 / 2 + u ^ 2) / (2 * (1 / 2 + u ^ 2) ^ 2)) := by
      field_simp
      ring
    have hR : -(1 / (2 * (1 / 2 + u ^ 2) ^ 2)) * (1 / 30 + 4 * u ^ 3 / 3) =
        -((1 / 30 + 4 * u ^ 3 / 3) / (2 * (1 / 2 + u ^ 2) ^ 2)) := by
      ring
    change -(1 / 4 : ℝ) * (2 * u / (1 / 2 + u ^ 2)) ≤
      -(1 / (2 * (1 / 2 + u ^ 2) ^ 2)) * (1 / 30 + 4 * u ^ 3 / 3)
    rw [hL, hR]
    linarith
  have hdec : IsDecreasingPastExtropyOn wideTwoTentMeasure D := hiff.mpr hineq
  have hmem1 : (10 + 1 / 5 : ℝ) ∈ D := ⟨by norm_num, by norm_num⟩
  have hmem2 : (10 + 2 / 5 : ℝ) ∈ D := ⟨by norm_num, by norm_num⟩
  have hstrict : pastExtropy wideTwoTentMeasure (10 + 2 / 5) <
      pastExtropy wideTwoTentMeasure (10 + 1 / 5) := by
    rw [(wideTwoTent_cdf_and_pastExtropy hmem1).2.2,
      (wideTwoTent_cdf_and_pastExtropy hmem2).2.2]
    norm_num
  exact ⟨hiff, hdec, hstrict⟩

/-- **Joint non-vacuity for Section 3 theorems and characterizations:** `(weibullMeasure 1 1,
expMeasure 1)` jointly inhabits `eq_of_forall_extropy_maxOrderStatMeasure_eq_of_nonneg` and
`eq_iff_forall_pastExtropy_maxOrderStatMeasure_eq_of_nonneg`, yielding `weibullMeasure 1 1 =
expMeasure 1` without prior measure identification; `(uniformMeasure 0 1, uniformMeasure 1 2)`
jointly inhabits `eq_map_add_const_of_forall_extropy_maxOrderStatMeasure_eq` with explicit nonzero
shift `C = 1`; and `weibullMeasure 2 1` jointly satisfies
`pastExtropy_maxOrderStatMeasure_eq_intervalIntegral`,
`antitoneOn_pastExtropy_maxOrderStatMeasure_of_Icc_zero`, and
`neg_reversedHazardRate_div_two_le_pastExtropy_of_Icc_zero` with strictly negative past extropy. -/
theorem nonvacuity_orderStats_characterizations :
    TauCeti.Probability.weibullMeasure 1 1 = expMeasure (1 : ℝ) ∧
    (TauCeti.Probability.weibullMeasure 1 1 = expMeasure (1 : ℝ) ↔
      ∀ t : ℝ, 0 ≤ t → ∀ n : ℕ, 1 ≤ n →
        pastExtropy (maxOrderStatMeasure n (TauCeti.Probability.weibullMeasure 1 1)) t =
          pastExtropy (maxOrderStatMeasure n (expMeasure (1 : ℝ))) t) ∧
    ((∃ C : ℝ, TauCeti.Probability.uniformMeasure 1 2 =
        (TauCeti.Probability.uniformMeasure 0 1).map (· + C)) ∧
      TauCeti.Probability.uniformMeasure 1 2 =
        (TauCeti.Probability.uniformMeasure 0 1).map (· + 1)) ∧
    (pastExtropy (maxOrderStatMeasure 2 (TauCeti.Probability.weibullMeasure 2 1)) (1 / 2) =
      -((2 : ℝ) ^ 2 / (2 * cdf (TauCeti.Probability.weibullMeasure 2 1) (1 / 2) ^ (2 * 2))) *
        ∫ x in (0 : ℝ)..(1 / 2),
          TauCeti.Probability.weibullPDFReal 2 1 x ^ 2 *
            cdf (TauCeti.Probability.weibullMeasure 2 1) x ^ (2 * 2 - 2)) ∧
    pastExtropy (maxOrderStatMeasure 2 (TauCeti.Probability.weibullMeasure 2 1)) (1 / 2) < 0 ∧
    AntitoneOn (fun n : ℕ ↦
      pastExtropy (maxOrderStatMeasure n (TauCeti.Probability.weibullMeasure 2 1)) (1 / 2))
      (Set.Ici 1) ∧
    -(reversedHazardRate (TauCeti.Probability.weibullMeasure 2 1)
        (TauCeti.Probability.weibullPDFReal 2 1) (1 / 2) / 2) ≤
      pastExtropy (TauCeti.Probability.weibullMeasure 2 1) (1 / 2) := by
  let μ := expMeasure (1 : ℝ)
  let f := exponentialPDFReal (1 : ℝ)
  let w₁ := TauCeti.Probability.weibullMeasure 1 1
  let fw := TauCeti.Probability.weibullPDFReal 1 1
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure w₁ :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure one_pos one_pos
  have hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x) := rfl
  have hw : w₁ = volume.withDensity fun x ↦ ENNReal.ofReal (fw x) := by
    rw [show w₁ = TauCeti.Probability.weibullMeasure 1 1 from rfl,
      TauCeti.Probability.weibullMeasure_def]
    congr 1; funext x
    exact TauCeti.Probability.weibullPDF_eq_ofReal 1 1 x
  have hfm : AEMeasurable f := (measurable_exponentialPDFReal 1).aemeasurable
  have hfwm : AEMeasurable fw := (TauCeti.Probability.measurable_weibullPDFReal 1 1).aemeasurable
  have hnn : 0 ≤ᵐ[volume] f := ae_of_all _ (exponentialPDFReal_nonneg one_pos)
  have hfwnn : 0 ≤ᵐ[volume] fw := ae_of_all _ (TauCeti.Probability.weibullPDFReal_nonneg 1 1)
  have hμ0 : μ (Set.Iio 0) = 0 := by
    have hsub : Set.Iio (0 : ℝ) ⊆ (Set.Ioi 0)ᶜ := fun _ hx ↦ not_lt.mpr hx.le
    exact measure_mono_null hsub (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1))
  have hw0 : w₁ (Set.Iio 0) = 0 :=
    measure_mono_null Set.Iio_subset_Iic_self (TauCeti.Probability.weibullMeasure_Iic_zero 1 1)
  have hsq_fw : Integrable (fun x ↦ fw x ^ 2) volume :=
    expMeasure_one_sq_integrable.congr
      (weibull_one_one_ae_eq_exp.symm.mono fun _ hx ↦ by dsimp only [fw]; rw [hx])
  have hμ_I : ∀ᵐ x ∂μ, x ∈ Set.Ioi (0 : ℝ) := TauCeti.Probability.ae_pos_expMeasure 1
  have hw_I : ∀ᵐ x ∂w₁, x ∈ Set.Ioi (0 : ℝ) := by
    rw [ae_iff, show {a | a ∉ Set.Ioi (0 : ℝ)} = Set.Iic 0 from Set.compl_Ioi]
    exact TauCeti.Probability.weibullMeasure_Iic_zero 1 1
  have hf_cont : ContinuousOn f (Set.Ioi 0) :=
    ((Real.continuous_exp.comp continuous_neg).continuousOn).congr
      fun _ hx ↦ exponentialPDFReal_one_of_pos hx
  have hfw_cont : ContinuousOn fw (Set.Ioi 0) :=
    ((Real.continuous_exp.comp continuous_neg).continuousOn).congr
      fun _ hx ↦ weibullPDFReal_one_one_of_pos hx
  have hf_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < f x := fun _ hx ↦ by
    dsimp only [f]; rw [exponentialPDFReal_one_of_pos hx]; exact Real.exp_pos _
  have hfw_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < fw x := fun _ hx ↦ by
    dsimp only [fw]; rw [weibullPDFReal_one_one_of_pos hx]; exact Real.exp_pos _
  have hcdf_eq : ∀ x : ℝ, cdf w₁ x = cdf μ x := fun x ↦ by
    dsimp [w₁, μ]
    rw [TauCeti.Probability.cdf_weibullMeasure_eq one_pos one_pos x, cdf_expMeasure_eq one_pos x]
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · rw [ite_eq_left hlt.le, ite_eq_right (not_le.mpr hlt)]
    · rw [ite_eq_left le_rfl, ite_eq_left le_rfl]
      norm_num
    · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left hgt.le, div_one, Real.rpow_one, one_mul]
  have heq_extropy : w₁ = μ := by
    refine eq_of_forall_extropy_maxOrderStatMeasure_eq_of_nonneg
      hw hfwm hfwnn hsq_fw isOpen_Ioi ordConnected_Ioi hw_I hfw_cont hfw_pos hw0
      hμ hfm hnn expMeasure_one_sq_integrable isOpen_Ioi ordConnected_Ioi hμ_I hf_cont hf_pos hμ0
      rfl fun n hn ↦ ?_
    rw [extropy_maxOrderStatMeasure_eq_integral hn hw hfwm hfwnn,
      extropy_maxOrderStatMeasure_eq_integral hn hμ hfm hnn]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [weibull_one_one_ae_eq_exp] with x hx
    dsimp only [fw, f] at hx ⊢
    rw [hx, hcdf_eq x]
  have hiff := eq_iff_forall_pastExtropy_maxOrderStatMeasure_eq_of_nonneg
    hw hfwm hfwnn hw0 (fun _ _ ↦ hsq_fw.integrableOn)
    isOpen_Ioi ordConnected_Ioi hw_I hfw_cont hfw_pos
    hμ hfm hnn hμ0 (fun _ _ ↦ expMeasure_one_sq_integrable.integrableOn)
    isOpen_Ioi ordConnected_Ioi hμ_I hf_cont hf_pos
  have hex_shift : ∃ C : ℝ, TauCeti.Probability.uniformMeasure 1 2 =
      (TauCeti.Probability.uniformMeasure 0 1).map (· + C) := by
    obtain ⟨_, hu₁, hp₁_m, hp₁_nn, hsq₁, hu₁_I, hp₁_cont, hp₁_pos⟩ :=
      uniformMeasure_Ioo_props zero_lt_one
    obtain ⟨_, hu₂, hp₂_m, hp₂_nn, hsq₂, hu₂_I, hp₂_cont, hp₂_pos⟩ :=
      uniformMeasure_Ioo_props one_lt_two
    have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
    have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 1 2) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure one_lt_two
    refine eq_map_add_const_of_forall_extropy_maxOrderStatMeasure_eq
      hu₁ hp₁_m hp₁_nn hsq₁ isOpen_Ioo ordConnected_Ioo hu₁_I hp₁_cont hp₁_pos
      hu₂ hp₂_m hp₂_nn hsq₂ isOpen_Ioo ordConnected_Ioo hu₂_I hp₂_cont hp₂_pos
      fun n hn ↦ ?_
    rw [extropy_maxOrderStatMeasure_uniformMeasure hn zero_lt_one,
      extropy_maxOrderStatMeasure_uniformMeasure hn one_lt_two]
    norm_num
  have hunif : TauCeti.Probability.uniformMeasure 1 2 =
      (TauCeti.Probability.uniformMeasure 0 1).map (· + 1) := by
    have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
    have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 1 2) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure one_lt_two
    have _ : IsProbabilityMeasure ((TauCeti.Probability.uniformMeasure 0 1).map (· + 1)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_add_const 1).aemeasurable).mpr inferInstance
    refine (Measure.cdf_eq_iff _ _).mp (StieltjesFunction.ext fun x ↦ ?_)
    have hpre : (fun y : ℝ ↦ y + 1) ⁻¹' Set.Iic x = Set.Iic (x - 1) := by
      ext y; simp only [Set.mem_preimage, Set.mem_Iic]; exact le_sub_iff_add_le.symm
    rw [cdf_eq_real (μ := (TauCeti.Probability.uniformMeasure 0 1).map (· + 1)) x,
      map_measureReal_apply (measurable_add_const 1) measurableSet_Iic,
      hpre, ← cdf_eq_real,
      TauCeti.Probability.cdf_uniformMeasure one_lt_two x,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one (x - 1)]
    split_ifs <;> linarith
  have hweibull :
      pastExtropy (maxOrderStatMeasure 2 (TauCeti.Probability.weibullMeasure 2 1)) (1 / 2) =
        -((2 : ℝ) ^ 2 / (2 * cdf (TauCeti.Probability.weibullMeasure 2 1) (1 / 2) ^ (2 * 2))) *
          ∫ x in (0 : ℝ)..(1 / 2),
            TauCeti.Probability.weibullPDFReal 2 1 x ^ 2 *
              cdf (TauCeti.Probability.weibullMeasure 2 1) x ^ (2 * 2 - 2) := by
    have _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure 2 1) :=
      TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by norm_num) one_pos
    have hw_eq : TauCeti.Probability.weibullMeasure 2 1 =
        volume.withDensity fun x ↦ ENNReal.ofReal (TauCeti.Probability.weibullPDFReal 2 1 x) := by
      rw [TauCeti.Probability.weibullMeasure_def]
      congr 1; funext x
      exact TauCeti.Probability.weibullPDF_eq_ofReal 2 1 x
    have hw0 : TauCeti.Probability.weibullMeasure 2 1 (Set.Iio 0) = 0 :=
      measure_mono_null Set.Iio_subset_Iic_self (TauCeti.Probability.weibullMeasure_Iic_zero 2 1)
    exact pastExtropy_maxOrderStatMeasure_eq_intervalIntegral (by omega) hw_eq
      (TauCeti.Probability.measurable_weibullPDFReal 2 1).aemeasurable
      (ae_of_all _ (TauCeti.Probability.weibullPDFReal_nonneg 2 1)) hw0 (by norm_num)
  have hweibull_neg :
      pastExtropy (maxOrderStatMeasure 2 (TauCeti.Probability.weibullMeasure 2 1)) (1 / 2) < 0 := by
    let μw := TauCeti.Probability.weibullMeasure 2 1
    have _ : IsProbabilityMeasure μw :=
      TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by norm_num) one_pos
    have hcw : ∀ {x : ℝ}, 0 < x → 0 < cdf μw x := fun {x} hx ↦ by
      have h := cdf_weibullMeasure_rate_eq (α := 2) (r := 1) (by norm_num) one_pos hx.le
      rw [Real.one_rpow, one_mul] at h
      have hx2 : 0 < x ^ (2 : ℝ) := Real.rpow_pos_of_pos hx 2
      linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx2)]
    have hc_int : ContinuousOn (fun x ↦
        TauCeti.Probability.weibullPDFReal 2 1 x ^ 2 * cdf μw x ^ (2 * 2 - 2))
        (Set.Icc 0 (1 / 2)) := by
      have hc1 : ContinuousOn (TauCeti.Probability.weibullPDFReal 2 1) (Set.Icc 0 (1 / 2)) := by
        have h0 := continuousOn_weibullPDFReal_Ici (α := 2) (r := 1) (by norm_num) one_pos
        rw [Real.one_rpow] at h0
        exact h0.mono fun _ hx ↦ hx.1
      have _ : NullSingletonClass μw := by
        dsimp only [μw]
        rw [TauCeti.Probability.weibullMeasure_def]
        infer_instance
      have hc2 : ContinuousOn (cdf μw) (Set.Icc 0 (1 / 2)) :=
        (Measure.continuous_cdf_of_noAtoms μw).continuousOn
      exact (hc1.pow 2).mul (hc2.pow (2 * 2 - 2))
    have hint_pos : 0 < ∫ x in (0 : ℝ)..(1 / 2),
        TauCeti.Probability.weibullPDFReal 2 1 x ^ 2 * cdf μw x ^ (2 * 2 - 2) := by
      refine intervalIntegral.integral_pos (by norm_num) hc_int (fun x hx ↦ ?_) ⟨1 / 2,
        ⟨by norm_num, le_rfl⟩, ?_⟩
      · exact mul_nonneg (sq_nonneg _) (pow_nonneg (cdf_nonneg μw x) _)
      · have hpdf : 0 < TauCeti.Probability.weibullPDFReal 2 1 (1 / 2) := by
          have h := weibullPDFReal_rate_eq (α := 2) (r := 1) (x := 1 / 2)
            (by norm_num) one_pos (by norm_num)
          rw [Real.one_rpow] at h
          rw [h]
          positivity
        exact mul_pos (sq_pos_of_pos hpdf) (pow_pos (hcw (by norm_num)) _)
    have hcdf_half_pos : 0 < cdf μw (1 / 2) := hcw (by norm_num)
    have hcoef_neg : -((2 : ℝ) ^ 2 / (2 * cdf μw (1 / 2) ^ (2 * 2))) < 0 :=
      neg_neg_of_pos (by positivity)
    rw [hweibull]
    exact mul_neg_of_neg_of_pos hcoef_neg hint_pos
  have hlt_mode : (1 / 2 : ℝ) < Real.sqrt 2 / 2 := by
    have hsq : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  exact ⟨heq_extropy, hiff, ⟨hex_shift, hunif⟩, hweibull, hweibull_neg,
    antitoneOn_pastExtropy_maxOrderStatMeasure_weibullMeasure_two_one,
    neg_reversedHazardRate_div_two_le_pastExtropy_weibull_two_one (by norm_num) hlt_mode⟩

end NonVacuity

end Papers.arxiv_2009_02056
