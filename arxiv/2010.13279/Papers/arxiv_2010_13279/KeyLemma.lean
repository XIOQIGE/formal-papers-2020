module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Gallo, G. Iacobelli, G. Ost, D.Y.
   Takahashi, "Self-Switching Markov Chains: Emerging dominance phenomena", arXiv:2010.13279,
   https://arxiv.org/abs/2010.13279, DOI: https://doi.org/10.1016/j.spa.2021.10.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2010_13279.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.UrysohnsLemma

/-!
# Bounded-Mean Exclusion and the Key Lemma for Emerging Dominance

This module formalizes the bounded-mean exclusion criterion (Section 2.2.1) and the general Key
Lemma (`\label{th:main}`) together with Remark 6 (`\label{rmk_conditionA_prime}`) of Gallo,
Iacobelli, Ost, and Takahashi, *Self-Switching Markov Chains: emerging dominance phenomena*
(`arXiv:2010.13279v2`, SPA 2022), under standard Lean axioms:

1. **Bounded Mean Switching Time Excludes Emerging Dominance (Section 2.2.1, lines 408–409)**:
   - `occupationMeasure_real_ge_div_of_bounds`, `not_isEmergingDominance_of_bounded_mean`.
2. **Key Lemma (`\label{th:main}`, lines 1253–1350) & Remark 6 (`\label{rmk_conditionA_prime}`)**:
   - `integral_diracMixtureMeasure`, `occupationIntegral`, `keyLemmaWeight`,
     `keyLemmaWeight_pos_and_sum_eq_one`, `tendsto_occupationProbMeasure_keyLemma`, `keyLemma`,
     `keyLemma_of_liminf_limsup`, `conditionA_of_sup_inf_ratio`.

## Main declarations

* `Papers.arxiv_2010_13279.not_isEmergingDominance_of_bounded_mean`
* `Papers.arxiv_2010_13279.occupationIntegral`, `Papers.arxiv_2010_13279.keyLemmaWeight`
* `Papers.arxiv_2010_13279.keyLemma`, `Papers.arxiv_2010_13279.keyLemma_of_liminf_limsup`
* `Papers.arxiv_2010_13279.conditionA_of_sup_inf_ratio`
-/

public section

namespace Papers.arxiv_2010_13279

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-- Integration of a bounded continuous function against `diracMixtureMeasure θStar w`. -/
theorem integral_diracMixtureMeasure {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [OpensMeasurableSpace Ξ] [MeasurableSingletonClass Ξ] {K : ℕ} (θStar : Fin K → Ξ)
    (w : Fin K → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (g : Ξ →ᵇ ℝ) :
    ∫ θ, g θ ∂(diracMixtureMeasure θStar w) = ∑ i : Fin K, w i * g (θStar i) := by
  rw [diracMixtureMeasure_def]
  have hint : ∀ i : Fin K, Integrable g (ENNReal.ofReal (w i) • Measure.dirac (θStar i)) :=
    fun i ↦ (g.integrable _).smul_measure ENNReal.ofReal_ne_top
  have hsum_int : ∀ s : Finset (Fin K),
      Integrable g (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (θStar i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hint a).add_measure ih
  have hsum : ∀ s : Finset (Fin K),
      ∫ θ, g θ ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (θStar i)) =
      ∑ i ∈ s, w i * g (θStar i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          integral_add_measure (hint a) (hsum_int s),
          ih, integral_smul_measure, integral_dirac]
        simp [ENNReal.toReal_ofReal (hw_nn a)]
  exact hsum Finset.univ

/-! ### Section 2.2.1: Bounded Mean Switching Time Excludes Emerging Dominance -/

section BoundedMean

/-- If `1 ≤ m θ ≤ L` everywhere on a probability space `(Ξ, μ)`, then the occupation measure
`P̂` satisfies `P̂(A) ≥ μ(A) / L` for every measurable set `A` (Section 2.2.1, line 408). -/
theorem occupationMeasure_real_ge_div_of_bounds {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] {m : Ξ → ℝ} (hm : AEMeasurable m μ)
    {L : ℝ} (hbnd : ∀ θ, 1 ≤ m θ ∧ m θ ≤ L) {A : Set Ξ} (hA : MeasurableSet A) :
    μ.real A / L ≤ (occupationMeasure μ m).real A := by
  have hne : Nonempty Ξ := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact IsProbabilityMeasure.ne_zero μ
      (Measure.measure_univ_eq_zero.mp (by rw [Set.univ_eq_empty_iff.mpr h, measure_empty]))
  obtain ⟨θ₀⟩ := hne
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one ((hbnd θ₀).1.trans (hbnd θ₀).2)
  have hint : Integrable m μ := Integrable.of_bound hm.aestronglyMeasurable L
    (Eventually.of_forall fun θ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hbnd θ).1)]
      exact (hbnd θ).2)
  have hnn : 0 ≤ᵐ[μ] m := Eventually.of_forall fun θ ↦ zero_le_one.trans (hbnd θ).1
  have hint_le : ∫ θ, m θ ∂μ ≤ L := by
    calc ∫ θ, m θ ∂μ ≤ ∫ _ : Ξ, L ∂μ :=
          integral_mono hint (integrable_const L) fun θ ↦ (hbnd θ).2
      _ = L := by simp
  have hint_pos : 0 < ∫ θ, m θ ∂μ := by
    have h1 : (1 : ℝ) ≤ ∫ θ, m θ ∂μ := by
      calc (1 : ℝ) = ∫ _ : Ξ, (1 : ℝ) ∂μ := by simp
        _ ≤ ∫ θ, m θ ∂μ := integral_mono (integrable_const 1) hint fun θ ↦ (hbnd θ).1
    linarith
  have hA_ge : μ.real A ≤ ∫ θ in A, m θ ∂μ := by
    calc μ.real A = ∫ _ in A, (1 : ℝ) ∂μ := by simp [Measure.real]
      _ ≤ ∫ θ in A, m θ ∂μ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ A))
            hint.integrableOn hA fun θ _ ↦ (hbnd θ).1
  rw [occupationMeasure_real_apply hint hnn hint_pos hA]
  exact div_le_div₀ (setIntegral_nonneg hA fun θ _ ↦ zero_le_one.trans (hbnd θ).1)
    hA_ge hint_pos hint_le

/-- If `m_N(θ)` remains uniformly bounded in `[1, L]` as `N → ∞`, then there is no emerging
dominance at any finite subset `{θ*_1, …, θ*_K}` (Section 2.2.1, line 408). -/
theorem not_isEmergingDominance_of_bounded_mean {Ξ : Type*} [MetricSpace Ξ]
    [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (m : ℕ → Ξ → ℝ) (L : ℝ)
    (hbnd : ∀ᶠ N in atTop, AEMeasurable (m N) μ ∧ ∀ θ, 1 ≤ m N θ ∧ m N θ ≤ L)
    {K : ℕ} (θStar : Fin K → Ξ) (w : Fin K → ℝ) :
    ¬ IsEmergingDominance μ m θStar w := by
  rw [isEmergingDominance_iff]
  rintro ⟨_, hsub, hw_pos, hw_sum, _, hlim⟩
  obtain ⟨θ₀, hθ₀_supp, hθ₀_notMem⟩ := Set.exists_of_ssubset hsub
  have hclosed_range : IsClosed (Set.range θStar) := (Set.finite_range θStar).isClosed
  have hdisj : Disjoint ({θ₀} : Set Ξ) (Set.range θStar) :=
    Set.disjoint_singleton_left.mpr hθ₀_notMem
  obtain ⟨f, hf0, hf1, hfrange⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_singleton hclosed_range hdisj
  let g : Ξ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound (1 - f) 1 fun θ y ↦ by
    have hθ0 : 0 ≤ f θ := (hfrange θ).1
    have hθ1 : f θ ≤ 1 := (hfrange θ).2
    have hy0 : 0 ≤ f y := (hfrange y).1
    have hy1 : f y ≤ 1 := (hfrange y).2
    simp only [ContinuousMap.coe_sub, ContinuousMap.coe_one, Pi.sub_apply, Pi.one_apply,
      Real.dist_eq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hg_tendsto := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) g
  have hg_lim : ∫ θ, g θ ∂(diracMixtureProbMeasure θStar w (fun i ↦ (hw_pos i).le) hw_sum :
      Measure Ξ) = 0 := by
    rw [coe_diracMixtureProbMeasure, integral_diracMixtureMeasure θStar w (fun i ↦ (hw_pos i).le) g]
    apply Finset.sum_eq_zero
    intro i _
    have hfi : f (θStar i) = 1 := hf1 ⟨i, rfl⟩
    change w i * (1 - f (θStar i)) = 0
    rw [hfi, sub_self, mul_zero]
  rw [hg_lim] at hg_tendsto
  let U : Set Ξ := {θ | (1 / 2 : ℝ) < g θ}
  have hU_open : IsOpen U := isOpen_lt continuous_const g.continuous
  have hθ₀_U : θ₀ ∈ U := by
    have hf0' : f θ₀ = 0 := hf0 rfl
    change (1 / 2 : ℝ) < 1 - f θ₀
    rw [hf0']
    norm_num
  have hμU_pos : 0 < μ U :=
    (Measure.support_eq_forall_isOpen (μ := μ) ▸ hθ₀_supp) U hθ₀_U hU_open
  have hμU_real_pos : 0 < μ.real U := ENNReal.toReal_pos hμU_pos.ne' (measure_ne_top μ U)
  have hL_pos : 0 < L := by
    obtain ⟨_, _, h0⟩ := Filter.Eventually.exists hbnd
    linarith [(h0 θ₀).1, (h0 θ₀).2]
  have hev_lb : ∀ᶠ N in atTop,
      (1 / 2 : ℝ) * (μ.real U / L) ≤ ∫ θ, g θ ∂(occupationProbMeasure μ (m N) : Measure Ξ) := by
    filter_upwards [hbnd] with N hN
    have hint : Integrable (m N) μ := Integrable.of_bound hN.1.aestronglyMeasurable L
      (Eventually.of_forall fun θ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hN.2 θ).1)]
        exact (hN.2 θ).2)
    have hnn : 0 ≤ᵐ[μ] m N := Eventually.of_forall fun θ ↦ zero_le_one.trans (hN.2 θ).1
    have hpos : 0 < ∫ θ, m N θ ∂μ := by
      have h1 : (1 : ℝ) ≤ ∫ θ, m N θ ∂μ := by
        calc (1 : ℝ) = ∫ _ : Ξ, (1 : ℝ) ∂μ := by simp
          _ ≤ ∫ θ, m N θ ∂μ := integral_mono (integrable_const 1) hint fun θ ↦ (hN.2 θ).1
      linarith
    have : IsProbabilityMeasure (occupationMeasure μ (m N)) :=
      isProbabilityMeasure_occupationMeasure hint hnn hpos
    rw [coe_occupationProbMeasure_of_pos μ hint hnn hpos]
    have hg_nn : ∀ θ, 0 ≤ g θ := fun θ ↦ by
      change 0 ≤ 1 - f θ
      linarith [(hfrange θ).2]
    calc (1 / 2 : ℝ) * (μ.real U / L)
        ≤ (1 / 2 : ℝ) * (occupationMeasure μ (m N)).real U := by
          gcongr
          exact occupationMeasure_real_ge_div_of_bounds μ hN.1 hN.2 hU_open.measurableSet
      _ = ∫ _ in U, (1 / 2 : ℝ) ∂(occupationMeasure μ (m N)) := by
          simp [Measure.real, mul_comm]
      _ ≤ ∫ θ in U, g θ ∂(occupationMeasure μ (m N)) :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ U))
            (g.integrable _).integrableOn hU_open.measurableSet fun θ hθ ↦ le_of_lt hθ
      _ ≤ ∫ θ, g θ ∂(occupationMeasure μ (m N)) :=
          setIntegral_le_integral (g.integrable _) (Eventually.of_forall hg_nn)
  have hlim_ge := ge_of_tendsto hg_tendsto hev_lb
  linarith [div_pos hμU_real_pos hL_pos]

end BoundedMean

/-! ### Key Lemma (`\label{th:main}`) and Remark 6 (`\label{rmk_conditionA_prime}`) -/

section KeyLemmaSection

/-- Set integral `I_N[V] := ∫_V m(θ) μ(dθ)` (`\label{th:main}`, line 1249). -/
noncomputable def occupationIntegral {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) (m : Ξ → ℝ) (V : Set Ξ) : ℝ :=
  ∫ θ in V, m θ ∂μ

theorem occupationIntegral_def {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) (m : Ξ → ℝ) (V : Set Ξ) :
    occupationIntegral μ m V = ∫ θ in V, m θ ∂μ := by rfl

@[simp, grind =]
theorem occupationIntegral_apply {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) (m : Ξ → ℝ) (V : Set Ξ) :
    occupationIntegral μ m V = ∫ θ in V, m θ ∂μ := by rfl

/-- Key Lemma weight `w_i := (1 + ∑_{j ≠ i} c_{i,j})⁻¹` (`\label{th:main}`, line 1281). -/
noncomputable def keyLemmaWeight {K : ℕ} (c : Fin K → Fin K → ℝ) (i : Fin K) : ℝ :=
  (1 + ∑ j ∈ Finset.univ.erase i, c i j)⁻¹

theorem keyLemmaWeight_def {K : ℕ} (c : Fin K → Fin K → ℝ) (i : Fin K) :
    keyLemmaWeight c i = (1 + ∑ j ∈ Finset.univ.erase i, c i j)⁻¹ := by rfl

@[simp, grind =]
theorem keyLemmaWeight_apply {K : ℕ} (c : Fin K → Fin K → ℝ) (i : Fin K) :
    keyLemmaWeight c i = (1 + ∑ j ∈ Finset.univ.erase i, c i j)⁻¹ := by rfl

private lemma cocycle_of_conditionB {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    (μ : Measure Ξ) (m : ℕ → Ξ → ℝ) {K : ℕ} (θStar : Fin K → Ξ)
    (hm_ball_pos : ∀ δ > 0, ∀ i : Fin K,
      ∀ᶠ N in atTop, 0 < occupationIntegral μ (m N) (Metric.ball (θStar i) δ))
    (c : Fin K → Fin K → ℝ) (hc_pos : ∀ i j, i ≠ j → 0 < c i j)
    (hB : ∀ i j, i ≠ j → ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ N in atTop,
      |occupationIntegral μ (m N) (Metric.ball (θStar j) δ) /
        occupationIntegral μ (m N) (Metric.ball (θStar i) δ) - c i j| ≤ ε) :
    (∀ i j, i ≠ j → c i j * c j i = 1) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → c i j * c j k = c i k) := by
  have hmem_gt : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
  refine ⟨fun i j hij ↦ ?_, fun i j k hij hjk hik ↦ ?_⟩
  · refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [Real.dist_eq]
    have hε' : 0 < min (ε / (2 * (c i j + c j i + 1))) 1 := by
      have := hc_pos i j hij; have := hc_pos j i hij.symm; positivity
    set η := min (ε / (2 * (c i j + c j i + 1))) 1
    obtain ⟨δ, hδ_pos, hN1, hN2⟩ :=
      Filter.Eventually.exists
        (Filter.Eventually.and hmem_gt
          (Filter.Eventually.and (hB i j hij η hε') (hB j i hij.symm η hε')))
    obtain ⟨N, h1, h2, hpi, hpj⟩ :=
      Filter.Eventually.exists
        (Filter.Eventually.and hN1
          (Filter.Eventually.and hN2
            (Filter.Eventually.and (hm_ball_pos δ hδ_pos i) (hm_ball_pos δ hδ_pos j))))
    set r1 := occupationIntegral μ (m N) (Metric.ball (θStar j) δ) /
      occupationIntegral μ (m N) (Metric.ball (θStar i) δ)
    set r2 := occupationIntegral μ (m N) (Metric.ball (θStar i) δ) /
      occupationIntegral μ (m N) (Metric.ball (θStar j) δ)
    have hr12 : r1 * r2 = 1 := by
      dsimp only [r1, r2]
      exact (div_mul_div_cancel₀ hpi.ne').trans (div_self hpj.ne')
    have hr2_le : |r2| ≤ c j i + 1 := by
      have := abs_sub_abs_le_abs_sub r2 (c j i)
      rw [abs_of_pos (hc_pos j i hij.symm)] at this
      linarith [min_le_right (ε / (2 * (c i j + c j i + 1))) 1]
    have hdiff : c i j * c j i - 1 = (c i j - r1) * r2 + c i j * (c j i - r2) := by
      rw [← hr12]; ring
    have hcij_nn : 0 ≤ c i j := (hc_pos i j hij).le
    have hden1_pos : 0 < c i j + c j i + 1 := by
      have := hc_pos i j hij; have := hc_pos j i hij.symm; linarith
    calc |c i j * c j i - 1|
        ≤ |(c i j - r1) * r2| + |c i j * (c j i - r2)| := by rw [hdiff]; exact abs_add_le _ _
      _ = |r1 - c i j| * |r2| + c i j * |r2 - c j i| := by
          rw [abs_mul, abs_mul, abs_sub_comm (c i j), abs_sub_comm (c j i),
            abs_of_pos (hc_pos i j hij)]
      _ ≤ η * (c j i + 1) + c i j * η := by gcongr
      _ = η * (c i j + c j i + 1) := by ring
      _ ≤ (ε / (2 * (c i j + c j i + 1))) * (c i j + c j i + 1) := by
          have := hden1_pos.le; gcongr; exact min_le_left _ _
      _ = ε / 2 := by field_simp
      _ ≤ ε := by linarith
  · refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [Real.dist_eq]
    have hε' : 0 < min (ε / (2 * (c i j + c j k + 2))) 1 := by
      have := hc_pos i j hij; have := hc_pos j k hjk; positivity
    set η := min (ε / (2 * (c i j + c j k + 2))) 1
    obtain ⟨δ, hδ_pos, hN1, hN2, hN3⟩ :=
      Filter.Eventually.exists
        (Filter.Eventually.and hmem_gt
          (Filter.Eventually.and (hB i j hij η hε')
            (Filter.Eventually.and (hB j k hjk η hε') (hB i k hik η hε'))))
    obtain ⟨N, h1, h2, h3, hpj⟩ :=
      Filter.Eventually.exists
        (Filter.Eventually.and hN1
          (Filter.Eventually.and hN2 (Filter.Eventually.and hN3 (hm_ball_pos δ hδ_pos j))))
    set r1 := occupationIntegral μ (m N) (Metric.ball (θStar j) δ) /
      occupationIntegral μ (m N) (Metric.ball (θStar i) δ)
    set r2 := occupationIntegral μ (m N) (Metric.ball (θStar k) δ) /
      occupationIntegral μ (m N) (Metric.ball (θStar j) δ)
    set r3 := occupationIntegral μ (m N) (Metric.ball (θStar k) δ) /
      occupationIntegral μ (m N) (Metric.ball (θStar i) δ)
    have hr12 : r1 * r2 = r3 := by
      rw [mul_comm r1 r2]
      dsimp only [r1, r2, r3]
      exact div_mul_div_cancel₀ hpj.ne'
    have hr2_le : |r2| ≤ c j k + 1 := by
      have := abs_sub_abs_le_abs_sub r2 (c j k)
      rw [abs_of_pos (hc_pos j k hjk)] at this
      linarith [min_le_right (ε / (2 * (c i j + c j k + 2))) 1]
    have hdiff : c i j * c j k - c i k =
        (c i j - r1) * r2 + c i j * (c j k - r2) + (r3 - c i k) := by
      rw [← hr12]; ring
    have hcij_nn : 0 ≤ c i j := (hc_pos i j hij).le
    have hden2_pos : 0 < c i j + c j k + 2 := by
      have := hc_pos i j hij; have := hc_pos j k hjk; linarith
    calc |c i j * c j k - c i k|
        ≤ |(c i j - r1) * r2 + c i j * (c j k - r2)| + |r3 - c i k| := by
          rw [hdiff]; exact abs_add_le _ _
      _ ≤ |r1 - c i j| * |r2| + c i j * |r2 - c j k| + |r3 - c i k| := by
          have := abs_add_le ((c i j - r1) * r2) (c i j * (c j k - r2))
          rw [abs_mul, abs_mul, abs_sub_comm (c i j), abs_sub_comm (c j k),
            abs_of_pos (hc_pos i j hij)] at this
          linarith
      _ ≤ η * (c j k + 1) + c i j * η + η := by gcongr
      _ = η * (c i j + c j k + 2) := by ring
      _ ≤ (ε / (2 * (c i j + c j k + 2))) * (c i j + c j k + 2) := by
          have := hden2_pos.le; gcongr; exact min_le_left _ _
      _ = ε / 2 := by field_simp
      _ ≤ ε := by linarith

/-- Under Condition (B) of Key Lemma, the weights `keyLemmaWeight c i` are strictly positive and
sum to `1`. -/
theorem keyLemmaWeight_pos_and_sum_eq_one {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    (μ : Measure Ξ) (m : ℕ → Ξ → ℝ) {K : ℕ} [NeZero K] (θStar : Fin K → Ξ)
    (hm_ball_pos : ∀ δ > 0, ∀ i : Fin K,
      ∀ᶠ N in atTop, 0 < occupationIntegral μ (m N) (Metric.ball (θStar i) δ))
    (c : Fin K → Fin K → ℝ) (hc_pos : ∀ i j, i ≠ j → 0 < c i j)
    (hB : ∀ i j, i ≠ j → ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ N in atTop,
      |occupationIntegral μ (m N) (Metric.ball (θStar j) δ) /
        occupationIntegral μ (m N) (Metric.ball (θStar i) δ) - c i j| ≤ ε) :
    (∀ i, 0 < keyLemmaWeight c i) ∧ ∑ i, keyLemmaWeight c i = 1 := by
  obtain ⟨hinv, hcoc⟩ := cocycle_of_conditionB μ m θStar hm_ball_pos c hc_pos hB
  let i₀ : Fin K := ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩
  let α : Fin K → ℝ := fun j ↦ if j = i₀ then 1 else c i₀ j
  have hα_pos : ∀ j, 0 < α j := fun j ↦ by
    dsimp only [α]
    split_ifs with h
    · exact zero_lt_one
    · exact hc_pos i₀ j (Ne.symm h)
  have hc_ratio : ∀ i j, i ≠ j → c i j = α j / α i := by
    intro i j hij
    dsimp only [α]
    by_cases hi : i = i₀
    · rw [hi] at hij ⊢; simp [hij.symm]
    · by_cases hj : j = i₀
      · rw [hj]
        simp only [hi, ↓reduceIte]
        have h1 := hinv i₀ i (Ne.symm hi)
        have hpos := hc_pos i₀ i (Ne.symm hi)
        field_simp at h1 ⊢
        linarith
      · simp only [hi, hj, ↓reduceIte]
        have h1 := hcoc i₀ i j (Ne.symm hi) hij (Ne.symm hj)
        have hpos := hc_pos i₀ i (Ne.symm hi)
        field_simp at h1 ⊢
        linarith
  have hS_pos : 0 < ∑ j : Fin K, α j :=
    Finset.sum_pos (fun j _ ↦ hα_pos j) Finset.univ_nonempty
  have hw_eq : ∀ i, keyLemmaWeight c i = α i / ∑ j : Fin K, α j := by
    intro i
    rw [keyLemmaWeight_apply]
    have hsum : 1 + ∑ j ∈ Finset.univ.erase i, c i j = (∑ j : Fin K, α j) / α i := by
      have h1 : ∑ j ∈ Finset.univ.erase i, c i j =
          (∑ j ∈ Finset.univ.erase i, α j) / α i := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j hj ↦ hc_ratio i j (Finset.ne_of_mem_erase hj).symm
      rw [h1, ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ i), add_div,
        div_self (hα_pos i).ne']
    rw [hsum, inv_div]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [hw_eq i]; exact div_pos (hα_pos i) hS_pos
  · simp_rw [hw_eq]; rw [← Finset.sum_div, div_self hS_pos.ne']

/-- Weak convergence conclusion of **Key Lemma (`\label{th:main}`, lines 1253–1350)**:
under Conditions (A) and (B), the occupation probability measures `P̂_N` converge weakly to
`∑_{i=1}^K w_i δ_{θ*_i}` with `w_i = keyLemmaWeight c i`. -/
theorem tendsto_occupationProbMeasure_keyLemma {Ξ : Type*} [MetricSpace Ξ] [CompactSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (m : ℕ → Ξ → ℝ) {K : ℕ} [NeZero K] (θStar : Fin K → Ξ)
    (hinj : Function.Injective θStar)
    (hm_well : ∀ᶠ N in atTop, Integrable (m N) μ ∧ (0 ≤ᵐ[μ] m N))
    (hm_ball_pos : ∀ δ > 0, ∀ i : Fin K,
      ∀ᶠ N in atTop, 0 < occupationIntegral μ (m N) (Metric.ball (θStar i) δ))
    (hA : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ i : Fin K,
      Tendsto (fun N ↦ occupationIntegral μ (m N) (⋃ j, Metric.ball (θStar j) δ)ᶜ /
        occupationIntegral μ (m N) (Metric.ball (θStar i) δ)) atTop (𝓝 0))
    (c : Fin K → Fin K → ℝ) (hc_pos : ∀ i j, i ≠ j → 0 < c i j)
    (hB : ∀ i j, i ≠ j → ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ N in atTop,
      |occupationIntegral μ (m N) (Metric.ball (θStar j) δ) /
        occupationIntegral μ (m N) (Metric.ball (θStar i) δ) - c i j| ≤ ε) :
    have hw := keyLemmaWeight_pos_and_sum_eq_one μ m θStar hm_ball_pos c hc_pos hB
    Tendsto (fun N ↦ occupationProbMeasure μ (m N)) atTop
      (𝓝 (diracMixtureProbMeasure θStar (keyLemmaWeight c)
        (fun i ↦ (hw.1 i).le) hw.2)) := by
  intro hw
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  rw [Metric.tendsto_atTop]
  intro η hη
  rw [coe_diracMixtureProbMeasure,
    integral_diracMixtureMeasure θStar (keyLemmaWeight c) (fun i ↦ (hw.1 i).le) g]
  let M : ℝ := ‖g‖ + 1
  have hM_pos : 0 < M := by have := norm_nonneg g; dsimp only [M]; linarith
  have hg_bnd : ∀ θ, |g θ| ≤ M := fun θ ↦ by
    have := g.norm_coe_le_norm θ
    rw [Real.norm_eq_abs] at this
    dsimp only [M]
    linarith
  have hcont_balls : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ i : Fin K, ∀ θ ∈ Metric.ball (θStar i) δ, |g θ - g (θStar i)| ≤ η / 3 := by
    refine eventually_all.mpr fun i ↦ ?_
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
      Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := θStar i)) (η / 3) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with δ hδ θ hθ
    have hdist : dist (g θ) (g (θStar i)) < η / 3 := hδ₀ (lt_trans hθ hδ.2)
    rw [Real.dist_eq] at hdist
    exact hdist.le
  have hdisj_balls : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Pairwise fun i j ↦ Disjoint (Metric.ball (θStar i) δ) (Metric.ball (θStar j) δ) := by
    have hall : ∀ p : Fin K × Fin K, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        p.1 ≠ p.2 → Disjoint (Metric.ball (θStar p.1) δ) (Metric.ball (θStar p.2) δ) := by
      intro p
      by_cases hp : p.1 ≠ p.2
      · have hd_pos : 0 < dist (θStar p.1) (θStar p.2) / 2 :=
          half_pos (dist_pos.mpr (hinj.ne hp))
        filter_upwards [Ioo_mem_nhdsGT hd_pos] with δ hδ _
        exact Metric.ball_disjoint_ball (by linarith [hδ.2])
      · exact Eventually.of_forall fun _ h ↦ absurd h hp
    filter_upwards [eventually_all.mpr hall] with δ hδ i j hij
    exact hδ (i, j) hij
  have hB_all : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j : Fin K, i ≠ j → ∀ᶠ N in atTop,
      |occupationIntegral μ (m N) (Metric.ball (θStar j) δ) /
        occupationIntegral μ (m N) (Metric.ball (θStar i) δ) - c i j| ≤
        min (η / (4 * (K : ℝ) * M) * (1 + ∑ l ∈ Finset.univ.erase i, c i l) ^ 2 /
          (2 * (K : ℝ))) ((1 + ∑ l ∈ Finset.univ.erase i, c i l) / (2 * (K : ℝ))) := by
    have hall : ∀ p : Fin K × Fin K, ∀ᶠ δ in 𝓝[>] (0 : ℝ), p.1 ≠ p.2 → ∀ᶠ N in atTop,
        |occupationIntegral μ (m N) (Metric.ball (θStar p.2) δ) /
          occupationIntegral μ (m N) (Metric.ball (θStar p.1) δ) - c p.1 p.2| ≤
          min (η / (4 * (K : ℝ) * M) * (1 + ∑ l ∈ Finset.univ.erase p.1, c p.1 l) ^ 2 /
            (2 * (K : ℝ))) ((1 + ∑ l ∈ Finset.univ.erase p.1, c p.1 l) / (2 * (K : ℝ))) := by
      intro p
      by_cases hp : p.1 ≠ p.2
      · have hD_pos : 0 < 1 + ∑ l ∈ Finset.univ.erase p.1, c p.1 l := by
          have := hw.1 p.1; rw [keyLemmaWeight_apply, inv_pos] at this; exact this
        have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
        let τ := min (η / (4 * (K : ℝ) * M) * (1 + ∑ l ∈ Finset.univ.erase p.1, c p.1 l) ^ 2 /
          (2 * (K : ℝ))) ((1 + ∑ l ∈ Finset.univ.erase p.1, c p.1 l) / (2 * (K : ℝ)))
        filter_upwards [hB p.1 p.2 hp τ (by dsimp only [τ]; positivity)] with δ hδ _
        exact hδ
      · exact Eventually.of_forall fun _ h ↦ absurd h hp
    filter_upwards [eventually_all.mpr hall] with δ hδ i j hij
    exact hδ (i, j) hij
  have hmem_gt : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨δ, hδ_pos, hcont_δ, hdisj_δ, ⟨i₀, hA_δ⟩, hB_δ⟩ :=
    Filter.Eventually.exists
      (Filter.Eventually.and hmem_gt
        (Filter.Eventually.and hcont_balls
          (Filter.Eventually.and hdisj_balls (Filter.Eventually.and hA hB_all))))
  let B : Fin K → Set Ξ := fun i ↦ Metric.ball (θStar i) δ
  let U : Set Ξ := ⋃ i, B i
  let F : Set Ξ := Uᶜ
  have hB_meas : ∀ i, MeasurableSet (B i) := fun _ ↦ Metric.isOpen_ball.measurableSet
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hB_meas
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
  have hA_ev : ∀ᶠ N in atTop,
      occupationIntegral μ (m N) F / occupationIntegral μ (m N) (B i₀) ≤
        η / (3 * (M + ∑ i : Fin K, |g (θStar i)| + 1)) := by
    have hpos_r : 0 < η / (3 * (M + ∑ i : Fin K, |g (θStar i)| + 1)) := by
      have : 0 ≤ ∑ i : Fin K, |g (θStar i)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      positivity
    rw [Metric.tendsto_atTop] at hA_δ
    obtain ⟨N₁, hN₁⟩ := hA_δ _ hpos_r
    refine eventually_atTop.mpr ⟨N₁, fun N hN ↦ ?_⟩
    have hN' := hN₁ N hN
    rw [Real.dist_eq, sub_zero] at hN'
    exact (le_abs_self _).trans hN'.le
  have hB_ev : ∀ᶠ N in atTop, ∀ i j : Fin K, i ≠ j →
      |occupationIntegral μ (m N) (B j) / occupationIntegral μ (m N) (B i) - c i j| ≤
        min (η / (4 * (K : ℝ) * M) * (1 + ∑ l ∈ Finset.univ.erase i, c i l) ^ 2 /
          (2 * (K : ℝ))) ((1 + ∑ l ∈ Finset.univ.erase i, c i l) / (2 * (K : ℝ))) :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      if hij : i ≠ j then (hB_δ i j hij).mono fun _ h _ ↦ h
      else Eventually.of_forall fun _ h ↦ absurd h hij
  have hall_pos_ev : ∀ᶠ N in atTop, ∀ i : Fin K, 0 < occupationIntegral μ (m N) (B i) :=
    eventually_all.mpr fun i ↦ hm_ball_pos δ hδ_pos i
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (Filter.Eventually.and hm_well
      (Filter.Eventually.and hall_pos_ev (Filter.Eventually.and hA_ev hB_ev)))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨⟨hint, hnn⟩, hpos_i, hA_N, hB_N⟩ := hN₀ N hN
  have hsum_pos : 0 < ∑ i : Fin K, occupationIntegral μ (m N) (B i) :=
    Finset.sum_pos (fun i _ ↦ hpos_i i) Finset.univ_nonempty
  have hF_nn : 0 ≤ occupationIntegral μ (m N) F :=
    integral_nonneg_of_ae (ae_restrict_of_ae hnn)
  have hU_eq : occupationIntegral μ (m N) U =
      ∑ i : Fin K, occupationIntegral μ (m N) (B i) := by
    simp only [occupationIntegral_apply, U]
    have huniv : (⋃ i : Fin K, B i) = ⋃ i ∈ (Finset.univ : Finset (Fin K)), B i := by
      ext x; simp
    rw [huniv]
    exact integral_biUnion_finset Finset.univ (fun i _ ↦ hB_meas i)
      (fun i _ j _ hij ↦ hdisj_δ hij) (fun _ _ ↦ hint.integrableOn)
  have htot_eq : ∫ θ, m N θ ∂μ =
      (∑ i : Fin K, occupationIntegral μ (m N) (B i)) + occupationIntegral μ (m N) F := by
    rw [← hU_eq, occupationIntegral_apply, occupationIntegral_apply,
      ← integral_add_compl hU_meas hint]
  have htot_pos : 0 < ∫ θ, m N θ ∂μ := by linarith
  have : IsProbabilityMeasure (occupationMeasure μ (m N)) :=
    isProbabilityMeasure_occupationMeasure hint hnn htot_pos
  rw [coe_occupationProbMeasure_of_pos μ hint hnn htot_pos, Real.dist_eq]
  have hg_int_eq : ∫ θ, g θ ∂(occupationMeasure μ (m N)) =
      (∫ θ, g θ * m N θ ∂μ) / (∫ θ, m N θ ∂μ) := by
    rw [occupationMeasure_def, integral_smul_measure,
      integral_withDensity_eq_integral_toReal_smul₀ (f := fun θ ↦ ENNReal.ofReal (m N θ))
        (ENNReal.measurable_ofReal.comp_aemeasurable hint.aemeasurable)
        (by filter_upwards [hnn] with θ _; simp)]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal htot_pos.le, smul_eq_mul, inv_mul_eq_div]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hnn] with θ hθ
    rw [ENNReal.toReal_ofReal hθ, mul_comm]
  rw [hg_int_eq]
  have hgm_int : Integrable (fun θ ↦ g θ * m N θ) μ := by
    simpa [mul_comm] using hint.bdd_mul g.continuous.aestronglyMeasurable
      (Eventually.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hg_bnd θ)
  have hgU_eq : ∫ θ in U, g θ * m N θ ∂μ =
      ∑ i : Fin K, ∫ θ in B i, g θ * m N θ ∂μ := by
    simp only [U]
    have huniv : (⋃ i : Fin K, B i) = ⋃ i ∈ (Finset.univ : Finset (Fin K)), B i := by
      ext x; simp
    rw [huniv]
    exact integral_biUnion_finset Finset.univ (fun i _ ↦ hB_meas i)
      (fun i _ j _ hij ↦ hdisj_δ hij) (fun _ _ ↦ hgm_int.integrableOn)
  have hgm_split : ∫ θ, g θ * m N θ ∂μ =
      (∑ i : Fin K, ∫ θ in B i, g θ * m N θ ∂μ) + ∫ θ in F, g θ * m N θ ∂μ := by
    rw [← hgU_eq, ← integral_add_compl hU_meas hgm_int]
  let S_B := ∑ i : Fin K, occupationIntegral μ (m N) (B i)
  let Z := ∫ θ, m N θ ∂μ
  have hZ_ge_SB : S_B ≤ Z := by dsimp only [S_B, Z]; linarith
  have hZ_ge_i₀ : occupationIntegral μ (m N) (B i₀) ≤ Z := by
    have hle : occupationIntegral μ (m N) (B i₀) ≤ S_B :=
      Finset.single_le_sum (fun i _ ↦ (hpos_i i).le) (Finset.mem_univ i₀)
    linarith
  have hpiece1 : |((∑ i : Fin K, ∫ θ in B i, g θ * m N θ ∂μ) -
      ∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) / Z| ≤ η / 3 := by
    rw [abs_div, abs_of_pos htot_pos, div_le_iff₀ htot_pos, ← Finset.sum_sub_distrib]
    calc |∑ i : Fin K, ((∫ θ in B i, g θ * m N θ ∂μ) -
            g (θStar i) * occupationIntegral μ (m N) (B i))|
        ≤ ∑ i : Fin K, |(∫ θ in B i, g θ * m N θ ∂μ) -
            g (θStar i) * occupationIntegral μ (m N) (B i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin K, (η / 3) * occupationIntegral μ (m N) (B i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsub_eq : (∫ θ in B i, g θ * m N θ ∂μ) -
              g (θStar i) * occupationIntegral μ (m N) (B i) =
              ∫ θ in B i, (g θ - g (θStar i)) * m N θ ∂μ := by
            rw [occupationIntegral_apply, ← integral_const_mul,
              ← integral_sub hgm_int.integrableOn (hint.integrableOn.const_mul _)]
            refine setIntegral_congr_fun (hB_meas i) fun θ _ ↦ ?_
            ring
          rw [hsub_eq]
          calc |∫ θ in B i, (g θ - g (θStar i)) * m N θ ∂μ|
              ≤ ∫ θ in B i, |(g θ - g (θStar i)) * m N θ| ∂μ :=
                abs_integral_le_integral_abs
            _ ≤ ∫ θ in B i, (η / 3) * m N θ ∂μ := by
                refine setIntegral_mono_ae_restrict
                  ((hgm_int.sub (hint.const_mul (g (θStar i)))).norm.integrableOn.congr_fun
                    (fun θ _ ↦ by simp [sub_mul]) (hB_meas i))
                  (hint.const_mul (η / 3)).integrableOn ?_
                filter_upwards [ae_restrict_mem (hB_meas i), ae_restrict_of_ae hnn] with θ hθ hθ_nn
                rw [abs_mul, abs_of_nonneg hθ_nn]
                exact mul_le_mul_of_nonneg_right (hcont_δ i θ hθ) hθ_nn
            _ = (η / 3) * occupationIntegral μ (m N) (B i) := by
                rw [integral_const_mul, occupationIntegral_apply]
      _ = (η / 3) * S_B := by rw [← Finset.mul_sum]
      _ ≤ (η / 3) * Z := by gcongr
  have hF_ratio : occupationIntegral μ (m N) F / Z ≤
      η / (3 * (M + ∑ i : Fin K, |g (θStar i)| + 1)) := by
    calc occupationIntegral μ (m N) F / Z
        ≤ occupationIntegral μ (m N) F / occupationIntegral μ (m N) (B i₀) :=
          div_le_div_of_nonneg_left hF_nn (hpos_i i₀) hZ_ge_i₀
      _ ≤ η / (3 * (M + ∑ i : Fin K, |g (θStar i)| + 1)) := hA_N
  have hpiece2 : |(∫ θ in F, g θ * m N θ ∂μ) / Z +
      (∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) * (1 / Z - 1 / S_B)| ≤
      η / 3 := by
    have h1 : |(∫ θ in F, g θ * m N θ ∂μ) / Z| ≤ M * (occupationIntegral μ (m N) F / Z) := by
      rw [abs_div, abs_of_pos htot_pos, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ htot_pos.le
      calc |∫ θ in F, g θ * m N θ ∂μ|
          ≤ ∫ θ in F, |g θ * m N θ| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ θ in F, M * m N θ ∂μ := by
            refine setIntegral_mono_ae_restrict hgm_int.norm.integrableOn
              (hint.const_mul M).integrableOn ?_
            filter_upwards [ae_restrict_of_ae hnn] with θ hθ_nn
            rw [abs_mul, abs_of_nonneg hθ_nn]
            exact mul_le_mul_of_nonneg_right (hg_bnd θ) hθ_nn
        _ = M * occupationIntegral μ (m N) F := by
            rw [integral_const_mul, occupationIntegral_apply]
    have h2 : |(∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) *
        (1 / Z - 1 / S_B)| ≤ (∑ i : Fin K, |g (θStar i)|) * (occupationIntegral μ (m N) F / Z) := by
      have hdiff_inv : 1 / S_B - 1 / Z = occupationIntegral μ (m N) F / (S_B * Z) := by
        rw [div_sub_div _ _ hsum_pos.ne' htot_pos.ne', one_mul, mul_one]
        congr 1
        linarith [htot_eq]
      have hdiff_abs : |1 / Z - 1 / S_B| = occupationIntegral μ (m N) F / (S_B * Z) := by
        rw [abs_sub_comm, hdiff_inv]
        exact abs_of_nonneg (div_nonneg hF_nn (mul_nonneg hsum_pos.le htot_pos.le))
      rw [abs_mul, hdiff_abs]
      have hsum_le : |∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)| ≤
          (∑ i : Fin K, |g (θStar i)|) * S_B := by
        calc |∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)|
            ≤ ∑ i : Fin K, |g (θStar i) * occupationIntegral μ (m N) (B i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin K, |g (θStar i)| * S_B := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, abs_of_pos (hpos_i i)]
              gcongr
              exact Finset.single_le_sum (fun j _ ↦ (hpos_i j).le) (Finset.mem_univ i)
          _ = (∑ i : Fin K, |g (θStar i)|) * S_B := by rw [← Finset.sum_mul]
      calc |∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)| *
              (occupationIntegral μ (m N) F / (S_B * Z))
          ≤ ((∑ i : Fin K, |g (θStar i)|) * S_B) *
              (occupationIntegral μ (m N) F / (S_B * Z)) := by gcongr
        _ = (∑ i : Fin K, |g (θStar i)|) * (occupationIntegral μ (m N) F / Z) := by
            rw [mul_assoc, ← mul_div_assoc, mul_div_mul_left _ _ hsum_pos.ne']
    calc |(∫ θ in F, g θ * m N θ ∂μ) / Z +
            (∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) * (1 / Z - 1 / S_B)|
        ≤ |(∫ θ in F, g θ * m N θ ∂μ) / Z| +
            |(∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) * (1 / Z - 1 / S_B)| :=
          abs_add_le _ _
      _ ≤ (M + ∑ i : Fin K, |g (θStar i)| + 1) * (occupationIntegral μ (m N) F / Z) := by
          have : 0 ≤ occupationIntegral μ (m N) F / Z := div_nonneg hF_nn htot_pos.le
          linarith
      _ ≤ (M + ∑ i : Fin K, |g (θStar i)| + 1) *
            (η / (3 * (M + ∑ i : Fin K, |g (θStar i)| + 1))) := by gcongr
      _ = η / 3 := by
          have : 0 < M + ∑ i : Fin K, |g (θStar i)| + 1 := by
            have : 0 ≤ ∑ i : Fin K, |g (θStar i)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            linarith
          field_simp
  have hpiece3 : |(∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) * (1 / S_B) -
      ∑ i : Fin K, keyLemmaWeight c i * g (θStar i)| ≤ η / 4 := by
    have hrew : (∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) * (1 / S_B) -
        ∑ i : Fin K, keyLemmaWeight c i * g (θStar i) =
        ∑ i : Fin K,
          (occupationIntegral μ (m N) (B i) / S_B - keyLemmaWeight c i) * g (θStar i) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hrew]
    calc |∑ i : Fin K, (occupationIntegral μ (m N) (B i) / S_B - keyLemmaWeight c i) * g (θStar i)|
        ≤ ∑ i : Fin K, |(occupationIntegral μ (m N) (B i) / S_B - keyLemmaWeight c i) *
            g (θStar i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin K, (η / (4 * (K : ℝ) * M)) * M := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul ?_ (hg_bnd (θStar i)) (abs_nonneg _) (by positivity)
          let D := 1 + ∑ l ∈ Finset.univ.erase i, c i l
          let D_N := 1 + ∑ l ∈ Finset.univ.erase i,
            occupationIntegral μ (m N) (B l) / occupationIntegral μ (m N) (B i)
          have hD_pos : 0 < D := by
            have := hw.1 i; rw [keyLemmaWeight_apply, inv_pos] at this; exact this
          have hDN_eq : occupationIntegral μ (m N) (B i) / S_B = D_N⁻¹ := by
            have hSB_i : S_B = occupationIntegral μ (m N) (B i) * D_N := by
              dsimp only [S_B, D_N]
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), mul_add, mul_one,
                Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [mul_div_cancel₀ _ (hpos_i i).ne']
            rw [hSB_i, div_mul_eq_div_div, div_self (hpos_i i).ne', one_div]
          have hDN_diff : |D_N - D| ≤ min (η / (4 * (K : ℝ) * M) * D ^ 2 / 2) (D / 2) := by
            dsimp only [D_N, D]
            rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
            calc |∑ l ∈ Finset.univ.erase i, (occupationIntegral μ (m N) (B l) /
                    occupationIntegral μ (m N) (B i) - c i l)|
                ≤ ∑ l ∈ Finset.univ.erase i, |occupationIntegral μ (m N) (B l) /
                    occupationIntegral μ (m N) (B i) - c i l| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _ ∈ Finset.univ.erase i,
                    min (η / (4 * (K : ℝ) * M) * (1 + ∑ l ∈ Finset.univ.erase i, c i l) ^ 2 /
                      (2 * (K : ℝ)))
                      ((1 + ∑ l ∈ Finset.univ.erase i, c i l) / (2 * (K : ℝ))) :=
                  Finset.sum_le_sum fun l hl ↦ hB_N i l (Finset.ne_of_mem_erase hl).symm
              _ ≤ (K : ℝ) *
                    min (η / (4 * (K : ℝ) * M) * (1 + ∑ l ∈ Finset.univ.erase i, c i l) ^ 2 /
                      (2 * (K : ℝ)))
                      ((1 + ∑ l ∈ Finset.univ.erase i, c i l) / (2 * (K : ℝ))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  gcongr
                  exact Nat.cast_le.mpr (by simp)
              _ = min (η / (4 * (K : ℝ) * M) * D ^ 2 / 2) (D / 2) := by
                  rw [mul_min_of_nonneg _ _ hK_pos.le]
                  dsimp only [D]
                  congr 1 <;> field_simp
          have hDN_ge : D / 2 ≤ D_N := by
            have := abs_sub_le_iff.mp (hDN_diff.trans (min_le_right _ _))
            linarith
          have hDN_pos : 0 < D_N := by linarith
          rw [hDN_eq, keyLemmaWeight_apply, inv_sub_inv hDN_pos.ne' hD_pos.ne', abs_div,
            abs_of_pos (mul_pos hDN_pos hD_pos), abs_sub_comm]
          calc |D_N - D| / (D_N * D)
              ≤ (η / (4 * (K : ℝ) * M) * D ^ 2 / 2) / ((D / 2) * D) := by
                gcongr
                exact hDN_diff.trans (min_le_left _ _)
            _ = η / (4 * (K : ℝ) * M) := by field_simp
      _ = η / 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have htotal_decomp : (∫ θ, g θ * m N θ ∂μ) / Z -
      ∑ i : Fin K, keyLemmaWeight c i * g (θStar i) =
      ((∑ i : Fin K, ∫ θ in B i, g θ * m N θ ∂μ) -
        ∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) / Z +
      ((∫ θ in F, g θ * m N θ ∂μ) / Z +
        (∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) * (1 / Z - 1 / S_B)) +
      ((∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) * (1 / S_B) -
        ∑ i : Fin K, keyLemmaWeight c i * g (θStar i)) := by
    have : ∫ θ, g θ * m N θ ∂μ =
        (∑ i : Fin K, ∫ θ in B i, g θ * m N θ ∂μ) + ∫ θ in F, g θ * m N θ ∂μ := hgm_split
    rw [this]
    ring
  rw [htotal_decomp]
  calc |((∑ i : Fin K, ∫ θ in B i, g θ * m N θ ∂μ) -
          ∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) / Z +
        ((∫ θ in F, g θ * m N θ ∂μ) / Z +
          (∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) * (1 / Z - 1 / S_B)) +
        ((∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) * (1 / S_B) -
          ∑ i : Fin K, keyLemmaWeight c i * g (θStar i))|
      ≤ |((∑ i : Fin K, ∫ θ in B i, g θ * m N θ ∂μ) -
          ∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) / Z +
        ((∫ θ in F, g θ * m N θ ∂μ) / Z +
          (∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) * (1 / Z - 1 / S_B))| +
        |(∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) * (1 / S_B) -
          ∑ i : Fin K, keyLemmaWeight c i * g (θStar i)| := abs_add_le _ _
    _ ≤ |((∑ i : Fin K, ∫ θ in B i, g θ * m N θ ∂μ) -
          ∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) / Z| +
        |(∫ θ in F, g θ * m N θ ∂μ) / Z +
          (∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) * (1 / Z - 1 / S_B)| +
        |(∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) * (1 / S_B) -
          ∑ i : Fin K, keyLemmaWeight c i * g (θStar i)| := by
        linarith [abs_add_le
          (((∑ i : Fin K, ∫ θ in B i, g θ * m N θ ∂μ) -
            ∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) / Z)
          ((∫ θ in F, g θ * m N θ ∂μ) / Z +
            (∑ i : Fin K, g (θStar i) * occupationIntegral μ (m N) (B i)) * (1 / Z - 1 / S_B))]
    _ ≤ η / 3 + η / 3 + η / 4 := add_le_add (add_le_add hpiece1 hpiece2) hpiece3
    _ < η := by linarith

/-- **Key Lemma (`\label{th:main}`, lines 1253–1283)**: if `{θ*_1, …, θ*_K} ⊂neq supp(μ)` satisfies
Conditions (A) and (B), then there is emerging dominance at `{θ*_1, …, θ*_K}` with weights
`w_i = keyLemmaWeight c i`. -/
theorem keyLemma {Ξ : Type*} [MetricSpace Ξ] [CompactSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (m : ℕ → Ξ → ℝ) {K : ℕ} [NeZero K] (θStar : Fin K → Ξ)
    (hinj : Function.Injective θStar) (hsub : Set.range θStar ⊂ Measure.support μ)
    (hm_well : ∀ᶠ N in atTop, Integrable (m N) μ ∧ (0 ≤ᵐ[μ] m N))
    (hm_ball_pos : ∀ δ > 0, ∀ i : Fin K,
      ∀ᶠ N in atTop, 0 < occupationIntegral μ (m N) (Metric.ball (θStar i) δ))
    (hA : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ i : Fin K,
      Tendsto (fun N ↦ occupationIntegral μ (m N) (⋃ j, Metric.ball (θStar j) δ)ᶜ /
        occupationIntegral μ (m N) (Metric.ball (θStar i) δ)) atTop (𝓝 0))
    (c : Fin K → Fin K → ℝ) (hc_pos : ∀ i j, i ≠ j → 0 < c i j)
    (hB : ∀ i j, i ≠ j → ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ N in atTop,
      |occupationIntegral μ (m N) (Metric.ball (θStar j) δ) /
        occupationIntegral μ (m N) (Metric.ball (θStar i) δ) - c i j| ≤ ε) :
    IsEmergingDominance μ m θStar (keyLemmaWeight c) := by
  obtain ⟨hw_pos, hw_sum⟩ := keyLemmaWeight_pos_and_sum_eq_one μ m θStar hm_ball_pos c hc_pos hB
  rw [isEmergingDominance_iff]
  refine ⟨hinj, hsub, hw_pos, hw_sum, ?_,
    tendsto_occupationProbMeasure_keyLemma μ m θStar hinj hm_well hm_ball_pos hA c hc_pos hB⟩
  let i₀ : Fin K := ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩
  filter_upwards [hm_well, hm_ball_pos 1 zero_lt_one i₀] with N hN hpos_i₀
  refine ⟨hN.1, hN.2, ?_⟩
  have hle : occupationIntegral μ (m N) (Metric.ball (θStar i₀) 1) ≤ ∫ θ, m N θ ∂μ :=
    setIntegral_le_integral hN.1 hN.2
  linarith

/-- Verbatim `liminf`/`limsup` sandwich formulation of **Key Lemma (`\label{th:main}`, lines
1269–1270)** in `EReal`, deducing `IsEmergingDominance` from `C_{1,i,j}(δ) ≤ liminf r_N(δ) ≤
limsup r_N(δ) ≤ C_{2,i,j}(δ)` with `C_{1,i,j}(δ), C_{2,i,j}(δ) → c_{i,j} > 0`. -/
theorem keyLemma_of_liminf_limsup {Ξ : Type*} [MetricSpace Ξ] [CompactSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (m : ℕ → Ξ → ℝ) {K : ℕ} [NeZero K] (θStar : Fin K → Ξ)
    (hinj : Function.Injective θStar) (hsub : Set.range θStar ⊂ Measure.support μ)
    (hm_well : ∀ᶠ N in atTop, Integrable (m N) μ ∧ (0 ≤ᵐ[μ] m N))
    (hm_ball_pos : ∀ δ > 0, ∀ i : Fin K,
      ∀ᶠ N in atTop, 0 < occupationIntegral μ (m N) (Metric.ball (θStar i) δ))
    (hA : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ i : Fin K,
      Tendsto (fun N ↦ occupationIntegral μ (m N) (⋃ j, Metric.ball (θStar j) δ)ᶜ /
        occupationIntegral μ (m N) (Metric.ball (θStar i) δ)) atTop (𝓝 0))
    (C₁ C₂ : Fin K → Fin K → ℝ → ℝ) (c : Fin K → Fin K → ℝ)
    (hc_pos : ∀ i j, i ≠ j → 0 < c i j)
    (hB_sandwich : ∀ i j, i ≠ j → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (C₁ i j δ : EReal) ≤ Filter.liminf (fun N ↦
        ((occupationIntegral μ (m N) (Metric.ball (θStar j) δ) /
          occupationIntegral μ (m N) (Metric.ball (θStar i) δ) : ℝ) : EReal)) atTop ∧
      Filter.limsup (fun N ↦
        ((occupationIntegral μ (m N) (Metric.ball (θStar j) δ) /
          occupationIntegral μ (m N) (Metric.ball (θStar i) δ) : ℝ) : EReal)) atTop ≤
        (C₂ i j δ : EReal))
    (hC₁ : ∀ i j, i ≠ j → Tendsto (C₁ i j) (𝓝[>] (0 : ℝ)) (𝓝 (c i j)))
    (hC₂ : ∀ i j, i ≠ j → Tendsto (C₂ i j) (𝓝[>] (0 : ℝ)) (𝓝 (c i j))) :
    IsEmergingDominance μ m θStar (keyLemmaWeight c) := by
  refine keyLemma μ m θStar hinj hsub hm_well hm_ball_pos hA c hc_pos fun i j hij ε hε ↦ ?_
  have h1 := Metric.tendsto_nhds.mp (hC₁ i j hij) ε hε
  have h2 := Metric.tendsto_nhds.mp (hC₂ i j hij) ε hε
  filter_upwards [hB_sandwich i j hij, h1, h2] with δ ⟨hlo, hhi⟩ h1δ h2δ
  rw [Real.dist_eq] at h1δ h2δ
  have hlt1 : ((c i j - ε : ℝ) : EReal) < Filter.liminf (fun N ↦
      ((occupationIntegral μ (m N) (Metric.ball (θStar j) δ) /
        occupationIntegral μ (m N) (Metric.ball (θStar i) δ) : ℝ) : EReal)) atTop := by
    refine lt_of_lt_of_le ?_ hlo
    exact EReal.coe_lt_coe_iff.mpr (by linarith [(abs_lt.mp h1δ).1])
  have hlt2 : Filter.limsup (fun N ↦
      ((occupationIntegral μ (m N) (Metric.ball (θStar j) δ) /
        occupationIntegral μ (m N) (Metric.ball (θStar i) δ) : ℝ) : EReal)) atTop <
      ((c i j + ε : ℝ) : EReal) := by
    refine lt_of_le_of_lt hhi ?_
    exact EReal.coe_lt_coe_iff.mpr (by linarith [(abs_lt.mp h2δ).2])
  filter_upwards [Filter.eventually_lt_of_lt_liminf hlt1,
    Filter.eventually_lt_of_limsup_lt hlt2] with N hN1 hN2
  rw [EReal.coe_lt_coe_iff] at hN1 hN2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Remark 6 (`\label{rmk_conditionA_prime}`, lines 1288–1297)**: uniform sup-to-inf ratio
convergence `sup_{(⋃_j B_{δ₁}(θ*_j))^c} m_N / inf_{B_{δ₂}(θ*_i)} m_N → 0` for `0 < δ₂ < δ₁`
implies Condition (A) of Key Lemma. -/
theorem conditionA_of_sup_inf_ratio {Ξ : Type*} [MetricSpace Ξ] [CompactSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (m : ℕ → Ξ → ℝ) {K : ℕ} (θStar : Fin K → Ξ)
    (hsupp : ∀ i, θStar i ∈ Measure.support μ)
    (hm_cont : ∀ᶠ N in atTop, Continuous (m N) ∧ ∀ θ, 0 < m N θ)
    (hA' : ∀ᶠ δ₁ in 𝓝[>] (0 : ℝ), ∃ δ₂ ∈ Ioo (0 : ℝ) δ₁, ∃ i : Fin K,
      Tendsto (fun N ↦ sSup (m N '' (⋃ j, Metric.ball (θStar j) δ₁)ᶜ) /
        sInf (m N '' Metric.ball (θStar i) δ₂)) atTop (𝓝 0)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ i : Fin K,
      Tendsto (fun N ↦ occupationIntegral μ (m N) (⋃ j, Metric.ball (θStar j) δ)ᶜ /
        occupationIntegral μ (m N) (Metric.ball (θStar i) δ)) atTop (𝓝 0) := by
  have hne : Nonempty Ξ := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact IsProbabilityMeasure.ne_zero μ
      (Measure.measure_univ_eq_zero.mp (by rw [Set.univ_eq_empty_iff.mpr h, measure_empty]))
  filter_upwards [hA'] with δ₁ ⟨δ₂, ⟨hδ₂_pos, hδ₂_lt⟩, i, hlim⟩
  refine ⟨i, ?_⟩
  have hB₂_open : IsOpen (Metric.ball (θStar i) δ₂) := Metric.isOpen_ball
  have hθᵢ_B₂ : θStar i ∈ Metric.ball (θStar i) δ₂ := Metric.mem_ball_self hδ₂_pos
  have hμB₂_pos : 0 < μ (Metric.ball (θStar i) δ₂) :=
    (Measure.support_eq_forall_isOpen (μ := μ) ▸ hsupp i) _ hθᵢ_B₂ hB₂_open
  have hμB₂_real_pos : 0 < μ.real (Metric.ball (θStar i) δ₂) :=
    ENNReal.toReal_pos hμB₂_pos.ne' (measure_ne_top μ _)
  let F₁ := (⋃ j, Metric.ball (θStar j) δ₁)ᶜ
  have hF₁_meas : MeasurableSet F₁ :=
    (MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet).compl
  have hdom : ∀ᶠ N in atTop,
      0 ≤ occupationIntegral μ (m N) F₁ / occupationIntegral μ (m N) (Metric.ball (θStar i) δ₁) ∧
      occupationIntegral μ (m N) F₁ / occupationIntegral μ (m N) (Metric.ball (θStar i) δ₁) ≤
        (sSup (m N '' F₁) / sInf (m N '' Metric.ball (θStar i) δ₂)) /
          μ.real (Metric.ball (θStar i) δ₂) := by
    filter_upwards [hm_cont] with N ⟨hcont, hpos⟩
    have hint : Integrable (m N) μ :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hnn : 0 ≤ᵐ[μ] m N := Eventually.of_forall fun θ ↦ (hpos θ).le
    have hB₂_ne : (m N '' Metric.ball (θStar i) δ₂).Nonempty :=
      ⟨m N (θStar i), Set.mem_image_of_mem (m N) hθᵢ_B₂⟩
    have hB₂_bdd : BddBelow (m N '' Metric.ball (θStar i) δ₂) :=
      ⟨0, by rintro _ ⟨θ, _, rfl⟩; exact (hpos θ).le⟩
    have hinf_pos : 0 < sInf (m N '' Metric.ball (θStar i) δ₂) := by
      obtain ⟨θ₁, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
      calc 0 < m N θ₁ := hpos θ₁
        _ ≤ sInf (m N '' Metric.ball (θStar i) δ₂) := by
            refine le_csInf hB₂_ne ?_
            rintro _ ⟨θ, _, rfl⟩
            exact hmin trivial
    have hIB₂ : sInf (m N '' Metric.ball (θStar i) δ₂) * μ.real (Metric.ball (θStar i) δ₂) ≤
        occupationIntegral μ (m N) (Metric.ball (θStar i) δ₂) := by
      calc sInf (m N '' Metric.ball (θStar i) δ₂) * μ.real (Metric.ball (θStar i) δ₂)
          = ∫ _ in Metric.ball (θStar i) δ₂, sInf (m N '' Metric.ball (θStar i) δ₂) ∂μ := by
            simp [Measure.real, mul_comm]
        _ ≤ occupationIntegral μ (m N) (Metric.ball (θStar i) δ₂) :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _)) hint.integrableOn
              hB₂_open.measurableSet fun θ hθ ↦ csInf_le hB₂_bdd ⟨θ, hθ, rfl⟩
    have hIB₁ : occupationIntegral μ (m N) (Metric.ball (θStar i) δ₂) ≤
        occupationIntegral μ (m N) (Metric.ball (θStar i) δ₁) :=
      setIntegral_mono_set hint.integrableOn (ae_restrict_of_ae hnn)
        (Eventually.of_forall (Metric.ball_subset_ball hδ₂_lt.le))
    have hIB₁_pos : 0 < occupationIntegral μ (m N) (Metric.ball (θStar i) δ₁) := by
      have := mul_pos hinf_pos hμB₂_real_pos
      linarith
    have hIF₁_nn : 0 ≤ occupationIntegral μ (m N) F₁ :=
      integral_nonneg_of_ae (ae_restrict_of_ae hnn)
    have hIF₁_le : occupationIntegral μ (m N) F₁ ≤ sSup (m N '' F₁) := by
      by_cases hF₁_ne : F₁.Nonempty
      · have hF₁_bdd : BddAbove (m N '' F₁) := by
          obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hcont.continuousOn
          exact ⟨M, by rintro _ ⟨θ, _, rfl⟩; exact hM ⟨θ, trivial, rfl⟩⟩
        have hsup_nn : 0 ≤ sSup (m N '' F₁) := by
          obtain ⟨θ₀, hθ₀⟩ := hF₁_ne
          exact le_trans (hpos θ₀).le (le_csSup hF₁_bdd ⟨θ₀, hθ₀, rfl⟩)
        have hμF₁_le : μ.real F₁ ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ prob_le_one)
        calc occupationIntegral μ (m N) F₁
            ≤ ∫ _ in F₁, sSup (m N '' F₁) ∂μ :=
              setIntegral_mono_on hint.integrableOn (integrableOn_const (hs := measure_ne_top μ _))
                hF₁_meas fun θ hθ ↦ le_csSup hF₁_bdd ⟨θ, hθ, rfl⟩
          _ = sSup (m N '' F₁) * μ.real F₁ := by simp [Measure.real, mul_comm]
          _ ≤ sSup (m N '' F₁) * 1 := by gcongr
          _ = sSup (m N '' F₁) := mul_one _
      · rw [Set.not_nonempty_iff_eq_empty] at hF₁_ne
        simp [F₁, hF₁_ne]
    refine ⟨div_nonneg hIF₁_nn hIB₁_pos.le, ?_⟩
    calc occupationIntegral μ (m N) F₁ / occupationIntegral μ (m N) (Metric.ball (θStar i) δ₁)
        ≤ sSup (m N '' F₁) /
            (sInf (m N '' Metric.ball (θStar i) δ₂) * μ.real (Metric.ball (θStar i) δ₂)) :=
          div_le_div₀ (by linarith) hIF₁_le (mul_pos hinf_pos hμB₂_real_pos) (by linarith)
      _ = (sSup (m N '' F₁) / sInf (m N '' Metric.ball (θStar i) δ₂)) /
            μ.real (Metric.ball (θStar i) δ₂) := by rw [div_div]
  have hlim_div : Tendsto (fun N ↦
      (sSup (m N '' (⋃ j, Metric.ball (θStar j) δ₁)ᶜ) / sInf (m N '' Metric.ball (θStar i) δ₂)) /
        μ.real (Metric.ball (θStar i) δ₂)) atTop (𝓝 0) := by
    simpa using hlim.div_const (μ.real (Metric.ball (θStar i) δ₂))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_div
    (hdom.mono fun _ h ↦ h.1) (hdom.mono fun _ h ↦ h.2)

end KeyLemmaSection

end Papers.arxiv_2010_13279
