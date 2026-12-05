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

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2010_13279.KeyLemma
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Finite-Support, Generalized Laplace, and Monotone-Rescaling Dominance Criteria

This module formalizes the three main specialization criteria of Gallo, Iacobelli, Ost, and
Takahashi, *Self-Switching Markov Chains: emerging dominance phenomena* (`arXiv:2010.13279`, SPA
2022), under standard Lean axioms:

1. **Finite-Support Emerging Dominance (`Theorem 1`, `\label{theo:discrete}`, lines 420–443)**:
   - `emergingDominance_of_finite_support`.
2. **Generalized Laplace Principle (`Remark 2`, `\label{rem:laplace1}`), Erratum 2, and
   Unique-Maximum Emerging Dominance (`Theorem 2`, `\label{theo:unique}`, lines 452–472)**:
   - `generalized_laplace_principle`, `generalized_laplace_principle_of_tendstoUniformly`,
     `erratum2_laplace_discontinuous_counterexample`,
     `emergingDominance_of_unique_max_on_support`, `emergingDominance_of_unique_max`.
3. **Monotone Rescaling Non-Dominance (`Theorem 4`, `\label{th:nodominance}`, lines 543–548) and
   Divergent-Integral Concentration**:
   - `tendsto_occupationMeasure_of_monotone_div`, `tendsto_occupationProbMeasure_of_monotone_div`,
     `not_isEmergingDominance_of_monotone_div`,
     `tendsto_dirac_of_monotone_div_lintegral_top`,
     `emergingDominance_of_monotone_div_lintegral_top`.

## Main declarations

* `Papers.arxiv_2010_13279.emergingDominance_of_finite_support`
* `Papers.arxiv_2010_13279.generalized_laplace_principle`,
  `Papers.arxiv_2010_13279.emergingDominance_of_unique_max_on_support`,
  `Papers.arxiv_2010_13279.emergingDominance_of_unique_max`
* `Papers.arxiv_2010_13279.tendsto_occupationMeasure_of_monotone_div`,
  `Papers.arxiv_2010_13279.tendsto_occupationProbMeasure_of_monotone_div`,
  `Papers.arxiv_2010_13279.not_isEmergingDominance_of_monotone_div`,
  `Papers.arxiv_2010_13279.tendsto_dirac_of_monotone_div_lintegral_top`,
  `Papers.arxiv_2010_13279.emergingDominance_of_monotone_div_lintegral_top`

## Formalization notes

See `erratum2_laplace_discontinuous_counterexample` and `Papers/arxiv-2010.13279/README.md`
(`## Formalization Notes`) for the counterexample showing that Remark 2 (`\label{rem:laplace1}`)
requires continuity of `g` on `supp(μ)` (not merely continuity at `θ*`).
-/

public section

namespace Papers.arxiv_2010_13279

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

/-! ### Theorem 1 (`\label{theo:discrete}`): Finite-Support Emerging Dominance -/

section DiscreteSupport

/-- **Theorem 1 (`\label{theo:discrete}`, lines 420–443)**: when `supp(μ)` is finite, Condition (1)
(`m_N(θ) / m_N(θ*_i) → 0` for `θ ∈ supp(μ) \ {θ*_1, …, θ*_K}`) and Condition (2)
(`m_N(θ*_j) / m_N(θ*_i) → d_{i,j} > 0`) imply emerging dominance at `{θ*_1, …, θ*_K}` with weights
`w_i = (1 + ∑_{j ≠ i} (μ({θ*_j}) / μ({θ*_i})) * d_{i,j})⁻¹`. -/
theorem emergingDominance_of_finite_support {Ξ : Type*} [MetricSpace Ξ] [CompactSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (hsupp : (Measure.support μ).Finite) (m : ℕ → Ξ → ℝ) {K : ℕ} [NeZero K]
    (θStar : Fin K → Ξ) (hinj : Function.Injective θStar)
    (hsub : Set.range θStar ⊂ Measure.support μ)
    (hm : ∀ᶠ N in atTop, ∀ θ ∈ Measure.support μ, 0 < m N θ)
    (h1 : ∃ i : Fin K, ∀ θ ∈ Measure.support μ \ Set.range θStar,
      Tendsto (fun N ↦ m N θ / m N (θStar i)) atTop (𝓝 0))
    (d : Fin K → Fin K → ℝ) (hd_pos : ∀ i j, i ≠ j → 0 < d i j)
    (h2 : ∀ i j, i ≠ j → Tendsto (fun N ↦ m N (θStar j) / m N (θStar i)) atTop (𝓝 (d i j))) :
    IsEmergingDominance μ m θStar (fun i ↦
      (1 + ∑ j ∈ Finset.univ.erase i, (μ.real {θStar j} / μ.real {θStar i}) * d i j)⁻¹) := by
  classical
  let S := hsupp.toFinset
  have hS_mem : ∀ θ, θ ∈ S ↔ θ ∈ Measure.support μ := fun θ ↦ hsupp.mem_toFinset
  have hsupp_ae : ∀ᵐ θ ∂μ, θ ∈ Measure.support μ := Measure.support_mem_ae (μ := μ)
  have hsupp_compl : μ (Measure.support μ)ᶜ = 0 := Measure.support_mem_ae (μ := μ)
  have hsetInt_sum : ∀ (f : Ξ → ℝ) {V : Set Ξ}, MeasurableSet V →
      occupationIntegral μ f V = ∑ θ ∈ S.filter (· ∈ V), f θ * μ.real {θ} := by
    intro f V _
    rw [occupationIntegral_apply]
    have hV_eq : μ.restrict V = μ.restrict (V ∩ Measure.support μ) := by
      refine Measure.restrict_congr_set ?_
      refine ae_iff.mpr ?_
      have : {a | ¬ ((a ∈ V) ↔ (a ∈ V ∩ Measure.support μ))} ⊆ (Measure.support μ)ᶜ := by
        intro a ha
        simp only [mem_ofPred_eq, mem_inter_iff] at ha
        tauto
      exact measure_mono_null this hsupp_compl
    rw [hV_eq]
    have hfin_eq : V ∩ Measure.support μ = (S.filter (· ∈ V) : Set Ξ) := by
      ext θ
      simp [S, and_comm]
    rw [hfin_eq]
    have hfin_int : ∀ T : Finset Ξ, IntegrableOn f (T : Set Ξ) μ := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s _ ih =>
        rw [Finset.coe_insert, Set.insert_eq]
        exact (integrableOn_singleton (hx := measure_lt_top μ {a})).union ih
    rw [setIntegral_finset _ (hfin_int _)]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
  have hδ_sep : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ x ∈ Measure.support μ, ∀ y ∈ Measure.support μ, x ≠ y → δ ≤ dist x y := by
    have hall : ∀ p : Ξ × Ξ, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        p.1 ∈ Measure.support μ → p.2 ∈ Measure.support μ → p.1 ≠ p.2 → δ ≤ dist p.1 p.2 := by
      intro p
      by_cases hp : p.1 ∈ Measure.support μ ∧ p.2 ∈ Measure.support μ ∧ p.1 ≠ p.2
      · filter_upwards [Ioo_mem_nhdsGT (dist_pos.mpr hp.2.2)] with δ hδ _ _ _
        exact hδ.2.le
      · exact Eventually.of_forall fun _ h1' h2' h3' ↦ absurd ⟨h1', h2', h3'⟩ hp
    filter_upwards [(S ×ˢ S).eventually_all.mpr fun p _ ↦ hall p] with δ hδ x hx y hy hxy
    exact hδ (x, y) (Finset.mem_product.mpr ⟨(hS_mem x).mpr hx, (hS_mem y).mpr hy⟩) hx hy hxy
  have hmem_gt : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
  have hball_int : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ ∀ i : Fin K, ∀ f : Ξ → ℝ,
      occupationIntegral μ f (Metric.ball (θStar i) δ) = f (θStar i) * μ.real {θStar i} := by
    filter_upwards [hmem_gt, hδ_sep] with δ hδ_pos hsep
    refine ⟨hδ_pos, fun i f ↦ ?_⟩
    rw [hsetInt_sum f Metric.isOpen_ball.measurableSet]
    have hfilt : S.filter (· ∈ Metric.ball (θStar i) δ) = {θStar i} := by
      ext θ
      simp only [Finset.mem_filter, hS_mem, Metric.mem_ball, Finset.mem_singleton]
      refine ⟨fun ⟨hθ, hd⟩ ↦ ?_, ?_⟩
      · by_contra hne
        linarith [hsep θ hθ (θStar i) (hsub.1 (Set.mem_range_self i)) hne]
      · rintro rfl
        exact ⟨hsub.1 (Set.mem_range_self i), by simpa using hδ_pos⟩
    rw [hfilt, Finset.sum_singleton]
  have hμ_sing_pos : ∀ i : Fin K, 0 < μ.real {θStar i} := by
    intro i
    obtain ⟨δ, hδ_pos, hsep⟩ := Filter.Eventually.exists (Filter.Eventually.and hmem_gt hδ_sep)
    have hμB : 0 < μ (Metric.ball (θStar i) δ) :=
      (Measure.support_eq_forall_isOpen (μ := μ) ▸ hsub.1 (Set.mem_range_self i)) _
        (Metric.mem_ball_self hδ_pos) Metric.isOpen_ball
    have hBeq : μ (Metric.ball (θStar i) δ) = μ {θStar i} := by
      have : Metric.ball (θStar i) δ ∩ Measure.support μ = {θStar i} := by
        ext θ
        simp only [mem_inter_iff, Metric.mem_ball, mem_singleton_iff]
        refine ⟨fun ⟨hd, hθ⟩ ↦ ?_, ?_⟩
        · by_contra hne
          linarith [hsep θ hθ (θStar i) (hsub.1 (Set.mem_range_self i)) hne]
        · rintro rfl
          exact ⟨by simpa using hδ_pos, hsub.1 (Set.mem_range_self i)⟩
      rw [← this]
      refine measure_congr (ae_iff.mpr ?_)
      have : {a | ¬ ((a ∈ Metric.ball (θStar i) δ) ↔
          (a ∈ Metric.ball (θStar i) δ ∩ Measure.support μ))} ⊆ (Measure.support μ)ᶜ := by
        intro a ha
        simp only [mem_ofPred_eq, mem_inter_iff] at ha
        tauto
      exact measure_mono_null this hsupp_compl
    rw [hBeq] at hμB
    exact ENNReal.toReal_pos hμB.ne' (measure_ne_top μ _)
  have hm_well : ∀ᶠ N in atTop, Integrable (m N) μ ∧ (0 ≤ᵐ[μ] m N) := by
    filter_upwards [hm] with N hN
    have hae : m N =ᵐ[μ] fun θ ↦ ∑ x ∈ S, ({x} : Set Ξ).indicator (fun _ ↦ m N x) θ := by
      filter_upwards [hsupp_ae] with θ hθ_supp
      rw [Finset.sum_eq_single θ]
      · simp
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd ((hS_mem θ).mpr hθ_supp) h
    refine ⟨?_, ?_⟩
    · rw [integrable_congr hae]
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact ((integrableOn_const (hs := measure_ne_top μ {a})).integrable_indicator
            (measurableSet_singleton a)).add ih
    · filter_upwards [hsupp_ae] with θ hθ_supp
      exact (hN θ hθ_supp).le
  have hm_ball_pos : ∀ δ > 0, ∀ i : Fin K,
      ∀ᶠ N in atTop, 0 < occupationIntegral μ (m N) (Metric.ball (θStar i) δ) := by
    intro δ hδ i
    filter_upwards [hm] with N hN
    rw [hsetInt_sum (m N) Metric.isOpen_ball.measurableSet]
    refine Finset.sum_pos' (fun θ hθ ↦ ?_) ⟨θStar i, ?_, ?_⟩
    · rw [Finset.mem_filter, hS_mem] at hθ
      exact mul_nonneg (hN θ hθ.1).le ENNReal.toReal_nonneg
    · rw [Finset.mem_filter, hS_mem]
      exact ⟨hsub.1 (Set.mem_range_self i), Metric.mem_ball_self hδ⟩
    · exact mul_pos (hN (θStar i) (hsub.1 (Set.mem_range_self i))) (hμ_sing_pos i)
  let c : Fin K → Fin K → ℝ := fun i j ↦ (μ.real {θStar j} / μ.real {θStar i}) * d i j
  have hc_pos : ∀ i j, i ≠ j → 0 < c i j := fun i j hij ↦
    mul_pos (div_pos (hμ_sing_pos j) (hμ_sing_pos i)) (hd_pos i j hij)
  have hA : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ i : Fin K,
      Tendsto (fun N ↦ occupationIntegral μ (m N) (⋃ j, Metric.ball (θStar j) δ)ᶜ /
        occupationIntegral μ (m N) (Metric.ball (θStar i) δ)) atTop (𝓝 0) := by
    obtain ⟨i₀, hi₀⟩ := h1
    filter_upwards [hball_int] with δ ⟨hδ_pos, hball⟩
    refine ⟨i₀, ?_⟩
    let T_F := S.filter (· ∈ (⋃ j, Metric.ball (θStar j) δ)ᶜ)
    have heq : ∀ N, occupationIntegral μ (m N) (⋃ j, Metric.ball (θStar j) δ)ᶜ /
        occupationIntegral μ (m N) (Metric.ball (θStar i₀) δ) =
        ∑ θ ∈ T_F,
          (μ.real {θ} / μ.real {θStar i₀}) * (m N θ / m N (θStar i₀)) := by
      intro N
      rw [hsetInt_sum (m N)
        (MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet).compl,
        hball i₀ (m N), Finset.sum_div]
      refine Finset.sum_congr (by ext θ; simp [T_F]) fun θ _ ↦ ?_
      ring
    simp_rw [heq]
    have hT_sub : ∀ θ ∈ T_F, θ ∈ Measure.support μ \ Set.range θStar := by
      intro θ hθ
      rw [Finset.mem_filter, hS_mem, mem_compl_iff, mem_iUnion] at hθ
      refine ⟨hθ.1, ?_⟩
      rintro ⟨j, rfl⟩
      exact hθ.2 ⟨j, Metric.mem_ball_self hδ_pos⟩
    revert hT_sub
    induction T_F using Finset.induction_on with
    | empty =>
        intro _
        simp
    | @insert a s ha ih =>
        intro hT_sub
        simp_rw [Finset.sum_insert ha]
        rw [← add_zero (0 : ℝ)]
        have ha_lim : Tendsto (fun N ↦
            (μ.real {a} / μ.real {θStar i₀}) * (m N a / m N (θStar i₀))) atTop (𝓝 0) := by
          simpa using (hi₀ a (hT_sub a (Finset.mem_insert_self a s))).const_mul
            (μ.real {a} / μ.real {θStar i₀})
        exact ha_lim.add (ih fun θ hθ ↦ hT_sub θ (Finset.mem_insert_of_mem hθ))
  have hB : ∀ i j, i ≠ j → ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ N in atTop,
      |occupationIntegral μ (m N) (Metric.ball (θStar j) δ) /
        occupationIntegral μ (m N) (Metric.ball (θStar i) δ) - c i j| ≤ ε := by
    intro i j hij ε hε
    filter_upwards [hball_int] with δ ⟨_, hball⟩
    have ht : Tendsto (fun N ↦ occupationIntegral μ (m N) (Metric.ball (θStar j) δ) /
        occupationIntegral μ (m N) (Metric.ball (θStar i) δ)) atTop (𝓝 (c i j)) := by
      have heq : ∀ N, occupationIntegral μ (m N) (Metric.ball (θStar j) δ) /
          occupationIntegral μ (m N) (Metric.ball (θStar i) δ) =
          (μ.real {θStar j} / μ.real {θStar i}) * (m N (θStar j) / m N (θStar i)) := by
        intro N
        rw [hball j (m N), hball i (m N)]
        ring
      simp_rw [heq]
      exact (h2 i j hij).const_mul (μ.real {θStar j} / μ.real {θStar i})
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N₀, hN₀⟩ := ht ε hε
    refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
    have hN' := hN₀ N hN
    rw [Real.dist_eq] at hN'
    exact hN'.le
  have hkey := keyLemma μ m θStar hinj hsub hm_well hm_ball_pos hA c hc_pos hB
  have hw_eq : keyLemmaWeight c = fun i ↦
      (1 + ∑ j ∈ Finset.univ.erase i, (μ.real {θStar j} / μ.real {θStar i}) * d i j)⁻¹ := by
    ext i; simp [keyLemmaWeight_apply, c]
  rwa [hw_eq] at hkey

end DiscreteSupport

/-! ### Generalized Laplace Principle (`Remark 2`), Erratum 2, and `Theorem 2` -/

section LaplaceAndUniqueMax

private lemma tendsto_occupationProbMeasure_exp_of_unique_max_on_support {Ξ : Type*}
    [MetricSpace Ξ] [CompactSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (g_N : ℕ → Ξ → ℝ) (g : Ξ → ℝ)
    (hmeas : ∀ᶠ N in atTop, AEMeasurable (g_N N) μ)
    (hunif : TendstoUniformlyOn g_N g atTop (Measure.support μ))
    (hcont : ContinuousOn g (Measure.support μ))
    (θStar : Ξ) (hmem : θStar ∈ Measure.support μ)
    (hmax : ∀ θ ∈ Measure.support μ, θ ≠ θStar → g θ < g θStar) :
    Tendsto (fun N : ℕ ↦ occupationProbMeasure μ (fun θ ↦ Real.exp ((N : ℝ) * g_N N θ))) atTop
      (𝓝 (diracMixtureProbMeasure (fun _ : Fin 1 ↦ θStar) (fun _ ↦ 1)
        (fun _ ↦ zero_le_one) (by simp))) := by
  let m : ℕ → Ξ → ℝ := fun N θ ↦ Real.exp ((N : ℝ) * g_N N θ)
  let θ₁ : Fin 1 → Ξ := fun _ ↦ θStar
  let c : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hsupp_comp : IsCompact (Measure.support μ) := μ.isClosed_support.isCompact
  have hsupp_ae : ∀ᵐ θ ∂μ, θ ∈ Measure.support μ := Measure.support_mem_ae (μ := μ)
  have hsupp_compl : μ (Measure.support μ)ᶜ = 0 := Measure.support_mem_ae (μ := μ)
  obtain ⟨M, hM⟩ := hsupp_comp.bddAbove_image hcont
  have hunif_1 : ∀ᶠ N in atTop, ∀ θ ∈ Measure.support μ, |g_N N θ - g θ| ≤ 1 := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    exact (hunif 1 zero_lt_one).mono fun N hN θ hθ ↦ by
      have h := hN θ hθ
      rw [Real.dist_eq, abs_sub_comm] at h
      exact h.le
  have hm_well : ∀ᶠ N in atTop, Integrable (m N) μ ∧ (0 ≤ᵐ[μ] m N) := by
    filter_upwards [hmeas, hunif_1] with N hmeasN hunifN
    refine ⟨?_, Eventually.of_forall fun θ ↦ (Real.exp_pos _).le⟩
    refine Integrable.of_bound ((Real.measurable_exp.comp_aemeasurable
      (hmeasN.const_mul (N : ℝ))).aestronglyMeasurable)
      (Real.exp ((N : ℝ) * (M + 1))) ?_
    filter_upwards [hsupp_ae] with θ hθ_supp
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hgN : g_N N θ ≤ M + 1 := by
      have := (abs_le.mp (hunifN θ hθ_supp)).2
      have := hM ⟨θ, hθ_supp, rfl⟩
      linarith
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgN (Nat.cast_nonneg N))
  have hm_ball_pos : ∀ δ > 0, ∀ i : Fin 1,
      ∀ᶠ N in atTop, 0 < occupationIntegral μ (m N) (Metric.ball (θ₁ i) δ) := by
    intro δ hδ i
    fin_cases i
    have hμB : 0 < μ (Metric.ball θStar δ) :=
      (Measure.support_eq_forall_isOpen (μ := μ) ▸ hmem) _ (Metric.mem_ball_self hδ)
        Metric.isOpen_ball
    filter_upwards [hm_well] with N ⟨hintN, _⟩
    rw [occupationIntegral_apply]
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun θ ↦ (Real.exp_pos _).le) hintN.integrableOn).mpr ?_
    have hsupp_eq : Function.support (m N) = Set.univ :=
      Set.eq_univ_of_forall fun θ ↦ Function.mem_support.mpr (Real.exp_pos _).ne'
    dsimp only [θ₁]
    rw [hsupp_eq, Set.univ_inter]
    exact hμB
  have hmem_gt : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
  have hA : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ i : Fin 1,
      Tendsto (fun N ↦ occupationIntegral μ (m N) (⋃ j, Metric.ball (θ₁ j) δ)ᶜ /
        occupationIntegral μ (m N) (Metric.ball (θ₁ i) δ)) atTop (𝓝 0) := by
    filter_upwards [hmem_gt] with δ hδ_pos
    refine ⟨0, ?_⟩
    have hunion_eq : (⋃ j : Fin 1, Metric.ball (θ₁ j) δ) = Metric.ball θStar δ := by
      ext θ; simp [θ₁]
    simp only [hunion_eq, θ₁]
    let F_δ := (Metric.ball θStar δ)ᶜ ∩ Measure.support μ
    by_cases hF_ne : F_δ.Nonempty
    · have hF_comp : IsCompact F_δ :=
        (Metric.isOpen_ball.isClosed_compl.inter μ.isClosed_support).isCompact
      obtain ⟨θMax, hθMax_mem, hθMax_max⟩ := hF_comp.exists_isMaxOn hF_ne
        (hcont.mono inter_subset_right)
      have hθMax_ne : θMax ≠ θStar := by
        rintro rfl
        exact hθMax_mem.1 (Metric.mem_ball_self hδ_pos)
      have hgap : 0 < g θStar - g θMax := sub_pos.mpr (hmax θMax hθMax_mem.2 hθMax_ne)
      set η := (g θStar - g θMax) / 4
      have hη_pos : 0 < η := by positivity
      obtain ⟨δ', hδ'_pos, hδ'_cont⟩ := Metric.continuousWithinAt_iff.mp (hcont θStar hmem) η hη_pos
      set r := min δ δ'
      have hr_pos : 0 < r := lt_min hδ_pos hδ'_pos
      have hμBr_pos : 0 < μ (Metric.ball θStar r) :=
        (Measure.support_eq_forall_isOpen (μ := μ) ▸ hmem) _ (Metric.mem_ball_self hr_pos)
          Metric.isOpen_ball
      have hμBr_real_pos : 0 < μ.real (Metric.ball θStar r) :=
        ENNReal.toReal_pos hμBr_pos.ne' (measure_ne_top μ _)
      have hunif_η : ∀ᶠ N in atTop, ∀ θ ∈ Measure.support μ, |g_N N θ - g θ| ≤ η := by
        rw [Metric.tendstoUniformlyOn_iff] at hunif
        exact (hunif η hη_pos).mono fun N hN θ hθ ↦ by
          have h := hN θ hθ
          rw [Real.dist_eq, abs_sub_comm] at h
          exact h.le
      have hdom : ∀ᶠ N in atTop,
          0 ≤ occupationIntegral μ (m N) (Metric.ball θStar δ)ᶜ /
            occupationIntegral μ (m N) (Metric.ball θStar δ) ∧
          occupationIntegral μ (m N) (Metric.ball θStar δ)ᶜ /
            occupationIntegral μ (m N) (Metric.ball θStar δ) ≤
            (μ.real (Metric.ball θStar r))⁻¹ * (Real.exp (-η)) ^ N := by
        filter_upwards [hm_well, hm_ball_pos δ hδ_pos 0, hunif_η] with N ⟨hintN, _⟩ hposN hunifN
        have hF_ae : ∀ᵐ θ ∂(μ.restrict (Metric.ball θStar δ)ᶜ),
            m N θ ≤ Real.exp ((N : ℝ) * (g θMax + η)) := by
          filter_upwards [ae_restrict_mem Metric.isOpen_ball.isClosed_compl.measurableSet,
            ae_restrict_of_ae hsupp_ae] with θ hθ_ball hθ_supp'
          have h1 := (abs_le.mp (hunifN θ hθ_supp')).2
          have h2 : g θ ≤ g θMax := hθMax_max ⟨hθ_ball, hθ_supp'⟩
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N))
        have hμF_le : μ.real (Metric.ball θStar δ)ᶜ ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ prob_le_one)
        have hIF_le : occupationIntegral μ (m N) (Metric.ball θStar δ)ᶜ ≤
            Real.exp ((N : ℝ) * (g θMax + η)) := by
          rw [occupationIntegral_apply]
          calc ∫ θ in (Metric.ball θStar δ)ᶜ, m N θ ∂μ
              ≤ ∫ _ in (Metric.ball θStar δ)ᶜ, Real.exp ((N : ℝ) * (g θMax + η)) ∂μ :=
                setIntegral_mono_ae_restrict hintN.integrableOn
                  (integrableOn_const (hs := measure_ne_top μ _)) hF_ae
            _ = Real.exp ((N : ℝ) * (g θMax + η)) * μ.real (Metric.ball θStar δ)ᶜ := by
                simp [Measure.real, mul_comm]
            _ ≤ Real.exp ((N : ℝ) * (g θMax + η)) * 1 := by gcongr
            _ = Real.exp ((N : ℝ) * (g θMax + η)) := mul_one _
        have hBr_ae : ∀ᵐ θ ∂(μ.restrict (Metric.ball θStar r)),
            Real.exp ((N : ℝ) * (g θStar - 2 * η)) ≤ m N θ := by
          filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
            ae_restrict_of_ae hsupp_ae] with θ hθ_ball hθ_supp'
          have h1 := (abs_le.mp (hunifN θ hθ_supp')).1
          have h2 := (abs_lt.mp (by
            rw [← Real.dist_eq]
            exact hδ'_cont hθ_supp' (lt_of_lt_of_le hθ_ball (min_le_right _ _)))).1
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N))
        have hIB_ge : Real.exp ((N : ℝ) * (g θStar - 2 * η)) * μ.real (Metric.ball θStar r) ≤
            occupationIntegral μ (m N) (Metric.ball θStar δ) := by
          rw [occupationIntegral_apply]
          calc Real.exp ((N : ℝ) * (g θStar - 2 * η)) * μ.real (Metric.ball θStar r)
              = ∫ _ in Metric.ball θStar r, Real.exp ((N : ℝ) * (g θStar - 2 * η)) ∂μ := by
                simp [Measure.real, mul_comm]
            _ ≤ ∫ θ in Metric.ball θStar r, m N θ ∂μ :=
                setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ne_top μ _))
                  hintN.integrableOn hBr_ae
            _ ≤ ∫ θ in Metric.ball θStar δ, m N θ ∂μ :=
                setIntegral_mono_set hintN.integrableOn
                  (ae_restrict_of_ae (Eventually.of_forall fun θ ↦ (Real.exp_pos _).le))
                  (Eventually.of_forall (Metric.ball_subset_ball (min_le_left _ _)))
        have hIF_nn : 0 ≤ occupationIntegral μ (m N) (Metric.ball θStar δ)ᶜ := by
          rw [occupationIntegral_apply]
          exact integral_nonneg_of_ae (Eventually.of_forall fun θ ↦ (Real.exp_pos _).le)
        refine ⟨div_nonneg hIF_nn hposN.le, ?_⟩
        calc occupationIntegral μ (m N) (Metric.ball θStar δ)ᶜ /
                occupationIntegral μ (m N) (Metric.ball θStar δ)
            ≤ Real.exp ((N : ℝ) * (g θMax + η)) /
                (Real.exp ((N : ℝ) * (g θStar - 2 * η)) * μ.real (Metric.ball θStar r)) :=
              div_le_div₀ (Real.exp_pos _).le hIF_le
                (mul_pos (Real.exp_pos _) hμBr_real_pos) hIB_ge
          _ = (μ.real (Metric.ball θStar r))⁻¹ *
                (Real.exp ((N : ℝ) * (g θMax + η)) / Real.exp ((N : ℝ) * (g θStar - 2 * η))) := by
              ring
          _ = (μ.real (Metric.ball θStar r))⁻¹ * (Real.exp (-η)) ^ N := by
              rw [← Real.exp_sub, ← Real.exp_nat_mul]
              congr 2
              dsimp only [η]
              ring
      have hlim_geom : Tendsto (fun N : ℕ ↦
          (μ.real (Metric.ball θStar r))⁻¹ * (Real.exp (-η)) ^ N) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by linarith))).const_mul (μ.real (Metric.ball θStar r))⁻¹
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_geom
        (hdom.mono fun _ h ↦ h.1) (hdom.mono fun _ h ↦ h.2)
    · rw [Set.not_nonempty_iff_eq_empty] at hF_ne
      have hcompl_zero : μ (Metric.ball θStar δ)ᶜ = 0 := by
        refine measure_mono_null ?_ hsupp_compl
        intro θ hθ
        by_contra hsupp_θ
        exact Set.eq_empty_iff_forall_notMem.mp hF_ne θ
          (show θ ∈ F_δ from ⟨hθ, notMem_compl_iff.mp hsupp_θ⟩)
      have hzero : ∀ N, occupationIntegral μ (m N) (Metric.ball θStar δ)ᶜ /
          occupationIntegral μ (m N) (Metric.ball θStar δ) = 0 := by
        intro N
        rw [occupationIntegral_apply, setIntegral_measure_zero _ hcompl_zero, zero_div]
      simp_rw [hzero]
      exact tendsto_const_nhds
  have hw_eq : keyLemmaWeight c = fun _ : Fin 1 ↦ (1 : ℝ) := by
    ext i; fin_cases i; simp [keyLemmaWeight_apply]
  have hlim := tendsto_occupationProbMeasure_keyLemma μ m θ₁
    (fun _ _ _ ↦ Subsingleton.elim _ _)
    hm_well hm_ball_pos hA c (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
  convert hlim using 3
  rw [hw_eq]

/-- **Generalized Laplace Principle (`Remark 2`, `\label{rem:laplace1}`, lines 461–472)**:
on a compact metric space `(Ξ, d)` with probability measure `μ`, if `g_N → g` uniformly on
`supp(μ)`, `g` is continuous on `supp(μ)`, and `θ* ∈ supp(μ)` is the unique global maximizer of
`g` on `supp(μ)`, then `(∫ f θ * exp(N * g_N(θ)) dμ) / (∫ exp(N * g_N(θ)) dμ) → f(θ*)` for
every continuous `f : Ξ → ℝ`. -/
theorem generalized_laplace_principle {Ξ : Type*} [MetricSpace Ξ] [CompactSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (g_N : ℕ → Ξ → ℝ) (g : Ξ → ℝ)
    (hmeas : ∀ᶠ N in atTop, AEMeasurable (g_N N) μ)
    (hunif : TendstoUniformlyOn g_N g atTop (Measure.support μ))
    (hcont : ContinuousOn g (Measure.support μ))
    (θStar : Ξ) (hmem : θStar ∈ Measure.support μ)
    (hmax : ∀ θ ∈ Measure.support μ, θ ≠ θStar → g θ < g θStar)
    (f : Ξ → ℝ) (hf : Continuous f) :
    Tendsto (fun N : ℕ ↦ (∫ θ, f θ * Real.exp ((N : ℝ) * g_N N θ) ∂μ) /
        (∫ θ, Real.exp ((N : ℝ) * g_N N θ) ∂μ))
      atTop (𝓝 (f θStar)) := by
  have hlim := tendsto_occupationProbMeasure_exp_of_unique_max_on_support
    μ g_N g hmeas hunif hcont θStar hmem hmax
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hf.norm.continuousOn
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (f θStar)) (hM ⟨θStar, trivial, rfl⟩)
  let fb : BoundedContinuousFunction Ξ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (2 * M) fun x y ↦ by
      have hx : ‖f x‖ ≤ M := hM ⟨x, trivial, rfl⟩
      have hy : ‖f y‖ ≤ M := hM ⟨y, trivial, rfl⟩
      calc dist (f x) (f y) ≤ ‖f x‖ + ‖f y‖ := dist_le_norm_add_norm _ _
        _ ≤ 2 * M := by linarith
  have hlim_fb := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) fb
  have hrhs : ∫ θ, fb θ ∂(diracMixtureProbMeasure (fun _ : Fin 1 ↦ θStar) (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) (by simp) : Measure Ξ) = f θStar := by
    rw [coe_diracMixtureProbMeasure,
      integral_diracMixtureMeasure (fun _ : Fin 1 ↦ θStar) (fun _ ↦ 1) (fun _ ↦ zero_le_one) fb]
    simp [fb]
  rw [hrhs] at hlim_fb
  have hsupp_comp : IsCompact (Measure.support μ) := μ.isClosed_support.isCompact
  have hsupp_ae : ∀ᵐ θ ∂μ, θ ∈ Measure.support μ := Measure.support_mem_ae (μ := μ)
  obtain ⟨Mg, hMg⟩ := hsupp_comp.bddAbove_image hcont
  have hunif_1 : ∀ᶠ N in atTop, ∀ θ ∈ Measure.support μ, |g_N N θ - g θ| ≤ 1 := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    exact (hunif 1 zero_lt_one).mono fun N hN θ hθ ↦ by
      have h := hN θ hθ
      rw [Real.dist_eq, abs_sub_comm] at h
      exact h.le
  refine hlim_fb.congr' ?_
  filter_upwards [hmeas, hunif_1] with N hmeasN hunifN
  let mN : Ξ → ℝ := fun θ ↦ Real.exp ((N : ℝ) * g_N N θ)
  have hintN : Integrable mN μ := by
    refine Integrable.of_bound ((Real.measurable_exp.comp_aemeasurable
      (hmeasN.const_mul (N : ℝ))).aestronglyMeasurable)
      (Real.exp ((N : ℝ) * (Mg + 1))) ?_
    filter_upwards [hsupp_ae] with θ hθ_supp
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hgN : g_N N θ ≤ Mg + 1 := by
      have := (abs_le.mp (hunifN θ hθ_supp)).2
      have := hMg ⟨θ, hθ_supp, rfl⟩
      linarith
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgN (Nat.cast_nonneg N))
  have hnnN : 0 ≤ᵐ[μ] mN := Eventually.of_forall fun θ ↦ (Real.exp_pos _).le
  have hposN : 0 < ∫ θ, mN θ ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae hnnN hintN).mpr (by
      have : Function.support mN = Set.univ :=
        Set.eq_univ_of_forall fun θ ↦ Function.mem_support.mpr (Real.exp_pos _).ne'
      simp [this])
  rw [coe_occupationProbMeasure_of_pos μ hintN hnnN hposN, occupationMeasure_def,
    integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul₀ (f := fun θ ↦ ENNReal.ofReal (mN θ))
      (ENNReal.measurable_ofReal.comp_aemeasurable hintN.aemeasurable)
      (by filter_upwards [hnnN] with θ _; simp)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hposN.le, smul_eq_mul, inv_mul_eq_div]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hnnN] with θ hθ
  rw [ENNReal.toReal_ofReal hθ, mul_comm]
  rfl

/-- Global uniform convergence corollary of `generalized_laplace_principle`. -/
theorem generalized_laplace_principle_of_tendstoUniformly {Ξ : Type*} [MetricSpace Ξ]
    [CompactSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (g_N : ℕ → Ξ → ℝ) (g : Ξ → ℝ)
    (hmeas : ∀ᶠ N in atTop, AEMeasurable (g_N N) μ)
    (hunif : TendstoUniformly g_N g atTop) (hcont : Continuous g)
    (θStar : Ξ) (hmem : θStar ∈ Measure.support μ)
    (hmax : ∀ θ ∈ Measure.support μ, θ ≠ θStar → g θ < g θStar)
    (f : Ξ → ℝ) (hf : Continuous f) :
    Tendsto (fun N : ℕ ↦ (∫ θ, f θ * Real.exp ((N : ℝ) * g_N N θ) ∂μ) /
        (∫ θ, Real.exp ((N : ℝ) * g_N N θ) ∂μ))
      atTop (𝓝 (f θStar)) :=
  generalized_laplace_principle μ g_N g hmeas (hunif.tendstoUniformlyOn (s := Measure.support μ))
    hcont.continuousOn θStar hmem hmax f hf

/-- **Erratum 2 Counterexample**: on `unitInterval` with uniform probability measure `volume`,
there exist measurable `g : unitInterval → ℝ` and continuous `f : unitInterval → ℝ` such that
`0 ∈ supp(volume)`, `0` is the strict unique global maximizer of `g` (`∀ θ ≠ 0, g θ < g 0`),
and `ContinuousAt g 0`, yet the Laplace ratio `(∫ f θ * exp(N * g(θ)) dθ) / (∫ exp(N * g(θ)) dθ)`
does not converge to `f 0`. -/
theorem erratum2_laplace_discontinuous_counterexample :
    ∃ (g : I → ℝ) (f : I → ℝ),
      Measurable g ∧ Continuous f ∧
      (0 : I) ∈ Measure.support (volume : Measure I) ∧
      (∀ θ : I, θ ≠ 0 → g θ < g 0) ∧
      ContinuousAt g 0 ∧
      ¬ Tendsto (fun N : ℕ ↦
          (∫ θ : I, f θ * Real.exp ((N : ℝ) * g θ) ∂volume) /
            (∫ θ : I, Real.exp ((N : ℝ) * g θ) ∂volume))
        atTop (𝓝 (f 0)) := by
  let g : I → ℝ := fun θ ↦
    if (θ : ℝ) = 0 then 1
    else if (θ : ℝ) ≤ 1 / 2 then 1 - (θ : ℝ)
    else if (θ : ℝ) = 3 / 4 then 0
    else 1 - ((θ : ℝ) - 3 / 4) ^ 4
  let f : I → ℝ := fun θ ↦ (θ : ℝ)
  refine ⟨g, f, ?_, continuous_subtype_val, ?_, ?_, ?_, ?_⟩
  · have hcoe : Measurable (fun θ : I ↦ (θ : ℝ)) := measurable_subtype_coe
    refine Measurable.ite (measurableSet_eq_fun hcoe measurable_const) measurable_const ?_
    refine Measurable.ite (measurableSet_le hcoe measurable_const)
      (measurable_const.sub hcoe) ?_
    refine Measurable.ite (measurableSet_eq_fun hcoe measurable_const) measurable_const ?_
    exact measurable_const.sub ((hcoe.sub measurable_const).pow_const 4)
  · rw [Measure.support_eq_forall_isOpen]
    intro U h0 hU
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
    let b : I := ⟨min (ε / 2) 1, ⟨by positivity, min_le_right _ _⟩⟩
    have hb_pos : 0 < (b : ℝ) := lt_min (half_pos hε_pos) zero_lt_one
    have hsub_ball : Iic b ⊆ Metric.ball (0 : I) ε := by
      intro x hx
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hx0 : 0 ≤ (x : ℝ) := x.2.1
      have hxb : (x : ℝ) ≤ min (ε / 2) 1 := hx
      change |(x : ℝ) - 0| < ε
      rw [sub_zero, abs_of_nonneg hx0]
      linarith [min_le_left (ε / 2) 1]
    have hvol : 0 < volume (Iic b) := by
      rw [unitInterval.volume_Iic]
      exact ENNReal.ofReal_pos.mpr hb_pos
    exact lt_of_lt_of_le hvol (measure_mono (hsub_ball.trans hball))
  · intro θ hθ
    have hg0 : g 0 = 1 := by simp [g]
    rw [hg0]
    have hθ_ne0 : (θ : ℝ) ≠ 0 := Subtype.coe_ne_coe.mpr hθ
    have hθ_pos : 0 < (θ : ℝ) := lt_of_le_of_ne θ.2.1 hθ_ne0.symm
    dsimp only [g]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hθ_ne0]
    split_ifs with h1 h2
    · linarith
    · norm_num
    · have hsub : (θ : ℝ) - 3 / 4 ≠ 0 := sub_ne_zero.mpr h2
      have : 0 < ((θ : ℝ) - 3 / 4) ^ 4 := by positivity
      linarith
  · have hev : (fun θ : I ↦ 1 - (θ : ℝ)) =ᶠ[𝓝 (0 : I)] g := by
      filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds
        (by norm_num : ((0 : I) : ℝ) < 1 / 2)] with θ hθ
      dsimp only [g]
      by_cases h0 : (θ : ℝ) = 0
      · simp [h0]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, ite_eq_left_iff.mpr fun h ↦ absurd hθ.le h]
    exact (continuous_const.sub continuous_subtype_val).continuousAt.congr hev
  · intro hlim
    have hg0 : f 0 = 0 := rfl
    rw [hg0] at hlim
    have hg_bnd : ∀ θ : I, 0 ≤ g θ ∧ g θ ≤ 1 := fun θ ↦ by
      dsimp only [g]
      split_ifs with h0 h1 h2
      · norm_num
      · exact ⟨by linarith, by linarith [θ.2.1]⟩
      · norm_num
      · have hle1 : |(θ : ℝ) - 3 / 4| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [θ.2.1, θ.2.2]
        have hsq : ((θ : ℝ) - 3 / 4) ^ 2 ≤ 1 := by
          have : ((θ : ℝ) - 3 / 4) ^ 2 = |(θ : ℝ) - 3 / 4| ^ 2 := (sq_abs _).symm
          nlinarith [abs_nonneg ((θ : ℝ) - 3 / 4)]
        have h4 : ((θ : ℝ) - 3 / 4) ^ 4 ≤ 1 := by
          have : ((θ : ℝ) - 3 / 4) ^ 4 = (((θ : ℝ) - 3 / 4) ^ 2) ^ 2 := by ring
          nlinarith [sq_nonneg ((θ : ℝ) - 3 / 4)]
        have h4_nn : 0 ≤ ((θ : ℝ) - 3 / 4) ^ 4 := by positivity
        exact ⟨by linarith, by linarith⟩
    have hg_meas : Measurable g := by
      have hcoe : Measurable (fun θ : I ↦ (θ : ℝ)) := measurable_subtype_coe
      refine Measurable.ite (measurableSet_eq_fun hcoe measurable_const) measurable_const ?_
      refine Measurable.ite (measurableSet_le hcoe measurable_const)
        (measurable_const.sub hcoe) ?_
      refine Measurable.ite (measurableSet_eq_fun hcoe measurable_const) measurable_const ?_
      exact measurable_const.sub ((hcoe.sub measurable_const).pow_const 4)
    have hlow : ∀ᶠ N : ℕ in atTop,
        (1 / (2 * (Real.exp 1 + 1)) : ℝ) ≤
          (∫ θ : I, f θ * Real.exp ((N : ℝ) * g θ) ∂volume) /
            (∫ θ : I, Real.exp ((N : ℝ) * g θ) ∂volume) := by
      filter_upwards [eventually_ge_atTop (16 ^ 4)] with N hN
      let n : ℕ := Nat.sqrt (Nat.sqrt N) + 1
      have hn_ge : 17 ≤ n := by
        have h1 : 16 ≤ Nat.sqrt (Nat.sqrt N) := by
          rw [Nat.le_sqrt, Nat.le_sqrt]; exact hN
        omega
      have hN_lt : N < n ^ 4 := by
        have h1 : Nat.sqrt N < (Nat.sqrt (Nat.sqrt N) + 1) ^ 2 := by
          simpa [sq] using Nat.lt_succ_sqrt (Nat.sqrt N)
        have h2 : N < (Nat.sqrt N + 1) ^ 2 := by
          simpa [sq] using Nat.lt_succ_sqrt N
        calc N < (Nat.sqrt N + 1) ^ 2 := h2
          _ ≤ (n ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = n ^ 4 := by ring
      have hn_le : n ^ 4 ≤ 16 * N := by
        have hsub : (n - 1) ^ 4 ≤ N := by
          have h1 : (Nat.sqrt (Nat.sqrt N)) ^ 2 ≤ Nat.sqrt N := by
            simpa [sq] using Nat.sqrt_le (Nat.sqrt N)
          have h2 : (Nat.sqrt N) ^ 2 ≤ N := by
            simpa [sq] using Nat.sqrt_le N
          have h3 : n - 1 = Nat.sqrt (Nat.sqrt N) := by omega
          rw [h3]
          calc (Nat.sqrt (Nat.sqrt N)) ^ 4 = ((Nat.sqrt (Nat.sqrt N)) ^ 2) ^ 2 := by ring
            _ ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left h1 2
            _ ≤ N := h2
        have hn_le2 : n ≤ 2 * (n - 1) := by omega
        calc n ^ 4 ≤ (2 * (n - 1)) ^ 4 := Nat.pow_le_pow_left hn_le2 4
          _ = 16 * (n - 1) ^ 4 := by ring
          _ ≤ 16 * N := Nat.mul_le_mul_left 16 hsub
      let r : ℝ := (n : ℝ)⁻¹
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hr_pos : 0 < r := inv_pos.mpr hn_pos
      have hr_lt : r < 1 / 16 := by
        rw [inv_lt_comm₀ hn_pos (by norm_num)]
        have : (17 : ℝ) ≤ n := Nat.cast_le.mpr hn_ge
        linarith
      have hNr4 : (N : ℝ) * r ^ 4 ≤ 1 := by
        have hN_cast : (N : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast hN_lt.le
        calc (N : ℝ) * r ^ 4 ≤ (n : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 4 := by gcongr
          _ = 1 := by field_simp
      have hexp_Nr : Real.exp (-((N : ℝ) * r)) ≤ r := by
        have hn_le_Nr : (n : ℝ) ≤ (N : ℝ) * r := by
          have hn4_cast : (n : ℝ) ^ 4 ≤ 16 * (N : ℝ) := by exact_mod_cast hn_le
          have hn_ge17 : (17 : ℝ) ≤ n := Nat.cast_le.mpr hn_ge
          have h1a : (16 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          have h1 : 16 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
            calc 16 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by gcongr
              _ = (n : ℝ) ^ 4 := by ring
          calc (n : ℝ) = (16 * (n : ℝ) ^ 2) * r / 16 := by dsimp only [r]; field_simp
            _ ≤ (n : ℝ) ^ 4 * r / 16 := by gcongr
            _ ≤ (16 * (N : ℝ)) * r / 16 := by gcongr
            _ = (N : ℝ) * r := by ring
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hr_pos, inv_inv]
        linarith [Real.add_one_le_exp ((N : ℝ) * r)]
      let eN : I → ℝ := fun θ ↦ Real.exp ((N : ℝ) * g θ)
      have heN_int : Integrable eN volume := Integrable.of_bound
        ((Real.measurable_exp.comp (hg_meas.const_mul (N : ℝ))).aestronglyMeasurable)
        (Real.exp (N : ℝ)) (Eventually.of_forall fun θ ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (by nlinarith [(hg_bnd θ).2, Nat.cast_nonneg (α := ℝ) N]))
      let B : Set I := {θ : I | (θ : ℝ) ≤ 1 / 2}
      let B₁ : Set I := {θ : I | (θ : ℝ) ≤ r}
      let B₂ : Set I := {θ : I | r < (θ : ℝ) ∧ (θ : ℝ) ≤ 1 / 2}
      have hB_meas : MeasurableSet B := measurableSet_le measurable_subtype_coe measurable_const
      have hB₁_meas : MeasurableSet B₁ := measurableSet_le measurable_subtype_coe measurable_const
      have hB₂_meas : MeasurableSet B₂ :=
        (measurableSet_lt measurable_const measurable_subtype_coe).inter hB_meas
      have hB_union : B = B₁ ∪ B₂ := by
        ext θ; simp only [B, B₁, B₂, mem_ofPred_eq, mem_union]; constructor
        · intro h; by_cases hr : (θ : ℝ) ≤ r
          · exact Or.inl hr
          · exact Or.inr ⟨lt_of_not_ge hr, h⟩
        · rintro (h | h); · linarith
          · exact h.2
      have hB_disj : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1
      let rI : I := ⟨r, ⟨hr_pos.le, by linarith⟩⟩
      have hB₁_eq : B₁ = Iic rI := rfl
      have hIB₁ : ∫ θ in B₁, eN θ ∂volume ≤ Real.exp (N : ℝ) * r := by
        calc ∫ θ in B₁, eN θ ∂volume
            ≤ ∫ _ in B₁, Real.exp (N : ℝ) ∂volume :=
              setIntegral_mono_on heN_int.integrableOn
                (integrableOn_const (hs := measure_ne_top volume B₁)) hB₁_meas fun θ _ ↦
                Real.exp_le_exp.mpr (by nlinarith [(hg_bnd θ).2, Nat.cast_nonneg (α := ℝ) N])
          _ = Real.exp (N : ℝ) * volume.real B₁ := by simp [Measure.real, mul_comm]
          _ = Real.exp (N : ℝ) * r := by
              rw [hB₁_eq, Measure.real, unitInterval.volume_Iic, ENNReal.toReal_ofReal hr_pos.le]
      have hB₂_le : ∀ θ ∈ B₂, eN θ ≤ Real.exp (N : ℝ) * r := by
        intro θ ⟨hθ_gt, hθ_le⟩
        have hθ_ne0 : (θ : ℝ) ≠ 0 := by linarith
        have hg_eq : g θ = 1 - (θ : ℝ) := by
          dsimp only [g]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hθ_ne0,
            ite_eq_left_iff.mpr fun h ↦ absurd hθ_le h]
        calc eN θ = Real.exp ((N : ℝ) * (1 - (θ : ℝ))) := by simp [eN, hg_eq]
          _ ≤ Real.exp ((N : ℝ) * (1 - r)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N))
          _ = Real.exp (N : ℝ) * Real.exp (-((N : ℝ) * r)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (N : ℝ) * r := mul_le_mul_of_nonneg_left hexp_Nr (Real.exp_pos _).le
      have hμB₂_le : volume.real B₂ ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ prob_le_one)
      have hIB₂ : ∫ θ in B₂, eN θ ∂volume ≤ Real.exp (N : ℝ) * r := by
        calc ∫ θ in B₂, eN θ ∂volume
            ≤ ∫ _ in B₂, (Real.exp (N : ℝ) * r) ∂volume :=
              setIntegral_mono_on heN_int.integrableOn
                (integrableOn_const (hs := measure_ne_top volume B₂)) hB₂_meas hB₂_le
          _ = (Real.exp (N : ℝ) * r) * volume.real B₂ := by simp [Measure.real, mul_comm]
          _ ≤ (Real.exp (N : ℝ) * r) * 1 := by gcongr
          _ = Real.exp (N : ℝ) * r := mul_one _
      have hIB : ∫ θ in B, eN θ ∂volume ≤ 2 * Real.exp (N : ℝ) * r := by
        rw [hB_union, setIntegral_union hB_disj hB₂_meas heN_int.integrableOn heN_int.integrableOn]
        linarith
      let loI : I := ⟨3 / 4 - r, ⟨by linarith, by linarith⟩⟩
      let hiI : I := ⟨3 / 4 + r, ⟨by linarith, by linarith⟩⟩
      let midI : I := ⟨3 / 4, by norm_num⟩
      let A : Set I := Icc loI hiI \ {midI}
      have hA_sub : A ⊆ Bᶜ := by
        intro θ hθ
        simp only [A, Set.mem_sdiff, B, mem_compl_iff, mem_ofPred_eq] at hθ ⊢
        have : (3 / 4 - r : ℝ) ≤ (θ : ℝ) := hθ.1.1
        linarith
      have hA_meas : MeasurableSet A :=
        measurableSet_Icc.diff (measurableSet_singleton midI)
      have hvolA : volume.real A = 2 * r := by
        rw [Measure.real, measure_sdiff_null (measure_singleton midI), unitInterval.volume_Icc,
          ENNReal.toReal_ofReal (by dsimp only [loI, hiI]; linarith)]
        dsimp only [loI, hiI]; ring
      have hIA_ge : 2 * Real.exp (-1) * Real.exp (N : ℝ) * r ≤ ∫ θ in A, eN θ ∂volume := by
        have hA_pt : ∀ θ ∈ A, Real.exp ((N : ℝ) - 1) ≤ eN θ := by
          intro θ hθ
          have hmemA := hθ
          simp only [A, Set.mem_sdiff] at hmemA
          have hθ_gt : (1 / 2 : ℝ) < (θ : ℝ) := by
            have : (3 / 4 - r : ℝ) ≤ (θ : ℝ) := hmemA.1.1; linarith
          have hθ_ne0 : (θ : ℝ) ≠ 0 := by linarith
          have hθ_ne34 : (θ : ℝ) ≠ 3 / 4 := fun h ↦ hmemA.2 (Subtype.ext h)
          have hg_eq : g θ = 1 - ((θ : ℝ) - 3 / 4) ^ 4 := by
            dsimp only [g]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hθ_ne0,
              ite_eq_right_iff.mpr fun h ↦ absurd h hθ_gt.not_ge,
              ite_eq_right_iff.mpr fun h ↦ absurd h hθ_ne34]
          have habs_le : |(θ : ℝ) - 3 / 4| ≤ r := by
            rw [abs_le]; constructor
            · have : (3 / 4 - r : ℝ) ≤ (θ : ℝ) := hmemA.1.1; linarith
            · have : (θ : ℝ) ≤ (3 / 4 + r : ℝ) := hmemA.1.2; linarith
          have hpow_le : ((θ : ℝ) - 3 / 4) ^ 4 ≤ r ^ 4 := by
            have hsq : ((θ : ℝ) - 3 / 4) ^ 2 ≤ r ^ 2 := by
              have : ((θ : ℝ) - 3 / 4) ^ 2 = |(θ : ℝ) - 3 / 4| ^ 2 := (sq_abs _).symm
              nlinarith [abs_nonneg ((θ : ℝ) - 3 / 4)]
            have : ((θ : ℝ) - 3 / 4) ^ 4 = (((θ : ℝ) - 3 / 4) ^ 2) ^ 2 := by ring
            have : r ^ 4 = (r ^ 2) ^ 2 := by ring
            nlinarith [sq_nonneg ((θ : ℝ) - 3 / 4), sq_nonneg r]
          calc Real.exp ((N : ℝ) - 1)
              ≤ Real.exp ((N : ℝ) * (1 - r ^ 4)) :=
                Real.exp_le_exp.mpr (by linarith [show (N : ℝ) * (1 - r ^ 4) =
                  (N : ℝ) - (N : ℝ) * r ^ 4 by ring])
            _ ≤ Real.exp ((N : ℝ) * g θ) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hg_eq])
                  (Nat.cast_nonneg N))
        calc 2 * Real.exp (-1) * Real.exp (N : ℝ) * r
            = Real.exp ((N : ℝ) - 1) * volume.real A := by
              rw [hvolA, sub_eq_add_neg, Real.exp_add]; ring
          _ = ∫ _ in A, Real.exp ((N : ℝ) - 1) ∂volume := by simp [Measure.real, mul_comm]
          _ ≤ ∫ θ in A, eN θ ∂volume :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ne_top volume A))
                heN_int.integrableOn hA_meas hA_pt
      have hIBc_ge : 2 * Real.exp (-1) * Real.exp (N : ℝ) * r ≤ ∫ θ in Bᶜ, eN θ ∂volume :=
        hIA_ge.trans (setIntegral_mono_set heN_int.integrableOn
          (ae_restrict_of_ae (Eventually.of_forall fun θ ↦ (Real.exp_pos _).le))
          (Eventually.of_forall hA_sub))
      have hIBc_pos : 0 < ∫ θ in Bᶜ, eN θ ∂volume := by
        have : 0 < 2 * Real.exp (-1) * Real.exp (N : ℝ) * r := by positivity
        linarith
      have hIB_le_IBc : ∫ θ in B, eN θ ∂volume ≤ Real.exp 1 * ∫ θ in Bᶜ, eN θ ∂volume := by
        calc ∫ θ in B, eN θ ∂volume
            ≤ 2 * Real.exp (N : ℝ) * r := hIB
          _ = Real.exp 1 * (2 * Real.exp (-1) * Real.exp (N : ℝ) * r) := by
              have : Real.exp 1 * Real.exp (-1) = 1 := by
                rw [← Real.exp_add]; simp
              calc 2 * Real.exp (N : ℝ) * r
                  = 2 * (Real.exp 1 * Real.exp (-1)) * Real.exp (N : ℝ) * r := by rw [this, mul_one]
                _ = Real.exp 1 * (2 * Real.exp (-1) * Real.exp (N : ℝ) * r) := by ring
          _ ≤ Real.exp 1 * ∫ θ in Bᶜ, eN θ ∂volume :=
              mul_le_mul_of_nonneg_left hIBc_ge (Real.exp_pos 1).le
      have hden_le : ∫ θ : I, eN θ ∂volume ≤ (Real.exp 1 + 1) * ∫ θ in Bᶜ, eN θ ∂volume := by
        rw [← integral_add_compl hB_meas heN_int]
        linarith
      have hfeN_int : Integrable (fun θ : I ↦ f θ * eN θ) volume := by
        simpa [mul_comm] using heN_int.bdd_mul continuous_subtype_val.aestronglyMeasurable
          (Eventually.of_forall fun θ : I ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg θ.2.1]; exact θ.2.2)
      have hnum_ge : (1 / 2 : ℝ) * ∫ θ in Bᶜ, eN θ ∂volume ≤
          ∫ θ : I, f θ * eN θ ∂volume := by
        rw [← integral_add_compl hB_meas hfeN_int]
        have hB_nn : 0 ≤ ∫ θ in B, f θ * eN θ ∂volume :=
          setIntegral_nonneg hB_meas fun θ _ ↦ mul_nonneg θ.2.1 (Real.exp_pos _).le
        have hBc_ge : (1 / 2 : ℝ) * ∫ θ in Bᶜ, eN θ ∂volume ≤ ∫ θ in Bᶜ, f θ * eN θ ∂volume := by
          calc (1 / 2 : ℝ) * ∫ θ in Bᶜ, eN θ ∂volume
              = ∫ θ in Bᶜ, (1 / 2 : ℝ) * eN θ ∂volume := (integral_const_mul _ _).symm
            _ ≤ ∫ θ in Bᶜ, f θ * eN θ ∂volume :=
                setIntegral_mono_on (heN_int.integrableOn.const_mul _) hfeN_int.integrableOn
                  hB_meas.compl fun θ hθ ↦ by
                  simp only [B, mem_compl_iff, mem_ofPred_eq, not_le] at hθ
                  exact mul_le_mul_of_nonneg_right hθ.le (Real.exp_pos _).le
        linarith
      have hden_pos : 0 < ∫ θ : I, eN θ ∂volume := by
        rw [← integral_add_compl hB_meas heN_int]
        have hB_nn : 0 ≤ ∫ θ in B, eN θ ∂volume :=
          setIntegral_nonneg hB_meas fun _ _ ↦ (Real.exp_pos _).le
        linarith
      have hnum_nn : 0 ≤ ∫ θ : I, f θ * eN θ ∂volume :=
        le_trans (mul_nonneg (by norm_num) hIBc_pos.le) hnum_ge
      calc (1 / (2 * (Real.exp 1 + 1)) : ℝ)
          = ((1 / 2 : ℝ) * ∫ θ in Bᶜ, eN θ ∂volume) /
              ((Real.exp 1 + 1) * ∫ θ in Bᶜ, eN θ ∂volume) := by
            field_simp
        _ ≤ (∫ θ : I, f θ * eN θ ∂volume) / (∫ θ : I, eN θ ∂volume) :=
            div_le_div₀ hnum_nn hnum_ge hden_pos hden_le
    have hlim_ge := ge_of_tendsto hlim hlow
    have : 0 < (1 / (2 * (Real.exp 1 + 1)) : ℝ) := by positivity
    linarith

/-- **Theorem 2 (`\label{theo:unique}`, support-localized version)**: if `m_N > 0` on `supp(μ)`
eventually, `scaledLogMean N (m N)` converges uniformly on `supp(μ)` to a continuous function `h`
attaining its strict global maximum on `supp(μ)` at `θ* ∈ supp(μ)`, and `supp(μ)` is nontrivial,
then there is emerging dominance at `{θ*}` with weight `1`. -/
theorem emergingDominance_of_unique_max_on_support {Ξ : Type*} [MetricSpace Ξ] [CompactSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (m : ℕ → Ξ → ℝ) (h : Ξ → ℝ)
    (hm : ∀ᶠ N in atTop, AEMeasurable (m N) μ ∧ ∀ θ ∈ Measure.support μ, 0 < m N θ)
    (hunif : TendstoUniformlyOn (fun N ↦ scaledLogMean N (m N)) h atTop (Measure.support μ))
    (hcont : ContinuousOn h (Measure.support μ))
    (θStar : Ξ) (hmem : θStar ∈ Measure.support μ)
    (hnontriv : (Measure.support μ).Nontrivial)
    (hmax : ∀ θ ∈ Measure.support μ, θ ≠ θStar → h θ < h θStar) :
    IsEmergingDominance μ m (fun _ : Fin 1 ↦ θStar) (fun _ ↦ 1) := by
  have hsupp_ae : ∀ᵐ θ ∂μ, θ ∈ Measure.support μ := Measure.support_mem_ae (μ := μ)
  have hsupp_compl : μ (Measure.support μ)ᶜ = 0 := Measure.support_mem_ae (μ := μ)
  have hmeas_gN : ∀ᶠ N in atTop, AEMeasurable (scaledLogMean N (m N)) μ := by
    filter_upwards [hm] with N ⟨hmeasN, _⟩
    have hrew : scaledLogMean N (m N) = fun θ ↦ (N : ℝ)⁻¹ * Real.log (m N θ) := by
      ext θ; rw [scaledLogMean_apply]
    rw [hrew]
    exact (Real.measurable_log.comp_aemeasurable hmeasN).const_mul ((N : ℝ)⁻¹)
  have hlim_exp := tendsto_occupationProbMeasure_exp_of_unique_max_on_support
    μ (fun N ↦ scaledLogMean N (m N)) h hmeas_gN hunif hcont θStar hmem hmax
  have heq_ae : ∀ᶠ N : ℕ in atTop,
      (fun θ ↦ Real.exp ((N : ℝ) * scaledLogMean N (m N) θ)) =ᵐ[μ] m N := by
    filter_upwards [eventually_ge_atTop 1, hm] with N hN1 ⟨_, hposN⟩
    filter_upwards [hsupp_ae] with θ hθ_supp
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [scaledLogMean_apply, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul,
      Real.exp_log (hposN θ hθ_supp)]
  have hsupp_comp : IsCompact (Measure.support μ) := μ.isClosed_support.isCompact
  obtain ⟨Mh, hMh⟩ := hsupp_comp.bddAbove_image hcont
  have hunif_1 : ∀ᶠ N in atTop,
      ∀ θ ∈ Measure.support μ, |scaledLogMean N (m N) θ - h θ| ≤ 1 := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    exact (hunif 1 zero_lt_one).mono fun N hN θ hθ ↦ by
      have h := hN θ hθ
      rw [Real.dist_eq, abs_sub_comm] at h
      exact h.le
  have hm_well : ∀ᶠ N in atTop, Integrable (m N) μ ∧ (0 ≤ᵐ[μ] m N) ∧ 0 < ∫ θ, m N θ ∂μ := by
    filter_upwards [hm, hmeas_gN, hunif_1, heq_ae] with N ⟨_, hposN⟩ hmeas_g hunifN haeN
    have hint_exp : Integrable (fun θ ↦ Real.exp ((N : ℝ) * scaledLogMean N (m N) θ)) μ := by
      refine Integrable.of_bound ((Real.measurable_exp.comp_aemeasurable
        (hmeas_g.const_mul (N : ℝ))).aestronglyMeasurable) (Real.exp ((N : ℝ) * (Mh + 1))) ?_
      filter_upwards [hsupp_ae] with θ hθ_supp
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hgN : scaledLogMean N (m N) θ ≤ Mh + 1 := by
        have := (abs_le.mp (hunifN θ hθ_supp)).2
        have := hMh ⟨θ, hθ_supp, rfl⟩
        linarith
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgN (Nat.cast_nonneg N))
    have hintN : Integrable (m N) μ := hint_exp.congr haeN
    have hnnN : 0 ≤ᵐ[μ] m N := by
      filter_upwards [hsupp_ae] with θ hθ_supp
      exact (hposN θ hθ_supp).le
    have hpos_int : 0 < ∫ θ, m N θ ∂μ := by
      refine (integral_pos_iff_support_of_nonneg_ae hnnN hintN).mpr ?_
      have hsub_supp : Measure.support μ ⊆ Function.support (m N) := fun θ hθ ↦
        Function.mem_support.mpr (hposN θ hθ).ne'
      have hμ_supp : 0 < μ (Measure.support μ) := by
        by_contra h0
        rw [not_lt, nonpos_iff_eq_zero] at h0
        have huniv0 : μ Set.univ = 0 := by
          rw [← Set.union_compl_self (Measure.support μ)]
          exact le_antisymm ((measure_union_le _ _).trans (by simp [h0, hsupp_compl])) bot_le
        exact IsProbabilityMeasure.ne_zero μ (Measure.measure_univ_eq_zero.mp huniv0)
      exact lt_of_lt_of_le hμ_supp (measure_mono hsub_supp)
    exact ⟨hintN, hnnN, hpos_int⟩
  have hlim_m : Tendsto (fun N ↦ occupationProbMeasure μ (m N)) atTop
      (𝓝 (diracMixtureProbMeasure (fun _ : Fin 1 ↦ θStar) (fun _ ↦ 1)
        (fun _ ↦ zero_le_one) (by simp))) := by
    refine hlim_exp.congr' ?_
    filter_upwards [hm_well, heq_ae] with N ⟨hintN, hnnN, hposN⟩ haeN
    have hint_exp : Integrable (fun θ ↦ Real.exp ((N : ℝ) * scaledLogMean N (m N) θ)) μ :=
      hintN.congr haeN.symm
    have hnn_exp : 0 ≤ᵐ[μ] fun θ ↦ Real.exp ((N : ℝ) * scaledLogMean N (m N) θ) :=
      Eventually.of_forall fun θ ↦ (Real.exp_pos _).le
    have hpos_exp : 0 < ∫ θ, Real.exp ((N : ℝ) * scaledLogMean N (m N) θ) ∂μ := by
      rw [integral_congr_ae haeN]; exact hposN
    apply ProbabilityMeasure.toMeasure_injective
    rw [coe_occupationProbMeasure_of_pos μ hint_exp hnn_exp hpos_exp,
      coe_occupationProbMeasure_of_pos μ hintN hnnN hposN,
      occupationMeasure_def, occupationMeasure_def, integral_congr_ae haeN]
    congr 1
    exact withDensity_congr_ae (haeN.mono fun θ hθ ↦ congrArg ENNReal.ofReal hθ)
  rw [isEmergingDominance_iff]
  refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, ?_, fun _ ↦ zero_lt_one, by simp, hm_well, hlim_m⟩
  refine ⟨by rintro _ ⟨i, rfl⟩; fin_cases i; exact hmem, ?_⟩
  rw [Set.not_subset]
  obtain ⟨θ', hθ'_supp, hθ'_ne⟩ := hnontriv.exists_ne θStar
  exact ⟨θ', hθ'_supp, by rintro ⟨i, rfl⟩; fin_cases i; exact hθ'_ne rfl⟩

/-- **Theorem 2 (`\label{theo:unique}`, global version, lines 452–458)**: if `m_N` are continuous
and strictly positive, `h_N(θ) = N⁻¹ log(m_N(θ))` converges uniformly on `Ξ` to `h`, and
`θ* ∈ supp(μ)` is the unique global maximizer of `h` on `Ξ` with `supp(μ)` nontrivial, then there
is emerging dominance at `{θ*}` with weight `1`. -/
theorem emergingDominance_of_unique_max {Ξ : Type*} [MetricSpace Ξ] [CompactSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (m : ℕ → Ξ → ℝ) (h : Ξ → ℝ)
    (hm_cont : ∀ N, Continuous (m N))
    (hm_pos : ∀ᶠ N in atTop, ∀ θ, 0 < m N θ)
    (hunif : TendstoUniformly (fun N ↦ scaledLogMean N (m N)) h atTop)
    (θStar : Ξ) (hmem : θStar ∈ Measure.support μ)
    (hnontriv : (Measure.support μ).Nontrivial)
    (hmax : ∀ θ, θ ≠ θStar → h θ < h θStar) :
    IsEmergingDominance μ m (fun _ : Fin 1 ↦ θStar) (fun _ ↦ 1) := by
  have hcont_h : Continuous h := by
    refine hunif.continuous (Filter.Eventually.frequently ?_)
    filter_upwards [hm_pos] with N hposN
    have hrew : scaledLogMean N (m N) = fun θ ↦ (N : ℝ)⁻¹ * Real.log (m N θ) := by
      ext θ; rw [scaledLogMean_apply]
    rw [hrew]
    exact continuous_const.mul ((hm_cont N).log fun θ ↦ (hposN θ).ne')
  have hm : ∀ᶠ N in atTop, AEMeasurable (m N) μ ∧ ∀ θ ∈ Measure.support μ, 0 < m N θ :=
    hm_pos.mono fun N hposN ↦ ⟨(hm_cont N).aemeasurable, fun θ _ ↦ hposN θ⟩
  exact emergingDominance_of_unique_max_on_support μ m h hm
    (hunif.tendstoUniformlyOn (s := Measure.support μ)) hcont_h.continuousOn
    θStar hmem hnontriv (fun θ _ hne ↦ hmax θ hne)

end LaplaceAndUniqueMax

/-! ### Theorem 4 (`\label{th:nodominance}`): Monotone Rescaling Non-Dominance & Concentration -/

section MonotoneRescaling

private lemma occupationMeasure_div_const {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) {m : Ξ → ℝ} (hnn : 0 ≤ᵐ[μ] m) {c : ℝ} (hc : 0 < c) :
    occupationMeasure μ (fun θ ↦ m θ / c) = occupationMeasure μ m := by
  rw [occupationMeasure_def, occupationMeasure_def, integral_div,
    ENNReal.ofReal_div_of_pos hc, ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
      (Or.inl (ENNReal.ofReal_pos.mpr hc).ne'), div_eq_mul_inv]
  have hwd : μ.withDensity (fun θ ↦ ENNReal.ofReal (m θ / c)) =
      (ENNReal.ofReal c)⁻¹ • μ.withDensity (fun θ ↦ ENNReal.ofReal (m θ)) := by
    rw [← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne')]
    refine withDensity_congr_ae ?_
    filter_upwards [hnn] with θ hθ
    rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
      ENNReal.ofReal_inv_of_pos hc]
  rw [hwd, smul_smul, mul_comm (ENNReal.ofReal c), mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top, mul_one]

private lemma integral_pos_of_ae_pos {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] {mBar : Ξ → ℝ}
    (hmBar_pos : ∀ᵐ θ ∂μ, 0 < mBar θ) (hmBar_int : Integrable mBar μ) :
    0 < ∫ θ, mBar θ ∂μ := by
  have hmBar_nn : 0 ≤ᵐ[μ] mBar := hmBar_pos.mono fun _ h ↦ h.le
  refine (integral_pos_iff_support_of_nonneg_ae hmBar_nn hmBar_int).mpr ?_
  have hae_univ : {θ | 0 < mBar θ} ⊆ Function.support mBar := fun _ hθ ↦
    Function.mem_support.mpr hθ.ne'
  have hcompl : μ {θ | 0 < mBar θ}ᶜ = 0 := by
    rw [ae_iff] at hmBar_pos; convert hmBar_pos using 2
  have hpos_set : 0 < μ {θ | 0 < mBar θ} := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    have huniv0 : μ Set.univ = 0 := by
      rw [← Set.union_compl_self {θ | 0 < mBar θ}]
      exact le_antisymm ((measure_union_le _ _).trans (by simp [h0, hcompl])) bot_le
    exact IsProbabilityMeasure.ne_zero μ (Measure.measure_univ_eq_zero.mp huniv0)
  exact lt_of_lt_of_le hpos_set (measure_mono hae_univ)

/-- **Theorem 4 (`\label{th:nodominance}`, setwise convergence, lines 543–548)**: if there exists
`(a_N)` with `a_N > 0` eventually such that `m_N / a_N` converges monotonically `μ`-a.e. to an
integrable strictly positive limit `m̄`, then for every measurable set `A`,
`P̂_N(A) → (∫_A m̄ dμ) / (∫ m̄ dμ)`. -/
theorem tendsto_occupationMeasure_of_monotone_div {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (m : ℕ → Ξ → ℝ) (a : ℕ → ℝ) (mBar : Ξ → ℝ)
    (ha : ∀ᶠ N in atTop, 0 < a N) (hm_meas : ∀ N, AEMeasurable (m N) μ)
    (hm_nn : ∀ N, 0 ≤ᵐ[μ] m N) (hmono : ∀ᵐ θ ∂μ, Monotone (fun N ↦ m N θ / a N))
    (htendsto : ∀ᵐ θ ∂μ, Tendsto (fun N ↦ m N θ / a N) atTop (𝓝 (mBar θ)))
    (hmBar_pos : ∀ᵐ θ ∂μ, 0 < mBar θ) (hmBar_int : Integrable mBar μ) :
    ∀ {A : Set Ξ}, MeasurableSet A →
      Tendsto (fun N ↦ (occupationMeasure μ (m N)).real A) atTop
        (𝓝 ((occupationMeasure μ mBar).real A)) := by
  intro A hA
  let f : ℕ → Ξ → ℝ := fun N θ ↦ m N θ / a N
  have hf_meas : ∀ N, AEStronglyMeasurable (f N) μ := fun N ↦
    ((hm_meas N).div_const (a N)).aestronglyMeasurable
  have hf_nn : ∀ᶠ N in atTop, 0 ≤ᵐ[μ] f N := by
    filter_upwards [ha] with N hN; filter_upwards [hm_nn N] with θ hθ; exact div_nonneg hθ hN.le
  have hf_le_mBar : ∀ᵐ θ ∂μ, ∀ N, f N θ ≤ mBar θ := by
    filter_upwards [hmono, htendsto] with θ hmon hlim N; exact hmon.ge_of_tendsto hlim N
  have hf_bnd : ∀ᶠ N in atTop, ∀ᵐ θ ∂μ, ‖f N θ‖ ≤ mBar θ := by
    filter_upwards [hf_nn] with N hNnn
    filter_upwards [hNnn, hf_le_mBar] with θ hnnθ hleθ
    rw [Real.norm_eq_abs, abs_of_nonneg hnnθ]; exact hleθ N
  have hmBar_nn : 0 ≤ᵐ[μ] mBar := hmBar_pos.mono fun _ h ↦ h.le
  have hmBar_pos_int : 0 < ∫ θ, mBar θ ∂μ := integral_pos_of_ae_pos μ hmBar_pos hmBar_int
  have hlim_tot : Tendsto (fun N ↦ ∫ θ, f N θ ∂μ) atTop (𝓝 (∫ θ, mBar θ ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence mBar
      (Eventually.of_forall hf_meas) hf_bnd hmBar_int htendsto
  have hlim_A : Tendsto (fun N ↦ ∫ θ in A, f N θ ∂μ) atTop (𝓝 (∫ θ in A, mBar θ ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence mBar
      (Eventually.of_forall fun N ↦ (hf_meas N).restrict)
      (hf_bnd.mono fun _ h ↦ ae_restrict_of_ae h)
      hmBar_int.integrableOn (ae_restrict_of_ae htendsto)
  have hlim_div : Tendsto (fun N ↦ (∫ θ in A, f N θ ∂μ) / (∫ θ, f N θ ∂μ)) atTop
      (𝓝 ((∫ θ in A, mBar θ ∂μ) / (∫ θ, mBar θ ∂μ))) :=
    hlim_A.div hlim_tot hmBar_pos_int.ne'
  have hf_int_pos : ∀ᶠ N in atTop, 0 < ∫ θ, f N θ ∂μ :=
    (tendsto_order.1 hlim_tot).1 0 hmBar_pos_int
  rw [occupationMeasure_real_apply hmBar_int hmBar_nn hmBar_pos_int hA]
  refine hlim_div.congr' ?_
  filter_upwards [ha, hf_nn, hf_bnd, hf_int_pos] with N haN _ hfN_bnd hpos_f
  have hint_f : Integrable (f N) μ := hmBar_int.mono' (hf_meas N) hfN_bnd
  have hm_eq : m N = fun θ ↦ a N * f N θ := by ext θ; dsimp only [f]; rw [mul_div_cancel₀ _ haN.ne']
  have hint_m : Integrable (m N) μ := by rw [hm_eq]; exact hint_f.const_mul (a N)
  have hpos_m : 0 < ∫ θ, m N θ ∂μ := by rw [hm_eq, integral_const_mul]; exact mul_pos haN hpos_f
  rw [occupationMeasure_real_apply hint_m (hm_nn N) hpos_m hA, hm_eq,
    integral_const_mul, integral_const_mul, mul_div_mul_left _ _ haN.ne']

/-- Weak convergence in `ProbabilityMeasure Ξ` for **Theorem 4 (`\label{th:nodominance}`)**:
when `m_N / a_N ↑ m̄` `μ`-a.e. with `0 < m̄` a.e. and `Integrable m̄ μ`, the occupation probability
measures `P̂_N` converge weakly to `(m̄ / ∫ m̄ dμ) μ`. -/
theorem tendsto_occupationProbMeasure_of_monotone_div {Ξ : Type*} [TopologicalSpace Ξ]
    [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (m : ℕ → Ξ → ℝ) (a : ℕ → ℝ) (mBar : Ξ → ℝ)
    (ha : ∀ᶠ N in atTop, 0 < a N) (hm_meas : ∀ N, AEMeasurable (m N) μ)
    (hm_nn : ∀ N, 0 ≤ᵐ[μ] m N) (hmono : ∀ᵐ θ ∂μ, Monotone (fun N ↦ m N θ / a N))
    (htendsto : ∀ᵐ θ ∂μ, Tendsto (fun N ↦ m N θ / a N) atTop (𝓝 (mBar θ)))
    (hmBar_pos : ∀ᵐ θ ∂μ, 0 < mBar θ) (hmBar_int : Integrable mBar μ) :
    Tendsto (fun N ↦ occupationProbMeasure μ (m N)) atTop
      (𝓝 (occupationProbMeasure μ mBar)) := by
  let f : ℕ → Ξ → ℝ := fun N θ ↦ m N θ / a N
  have hf_meas : ∀ N, AEStronglyMeasurable (f N) μ := fun N ↦
    ((hm_meas N).div_const (a N)).aestronglyMeasurable
  have hf_nn : ∀ᶠ N in atTop, 0 ≤ᵐ[μ] f N := by
    filter_upwards [ha] with N hN; filter_upwards [hm_nn N] with θ hθ; exact div_nonneg hθ hN.le
  have hf_le_mBar : ∀ᵐ θ ∂μ, ∀ N, f N θ ≤ mBar θ := by
    filter_upwards [hmono, htendsto] with θ hmon hlim N; exact hmon.ge_of_tendsto hlim N
  have hf_bnd : ∀ᶠ N in atTop, ∀ᵐ θ ∂μ, ‖f N θ‖ ≤ mBar θ := by
    filter_upwards [hf_nn] with N hNnn
    filter_upwards [hNnn, hf_le_mBar] with θ hnnθ hleθ
    rw [Real.norm_eq_abs, abs_of_nonneg hnnθ]; exact hleθ N
  have hmBar_nn : 0 ≤ᵐ[μ] mBar := hmBar_pos.mono fun _ h ↦ h.le
  have hmBar_pos_int : 0 < ∫ θ, mBar θ ∂μ := integral_pos_of_ae_pos μ hmBar_pos hmBar_int
  have hlim_tot : Tendsto (fun N ↦ ∫ θ, f N θ ∂μ) atTop (𝓝 (∫ θ, mBar θ ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence mBar
      (Eventually.of_forall hf_meas) hf_bnd hmBar_int htendsto
  have hf_int_pos : ∀ᶠ N in atTop, 0 < ∫ θ, f N θ ∂μ :=
    (tendsto_order.1 hlim_tot).1 0 hmBar_pos_int
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have hgmBar_eq : ∫ θ, g θ ∂(occupationProbMeasure μ mBar : Measure Ξ) =
      (∫ θ, g θ * mBar θ ∂μ) / (∫ θ, mBar θ ∂μ) := by
    rw [coe_occupationProbMeasure_of_pos μ hmBar_int hmBar_nn hmBar_pos_int,
      occupationMeasure_def, integral_smul_measure,
      integral_withDensity_eq_integral_toReal_smul₀ (f := fun θ ↦ ENNReal.ofReal (mBar θ))
        (ENNReal.measurable_ofReal.comp_aemeasurable hmBar_int.aemeasurable)
        (by filter_upwards [hmBar_nn] with θ _; simp)]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hmBar_pos_int.le, smul_eq_mul,
      inv_mul_eq_div]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hmBar_nn] with θ hθ; rw [ENNReal.toReal_ofReal hθ, mul_comm]
  rw [hgmBar_eq]
  have hlim_num : Tendsto (fun N ↦ ∫ θ, g θ * f N θ ∂μ) atTop (𝓝 (∫ θ, g θ * mBar θ ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun θ ↦ ‖g‖ * mBar θ)
      (Eventually.of_forall fun N ↦ (g.continuous.aemeasurable.mul
        ((hm_meas N).div_const (a N))).aestronglyMeasurable)
      ?_ (hmBar_int.const_mul ‖g‖) ?_
    · filter_upwards [hf_nn, hf_bnd] with N hfN_nn hfN_bnd
      filter_upwards [hfN_nn, hfN_bnd] with θ hnnθ hbndθ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnnθ]
      rw [Real.norm_eq_abs, abs_of_nonneg hnnθ] at hbndθ
      exact mul_le_mul (g.norm_coe_le_norm θ) hbndθ hnnθ (norm_nonneg g)
    · filter_upwards [htendsto] with θ hθ; exact hθ.const_mul (g θ)
  have hlim_div : Tendsto (fun N ↦ (∫ θ, g θ * f N θ ∂μ) / (∫ θ, f N θ ∂μ)) atTop
      (𝓝 ((∫ θ, g θ * mBar θ ∂μ) / (∫ θ, mBar θ ∂μ))) :=
    hlim_num.div hlim_tot hmBar_pos_int.ne'
  refine hlim_div.congr' ?_
  filter_upwards [ha, hf_nn, hf_bnd, hf_int_pos] with N haN hfN_nn hfN_bnd hpos_f
  have hint_f : Integrable (f N) μ := hmBar_int.mono' (hf_meas N) hfN_bnd
  have hm_eq : m N = fun θ ↦ a N * f N θ := by ext θ; dsimp only [f]; rw [mul_div_cancel₀ _ haN.ne']
  have hint_m : Integrable (m N) μ := by rw [hm_eq]; exact hint_f.const_mul (a N)
  have hpos_m : 0 < ∫ θ, m N θ ∂μ := by rw [hm_eq, integral_const_mul]; exact mul_pos haN hpos_f
  rw [coe_occupationProbMeasure_of_pos μ hint_m (hm_nn N) hpos_m,
    ← occupationMeasure_div_const μ (hm_nn N) haN]
  symm
  change ∫ θ, g θ ∂(occupationMeasure μ (f N)) = (∫ θ, g θ * f N θ ∂μ) / ∫ θ, f N θ ∂μ
  rw [occupationMeasure_def, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul₀ (f := fun θ ↦ ENNReal.ofReal (f N θ))
      (ENNReal.measurable_ofReal.comp_aemeasurable hint_f.aemeasurable)
      (by filter_upwards [hfN_nn] with θ _; simp)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos_f.le, smul_eq_mul, inv_mul_eq_div]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [hfN_nn] with θ hθ; rw [ENNReal.toReal_ofReal hθ, mul_comm]

/-- **Theorem 4 (`\label{th:nodominance}`, non-dominance conclusion)**: when `supp(μ)` is
infinite and `m_N / a_N ↑ m̄` `μ`-a.e. with `0 < m̄` a.e. and `Integrable m̄ μ`, there is no
emerging dominance at any finite subset `{θ*_1, …, θ*_K}`. -/
theorem not_isEmergingDominance_of_monotone_div {Ξ : Type*} [MetricSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (hsupp_inf : (Measure.support μ).Infinite)
    (m : ℕ → Ξ → ℝ) (a : ℕ → ℝ) (mBar : Ξ → ℝ)
    (ha : ∀ᶠ N in atTop, 0 < a N) (hm_meas : ∀ N, AEMeasurable (m N) μ)
    (hm_nn : ∀ N, 0 ≤ᵐ[μ] m N) (hmono : ∀ᵐ θ ∂μ, Monotone (fun N ↦ m N θ / a N))
    (htendsto : ∀ᵐ θ ∂μ, Tendsto (fun N ↦ m N θ / a N) atTop (𝓝 (mBar θ)))
    (hmBar_pos : ∀ᵐ θ ∂μ, 0 < mBar θ) (hmBar_int : Integrable mBar μ)
    {K : ℕ} (θStar : Fin K → Ξ) (w : Fin K → ℝ) :
    ¬ IsEmergingDominance μ m θStar w := by
  rw [isEmergingDominance_iff]
  rintro ⟨_, _, hw_pos, hw_sum, _, hlim⟩
  have hlim' := tendsto_occupationProbMeasure_of_monotone_div μ m a mBar ha hm_meas hm_nn
    hmono htendsto hmBar_pos hmBar_int
  have heq_prob : occupationProbMeasure μ mBar =
      diracMixtureProbMeasure θStar w (fun i ↦ (hw_pos i).le) hw_sum :=
    tendsto_nhds_unique hlim' hlim
  have hmBar_nn : 0 ≤ᵐ[μ] mBar := hmBar_pos.mono fun _ h ↦ h.le
  have hmBar_pos_int : 0 < ∫ θ, mBar θ ∂μ := integral_pos_of_ae_pos μ hmBar_pos hmBar_int
  have heq_meas : occupationMeasure μ mBar = diracMixtureMeasure θStar w := by
    have hcoe := congrArg (fun P : ProbabilityMeasure Ξ ↦ (P : Measure Ξ)) heq_prob
    simpa [coe_occupationProbMeasure_of_pos μ hmBar_int hmBar_nn hmBar_pos_int] using hcoe
  have hdiff_inf : (Measure.support μ \ Set.range θStar).Infinite :=
    hsupp_inf.sdiff (Set.finite_range θStar)
  obtain ⟨θ₀, hθ₀_supp, hθ₀_notMem⟩ := hdiff_inf.nonempty
  let U : Set Ξ := (Set.range θStar)ᶜ
  have hU_open : IsOpen U := (Set.finite_range θStar).isClosed.isOpen_compl
  have hμU_pos : 0 < μ U :=
    (Measure.support_eq_forall_isOpen (μ := μ) ▸ hθ₀_supp) U hθ₀_notMem hU_open
  have hdirac_U : diracMixtureMeasure θStar w U = 0 := by
    rw [diracMixtureMeasure_def]
    have hsum : ∀ s : Finset (Fin K),
        (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (θStar i)) U = 0 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, add_apply, ih, add_zero, smul_apply,
          Measure.dirac_apply' _ hU_open.measurableSet]
        have hnot : θStar i ∉ U := fun h ↦ h ⟨i, rfl⟩
        simp [hnot]
    exact hsum Finset.univ
  have hocc_U : 0 < occupationMeasure μ mBar U := by
    rw [occupationMeasure_def, smul_apply, smul_eq_mul,
      withDensity_apply _ hU_open.measurableSet]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) ?_
    have hf_ae : AEMeasurable (fun θ ↦ ENNReal.ofReal (mBar θ)) (μ.restrict U) :=
      (ENNReal.measurable_ofReal.comp_aemeasurable hmBar_int.aemeasurable).restrict
    rw [lintegral_congr_ae hf_ae.ae_eq_mk]
    refine ((lintegral_pos_iff_support hf_ae.measurable_mk).mpr ?_).ne'
    have hmk_aeU : (μ.restrict U) {θ | ENNReal.ofReal (mBar θ) ≠ hf_ae.mk _ θ} = 0 :=
      ae_iff.mp hf_ae.ae_eq_mk
    have hpos_aeU : (μ.restrict U) {θ | ¬ 0 < mBar θ} = 0 :=
      ae_iff.mp (ae_restrict_of_ae hmBar_pos)
    have hsub_U : U ⊆
        (Function.support (hf_ae.mk _) ∩ U) ∪
          ({θ | ENNReal.ofReal (mBar θ) ≠ hf_ae.mk _ θ} ∩ U) ∪
          ({θ | ¬ 0 < mBar θ} ∩ U) := by
      intro θ hUθ
      by_cases hp : 0 < mBar θ
      · by_cases heq : ENNReal.ofReal (mBar θ) = hf_ae.mk _ θ
        · exact Or.inl (Or.inl ⟨Function.mem_support.mpr (heq ▸ (ENNReal.ofReal_pos.mpr hp).ne'),
            hUθ⟩)
        · exact Or.inl (Or.inr ⟨heq, hUθ⟩)
      · exact Or.inr ⟨hp, hUθ⟩
    rw [Measure.restrict_apply' hU_open.measurableSet]
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    have h1 : μ ({θ | ENNReal.ofReal (mBar θ) ≠ hf_ae.mk _ θ} ∩ U) = 0 := by
      rwa [Measure.restrict_apply' hU_open.measurableSet] at hmk_aeU
    have h2 : μ ({θ | ¬ 0 < mBar θ} ∩ U) = 0 := by
      rwa [Measure.restrict_apply' hU_open.measurableSet] at hpos_aeU
    simp only [not_lt] at h2
    have h12 : μ ((Function.support (hf_ae.mk _) ∩ U) ∪
        ({θ | ENNReal.ofReal (mBar θ) ≠ hf_ae.mk _ θ} ∩ U)) = 0 :=
      le_antisymm ((measure_union_le _ _).trans (by simp [h0, h1])) bot_le
    have hU0 : μ U = 0 :=
      le_antisymm ((measure_mono hsub_U).trans ((measure_union_le _ _).trans
        (by simp [h12, h2]))) bot_le
    exact hμU_pos.ne' hU0
  rw [heq_meas, hdirac_U] at hocc_U
  exact lt_irrefl 0 hocc_U

private lemma tendsto_setIntegral_div_atTop_of_lintegral_top {Ξ : Type*} [TopologicalSpace Ξ]
    [SecondCountableTopology Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    (μ : Measure Ξ)
    (m : ℕ → Ξ → ℝ) (a : ℕ → ℝ) (mBar : Ξ → ℝ≥0∞)
    (ha : ∀ᶠ N in atTop, 0 < a N)
    (hm_well : ∀ᶠ N in atTop, Integrable (m N) μ ∧ (0 ≤ᵐ[μ] m N))
    (hmono : ∀ θ ∈ Measure.support μ, Monotone (fun N ↦ ENNReal.ofReal (m N θ / a N)))
    (htendsto : ∀ θ ∈ Measure.support μ,
      Tendsto (fun N ↦ ENNReal.ofReal (m N θ / a N)) atTop (𝓝 (mBar θ)))
    {S : Set Ξ} (hS_lint_top : ∫⁻ θ in S, mBar θ ∂μ = ⊤) :
    Tendsto (fun N ↦ (∫ θ in S, m N θ ∂μ) / a N) atTop atTop := by
  have hsupp_ae : ∀ᵐ θ ∂μ, θ ∈ Measure.support μ := Measure.support_mem_ae (μ := μ)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Filter.Eventually.and ha hm_well)
  let g : ℕ → Ξ → ℝ≥0∞ := fun k θ ↦
    (Measure.support μ).indicator (fun θ ↦ ENNReal.ofReal (m (N₀ + k) θ / a (N₀ + k))) θ
  have hg_meas : ∀ k, AEMeasurable (g k) (μ.restrict S) := fun k ↦
    ((ENNReal.measurable_ofReal.comp_aemeasurable
      (((hN₀ (N₀ + k) (Nat.le_add_right N₀ k)).2.1.aemeasurable).div_const
        (a (N₀ + k)))).indicator μ.isClosed_support.measurableSet).restrict
  have hg_mono : ∀ θ, Monotone (fun k ↦ g k θ) := by
    intro θ j k hjk; dsimp only [g, Set.indicator]
    split_ifs with hθ
    · exact hmono θ hθ (Nat.add_le_add_left hjk N₀)
    · exact le_rfl
  have hg_iSup : ∀ᵐ θ ∂(μ.restrict S), (⨆ k, g k θ) = mBar θ := by
    filter_upwards [ae_restrict_of_ae hsupp_ae] with θ hθ_supp
    have htend_k : Tendsto (fun k ↦ g k θ) atTop (𝓝 (mBar θ)) := by
      have hrew : (fun k ↦ g k θ) = fun k ↦ ENNReal.ofReal (m (N₀ + k) θ / a (N₀ + k)) := by
        ext k; simp [g, hθ_supp]
      rw [hrew]; simp_rw [Nat.add_comm N₀]
      exact (htendsto θ hθ_supp).comp (tendsto_add_atTop_nat N₀)
    exact tendsto_nhds_unique (tendsto_atTop_iSup (hg_mono θ)) htend_k
  have hiSup_lint : (⨆ k, ∫⁻ θ in S, g k θ ∂μ) = ⊤ := by
    rw [← lintegral_iSup' hg_meas (Eventually.of_forall hg_mono),
      lintegral_congr_ae hg_iSup, hS_lint_top]
  have htend_k_lint : Tendsto (fun k ↦ ∫⁻ θ in S, g k θ ∂μ) atTop (𝓝 ⊤) := by
    rw [← hiSup_lint]
    exact tendsto_atTop_iSup (fun j k hjk ↦ lintegral_mono fun θ ↦ hg_mono θ hjk)
  have hg_eq_ofReal : ∀ k, ∫⁻ θ in S, g k θ ∂μ =
      ENNReal.ofReal ((∫ θ in S, m (N₀ + k) θ ∂μ) / a (N₀ + k)) := by
    intro k
    obtain ⟨ha_k, hint_k, hnn_k⟩ := hN₀ (N₀ + k) (Nat.le_add_right N₀ k)
    have hae_gk : g k =ᵐ[μ.restrict S] fun θ ↦ ENNReal.ofReal (m (N₀ + k) θ / a (N₀ + k)) := by
      filter_upwards [ae_restrict_of_ae hsupp_ae] with θ hθ_supp; simp [g, hθ_supp]
    have hnn_div : 0 ≤ᵐ[μ.restrict S] fun θ ↦ m (N₀ + k) θ / a (N₀ + k) := by
      filter_upwards [ae_restrict_of_ae hnn_k] with θ hθ; exact div_nonneg hθ ha_k.le
    rw [lintegral_congr_ae hae_gk,
      ← ofReal_integral_eq_lintegral_ofReal (hint_k.div_const (a (N₀ + k))).integrableOn hnn_div,
      integral_div]
  simp_rw [hg_eq_ofReal] at htend_k_lint
  rw [tendsto_atTop]
  intro R
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (htend_k_lint.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := max R 1))))
  refine eventually_atTop.mpr ⟨N₀ + K₀, fun N hN ↦ ?_⟩
  obtain ⟨ha_N, _, hnn_N⟩ := hN₀ N (le_trans (Nat.le_add_right N₀ K₀) hN)
  have hk_eq : N₀ + (N - N₀) = N := Nat.add_sub_of_le (le_trans (Nat.le_add_right N₀ K₀) hN)
  have hlt_enn : ENNReal.ofReal (max R 1) < ENNReal.ofReal ((∫ θ in S, m N θ ∂μ) / a N) := by
    have := hK₀ (N - N₀) (by omega); rwa [hk_eq] at this
  have hmax_pos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hlt_real : max R 1 < (∫ θ in S, m N θ ∂μ) / a N :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hmax_pos.le).mp hlt_enn
  exact (le_max_left R 1).trans hlt_real.le

/-- **Divergent-integral concentration (weak convergence to `δ_{θ*}`)**: if `a_N > 0` eventually,
`0 ≤ m_N / a_N ↑ m̄ ∈ ℝ≥0∞` on `supp(μ)` where `m̄` is continuous and finite on `supp(μ) \ {θ*}`
with `∫⁻ m̄ dμ = ⊤`, then `occupationProbMeasure μ (m N)` converges weakly to `δ_{θ*}`
(Section 3.3 line 706 & Section 3.4 line 939). -/
theorem tendsto_dirac_of_monotone_div_lintegral_top {Ξ : Type*} [MetricSpace Ξ] [CompactSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (m : ℕ → Ξ → ℝ) (a : ℕ → ℝ) (mBar : Ξ → ℝ≥0∞)
    (ha : ∀ᶠ N in atTop, 0 < a N)
    (hm_well : ∀ᶠ N in atTop, Integrable (m N) μ ∧ (0 ≤ᵐ[μ] m N))
    (θStar : Ξ)
    (hmono : ∀ θ ∈ Measure.support μ, Monotone (fun N ↦ ENNReal.ofReal (m N θ / a N)))
    (htendsto : ∀ θ ∈ Measure.support μ,
      Tendsto (fun N ↦ ENNReal.ofReal (m N θ / a N)) atTop (𝓝 (mBar θ)))
    (hmBar_cont : ContinuousOn mBar (Measure.support μ \ {θStar}))
    (hmBar_lt_top : ∀ θ ∈ Measure.support μ, θ ≠ θStar → mBar θ < ⊤)
    (hmBar_top : ∫⁻ θ, mBar θ ∂μ = ⊤) :
    Tendsto (fun N ↦ occupationProbMeasure μ (m N)) atTop
      (𝓝 (diracMixtureProbMeasure (fun _ : Fin 1 ↦ θStar) (fun _ ↦ 1)
        (fun _ ↦ zero_le_one) (by simp))) := by
  let θ₁ : Fin 1 → Ξ := fun _ ↦ θStar
  let c : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hsupp_ae : ∀ᵐ θ ∂μ, θ ∈ Measure.support μ := Measure.support_mem_ae (μ := μ)
  have hB_meas_fn : ∀ δ : ℝ, MeasurableSet (Metric.ball θStar δ) := fun _ ↦
    Metric.isOpen_ball.measurableSet
  have hbound_compl : ∀ δ > 0, ∃ M : ℝ, 0 ≤ M ∧
      ∀ θ ∈ (Metric.ball θStar δ)ᶜ ∩ Measure.support μ, mBar θ ≤ ENNReal.ofReal M := by
    intro δ hδ
    let F_δ : Set Ξ := (Metric.ball θStar δ)ᶜ ∩ Measure.support μ
    have hF_δ_sub : F_δ ⊆ Measure.support μ \ {θStar} := by
      rintro θ ⟨hBθ, hsuppθ⟩
      exact ⟨hsuppθ, fun h ↦ hBθ (h ▸ Metric.mem_ball_self hδ)⟩
    by_cases hF_ne : F_δ.Nonempty
    · have hF_comp : IsCompact F_δ :=
        (Metric.isOpen_ball.isClosed_compl.inter μ.isClosed_support).isCompact
      obtain ⟨θMax, hθMax_mem, hθMax_max⟩ :=
        hF_comp.exists_isMaxOn hF_ne (hmBar_cont.mono hF_δ_sub)
      have hlt : mBar θMax < ⊤ := hmBar_lt_top θMax hθMax_mem.2 (hF_δ_sub hθMax_mem).2
      exact ⟨(mBar θMax).toReal, ENNReal.toReal_nonneg, fun θ hθ ↦
        (hθMax_max hθ).trans (le_of_eq (ENNReal.ofReal_toReal hlt.ne).symm)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hF_ne
      exact ⟨0, le_rfl, fun θ hθ ↦ absurd hθ (Set.eq_empty_iff_forall_notMem.mp hF_ne θ)⟩
  have hball_div_top : ∀ δ > 0,
      Tendsto (fun N ↦ occupationIntegral μ (m N) (Metric.ball θStar δ) / a N) atTop atTop := by
    intro δ hδ
    let B : Set Ξ := Metric.ball θStar δ
    let F : Set Ξ := Bᶜ
    have hF_meas : MeasurableSet F := (hB_meas_fn δ).compl
    obtain ⟨M, _, hM_bound⟩ := hbound_compl δ hδ
    have hF_lint_lt : ∫⁻ θ in F, mBar θ ∂μ < ⊤ := by
      have hF_ae : ∀ᵐ θ ∂(μ.restrict F), mBar θ ≤ ENNReal.ofReal M := by
        filter_upwards [ae_restrict_mem hF_meas, ae_restrict_of_ae hsupp_ae] with θ hFθ hSθ
        exact hM_bound θ ⟨hFθ, hSθ⟩
      calc ∫⁻ θ in F, mBar θ ∂μ
          ≤ ∫⁻ _ in F, ENNReal.ofReal M ∂μ := lintegral_mono_ae hF_ae
        _ = ENNReal.ofReal M * μ F := by simp
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ F)
    have hB_lint_top : ∫⁻ θ in B, mBar θ ∂μ = ⊤ := by
      have hsplit : (∫⁻ θ in B, mBar θ ∂μ) + ∫⁻ θ in F, mBar θ ∂μ = ⊤ := by
        rw [lintegral_add_compl₀ mBar (hB_meas_fn δ).nullMeasurableSet, hmBar_top]
      exact (ENNReal.add_eq_top.mp hsplit).resolve_right hF_lint_lt.ne
    simpa only [occupationIntegral_apply] using
      tendsto_setIntegral_div_atTop_of_lintegral_top μ m a mBar ha hm_well hmono htendsto
        hB_lint_top
  have hm_ball_pos : ∀ δ > 0, ∀ i : Fin 1,
      ∀ᶠ N in atTop, 0 < occupationIntegral μ (m N) (Metric.ball (θ₁ i) δ) := by
    intro δ hδ i; fin_cases i
    filter_upwards [ha, (tendsto_atTop.mp (hball_div_top δ hδ) 1)] with N haN hge1
    have hdiv_pos : 0 < occupationIntegral μ (m N) (Metric.ball θStar δ) / a N := by linarith
    exact (div_pos_iff_of_pos_right haN).mp hdiv_pos
  have hmem_gt : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
  have hA : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ i : Fin 1,
      Tendsto (fun N ↦ occupationIntegral μ (m N) (⋃ j, Metric.ball (θ₁ j) δ)ᶜ /
        occupationIntegral μ (m N) (Metric.ball (θ₁ i) δ)) atTop (𝓝 0) := by
    filter_upwards [hmem_gt] with δ hδ
    refine ⟨0, ?_⟩
    have hunion_eq : (⋃ j : Fin 1, Metric.ball (θ₁ j) δ) = Metric.ball θStar δ := by
      ext θ; simp [θ₁]
    simp only [hunion_eq, θ₁]
    let B : Set Ξ := Metric.ball θStar δ
    let F : Set Ξ := Bᶜ
    have hF_meas : MeasurableSet F := (hB_meas_fn δ).compl
    obtain ⟨M, hM_nn, hM_bound⟩ := hbound_compl δ hδ
    have hdom : ∀ᶠ N in atTop,
        0 ≤ occupationIntegral μ (m N) F / occupationIntegral μ (m N) B ∧
        occupationIntegral μ (m N) F / occupationIntegral μ (m N) B ≤
          M / (occupationIntegral μ (m N) B / a N) := by
      filter_upwards [ha, hm_well, hm_ball_pos δ hδ 0] with N haN ⟨hintN, hnnN⟩ hposB
      have hIF_nn : 0 ≤ occupationIntegral μ (m N) F := by
        rw [occupationIntegral_apply]
        exact integral_nonneg_of_ae (ae_restrict_of_ae hnnN)
      have hIF_le : occupationIntegral μ (m N) F / a N ≤ M := by
        have hF_ae : ∀ᵐ θ ∂(μ.restrict F), m N θ / a N ≤ M := by
          filter_upwards [ae_restrict_mem hF_meas, ae_restrict_of_ae hsupp_ae] with θ hFθ hSθ
          have hle_enn : ENNReal.ofReal (m N θ / a N) ≤ ENNReal.ofReal M :=
            ((hmono θ hSθ).ge_of_tendsto (htendsto θ hSθ) N).trans (hM_bound θ ⟨hFθ, hSθ⟩)
          exact (ENNReal.ofReal_le_ofReal_iff hM_nn).mp hle_enn
        have hμF_le : μ.real F ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ prob_le_one)
        calc occupationIntegral μ (m N) F / a N
            = ∫ θ in F, (m N θ / a N) ∂μ := by rw [occupationIntegral_apply, integral_div]
          _ ≤ ∫ _ in F, M ∂μ :=
              setIntegral_mono_ae_restrict (hintN.div_const (a N)).integrableOn
                (integrableOn_const (hs := measure_ne_top μ F)) hF_ae
          _ = M * μ.real F := by simp [Measure.real, mul_comm]
          _ ≤ M * 1 := by gcongr
          _ = M := mul_one _
      have hdivB_pos : 0 < occupationIntegral μ (m N) B / a N := div_pos hposB haN
      refine ⟨div_nonneg hIF_nn hposB.le, ?_⟩
      calc occupationIntegral μ (m N) F / occupationIntegral μ (m N) B
          = (occupationIntegral μ (m N) F / a N) / (occupationIntegral μ (m N) B / a N) :=
            (div_div_div_cancel_right₀ haN.ne' _ _).symm
        _ ≤ M / (occupationIntegral μ (m N) B / a N) :=
            div_le_div_of_nonneg_right hIF_le hdivB_pos.le
    have hlim_rhs : Tendsto (fun N ↦ M / (occupationIntegral μ (m N) B / a N)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hball_div_top δ hδ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (hdom.mono fun _ h ↦ h.1) (hdom.mono fun _ h ↦ h.2)
  have hw_eq : keyLemmaWeight c = fun _ : Fin 1 ↦ (1 : ℝ) := by
    ext i; fin_cases i; simp [keyLemmaWeight_apply]
  have hlim := tendsto_occupationProbMeasure_keyLemma μ m θ₁ (fun _ _ _ ↦ Subsingleton.elim _ _)
    hm_well hm_ball_pos hA c (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
  convert hlim using 3
  rw [hw_eq]

/-- **Divergent-integral concentration (`IsEmergingDominance` conclusion)**: under the hypotheses
of `tendsto_dirac_of_monotone_div_lintegral_top` together with `supp(μ)` nontrivial, there is
emerging dominance at `{θ*}` with weight `1` (Section 3.3 line 706 & Section 3.4 line 939). -/
theorem emergingDominance_of_monotone_div_lintegral_top {Ξ : Type*} [MetricSpace Ξ]
    [CompactSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (m : ℕ → Ξ → ℝ) (a : ℕ → ℝ) (mBar : Ξ → ℝ≥0∞)
    (ha : ∀ᶠ N in atTop, 0 < a N)
    (hm_well : ∀ᶠ N in atTop, Integrable (m N) μ ∧ (0 ≤ᵐ[μ] m N))
    (θStar : Ξ) (hmem : θStar ∈ Measure.support μ)
    (hnontriv : (Measure.support μ).Nontrivial)
    (hmono : ∀ θ ∈ Measure.support μ, Monotone (fun N ↦ ENNReal.ofReal (m N θ / a N)))
    (htendsto : ∀ θ ∈ Measure.support μ,
      Tendsto (fun N ↦ ENNReal.ofReal (m N θ / a N)) atTop (𝓝 (mBar θ)))
    (hmBar_cont : ContinuousOn mBar (Measure.support μ \ {θStar}))
    (hmBar_lt_top : ∀ θ ∈ Measure.support μ, θ ≠ θStar → mBar θ < ⊤)
    (hmBar_top : ∫⁻ θ, mBar θ ∂μ = ⊤) :
    IsEmergingDominance μ m (fun _ : Fin 1 ↦ θStar) (fun _ ↦ 1) := by
  have hlim := tendsto_dirac_of_monotone_div_lintegral_top μ m a mBar ha hm_well
    θStar hmono htendsto hmBar_cont hmBar_lt_top hmBar_top
  rw [isEmergingDominance_iff]
  refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, ?_, fun _ ↦ zero_lt_one, by simp, ?_, hlim⟩
  · refine ⟨by rintro _ ⟨i, rfl⟩; fin_cases i; exact hmem, ?_⟩
    rw [Set.not_subset]
    obtain ⟨θ', hθ'_supp, hθ'_ne⟩ := hnontriv.exists_ne θStar
    exact ⟨θ', hθ'_supp, by rintro ⟨i, rfl⟩; fin_cases i; exact hθ'_ne rfl⟩
  · have huniv_top : ∫⁻ θ in Set.univ, mBar θ ∂μ = ⊤ := by simpa using hmBar_top
    have hdiv_top := tendsto_setIntegral_div_atTop_of_lintegral_top μ m a mBar ha hm_well
      hmono htendsto huniv_top
    simp only [setIntegral_univ] at hdiv_top
    filter_upwards [ha, hm_well, (tendsto_atTop.mp hdiv_top 1)] with N haN ⟨hintN, hnnN⟩ hge1
    refine ⟨hintN, hnnN, ?_⟩
    have hdiv_pos : 0 < (∫ θ, m N θ ∂μ) / a N := by linarith
    exact (div_pos_iff_of_pos_right haN).mp hdiv_pos

end MonotoneRescaling

end Papers.arxiv_2010_13279
