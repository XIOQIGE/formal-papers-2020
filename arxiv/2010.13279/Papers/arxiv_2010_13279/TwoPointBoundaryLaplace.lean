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

public import Papers.arxiv_2010_13279.KeyLemma
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Boundary Two-Point Laplace Emerging Dominance

This module formalizes the one-dimensional boundary two-point Laplace asymptotics criterion
(`Theorem 3`, `\label{theo:twodominance}`) and supporting `Icc a b` two-point Laplace reduction
machinery of Gallo, Iacobelli, Ost, and Takahashi, *Self-Switching Markov Chains: emerging
dominance phenomena* (`arXiv:2010.13279`, SPA 2022), under standard Lean axioms:

* `emergingDominance_Icc_of_two_maxima`: general two-point Laplace emerging dominance reduction
  on `[a, b]` when `{θ₁, θ₂} ⊆ supp(μ)` are the unique strict global maximizers of `h` with
  equal peak value and the ball-integral ratio converges to `c₀ > 0`.
* `emergingDominance_two_point_boundary`: when `μ` on `[a, b]` has continuous density `g_μ`
  positive at `a` and `b`, `h_N := N⁻¹ log m_N → h` uniformly on `[a, b]`, `{a, b}` are the
  unique global maximizers of `h` on `supp(μ)` with `h(a) = h(b)`, `h'(a) < 0`, `h'(b) > 0`,
  `N(h_N(a) - h(a)) → d₁`, `N(h_N(b) - h(b)) → d₂`, and `h'_N → h'` uniformly near `a` and `b`,
  emerging dominance holds at `{a, b}` with weights proportional to `e^{d₁} g_μ(a) / (-h'(a))`
  and `e^{d₂} g_μ(b) / h'(b)`.

## Main declarations

* `Papers.arxiv_2010_13279.emergingDominance_Icc_of_two_maxima`
* `Papers.arxiv_2010_13279.emergingDominance_two_point_boundary`
* `Papers.arxiv_2010_13279.two_point_boundary_zero_density_counterexample`

## Source correspondence

* Section 2.2.1, Theorem 3 (`\label{theo:twodominance}`, lines 478–496) and Appendix A.2
  (lines 1551–1639) in `SSCM_Revised_version.tex` (`arXiv:2010.13279`):
  `emergingDominance_two_point_boundary`, `two_point_boundary_zero_density_counterexample`.
-/

public section

namespace Papers.arxiv_2010_13279

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Multi-Point Condition (A), Density Helpers, and Two-Point Wrapper on `[a, b]` -/

section TwoPointIccFramework

/-- Uniform convergence on `s` yields an eventual `t`-uniform bound for any `t > 0`. -/
theorem eventually_abs_sub_le_of_unif {α : Type*} {F : ℕ → α → ℝ} {f : α → ℝ}
    {s : Set α} (h : TendstoUniformlyOn F f atTop s) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N in atTop, ∀ x ∈ s, |F N x - f x| ≤ t :=
  (Metric.tendstoUniformlyOn_iff.mp h t ht).mono fun _ hN x hx ↦ by
    have h1 := hN x hx; rw [Real.dist_eq, abs_sub_comm] at h1; exact h1.le

/-- Convergence `f N → d` yields `|f N - d| ≤ t` eventually for any `t > 0`. -/
theorem eventually_abs_sub_le_of_tendsto {f : ℕ → ℝ} {d t : ℝ}
    (h : Tendsto f atTop (𝓝 d)) (ht : 0 < t) : ∀ᶠ N in atTop, |f N - d| ≤ t := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp h t ht
  exact eventually_atTop.mpr ⟨N₀, fun N hN ↦ by
    have h1 := hN₀ N hN; rw [Real.dist_eq] at h1; exact h1.le⟩

/-- Condition (A) of Key Lemma for any finite set `{θ*_1, …, θ*_K} ⊆ supp(μ)` on which `h`
attains its strict global maximum on `supp(μ)` with equal peak value `hMax`. -/
theorem conditionA_of_finite_max_on_support {Ξ : Type*} [MetricSpace Ξ] [CompactSpace Ξ]
    [MeasurableSpace Ξ] [BorelSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (m : ℕ → Ξ → ℝ) (h : Ξ → ℝ) {K : ℕ} [NeZero K] (θStar : Fin K → Ξ)
    (hm_pos : ∀ᶠ N in atTop, AEMeasurable (m N) μ ∧ ∀ θ ∈ Measure.support μ, 0 < m N θ)
    (hunif : TendstoUniformlyOn (fun N ↦ scaledLogMean N (m N)) h atTop (Measure.support μ))
    (hcont : ContinuousOn h (Measure.support μ)) (hmem : ∀ i, θStar i ∈ Measure.support μ)
    (hMax : ℝ) (hpeak : ∀ i, h (θStar i) = hMax)
    (hmax : ∀ θ ∈ Measure.support μ, (∀ i, θ ≠ θStar i) → h θ < hMax) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ i : Fin K,
      Tendsto (fun N ↦ occupationIntegral μ (m N) (⋃ j, Metric.ball (θStar j) δ)ᶜ /
        occupationIntegral μ (m N) (Metric.ball (θStar i) δ)) atTop (𝓝 0) := by
  have hsupp_ae : ∀ᵐ θ ∂μ, θ ∈ Measure.support μ := Measure.support_mem_ae (μ := μ)
  have hsupp_compl : μ (Measure.support μ)ᶜ = 0 := Measure.support_mem_ae (μ := μ)
  let i₀ : Fin K := ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩
  filter_upwards [self_mem_nhdsWithin] with δ (hδ_pos : 0 < δ)
  refine ⟨i₀, ?_⟩
  let U := ⋃ j : Fin K, Metric.ball (θStar j) δ
  have hU_open : IsOpen U := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  let F_δ := Uᶜ ∩ Measure.support μ
  by_cases hF_ne : F_δ.Nonempty
  · obtain ⟨θMax, hθMax_mem, hθMax_max⟩ :=
      (hU_open.isClosed_compl.inter μ.isClosed_support).isCompact.exists_isMaxOn hF_ne
        (hcont.mono inter_subset_right)
    have hθMax_ne : ∀ i, θMax ≠ θStar i := fun i hi ↦
      hθMax_mem.1 (hi ▸ mem_iUnion.mpr ⟨i, Metric.mem_ball_self hδ_pos⟩)
    set η := (hMax - h θMax) / 4
    have hη_pos : 0 < η := div_pos (sub_pos.mpr (hmax θMax hθMax_mem.2 hθMax_ne)) (by norm_num)
    obtain ⟨δ', hδ'_pos, hδ'_cont⟩ :=
      Metric.continuousWithinAt_iff.mp (hcont (θStar i₀) (hmem i₀)) η hη_pos
    set r := min δ δ'
    have hμBr_pos : 0 < μ (Metric.ball (θStar i₀) r) :=
      (Measure.support_eq_forall_isOpen (μ := μ) ▸ hmem i₀) _
        (Metric.mem_ball_self (lt_min hδ_pos hδ'_pos)) Metric.isOpen_ball
    have hμBr_real_pos : 0 < μ.real (Metric.ball (θStar i₀) r) :=
      ENNReal.toReal_pos hμBr_pos.ne' (measure_ne_top μ _)
    have hunif_η := eventually_abs_sub_le_of_unif hunif hη_pos
    obtain ⟨Mh, hMh⟩ := μ.isClosed_support.isCompact.bddAbove_image hcont
    have hdom : ∀ᶠ N in atTop,
        0 ≤ occupationIntegral μ (m N) Uᶜ / occupationIntegral μ (m N) (Metric.ball (θStar i₀) δ) ∧
        occupationIntegral μ (m N) Uᶜ / occupationIntegral μ (m N) (Metric.ball (θStar i₀) δ) ≤
          (μ.real (Metric.ball (θStar i₀) r))⁻¹ * (Real.exp (-η)) ^ N := by
      filter_upwards [eventually_ge_atTop 1, hm_pos, hunif_η] with N hN1 ⟨hmeasN, hposN⟩ hunifN
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm_eq : ∀ θ ∈ Measure.support μ,
          m N θ = Real.exp ((N : ℝ) * scaledLogMean N (m N) θ) := fun θ hθ ↦ by
        rw [scaledLogMean_apply, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul,
          Real.exp_log (hposN θ hθ)]
      have hintN : Integrable (m N) μ := by
        refine Integrable.of_bound hmeasN.aestronglyMeasurable
          (Real.exp ((N : ℝ) * (Mh + η))) (hsupp_ae.mono fun θ hθ ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_pos (hposN θ hθ), hm_eq θ hθ]
        have h1 := (abs_le.mp (hunifN θ hθ)).2; have h2 := hMh ⟨θ, hθ, rfl⟩
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N))
      have hnnN : 0 ≤ᵐ[μ] m N := hsupp_ae.mono fun _ h ↦ (hposN _ h).le
      have hF_ae : ∀ᵐ θ ∂(μ.restrict Uᶜ), m N θ ≤ Real.exp ((N : ℝ) * (h θMax + η)) := by
        filter_upwards [ae_restrict_mem hU_open.isClosed_compl.measurableSet,
          ae_restrict_of_ae hsupp_ae] with θ hθ_Uc hθ_supp
        rw [hm_eq θ hθ_supp]
        have h1 := (abs_le.mp (hunifN θ hθ_supp)).2
        have h2 : h θ ≤ h θMax := hθMax_max ⟨hθ_Uc, hθ_supp⟩
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N))
      have hμUc_le : μ.real Uᶜ ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ prob_le_one)
      have hIF_le : occupationIntegral μ (m N) Uᶜ ≤ Real.exp ((N : ℝ) * (h θMax + η)) := by
        rw [occupationIntegral_apply]
        calc ∫ θ in Uᶜ, m N θ ∂μ
            ≤ ∫ _ in Uᶜ, Real.exp ((N : ℝ) * (h θMax + η)) ∂μ :=
              setIntegral_mono_ae_restrict hintN.integrableOn
                (integrableOn_const (hs := measure_ne_top μ _)) hF_ae
          _ = Real.exp ((N : ℝ) * (h θMax + η)) * μ.real Uᶜ := by simp [Measure.real, mul_comm]
          _ ≤ Real.exp ((N : ℝ) * (h θMax + η)) * 1 := by gcongr
          _ = Real.exp ((N : ℝ) * (h θMax + η)) := mul_one _
      have hBr_ae : ∀ᵐ θ ∂(μ.restrict (Metric.ball (θStar i₀) r)),
          Real.exp ((N : ℝ) * (hMax - 2 * η)) ≤ m N θ := by
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
          ae_restrict_of_ae hsupp_ae] with θ hθ_ball hθ_supp
        rw [hm_eq θ hθ_supp]
        have h1 := (abs_le.mp (hunifN θ hθ_supp)).1
        have h2 := hδ'_cont hθ_supp (lt_of_lt_of_le hθ_ball (min_le_right _ _))
        rw [Real.dist_eq, hpeak i₀] at h2
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp h2).1]) (Nat.cast_nonneg N))
      have hIB_ge : Real.exp ((N : ℝ) * (hMax - 2 * η)) * μ.real (Metric.ball (θStar i₀) r) ≤
          occupationIntegral μ (m N) (Metric.ball (θStar i₀) δ) := by
        rw [occupationIntegral_apply]
        calc Real.exp ((N : ℝ) * (hMax - 2 * η)) * μ.real (Metric.ball (θStar i₀) r)
            = ∫ _ in Metric.ball (θStar i₀) r, Real.exp ((N : ℝ) * (hMax - 2 * η)) ∂μ := by
              simp [Measure.real, mul_comm]
          _ ≤ ∫ θ in Metric.ball (θStar i₀) r, m N θ ∂μ :=
              setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ne_top μ _))
                hintN.integrableOn hBr_ae
          _ ≤ ∫ θ in Metric.ball (θStar i₀) δ, m N θ ∂μ :=
              setIntegral_mono_set hintN.integrableOn (ae_restrict_of_ae hnnN)
                (by exact Filter.Eventually.of_forall (Metric.ball_subset_ball (min_le_left _ _)))
      have hIB_pos : 0 < occupationIntegral μ (m N) (Metric.ball (θStar i₀) δ) := by
        have := mul_pos (Real.exp_pos ((N : ℝ) * (hMax - 2 * η))) hμBr_real_pos; linarith
      refine ⟨div_nonneg (occupationIntegral_apply μ (m N) Uᶜ ▸
        integral_nonneg_of_ae (ae_restrict_of_ae hnnN)) hIB_pos.le, ?_⟩
      calc occupationIntegral μ (m N) Uᶜ / occupationIntegral μ (m N) (Metric.ball (θStar i₀) δ)
          ≤ Real.exp ((N : ℝ) * (h θMax + η)) /
              (Real.exp ((N : ℝ) * (hMax - 2 * η)) * μ.real (Metric.ball (θStar i₀) r)) :=
            div_le_div₀ (Real.exp_pos _).le hIF_le (mul_pos (Real.exp_pos _) hμBr_real_pos) hIB_ge
        _ = (μ.real (Metric.ball (θStar i₀) r))⁻¹ *
              (Real.exp ((N : ℝ) * (h θMax + η)) / Real.exp ((N : ℝ) * (hMax - 2 * η))) := by ring
        _ = (μ.real (Metric.ball (θStar i₀) r))⁻¹ * (Real.exp (-η)) ^ N := by
            rw [← Real.exp_sub, ← Real.exp_nat_mul]; congr 2; dsimp only [η]; ring
    have hlim_geom : Tendsto (fun N : ℕ ↦
        (μ.real (Metric.ball (θStar i₀) r))⁻¹ * (Real.exp (-η)) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))).const_mul (μ.real (Metric.ball (θStar i₀) r))⁻¹
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_geom
      (hdom.mono fun _ h ↦ h.1) (hdom.mono fun _ h ↦ h.2)
  · rw [Set.not_nonempty_iff_eq_empty] at hF_ne
    have hcompl_zero : μ Uᶜ = 0 := measure_mono_null (fun θ hθ ↦ by
      by_contra hsupp_θ
      exact Set.eq_empty_iff_forall_notMem.mp hF_ne θ ⟨hθ, notMem_compl_iff.mp hsupp_θ⟩)
      hsupp_compl
    exact tendsto_const_nhds.congr fun N ↦ by
      rw [occupationIntegral_apply, setIntegral_measure_zero _ hcompl_zero, zero_div]

/-- A measure defined via `withDensity` wrt `volume.restrict (Icc a b)` gives zero measure to
`(Icc a b)ᶜ` and has support inside `Icc a b`. -/
theorem compl_Icc_measure_zero_and_support_subset {μ : Measure ℝ} {a b : ℝ} {g_μ : ℝ → ℝ}
    (hμ_dens : μ = (volume.restrict (Icc a b)).withDensity (fun θ ↦ ENNReal.ofReal (g_μ θ))) :
    μ (Icc a b)ᶜ = 0 ∧ Measure.support μ ⊆ Icc a b := by
  have hzero : μ (Icc a b)ᶜ = 0 := by
    rw [hμ_dens, withDensity_apply _ measurableSet_Icc.compl]
    refine setLIntegral_measure_zero _ _ ?_
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  refine ⟨hzero, fun θ hθ ↦ ?_⟩
  by_contra hnot
  exact ((Measure.support_eq_forall_isOpen (μ := μ) ▸ hθ) (Icc a b)ᶜ hnot
    isClosed_Icc.isOpen_compl).ne' hzero

/-- Existence of an open subinterval of `(a, b)` inside `Icc a b ∩ Metric.ball y s`. -/
private lemma exists_Ioo_subset_Icc_ball {a b y s : ℝ} (hy : y ∈ Icc a b)
    (hs_pos : 0 < s) (hs_ba : s ≤ (b - a) / 2) :
    ∃ u v : ℝ, u < v ∧ Ioo u v ⊆ Icc a b ∧ ∀ x ∈ Ioo u v, dist x y < s := by
  by_cases hya : y < a + s
  · refine ⟨y, y + s, by linarith, fun x hx ↦ ⟨hy.1.trans hx.1.le, by linarith [hx.2]⟩,
      fun x hx ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · refine ⟨y - s, y, by linarith, fun x hx ↦ ⟨by linarith [hx.1], hx.2.le.trans hy.2⟩,
      fun x hx ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Any point `θ₀ ∈ Icc a b` (`a < b`) at which a continuous density `g_μ` on `Icc a b` is
strictly positive belongs to `Measure.support μ`, and any 2-point set in `Measure.support μ` is a
proper subset of `Measure.support μ`. -/
theorem mem_support_and_ssubset_of_withDensity {a b : ℝ} (hab : a < b) {μ : Measure ℝ}
    {g_μ : ℝ → ℝ}
    (hμ_dens : μ = (volume.restrict (Icc a b)).withDensity (fun θ ↦ ENNReal.ofReal (g_μ θ)))
    (hg_cont : ContinuousOn g_μ (Icc a b)) {θ₀ : ℝ} (hθ₀_mem : θ₀ ∈ Icc a b)
    (hθ₀_pos : 0 < g_μ θ₀) :
    θ₀ ∈ Measure.support μ ∧
      ∀ θStar : Fin 2 → ℝ, Set.range θStar ⊆ Measure.support μ →
        Set.range θStar ⊂ Measure.support μ := by
  have hsupp_pt : ∀ {y : ℝ}, y ∈ Icc a b → 0 < g_μ y → y ∈ Measure.support μ := by
    intro y hy_mem hy_pos
    rw [Measure.support_eq_forall_isOpen]
    intro U hyU hU
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU y hyU
    obtain ⟨δ, hδ_pos, hδ_cont⟩ :=
      Metric.continuousWithinAt_iff.mp (hg_cont y hy_mem) (g_μ y / 2) (by positivity)
    set s := min (min r δ) ((b - a) / 2)
    have hs_pos : 0 < s := by positivity
    obtain ⟨u, v, huv, hsub_cc, hdist_s⟩ :=
      exists_Ioo_subset_Icc_ball hy_mem hs_pos (min_le_right _ _)
    refine lt_of_lt_of_le ?_ (measure_mono fun x hx ↦
      hball (lt_of_lt_of_le (hdist_s x hx) ((min_le_left _ _).trans (min_le_left _ _))))
    rw [hμ_dens, withDensity_apply _ measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub_cc]
    have hle_lint : ∫⁻ _ in Ioo u v, ENNReal.ofReal (g_μ y / 2) ∂volume ≤
        ∫⁻ θ in Ioo u v, ENNReal.ofReal (g_μ θ) ∂volume := by
      refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_
      have hd := lt_of_lt_of_le (hdist_s x hx) ((min_le_left _ _).trans (min_le_right _ _))
      have h1 := (abs_lt.mp (Real.dist_eq _ _ ▸ hδ_cont (hsub_cc hx) hd)).1
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [setLIntegral_const, Real.volume_Ioo] at hle_lint
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)).ne') hle_lint
  refine ⟨hsupp_pt hθ₀_mem hθ₀_pos, fun θStar hsub ↦ ⟨hsub, fun h_sup ↦ ?_⟩⟩
  obtain ⟨δ, hδ_pos, hδ_cont⟩ :=
    Metric.continuousWithinAt_iff.mp (hg_cont θ₀ hθ₀_mem) (g_μ θ₀ / 2) (by positivity)
  set s := min δ ((b - a) / 2)
  have hs_pos : 0 < s := by positivity
  obtain ⟨u, v, huv, h_int_sub, hdist_s⟩ :=
    exists_Ioo_subset_Icc_ball hθ₀_mem hs_pos (min_le_right _ _)
  obtain ⟨z, hz_mem, hz_not⟩ :=
    ((Set.Ioo_infinite huv).sdiff (Set.toFinite {θStar 0, θStar 1})).nonempty
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz_not
  have hz_pos : 0 < g_μ z := by
    have hd := lt_of_lt_of_le (hdist_s z hz_mem) (min_le_left _ _)
    have h1 := (abs_lt.mp (Real.dist_eq _ _ ▸ hδ_cont (h_int_sub hz_mem) hd)).1
    linarith
  rcases h_sup (hsupp_pt (h_int_sub hz_mem) hz_pos) with ⟨i, hi⟩
  fin_cases i
  · exact hz_not.1 hi.symm
  · exact hz_not.2 hi.symm

/-- Evaluate `occupationIntegral μ f V` as `∫ θ in V, g_μ θ * f θ` when `V ⊆ Icc a b` is
measurable and `μ` has nonnegative continuous density `g_μ` wrt `volume.restrict (Icc a b)`. -/
theorem occupationIntegral_eq_setIntegral_mul {a b : ℝ} {μ : Measure ℝ} {g_μ : ℝ → ℝ}
    (hμ_dens : μ = (volume.restrict (Icc a b)).withDensity (fun θ ↦ ENNReal.ofReal (g_μ θ)))
    (hg_cont : ContinuousOn g_μ (Icc a b)) (hg_nn : ∀ θ ∈ Icc a b, 0 ≤ g_μ θ)
    {V : Set ℝ} (hV_sub : V ⊆ Icc a b) (hV_meas : MeasurableSet V) (f : ℝ → ℝ) :
    occupationIntegral μ f V = ∫ θ in V, g_μ θ * f θ := by
  have hg_aem : AEMeasurable (fun θ ↦ ENNReal.ofReal (g_μ θ))
      ((volume.restrict (Icc a b)).restrict V) :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((hg_cont.mono hV_sub).aemeasurable hV_meas)
  have hg_top : ∀ᵐ θ ∂((volume.restrict (Icc a b)).restrict V), ENNReal.ofReal (g_μ θ) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [occupationIntegral_apply, hμ_dens,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hg_aem hg_top f hV_meas,
    Measure.restrict_restrict hV_meas, inter_eq_left.mpr hV_sub]
  refine setIntegral_congr_fun hV_meas fun θ hθ ↦ ?_
  rw [ENNReal.toReal_ofReal (hg_nn θ (hV_sub hθ)), smul_eq_mul]

/-- Relate `occupationIntegral` on `Icc a b` wrt `μ.comap Subtype.val` to `occupationIntegral`
on `ℝ` wrt `μ`. -/
theorem occupationIntegral_comap_Icc {a b : ℝ} {μ : Measure ℝ}
    (hcompl_zero : μ (Icc a b)ᶜ = 0) (f : ℝ → ℝ) {U : Set (Icc a b)} :
    occupationIntegral (μ.comap Subtype.val) (fun x ↦ f x.1) U =
      occupationIntegral μ f (Subtype.val '' U) := by
  have hemb : MeasurableEmbedding (Subtype.val : Icc a b → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  let μ_ab : Measure (Icc a b) := μ.comap Subtype.val
  have hmap : μ_ab.map Subtype.val = μ := by
    rw [hemb.map_comap, Subtype.range_val,
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hcompl_zero)]
  change occupationIntegral μ_ab (fun x ↦ f x.1) U = occupationIntegral μ f (Subtype.val '' U)
  rw [occupationIntegral_apply, occupationIntegral_apply, ← hmap,
    hemb.setIntegral_map, Subtype.val_injective.preimage_image]

/-- Sandwich helper: if `Num N / Den N` lies between `NumLo N / DenHi N` and
`NumHi N / DenLo N` whose limits `L` and `U` lie within `ε / 2` of `c₀`, then
`|Num N / Den N - c₀| ≤ ε` eventually. -/
theorem eventually_abs_div_sub_le_of_sandwich {c₀ ε : ℝ} (hε : 0 < ε)
    {U L : ℝ} (hU : |U - c₀| < ε / 2) (hL : |L - c₀| < ε / 2)
    {Num Den NumLo NumHi DenLo DenHi : ℕ → ℝ}
    (hDenLo_pos : ∀ᶠ N in atTop, 0 < DenLo N)
    (hNumLo_pos : ∀ᶠ N in atTop, 0 < NumLo N)
    (hDen_bnd : ∀ᶠ N in atTop, DenLo N ≤ Den N ∧ Den N ≤ DenHi N)
    (hNum_bnd : ∀ᶠ N in atTop, NumLo N ≤ Num N ∧ Num N ≤ NumHi N)
    (hlimHi : Tendsto (fun N ↦ NumHi N / DenLo N) atTop (𝓝 U))
    (hlimLo : Tendsto (fun N ↦ NumLo N / DenHi N) atTop (𝓝 L)) :
    ∀ᶠ N in atTop, |Num N / Den N - c₀| ≤ ε := by
  have hHi_ev : ∀ᶠ N in atTop, NumHi N / DenLo N ≤ U + ε / 2 := by
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlimHi (ε / 2) (by positivity)
    exact eventually_atTop.mpr ⟨N₁, fun N hN ↦ by
      have h1 := abs_lt.mp (Real.dist_eq _ _ ▸ hN₁ N hN); linarith⟩
  have hLo_ev : ∀ᶠ N in atTop, L - ε / 2 ≤ NumLo N / DenHi N := by
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlimLo (ε / 2) (by positivity)
    exact eventually_atTop.mpr ⟨N₂, fun N hN ↦ by
      have h1 := abs_lt.mp (Real.dist_eq _ _ ▸ hN₂ N hN); linarith⟩
  filter_upwards [hDenLo_pos, hNumLo_pos, hDen_bnd, hNum_bnd, hHi_ev, hLo_ev] with
    N hDL hNL ⟨hD1, hD2⟩ ⟨hN1, hN2⟩ hHi hLo
  have h1 : Num N / Den N ≤ U + ε / 2 := (div_le_div₀ (by linarith) hN2 hDL hD1).trans hHi
  have h2 : L - ε / 2 ≤ Num N / Den N :=
    hLo.trans (div_le_div₀ (by linarith) hN1 (by linarith) hD2)
  exact abs_le.mpr ⟨by linarith [(abs_lt.mp hL).1], by linarith [(abs_lt.mp hU).2]⟩

/-- Shared two-point Laplace wrapper on `Icc a b`: once Condition (A) holds via the two strict
global maxima `{θ₁, θ₂} ⊆ supp(μ)` and the `(0, 1)` ball-integral ratio converges to `c₀ > 0`,
emerging dominance holds at `![θ₁, θ₂]` with weights `![1 / (1 + c₀), c₀ / (1 + c₀)]`. -/
theorem emergingDominance_Icc_of_two_maxima {a b : ℝ} (hab : a < b)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (g_μ : ℝ → ℝ)
    (hμ_dens : μ = (volume.restrict (Icc a b)).withDensity (fun θ ↦ ENNReal.ofReal (g_μ θ)))
    (hg_cont : ContinuousOn g_μ (Icc a b))
    {θ₁ θ₂ : ℝ} (hθ₁_cc : θ₁ ∈ Icc a b) (hθ₂_cc : θ₂ ∈ Icc a b) (hne : θ₁ ≠ θ₂)
    (hg₁_pos : 0 < g_μ θ₁) (hg₂_pos : 0 < g_μ θ₂)
    (m : ℕ → ℝ → ℝ)
    (hm : ∀ᶠ N in atTop, ContinuousOn (m N) (Icc a b) ∧ ∀ θ ∈ Icc a b, 0 < m N θ)
    (h : ℝ → ℝ)
    (hunif : TendstoUniformlyOn (fun N ↦ scaledLogMean N (m N)) h atTop (Icc a b))
    (hh_cont : ContinuousOn h (Icc a b))
    (hmax : ∀ θ ∈ Measure.support μ, θ ≠ θ₁ → θ ≠ θ₂ → h θ < h θ₁)
    (hh_eq : h θ₁ = h θ₂) {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hB01 : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ N in atTop,
      |occupationIntegral μ (m N) (Subtype.val '' Metric.ball (⟨θ₂, hθ₂_cc⟩ : Icc a b) δ) /
        occupationIntegral μ (m N) (Subtype.val '' Metric.ball (⟨θ₁, hθ₁_cc⟩ : Icc a b) δ) -
        c₀| ≤ ε) :
    IsEmergingDominance μ m ![θ₁, θ₂] ![1 / (1 + c₀), c₀ / (1 + c₀)] := by
  obtain ⟨hcompl_zero, hsupp_sub_ab⟩ := compl_Icc_measure_zero_and_support_subset hμ_dens
  obtain ⟨hθ₁_supp, hssub⟩ :=
    mem_support_and_ssubset_of_withDensity hab hμ_dens hg_cont hθ₁_cc hg₁_pos
  obtain ⟨hθ₂_supp, _⟩ :=
    mem_support_and_ssubset_of_withDensity hab hμ_dens hg_cont hθ₂_cc hg₂_pos
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hemb : MeasurableEmbedding (Subtype.val : Icc a b → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  let μ_ab : Measure (Icc a b) := μ.comap Subtype.val
  have hmap_μ_ab : μ_ab.map Subtype.val = μ := by
    rw [hemb.map_comap, Subtype.range_val,
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hcompl_zero)]
  have hIsProb : IsProbabilityMeasure μ_ab := by
    refine ⟨?_⟩
    rw [hemb.comap_apply, Set.image_univ, Subtype.range_val]
    have h1 := measure_inter_add_sdiff (μ := μ) Set.univ (measurableSet_Icc (a := a) (b := b))
    have h2 : μ (Set.univ \ Icc a b) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hcompl_zero
    rwa [Set.univ_inter, h2, add_zero, measure_univ] at h1
  let θStar_ab : Fin 2 → Icc a b := ![⟨θ₁, hθ₁_cc⟩, ⟨θ₂, hθ₂_cc⟩]
  let m_ab : ℕ → Icc a b → ℝ := fun N x ↦ m N x.1
  let h_ab : Icc a b → ℝ := fun x ↦ h x.1
  have hinj_ab : Function.Injective θStar_ab := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [θStar_ab]
  have hsupp_iff : ∀ x : Icc a b, x ∈ Measure.support μ_ab ↔ (x : ℝ) ∈ Measure.support μ := by
    intro x
    rw [Measure.support_eq_forall_isOpen, Measure.support_eq_forall_isOpen]
    refine ⟨fun hx U hxU hU ↦ ?_, fun hx V hxV hV ↦ ?_⟩
    · have hpos := hx (Subtype.val ⁻¹' U) hxU (hU.preimage continuous_subtype_val)
      rw [hemb.comap_apply] at hpos
      exact lt_of_lt_of_le hpos (measure_mono (Set.image_preimage_subset _ _))
    · obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hV
      have hpos := hx U hxV hU
      rw [hemb.comap_apply, Set.image_preimage_eq_inter_range, Subtype.range_val]
      have h1 := measure_inter_add_sdiff (μ := μ) U (measurableSet_Icc (a := a) (b := b))
      have h2 : μ (U \ Icc a b) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hcompl_zero
      rw [h2, add_zero] at h1; rwa [h1]
  have hsub_ab : Set.range θStar_ab ⊂ Measure.support μ_ab := by
    have hrange_eq : Subtype.val '' Set.range θStar_ab = Set.range ![θ₁, θ₂] := by
      ext y; simp [θStar_ab]
    have hsub_amb : Set.range ![θ₁, θ₂] ⊂ Measure.support μ :=
      hssub ![θ₁, θ₂] (by rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption)
    refine ⟨by rintro _ ⟨i, rfl⟩; rw [hsupp_iff]; fin_cases i <;> assumption, fun h_sup ↦ ?_⟩
    refine hsub_amb.2 fun y hy ↦ ?_
    rw [← hrange_eq, Set.mem_image]
    exact ⟨⟨y, hsupp_sub_ab hy⟩, h_sup ((hsupp_iff ⟨y, hsupp_sub_ab hy⟩).mpr hy), rfl⟩
  have hm_pos_ab : ∀ᶠ N in atTop, AEMeasurable (m_ab N) μ_ab ∧
      ∀ x ∈ Measure.support μ_ab, 0 < m_ab N x :=
    hm.mono fun N ⟨hcontN, hposN⟩ ↦
      ⟨(continuousOn_iff_continuous_domRestrict.mp hcontN).aemeasurable, fun x _ ↦ hposN x.1 x.2⟩
  have hm_well_ab : ∀ᶠ N in atTop, Integrable (m_ab N) μ_ab ∧ (0 ≤ᵐ[μ_ab] m_ab N) :=
    hm.mono fun N ⟨hcontN, hposN⟩ ↦
      ⟨(continuousOn_iff_continuous_domRestrict.mp hcontN).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _),
        Eventually.of_forall fun x ↦ (hposN x.1 x.2).le⟩
  have hm_ball_pos : ∀ δ > 0, ∀ i : Fin 2,
      ∀ᶠ N in atTop, 0 < occupationIntegral μ_ab (m_ab N) (Metric.ball (θStar_ab i) δ) := by
    intro δ hδ i
    have hμB : 0 < μ_ab (Metric.ball (θStar_ab i) δ) :=
      (Measure.support_eq_forall_isOpen (μ := μ_ab) ▸ hsub_ab.1 (Set.mem_range_self i)) _
        (Metric.mem_ball_self hδ) Metric.isOpen_ball
    filter_upwards [hm_well_ab, hm] with N ⟨hintN, _⟩ ⟨_, hposN⟩
    rw [occupationIntegral_apply]
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x : Icc a b ↦ (hposN x.1 x.2).le) hintN.integrableOn).mpr ?_
    have hsupp_eq : Function.support (m_ab N) = Set.univ :=
      Set.eq_univ_of_forall fun x : Icc a b ↦ Function.mem_support.mpr (hposN x.1 x.2).ne'
    rwa [hsupp_eq, Set.univ_inter]
  have hA_ab : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ i : Fin 2,
      Tendsto (fun N ↦ occupationIntegral μ_ab (m_ab N) (⋃ j, Metric.ball (θStar_ab j) δ)ᶜ /
        occupationIntegral μ_ab (m_ab N) (Metric.ball (θStar_ab i) δ)) atTop (𝓝 0) := by
    refine conditionA_of_finite_max_on_support μ_ab m_ab h_ab θStar_ab hm_pos_ab ?_
      (continuousOn_iff_continuous_domRestrict.mp hh_cont).continuousOn
      (fun i ↦ hsub_ab.1 (Set.mem_range_self i)) (h θ₁)
      (fun i ↦ by
        fin_cases i
        · exact rfl
        · exact hh_eq.symm)
      (fun x hx hne ↦ hmax x.1 ((hsupp_iff x).mp hx)
        (fun hx₁ ↦ hne 0 (Subtype.ext hx₁)) (fun hx₂ ↦ hne 1 (Subtype.ext hx₂)))
    have hunif_coe : TendstoUniformly (fun N x ↦ scaledLogMean N (m N) x.1) h_ab atTop :=
      tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hunif
    have heq_f : (fun N (x : Icc a b) ↦ scaledLogMean N (m N) x.1) =
        (fun N (x : Icc a b) ↦ scaledLogMean N (m_ab N) x) := by
      ext N x; simp [scaledLogMean_apply, m_ab]
    rw [heq_f] at hunif_coe; exact hunif_coe.tendstoUniformlyOn
  let c : Fin 2 → Fin 2 → ℝ := ![ ![1, c₀], ![c₀⁻¹, 1] ]
  have hc_pos : ∀ i j : Fin 2, i ≠ j → 0 < c i j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [c]
  have hB01_ab : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ N in atTop,
      |occupationIntegral μ_ab (m_ab N) (Metric.ball (θStar_ab 1) δ) /
        occupationIntegral μ_ab (m_ab N) (Metric.ball (θStar_ab 0) δ) - c₀| ≤ ε := by
    intro ε hε
    filter_upwards [hB01 ε hε] with δ hN
    filter_upwards [hN] with N hN_bnd
    rwa [occupationIntegral_comap_Icc hcompl_zero (m N),
      occupationIntegral_comap_Icc hcompl_zero (m N)]
  have hmem_gt : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
  have hB_ab : ∀ i j : Fin 2, i ≠ j → ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ N in atTop,
      |occupationIntegral μ_ab (m_ab N) (Metric.ball (θStar_ab j) δ) /
        occupationIntegral μ_ab (m_ab N) (Metric.ball (θStar_ab i) δ) - c i j| ≤ ε := by
    intro i j hij ε hε
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hB01_ab ε hε
    · let η := min (ε * c₀ ^ 2 / 2) (c₀ / 2)
      have hη_pos : 0 < η := by positivity
      filter_upwards [hmem_gt, hB01_ab η hη_pos] with δ hδ_pos hN01
      filter_upwards [hN01, hm_ball_pos δ hδ_pos 0, hm_ball_pos δ hδ_pos 1] with N hN hp0 hp1
      set r := occupationIntegral μ_ab (m_ab N) (Metric.ball (θStar_ab 1) δ) /
        occupationIntegral μ_ab (m_ab N) (Metric.ball (θStar_ab 0) δ)
      have hr_pos : 0 < r := div_pos hp1 hp0
      have hr_ge : c₀ / 2 ≤ r := by
        have := (abs_le.mp (hN.trans (min_le_right _ _))).1; linarith
      have hinv_eq : occupationIntegral μ_ab (m_ab N) (Metric.ball (θStar_ab 0) δ) /
          occupationIntegral μ_ab (m_ab N) (Metric.ball (θStar_ab 1) δ) = r⁻¹ := by
        dsimp only [r]; rw [inv_div]
      change |occupationIntegral μ_ab (m_ab N) (Metric.ball (θStar_ab 0) δ) /
        occupationIntegral μ_ab (m_ab N) (Metric.ball (θStar_ab 1) δ) - c₀⁻¹| ≤ ε
      rw [hinv_eq, inv_sub_inv hr_pos.ne' hc₀_pos.ne', abs_div,
        abs_of_pos (mul_pos hr_pos hc₀_pos), abs_sub_comm]
      calc |r - c₀| / (r * c₀)
          ≤ (ε * c₀ ^ 2 / 2) / ((c₀ / 2) * c₀) := by
            gcongr; exact hN.trans (min_le_left _ _)
        _ = ε := by field_simp
    · exact absurd rfl hij
  have hdom_ab := keyLemma μ_ab m_ab θStar_ab hinj_ab hsub_ab hm_well_ab hm_ball_pos hA_ab
    c hc_pos hB_ab
  have hw_eq : keyLemmaWeight c = ![1 / (1 + c₀), c₀ / (1 + c₀)] := by
    have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have her1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    have hden_ne : 1 + c₀ ≠ 0 := by linarith
    ext i
    rw [keyLemmaWeight_apply]
    match i with
    | 0 => change (1 + ∑ j ∈ Finset.univ.erase (0 : Fin 2), c 0 j)⁻¹ = 1 / (1 + c₀)
           rw [her0, Finset.sum_singleton, one_div]; rfl
    | 1 => change (1 + ∑ j ∈ Finset.univ.erase (1 : Fin 2), c 1 j)⁻¹ = c₀ / (1 + c₀)
           rw [her1, Finset.sum_singleton]
           change (1 + c₀⁻¹)⁻¹ = c₀ / (1 + c₀); field_simp; ring
  rw [hw_eq] at hdom_ab
  have hθ_eq : (fun i : Fin 2 ↦ (θStar_ab i : ℝ)) = ![θ₁, θ₂] := by
    ext i; fin_cases i <;> rfl
  obtain ⟨_, _, hw_pos, hw_sum, hm_wellS, hlimS⟩ :=
    (isEmergingDominance_iff μ_ab m_ab θStar_ab ![1 / (1 + c₀), c₀ / (1 + c₀)]).mp hdom_ab
  have hlift : ∀ {N : ℕ}, Integrable (m_ab N) μ_ab → (0 ≤ᵐ[μ_ab] m_ab N) →
      Integrable (m N) μ ∧ (0 ≤ᵐ[μ] m N) ∧ ∫ θ, m N θ ∂μ = ∫ x : Icc a b, m_ab N x ∂μ_ab := by
    intro N hintS hnnS
    refine ⟨hmap_μ_ab ▸ (hemb.integrable_map_iff (g := m N)).mpr hintS, ?_, ?_⟩
    · rw [← hmap_μ_ab]; exact (hemb.ae_map_iff (p := fun y ↦ 0 ≤ m N y)).mpr hnnS
    · rw [← hmap_μ_ab, hemb.integral_map]
  rw [← hθ_eq, isEmergingDominance_iff]
  refine ⟨fun i j hij ↦ hinj_ab (Subtype.ext hij), ?_, hw_pos, hw_sum, ?_, ?_⟩
  · refine ⟨by { rintro _ ⟨i, rfl⟩
                 exact (hsupp_iff (θStar_ab i)).mp (hsub_ab.1 (Set.mem_range_self i)) },
        fun h_sup ↦ hsub_ab.2 fun x hx ↦ ?_⟩
    obtain ⟨i, hi⟩ := h_sup ((hsupp_iff x).mp hx)
    exact ⟨i, Subtype.ext hi⟩
  · filter_upwards [hm_wellS] with N ⟨hintS, hnnS, hposS⟩
    obtain ⟨hint, hnn, hint_eq⟩ := hlift hintS hnnS
    exact ⟨hint, hnn, hint_eq ▸ hposS⟩
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hlimS ⊢
    intro g
    let gS : Icc a b →ᵇ ℝ := g.compContinuous ⟨Subtype.val, continuous_subtype_val⟩
    have hlim_gS := hlimS gS
    have hrhs : ∫ x : Icc a b, gS x ∂(diracMixtureProbMeasure θStar_ab _
        (fun i ↦ (hw_pos i).le) hw_sum : Measure (Icc a b)) =
        ∫ θ, g θ ∂(diracMixtureProbMeasure (fun i ↦ (θStar_ab i : ℝ)) _
          (fun i ↦ (hw_pos i).le) hw_sum : Measure ℝ) := by
      rw [coe_diracMixtureProbMeasure, coe_diracMixtureProbMeasure,
        integral_diracMixtureMeasure _ _ (fun i ↦ (hw_pos i).le),
        integral_diracMixtureMeasure _ _ (fun i ↦ (hw_pos i).le)]; rfl
    rw [hrhs] at hlim_gS
    refine hlim_gS.congr' ?_
    filter_upwards [hm_wellS] with N ⟨hintS, hnnS, hposS⟩
    obtain ⟨hint, hnn, hint_eq⟩ := hlift hintS hnnS
    rw [coe_occupationProbMeasure_of_pos μ_ab hintS hnnS hposS,
      coe_occupationProbMeasure_of_pos μ hint hnn (hint_eq ▸ hposS),
      occupationMeasure_def, occupationMeasure_def,
      integral_smul_measure, integral_smul_measure]
    simp only [ENNReal.toReal_inv, smul_eq_mul, hint_eq]
    congr 1
    rw [integral_withDensity_eq_integral_toReal_smul₀ (f := fun x ↦ ENNReal.ofReal (m_ab N x))
        (ENNReal.measurable_ofReal.comp_aemeasurable hintS.aemeasurable)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ (f := fun θ ↦ ENNReal.ofReal (m N θ))
        (ENNReal.measurable_ofReal.comp_aemeasurable hint.aemeasurable)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← hmap_μ_ab, hemb.integral_map]
    refine integral_congr_ae (hnnS.mono fun x hx ↦ ?_)
    simp [gS, ENNReal.toReal_ofReal hx, m_ab]

end TwoPointIccFramework

/-! ### Boundary Two-Point Emerging Dominance (`Theorem 3`, `\label{theo:twodominance}`) -/

section BoundaryTwoPoint

/-- Exact exponential integral `∫_{a}^{a+δ} exp(-κ (θ - a)) dθ = (1 - exp(-κ δ)) / κ`
for `δ, κ > 0`. -/
private lemma integral_Ico_exp_neg_mul {a δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∫ θ in Ico a (a + δ), Real.exp (-κ * (θ - a)) = (1 - Real.exp (-κ * δ)) / κ := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hF : ∀ θ ∈ uIcc a (a + δ),
      HasDerivAt (fun x ↦ -κ⁻¹ * Real.exp (-κ * (x - a))) (Real.exp (-κ * (θ - a))) θ :=
    fun θ _ ↦ by
      have h1 := ((hasDerivAt_id' θ).sub_const a).const_mul (-κ)
      have h2 := (h1.exp).const_mul (-κ⁻¹)
      exact h2.congr_deriv (by have := hκ.ne'; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((Real.continuous_exp.comp
    (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, add_sub_cancel_left]; field_simp; ring

/-- Exact exponential integral `∫_{b-δ}^{b} exp(κ (θ - b)) dθ = (1 - exp(-κ δ)) / κ`
for `δ, κ > 0`. -/
private lemma integral_Ioc_exp_mul {b δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∫ θ in Ioc (b - δ) b, Real.exp (κ * (θ - b)) = (1 - Real.exp (-κ * δ)) / κ := by
  rw [← intervalIntegral.integral_of_le (by linarith)]
  have hG : ∀ θ ∈ uIcc (b - δ) b,
      HasDerivAt (fun x ↦ κ⁻¹ * Real.exp (κ * (x - b))) (Real.exp (κ * (θ - b))) θ := fun θ _ ↦ by
    have h1 := ((hasDerivAt_id' θ).sub_const b).const_mul κ
    have h2 := (h1.exp).const_mul κ⁻¹
    exact h2.congr_deriv (by have := hκ.ne'; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG ((Real.continuous_exp.comp
    (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _)]
  have hsub : b - δ - b = -δ := by ring
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, hsub, mul_neg]; ring

private lemma tendsto_one_sub_exp_mul {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ 1 - Real.exp (-((N : ℝ) * r) * δ)) atTop (𝓝 1) := by
  have hpow : Tendsto (fun N : ℕ ↦ (Real.exp (-(r * δ))) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith))
  simpa [← Real.exp_nat_mul, mul_assoc, mul_left_comm, mul_comm] using tendsto_const_nhds.sub hpow

/-- First-order MVT sandwich on `Ico a (a + δ)` and `Ioc (b - δ) b`. -/
private lemma mvt_sandwich_right {f f' : ℝ → ℝ} {a δ m₁ M₁ : ℝ}
    (hf_cont : ContinuousOn f (Icc a (a + δ)))
    (hf_deriv : ∀ x ∈ Ioo a (a + δ), HasDerivAt f (f' x) x)
    (hf'_bnd : ∀ x ∈ Ioo a (a + δ), m₁ ≤ f' x ∧ f' x ≤ M₁) :
    ∀ θ ∈ Ico a (a + δ), m₁ * (θ - a) ≤ f θ - f a ∧ f θ - f a ≤ M₁ * (θ - a) := by
  intro θ ⟨haθ, hθδ⟩
  rcases eq_or_lt_of_le haθ with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (hf_cont.mono (Icc_subset_Icc_right hθδ.le))
      (fun x hx ↦ hf_deriv x (Ioo_subset_Ioo_right hθδ.le hx))
    have hdiff : f θ - f a = f' c * (θ - a) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    have hbnd := hf'_bnd c (Ioo_subset_Ioo_right hθδ.le hc)
    rw [hdiff]; exact ⟨mul_le_mul_of_nonneg_right hbnd.1 (sub_nonneg.mpr haθ),
      mul_le_mul_of_nonneg_right hbnd.2 (sub_nonneg.mpr haθ)⟩

private lemma mvt_sandwich_left {f f' : ℝ → ℝ} {b δ m₁ M₁ : ℝ}
    (hf_cont : ContinuousOn f (Icc (b - δ) b))
    (hf_deriv : ∀ x ∈ Ioo (b - δ) b, HasDerivAt f (f' x) x)
    (hf'_bnd : ∀ x ∈ Ioo (b - δ) b, m₁ ≤ f' x ∧ f' x ≤ M₁) :
    ∀ θ ∈ Ioc (b - δ) b, M₁ * (θ - b) ≤ f θ - f b ∧ f θ - f b ≤ m₁ * (θ - b) := by
  intro θ ⟨hδθ, hθb⟩
  rcases eq_or_lt_of_le hθb with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (hf_cont.mono (Icc_subset_Icc_left hδθ.le))
      (fun x hx ↦ hf_deriv x (Ioo_subset_Ioo_left hδθ.le hx))
    have hdiff : f θ - f b = f' c * (θ - b) := by
      have : f b - f θ = f' c * (b - θ) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      linarith
    have hbnd := hf'_bnd c (Ioo_subset_Ioo_left hδθ.le hc)
    rw [hdiff]; exact ⟨mul_le_mul_of_nonpos_right hbnd.2 (sub_nonpos.mpr hθb),
      mul_le_mul_of_nonpos_right hbnd.1 (sub_nonpos.mpr hθb)⟩

/-- Right-endpoint exponential integral sandwich on `Ico a (a + δ)`. -/
private lemma setIntegral_Ico_exp_sandwich {a δ N : ℝ} (hδ : 0 < δ) (hN : 0 < N)
    {g m : ℝ → ℝ} (hint : IntegrableOn (fun θ ↦ g θ * m θ) (Ico a (a + δ)))
    {g_lo g_hi c_lo c_hi r_lo r_hi : ℝ}
    (hg_lo_nn : 0 ≤ g_lo) (hr_lo : 0 < r_lo) (hr_hi : 0 < r_hi)
    (hg_bnd : ∀ θ ∈ Ico a (a + δ), g_lo ≤ g θ ∧ g θ ≤ g_hi)
    (hm_nn : ∀ θ ∈ Ico a (a + δ), 0 ≤ m θ)
    (hm_bnd : ∀ θ ∈ Ico a (a + δ),
      Real.exp (c_lo + -(N * r_hi) * (θ - a)) ≤ m θ ∧
        m θ ≤ Real.exp (c_hi + -(N * r_lo) * (θ - a))) :
    g_lo * Real.exp c_lo * ((1 - Real.exp (-(N * r_hi) * δ)) / (N * r_hi)) ≤
        ∫ θ in Ico a (a + δ), g θ * m θ ∧
      ∫ θ in Ico a (a + δ), g θ * m θ ≤
        g_hi * Real.exp c_hi * ((1 - Real.exp (-(N * r_lo) * δ)) / (N * r_lo)) := by
  have hexp_int : ∀ C q : ℝ, IntegrableOn (fun θ ↦ C * Real.exp (-(N * q) * (θ - a)))
      (Ico a (a + δ)) := fun C q ↦
    ((Continuous.const_mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))) C).integrableOn_Icc).mono_set
      Ico_subset_Icc_self
  refine ⟨?_, ?_⟩
  · rw [← integral_Ico_exp_neg_mul hδ (mul_pos hN hr_hi), ← integral_const_mul]
    refine setIntegral_mono_on (hexp_int _ _) hint measurableSet_Ico fun θ hθ ↦ ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul (hg_bnd θ hθ).1 (hm_bnd θ hθ).1 (Real.exp_pos _).le
      (hg_lo_nn.trans (hg_bnd θ hθ).1)
  · rw [← integral_Ico_exp_neg_mul hδ (mul_pos hN hr_lo), ← integral_const_mul]
    refine setIntegral_mono_on hint (hexp_int _ _) measurableSet_Ico fun θ hθ ↦ ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul (hg_bnd θ hθ).2 (hm_bnd θ hθ).2 (hm_nn θ hθ)
      (hg_lo_nn.trans ((hg_bnd θ hθ).1.trans (hg_bnd θ hθ).2))

/-- Left-endpoint exponential integral sandwich on `Ioc (b - δ) b`. -/
private lemma setIntegral_Ioc_exp_sandwich {b δ N : ℝ} (hδ : 0 < δ) (hN : 0 < N)
    {g m : ℝ → ℝ} (hint : IntegrableOn (fun θ ↦ g θ * m θ) (Ioc (b - δ) b))
    {g_lo g_hi c_lo c_hi r_lo r_hi : ℝ}
    (hg_lo_nn : 0 ≤ g_lo) (hr_lo : 0 < r_lo) (hr_hi : 0 < r_hi)
    (hg_bnd : ∀ θ ∈ Ioc (b - δ) b, g_lo ≤ g θ ∧ g θ ≤ g_hi)
    (hm_nn : ∀ θ ∈ Ioc (b - δ) b, 0 ≤ m θ)
    (hm_bnd : ∀ θ ∈ Ioc (b - δ) b,
      Real.exp (c_lo + (N * r_hi) * (θ - b)) ≤ m θ ∧
        m θ ≤ Real.exp (c_hi + (N * r_lo) * (θ - b))) :
    g_lo * Real.exp c_lo * ((1 - Real.exp (-(N * r_hi) * δ)) / (N * r_hi)) ≤
        ∫ θ in Ioc (b - δ) b, g θ * m θ ∧
      ∫ θ in Ioc (b - δ) b, g θ * m θ ≤
        g_hi * Real.exp c_hi * ((1 - Real.exp (-(N * r_lo) * δ)) / (N * r_lo)) := by
  have hexp_int : ∀ C q : ℝ, IntegrableOn (fun θ ↦ C * Real.exp ((N * q) * (θ - b)))
      (Ioc (b - δ) b) := fun C q ↦
    (Continuous.const_mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))) C).integrableOn_Ioc
  refine ⟨?_, ?_⟩
  · rw [← integral_Ioc_exp_mul hδ (mul_pos hN hr_hi), ← integral_const_mul]
    refine setIntegral_mono_on (hexp_int _ _) hint measurableSet_Ioc fun θ hθ ↦ ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul (hg_bnd θ hθ).1 (hm_bnd θ hθ).1 (Real.exp_pos _).le
      (hg_lo_nn.trans (hg_bnd θ hθ).1)
  · rw [← integral_Ioc_exp_mul hδ (mul_pos hN hr_lo), ← integral_const_mul]
    refine setIntegral_mono_on hint (hexp_int _ _) measurableSet_Ioc fun θ hθ ↦ ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul (hg_bnd θ hθ).2 (hm_bnd θ hθ).2 (hm_nn θ hθ)
      (hg_lo_nn.trans ((hg_bnd θ hθ).1.trans (hg_bnd θ hθ).2))

/-- Boundary ratio asymptotics near `a` and `b` for Theorem 3. -/
private lemma boundary_ratio_near_zero {a b : ℝ} (hab : a < b)
    (μ : Measure ℝ) (g_μ : ℝ → ℝ)
    (hμ_dens : μ = (volume.restrict (Icc a b)).withDensity (fun θ ↦ ENNReal.ofReal (g_μ θ)))
    (hg_cont : ContinuousOn g_μ (Icc a b)) (hg_nn : ∀ θ ∈ Icc a b, 0 ≤ g_μ θ)
    (hga_pos : 0 < g_μ a) (hgb_pos : 0 < g_μ b) (m : ℕ → ℝ → ℝ)
    (hm : ∀ᶠ N in atTop, ContinuousOn (m N) (Icc a b) ∧ ∀ θ ∈ Icc a b, 0 < m N θ)
    (h h' : ℝ → ℝ) (hh'_cont : ContinuousOn h' (Icc a b))
    (hhab : h a = h b) (hh'a_neg : h' a < 0) (hh'b_pos : 0 < h' b) (d₁ d₂ : ℝ)
    (hd₁ : Tendsto (fun N : ℕ ↦ (N : ℝ) * (scaledLogMean N (m N) a - h a)) atTop (𝓝 d₁))
    (hd₂ : Tendsto (fun N : ℕ ↦ (N : ℝ) * (scaledLogMean N (m N) b - h b)) atTop (𝓝 d₂))
    (h'_N : ℕ → ℝ → ℝ)
    (hh_N_deriv : ∀ᶠ N in atTop, ∀ θ ∈ Icc a b,
      HasDerivWithinAt (scaledLogMean N (m N)) (h'_N N θ) (Icc a b) θ)
    (hunif'_a : ∀ᶠ δ in 𝓝[>] (0 : ℝ), TendstoUniformlyOn h'_N h' atTop (Icc a (a + δ)))
    (hunif'_b : ∀ᶠ δ in 𝓝[>] (0 : ℝ), TendstoUniformlyOn h'_N h' atTop (Icc (b - δ) b))
    (ha_mem : a ∈ Icc a b) (hb_mem : b ∈ Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ N in atTop,
      |occupationIntegral μ (m N) (Subtype.val '' Metric.ball (⟨b, hb_mem⟩ : Icc a b) δ) /
        occupationIntegral μ (m N) (Subtype.val '' Metric.ball (⟨a, ha_mem⟩ : Icc a b) δ) -
        (Real.exp d₂ * g_μ b / h' b) / (Real.exp d₁ * g_μ a / (-h' a))| ≤ ε := by
  set c₀ : ℝ := (Real.exp d₂ * g_μ b / h' b) / (Real.exp d₁ * g_μ a / (-h' a))
  let F_val : ℝ → ℝ := fun s ↦
    ((g_μ b + s) * Real.exp (d₂ + s) / (h' b - 2 * s)) /
      ((g_μ a - s) * Real.exp (d₁ - s) / (-(h' a - 2 * s)))
  have hF0 : F_val 0 = c₀ := by dsimp only [F_val, c₀]; simp; ring
  have hF_cont : ContinuousAt F_val 0 := by
    refine ContinuousAt.div
      (((continuousAt_const.add continuousAt_id).mul (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.add continuousAt_id))).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by linarith))
      (((continuousAt_const.sub continuousAt_id).mul (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.sub continuousAt_id))).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).neg (by linarith)) ?_
    simp only [sub_zero, mul_zero]
    exact (div_pos (mul_pos hga_pos (Real.exp_pos _)) (neg_pos.mpr hh'a_neg)).ne'
  obtain ⟨t₁, ht₁_pos, ht₁⟩ := Metric.continuousAt_iff.mp hF_cont (ε / 2) (by positivity)
  have hha_pos : 0 < (-h' a) / 4 := by linarith
  have hhb_pos : 0 < h' b / 4 := by linarith
  set t := min (t₁ / 2) (min (min (g_μ a / 2) (g_μ b / 2)) (min ((-h' a) / 4) (h' b / 4)))
  have ht_pos : 0 < t := by positivity
  have ht_ga : t ≤ g_μ a / 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht_gb : t ≤ g_μ b / 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht_ha : t ≤ (-h' a) / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_hb : t ≤ h' b / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht_t₁ : t ≤ t₁ / 2 := min_le_left _ _
  have hU_close : |F_val t - c₀| < ε / 2 := by
    have := ht₁ (show dist t 0 < t₁ by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith)
    rwa [Real.dist_eq, hF0] at this
  have hL_close : |F_val (-t) - c₀| < ε / 2 := by
    have := ht₁ (show dist (-t) 0 < t₁ by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht_pos]; linarith)
    rwa [Real.dist_eq, hF0] at this
  obtain ⟨δg_a, hδg_a_pos, hδg_a⟩ := Metric.continuousWithinAt_iff.mp (hg_cont a ha_mem) t ht_pos
  obtain ⟨δg_b, hδg_b_pos, hδg_b⟩ := Metric.continuousWithinAt_iff.mp (hg_cont b hb_mem) t ht_pos
  obtain ⟨δh_a, hδh_a_pos, hδh_a⟩ :=
    Metric.continuousWithinAt_iff.mp (hh'_cont a ha_mem) t ht_pos
  obtain ⟨δh_b, hδh_b_pos, hδh_b⟩ :=
    Metric.continuousWithinAt_iff.mp (hh'_cont b hb_mem) t ht_pos
  have hδ_bound_pos : (0 : ℝ) < min (min ((b - a) / 2) (min δg_a δg_b)) (min δh_a δh_b) := by
    have : 0 < (b - a) / 2 := by linarith
    positivity
  have hδ_small : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      δ < min (min ((b - a) / 2) (min δg_a δg_b)) (min δh_a δh_b) :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hδ_bound_pos) fun _ h ↦ h.2
  filter_upwards [self_mem_nhdsWithin, hδ_small, hunif'_a, hunif'_b] with
    δ (hδ_pos : 0 < δ) hδ_lt hunif'_aδ hunif'_bδ
  have hδ_ba : δ < (b - a) / 2 :=
    lt_of_lt_of_le hδ_lt ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_ga : δ < δg_a :=
    lt_of_lt_of_le hδ_lt ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_gb : δ < δg_b :=
    lt_of_lt_of_le hδ_lt ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ_ha : δ < δh_a := lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_hb : δ < δh_b := lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans (min_le_right _ _))
  have hball_a_eq : Subtype.val '' Metric.ball (⟨a, ha_mem⟩ : Icc a b) δ = Ico a (a + δ) := by
    ext y; simp only [Set.mem_image, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.mem_Ico]
    refine ⟨fun ⟨x, hd, hx⟩ ↦ hx ▸ ?_, fun ⟨hay, hyd⟩ ↦ ⟨⟨y, ⟨hay, by linarith⟩⟩, ?_, rfl⟩⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr x.2.1)] at hd; exact ⟨x.2.1, by linarith⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hay)]; linarith
  have hball_b_eq : Subtype.val '' Metric.ball (⟨b, hb_mem⟩ : Icc a b) δ = Ioc (b - δ) b := by
    ext y; simp only [Set.mem_image, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.mem_Ioc]
    refine ⟨fun ⟨x, hd, hx⟩ ↦ hx ▸ ?_, fun ⟨hdy, hyb⟩ ↦ ⟨⟨y, ⟨by linarith, hyb⟩⟩, ?_, rfl⟩⟩
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr x.2.2)] at hd; exact ⟨by linarith, x.2.2⟩
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyb)]; linarith
  have hsub_a_ab : Icc a (a + δ) ⊆ Icc a b := fun θ hθ ↦ ⟨hθ.1, by linarith [hθ.2]⟩
  have hsub_b_ab : Icc (b - δ) b ⊆ Icc a b := fun θ hθ ↦ ⟨by linarith [hθ.1], hθ.2⟩
  have hbnd_a : ∀ {f : ℝ → ℝ} {δ₁ : ℝ},
      (∀ ⦃x : ℝ⦄, x ∈ Icc a b → dist x a < δ₁ → dist (f x) (f a) < t) → δ < δ₁ →
      ∀ θ ∈ Icc a (a + δ), f a - t ≤ f θ ∧ f θ ≤ f a + t := fun hf hδ₁ θ hθ ↦ by
    have h1 := hf (hsub_a_ab hθ) (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hθ.1)]; linarith [hθ.2])
    rw [Real.dist_eq] at h1
    exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
  have hbnd_b : ∀ {f : ℝ → ℝ} {δ₁ : ℝ},
      (∀ ⦃x : ℝ⦄, x ∈ Icc a b → dist x b < δ₁ → dist (f x) (f b) < t) → δ < δ₁ →
      ∀ θ ∈ Icc (b - δ) b, f b - t ≤ f θ ∧ f θ ≤ f b + t := fun hf hδ₁ θ hθ ↦ by
    have h1 := hf (hsub_b_ab hθ) (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hθ.2)]; linarith [hθ.1])
    rw [Real.dist_eq] at h1
    exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
  have hga_bnd := hbnd_a hδg_a hδ_ga
  have hgb_bnd := hbnd_b hδg_b hδ_gb
  have hha_bnd := hbnd_a hδh_a hδ_ha
  have hhb_bnd := hbnd_b hδh_b hδ_hb
  set r₁_hi : ℝ := -(h' a - 2 * t)
  set r₁_lo : ℝ := -(h' a + 2 * t)
  set r₂_lo : ℝ := h' b - 2 * t
  set r₂_hi : ℝ := h' b + 2 * t
  have hr₁_hi_pos : 0 < r₁_hi := by dsimp only [r₁_hi]; linarith
  have hr₁_lo_pos : 0 < r₁_lo := by dsimp only [r₁_lo]; linarith
  have hr₂_lo_pos : 0 < r₂_lo := by dsimp only [r₂_lo]; linarith
  have hr₂_hi_pos : 0 < r₂_hi := by dsimp only [r₂_hi]; linarith
  have hlim_ab : ∀ (cb db rb ca da ra : ℝ), 0 < ca → 0 < rb → 0 < ra →
      Tendsto (fun N : ℕ ↦ (cb * Real.exp db * ((1 - Real.exp (-((N : ℝ) * rb) * δ)) / rb)) /
        (ca * Real.exp da * ((1 - Real.exp (-((N : ℝ) * ra) * δ)) / ra))) atTop
        (𝓝 ((cb * Real.exp db / rb) / (ca * Real.exp da / ra))) := by
    intro cb db rb ca da ra hca hrb hra
    have hden : ca * Real.exp da * (1 / ra) ≠ 0 := by positivity
    have hlim := ((tendsto_const_nhds (x := cb * Real.exp db)).mul
        ((tendsto_one_sub_exp_mul hrb hδ_pos).div_const rb)).div
      ((tendsto_const_nhds (x := ca * Real.exp da)).mul
        ((tendsto_one_sub_exp_mul hra hδ_pos).div_const ra)) hden
    convert hlim using 1; ring
  have hA_lim : Tendsto (fun N : ℕ ↦
      ((g_μ b + t) * Real.exp (d₂ + t) * ((1 - Real.exp (-((N : ℝ) * r₂_lo) * δ)) / r₂_lo)) /
      ((g_μ a - t) * Real.exp (d₁ - t) * ((1 - Real.exp (-((N : ℝ) * r₁_hi) * δ)) / r₁_hi)))
      atTop (𝓝 (F_val t)) :=
    hlim_ab (g_μ b + t) (d₂ + t) r₂_lo (g_μ a - t) (d₁ - t) r₁_hi (by linarith) hr₂_lo_pos
      hr₁_hi_pos
  have hB_lim : Tendsto (fun N : ℕ ↦
      ((g_μ b - t) * Real.exp (d₂ - t) * ((1 - Real.exp (-((N : ℝ) * r₂_hi) * δ)) / r₂_hi)) /
      ((g_μ a + t) * Real.exp (d₁ + t) * ((1 - Real.exp (-((N : ℝ) * r₁_lo) * δ)) / r₁_lo)))
      atTop (𝓝 (F_val (-t))) := by
    have h1 := hlim_ab (g_μ b - t) (d₂ - t) r₂_hi (g_μ a + t) (d₁ + t) r₁_lo (by linarith)
      hr₂_hi_pos hr₁_lo_pos
    have h2 : ((g_μ b - t) * Real.exp (d₂ - t) / r₂_hi) /
        ((g_μ a + t) * Real.exp (d₁ + t) / r₁_lo) = F_val (-t) := by
      dsimp only [F_val, r₂_hi, r₁_lo]; congr 1 <;> ring_nf
    rwa [h2] at h1
  have hunif'_a_ev := eventually_abs_sub_le_of_unif hunif'_aδ ht_pos
  have hunif'_b_ev := eventually_abs_sub_le_of_unif hunif'_bδ ht_pos
  have hd₁_ev := eventually_abs_sub_le_of_tendsto hd₁ ht_pos
  have hd₂_ev := eventually_abs_sub_le_of_tendsto hd₂ ht_pos
  let DenLo : ℕ → ℝ := fun N ↦ (g_μ a - t) * Real.exp ((N : ℝ) * h a + (d₁ - t)) *
    ((1 - Real.exp (-((N : ℝ) * r₁_hi) * δ)) / ((N : ℝ) * r₁_hi))
  let DenHi : ℕ → ℝ := fun N ↦ (g_μ a + t) * Real.exp ((N : ℝ) * h a + (d₁ + t)) *
    ((1 - Real.exp (-((N : ℝ) * r₁_lo) * δ)) / ((N : ℝ) * r₁_lo))
  let NumLo : ℕ → ℝ := fun N ↦ (g_μ b - t) * Real.exp ((N : ℝ) * h b + (d₂ - t)) *
    ((1 - Real.exp (-((N : ℝ) * r₂_hi) * δ)) / ((N : ℝ) * r₂_hi))
  let NumHi : ℕ → ℝ := fun N ↦ (g_μ b + t) * Real.exp ((N : ℝ) * h b + (d₂ + t)) *
    ((1 - Real.exp (-((N : ℝ) * r₂_lo) * δ)) / ((N : ℝ) * r₂_lo))
  have hIco_sub : Ico a (a + δ) ⊆ Icc a b := Ico_subset_Icc_self.trans hsub_a_ab
  have hIoc_sub : Ioc (b - δ) b ⊆ Icc a b := Ioc_subset_Icc_self.trans hsub_b_ab
  have hstep : ∀ᶠ N : ℕ in atTop,
      0 < DenLo N ∧ 0 < NumLo N ∧
      (DenLo N ≤ occupationIntegral μ (m N)
          (Subtype.val '' Metric.ball (⟨a, ha_mem⟩ : Icc a b) δ) ∧
        occupationIntegral μ (m N)
          (Subtype.val '' Metric.ball (⟨a, ha_mem⟩ : Icc a b) δ) ≤ DenHi N) ∧
      (NumLo N ≤ occupationIntegral μ (m N)
          (Subtype.val '' Metric.ball (⟨b, hb_mem⟩ : Icc a b) δ) ∧
        occupationIntegral μ (m N)
          (Subtype.val '' Metric.ball (⟨b, hb_mem⟩ : Icc a b) δ) ≤ NumHi N) := by
    filter_upwards [eventually_ge_atTop 1, hm, hh_N_deriv, hunif'_a_ev, hunif'_b_ev,
      hd₁_ev, hd₂_ev] with N hN1 ⟨hcontN, hposN⟩ hhN_der ha_der hb_der hd₁N hd₂N
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hm_exp : ∀ θ ∈ Icc a b, m N θ = Real.exp ((N : ℝ) * scaledLogMean N (m N) θ) :=
      fun θ hθ ↦ by
        rw [scaledLogMean_apply, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul,
          Real.exp_log (hposN θ hθ)]
    have hhN_cont : ContinuousOn (scaledLogMean N (m N)) (Icc a b) := by
      have : scaledLogMean N (m N) = fun θ ↦ (N : ℝ)⁻¹ * Real.log (m N θ) := by
        ext θ; rw [scaledLogMean_apply]
      rw [this]; exact continuousOn_const.mul
        (Real.continuousOn_log.comp hcontN fun θ hθ ↦ (hposN θ hθ).ne')
    have hmvt_a := mvt_sandwich_right (m₁ := h' a - 2 * t) (M₁ := h' a + 2 * t)
      (hhN_cont.mono hsub_a_ab)
      (fun x hx ↦ (hhN_der x (hsub_a_ab (Ioo_subset_Icc_self hx))).hasDerivAt
        (Icc_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])))
      (fun x hx ↦ by
        have hx' := Ioo_subset_Icc_self hx
        have h1 := abs_le.mp (ha_der x hx'); have h2 := hha_bnd x hx'
        exact ⟨by linarith, by linarith⟩)
    have hmvt_b := mvt_sandwich_left (m₁ := h' b - 2 * t) (M₁ := h' b + 2 * t)
      (hhN_cont.mono hsub_b_ab)
      (fun x hx ↦ (hhN_der x (hsub_b_ab (Ioo_subset_Icc_self hx))).hasDerivAt
        (Icc_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])))
      (fun x hx ↦ by
        have hx' := Ioo_subset_Icc_self hx
        have h1 := abs_le.mp (hb_der x hx'); have h2 := hhb_bnd x hx'
        exact ⟨by linarith, by linarith⟩)
    have hcont_gm : ContinuousOn (fun θ ↦ g_μ θ * m N θ) (Icc a b) := hg_cont.mul hcontN
    have hpos_term : ∀ {g₀ h₀ d₀ r : ℝ}, 0 < g₀ → 0 < r →
        0 < g₀ * Real.exp ((N : ℝ) * h₀ + d₀) *
          ((1 - Real.exp (-((N : ℝ) * r) * δ)) / ((N : ℝ) * r)) := fun {g₀ h₀ d₀ r} hg₀ hr ↦
      mul_pos (mul_pos hg₀ (Real.exp_pos _)) (div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
        (by nlinarith [mul_pos hN_pos hr]))) (mul_pos hN_pos hr))
    refine ⟨hpos_term (by linarith) hr₁_hi_pos, hpos_term (by linarith) hr₂_hi_pos, ?_, ?_⟩
    · rw [hball_a_eq,
        occupationIntegral_eq_setIntegral_mul hμ_dens hg_cont hg_nn hIco_sub measurableSet_Ico]
      refine setIntegral_Ico_exp_sandwich hδ_pos hN_pos
        ((hcont_gm.integrableOn_Icc).mono_set hIco_sub) (by linarith) hr₁_lo_pos hr₁_hi_pos
        (fun θ hθ ↦ hga_bnd θ (Ico_subset_Icc_self hθ))
        (fun θ hθ ↦ (hposN θ (hIco_sub hθ)).le) fun θ hθ ↦ ?_
      rw [hm_exp θ (hIco_sub hθ)]
      have hd_b := abs_le.mp hd₁N; have hm_b := hmvt_a θ hθ
      have hm1 := mul_le_mul_of_nonneg_left hm_b.1 hN_pos.le
      have hm2 := mul_le_mul_of_nonneg_left hm_b.2 hN_pos.le
      exact ⟨Real.exp_le_exp.mpr (by dsimp only [r₁_hi]; linarith),
        Real.exp_le_exp.mpr (by dsimp only [r₁_lo]; linarith)⟩
    · rw [hball_b_eq,
        occupationIntegral_eq_setIntegral_mul hμ_dens hg_cont hg_nn hIoc_sub measurableSet_Ioc]
      refine setIntegral_Ioc_exp_sandwich hδ_pos hN_pos
        ((hcont_gm.integrableOn_Icc).mono_set hIoc_sub) (by linarith) hr₂_lo_pos hr₂_hi_pos
        (fun θ hθ ↦ hgb_bnd θ (Ioc_subset_Icc_self hθ))
        (fun θ hθ ↦ (hposN θ (hIoc_sub hθ)).le) fun θ hθ ↦ ?_
      rw [hm_exp θ (hIoc_sub hθ)]
      have hd_b := abs_le.mp hd₂N; have hm_b := hmvt_b θ hθ
      have hm1 := mul_le_mul_of_nonneg_left hm_b.1 hN_pos.le
      have hm2 := mul_le_mul_of_nonneg_left hm_b.2 hN_pos.le
      exact ⟨Real.exp_le_exp.mpr (by dsimp only [r₂_hi]; linarith),
        Real.exp_le_exp.mpr (by dsimp only [r₂_lo]; linarith)⟩
  refine eventually_abs_div_sub_le_of_sandwich hε hU_close hL_close
    (hstep.mono fun _ h ↦ h.1) (hstep.mono fun _ h ↦ h.2.1)
    (hstep.mono fun _ h ↦ h.2.2.1) (hstep.mono fun _ h ↦ h.2.2.2) ?_ ?_
  · refine hA_lim.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [NumHi, DenLo]; simp only [Real.exp_add, hhab]
    have he_ne : Real.exp ((N : ℝ) * h b) ≠ 0 := (Real.exp_pos _).ne'
    have hr1_ne : r₁_hi ≠ 0 := hr₁_hi_pos.ne'
    have hr2_ne : r₂_lo ≠ 0 := hr₂_lo_pos.ne'
    field_simp
  · refine hB_lim.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [NumLo, DenHi]; simp only [Real.exp_add, hhab]
    have he_ne : Real.exp ((N : ℝ) * h b) ≠ 0 := (Real.exp_pos _).ne'
    have hr1_ne : r₁_lo ≠ 0 := hr₁_lo_pos.ne'
    have hr2_ne : r₂_hi ≠ 0 := hr₂_hi_pos.ne'
    field_simp

/-- **Theorem 3 (`\label{theo:twodominance}`, lines 478–496, proof lines 1551–1639)**:
Boundary two-point emerging dominance on `[a, b]` when `μ` has continuous density `g_μ` positive
at `a` and `b`, `h_N := scaledLogMean N (m N) → h` uniformly on `[a, b]`, `{a, b}` are the unique
global maximizers of `h` on `supp(μ)` with `h(a) = h(b)`, `h'(a) < 0`, `h'(b) > 0`,
`N(h_N(a) - h(a)) → d₁`, `N(h_N(b) - h(b)) → d₂`, and `h'_N → h'` uniformly near `a` and `b`. -/
theorem emergingDominance_two_point_boundary {a b : ℝ} (hab : a < b)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (g_μ : ℝ → ℝ)
    (hμ_dens : μ = (volume.restrict (Icc a b)).withDensity (fun θ ↦ ENNReal.ofReal (g_μ θ)))
    (hg_cont : ContinuousOn g_μ (Icc a b)) (hg_nn : ∀ θ ∈ Icc a b, 0 ≤ g_μ θ)
    (hga_pos : 0 < g_μ a) (hgb_pos : 0 < g_μ b) (m : ℕ → ℝ → ℝ)
    (hm : ∀ᶠ N in atTop, ContinuousOn (m N) (Icc a b) ∧ ∀ θ ∈ Icc a b, 0 < m N θ)
    (h h' : ℝ → ℝ)
    (hunif : TendstoUniformlyOn (fun N ↦ scaledLogMean N (m N)) h atTop (Icc a b))
    (hh_deriv : ∀ θ ∈ Icc a b, HasDerivWithinAt h (h' θ) (Icc a b) θ)
    (hh'_cont : ContinuousOn h' (Icc a b))
    (hmax : ∀ θ ∈ Measure.support μ, θ ≠ a → θ ≠ b → h θ < h a)
    (hhab : h a = h b) (hh'a_neg : h' a < 0) (hh'b_pos : 0 < h' b) (d₁ d₂ : ℝ)
    (hd₁ : Tendsto (fun N : ℕ ↦ (N : ℝ) * (scaledLogMean N (m N) a - h a)) atTop (𝓝 d₁))
    (hd₂ : Tendsto (fun N : ℕ ↦ (N : ℝ) * (scaledLogMean N (m N) b - h b)) atTop (𝓝 d₂))
    (h'_N : ℕ → ℝ → ℝ)
    (hh_N_deriv : ∀ᶠ N in atTop, ∀ θ ∈ Icc a b,
      HasDerivWithinAt (scaledLogMean N (m N)) (h'_N N θ) (Icc a b) θ)
    (hunif'_a : ∀ᶠ δ in 𝓝[>] (0 : ℝ), TendstoUniformlyOn h'_N h' atTop (Icc a (a + δ)))
    (hunif'_b : ∀ᶠ δ in 𝓝[>] (0 : ℝ), TendstoUniformlyOn h'_N h' atTop (Icc (b - δ) b)) :
    IsEmergingDominance μ m ![a, b]
      ![(-Real.exp d₁ * g_μ a / h' a) /
          (Real.exp d₂ * g_μ b / h' b - Real.exp d₁ * g_μ a / h' a),
        (Real.exp d₂ * g_μ b / h' b) /
          (Real.exp d₂ * g_μ b / h' b - Real.exp d₁ * g_μ a / h' a)] := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hh_cont : ContinuousOn h (Icc a b) := HasDerivWithinAt.continuousOn hh_deriv
  set α₁ : ℝ := Real.exp d₁ * g_μ a / (-h' a)
  set α₂ : ℝ := Real.exp d₂ * g_μ b / h' b
  have hα₁_pos : 0 < α₁ := div_pos (mul_pos (Real.exp_pos _) hga_pos) (neg_pos.mpr hh'a_neg)
  have hα₂_pos : 0 < α₂ := div_pos (mul_pos (Real.exp_pos _) hgb_pos) hh'b_pos
  set c₀ : ℝ := α₂ / α₁
  have hc₀_pos : 0 < c₀ := div_pos hα₂_pos hα₁_pos
  have hdom := emergingDominance_Icc_of_two_maxima hab μ g_μ hμ_dens hg_cont ha_mem hb_mem
    hab.ne hga_pos hgb_pos m hm h hunif hh_cont hmax hhab hc₀_pos
    (fun _ hε ↦ boundary_ratio_near_zero hab μ g_μ hμ_dens hg_cont hg_nn hga_pos hgb_pos
      m hm h h' hh'_cont hhab hh'a_neg hh'b_pos d₁ d₂ hd₁ hd₂ h'_N hh_N_deriv
      hunif'_a hunif'_b ha_mem hb_mem hε)
  have hα₁_eq : -Real.exp d₁ * g_μ a / h' a = α₁ := by
    have : h' a ≠ 0 := hh'a_neg.ne
    dsimp only [α₁]; field_simp
  have hden_eq : Real.exp d₂ * g_μ b / h' b - Real.exp d₁ * g_μ a / h' a = α₂ + α₁ := by
    have : h' a ≠ 0 := hh'a_neg.ne
    dsimp only [α₁, α₂]; field_simp; ring
  have hw_eq : ![1 / (1 + c₀), c₀ / (1 + c₀)] =
      ![(-Real.exp d₁ * g_μ a / h' a) /
          (Real.exp d₂ * g_μ b / h' b - Real.exp d₁ * g_μ a / h' a),
        (Real.exp d₂ * g_μ b / h' b) /
          (Real.exp d₂ * g_μ b / h' b - Real.exp d₁ * g_μ a / h' a)] := by
    rw [hα₁_eq, hden_eq]
    have hα₁_ne : α₁ ≠ 0 := hα₁_pos.ne'
    have hsum_ne : α₂ + α₁ ≠ 0 := (add_pos hα₂_pos hα₁_pos).ne'
    have hc1_ne : 1 + c₀ ≠ 0 := by linarith
    ext i
    match i with
    | 0 => change 1 / (1 + α₂ / α₁) = α₁ / (α₂ + α₁); field_simp; ring
    | 1 => change (α₂ / α₁) / (1 + α₂ / α₁) = α₂ / (α₂ + α₁); field_simp; ring
  rwa [← hw_eq]

/-- Counterexample showing that Theorem 3 (`\label{theo:twodominance}`, lines 478–496) requires
endpoint density positivity `0 < g_μ a` and `0 < g_μ b` even when `a, b ∈ supp(μ)` and `g_μ` is
continuous on `[a, b]`: taking `[a, b] = [0, 1]`, `g_μ(θ) = 3θ^2`, and
`m_N(θ) = exp(N (2θ - 1)^2)`, every literal hypothesis of Theorem 3 holds (`supp(μ) = [0, 1]`,
`g_μ(0) = 0`), yet no positive-weight two-point emerging dominance holds at `{0, 1}`. -/
theorem two_point_boundary_zero_density_counterexample :
    let g_μ : ℝ → ℝ := fun θ ↦ 3 * θ ^ 2
    let μ : Measure ℝ :=
      (volume.restrict (Icc 0 1)).withDensity (fun θ ↦ ENNReal.ofReal (g_μ θ))
    let m : ℕ → ℝ → ℝ := fun N θ ↦ Real.exp ((N : ℝ) * (2 * θ - 1) ^ 2)
    let h : ℝ → ℝ := fun θ ↦ (2 * θ - 1) ^ 2
    let h' : ℝ → ℝ := fun θ ↦ 4 * (2 * θ - 1)
    ∃ (hμ_prob : IsProbabilityMeasure μ),
      ContinuousOn g_μ (Icc 0 1) ∧
      (∀ θ ∈ Icc 0 1, 0 ≤ g_μ θ) ∧
      g_μ 0 = 0 ∧
      0 ∈ Measure.support μ ∧ 1 ∈ Measure.support μ ∧
      TendstoUniformlyOn (fun N ↦ scaledLogMean N (m N)) h atTop (Icc 0 1) ∧
      (∀ θ ∈ Icc 0 1, HasDerivWithinAt h (h' θ) (Icc 0 1) θ) ∧
      ContinuousOn h' (Icc 0 1) ∧
      (∀ θ ∈ Measure.support μ, θ ≠ 0 → θ ≠ 1 → h θ < h 0) ∧
      0 < h 0 ∧ h 0 = h 1 ∧ h' 0 < 0 ∧ 0 < h' 1 ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ) * (scaledLogMean N (m N) 0 - h 0)) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ) * (scaledLogMean N (m N) 1 - h 1)) atTop (𝓝 0) ∧
      (∀ᶠ N in atTop, ∀ θ ∈ Icc 0 1,
        HasDerivWithinAt (scaledLogMean N (m N)) (h' θ) (Icc 0 1) θ) ∧
      (¬ ∃ w : Fin 2 → ℝ, @IsEmergingDominance _ _ _ _ μ hμ_prob m 2 ![0, 1] w) := by
  intro g_μ μ m h h'
  have hg_cont : ContinuousOn g_μ (Icc 0 1) :=
    (continuous_const.mul (continuous_pow 2)).continuousOn
  have hg_nn : ∀ θ ∈ Icc 0 1, 0 ≤ g_μ θ := fun θ _ ↦ by dsimp only [g_μ]; positivity
  have hIcc_int : ∫ θ in Icc (0 : ℝ) 1, g_μ θ = 1 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one)]
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 3) (g_μ θ) θ :=
      fun θ _ ↦ by simpa [g_μ] using hasDerivAt_pow 3 θ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1)]
    norm_num
  have hIsProb : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (hg_cont.integrableOn_Icc) (ae_restrict_of_forall_mem measurableSet_Icc hg_nn),
      hIcc_int, ENNReal.ofReal_one]
  have hsupp_eq : Measure.support μ = Icc (0 : ℝ) 1 := by
    refine Subset.antisymm (compl_Icc_measure_zero_and_support_subset (μ := μ) rfl).2 ?_
    have hIoo_sub : Ioo (0 : ℝ) 1 ⊆ Measure.support μ := fun θ hθ ↦
      (mem_support_and_ssubset_of_withDensity zero_lt_one (μ := μ) rfl hg_cont
        (Ioo_subset_Icc_self hθ) (mul_pos (by norm_num) (sq_pos_of_pos hθ.1))).1
    rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact (Measure.isClosed_support (μ := μ)).closure_subset_iff.mpr hIoo_sub
  have hscaled_eq : ∀ {N : ℕ}, 1 ≤ N → ∀ θ : ℝ, scaledLogMean N (m N) θ = h θ := by
    intro N hN θ
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [m, h]
    rw [scaledLogMean_apply, Real.log_exp, inv_mul_cancel_left₀ hN_ne]
  have hunif : TendstoUniformlyOn (fun N ↦ scaledLogMean N (m N)) h atTop (Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine eventually_atTop.mpr ⟨1, fun N hN θ _ ↦ ?_⟩
    rw [hscaled_eq hN θ, dist_self]; exact hε
  have hh_deriv : ∀ θ ∈ Icc 0 1, HasDerivWithinAt h (h' θ) (Icc 0 1) θ := by
    intro θ _
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 θ := by
      simpa using ((hasDerivAt_id θ).const_mul 2).sub_const 1
    dsimp only [h]
    have hpow : HasDerivAt (fun x : ℝ ↦ (2 * x - 1) * (2 * x - 1)) (h' θ) θ :=
      (hlin.mul hlin).congr_deriv (by dsimp only [h']; ring)
    exact (hpow.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by ring)).hasDerivWithinAt
  have hh'_cont : ContinuousOn h' (Icc 0 1) :=
    (continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn
  have hmax : ∀ θ ∈ Measure.support μ, θ ≠ 0 → θ ≠ 1 → h θ < h 0 := by
    intro θ hθ h0 h1
    rw [hsupp_eq] at hθ
    have hθ_lt : 0 < θ ∧ θ < 1 := ⟨lt_of_le_of_ne hθ.1 h0.symm, lt_of_le_of_ne hθ.2 h1⟩
    dsimp only [h]
    have hpos : 0 < 4 * θ * (1 - θ) := by nlinarith [hθ_lt.1, hθ_lt.2]
    linarith [show (2 * θ - 1) ^ 2 = (2 * (0 : ℝ) - 1) ^ 2 - 4 * θ * (1 - θ) by ring]
  have : IsProbabilityMeasure μ := hIsProb
  have hnot_dom : ¬ ∃ w : Fin 2 → ℝ, IsEmergingDominance μ m ![0, 1] w := by
    rintro ⟨w, hdom⟩
    rw [isEmergingDominance_iff] at hdom
    rcases hdom with ⟨_, _, hw_pos, hw_sum, _, htend⟩
    have hw0_pos : 0 < w 0 := hw_pos 0
    have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ (hw_pos i).le
    let fFun : C(ℝ, ℝ) := ⟨fun θ ↦ min 1 (max (1 - 2 * θ) 0),
      continuous_const.min ((continuous_const.sub (continuous_const.mul continuous_id)).max
        continuous_const)⟩
    let fb : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound fFun 1 fun x y ↦ by
      rw [Real.dist_eq, abs_le]
      have hx0 : 0 ≤ fFun x := le_min zero_le_one (le_max_right _ _)
      have hx1 : fFun x ≤ 1 := min_le_left _ _
      have hy0 : 0 ≤ fFun y := le_min zero_le_one (le_max_right _ _)
      have hy1 : fFun y ≤ 1 := min_le_left _ _
      constructor <;> linarith
    have htend_f : Tendsto (fun N ↦ ∫ θ, fb θ ∂(occupationProbMeasure μ (m N) : Measure ℝ))
        atTop (𝓝 (∫ θ, fb θ ∂(diracMixtureMeasure ![0, 1] w))) := by
      simpa only [coe_diracMixtureProbMeasure] using
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) fb
    have hlim_eq : ∫ θ, fb θ ∂(diracMixtureMeasure ![0, 1] w) = w 0 := by
      have h_int_dirac : ∀ x : ℝ, Integrable (fun θ ↦ fb θ) (Measure.dirac x) := fun x ↦
        Integrable.of_bound fb.continuous.aestronglyMeasurable 1 (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]
          have h0 : 0 ≤ fb y := le_min zero_le_one (le_max_right _ _)
          have h1 : fb y ≤ 1 := min_le_left _ _
          exact abs_le.mpr ⟨by linarith, by linarith⟩)
      rw [diracMixtureMeasure_def, Fin.sum_univ_two, integral_add_measure,
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      · simp only [ENNReal.toReal_ofReal (hw_nn _), smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hf0 : fb 0 = 1 := by dsimp only [fb, fFun]; norm_num
        have hf1 : fb 1 = 0 := by dsimp only [fb, fFun]; norm_num
        rw [hf0, hf1]; ring
      · exact (h_int_dirac 0).smul_measure ENNReal.ofReal_ne_top
      · exact (h_int_dirac 1).smul_measure ENNReal.ofReal_ne_top
    have hbound : ∀ᶠ N in atTop,
        ∫ θ, fb θ ∂(occupationProbMeasure μ (m N) : Measure ℝ) ≤
          4 * Real.exp 2 / (N : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hm_cont : Continuous (m N) :=
        Real.continuous_exp.comp
          (continuous_const.mul (((continuous_const.mul continuous_id).sub continuous_const).pow 2))
      have hcompl : μ (Icc 0 1)ᶜ = 0 :=
        (compl_Icc_measure_zero_and_support_subset (μ := μ) rfl).1
      have hm_int : Integrable (m N) μ := by
        refine Integrable.of_bound hm_cont.aestronglyMeasurable (Real.exp (N : ℝ)) ?_
        filter_upwards [mem_ae_iff.mpr hcompl] with θ hθ
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ?_
        have hsq : (2 * θ - 1) ^ 2 ≤ 1 := by nlinarith [hθ.1, hθ.2]
        exact mul_le_of_le_one_right hN_pos.le hsq
      have hm_nn : 0 ≤ᵐ[μ] m N := Eventually.of_forall fun θ ↦ (Real.exp_pos _).le
      have hden_eq : ∫ θ, m N θ ∂μ = ∫ θ in Icc (0 : ℝ) 1, g_μ θ * m N θ := by
        rw [← integral_add_compl (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) hm_int,
          Measure.restrict_eq_zero.mpr hcompl, integral_zero_measure, add_zero,
          ← occupationIntegral_apply,
          occupationIntegral_eq_setIntegral_mul rfl hg_cont hg_nn Subset.rfl measurableSet_Icc]
      have hnum_eq : ∫ θ, fb θ * m N θ ∂μ =
          ∫ θ in Icc (0 : ℝ) 1, g_μ θ * (fb θ * m N θ) := by
        have hfm_int : Integrable (fun θ ↦ fb θ * m N θ) μ := by
          simpa [mul_comm] using hm_int.bdd_mul fb.continuous.aestronglyMeasurable
            (Eventually.of_forall fun θ ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_right _ _))]
              exact min_le_left _ _)
        rw [← integral_add_compl (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) hfm_int,
          Measure.restrict_eq_zero.mpr hcompl, integral_zero_measure, add_zero,
          ← occupationIntegral_apply,
          occupationIntegral_eq_setIntegral_mul rfl hg_cont hg_nn Subset.rfl measurableSet_Icc]
      have hsub_den : Icc (1 - 1 / (2 * (N : ℝ))) 1 ⊆ Icc (0 : ℝ) 1 := by
        intro θ hθ
        have : (0 : ℝ) ≤ 1 - 1 / (2 * (N : ℝ)) := by
          have : 1 / (2 * (N : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith
        exact ⟨this.trans hθ.1, hθ.2⟩
      have hgm_intOn : IntegrableOn (fun θ ↦ g_μ θ * m N θ) (Icc 0 1) volume :=
        (hg_cont.mul hm_cont.continuousOn).integrableOn_Icc
      have hden_ge : (1 / (2 * (N : ℝ))) * ((3 / 4 : ℝ) * Real.exp ((N : ℝ) - 2)) ≤
          ∫ θ, m N θ ∂μ := by
        rw [hden_eq]
        have h1 : ∫ θ in Icc (1 - 1 / (2 * (N : ℝ))) 1, (3 / 4 : ℝ) * Real.exp ((N : ℝ) - 2) ≤
            ∫ θ in Icc (1 - 1 / (2 * (N : ℝ))) 1, g_μ θ * m N θ := by
          refine setIntegral_mono_on continuousOn_const.integrableOn_Icc
            (hgm_intOn.mono hsub_den le_rfl) measurableSet_Icc fun θ hθ ↦ ?_
          have hθ_half : (1 / 2 : ℝ) ≤ θ := by
            have : 1 / (2 * (N : ℝ)) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) (by linarith)
            linarith [hθ.1]
          have hg_ge : (3 / 4 : ℝ) ≤ g_μ θ := by dsimp only [g_μ]; nlinarith
          have h2θ_ge : 1 - 1 / (N : ℝ) ≤ 2 * θ - 1 := by
            have h1' : 2 - 1 / (N : ℝ) ≤ 2 * θ := by
              have : 2 * (1 / (2 * (N : ℝ))) = 1 / (N : ℝ) := by field_simp
              linarith [hθ.1]
            linarith
          have hsq : 1 - 2 / (N : ℝ) ≤ (2 * θ - 1) ^ 2 := by
            have hnn : 0 ≤ 1 - 1 / (N : ℝ) := by
              have : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; linarith
              linarith
            have hsq1 : (1 - 1 / (N : ℝ)) ^ 2 ≤ (2 * θ - 1) ^ 2 := by nlinarith
            have hsq2 : 1 - 2 / (N : ℝ) ≤ (1 - 1 / (N : ℝ)) ^ 2 := by
              have : 0 ≤ (1 / (N : ℝ)) ^ 2 := sq_nonneg _
              linarith [show (1 - 1 / (N : ℝ)) ^ 2 = 1 - 2 / (N : ℝ) + (1 / (N : ℝ)) ^ 2 by ring]
            exact hsq2.trans hsq1
          have hexp_ge : Real.exp ((N : ℝ) - 2) ≤ m N θ := by
            refine Real.exp_le_exp.mpr ?_
            have hmul := mul_le_mul_of_nonneg_left hsq hN_pos.le
            have hN_mul : (N : ℝ) * (1 - 2 / (N : ℝ)) = (N : ℝ) - 2 := by
              field_simp [hN_pos.ne']
            linarith
          exact mul_le_mul hg_ge hexp_ge (by positivity) (by positivity)
        have h2 : ∫ θ in Icc (1 - 1 / (2 * (N : ℝ))) 1, g_μ θ * m N θ ≤
            ∫ θ in Icc (0 : ℝ) 1, g_μ θ * m N θ :=
          setIntegral_mono_set hgm_intOn
            (Eventually.of_forall fun θ ↦ mul_nonneg (by dsimp only [g_μ]; positivity)
              (Real.exp_pos _).le) hsub_den.eventuallySubset
        have hconst : ∫ θ in Icc (1 - 1 / (2 * (N : ℝ))) 1,
            (3 / 4 : ℝ) * Real.exp ((N : ℝ) - 2) =
            (1 / (2 * (N : ℝ))) * ((3 / 4 : ℝ) * Real.exp ((N : ℝ) - 2)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith [show (0 : ℝ) ≤ 1 / (2 * (N : ℝ)) by positivity])]
          congr 1; ring
        exact hconst ▸ h1.trans h2
      have hden_pos : 0 < ∫ θ, m N θ ∂μ := lt_of_lt_of_le
        (mul_pos (div_pos zero_lt_one (mul_pos two_pos hN_pos))
          (mul_pos (by norm_num) (Real.exp_pos _))) hden_ge
      have hnum_le : ∫ θ, fb θ * m N θ ∂μ ≤ 3 * Real.exp (N : ℝ) / (2 * (N : ℝ) ^ 2) := by
        rw [hnum_eq]
        have hgfm_intOn : IntegrableOn (fun θ ↦ g_μ θ * (fb θ * m N θ)) (Icc 0 1) volume :=
          (hg_cont.mul (fb.continuous.continuousOn.mul hm_cont.continuousOn)).integrableOn_Icc
        have h1 : ∫ θ in Icc (0 : ℝ) 1, g_μ θ * (fb θ * m N θ) ≤
            ∫ θ in Icc (0 : ℝ) 1, 3 * Real.exp (N : ℝ) / (2 * (N : ℝ) ^ 2) := by
          refine setIntegral_mono_on hgfm_intOn
            continuousOn_const.integrableOn_Icc measurableSet_Icc
            fun θ hθ ↦ ?_
          by_cases hθ_half : θ ≤ 1 / 2
          · have hf_le : fb θ ≤ 1 := min_le_left _ _
            have hf_nn : 0 ≤ fb θ := le_min zero_le_one (le_max_right _ _)
            have h1_2θ : 0 ≤ 1 - 2 * θ := by linarith
            have h1_2θ_le : 1 - 2 * θ ≤ 1 := by linarith [hθ.1]
            have hsq_le : (2 * θ - 1) ^ 2 ≤ 1 - 2 * θ := by
              rw [show (2 * θ - 1) ^ 2 = (1 - 2 * θ) ^ 2 by ring]
              nlinarith
            have hm_le : m N θ ≤ Real.exp (N : ℝ) * Real.exp (-(2 * (N : ℝ) * θ)) := by
              dsimp only [m]
              rw [← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have hmul := mul_le_mul_of_nonneg_left hsq_le hN_pos.le
              linarith
            have hpow_le : (2 * (N : ℝ) * θ) ^ 2 / 2 ≤ Real.exp (2 * (N : ℝ) * θ) := by
              simpa [Nat.factorial] using
                Real.pow_div_factorial_le_exp (2 * (N : ℝ) * θ)
                  (mul_nonneg (mul_nonneg two_pos.le hN_pos.le) hθ.1) 2
            have hθ2_le : θ ^ 2 * Real.exp (-(2 * (N : ℝ) * θ)) ≤ 1 / (2 * (N : ℝ) ^ 2) := by
              rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
              have hexp_pos : 0 < Real.exp (2 * (N : ℝ) * θ) := Real.exp_pos _
              calc θ ^ 2 = (1 / (2 * (N : ℝ) ^ 2)) * ((2 * (N : ℝ) * θ) ^ 2 / 2) := by
                    field_simp [hN_pos.ne']
                _ ≤ (1 / (2 * (N : ℝ) ^ 2)) * Real.exp (2 * (N : ℝ) * θ) :=
                    mul_le_mul_of_nonneg_left hpow_le (by positivity)
            calc g_μ θ * (fb θ * m N θ) ≤ g_μ θ * (1 * m N θ) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hf_le (Real.exp_pos _).le)
                    (hg_nn θ hθ)
              _ ≤ (3 * θ ^ 2) * (Real.exp (N : ℝ) * Real.exp (-(2 * (N : ℝ) * θ))) := by
                  rw [one_mul]
                  exact mul_le_mul_of_nonneg_left hm_le (by dsimp only [g_μ]; positivity)
              _ = 3 * Real.exp (N : ℝ) * (θ ^ 2 * Real.exp (-(2 * (N : ℝ) * θ))) := by ring
              _ ≤ 3 * Real.exp (N : ℝ) * (1 / (2 * (N : ℝ) ^ 2)) :=
                  mul_le_mul_of_nonneg_left hθ2_le (by positivity)
              _ = 3 * Real.exp (N : ℝ) / (2 * (N : ℝ) ^ 2) := by ring
          · have hf0 : fb θ = 0 := by
              have hle0 : 1 - 2 * θ ≤ 0 := by linarith
              simp [fb, fFun, max_eq_right hle0]
            rw [hf0, zero_mul, mul_zero]
            positivity
        have h2 : ∫ θ in Icc (0 : ℝ) 1, 3 * Real.exp (N : ℝ) / (2 * (N : ℝ) ^ 2) =
            3 * Real.exp (N : ℝ) / (2 * (N : ℝ) ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by norm_num)]
          norm_num
        exact h2 ▸ h1
      have hratio_eq : ∫ θ, fb θ ∂(occupationProbMeasure μ (m N) : Measure ℝ) =
          (∫ θ, fb θ * m N θ ∂μ) / (∫ θ, m N θ ∂μ) := by
        rw [coe_occupationProbMeasure_of_pos μ hm_int hm_nn hden_pos, occupationMeasure_def,
          integral_smul_measure,
          integral_withDensity_eq_integral_toReal_smul₀ (f := fun θ ↦ ENNReal.ofReal (m N θ))
            (ENNReal.measurable_ofReal.comp_aemeasurable hm_int.aemeasurable)
            (Eventually.of_forall fun θ ↦ ENNReal.ofReal_lt_top)]
        simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hden_pos.le, smul_eq_mul,
          inv_mul_eq_div]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hm_nn] with θ hθ
        rw [ENNReal.toReal_ofReal hθ, mul_comm]
      rw [hratio_eq]
      have hnum_nn : 0 ≤ ∫ θ, fb θ * m N θ ∂μ := integral_nonneg fun θ ↦
        mul_nonneg (le_min zero_le_one (le_max_right _ _)) (Real.exp_pos _).le
      calc (∫ θ, fb θ * m N θ ∂μ) / (∫ θ, m N θ ∂μ)
          ≤ (3 * Real.exp (N : ℝ) / (2 * (N : ℝ) ^ 2)) /
              ((1 / (2 * (N : ℝ))) * ((3 / 4 : ℝ) * Real.exp ((N : ℝ) - 2))) :=
            div_le_div₀ (by positivity) hnum_le
              (mul_pos (div_pos zero_lt_one (mul_pos two_pos hN_pos))
                (mul_pos (by norm_num) (Real.exp_pos _))) hden_ge
        _ = 4 * Real.exp 2 / (N : ℝ) := by
            have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
            have hexp_sub : Real.exp ((N : ℝ) - 2) = Real.exp (N : ℝ) / Real.exp 2 :=
              Real.exp_sub (N : ℝ) 2
            rw [hexp_sub]
            field_simp [hN_ne, (Real.exp_pos (N : ℝ)).ne', (Real.exp_pos 2).ne']
    have htend_zero : Tendsto (fun N : ℕ ↦ 4 * Real.exp 2 / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hw0_le : w 0 ≤ 0 := le_of_tendsto_of_tendsto (hlim_eq ▸ htend_f) htend_zero hbound
    linarith
  refine ⟨hIsProb, hg_cont, hg_nn, by dsimp only [g_μ]; norm_num,
    hsupp_eq ▸ left_mem_Icc.mpr zero_le_one, hsupp_eq ▸ right_mem_Icc.mpr zero_le_one,
    hunif, hh_deriv, hh'_cont, hmax, by dsimp only [h]; norm_num, by dsimp only [h]; norm_num,
    by dsimp only [h']; norm_num, by dsimp only [h']; norm_num, ?_, ?_, ?_, hnot_dom⟩
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    dsimp only; rw [hscaled_eq hN 0, sub_self, mul_zero]
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    dsimp only; rw [hscaled_eq hN 1, sub_self, mul_zero]
  · exact eventually_atTop.mpr ⟨1, fun N hN θ hθ ↦
      (hh_deriv θ hθ).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ hscaled_eq hN x)
        (hscaled_eq hN θ)⟩

end BoundaryTwoPoint

end Papers.arxiv_2010_13279
