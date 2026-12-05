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

public import Papers.arxiv_2010_13279.TwoPointBoundaryLaplace
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Interior Two-Point Laplace Emerging Dominance

This module formalizes the one-dimensional interior two-point Laplace asymptotics criterion
(`Remark 3`, `\label{cor:1d_K2}`) of Gallo, Iacobelli, Ost, and Takahashi, *Self-Switching
Markov Chains: emerging dominance phenomena* (`arXiv:2010.13279`, SPA 2022), under standard
Lean axioms:

* `emergingDominance_two_point_interior`: when `{θ*_1, θ*_2} ⊂ (a, b)` are the unique global
  maximizers of `h` on `supp(μ)` with `g_μ(θ*_i) > 0`, `h(θ*_1) = h(θ*_2)`,
  `h''(θ*_1), h''(θ*_2) < 0`, `N(h_N(θ*_i) - h(θ*_i)) → d_i`, `|h'_N(θ*_i)| ≤ C_i / N`
  eventually, and `h''_N → h''` uniformly near `θ*_i`, emerging dominance holds at
  `{θ*_1, θ*_2}` with weights proportional to `e^{d_i} g_μ(θ*_i) / √(-h''(θ*_i))`.

## Main declarations

* `Papers.arxiv_2010_13279.emergingDominance_two_point_interior`
* `Papers.arxiv_2010_13279.two_point_interior_zero_density_counterexample`

## Source correspondence

* Section 2.2.1, Remark 3 (`\label{cor:1d_K2}`, lines 506–519) and Appendix A.2
  (lines 1464–1546) in `SSCM_Revised_version.tex` (`arXiv:2010.13279`):
  `emergingDominance_two_point_interior`, `two_point_interior_zero_density_counterexample`.
-/

public section

namespace Papers.arxiv_2010_13279

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Interior Two-Point Emerging Dominance (`Remark 3`, `\label{cor:1d_K2}`) -/

section InteriorTwoPoint

/-- Second-order Taylor sandwich on `Ioo (θ₀ - δ) (θ₀ + δ)` when `m₂ ≤ f'' ≤ M₂` on
`Icc (θ₀ - δ) (θ₀ + δ)`. -/
private lemma taylor2_sandwich {f f' f'' : ℝ → ℝ} {θ₀ δ m₂ M₂ : ℝ}
    (hf_deriv : ∀ x ∈ Icc (θ₀ - δ) (θ₀ + δ), HasDerivAt f (f' x) x)
    (hf'_deriv : ∀ x ∈ Icc (θ₀ - δ) (θ₀ + δ), HasDerivAt f' (f'' x) x)
    (hf''_bnd : ∀ x ∈ Icc (θ₀ - δ) (θ₀ + δ), m₂ ≤ f'' x ∧ f'' x ≤ M₂) :
    ∀ θ ∈ Ioo (θ₀ - δ) (θ₀ + δ),
      f' θ₀ * (θ - θ₀) + m₂ * (θ - θ₀) ^ 2 / 2 ≤ f θ - f θ₀ ∧
        f θ - f θ₀ ≤ f' θ₀ * (θ - θ₀) + M₂ * (θ - θ₀) ^ 2 / 2 := by
  have hf_cont : ContinuousOn f (Icc (θ₀ - δ) (θ₀ + δ)) := fun x hx ↦
    (hf_deriv x hx).continuousAt.continuousWithinAt
  have hf'_cont : ContinuousOn f' (Icc (θ₀ - δ) (θ₀ + δ)) := fun x hx ↦
    (hf'_deriv x hx).continuousAt.continuousWithinAt
  let φ : ℝ → ℝ := fun x ↦ f x - f θ₀ - f' θ₀ * (x - θ₀)
  let ψ : ℝ → ℝ := fun x ↦ (x - θ₀) ^ 2 / 2
  have hφ_cont : ContinuousOn φ (Icc (θ₀ - δ) (θ₀ + δ)) :=
    (hf_cont.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hψ_cont : ContinuousOn ψ (Icc (θ₀ - δ) (θ₀ + δ)) :=
    ((continuousOn_id.sub continuousOn_const).pow 2).div_const 2
  have hφ_deriv : ∀ x ∈ Icc (θ₀ - δ) (θ₀ + δ), HasDerivAt φ (f' x - f' θ₀) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun y ↦ f' θ₀ * (y - θ₀)) (f' θ₀) x := by
      simpa using ((hasDerivAt_id x).sub_const θ₀).const_mul (f' θ₀)
    exact ((hf_deriv x hx).sub_const (f θ₀)).sub h1
  have hψ_deriv : ∀ x ∈ Icc (θ₀ - δ) (θ₀ + δ), HasDerivAt ψ (x - θ₀) x := fun x _ ↦ by
    simpa [ψ, two_mul] using (((hasDerivAt_id x).sub_const θ₀).pow 2).div_const 2
  have hside : ∀ {θ : ℝ}, θ ∈ Ioo (θ₀ - δ) (θ₀ + δ) → θ ≠ θ₀ →
      ∃ c₂ ∈ Icc (θ₀ - δ) (θ₀ + δ), φ θ = f'' c₂ * ((θ - θ₀) ^ 2 / 2) := by
    intro θ ⟨hlo, hhi⟩ hne
    have hφθ₀ : φ θ₀ = 0 := by simp [φ]
    have hψθ₀ : ψ θ₀ = 0 := by simp [ψ]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub_cc : Icc θ θ₀ ⊆ Icc (θ₀ - δ) (θ₀ + δ) := Icc_subset_Icc hlo.le (by linarith)
      obtain ⟨c₁, hc₁, hratio⟩ :=
        exists_ratio_hasDerivAt_eq_ratio_slope φ (fun x ↦ f' x - f' θ₀)
          hlt (hφ_cont.mono hsub_cc) (fun x hx ↦ hφ_deriv x (hsub_cc (Ioo_subset_Icc_self hx)))
          ψ (fun x ↦ x - θ₀) (hψ_cont.mono hsub_cc)
          (fun x hx ↦ hψ_deriv x (hsub_cc (Ioo_subset_Icc_self hx)))
      have hsub_c₁ : Icc c₁ θ₀ ⊆ Icc (θ₀ - δ) (θ₀ + δ) :=
        (Icc_subset_Icc_left hc₁.1.le).trans hsub_cc
      obtain ⟨c₂, hc₂, hslope⟩ :=
        exists_hasDerivAt_eq_slope f' f'' hc₁.2 (hf'_cont.mono hsub_c₁)
          (fun x hx ↦ hf'_deriv x (hsub_c₁ (Ioo_subset_Icc_self hx)))
      have hf'_diff : f' c₁ - f' θ₀ = f'' c₂ * (c₁ - θ₀) := by
        have : f' θ₀ - f' c₁ = f'' c₂ * (θ₀ - c₁) := by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hc₁.2.ne')]
        linarith
      rw [hφθ₀, hψθ₀, zero_sub, zero_sub, hf'_diff] at hratio
      refine ⟨c₂, hsub_c₁ (Ioo_subset_Icc_self hc₂), ?_⟩
      dsimp only [ψ] at hratio; apply mul_right_cancel₀ (sub_ne_zero.mpr hc₁.2.ne); linarith
    · have hsub_cc : Icc θ₀ θ ⊆ Icc (θ₀ - δ) (θ₀ + δ) := Icc_subset_Icc (by linarith) hhi.le
      obtain ⟨c₁, hc₁, hratio⟩ :=
        exists_ratio_hasDerivAt_eq_ratio_slope φ (fun x ↦ f' x - f' θ₀)
          hgt (hφ_cont.mono hsub_cc) (fun x hx ↦ hφ_deriv x (hsub_cc (Ioo_subset_Icc_self hx)))
          ψ (fun x ↦ x - θ₀) (hψ_cont.mono hsub_cc)
          (fun x hx ↦ hψ_deriv x (hsub_cc (Ioo_subset_Icc_self hx)))
      have hsub_c₁ : Icc θ₀ c₁ ⊆ Icc (θ₀ - δ) (θ₀ + δ) :=
        (Icc_subset_Icc_right hc₁.2.le).trans hsub_cc
      obtain ⟨c₂, hc₂, hslope⟩ :=
        exists_hasDerivAt_eq_slope f' f'' hc₁.1 (hf'_cont.mono hsub_c₁)
          (fun x hx ↦ hf'_deriv x (hsub_c₁ (Ioo_subset_Icc_self hx)))
      have hf'_diff : f' c₁ - f' θ₀ = f'' c₂ * (c₁ - θ₀) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hc₁.1.ne')]
      rw [hφθ₀, hψθ₀, sub_zero, sub_zero, hf'_diff] at hratio
      refine ⟨c₂, hsub_c₁ (Ioo_subset_Icc_self hc₂), ?_⟩
      dsimp only [ψ] at hratio; apply mul_right_cancel₀ (sub_ne_zero.mpr hc₁.1.ne'); linarith
  intro θ hθ
  by_cases hne : θ = θ₀
  · subst hne; simp
  · obtain ⟨c₂, hc₂, hφ_eq⟩ := hside hθ hne
    have hbnd := hf''_bnd c₂ hc₂; have hsq_nn : 0 ≤ (θ - θ₀) ^ 2 / 2 := by positivity
    dsimp only [φ] at hφ_eq; exact ⟨by nlinarith [hbnd.1], by nlinarith [hbnd.2]⟩

/-- Rescaling of the symmetric Gaussian integral on `Ioo (θ₀ - δ) (θ₀ + δ)` for `δ > 0`. -/
private lemma integral_Ioo_exp_neg_quad {θ₀ δ r : ℝ} (hδ : 0 < δ) (N : ℕ) (hN : 1 ≤ N) :
    ∫ θ in Ioo (θ₀ - δ) (θ₀ + δ), Real.exp (-(N : ℝ) * r * (θ - θ₀) ^ 2 / 2) =
      (Real.sqrt N)⁻¹ *
        ∫ x in Ioo (-Real.sqrt N * δ) (Real.sqrt N * δ), Real.exp (-(r / 2) * x ^ 2) := by
  have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hs_sq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right (fun u ↦ Real.exp (-(N : ℝ) * r * u ^ 2 / 2)) θ₀]
  have hrew : (fun u : ℝ ↦ Real.exp (-(N : ℝ) * r * u ^ 2 / 2)) =
      fun u : ℝ ↦ Real.exp (-(r / 2) * (Real.sqrt N * u) ^ 2) := by
    ext u; congr 1
    calc -(N : ℝ) * r * u ^ 2 / 2 = -((Real.sqrt (N : ℝ)) ^ 2) * r * u ^ 2 / 2 := by rw [hs_sq]
      _ = -(r / 2) * (Real.sqrt N * u) ^ 2 := by ring
  have hsub1 : θ₀ - δ - θ₀ = -δ := by ring
  have hsub2 : θ₀ + δ - θ₀ = δ := by ring
  rw [hsub1, hsub2, hrew, intervalIntegral.integral_comp_mul_left
    (fun x ↦ Real.exp (-(r / 2) * x ^ 2)) hs_pos.ne', smul_eq_mul]
  have hmul1 : Real.sqrt (N : ℝ) * (-δ) = -Real.sqrt (N : ℝ) * δ := by ring
  rw [hmul1, intervalIntegral.integral_of_le (by nlinarith),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Truncated Gaussian integral `∫_{-√N δ}^{√N δ} exp(-(r/2) x²) dx → √(π / (r/2))`
as `N → ∞`. -/
private lemma tendsto_integral_Ioo_gaussian {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    Tendsto (fun N : ℕ ↦
      ∫ x in Ioo (-Real.sqrt N * δ) (Real.sqrt N * δ), Real.exp (-(r / 2) * x ^ 2))
      atTop (𝓝 (Real.sqrt (Real.pi / (r / 2)))) := by
  rw [← integral_gaussian (r / 2)]
  simp_rw [← integral_indicator measurableSet_Ioo]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ Real.exp (-(r / 2) * x ^ 2)) ?_ ?_ (integrable_exp_neg_mul_sq (by positivity)) ?_
  · exact Eventually.of_forall fun N ↦
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2))).aestronglyMeasurable).indicator
        measurableSet_Ioo
  · exact Eventually.of_forall fun N ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)]
      exact indicator_le_self' (fun _ _ ↦ (Real.exp_pos _).le) x
  · refine Eventually.of_forall fun x ↦ ?_
    let M : ℕ := Nat.ceil (((|x| + 1) / δ) ^ 2) + 1
    have hM : ∀ N ≥ M, x ∈ Ioo (-Real.sqrt N * δ) (Real.sqrt N * δ) := by
      intro N hN
      have hM_le : (((|x| + 1) / δ) ^ 2) < (N : ℝ) := by
        have h1 : (((|x| + 1) / δ) ^ 2) ≤ (Nat.ceil (((|x| + 1) / δ) ^ 2) : ℝ) := Nat.le_ceil _
        have h2 : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
        dsimp only [M] at h2; push_cast at h2; linarith
      have hlt_sqrt : (|x| + 1) / δ < Real.sqrt (N : ℝ) := by
        have hnn : 0 ≤ (|x| + 1) / δ := by positivity
        rw [← Real.sqrt_sq hnn]; exact Real.sqrt_lt_sqrt (by positivity) hM_le
      have habs := abs_lt.mp (by linarith [abs_nonneg x, (div_lt_iff₀ hδ).mp hlt_sqrt] :
        |x| < Real.sqrt (N : ℝ) * δ)
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun N hN ↦
      (Set.indicator_of_mem (hM N hN) _).symm⟩)

/-- Positivity of the truncated Gaussian integral on `Ioo (-√N δ) (√N δ)` for `N ≥ 1`,
`δ > 0`. -/
private lemma integral_Ioo_gaussian_pos {δ q : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 1 ≤ N) :
    0 < ∫ x in Ioo (-Real.sqrt N * δ) (Real.sqrt N * δ), Real.exp (-(q / 2) * x ^ 2) := by
  have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hint_g : IntegrableOn (fun x : ℝ ↦ Real.exp (-(q / 2) * x ^ 2))
      (Ioo (-Real.sqrt N * δ) (Real.sqrt N * δ)) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).integrableOn_Icc
      (a := -Real.sqrt N * δ) (b := Real.sqrt N * δ)).mono_set Ioo_subset_Icc_self
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint_g]
  have hsupp_eq : Function.support (fun x : ℝ ↦ Real.exp (-(q / 2) * x ^ 2)) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Function.mem_support.mpr (Real.exp_pos _).ne'
  rw [hsupp_eq, Set.univ_inter, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (by nlinarith)

/-- Interior Gaussian integral sandwich on `Ioo (θ₀ - δ) (θ₀ + δ)`. -/
private lemma setIntegral_Ioo_gauss_sandwich {θ₀ δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN1 : 1 ≤ N)
    {g m : ℝ → ℝ} (hint : IntegrableOn (fun θ ↦ g θ * m θ) (Ioo (θ₀ - δ) (θ₀ + δ)))
    {g_lo g_hi c_lo c_hi r_lo r_hi : ℝ} (hg_lo_nn : 0 ≤ g_lo)
    (hg_bnd : ∀ θ ∈ Ioo (θ₀ - δ) (θ₀ + δ), g_lo ≤ g θ ∧ g θ ≤ g_hi)
    (hm_nn : ∀ θ ∈ Ioo (θ₀ - δ) (θ₀ + δ), 0 ≤ m θ)
    (hm_bnd : ∀ θ ∈ Ioo (θ₀ - δ) (θ₀ + δ),
      Real.exp (c_lo + -(N : ℝ) * r_hi * (θ - θ₀) ^ 2 / 2) ≤ m θ ∧
        m θ ≤ Real.exp (c_hi + -(N : ℝ) * r_lo * (θ - θ₀) ^ 2 / 2)) :
    g_lo * Real.exp c_lo * ((Real.sqrt N)⁻¹ *
        ∫ x in Ioo (-Real.sqrt N * δ) (Real.sqrt N * δ), Real.exp (-(r_hi / 2) * x ^ 2)) ≤
        ∫ θ in Ioo (θ₀ - δ) (θ₀ + δ), g θ * m θ ∧
      ∫ θ in Ioo (θ₀ - δ) (θ₀ + δ), g θ * m θ ≤
        g_hi * Real.exp c_hi * ((Real.sqrt N)⁻¹ *
          ∫ x in Ioo (-Real.sqrt N * δ) (Real.sqrt N * δ), Real.exp (-(r_lo / 2) * x ^ 2)) := by
  have hexp_int : ∀ C q : ℝ, IntegrableOn (fun θ ↦ C *
      Real.exp (-(N : ℝ) * q * (θ - θ₀) ^ 2 / 2)) (Ioo (θ₀ - δ) (θ₀ + δ)) := fun C q ↦
    ((Continuous.const_mul (Real.continuous_exp.comp
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).div_const 2))
      C).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  refine ⟨?_, ?_⟩
  · rw [← integral_Ioo_exp_neg_quad hδ N hN1, ← integral_const_mul]
    refine setIntegral_mono_on (hexp_int _ _) hint measurableSet_Ioo fun θ hθ ↦ ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul (hg_bnd θ hθ).1 (hm_bnd θ hθ).1 (Real.exp_pos _).le
      (hg_lo_nn.trans (hg_bnd θ hθ).1)
  · rw [← integral_Ioo_exp_neg_quad hδ N hN1, ← integral_const_mul]
    refine setIntegral_mono_on hint (hexp_int _ _) measurableSet_Ioo fun θ hθ ↦ ?_
    have hg_hi_nn : 0 ≤ g_hi := hg_lo_nn.trans ((hg_bnd θ hθ).1.trans (hg_bnd θ hθ).2)
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul (hg_bnd θ hθ).2 (hm_bnd θ hθ).2 (hm_nn θ hθ) hg_hi_nn

/-- Interior ratio asymptotics near `θ₁` and `θ₂` for Remark 3. -/
private lemma interior_ratio_near_zero {a b : ℝ}
    (μ : Measure ℝ) (g_μ : ℝ → ℝ)
    (hμ_dens : μ = (volume.restrict (Icc a b)).withDensity (fun θ ↦ ENNReal.ofReal (g_μ θ)))
    (hg_cont : ContinuousOn g_μ (Icc a b)) (hg_nn : ∀ θ ∈ Icc a b, 0 ≤ g_μ θ)
    (θ₁ θ₂ : ℝ) (hθ₁_mem : θ₁ ∈ Ioo a b) (hθ₂_mem : θ₂ ∈ Ioo a b)
    (hg₁_pos : 0 < g_μ θ₁) (hg₂_pos : 0 < g_μ θ₂) (m : ℕ → ℝ → ℝ)
    (hm : ∀ᶠ N in atTop, ContinuousOn (m N) (Icc a b) ∧ ∀ θ ∈ Icc a b, 0 < m N θ)
    (h h'' : ℝ → ℝ)
    (hh''_cont₁ : ContinuousAt h'' θ₁) (hh''_cont₂ : ContinuousAt h'' θ₂)
    (hh_eq : h θ₁ = h θ₂) (hh''₁_neg : h'' θ₁ < 0) (hh''₂_neg : h'' θ₂ < 0) (d₁ d₂ : ℝ)
    (hd₁ : Tendsto (fun N : ℕ ↦ (N : ℝ) * (scaledLogMean N (m N) θ₁ - h θ₁)) atTop (𝓝 d₁))
    (hd₂ : Tendsto (fun N : ℕ ↦ (N : ℝ) * (scaledLogMean N (m N) θ₂ - h θ₂)) atTop (𝓝 d₂))
    (h'_N h''_N : ℕ → ℝ → ℝ) (C₁ C₂ : ℝ)
    (hC₁ : ∀ᶠ N : ℕ in atTop, |(N : ℝ) * h'_N N θ₁| ≤ C₁)
    (hC₂ : ∀ᶠ N : ℕ in atTop, |(N : ℝ) * h'_N N θ₂| ≤ C₂)
    (hh_N_deriv : ∀ᶠ N in atTop, ∀ θ ∈ Ioo a b, HasDerivAt (scaledLogMean N (m N)) (h'_N N θ) θ)
    (hh'_N_deriv : ∀ᶠ N in atTop, ∀ θ ∈ Ioo a b, HasDerivAt (h'_N N) (h''_N N θ) θ)
    (hunif''₁ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), TendstoUniformlyOn h''_N h'' atTop (Icc (θ₁ - δ) (θ₁ + δ)))
    (hunif''₂ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), TendstoUniformlyOn h''_N h'' atTop (Icc (θ₂ - δ) (θ₂ + δ)))
    (hθ₁_cc : θ₁ ∈ Icc a b) (hθ₂_cc : θ₂ ∈ Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ N in atTop,
      |occupationIntegral μ (m N) (Subtype.val '' Metric.ball (⟨θ₂, hθ₂_cc⟩ : Icc a b) δ) /
        occupationIntegral μ (m N) (Subtype.val '' Metric.ball (⟨θ₁, hθ₁_cc⟩ : Icc a b) δ) -
        (Real.exp d₂ * g_μ θ₂ / Real.sqrt (-h'' θ₂)) /
          (Real.exp d₁ * g_μ θ₁ / Real.sqrt (-h'' θ₁))| ≤ ε := by
  have hs₁_pos : 0 < Real.sqrt (-h'' θ₁) := Real.sqrt_pos.mpr (neg_pos.mpr hh''₁_neg)
  have hs₂_pos : 0 < Real.sqrt (-h'' θ₂) := Real.sqrt_pos.mpr (neg_pos.mpr hh''₂_neg)
  set c₀ : ℝ := (Real.exp d₂ * g_μ θ₂ / Real.sqrt (-h'' θ₂)) /
    (Real.exp d₁ * g_μ θ₁ / Real.sqrt (-h'' θ₁))
  set D₁ : ℝ := max C₁ 0
  set D₂ : ℝ := max C₂ 0
  have hD₁_nn : 0 ≤ D₁ := le_max_right _ _
  have hD₂_nn : 0 ≤ D₂ := le_max_right _ _
  let U_val : ℝ → ℝ := fun t ↦
    ((g_μ θ₂ + t) * Real.exp (d₂ + t) * Real.sqrt (Real.pi / ((-h'' θ₂ - 2 * t) / 2))) /
      ((g_μ θ₁ - t) * Real.exp (d₁ - t) * Real.sqrt (Real.pi / ((-h'' θ₁ + 2 * t) / 2)))
  let L_val : ℝ → ℝ := fun t ↦
    ((g_μ θ₂ - t) * Real.exp (d₂ - t) * Real.sqrt (Real.pi / ((-h'' θ₂ + 2 * t) / 2))) /
      ((g_μ θ₁ + t) * Real.exp (d₁ + t) * Real.sqrt (Real.pi / ((-h'' θ₁ - 2 * t) / 2)))
  have hsqrt_ratio : Real.sqrt (Real.pi / ((-h'' θ₂) / 2)) /
      Real.sqrt (Real.pi / ((-h'' θ₁) / 2)) = Real.sqrt (-h'' θ₁) / Real.sqrt (-h'' θ₂) := by
    have h1 : Real.pi / ((-h'' θ₂) / 2) = (2 * Real.pi) / (-h'' θ₂) := by ring
    have h2 : Real.pi / ((-h'' θ₁) / 2) = (2 * Real.pi) / (-h'' θ₁) := by ring
    rw [h1, h2, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]; field_simp
  have hU0 : U_val 0 = c₀ := by
    dsimp only [U_val, c₀]; simp only [add_zero, sub_zero, mul_zero]
    calc (g_μ θ₂ * Real.exp d₂ * Real.sqrt (Real.pi / (-h'' θ₂ / 2))) /
            (g_μ θ₁ * Real.exp d₁ * Real.sqrt (Real.pi / (-h'' θ₁ / 2)))
        = ((g_μ θ₂ * Real.exp d₂) / (g_μ θ₁ * Real.exp d₁)) *
            (Real.sqrt (Real.pi / (-h'' θ₂ / 2)) / Real.sqrt (Real.pi / (-h'' θ₁ / 2))) := by ring
      _ = ((g_μ θ₂ * Real.exp d₂) / (g_μ θ₁ * Real.exp d₁)) *
            (Real.sqrt (-h'' θ₁) / Real.sqrt (-h'' θ₂)) := by rw [hsqrt_ratio]
      _ = (Real.exp d₂ * g_μ θ₂ / Real.sqrt (-h'' θ₂)) /
            (Real.exp d₁ * g_μ θ₁ / Real.sqrt (-h'' θ₁)) := by field_simp
  have hL0 : L_val 0 = c₀ := by
    have h0 : L_val 0 = U_val 0 := by
      dsimp only [L_val, U_val]; simp only [add_zero, sub_zero, mul_zero]
    rw [h0, hU0]
  have hsqrt_add : ∀ {q s : ℝ}, 0 < q →
      ContinuousAt (fun x : ℝ ↦ Real.sqrt (Real.pi / ((q + s * x) / 2))) 0 := fun {q s} hq ↦
    Real.continuous_sqrt.continuousAt.comp
      (ContinuousAt.div continuousAt_const ((continuousAt_const.add
        (continuousAt_const.mul continuousAt_id)).div_const 2) (by simp [hq.ne']))
  have hsqrt_sub : ∀ {q s : ℝ}, 0 < q →
      ContinuousAt (fun x : ℝ ↦ Real.sqrt (Real.pi / ((q - s * x) / 2))) 0 := fun {q s} hq ↦
    Real.continuous_sqrt.continuousAt.comp
      (ContinuousAt.div continuousAt_const ((continuousAt_const.sub
        (continuousAt_const.mul continuousAt_id)).div_const 2) (by simp [hq.ne']))
  have hU_cont : ContinuousAt U_val 0 := by
    refine ContinuousAt.div
      (((continuousAt_const.add continuousAt_id).mul (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.add continuousAt_id))).mul
        (hsqrt_sub (q := -h'' θ₂) (s := 2) (by linarith)))
      (((continuousAt_const.sub continuousAt_id).mul (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.sub continuousAt_id))).mul
        (hsqrt_add (q := -h'' θ₁) (s := 2) (by linarith))) ?_
    simp only [sub_zero, add_zero, mul_zero]
    have : 0 < Real.sqrt (Real.pi / (-h'' θ₁ / 2)) :=
      Real.sqrt_pos.mpr (div_pos Real.pi_pos (by linarith))
    positivity
  have hL_cont : ContinuousAt L_val 0 := by
    refine ContinuousAt.div
      (((continuousAt_const.sub continuousAt_id).mul (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.sub continuousAt_id))).mul
        (hsqrt_add (q := -h'' θ₂) (s := 2) (by linarith)))
      (((continuousAt_const.add continuousAt_id).mul (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.add continuousAt_id))).mul
        (hsqrt_sub (q := -h'' θ₁) (s := 2) (by linarith))) ?_
    simp only [sub_zero, add_zero, mul_zero]
    have : 0 < Real.sqrt (Real.pi / (-h'' θ₁ / 2)) :=
      Real.sqrt_pos.mpr (div_pos Real.pi_pos (by linarith))
    positivity
  obtain ⟨t₁, ht₁_pos, ht₁⟩ := Metric.continuousAt_iff.mp hU_cont (ε / 2) (by positivity)
  obtain ⟨t₂, ht₂_pos, ht₂⟩ := Metric.continuousAt_iff.mp hL_cont (ε / 2) (by positivity)
  have hh₁_pos : 0 < (-h'' θ₁) / 4 := by linarith
  have hh₂_pos : 0 < (-h'' θ₂) / 4 := by linarith
  set t := min (min (t₁ / 2) (t₂ / 2))
    (min (min (g_μ θ₁ / 2) (g_μ θ₂ / 2)) (min ((-h'' θ₁) / 4) ((-h'' θ₂) / 4)))
  have ht_pos : 0 < t := by positivity
  have ht_g₁ : t ≤ g_μ θ₁ / 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht_g₂ : t ≤ g_μ θ₂ / 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht_h₁ : t ≤ (-h'' θ₁) / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_h₂ : t ≤ (-h'' θ₂) / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hU_close : |U_val t - c₀| < ε / 2 := by
    have : t ≤ t₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have := ht₁ (show dist t 0 < t₁ by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith)
    rwa [Real.dist_eq, hU0] at this
  have hL_close : |L_val t - c₀| < ε / 2 := by
    have : t ≤ t₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have := ht₂ (show dist t 0 < t₂ by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith)
    rwa [Real.dist_eq, hL0] at this
  obtain ⟨δg₁, hδg₁_pos, hδg₁⟩ := Metric.continuousWithinAt_iff.mp (hg_cont θ₁ hθ₁_cc) t ht_pos
  obtain ⟨δg₂, hδg₂_pos, hδg₂⟩ := Metric.continuousWithinAt_iff.mp (hg_cont θ₂ hθ₂_cc) t ht_pos
  obtain ⟨δh₁, hδh₁_pos, hδh₁⟩ := Metric.continuousAt_iff.mp hh''_cont₁ t ht_pos
  obtain ⟨δh₂, hδh₂_pos, hδh₂⟩ := Metric.continuousAt_iff.mp hh''_cont₂ t ht_pos
  set δ_int := min (min (θ₁ - a) (b - θ₁)) (min (θ₂ - a) (b - θ₂))
  have hδ_int_pos : 0 < δ_int := by
    have := hθ₁_mem.1; have := hθ₁_mem.2; have := hθ₂_mem.1; have := hθ₂_mem.2
    dsimp only [δ_int]; positivity
  set δ_c := min ((t / 2) / (D₁ + 1)) ((t / 2) / (D₂ + 1))
  have hδ_c_pos : 0 < δ_c := by positivity
  have hδ_bound_pos : (0 : ℝ) < min (min δ_int δ_c) (min (min δg₁ δg₂) (min δh₁ δh₂)) := by
    positivity
  have hδ_small : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      δ < min (min δ_int δ_c) (min (min δg₁ δg₂) (min δh₁ δh₂)) :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hδ_bound_pos) fun _ h ↦ h.2
  filter_upwards [self_mem_nhdsWithin, hδ_small, hunif''₁, hunif''₂] with
    δ (hδ_pos : 0 < δ) hδ_lt hunif''₁δ hunif''₂δ
  have hδ_lt_int : δ < δ_int :=
    lt_of_lt_of_le hδ_lt ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_lt_c : δ < δ_c := lt_of_lt_of_le hδ_lt ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_lt_g₁ : δ < δg₁ :=
    lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ_lt_g₂ : δ < δg₂ :=
    lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ_lt_h₁ : δ < δh₁ :=
    lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_lt_h₂ : δ < δh₂ :=
    lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hD₁_δ : D₁ * δ ≤ t / 2 := by
    have h2 : δ * (D₁ + 1) ≤ t / 2 :=
      (le_div_iff₀ (by positivity)).mp (hδ_lt_c.le.trans (min_le_left _ _))
    nlinarith
  have hD₂_δ : D₂ * δ ≤ t / 2 := by
    have h2 : δ * (D₂ + 1) ≤ t / 2 :=
      (le_div_iff₀ (by positivity)).mp (hδ_lt_c.le.trans (min_le_right _ _))
    nlinarith
  have hsub₁_oo : Icc (θ₁ - δ) (θ₁ + δ) ⊆ Ioo a b := fun x hx ↦
    ⟨by linarith [lt_of_lt_of_le hδ_lt_int ((min_le_left _ _).trans (min_le_left _ _)), hx.1],
     by linarith [lt_of_lt_of_le hδ_lt_int ((min_le_left _ _).trans (min_le_right _ _)), hx.2]⟩
  have hsub₂_oo : Icc (θ₂ - δ) (θ₂ + δ) ⊆ Ioo a b := fun x hx ↦
    ⟨by linarith [lt_of_lt_of_le hδ_lt_int ((min_le_right _ _).trans (min_le_left _ _)), hx.1],
     by linarith [lt_of_lt_of_le hδ_lt_int ((min_le_right _ _).trans (min_le_right _ _)), hx.2]⟩
  have hsub₁_cc : Icc (θ₁ - δ) (θ₁ + δ) ⊆ Icc a b := hsub₁_oo.trans Ioo_subset_Icc_self
  have hsub₂_cc : Icc (θ₂ - δ) (θ₂ + δ) ⊆ Icc a b := hsub₂_oo.trans Ioo_subset_Icc_self
  have hball_eq : ∀ {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc a b), Icc (θ₀ - δ) (θ₀ + δ) ⊆ Icc a b →
      Subtype.val '' Metric.ball (⟨θ₀, hθ₀⟩ : Icc a b) δ = Ioo (θ₀ - δ) (θ₀ + δ) := by
    intro θ₀ hθ₀ hsub
    ext y
    simp only [Set.mem_image, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.mem_Ioo, abs_lt]
    exact ⟨fun ⟨x, hd, hx⟩ ↦ hx ▸ ⟨by linarith [hd.1], by linarith [hd.2]⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨⟨y, hsub ⟨hy1.le, hy2.le⟩⟩, ⟨by linarith, by linarith⟩, rfl⟩⟩
  have hball_bnd : ∀ {f : ℝ → ℝ} {θ₀ δ₁ : ℝ},
      (∀ x ∈ Icc (θ₀ - δ) (θ₀ + δ), dist x θ₀ < δ₁ → dist (f x) (f θ₀) < t) → δ < δ₁ →
      ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), f θ₀ - t ≤ f θ ∧ f θ ≤ f θ₀ + t := fun hf hδ₁ θ hθ ↦ by
    have h1 := hf θ hθ (by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    rw [Real.dist_eq] at h1
    exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
  have hg_bnd_of : ∀ {θ₀ δ₁ : ℝ}, Icc (θ₀ - δ) (θ₀ + δ) ⊆ Icc a b →
      (∀ ⦃x : ℝ⦄, x ∈ Icc a b → dist x θ₀ < δ₁ → dist (g_μ x) (g_μ θ₀) < t) → δ < δ₁ →
      ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), g_μ θ₀ - t ≤ g_μ θ ∧ g_μ θ ≤ g_μ θ₀ + t :=
    fun hsub hδg hδ₁ ↦ hball_bnd (fun x hx hdist ↦ hδg (x := x) (hsub hx) hdist) hδ₁
  have hg₁_bnd := hg_bnd_of hsub₁_cc hδg₁ hδ_lt_g₁
  have hg₂_bnd := hg_bnd_of hsub₂_cc hδg₂ hδ_lt_g₂
  have hh''₁_bnd := hball_bnd (θ₀ := θ₁) (fun x _ hdist ↦ hδh₁ (x := x) hdist) hδ_lt_h₁
  have hh''₂_bnd := hball_bnd (θ₀ := θ₂) (fun x _ hdist ↦ hδh₂ (x := x) hdist) hδ_lt_h₂
  set r₁_hi : ℝ := -h'' θ₁ + 2 * t
  set r₁_lo : ℝ := -h'' θ₁ - 2 * t
  set r₂_lo : ℝ := -h'' θ₂ - 2 * t
  set r₂_hi : ℝ := -h'' θ₂ + 2 * t
  have hr₁_hi_pos : 0 < r₁_hi := by dsimp only [r₁_hi]; linarith only [hh''₁_neg, ht_pos]
  have hr₁_lo_pos : 0 < r₁_lo := by dsimp only [r₁_lo]; linarith only [ht_h₁, hh''₁_neg]
  have hr₂_lo_pos : 0 < r₂_lo := by dsimp only [r₂_lo]; linarith only [ht_h₂, hh''₂_neg]
  have hr₂_hi_pos : 0 < r₂_hi := by dsimp only [r₂_hi]; linarith only [hh''₂_neg, ht_pos]
  have hlim_g : ∀ {cb db rb ca da ra : ℝ}, 0 < ca → 0 < rb → 0 < ra →
      Tendsto (fun N : ℕ ↦ (cb * Real.exp db *
        ∫ x in Ioo (-Real.sqrt N * δ) (Real.sqrt N * δ), Real.exp (-(rb / 2) * x ^ 2)) /
        (ca * Real.exp da *
        ∫ x in Ioo (-Real.sqrt N * δ) (Real.sqrt N * δ), Real.exp (-(ra / 2) * x ^ 2))) atTop
        (𝓝 ((cb * Real.exp db * Real.sqrt (Real.pi / (rb / 2))) /
          (ca * Real.exp da * Real.sqrt (Real.pi / (ra / 2))))) := by
    intro cb db rb ca da ra hca hrb hra
    have hsp : 0 < Real.sqrt (Real.pi / (ra / 2)) :=
      Real.sqrt_pos.mpr (div_pos Real.pi_pos (half_pos hra))
    have hden : ca * Real.exp da * Real.sqrt (Real.pi / (ra / 2)) ≠ 0 := by positivity
    exact ((tendsto_const_nhds (x := cb * Real.exp db)).mul
        (tendsto_integral_Ioo_gaussian hδ_pos hrb)).div
      ((tendsto_const_nhds (x := ca * Real.exp da)).mul
        (tendsto_integral_Ioo_gaussian hδ_pos hra)) hden
  have hA_lim : Tendsto (fun N : ℕ ↦
      ((g_μ θ₂ + t) * Real.exp (d₂ + t) *
        ∫ x in Ioo (-Real.sqrt N * δ) (Real.sqrt N * δ), Real.exp (-(r₂_lo / 2) * x ^ 2)) /
      ((g_μ θ₁ - t) * Real.exp (d₁ - t) *
        ∫ x in Ioo (-Real.sqrt N * δ) (Real.sqrt N * δ), Real.exp (-(r₁_hi / 2) * x ^ 2)))
      atTop (𝓝 (U_val t)) := hlim_g (by linarith only [ht_g₁, hg₁_pos]) hr₂_lo_pos hr₁_hi_pos
  have hB_lim : Tendsto (fun N : ℕ ↦
      ((g_μ θ₂ - t) * Real.exp (d₂ - t) *
        ∫ x in Ioo (-Real.sqrt N * δ) (Real.sqrt N * δ), Real.exp (-(r₂_hi / 2) * x ^ 2)) /
      ((g_μ θ₁ + t) * Real.exp (d₁ + t) *
        ∫ x in Ioo (-Real.sqrt N * δ) (Real.sqrt N * δ), Real.exp (-(r₁_lo / 2) * x ^ 2)))
      atTop (𝓝 (L_val t)) := hlim_g (by linarith only [hg₁_pos, ht_pos]) hr₂_hi_pos hr₁_lo_pos
  have hunif''₁_ev := eventually_abs_sub_le_of_unif hunif''₁δ ht_pos
  have hunif''₂_ev := eventually_abs_sub_le_of_unif hunif''₂δ ht_pos
  have hd₁_ev := eventually_abs_sub_le_of_tendsto hd₁ (by positivity : 0 < t / 2)
  have hd₂_ev := eventually_abs_sub_le_of_tendsto hd₂ (by positivity : 0 < t / 2)
  let DenLo : ℕ → ℝ := fun N ↦ (g_μ θ₁ - t) * Real.exp ((N : ℝ) * h θ₁ + (d₁ - t)) *
    ((Real.sqrt N)⁻¹ *
      ∫ x in Ioo (-Real.sqrt N * δ) (Real.sqrt N * δ), Real.exp (-(r₁_hi / 2) * x ^ 2))
  let DenHi : ℕ → ℝ := fun N ↦ (g_μ θ₁ + t) * Real.exp ((N : ℝ) * h θ₁ + (d₁ + t)) *
    ((Real.sqrt N)⁻¹ *
      ∫ x in Ioo (-Real.sqrt N * δ) (Real.sqrt N * δ), Real.exp (-(r₁_lo / 2) * x ^ 2))
  let NumLo : ℕ → ℝ := fun N ↦ (g_μ θ₂ - t) * Real.exp ((N : ℝ) * h θ₂ + (d₂ - t)) *
    ((Real.sqrt N)⁻¹ *
      ∫ x in Ioo (-Real.sqrt N * δ) (Real.sqrt N * δ), Real.exp (-(r₂_hi / 2) * x ^ 2))
  let NumHi : ℕ → ℝ := fun N ↦ (g_μ θ₂ + t) * Real.exp ((N : ℝ) * h θ₂ + (d₂ + t)) *
    ((Real.sqrt N)⁻¹ *
      ∫ x in Ioo (-Real.sqrt N * δ) (Real.sqrt N * δ), Real.exp (-(r₂_lo / 2) * x ^ 2))
  have hIoo₁_sub : Ioo (θ₁ - δ) (θ₁ + δ) ⊆ Icc a b := Ioo_subset_Icc_self.trans hsub₁_cc
  have hIoo₂_sub : Ioo (θ₂ - δ) (θ₂ + δ) ⊆ Icc a b := Ioo_subset_Icc_self.trans hsub₂_cc
  have hstep : ∀ᶠ N : ℕ in atTop,
      0 < DenLo N ∧ 0 < NumLo N ∧
      (DenLo N ≤ occupationIntegral μ (m N)
          (Subtype.val '' Metric.ball (⟨θ₁, hθ₁_cc⟩ : Icc a b) δ) ∧
        occupationIntegral μ (m N)
          (Subtype.val '' Metric.ball (⟨θ₁, hθ₁_cc⟩ : Icc a b) δ) ≤ DenHi N) ∧
      (NumLo N ≤ occupationIntegral μ (m N)
          (Subtype.val '' Metric.ball (⟨θ₂, hθ₂_cc⟩ : Icc a b) δ) ∧
        occupationIntegral μ (m N)
          (Subtype.val '' Metric.ball (⟨θ₂, hθ₂_cc⟩ : Icc a b) δ) ≤ NumHi N) := by
    filter_upwards [eventually_ge_atTop 1, hm, hh_N_deriv, hh'_N_deriv, hC₁, hC₂,
      hunif''₁_ev, hunif''₂_ev, hd₁_ev, hd₂_ev] with
      N hN1 ⟨hcontN, hposN⟩ hhN_der hh'N_der hC₁N hC₂N h₁_der2 h₂_der2 hd₁N hd₂N
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hm_exp : ∀ θ ∈ Icc a b, m N θ = Real.exp ((N : ℝ) * scaledLogMean N (m N) θ) :=
      fun θ hθ ↦ by
        rw [scaledLogMean_apply, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul,
          Real.exp_log (hposN θ hθ)]
    have hcont_gm : ContinuousOn (fun θ ↦ g_μ θ * m N θ) (Icc a b) := hg_cont.mul hcontN
    have hwell : ∀ {θ₀ d₀ C₀ D₀ : ℝ} (hθ₀_cc : θ₀ ∈ Icc a b),
        Icc (θ₀ - δ) (θ₀ + δ) ⊆ Ioo a b → Icc (θ₀ - δ) (θ₀ + δ) ⊆ Icc a b →
        Ioo (θ₀ - δ) (θ₀ + δ) ⊆ Icc a b →
        (∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), g_μ θ₀ - t ≤ g_μ θ ∧ g_μ θ ≤ g_μ θ₀ + t) →
        (∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), h'' θ₀ - t ≤ h'' θ ∧ h'' θ ≤ h'' θ₀ + t) →
        (∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), |h''_N N θ - h'' θ| ≤ t) →
        |(N : ℝ) * h'_N N θ₀| ≤ C₀ → C₀ ≤ D₀ → D₀ * δ ≤ t / 2 →
        |(N : ℝ) * (scaledLogMean N (m N) θ₀ - h θ₀) - d₀| ≤ t / 2 →
        0 ≤ g_μ θ₀ - t →
        (g_μ θ₀ - t) * Real.exp ((N : ℝ) * h θ₀ + (d₀ - t)) * ((Real.sqrt N)⁻¹ *
            ∫ x in Ioo (-Real.sqrt N * δ) (Real.sqrt N * δ),
              Real.exp (-((-h'' θ₀ + 2 * t) / 2) * x ^ 2)) ≤
          occupationIntegral μ (m N) (Subtype.val '' Metric.ball (⟨θ₀, hθ₀_cc⟩ : Icc a b) δ) ∧
        occupationIntegral μ (m N) (Subtype.val '' Metric.ball (⟨θ₀, hθ₀_cc⟩ : Icc a b) δ) ≤
          (g_μ θ₀ + t) * Real.exp ((N : ℝ) * h θ₀ + (d₀ + t)) * ((Real.sqrt N)⁻¹ *
            ∫ x in Ioo (-Real.sqrt N * δ) (Real.sqrt N * δ),
              Real.exp (-((-h'' θ₀ - 2 * t) / 2) * x ^ 2)) := by
      intro θ₀ d₀ C₀ D₀ hθ₀_cc hsub_oo hsub_cc hIoo_sub hg_bnd hh''_bnd h_der2 hCN hCD hDδ hdN hgt
      have htay := taylor2_sandwich (m₂ := h'' θ₀ - 2 * t) (M₂ := h'' θ₀ + 2 * t)
        (fun x hx ↦ hhN_der x (hsub_oo hx)) (fun x hx ↦ hh'N_der x (hsub_oo hx))
        (fun x hx ↦ by
          have h1 := abs_le.mp (h_der2 x hx); have h2 := hh''_bnd x hx
          exact ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩)
      rw [hball_eq hθ₀_cc hsub_cc,
        occupationIntegral_eq_setIntegral_mul hμ_dens hg_cont hg_nn hIoo_sub measurableSet_Ioo]
      refine setIntegral_Ioo_gauss_sandwich hδ_pos hN1
        ((hcont_gm.integrableOn_Icc).mono_set hIoo_sub) hgt
        (fun θ hθ ↦ hg_bnd θ (Ioo_subset_Icc_self hθ))
        (fun θ hθ ↦ (hposN θ (hIoo_sub hθ)).le) fun θ hθ ↦ ?_
      rw [hm_exp θ (hIoo_sub hθ)]
      have hlin : |(N : ℝ) * h'_N N θ₀ * (θ - θ₀)| ≤ t / 2 := by
        rw [abs_mul]
        rcases hθ with ⟨hθ1, hθ2⟩
        have hθ_abs : |θ - θ₀| ≤ δ := abs_le.mpr ⟨by linarith only [hθ1], by linarith only [hθ2]⟩
        have hD₀_nn : 0 ≤ D₀ := (abs_nonneg _).trans (hCN.trans hCD)
        exact ((mul_le_mul_of_nonneg_right (hCN.trans hCD) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hθ_abs hD₀_nn)).trans hDδ
      have hd := abs_le.mp hdN; have hl := abs_le.mp hlin; have ht := htay θ hθ
      have ht1 := mul_le_mul_of_nonneg_left ht.1 hN_pos.le
      have ht2 := mul_le_mul_of_nonneg_left ht.2 hN_pos.le
      exact ⟨Real.exp_le_exp.mpr (by linarith only [hd.1, hl.1, ht1]),
        Real.exp_le_exp.mpr (by linarith only [hd.2, hl.2, ht2])⟩
    exact ⟨mul_pos (mul_pos (by linarith only [ht_g₁, hg₁_pos]) (Real.exp_pos _))
        (mul_pos (inv_pos.mpr hs_pos) (integral_Ioo_gaussian_pos hδ_pos hN1)),
      mul_pos (mul_pos (by linarith only [ht_g₂, hg₂_pos]) (Real.exp_pos _))
        (mul_pos (inv_pos.mpr hs_pos) (integral_Ioo_gaussian_pos hδ_pos hN1)),
      hwell hθ₁_cc hsub₁_oo hsub₁_cc hIoo₁_sub hg₁_bnd hh''₁_bnd h₁_der2 hC₁N
        (le_max_left C₁ 0) hD₁_δ hd₁N (by linarith only [ht_g₁, hg₁_pos]),
      hwell hθ₂_cc hsub₂_oo hsub₂_cc hIoo₂_sub hg₂_bnd hh''₂_bnd h₂_der2 hC₂N
        (le_max_left C₂ 0) hD₂_δ hd₂N (by linarith only [ht_g₂, hg₂_pos])⟩
  refine eventually_abs_div_sub_le_of_sandwich hε hU_close hL_close
    (hstep.mono fun _ h ↦ h.1) (hstep.mono fun _ h ↦ h.2.1)
    (hstep.mono fun _ h ↦ h.2.2.1) (hstep.mono fun _ h ↦ h.2.2.2) ?_ ?_
  · refine hA_lim.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hs_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
    dsimp only [NumHi, DenLo]; simp only [hh_eq, Real.exp_add]; field_simp
  · refine hB_lim.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hs_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
    dsimp only [NumLo, DenHi]; simp only [hh_eq, Real.exp_add]; field_simp

/-- **Remark 3 (`\label{cor:1d_K2}`, lines 506–519, proof lines 1464–1546)**:
Interior two-point emerging dominance on `[a, b]` when `{θ*_1, θ*_2} ⊂ (a, b)` are the unique
global maximizers of `h` on `supp(μ)` with `g_μ(θ*_i) > 0`, `h(θ*_1) = h(θ*_2)`,
`h''(θ*_1), h''(θ*_2) < 0`, `N(h_N(θ*_i) - h(θ*_i)) → d_i`, `|N h'_N(θ*_i)| ≤ C_i` eventually,
and `h''_N → h''` uniformly near `θ*_i`. -/
theorem emergingDominance_two_point_interior {a b : ℝ} (hab : a < b)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (g_μ : ℝ → ℝ)
    (hμ_dens : μ = (volume.restrict (Icc a b)).withDensity (fun θ ↦ ENNReal.ofReal (g_μ θ)))
    (hg_cont : ContinuousOn g_μ (Icc a b)) (hg_nn : ∀ θ ∈ Icc a b, 0 ≤ g_μ θ)
    (θ₁ θ₂ : ℝ) (hθ₁_mem : θ₁ ∈ Ioo a b) (hθ₂_mem : θ₂ ∈ Ioo a b) (hne : θ₁ ≠ θ₂)
    (hg₁_pos : 0 < g_μ θ₁) (hg₂_pos : 0 < g_μ θ₂) (m : ℕ → ℝ → ℝ)
    (hm : ∀ᶠ N in atTop, ContinuousOn (m N) (Icc a b) ∧ ∀ θ ∈ Icc a b, 0 < m N θ)
    (h h'' : ℝ → ℝ)
    (hunif : TendstoUniformlyOn (fun N ↦ scaledLogMean N (m N)) h atTop (Icc a b))
    (hh_cont : ContinuousOn h (Icc a b))
    (hh''_cont₁ : ContinuousAt h'' θ₁) (hh''_cont₂ : ContinuousAt h'' θ₂)
    (hmax : ∀ θ ∈ Measure.support μ, θ ≠ θ₁ → θ ≠ θ₂ → h θ < h θ₁)
    (hh_eq : h θ₁ = h θ₂) (hh''₁_neg : h'' θ₁ < 0) (hh''₂_neg : h'' θ₂ < 0) (d₁ d₂ : ℝ)
    (hd₁ : Tendsto (fun N : ℕ ↦ (N : ℝ) * (scaledLogMean N (m N) θ₁ - h θ₁)) atTop (𝓝 d₁))
    (hd₂ : Tendsto (fun N : ℕ ↦ (N : ℝ) * (scaledLogMean N (m N) θ₂ - h θ₂)) atTop (𝓝 d₂))
    (h'_N h''_N : ℕ → ℝ → ℝ) (C₁ C₂ : ℝ)
    (hC₁ : ∀ᶠ N : ℕ in atTop, |(N : ℝ) * h'_N N θ₁| ≤ C₁)
    (hC₂ : ∀ᶠ N : ℕ in atTop, |(N : ℝ) * h'_N N θ₂| ≤ C₂)
    (hh_N_deriv : ∀ᶠ N in atTop, ∀ θ ∈ Ioo a b, HasDerivAt (scaledLogMean N (m N)) (h'_N N θ) θ)
    (hh'_N_deriv : ∀ᶠ N in atTop, ∀ θ ∈ Ioo a b, HasDerivAt (h'_N N) (h''_N N θ) θ)
    (hunif''₁ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), TendstoUniformlyOn h''_N h'' atTop (Icc (θ₁ - δ) (θ₁ + δ)))
    (hunif''₂ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), TendstoUniformlyOn h''_N h'' atTop (Icc (θ₂ - δ) (θ₂ + δ))) :
    IsEmergingDominance μ m ![θ₁, θ₂]
      ![(Real.exp d₁ * g_μ θ₁ / Real.sqrt (-h'' θ₁)) /
          (Real.exp d₁ * g_μ θ₁ / Real.sqrt (-h'' θ₁) +
            Real.exp d₂ * g_μ θ₂ / Real.sqrt (-h'' θ₂)),
        (Real.exp d₂ * g_μ θ₂ / Real.sqrt (-h'' θ₂)) /
          (Real.exp d₁ * g_μ θ₁ / Real.sqrt (-h'' θ₁) +
            Real.exp d₂ * g_μ θ₂ / Real.sqrt (-h'' θ₂))] := by
  have hθ₁_cc : θ₁ ∈ Icc a b := Ioo_subset_Icc_self hθ₁_mem
  have hθ₂_cc : θ₂ ∈ Icc a b := Ioo_subset_Icc_self hθ₂_mem
  have hs₁_pos : 0 < Real.sqrt (-h'' θ₁) := Real.sqrt_pos.mpr (neg_pos.mpr hh''₁_neg)
  have hs₂_pos : 0 < Real.sqrt (-h'' θ₂) := Real.sqrt_pos.mpr (neg_pos.mpr hh''₂_neg)
  have hα₁_pos : 0 < Real.exp d₁ * g_μ θ₁ / Real.sqrt (-h'' θ₁) :=
    div_pos (mul_pos (Real.exp_pos _) hg₁_pos) hs₁_pos
  have hα₂_pos : 0 < Real.exp d₂ * g_μ θ₂ / Real.sqrt (-h'' θ₂) :=
    div_pos (mul_pos (Real.exp_pos _) hg₂_pos) hs₂_pos
  set c₀ : ℝ := (Real.exp d₂ * g_μ θ₂ / Real.sqrt (-h'' θ₂)) /
    (Real.exp d₁ * g_μ θ₁ / Real.sqrt (-h'' θ₁))
  have hc₀_pos : 0 < c₀ := div_pos hα₂_pos hα₁_pos
  have hdom := emergingDominance_Icc_of_two_maxima hab μ g_μ hμ_dens hg_cont hθ₁_cc hθ₂_cc
    hne hg₁_pos hg₂_pos m hm h hunif hh_cont hmax hh_eq hc₀_pos
    (fun _ hε ↦ interior_ratio_near_zero μ g_μ hμ_dens hg_cont hg_nn θ₁ θ₂
      hθ₁_mem hθ₂_mem hg₁_pos hg₂_pos m hm h h'' hh''_cont₁ hh''_cont₂ hh_eq
      hh''₁_neg hh''₂_neg d₁ d₂ hd₁ hd₂ h'_N h''_N C₁ C₂ hC₁ hC₂ hh_N_deriv hh'_N_deriv
      hunif''₁ hunif''₂ hθ₁_cc hθ₂_cc hε)
  have hw_eq : ![1 / (1 + c₀), c₀ / (1 + c₀)] =
      ![(Real.exp d₁ * g_μ θ₁ / Real.sqrt (-h'' θ₁)) /
          (Real.exp d₁ * g_μ θ₁ / Real.sqrt (-h'' θ₁) +
            Real.exp d₂ * g_μ θ₂ / Real.sqrt (-h'' θ₂)),
        (Real.exp d₂ * g_μ θ₂ / Real.sqrt (-h'' θ₂)) /
          (Real.exp d₁ * g_μ θ₁ / Real.sqrt (-h'' θ₁) +
            Real.exp d₂ * g_μ θ₂ / Real.sqrt (-h'' θ₂))] := by
    have hs₁_ne : Real.sqrt (-h'' θ₁) ≠ 0 := hs₁_pos.ne'
    have hs₂_ne : Real.sqrt (-h'' θ₂) ≠ 0 := hs₂_pos.ne'
    have hden_ne : Real.exp d₁ * g_μ θ₁ / Real.sqrt (-h'' θ₁) +
        Real.exp d₂ * g_μ θ₂ / Real.sqrt (-h'' θ₂) ≠ 0 := by positivity
    have hc1_ne : 1 + c₀ ≠ 0 := by linarith
    ext i
    match i with
    | 0 => dsimp only [c₀, Matrix.cons_val_zero]; field_simp
    | 1 => dsimp only [c₀, Matrix.cons_val_one, Matrix.cons_val_fin_one]; field_simp
  rwa [← hw_eq]

/-- Counterexample showing that Remark 3 (`\label{cor:1d_K2}`, lines 506–519) requires interior
peak density positivity `0 < g_μ θ₁` and `0 < g_μ θ₂` even when `θ₁, θ₂ ∈ supp(μ)` and `g_μ` is
continuous on `[a, b]`: taking `[a, b] = [-2, 2]`, `θ₁ = -1`, `θ₂ = 1`,
`g_μ(θ) = (3 / 28) * (θ + 1)^2`, and `m_N(θ) = exp(N (2 - (θ^2 - 1)^2))`, every literal
hypothesis of Remark 3 holds (`supp(μ) = [-2, 2]`, `g_μ(-1) = 0`), yet no positive-weight
two-point emerging dominance holds at `{-1, 1}`. -/
theorem two_point_interior_zero_density_counterexample :
    let g_μ : ℝ → ℝ := fun θ ↦ (3 / 28 : ℝ) * (θ + 1) ^ 2
    let μ : Measure ℝ :=
      (volume.restrict (Icc (-2) 2)).withDensity (fun θ ↦ ENNReal.ofReal (g_μ θ))
    let h : ℝ → ℝ := fun θ ↦ 2 - (θ ^ 2 - 1) ^ 2
    let h' : ℝ → ℝ := fun θ ↦ -4 * θ * (θ ^ 2 - 1)
    let h'' : ℝ → ℝ := fun θ ↦ -12 * θ ^ 2 + 4
    let m : ℕ → ℝ → ℝ := fun N θ ↦ Real.exp ((N : ℝ) * h θ)
    ∃ (hμ_prob : IsProbabilityMeasure μ),
      ContinuousOn g_μ (Icc (-2) 2) ∧
      (∀ θ ∈ Icc (-2) 2, 0 ≤ g_μ θ) ∧
      g_μ (-1) = 0 ∧
      (-1 : ℝ) ∈ Measure.support μ ∧ (1 : ℝ) ∈ Measure.support μ ∧
      (-1 : ℝ) ∈ Ioo (-2 : ℝ) 2 ∧ (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 ∧ (-1 : ℝ) ≠ 1 ∧
      TendstoUniformlyOn (fun N ↦ scaledLogMean N (m N)) h atTop (Icc (-2) 2) ∧
      (∀ θ ∈ Measure.support μ, θ ≠ -1 → θ ≠ 1 → h θ < h (-1)) ∧
      0 < h (-1) ∧ h (-1) = h 1 ∧ h' (-1) = 0 ∧ h' 1 = 0 ∧
      h'' (-1) = h'' 1 ∧ h'' (-1) < 0 ∧
      (∀ θ : ℝ, HasDerivAt h (h' θ) θ) ∧
      (∀ θ : ℝ, HasDerivAt h' (h'' θ) θ) ∧
      (¬ ∃ w : Fin 2 → ℝ, @IsEmergingDominance _ _ _ _ μ hμ_prob m 2 ![-1, 1] w) := by
  intro g_μ μ h h' h'' m
  have hg_cont : ContinuousOn g_μ (Icc (-2) 2) :=
    (continuous_const.mul ((continuous_id.add continuous_const).pow 2)).continuousOn
  have hg_nn : ∀ θ ∈ Icc (-2) 2, 0 ≤ g_μ θ := fun θ _ ↦ by dsimp only [g_μ]; positivity
  have hIcc_int : ∫ θ in Icc (-2 : ℝ) 2, g_μ θ = 1 := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    have hderiv : ∀ θ ∈ uIcc (-2 : ℝ) 2,
        HasDerivAt (fun x : ℝ ↦ (1 / 28 : ℝ) * (x + 1) ^ 3) (g_μ θ) θ := by
      intro θ _
      have hlin : HasDerivAt (fun x : ℝ ↦ x + 1) 1 θ := (hasDerivAt_id θ).add_const 1
      exact (((hasDerivAt_pow 3 (θ + 1)).comp θ hlin).const_mul (1 / 28 : ℝ)).congr_deriv
        (by dsimp only [g_μ]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul ((continuous_id.add continuous_const).pow 2)).intervalIntegrable _ _)]
    norm_num
  have hIsProb : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (hg_cont.integrableOn_Icc) (ae_restrict_of_forall_mem measurableSet_Icc hg_nn),
      hIcc_int, ENNReal.ofReal_one]
  have hsupp_eq : Measure.support μ = Icc (-2 : ℝ) 2 := by
    refine Subset.antisymm (compl_Icc_measure_zero_and_support_subset (μ := μ) rfl).2 ?_
    have hIoo_pos : Ioo (-1 : ℝ) 2 ⊆ Measure.support μ := fun θ hθ ↦
      (mem_support_and_ssubset_of_withDensity (by norm_num : (-2 : ℝ) < 2) (μ := μ) rfl hg_cont
        ⟨by linarith [hθ.1], hθ.2.le⟩
        (mul_pos (by norm_num) (sq_pos_of_pos (by linarith [hθ.1])))).1
    have hIoo_neg : Ioo (-2 : ℝ) (-1) ⊆ Measure.support μ := fun θ hθ ↦
      (mem_support_and_ssubset_of_withDensity (by norm_num : (-2 : ℝ) < 2) (μ := μ) rfl hg_cont
        ⟨hθ.1.le, by linarith [hθ.2]⟩
        (mul_pos (by norm_num) (sq_pos_of_ne_zero (by linarith [hθ.2])))).1
    have h1 : Icc (-1 : ℝ) 2 ⊆ Measure.support μ := by
      rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 2)]
      exact (Measure.isClosed_support (μ := μ)).closure_subset_iff.mpr hIoo_pos
    have h2 : Icc (-2 : ℝ) (-1) ⊆ Measure.support μ := by
      rw [← closure_Ioo (by norm_num : (-2 : ℝ) ≠ -1)]
      exact (Measure.isClosed_support (μ := μ)).closure_subset_iff.mpr hIoo_neg
    intro θ hθ
    rcases le_total θ (-1) with hle | hge
    · exact h2 ⟨hθ.1, hle⟩
    · exact h1 ⟨hge, hθ.2⟩
  have hscaled_eq : ∀ {N : ℕ}, 1 ≤ N → ∀ θ : ℝ, scaledLogMean N (m N) θ = h θ := by
    intro N hN θ
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [m]
    rw [scaledLogMean_apply, Real.log_exp, inv_mul_cancel_left₀ hN_ne]
  have hunif : TendstoUniformlyOn (fun N ↦ scaledLogMean N (m N)) h atTop (Icc (-2) 2) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine eventually_atTop.mpr ⟨1, fun N hN θ _ ↦ ?_⟩
    rw [hscaled_eq hN θ, dist_self]; exact hε
  have hh_deriv : ∀ θ : ℝ, HasDerivAt h (h' θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun x : ℝ ↦ x * x - 1) (2 * θ) θ :=
      (((hasDerivAt_id θ).mul (hasDerivAt_id θ)).sub_const 1).congr_deriv
        (by simp only [id_eq]; ring)
    dsimp only [h]
    have hpow : HasDerivAt (fun x : ℝ ↦ 2 - (x * x - 1) * (x * x - 1)) (h' θ) θ :=
      ((h1.mul h1).const_sub 2).congr_deriv (by dsimp only [h']; ring)
    exact hpow.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by ring)
  have hh'_deriv : ∀ θ : ℝ, HasDerivAt h' (h'' θ) θ := by
    intro θ
    have heq : h' = fun x : ℝ ↦ -4 * x ^ 3 + 4 * x := by
      ext x; dsimp only [h']; ring
    rw [heq]
    have h1 : HasDerivAt (fun x : ℝ ↦ -4 * x ^ 3) (-4 * (3 * θ ^ 2)) θ :=
      (hasDerivAt_pow 3 θ).const_mul (-4 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 θ := by
      simpa using (hasDerivAt_id θ).const_mul 4
    exact (h1.add h2).congr_deriv (by dsimp only [h'']; ring)
  have hmax : ∀ θ ∈ Measure.support μ, θ ≠ -1 → θ ≠ 1 → h θ < h (-1) := by
    intro θ _ hm1 hp1
    have hne0 : θ ^ 2 - 1 ≠ 0 := fun h0 ↦ by
      have : (θ - 1) * (θ + 1) = 0 := by linarith [show (θ - 1) * (θ + 1) = θ ^ 2 - 1 by ring]
      rcases mul_eq_zero.mp this with hsub | hadd
      · exact hp1 (by linarith)
      · exact hm1 (by linarith)
    have hsq_pos : 0 < (θ ^ 2 - 1) ^ 2 := sq_pos_of_ne_zero hne0
    dsimp only [h]; norm_num; linarith
  have : IsProbabilityMeasure μ := hIsProb
  have hnot_dom : ¬ ∃ w : Fin 2 → ℝ, IsEmergingDominance μ m ![-1, 1] w := by
    rintro ⟨w, hdom⟩
    rw [isEmergingDominance_iff] at hdom
    rcases hdom with ⟨_, _, hw_pos, hw_sum, _, htend⟩
    have hw0_pos : 0 < w 0 := hw_pos 0
    have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ (hw_pos i).le
    let fFun : C(ℝ, ℝ) := ⟨fun θ ↦ min 1 (max (-θ) 0),
      continuous_const.min ((continuous_id.neg).max continuous_const)⟩
    let fb : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound fFun 1 fun x y ↦ by
      rw [Real.dist_eq, abs_le]
      have hx0 : 0 ≤ fFun x := le_min zero_le_one (le_max_right _ _)
      have hx1 : fFun x ≤ 1 := min_le_left _ _
      have hy0 : 0 ≤ fFun y := le_min zero_le_one (le_max_right _ _)
      have hy1 : fFun y ≤ 1 := min_le_left _ _
      constructor <;> linarith
    have htend_f : Tendsto (fun N ↦ ∫ θ, fb θ ∂(occupationProbMeasure μ (m N) : Measure ℝ))
        atTop (𝓝 (∫ θ, fb θ ∂(diracMixtureMeasure ![-1, 1] w))) := by
      simpa only [coe_diracMixtureProbMeasure] using
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) fb
    have hlim_eq : ∫ θ, fb θ ∂(diracMixtureMeasure ![-1, 1] w) = w 0 := by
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
        have hf0 : fb (-1) = 1 := by dsimp only [fb, fFun]; norm_num
        have hf1 : fb 1 = 0 := by dsimp only [fb, fFun]; norm_num
        rw [hf0, hf1]; ring
      · exact (h_int_dirac (-1)).smul_measure ENNReal.ofReal_ne_top
      · exact (h_int_dirac 1).smul_measure ENNReal.ofReal_ne_top
    have hbound : ∀ᶠ N in atTop,
        ∫ θ, fb θ ∂(occupationProbMeasure μ (m N) : Measure ℝ) ≤
          8 * Real.exp 1 / Real.sqrt (N : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      have hm_cont : Continuous (m N) :=
        Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub (((continuous_pow 2).sub continuous_const).pow 2)))
      have hcompl : μ (Icc (-2) 2)ᶜ = 0 :=
        (compl_Icc_measure_zero_and_support_subset (μ := μ) rfl).1
      have hm_int : Integrable (m N) μ := by
        refine Integrable.of_bound hm_cont.aestronglyMeasurable (Real.exp (2 * (N : ℝ))) ?_
        filter_upwards [mem_ae_iff.mpr hcompl] with θ _
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        dsimp only [m, h]
        refine Real.exp_le_exp.mpr ?_
        have hsq : 0 ≤ (θ ^ 2 - 1) ^ 2 := sq_nonneg _
        nlinarith
      have hm_nn : 0 ≤ᵐ[μ] m N := Eventually.of_forall fun θ ↦ (Real.exp_pos _).le
      have hden_eq : ∫ θ, m N θ ∂μ = ∫ θ in Icc (-2 : ℝ) 2, g_μ θ * m N θ := by
        rw [← integral_add_compl (measurableSet_Icc (a := (-2 : ℝ)) (b := 2)) hm_int,
          Measure.restrict_eq_zero.mpr hcompl, integral_zero_measure, add_zero,
          ← occupationIntegral_apply,
          occupationIntegral_eq_setIntegral_mul rfl hg_cont hg_nn Subset.rfl measurableSet_Icc]
      have hnum_eq : ∫ θ, fb θ * m N θ ∂μ =
          ∫ θ in Icc (-2 : ℝ) 2, g_μ θ * (fb θ * m N θ) := by
        have hfm_int : Integrable (fun θ ↦ fb θ * m N θ) μ := by
          simpa [mul_comm] using hm_int.bdd_mul fb.continuous.aestronglyMeasurable
            (Eventually.of_forall fun θ ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_right _ _))]
              exact min_le_left _ _)
        rw [← integral_add_compl (measurableSet_Icc (a := (-2 : ℝ)) (b := 2)) hfm_int,
          Measure.restrict_eq_zero.mpr hcompl, integral_zero_measure, add_zero,
          ← occupationIntegral_apply,
          occupationIntegral_eq_setIntegral_mul rfl hg_cont hg_nn Subset.rfl measurableSet_Icc]
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1
      have hsub_den : Icc (1 - 1 / (2 * Real.sqrt (N : ℝ))) 1 ⊆ Icc (-2 : ℝ) 2 := by
        intro θ hθ
        have : (1 / 2 : ℝ) ≤ 1 - 1 / (2 * Real.sqrt (N : ℝ)) := by
          have : 1 / (2 * Real.sqrt (N : ℝ)) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hgm_intOn : IntegrableOn (fun θ ↦ g_μ θ * m N θ) (Icc (-2) 2) volume :=
        (hg_cont.mul hm_cont.continuousOn).integrableOn_Icc
      have hden_ge : (1 / (2 * Real.sqrt (N : ℝ))) *
          ((3 / 28 : ℝ) * Real.exp (2 * (N : ℝ) - 1)) ≤ ∫ θ, m N θ ∂μ := by
        rw [hden_eq]
        have h1 : ∫ θ in Icc (1 - 1 / (2 * Real.sqrt (N : ℝ))) 1,
            (3 / 28 : ℝ) * Real.exp (2 * (N : ℝ) - 1) ≤
            ∫ θ in Icc (1 - 1 / (2 * Real.sqrt (N : ℝ))) 1, g_μ θ * m N θ := by
          refine setIntegral_mono_on continuousOn_const.integrableOn_Icc
            (hgm_intOn.mono hsub_den le_rfl) measurableSet_Icc fun θ hθ ↦ ?_
          have hθ_nn : 0 ≤ θ := by
            have : 1 / (2 * Real.sqrt (N : ℝ)) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) (by linarith)
            linarith [hθ.1]
          have hg_ge : (3 / 28 : ℝ) ≤ g_μ θ := by
            dsimp only [g_μ]; nlinarith
          have h1mθ_nn : 0 ≤ 1 - θ := by linarith [hθ.2]
          have h1mθ_le : 1 - θ ≤ 1 / (2 * Real.sqrt (N : ℝ)) := by linarith [hθ.1]
          have hθ1_le : θ + 1 ≤ 2 := by linarith [hθ.2]
          have hθ1_nn : 0 ≤ θ + 1 := by linarith
          have hsq1 : (θ - 1) ^ 2 ≤ 1 / (4 * (N : ℝ)) := by
            have : (θ - 1) ^ 2 = (1 - θ) ^ 2 := by ring
            rw [this]
            calc (1 - θ) ^ 2 ≤ (1 / (2 * Real.sqrt (N : ℝ))) ^ 2 := by nlinarith
              _ = 1 / (4 * (Real.sqrt (N : ℝ)) ^ 2) := by ring
              _ = 1 / (4 * (N : ℝ)) := by rw [Real.sq_sqrt hN_pos.le]
          have hsq2 : (θ + 1) ^ 2 ≤ 4 := by nlinarith
          have hsq : (θ ^ 2 - 1) ^ 2 ≤ 1 / (N : ℝ) := by
            have hfac : (θ ^ 2 - 1) ^ 2 = (θ - 1) ^ 2 * (θ + 1) ^ 2 := by ring
            rw [hfac]
            calc (θ - 1) ^ 2 * (θ + 1) ^ 2 ≤ (1 / (4 * (N : ℝ))) * 4 :=
                  mul_le_mul hsq1 hsq2 (sq_nonneg _) (by positivity)
              _ = 1 / (N : ℝ) := by field_simp [hN_pos.ne']
          have hexp_ge : Real.exp (2 * (N : ℝ) - 1) ≤ m N θ := by
            dsimp only [m, h]
            refine Real.exp_le_exp.mpr ?_
            have hmul := mul_le_mul_of_nonneg_left hsq hN_pos.le
            have hN_mul : (N : ℝ) * (1 / (N : ℝ)) = 1 := mul_one_div_cancel hN_pos.ne'
            nlinarith
          exact mul_le_mul hg_ge hexp_ge (by positivity) (by positivity)
        have h2 : ∫ θ in Icc (1 - 1 / (2 * Real.sqrt (N : ℝ))) 1, g_μ θ * m N θ ≤
            ∫ θ in Icc (-2 : ℝ) 2, g_μ θ * m N θ :=
          setIntegral_mono_set hgm_intOn
            (Eventually.of_forall fun θ ↦ mul_nonneg (by dsimp only [g_μ]; positivity)
              (Real.exp_pos _).le) hsub_den.eventuallySubset
        have hconst : ∫ θ in Icc (1 - 1 / (2 * Real.sqrt (N : ℝ))) 1,
            (3 / 28 : ℝ) * Real.exp (2 * (N : ℝ) - 1) =
            (1 / (2 * Real.sqrt (N : ℝ))) * ((3 / 28 : ℝ) * Real.exp (2 * (N : ℝ) - 1)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by
              linarith [show (0 : ℝ) ≤ 1 / (2 * Real.sqrt (N : ℝ)) by positivity])]
          congr 1; ring
        exact hconst ▸ h1.trans h2
      have hden_pos : 0 < ∫ θ, m N θ ∂μ := lt_of_lt_of_le
        (mul_pos (div_pos zero_lt_one (mul_pos two_pos hsqrt_pos))
          (mul_pos (by norm_num) (Real.exp_pos _))) hden_ge
      have hnum_le : ∫ θ, fb θ * m N θ ∂μ ≤
          (3 / 7 : ℝ) * Real.exp (2 * (N : ℝ)) / (N : ℝ) := by
        rw [hnum_eq]
        have hgfm_intOn : IntegrableOn (fun θ ↦ g_μ θ * (fb θ * m N θ)) (Icc (-2) 2) volume :=
          (hg_cont.mul (fb.continuous.continuousOn.mul hm_cont.continuousOn)).integrableOn_Icc
        have h1 : ∫ θ in Icc (-2 : ℝ) 2, g_μ θ * (fb θ * m N θ) ≤
            ∫ θ in Icc (-2 : ℝ) 2, (3 / 28 : ℝ) * Real.exp (2 * (N : ℝ)) / (N : ℝ) := by
          refine setIntegral_mono_on hgfm_intOn
            continuousOn_const.integrableOn_Icc measurableSet_Icc
            fun θ hθ ↦ ?_
          by_cases hθ_le : θ ≤ 0
          · have hf_le : fb θ ≤ 1 := min_le_left _ _
            have h1mθ : 1 ≤ 1 - θ := by linarith
            have hsq_ge : (θ + 1) ^ 2 ≤ (θ ^ 2 - 1) ^ 2 := by
              have hfac : (θ ^ 2 - 1) ^ 2 = (θ + 1) ^ 2 * (1 - θ) ^ 2 := by ring
              rw [hfac]
              have : 1 ≤ (1 - θ) ^ 2 := by nlinarith
              exact le_mul_of_one_le_right (sq_nonneg _) this
            have hm_le : m N θ ≤
                Real.exp (2 * (N : ℝ)) * Real.exp (-((N : ℝ) * (θ + 1) ^ 2)) := by
              dsimp only [m]
              rw [← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have hmul := mul_le_mul_of_nonneg_left hsq_ge hN_pos.le
              dsimp only [h]; linarith
            have hexp_u : (N : ℝ) * (θ + 1) ^ 2 ≤ Real.exp ((N : ℝ) * (θ + 1) ^ 2) :=
              by linarith [Real.add_one_le_exp ((N : ℝ) * (θ + 1) ^ 2)]
            have hθ2_le : (θ + 1) ^ 2 * Real.exp (-((N : ℝ) * (θ + 1) ^ 2)) ≤ 1 / (N : ℝ) := by
              rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
              calc (θ + 1) ^ 2 = (1 / (N : ℝ)) * ((N : ℝ) * (θ + 1) ^ 2) := by
                    field_simp [hN_pos.ne']
                _ ≤ (1 / (N : ℝ)) * Real.exp ((N : ℝ) * (θ + 1) ^ 2) :=
                    mul_le_mul_of_nonneg_left hexp_u (by positivity)
            calc g_μ θ * (fb θ * m N θ) ≤ g_μ θ * (1 * m N θ) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hf_le (Real.exp_pos _).le)
                    (hg_nn θ hθ)
              _ ≤ ((3 / 28 : ℝ) * (θ + 1) ^ 2) *
                    (Real.exp (2 * (N : ℝ)) * Real.exp (-((N : ℝ) * (θ + 1) ^ 2))) := by
                  rw [one_mul]
                  exact mul_le_mul_of_nonneg_left hm_le (by dsimp only [g_μ]; positivity)
              _ = (3 / 28 : ℝ) * Real.exp (2 * (N : ℝ)) *
                    ((θ + 1) ^ 2 * Real.exp (-((N : ℝ) * (θ + 1) ^ 2))) := by ring
              _ ≤ (3 / 28 : ℝ) * Real.exp (2 * (N : ℝ)) * (1 / (N : ℝ)) :=
                  mul_le_mul_of_nonneg_left hθ2_le (by positivity)
              _ = (3 / 28 : ℝ) * Real.exp (2 * (N : ℝ)) / (N : ℝ) := by ring
          · have hf0 : fb θ = 0 := by
              have hle0 : -θ ≤ 0 := by linarith
              simp [fb, fFun, max_eq_right hle0]
            rw [hf0, zero_mul, mul_zero]; positivity
        have h2 : ∫ θ in Icc (-2 : ℝ) 2, (3 / 28 : ℝ) * Real.exp (2 * (N : ℝ)) / (N : ℝ) =
            (3 / 7 : ℝ) * Real.exp (2 * (N : ℝ)) / (N : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by norm_num)]
          ring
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
          ≤ ((3 / 7 : ℝ) * Real.exp (2 * (N : ℝ)) / (N : ℝ)) /
              ((1 / (2 * Real.sqrt (N : ℝ))) * ((3 / 28 : ℝ) * Real.exp (2 * (N : ℝ) - 1))) :=
            div_le_div₀ (by positivity) hnum_le
              (mul_pos (div_pos zero_lt_one (mul_pos two_pos hsqrt_pos))
                (mul_pos (by norm_num) (Real.exp_pos _))) hden_ge
        _ = 8 * Real.exp 1 / Real.sqrt (N : ℝ) := by
            have hs_ne : Real.sqrt (N : ℝ) ≠ 0 := hsqrt_pos.ne'
            have hexp_sub : Real.exp (2 * (N : ℝ) - 1) = Real.exp (2 * (N : ℝ)) / Real.exp 1 :=
              Real.exp_sub (2 * (N : ℝ)) 1
            rw [hexp_sub]
            field_simp [hN_pos.ne', hs_ne, (Real.exp_pos (2 * (N : ℝ))).ne',
              (Real.exp_pos 1).ne']
            rw [show (7 : ℝ) * (N : ℝ) * 8 = 2 * 28 * (Real.sqrt (N : ℝ)) ^ 2 by
              rw [Real.sq_sqrt hN_pos.le]; ring]
            ring
    have hsqrt_atTop : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨Nat.ceil (max b 0 ^ 2), fun N hN ↦
        (le_max_left b 0).trans <| (Real.sqrt_sq (le_max_right b 0)).symm.trans_le <|
          Real.sqrt_le_sqrt <| (Nat.le_ceil _).trans (by exact_mod_cast hN)⟩
    have htend_zero : Tendsto (fun N : ℕ ↦ 8 * Real.exp 1 / Real.sqrt (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_atTop
    have hw0_le : w 0 ≤ 0 := le_of_tendsto_of_tendsto (hlim_eq ▸ htend_f) htend_zero hbound
    linarith
  refine ⟨hIsProb, hg_cont, hg_nn, by dsimp only [g_μ]; norm_num,
    hsupp_eq ▸ ⟨by norm_num, by norm_num⟩, hsupp_eq ▸ ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num,
    hunif, hmax, by dsimp only [h]; norm_num, by dsimp only [h]; norm_num,
    by dsimp only [h']; norm_num, by dsimp only [h']; norm_num,
    by dsimp only [h'']; norm_num, by dsimp only [h'']; norm_num,
    hh_deriv, hh'_deriv, hnot_dom⟩

end InteriorTwoPoint

end Papers.arxiv_2010_13279
