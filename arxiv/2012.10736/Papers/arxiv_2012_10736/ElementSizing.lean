module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongliang Zhang, Boya Di, Zhu Han, H.
   Vincent Poor, Lingyang Song, "Reconfigurable Intelligent Surface assisted Multi-user
   Communications: How Many Reflective Elements Do We Need?", arXiv:2012.10736 (v1),
   https://arxiv.org/abs/2012.10736. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import PaperLib.Probability.RandomMatrix.ComplexWishartInverse
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2012_10736.SystemModel

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# RIS Element Sizing, Rate-to-Capacity Ratio Lower Bound, and Antenna Trade-Off

Formalizes the zero-forcing (ZF) sum-rate lower bound, inverse complex Wishart diagonal and trace
expectations, closed-form rate-to-capacity ratio lower bound $\hat{\epsilon}$, equal-antenna zero
bound remark, closed-form reflective element sizing equations, antenna-element trade-off
monotonicity, and a concrete multi-user simulation witness for `arXiv:2012.10736v1`.

## Main declarations
- `logb2_one_add_div_convexOn`: Convexity of $t \mapsto \log_2(1 + a/t)$ on $(0, \infty)$ for
  $a \ge 0$.
- `zf_sum_rate_jensen_lower_bound`: Jensen lower bound on the ZF sum-rate $R = \sum_k r_k$.
- `expected_inv_risChannel_diag_wishart`, `expected_inv_risChannel_trace_wishart`: Exact inverse
  complex Wishart expectations $\mathbb{E}[[(\mathbf{G}\mathbf{G}^H)^{-1}]_{k,k}] =
  \mathbb{E}[\mathrm{Tr}((\mathbf{H}^H\mathbf{H})^{-1})] / (K\bar{\beta}^k) =
  (N\Gamma^2\bar{\beta}^k(M - K))^{-1}$ for $K < M$.
- `proposition_rate_ratio_lower_bound`: Lower bound $\epsilon \ge \hat{\epsilon}$ for $K < M$.
- `remark_equal_antennas_users_zero`: Vanishing lower bound $\hat{\epsilon} = 0$ when $M = K$.
- `iff_rateToCapacityRatioLowerBound_ge`, `highSnrMinElements`, `high_snr_element_count_iff`,
  `sufficient_element_count_of_per_user_high_snr`: Product criterion for $\hat{\epsilon} \ge \eta$
  and closed-form high-SNR reflective element threshold.
- `element_threshold_antitone_in_antenna_ratio`: Antitonicity of the required element count with
  respect to the BS-antenna-to-user ratio $\mu = M/K > 1$.
- `exists_nondegenerate_ris_system_witness`: Concrete $M = 10, K = 5, N = 100$ intended-domain
  witness.

## Source correspondence
- Section IV, Eqs. (15)–(16): `zf_sum_rate_jensen_lower_bound`,
  `iff_rateToCapacityRatioLowerBound_ge`.
- Section IV.A (unnumbered Proposition & Remark `\ref{mu}`), Eqs. (17)–(20):
  `logb2_one_add_div_convexOn`, `expected_inv_risChannel_diag_wishart`,
  `expected_inv_risChannel_trace_wishart`, `proposition_rate_ratio_lower_bound`,
  `remark_equal_antennas_users_zero`.
- Section IV.B, Eqs. (21)–(23): `iff_rateToCapacityRatioLowerBound_ge`, `highSnrMinElements`,
  `high_snr_element_count_iff`, `sufficient_element_count_of_per_user_high_snr`.
- Section V & Section VI:
  `element_threshold_antitone_in_antenna_ratio`, `exists_nondegenerate_ris_system_witness`.

## Formalization Notes
- In Section IV.A (Eq. (19)), the text writes
  $\mathbb{E}[\mathrm{Tr}\{(\mathbf{H}\mathbf{H}^H)^{-1}\}]$ with a missing outer $\mathbb{E}$ on
  the left-hand side and transposed product order for $\mathbf{H} \in \mathbb{C}^{M \times K}$
  ($M \ge K$); `expected_inv_risChannel_trace_wishart` states the exact identity with
  $\mathbb{E}[\mathrm{Tr}((\mathbf{H}^H\mathbf{H})^{-1})]$.
- In Section IV.B (Eq. (21)), the numerator and denominator inside each product factor write
  $K + \frac{P}{\sigma^2}\cdots$ rather than $1 + \frac{P}{\sigma^2}\cdots$ from Eq. (17);
  `iff_rateToCapacityRatioLowerBound_ge` formalizes the exact equivalence with constant term $1$.
- In Section IV.A (Eq. (17)) and Section IV.B (Eqs. (22)–(23)), the asymptotic gain limit
  $\beta_\infty^k$ is parameterized via `βinf : Fin K → ℝ` (matching `asymptoticChannelGainLimit`
  in `SystemModel.lean`).
-/

namespace Papers.arxiv_2012_10736

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

public section

private lemma hasDerivAt_log_one_add_div {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    HasDerivAt (fun y : ℝ ↦ Real.log (1 + a / y)) (-a / (t * (t + a))) t := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + a / y) (-a / t ^ 2) t := by
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_id t).inv ht.ne').const_mul a |>.const_add (1 : ℝ)
  have hpos : 0 < 1 + a / t := by positivity
  have h2 := h1.log hpos.ne'
  have hta : t + a ≠ 0 := by linarith
  have heq : (-a / t ^ 2) / (1 + a / t) = -a / (t * (t + a)) := by
    field_simp [ht.ne', hta]
  rwa [heq] at h2

private lemma hasDerivAt_neg_div_mul_add {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    HasDerivAt (fun y : ℝ ↦ -a / (y * (y + a)))
      (a * (2 * t + a) / (t * (t + a)) ^ 2) t := by
  have hmul : HasDerivAt (fun y : ℝ ↦ y * (y + a))
      (1 * (t + a) + t * 1) t :=
    (hasDerivAt_id t).mul ((hasDerivAt_id t).add_const a)
  have hta : t + a ≠ 0 := by linarith
  have hden : t * (t + a) ≠ 0 := mul_ne_zero ht.ne' hta
  have hdiv : HasDerivAt (fun y : ℝ ↦ -a / (y * (y + a)))
      ((-a) * (-(1 * (t + a) + t * 1) / (t * (t + a)) ^ 2)) t := by
    simpa [div_eq_mul_inv] using (hmul.inv hden).const_mul (-a)
  have heq : (-a) * (-(1 * (t + a) + t * 1) / (t * (t + a)) ^ 2) =
      a * (2 * t + a) / (t * (t + a)) ^ 2 := by
    ring
  rwa [heq] at hdiv

private lemma log_one_add_div_convexOn {a : ℝ} (ha : 0 ≤ a) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ Real.log (1 + a / t)) := by
  have hint : interior (Set.Ioi (0 : ℝ)) = Set.Ioi (0 : ℝ) := isOpen_Ioi.interior_eq
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi (0 : ℝ))
    (f' := fun t ↦ -a / (t * (t + a)))
    (f'' := fun t ↦ a * (2 * t + a) / (t * (t + a)) ^ 2) ?_ ?_ ?_ ?_
  · intro t ht
    exact (hasDerivAt_log_one_add_div ha ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [hint] at ht
    exact (hasDerivAt_log_one_add_div ha ht).hasDerivWithinAt
  · intro t ht
    rw [hint] at ht
    exact (hasDerivAt_neg_div_mul_add ha ht).hasDerivWithinAt
  · intro t ht
    rw [hint] at ht
    have ht0 : 0 < t := ht
    positivity

/-- For `0 ≤ a`, the function $t \mapsto \log_2(1 + a/t)$ is convex on $(0, \infty)$. -/
theorem logb2_one_add_div_convexOn {a : ℝ} (ha : 0 ≤ a) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ Real.logb 2 (1 + a / t)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simpa [Real.logb, div_eq_inv_mul] using
    ConvexOn.smul (inv_nonneg.mpr hlog2.le) (log_one_add_div_convexOn ha)

private lemma log_one_add_div_deriv_mono {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hxy : x ≤ y) :
    -a / (x * (x + a)) ≤ -a / (y * (y + a)) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hprod : x * (x + a) ≤ y * (y + a) := by nlinarith
  have hden_pos : 0 < x * (x + a) := by positivity
  have hinv : (y * (y + a))⁻¹ ≤ (x * (x + a))⁻¹ := inv_anti₀ hden_pos hprod
  have hmul := mul_le_mul_of_nonneg_left hinv ha
  linarith [show -a / (x * (x + a)) = -(a * (x * (x + a))⁻¹) by ring,
    show -a / (y * (y + a)) = -(a * (y * (y + a))⁻¹) by ring]

private noncomputable def logOneAddDivExt (a δ t : ℝ) : ℝ :=
  if δ ≤ t then Real.log (1 + a / t)
  else Real.log (1 + a / δ) + (-a / (δ * (δ + a))) * (t - δ)

private lemma hasDerivAt_logOneAddDivExt {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (logOneAddDivExt a δ)
      (if δ ≤ t then -a / (t * (t + a)) else -a / (δ * (δ + a))) t := by
  let g : ℝ → ℝ := fun y ↦ Real.log (1 + a / y)
  let g' : ℝ → ℝ := fun y ↦ -a / (y * (y + a))
  rcases lt_trichotomy δ t with hlt | rfl | hgt
  · have hev : logOneAddDivExt a δ =ᶠ[nhds t] g := by
      filter_upwards [eventually_gt_nhds hlt] with y hy
      simp [logOneAddDivExt, g, hy.le]
    have hif : (if δ ≤ t then g' t else g' δ) = g' t :=
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt.le)
    rw [hif]
    exact (hasDerivAt_log_one_add_div ha (hδ.trans hlt)).congr_of_eventuallyEq hev
  · have hif : (if δ ≤ δ then g' δ else g' δ) = g' δ := ite_eq_left_iff.mpr fun _ ↦ rfl
    rw [hif]
    have hci : HasDerivWithinAt (logOneAddDivExt a δ) (g' δ) (Set.Ici δ) δ := by
      refine (hasDerivAt_log_one_add_div ha hδ).hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
      · have hdy : δ ≤ y := hy
        simp [logOneAddDivExt, hdy]
      · simp [logOneAddDivExt]
    have haff : HasDerivAt (fun y : ℝ ↦ g δ + g' δ * (y - δ)) (g' δ) δ := by
      simpa using ((hasDerivAt_id δ).sub_const δ).const_mul (g' δ) |>.const_add (g δ)
    have hic : HasDerivWithinAt (logOneAddDivExt a δ) (g' δ) (Set.Iic δ) δ := by
      refine haff.hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
      · have hyd : y ≤ δ := hy
        by_cases hdy : δ ≤ y
        · have hy_eq : y = δ := le_antisymm hyd hdy
          subst hy_eq
          simp [logOneAddDivExt, g]
        · simp [logOneAddDivExt, g, g', hdy]
      · simp [logOneAddDivExt, g]
    have hunion := hic.union hci
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion
  · have hev : logOneAddDivExt a δ =ᶠ[nhds t] fun y ↦ g δ + g' δ * (y - δ) := by
      filter_upwards [eventually_lt_nhds hgt] with y hy
      simp [logOneAddDivExt, g, g', not_le.mpr hy]
    have hif : (if δ ≤ t then g' t else g' δ) = g' δ :=
      ite_eq_right_iff.mpr fun h ↦ False.elim ((not_le.mpr hgt) h)
    rw [hif]
    have haff : HasDerivAt (fun y : ℝ ↦ g δ + g' δ * (y - δ)) (g' δ) t := by
      simpa using ((hasDerivAt_id t).sub_const δ).const_mul (g' δ) |>.const_add (g δ)
    exact haff.congr_of_eventuallyEq hev

private lemma convexOn_logOneAddDivExt {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    ConvexOn ℝ Set.univ (logOneAddDivExt a δ) := by
  have hdiff : Differentiable ℝ (logOneAddDivExt a δ) :=
    fun t ↦ (hasDerivAt_logOneAddDivExt ha hδ t).differentiableAt
  have hderiv : deriv (logOneAddDivExt a δ) =
      fun t ↦ if δ ≤ t then -a / (t * (t + a)) else -a / (δ * (δ + a)) :=
    funext fun t ↦ (hasDerivAt_logOneAddDivExt ha hδ t).deriv
  refine Monotone.convexOn_univ_of_deriv hdiff fun x y hxy ↦ ?_
  rw [hderiv]
  dsimp only
  split_ifs with hx hy hy
  · exact log_one_add_div_deriv_mono ha (lt_of_lt_of_le hδ hx) hxy
  · exact False.elim (hy (hx.trans hxy))
  · exact log_one_add_div_deriv_mono ha hδ hy
  · exact le_rfl

private lemma logOneAddDivExt_le {a δ t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    logOneAddDivExt a δ t ≤ Real.log (1 + a / t) := by
  by_cases hdt : δ ≤ t
  · simp [logOneAddDivExt, hdt]
  · push Not at hdt
    simp only [logOneAddDivExt, not_le.mpr hdt, ↓reduceIte]
    let g : ℝ → ℝ := fun y ↦ Real.log (1 + a / y)
    have hdiff : ∀ y ∈ Set.Ioo t δ, HasDerivAt g (-a / (y * (y + a))) y :=
      fun y hy ↦ hasDerivAt_log_one_add_div ha (ht.trans hy.1)
    have hcont : ContinuousOn g (Set.Icc t δ) := fun y hy ↦
      (hasDerivAt_log_one_add_div ha (ht.trans_le hy.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun y ↦ -a / (y * (y + a)))
      hdt hcont hdiff
    have hc_deriv : -a / (c * (c + a)) ≤ -a / (δ * (δ + a)) :=
      log_one_add_div_deriv_mono ha (ht.trans hc.1) hc.2.le
    have hsub_pos : 0 < δ - t := sub_pos.mpr hdt
    have hmul : (g δ - g t) / (δ - t) ≤ -a / (δ * (δ + a)) := hslope ▸ hc_deriv
    rw [div_le_iff₀ hsub_pos] at hmul
    change g δ + (-a / (δ * (δ + a))) * (t - δ) ≤ g t
    linarith

private lemma integral_logb2_one_add_div_ge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 ≤ a)
    {f : Ω → ℝ} (hf_pos : ∀ᵐ ω ∂μ, 0 < f ω) (hf_int : Integrable f μ)
    (hg_int : Integrable (fun ω ↦ Real.logb 2 (1 + a / f ω)) μ) :
    Real.logb 2 (1 + a / ∫ ω, f ω ∂μ) ≤ ∫ ω, Real.logb 2 (1 + a / f ω) ∂μ := by
  have hint_pos : 0 < ∫ ω, f ω ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae (hf_pos.mono fun _ h ↦ h.le) hf_int).mpr
      (by
        have hsupp : Function.support f =ᵐ[μ] (Set.univ : Set Ω) := by
          filter_upwards [hf_pos] with ω hω
          simp [Function.mem_support, hω.ne']
        rw [measure_congr hsupp, measure_univ]
        exact zero_lt_one)
  let δ : ℝ := (∫ ω, f ω ∂μ) / 2
  have hδ : 0 < δ := half_pos hint_pos
  have hconv := convexOn_logOneAddDivExt ha hδ
  have hconv_cont : Continuous (logOneAddDivExt a δ) :=
    Differentiable.continuous fun t ↦ (hasDerivAt_logOneAddDivExt ha hδ t).differentiableAt
  have hext_int : Integrable (fun ω ↦ logOneAddDivExt a δ (f ω)) μ := by
    let C₀ : ℝ := |Real.log (1 + a / δ)|
    let C₁ : ℝ := |-a / (δ * (δ + a))|
    have hdom : Integrable (fun ω ↦ C₀ + C₁ * (‖f ω‖ + δ)) μ :=
      (integrable_const C₀).add ((hf_int.norm.add (integrable_const δ)).const_mul C₁)
    refine hdom.mono' (hconv_cont.comp_aestronglyMeasurable hf_int.aestronglyMeasurable) ?_
    filter_upwards [hf_pos] with ω hω
    rw [Real.norm_eq_abs]
    by_cases hdt : δ ≤ f ω
    · have hnonneg : 0 ≤ Real.log (1 + a / f ω) :=
        Real.log_nonneg (by have : 0 ≤ a / f ω := div_nonneg ha hω.le; linarith)
      have hle : Real.log (1 + a / f ω) ≤ Real.log (1 + a / δ) := by
        apply Real.log_le_log (by positivity)
        have : a / f ω ≤ a / δ := div_le_div_of_nonneg_left ha hδ hdt
        linarith
      simp only [logOneAddDivExt, hdt, ↓reduceIte, abs_of_nonneg hnonneg]
      have hC₁ : 0 ≤ C₁ * (‖f ω‖ + δ) := by positivity
      linarith [le_abs_self (Real.log (1 + a / δ))]
    · simp only [logOneAddDivExt, hdt, ↓reduceIte]
      have habs_sub : |f ω - δ| ≤ ‖f ω‖ + δ := by
        calc |f ω - δ| ≤ |f ω| + |δ| := abs_sub _ _
          _ = ‖f ω‖ + δ := by rw [Real.norm_eq_abs, abs_of_pos hδ]
      calc |Real.log (1 + a / δ) + (-a / (δ * (δ + a))) * (f ω - δ)|
          ≤ C₀ + C₁ * |f ω - δ| := by
            simpa [C₀, C₁, abs_mul] using
              abs_add_le (Real.log (1 + a / δ)) ((-a / (δ * (δ + a))) * (f ω - δ))
        _ ≤ C₀ + C₁ * (‖f ω‖ + δ) := by gcongr
  have hjensen := ConvexOn.map_integral_le hconv hconv_cont.continuousOn
    isClosed_univ (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hf_int hext_int
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_int : Integrable (fun ω ↦ Real.log (1 + a / f ω)) μ := by
    have hfun : (fun ω ↦ Real.log (1 + a / f ω)) =
        fun ω ↦ Real.log 2 * Real.logb 2 (1 + a / f ω) := by
      funext ω
      simp only [Real.logb]
      rw [mul_div_cancel₀ _ hlog2.ne']
    rw [hfun]
    exact hg_int.const_mul (Real.log 2)
  have hmono : ∫ ω, logOneAddDivExt a δ (f ω) ∂μ ≤ ∫ ω, Real.log (1 + a / f ω) ∂μ := by
    refine integral_mono_ae hext_int hlog_int ?_
    filter_upwards [hf_pos] with ω hω
    exact logOneAddDivExt_le ha hω
  have hδ_le : δ ≤ ∫ ω, f ω ∂μ := half_le_self hint_pos.le
  have hleft : logOneAddDivExt a δ (∫ ω, f ω ∂μ) = Real.log (1 + a / ∫ ω, f ω ∂μ) := by
    simp [logOneAddDivExt, hδ_le]
  rw [hleft] at hjensen
  simp only [Real.logb]
  rw [integral_div, div_le_div_iff_of_pos_right hlog2]
  exact hjensen.trans hmono

/-- **Jensen lower bound on ZF sum-rate (Section IV.A, Eq. (18))**: under a probability measure
$\mu$, whenever $\mathbf{G}\mathbf{G}^H$ is almost surely invertible and the inverse diagonal
entries and per-user rates are integrable,
$$R = \sum_{k} r_k \ge \sum_{k} \log_2\left(1 + \frac{P\Lambda_k}
{K\sigma^2 \mathbb{E}[[(\mathbf{G}\mathbf{G}^H)^{-1}]_{k,k}]}\right).$$ -/
theorem zf_sum_rate_jensen_lower_bound {Ω : Type*} [MeasurableSpace Ω] {K M : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq)
    {Λ : Fin K → ℝ} (hΛ : ∀ k, 0 ≤ Λ k) (G : Ω → Matrix (Fin K) (Fin M) ℂ)
    (hG : ∀ᵐ ω ∂μ, IsUnit (G ω * (G ω)ᴴ).det)
    (hint_inv : ∀ k : Fin K, Integrable (fun ω ↦ ((G ω * (G ω)ᴴ)⁻¹ k k).re) μ)
    (hint_rate : ∀ k : Fin K, Integrable (fun ω ↦
      Real.logb 2 (1 + P * Λ k / ((K : ℝ) * σSq * ((G ω * (G ω)ᴴ)⁻¹ k k).re))) μ) :
    ∑ k : Fin K, Real.logb 2
      (1 + P * Λ k / ((K : ℝ) * σSq * ∫ ω, ((G ω * (G ω)ᴴ)⁻¹ k k).re ∂μ)) ≤
      ∑ k : Fin K, zfUserRate μ P σSq Λ G k := by
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [proposition_zf_user_rate μ P σSq Λ G hG k]
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr k.pos
  let a : ℝ := P * Λ k / ((K : ℝ) * σSq)
  have ha : 0 ≤ a := by
    have hΛk := hΛ k
    positivity
  have hf_pos : ∀ᵐ ω ∂μ, 0 < ((G ω * (G ω)ᴴ)⁻¹ k k).re := by
    filter_upwards [hG] with ω hω
    obtain ⟨_, hre, hpos⟩ := zfColumnNormSq_eq_inv_diag hω k
    rwa [← hre]
  have hrew : ∀ t : ℝ,
      1 + P * Λ k / ((K : ℝ) * σSq * t) = 1 + a / t := fun t ↦ by
    dsimp [a]
    ring
  simp_rw [hrew]
  exact integral_logb2_one_add_div_ge μ ha hf_pos (hint_inv k) (by simpa [hrew] using hint_rate k)

private lemma risChannelMatrix_scaled_mul_conjTranspose {K M N : ℕ} {Γ : ℝ}
    (βbar : Fin K → ℝ) (Z : Matrix (Fin M) (Fin K) ℂ) :
    let H : Matrix (Fin M) (Fin K) ℂ := ((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • Z
    risChannelMatrix βbar H * (risChannelMatrix βbar H)ᴴ =
      (((N : ℝ) * Γ ^ 2 : ℝ) : ℂ) •
        (Matrix.diagonal (fun k ↦ ((Real.sqrt (βbar k) : ℝ) : ℂ)) *
          (Zᴴ * Z).transpose *
          Matrix.diagonal (fun k ↦ ((Real.sqrt (βbar k) : ℝ) : ℂ))) := by
  intro H
  rw [risChannelMatrix_mul_conjTranspose]
  have hHH : Hᴴ * H = (((N : ℝ) * Γ ^ 2 : ℝ) : ℂ) • (Zᴴ * Z) := by
    have hsq : ((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) =
        (((N : ℝ) * Γ ^ 2 : ℝ) : ℂ) := by
      have hreal : (Γ * Real.sqrt (N : ℝ)) * (Γ * Real.sqrt (N : ℝ)) = (N : ℝ) * Γ ^ 2 := by
        calc (Γ * Real.sqrt (N : ℝ)) * (Γ * Real.sqrt (N : ℝ))
            = Γ ^ 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
          _ = Γ ^ 2 * (N : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
          _ = (N : ℝ) * Γ ^ 2 := by ring
      exact_mod_cast hreal
    simp only [H, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  rw [hHH, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]

private lemma isUnit_det_risChannelMatrix_of_isUnit {K M N : ℕ} (hN : 1 ≤ N)
    {Γ : ℝ} (hΓ : 0 < Γ) {βbar : Fin K → ℝ} (hβ : ∀ k, 0 < βbar k)
    {Z : Matrix (Fin M) (Fin K) ℂ} (hZ : IsUnit (Zᴴ * Z).det) :
    IsUnit (risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • Z) *
      (risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • Z))ᴴ).det := by
  rw [risChannelMatrix_scaled_mul_conjTranspose, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα : IsUnit (((N : ℝ) * Γ ^ 2 : ℝ) : ℂ) :=
    Ne.isUnit (Complex.ofReal_ne_zero.mpr (by positivity))
  have hD : IsUnit (∏ k : Fin K, ((Real.sqrt (βbar k) : ℝ) : ℂ)) := by
    refine Finset.prod_induction _ (fun x : ℂ ↦ IsUnit x) (fun _ _ ha hb ↦ ha.mul hb)
      isUnit_one fun k _ ↦ ?_
    exact Ne.isUnit (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hβ k)).ne')
  rw [Fintype.card_fin]
  exact ((hα.pow K).mul ((hD.mul hZ).mul hD))

private lemma inv_risChannelMatrix_diag_of_isUnit {K M N : ℕ} (hN : 1 ≤ N)
    {Γ : ℝ} (hΓ : 0 < Γ) {βbar : Fin K → ℝ} (hβ : ∀ k, 0 < βbar k)
    {Z : Matrix (Fin M) (Fin K) ℂ} (hZ : IsUnit (Zᴴ * Z).det) (k : Fin K) :
    ((risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • Z) *
      (risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • Z))ᴴ)⁻¹ k k).re =
      ((N : ℝ) * Γ ^ 2 * βbar k)⁻¹ * ((Zᴴ * Z)⁻¹ k k).re := by
  let α : ℂ := (((N : ℝ) * Γ ^ 2 : ℝ) : ℂ)
  let D : Matrix (Fin K) (Fin K) ℂ :=
    Matrix.diagonal (fun i ↦ ((Real.sqrt (βbar i) : ℝ) : ℂ))
  let Dinv : Matrix (Fin K) (Fin K) ℂ :=
    Matrix.diagonal (fun i ↦ ((Real.sqrt (βbar i) : ℝ) : ℂ)⁻¹)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα : α ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    have hi : ((Real.sqrt (βbar i) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hβ i)).ne'
    exact mul_inv_cancel₀ hi
  have hGGinv : (risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • Z) *
      (risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • Z))ᴴ)⁻¹ =
      α⁻¹ • (Dinv * ((Zᴴ * Z)⁻¹).transpose * Dinv) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [risChannelMatrix_scaled_mul_conjTranspose]
    change (α • (D * (Zᴴ * Z).transpose * D)) *
      (α⁻¹ • (Dinv * ((Zᴴ * Z)⁻¹).transpose * Dinv)) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα, one_smul]
    calc (D * (Zᴴ * Z).transpose * D) * (Dinv * ((Zᴴ * Z)⁻¹).transpose * Dinv)
        = D * ((Zᴴ * Z).transpose * ((D * Dinv) * (((Zᴴ * Z)⁻¹).transpose * Dinv))) := by
            simp only [Matrix.mul_assoc]
      _ = D * (((Zᴴ * Z).transpose * ((Zᴴ * Z)⁻¹).transpose) * Dinv) := by
            rw [hDDinv, Matrix.one_mul, Matrix.mul_assoc]
      _ = D * Dinv := by
            rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul (Zᴴ * Z) hZ,
              Matrix.transpose_one, Matrix.one_mul]
      _ = 1 := hDDinv
  rw [hGGinv, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.transpose_apply, smul_eq_mul]
  have hb : ((Real.sqrt (βbar k) : ℝ) : ℂ) * ((Real.sqrt (βbar k) : ℝ) : ℂ) =
      ((βbar k : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (hβ k).le
  have hk : ((Real.sqrt (βbar k) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (βbar k) : ℝ) : ℂ)⁻¹ =
      ((βbar k : ℝ) : ℂ)⁻¹ := by
    rw [← mul_inv, hb]
  have hcoeff : α⁻¹ * (((Real.sqrt (βbar k) : ℝ) : ℂ)⁻¹ *
      (((Zᴴ * Z)⁻¹ k k) * ((Real.sqrt (βbar k) : ℝ) : ℂ)⁻¹)) =
      ((((N : ℝ) * Γ ^ 2 * βbar k)⁻¹ : ℝ) : ℂ) * ((Zᴴ * Z)⁻¹ k k) := by
    have hreal_coeff : α⁻¹ * ((βbar k : ℝ) : ℂ)⁻¹ =
        ((((N : ℝ) * Γ ^ 2 * βbar k)⁻¹ : ℝ) : ℂ) := by
      dsimp [α]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv]
    calc α⁻¹ * (((Real.sqrt (βbar k) : ℝ) : ℂ)⁻¹ *
            (((Zᴴ * Z)⁻¹ k k) * ((Real.sqrt (βbar k) : ℝ) : ℂ)⁻¹))
        = α⁻¹ * (((Real.sqrt (βbar k) : ℝ) : ℂ)⁻¹ *
            (((Real.sqrt (βbar k) : ℝ) : ℂ)⁻¹ * ((Zᴴ * Z)⁻¹ k k))) := by
              rw [mul_comm ((Zᴴ * Z)⁻¹ k k)]
      _ = (α⁻¹ * (((Real.sqrt (βbar k) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (βbar k) : ℝ) : ℂ)⁻¹)) *
            ((Zᴴ * Z)⁻¹ k k) := by rw [← mul_assoc ((Real.sqrt (βbar k) : ℝ) : ℂ)⁻¹, ← mul_assoc]
      _ = (α⁻¹ * ((βbar k : ℝ) : ℂ)⁻¹) * ((Zᴴ * Z)⁻¹ k k) := by rw [hk]
      _ = ((((N : ℝ) * Γ ^ 2 * βbar k)⁻¹ : ℝ) : ℂ) * ((Zᴴ * Z)⁻¹ k k) := by rw [hreal_coeff]
  rw [← mul_assoc ((Real.sqrt (βbar k) : ℝ) : ℂ)⁻¹] at hcoeff
  rw [hcoeff, Complex.re_ofReal_mul]

/-- Almost surely under `stdComplexGaussianMatrix M K` with `K ≤ M`, `1 ≤ N`, `0 < Γ`, and
`∀ k, 0 < βbar k`, the effective channel Gram matrix $\mathbf{G}\mathbf{G}^H$ is invertible. -/
theorem ae_isUnit_det_risChannelMatrix {K M N : ℕ} (hKM : K ≤ M) (hN : 1 ≤ N)
    {Γ : ℝ} (hΓ : 0 < Γ) {βbar : Fin K → ℝ} (hβ : ∀ k, 0 < βbar k) :
    ∀ᵐ Z ∂stdComplexGaussianMatrix M K,
      IsUnit (risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • Z) *
        (risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • Z))ᴴ).det := by
  filter_upwards [ae_isUnit_det_conjTranspose_mul_stdComplexGaussianMatrix hKM] with Z hZ
  exact isUnit_det_risChannelMatrix_of_isUnit hN hΓ hβ hZ

private noncomputable def matrixDiagReCLM {K : ℕ} (k : Fin K) :
    Matrix (Fin K) (Fin K) ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp
    (LinearMap.toContinuousLinearMap
      { toFun := fun A : Matrix (Fin K) (Fin K) ℂ ↦ A k k
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl })

private lemma matrixDiagReCLM_apply {K : ℕ} (k : Fin K) (A : Matrix (Fin K) (Fin K) ℂ) :
    matrixDiagReCLM k A = (A k k).re := rfl

private lemma measurable_matrix_inv {K : ℕ} :
    Measurable (fun W : Matrix (Fin K) (Fin K) ℂ ↦ W⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

private lemma integrable_inv_conjTranspose_mul_gaussian {M K : ℕ} (hKM : K < M) :
    Integrable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦ (Zᴴ * Z)⁻¹)
      (stdComplexGaussianMatrix M K) :=
  (integrable_map_measure measurable_matrix_inv.aestronglyMeasurable
    (hasLaw_conjTranspose_mul_complexGaussianMatrix M K 0 1).aemeasurable).mp
    (integrable_inv_stdComplexWishartMeasure hKM)

private lemma integrable_inv_wishart_diag_re {M K : ℕ} (hKM : K < M) (k : Fin K) :
    Integrable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦ ((Zᴴ * Z)⁻¹ k k).re)
      (stdComplexGaussianMatrix M K) :=
  (matrixDiagReCLM k).integrable_comp (integrable_inv_conjTranspose_mul_gaussian hKM)

private lemma integral_inv_wishart_diag_re {M K : ℕ} (hKM : K < M) (k : Fin K) :
    ∫ Z : Matrix (Fin M) (Fin K) ℂ, ((Zᴴ * Z)⁻¹ k k).re ∂stdComplexGaussianMatrix M K =
      1 / ((M : ℝ) - (K : ℝ)) := by
  have hlaw := hasLaw_conjTranspose_mul_complexGaussianMatrix M K 0 1
  have hcomm : ∫ Z : Matrix (Fin M) (Fin K) ℂ, matrixDiagReCLM k ((Zᴴ * Z)⁻¹)
      ∂stdComplexGaussianMatrix M K =
      matrixDiagReCLM k (∫ Z : Matrix (Fin M) (Fin K) ℂ, (Zᴴ * Z)⁻¹
        ∂stdComplexGaussianMatrix M K) :=
    (matrixDiagReCLM k).integral_comp_comm (integrable_inv_conjTranspose_mul_gaussian hKM)
  have hmap : ∫ Z : Matrix (Fin M) (Fin K) ℂ, (Zᴴ * Z)⁻¹ ∂stdComplexGaussianMatrix M K =
      ∫ W : Matrix (Fin K) (Fin K) ℂ, W⁻¹ ∂stdComplexWishartMeasure M K :=
    (integral_map hlaw.aemeasurable measurable_matrix_inv.aestronglyMeasurable
      (μ := stdComplexGaussianMatrix M K)).symm
  change ∫ Z, matrixDiagReCLM k ((Zᴴ * Z)⁻¹) ∂stdComplexGaussianMatrix M K = _
  rw [hcomm, hmap, integral_inv_stdComplexWishartMeasure hKM, matrixDiagReCLM_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hcast : ((M : ℂ) - (K : ℂ))⁻¹ = ((((M : ℝ) - (K : ℝ))⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re, one_div]

/-- Integrability of $[(\mathbf{G}\mathbf{G}^H)^{-1}]_{k,k}.\mathrm{re}$ under
`stdComplexGaussianMatrix M K` for `K < M`. -/
theorem integrable_inv_risChannel_diag_wishart {K M N : ℕ} (hKM : K < M) (hN : 1 ≤ N)
    {Γ : ℝ} (hΓ : 0 < Γ) {βbar : Fin K → ℝ} (hβ : ∀ k, 0 < βbar k) (k : Fin K) :
    Integrable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦
      ((risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • Z) *
        (risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • Z))ᴴ)⁻¹ k k).re)
      (stdComplexGaussianMatrix M K) := by
  refine ((integrable_inv_wishart_diag_re hKM k).const_mul
    (((N : ℝ) * Γ ^ 2 * βbar k)⁻¹)).congr ?_
  filter_upwards [ae_isUnit_det_conjTranspose_mul_stdComplexGaussianMatrix hKM.le] with Z hZ
  exact (inv_risChannelMatrix_diag_of_isUnit hN hΓ hβ hZ k).symm

/-- **Expected inverse channel Gram diagonal entry (Section IV.A, Eq. (20))**: for $K < M$,
$N \ge 1$, $\Gamma > 0$, $\bar{\beta}^k > 0$, and $\mathbf{H} = \Gamma\sqrt{N}\,\mathbf{Z}$ with
$\mathbf{Z} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M \otimes \mathbf{I}_K)$,
$$\mathbb{E}\left[[(\mathbf{G}\mathbf{G}^H)^{-1}]_{k,k}\right] =
\frac{1}{N\Gamma^2\bar{\beta}^k(M - K)}.$$ -/
theorem expected_inv_risChannel_diag_wishart {K M N : ℕ} (hKM : K < M) (hN : 1 ≤ N)
    {Γ : ℝ} (hΓ : 0 < Γ) {βbar : Fin K → ℝ} (hβ : ∀ k, 0 < βbar k) (k : Fin K) :
    ∫ Z : Matrix (Fin M) (Fin K) ℂ,
      ((risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • Z) *
        (risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • Z))ᴴ)⁻¹ k k).re
      ∂stdComplexGaussianMatrix M K =
      1 / ((N : ℝ) * Γ ^ 2 * βbar k * ((M : ℝ) - (K : ℝ))) := by
  have hae : (fun Z : Matrix (Fin M) (Fin K) ℂ ↦
      ((risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • Z) *
        (risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • Z))ᴴ)⁻¹ k k).re) =ᵐ[
      stdComplexGaussianMatrix M K]
      fun Z ↦ ((N : ℝ) * Γ ^ 2 * βbar k)⁻¹ * ((Zᴴ * Z)⁻¹ k k).re := by
    filter_upwards [ae_isUnit_det_conjTranspose_mul_stdComplexGaussianMatrix hKM.le] with Z hZ
    exact inv_risChannelMatrix_diag_of_isUnit hN hΓ hβ hZ k
  rw [integral_congr_ae hae, integral_const_mul, integral_inv_wishart_diag_re hKM k, one_div,
    one_div, ← mul_inv]

/-- **Expected inverse channel Gram diagonal via inverse Wishart trace (Section IV.A,
Eqs. (19)–(20))**: relates $\mathbb{E}[[(\mathbf{G}\mathbf{G}^H)^{-1}]_{k,k}]$ to
$\mathbb{E}[\mathrm{Tr}((\mathbf{H}^H\mathbf{H})^{-1})] / (K\bar{\beta}^k) =
(N\Gamma^2\bar{\beta}^k(M - K))^{-1}$. -/
theorem expected_inv_risChannel_trace_wishart {K M N : ℕ} (hKM : K < M) (hN : 1 ≤ N)
    {Γ : ℝ} (hΓ : 0 < Γ) {βbar : Fin K → ℝ} (hβ : ∀ k, 0 < βbar k) (k : Fin K) :
    let H : Matrix (Fin M) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ :=
      fun Z ↦ ((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • Z
    (∫ Z : Matrix (Fin M) (Fin K) ℂ,
      ((risChannelMatrix βbar (H Z) * (risChannelMatrix βbar (H Z))ᴴ)⁻¹ k k).re
      ∂stdComplexGaussianMatrix M K) =
      (∫ Z : Matrix (Fin M) (Fin K) ℂ,
        (Matrix.trace (((H Z)ᴴ * H Z)⁻¹)).re ∂stdComplexGaussianMatrix M K) /
        ((K : ℝ) * βbar k) ∧
    (∫ Z : Matrix (Fin M) (Fin K) ℂ,
      (Matrix.trace (((H Z)ᴴ * H Z)⁻¹)).re ∂stdComplexGaussianMatrix M K) /
      ((K : ℝ) * βbar k) =
      1 / ((N : ℝ) * Γ ^ 2 * βbar k * ((M : ℝ) - (K : ℝ))) := by
  intro H
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℂ := (((N : ℝ) * Γ ^ 2 : ℝ) : ℂ)
  have hα_ne : α ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hae_tr : (fun Z : Matrix (Fin M) (Fin K) ℂ ↦ (Matrix.trace (((H Z)ᴴ * H Z)⁻¹)).re) =ᵐ[
      stdComplexGaussianMatrix M K]
      fun Z ↦ ((N : ℝ) * Γ ^ 2)⁻¹ * ∑ i : Fin K, ((Zᴴ * Z)⁻¹ i i).re := by
    filter_upwards [ae_isUnit_det_conjTranspose_mul_stdComplexGaussianMatrix hKM.le] with Z hZ
    have hHH : (H Z)ᴴ * H Z = α • (Zᴴ * Z) := by
      have hsq : ((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) = α := by
        have hreal : (Γ * Real.sqrt (N : ℝ)) * (Γ * Real.sqrt (N : ℝ)) = (N : ℝ) * Γ ^ 2 := by
          calc (Γ * Real.sqrt (N : ℝ)) * (Γ * Real.sqrt (N : ℝ))
              = Γ ^ 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
            _ = Γ ^ 2 * (N : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
            _ = (N : ℝ) * Γ ^ 2 := by ring
        dsimp [α]
        exact_mod_cast hreal
      simp only [H, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
    have hH_inv : ((H Z)ᴴ * H Z)⁻¹ = α⁻¹ • (Zᴴ * Z)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hHH, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα_ne, one_smul,
        Matrix.mul_nonsing_inv (Zᴴ * Z) hZ]
    rw [hH_inv, Matrix.trace_smul, Matrix.trace, smul_eq_mul, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul, Complex.re_sum]
    rfl
  have htr_int : ∫ Z : Matrix (Fin M) (Fin K) ℂ,
      (Matrix.trace (((H Z)ᴴ * H Z)⁻¹)).re ∂stdComplexGaussianMatrix M K =
      (K : ℝ) / ((N : ℝ) * Γ ^ 2 * ((M : ℝ) - (K : ℝ))) := by
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hMK_ne : (M : ℝ) - (K : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hKM.ne')
    rw [integral_congr_ae hae_tr, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ integrable_inv_wishart_diag_re hKM i]
    simp_rw [integral_inv_wishart_diag_re hKM]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_ne, hΓ.ne', hMK_ne]
  have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr k.pos).ne'
  have hβk_ne : βbar k ≠ 0 := (hβ k).ne'
  have hrhs : (∫ Z : Matrix (Fin M) (Fin K) ℂ,
      (Matrix.trace (((H Z)ᴴ * H Z)⁻¹)).re ∂stdComplexGaussianMatrix M K) /
      ((K : ℝ) * βbar k) =
      1 / ((N : ℝ) * Γ ^ 2 * βbar k * ((M : ℝ) - (K : ℝ))) := by
    rw [htr_int]
    field_simp [hK_ne, hβk_ne]
  exact ⟨(expected_inv_risChannel_diag_wishart hKM hN hΓ hβ k).trans hrhs.symm, hrhs⟩

private lemma integrable_zf_rate_wishart {K M N : ℕ} (hKM : K < M) (hN : 1 ≤ N)
    {P σSq Γ : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) (hΓ : 0 < Γ)
    {Λ : Fin K → ℝ} (hΛ : ∀ k, 0 ≤ Λ k) {βbar : Fin K → ℝ} (hβ : ∀ k, 0 < βbar k)
    (k : Fin K) :
    Integrable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦
      let G := risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • Z)
      Real.logb 2 (1 + P * Λ k / ((K : ℝ) * σSq * ((G * Gᴴ)⁻¹ k k).re)))
      (stdComplexGaussianMatrix M K) := by
  let G : Matrix (Fin M) (Fin K) ℂ → Matrix (Fin K) (Fin M) ℂ :=
    fun Z ↦ risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • Z)
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr k.pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := (P * Λ k * (N : ℝ) * Γ ^ 2 * βbar k) / ((K : ℝ) * σSq * Real.log 2)
  have hC : 0 ≤ C := by
    have hΛk := hΛ k
    have hβk := (hβ k).le
    positivity
  have hlaw := hasLaw_conjTranspose_mul_complexGaussianMatrix M K 0 1
  have hint_W := integrable_id_complexCentralWishartMeasure (Fin M) (1 : Matrix (Fin K) (Fin K) ℂ)
  have hint_ZZ : Integrable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦ Zᴴ * Z)
      (stdComplexGaussianMatrix M K) :=
    (integrable_map_measure (by fun_prop :
      Measurable fun W : Matrix (Fin K) (Fin K) ℂ ↦ W).aestronglyMeasurable
      hlaw.aemeasurable).mp hint_W
  have hint_diag : Integrable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦ ((Zᴴ * Z) k k).re)
      (stdComplexGaussianMatrix M K) :=
    (matrixDiagReCLM k).integrable_comp hint_ZZ
  have hmeas_G : Measurable G :=
    Measurable.of_eval_matrix _ fun i m ↦ by
      simp only [G, risChannelMatrix_apply, Matrix.smul_apply, smul_eq_mul]
      exact measurable_const.mul (measurable_const.mul Matrix.measurable_apply)
  have hmeas_inv : Measurable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦ ((G Z * (G Z)ᴴ)⁻¹ k k).re) := by
    have hGG : Measurable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦ G Z * (G Z)ᴴ) :=
      Measurable.of_eval_matrix _ fun i j ↦ by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
        exact ((Matrix.measurable_apply (i := i) (j := m)).comp hmeas_G).mul
          (continuous_star.measurable.comp
            ((Matrix.measurable_apply (i := j) (j := m)).comp hmeas_G))
    exact Complex.continuous_re.measurable.comp
      (Matrix.measurable_apply.comp (measurable_matrix_inv.comp hGG))
  have hmeas_rate : Measurable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦
      Real.logb 2 (1 + P * Λ k / ((K : ℝ) * σSq * ((G Z * (G Z)ᴴ)⁻¹ k k).re))) :=
    (Real.measurable_log.comp (measurable_const.add
      (measurable_const.div (measurable_const.mul hmeas_inv)))).div_const _
  refine (hint_diag.const_mul C).mono' hmeas_rate.aestronglyMeasurable ?_
  filter_upwards [ae_isUnit_det_risChannelMatrix hKM.le hN hΓ hβ] with Z hGZ
  obtain ⟨_, hre_inv, hpos_inv⟩ := zfColumnNormSq_eq_inv_diag hGZ k
  have hinv_pos : 0 < ((G Z * (G Z)ᴴ)⁻¹ k k).re := by rwa [← hre_inv]
  have hcs_1 : (1 : ℝ) ≤ ((G Z * (G Z)ᴴ) k k).re * ((G Z * (G Z)ᴴ)⁻¹ k k).re := by
    have hdot1 : ∑ m : Fin M, G Z k m * zfPrecoderUnnorm (G Z) m k = 1 := by
      have h := congrFun (congrFun (zfPrecoderUnnorm_mul_left hGZ) k) k
      simpa only [Matrix.mul_apply, Matrix.one_apply_eq] using h
    have hnorm1 : (1 : ℝ) ≤ (∑ m : Fin M, ‖G Z k m‖ * ‖zfPrecoderUnnorm (G Z) m k‖) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ∑ m : Fin M, ‖G Z k m‖ * ‖zfPrecoderUnnorm (G Z) m k‖ := by
        calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
          _ = ‖∑ m : Fin M, G Z k m * zfPrecoderUnnorm (G Z) m k‖ := by rw [hdot1]
          _ ≤ ∑ m : Fin M, ‖G Z k m * zfPrecoderUnnorm (G Z) m k‖ := norm_sum_le _ _
          _ = ∑ m : Fin M, ‖G Z k m‖ * ‖zfPrecoderUnnorm (G Z) m k‖ := by simp
      nlinarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
      (fun m ↦ ‖G Z k m‖) (fun m ↦ ‖zfPrecoderUnnorm (G Z) m k‖)
    have hGG_kk : ((G Z * (G Z)ᴴ) k k).re = ∑ m : Fin M, ‖G Z k m‖ ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hcol : ∑ m : Fin M, ‖zfPrecoderUnnorm (G Z) m k‖ ^ 2 = ((G Z * (G Z)ᴴ)⁻¹ k k).re := by
      rw [← zfColumnNormSq_def]
      exact hre_inv
    rw [← hGG_kk, hcol] at hcs
    exact hnorm1.trans hcs
  have hinv_ge : (1 : ℝ) / ((G Z * (G Z)ᴴ)⁻¹ k k).re ≤ ((G Z * (G Z)ᴴ) k k).re := by
    rw [div_le_iff₀ hinv_pos]
    exact hcs_1
  have hGG_diag : ((G Z * (G Z)ᴴ) k k).re =
      (N : ℝ) * Γ ^ 2 * βbar k * ((Zᴴ * Z) k k).re := by
    rw [risChannelMatrix_scaled_mul_conjTranspose, Matrix.smul_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.transpose_apply, smul_eq_mul]
    have hb : ((Real.sqrt (βbar k) : ℝ) : ℂ) * ((Real.sqrt (βbar k) : ℝ) : ℂ) =
        ((βbar k : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hβ k).le
    have hsq : ((Real.sqrt (βbar k) : ℝ) : ℂ) *
        (((Zᴴ * Z) k k) * ((Real.sqrt (βbar k) : ℝ) : ℂ)) =
        ((βbar k : ℝ) : ℂ) * ((Zᴴ * Z) k k) := by
      calc ((Real.sqrt (βbar k) : ℝ) : ℂ) * (((Zᴴ * Z) k k) * ((Real.sqrt (βbar k) : ℝ) : ℂ))
          = (((Real.sqrt (βbar k) : ℝ) : ℂ) * ((Real.sqrt (βbar k) : ℝ) : ℂ)) * ((Zᴴ * Z) k k) :=
            by ring
        _ = ((βbar k : ℝ) : ℂ) * ((Zᴴ * Z) k k) := by rw [hb]
    rw [mul_assoc, hsq, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  have hterm_nonneg :
      0 ≤ P * Λ k / ((K : ℝ) * σSq * ((G Z * (G Z)ᴴ)⁻¹ k k).re) := by
    have hΛk := hΛ k
    positivity
  have hlog_nonneg : 0 ≤ Real.logb 2
      (1 + P * Λ k / ((K : ℝ) * σSq * ((G Z * (G Z)ᴴ)⁻¹ k k).re)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg hlog_nonneg]
  simp only [Real.logb]
  rw [div_le_iff₀ hlog2]
  have hlog_le : Real.log (1 + P * Λ k / ((K : ℝ) * σSq * ((G Z * (G Z)ᴴ)⁻¹ k k).re)) ≤
      P * Λ k / ((K : ℝ) * σSq * ((G Z * (G Z)ᴴ)⁻¹ k k).re) :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by ring_nf; exact le_rfl)
  refine hlog_le.trans ?_
  have hdiv_eq : P * Λ k / ((K : ℝ) * σSq * ((G Z * (G Z)ᴴ)⁻¹ k k).re) =
      (P * Λ k / ((K : ℝ) * σSq)) * (1 / ((G Z * (G Z)ᴴ)⁻¹ k k).re) := by ring
  rw [hdiv_eq]
  have hcoef_nonneg : 0 ≤ P * Λ k / ((K : ℝ) * σSq) := by
    have hΛk := hΛ k
    positivity
  calc (P * Λ k / ((K : ℝ) * σSq)) * (1 / ((G Z * (G Z)ᴴ)⁻¹ k k).re)
      ≤ (P * Λ k / ((K : ℝ) * σSq)) * ((G Z * (G Z)ᴴ) k k).re :=
        mul_le_mul_of_nonneg_left hinv_ge hcoef_nonneg
    _ = C * ((Zᴴ * Z) k k).re * Real.log 2 := by
        rw [hGG_diag]
        dsimp [C]
        field_simp [hlog2.ne']

/-- **Lower bound on rate-to-capacity ratio (Section IV.A unnumbered Proposition, Eq. (17))**:
when $K < M$, $N \ge 1$, $\Gamma > 0$, $\bar{\beta}^k > 0$, $\beta_\infty^k \ge 0$, $P \ge 0$,
$\sigma^2 > 0$, $\Lambda_k \ge 0$, and $\mathbf{G}(\mathbf{Z}) = \mathbf{B}^{1/2}(\Gamma\sqrt{N}
\mathbf{Z})^T$ with $\mathbf{Z} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M \otimes \mathbf{I}_K)$,
$$\epsilon = \frac{R}{\tilde{C}} \ge \hat{\epsilon} =
\frac{\sum_k \log_2(1 + \frac{P}{\sigma^2}\Lambda_k\Gamma^2\bar{\beta}^k N(\mu - 1))}
{\sum_k \log_2(1 + \frac{P}{\sigma^2}\Lambda_k\Gamma^2\mu\beta_\infty^k)},
\quad \mu = \frac{M}{K}.$$ -/
theorem proposition_rate_ratio_lower_bound {K M N : ℕ} (hKM : K < M) (hN : 1 ≤ N)
    {P σSq Γ : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) (hΓ : 0 < Γ)
    {Λ βbar βinf : Fin K → ℝ} (hΛ : ∀ k, 0 ≤ Λ k) (hβbar : ∀ k, 0 < βbar k)
    (hβinf : ∀ k, 0 ≤ βinf k) :
    let G : Matrix (Fin M) (Fin K) ℂ → Matrix (Fin K) (Fin M) ℂ :=
      fun Z ↦ risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • Z)
    rateToCapacityRatioLowerBound P σSq Γ N Λ βbar βinf ((M : ℝ) / (K : ℝ)) ≤
      rateToCapacityRatio
        (∑ k : Fin K, zfUserRate (stdComplexGaussianMatrix M K) P σSq Λ G k)
        (asymptoticCapacityLimit P σSq Γ M Λ βinf) := by
  intro G
  have hjensen := zf_sum_rate_jensen_lower_bound (stdComplexGaussianMatrix M K) hP hσ hΛ G
    (ae_isUnit_det_risChannelMatrix hKM.le hN hΓ hβbar)
    (fun k ↦ integrable_inv_risChannel_diag_wishart hKM hN hΓ hβbar k)
    (fun k ↦ integrable_zf_rate_wishart hKM hN hP hσ hΓ hΛ hβbar k)
  have hnum : ∑ k : Fin K, Real.logb 2
      (1 + (P / σSq) * Λ k * Γ ^ 2 * βbar k * (N : ℝ) * ((M : ℝ) / (K : ℝ) - 1)) =
      ∑ k : Fin K, Real.logb 2
        (1 + P * Λ k / ((K : ℝ) * σSq * ∫ Z, ((G Z * (G Z)ᴴ)⁻¹ k k).re
          ∂stdComplexGaussianMatrix M K)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [expected_inv_risChannel_diag_wishart hKM hN hΓ hβbar k]
    have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr k.pos).ne'
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    have hMK_ne : (M : ℝ) - (K : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hKM.ne')
    congr 1
    field_simp [hK_ne, hσ.ne', hN_ne, hΓ.ne', (hβbar k).ne', hMK_ne]
  have hden : ∑ k : Fin K, Real.logb 2
      (1 + (P / σSq) * Λ k * Γ ^ 2 * ((M : ℝ) / (K : ℝ)) * βinf k) =
      asymptoticCapacityLimit P σSq Γ M Λ βinf := by
    rw [asymptoticCapacityLimit_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr k.pos).ne'
    congr 1
    field_simp [hK_ne, hσ.ne']
  rw [rateToCapacityRatioLowerBound_def, rateToCapacityRatio_def, hnum, hden]
  have hC_nonneg : 0 ≤ asymptoticCapacityLimit P σSq Γ M Λ βinf :=
    asymptoticCapacityLimit_nonneg hP hσ.le M hΛ hβinf
  exact div_le_div_of_nonneg_right hjensen hC_nonneg

/-- **Remark `\ref{mu}`**: when the number of BS antennas equals the number of users ($M = K$,
$K \ge 1$), $\mu = M/K = 1$ and the closed-form lower bound $\hat{\epsilon}$ vanishes. -/
theorem remark_equal_antennas_users_zero {K M : ℕ} (hKM : M = K) (hK : 1 ≤ K)
    (P σSq Γ : ℝ) (N : ℕ) (Λ βbar βinf : Fin K → ℝ) :
    rateToCapacityRatioLowerBound P σSq Γ N Λ βbar βinf ((M : ℝ) / (K : ℝ)) = 0 := by
  subst hKM
  have hK_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  rw [rateToCapacityRatioLowerBound_def, div_self hK_ne]
  simp

/-- **Constraint equivalence for Problem (\ref{transformed}) (Section IV.B, repaired Eq. (21))**:
when the asymptotic capacity denominator is strictly positive and all system parameters are
nonnegative with $\mu \ge 1$, the lower bound condition $\hat{\epsilon} \ge \eta$ holds if and
only if
$$\prod_{k} \frac{1 + \frac{P}{\sigma^2}\Lambda_k\Gamma^2\bar{\beta}^k N(\mu - 1)}
{\left(1 + \frac{P}{\sigma^2}\Lambda_k\Gamma^2\mu\beta_\infty^k\right)^\eta} \ge 1.$$ -/
theorem iff_rateToCapacityRatioLowerBound_ge {K : ℕ}
    {P σSq Γ μ η : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) (hμ : 1 ≤ μ)
    (N : ℕ) {Λ βbar βinf : Fin K → ℝ}
    (hΛ : ∀ k, 0 ≤ Λ k) (hβbar : ∀ k, 0 ≤ βbar k) (hβinf : ∀ k, 0 ≤ βinf k)
    (hden : 0 < ∑ k : Fin K, Real.logb 2 (1 + (P / σSq) * Λ k * Γ ^ 2 * μ * βinf k)) :
    rateToCapacityRatioLowerBound P σSq Γ N Λ βbar βinf μ ≥ η ↔
      1 ≤ ∏ k : Fin K,
        (1 + (P / σSq) * Λ k * Γ ^ 2 * βbar k * (N : ℝ) * (μ - 1)) /
          (1 + (P / σSq) * Λ k * Γ ^ 2 * μ * βinf k) ^ η := by
  let A : Fin K → ℝ := fun k ↦ 1 + (P / σSq) * Λ k * Γ ^ 2 * βbar k * (N : ℝ) * (μ - 1)
  let B : Fin K → ℝ := fun k ↦ 1 + (P / σSq) * Λ k * Γ ^ 2 * μ * βinf k
  have hA_pos : ∀ k : Fin K, 0 < A k := fun k ↦ by
    have h1 : 0 ≤ μ - 1 := sub_nonneg.mpr hμ
    have hΛk := hΛ k
    have hβk := hβbar k
    have hterm : 0 ≤ (P / σSq) * Λ k * Γ ^ 2 * βbar k * (N : ℝ) * (μ - 1) := by positivity
    dsimp [A]
    linarith
  have hB_pos : ∀ k : Fin K, 0 < B k := fun k ↦ by
    have hμ0 : 0 ≤ μ := by linarith
    have hΛk := hΛ k
    have hβk := hβinf k
    have hterm : 0 ≤ (P / σSq) * Λ k * Γ ^ 2 * μ * βinf k := by positivity
    dsimp [B]
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprodA_pos : 0 < ∏ k : Fin K, A k := Finset.prod_pos fun k _ ↦ hA_pos k
  have hprodB_pos : 0 < ∏ k : Fin K, (B k) ^ η :=
    Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hB_pos k) η
  calc rateToCapacityRatioLowerBound P σSq Γ N Λ βbar βinf μ ≥ η
      ↔ η * ∑ k : Fin K, Real.logb (2 : ℝ) (B k) ≤ ∑ k : Fin K, Real.logb (2 : ℝ) (A k) := by
        rw [ge_iff_le, rateToCapacityRatioLowerBound_def]
        exact le_div_iff₀ hden
    _ ↔ (η * ∑ k : Fin K, Real.log (B k)) / Real.log 2 ≤
          (∑ k : Fin K, Real.log (A k)) / Real.log 2 := by
        simp only [Real.logb]
        rw [← Finset.sum_div, ← Finset.sum_div, mul_div_assoc]
    _ ↔ η * ∑ k : Fin K, Real.log (B k) ≤ ∑ k : Fin K, Real.log (A k) :=
        div_le_div_iff_of_pos_right hlog2
    _ ↔ ∑ k : Fin K, Real.log ((B k) ^ η) ≤ ∑ k : Fin K, Real.log (A k) := by
        rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ (Real.log_rpow (hB_pos k) η).symm]
    _ ↔ Real.log (∏ k : Fin K, (B k) ^ η) ≤ Real.log (∏ k : Fin K, A k) := by
        rw [← Real.log_prod fun k _ ↦ (Real.rpow_pos_of_pos (hB_pos k) η).ne',
          ← Real.log_prod fun k _ ↦ (hA_pos k).ne']
    _ ↔ ∏ k : Fin K, (B k) ^ η ≤ ∏ k : Fin K, A k :=
        Real.log_le_log_iff hprodB_pos hprodA_pos
    _ ↔ 1 ≤ (∏ k : Fin K, A k) / (∏ k : Fin K, (B k) ^ η) :=
        (one_le_div hprodB_pos).symm
    _ ↔ 1 ≤ ∏ k : Fin K, A k / (B k) ^ η := by
        rw [Finset.prod_div_distrib]

/-- Closed-form high-SNR minimum number of RIS reflective elements
$$\left(\prod_{k} \frac{\left(\frac{P}{\sigma^2}\Lambda_k\Gamma^2\mu\beta_\infty^k\right)^\eta}
{\frac{P}{\sigma^2}\Lambda_k\Gamma^2\bar{\beta}^k(\mu - 1)}\right)^{1/K}$$
from Section IV.B, Eq. (23). -/
noncomputable def highSnrMinElements {K : ℕ} (P σSq Γ : ℝ)
    (Λ βbar βinf : Fin K → ℝ) (μ η : ℝ) : ℝ :=
  (∏ k : Fin K,
    ((P / σSq) * Λ k * Γ ^ 2 * μ * βinf k) ^ η /
      ((P / σSq) * Λ k * Γ ^ 2 * βbar k * (μ - 1))) ^ ((1 : ℝ) / (K : ℝ))

/-- Definitional unfolding of `highSnrMinElements`. -/
theorem highSnrMinElements_def {K : ℕ} (P σSq Γ : ℝ)
    (Λ βbar βinf : Fin K → ℝ) (μ η : ℝ) :
    highSnrMinElements P σSq Γ Λ βbar βinf μ η =
      (∏ k : Fin K,
        ((P / σSq) * Λ k * Γ ^ 2 * μ * βinf k) ^ η /
          ((P / σSq) * Λ k * Γ ^ 2 * βbar k * (μ - 1))) ^ ((1 : ℝ) / (K : ℝ)) := by
  rw [highSnrMinElements]

/-- `highSnrMinElements` is strictly positive for positive system parameters and `1 < μ`. -/
theorem highSnrMinElements_pos {K : ℕ} {P σSq Γ μ : ℝ} (hP : 0 < P) (hσ : 0 < σSq)
    (hΓ : 0 < Γ) (hμ : 1 < μ) {Λ βbar βinf : Fin K → ℝ}
    (hΛ : ∀ k, 0 < Λ k) (hβbar : ∀ k, 0 < βbar k) (hβinf : ∀ k, 0 < βinf k) (η : ℝ) :
    0 < highSnrMinElements P σSq Γ Λ βbar βinf μ η := by
  rw [highSnrMinElements_def]
  refine Real.rpow_pos_of_pos (Finset.prod_pos fun k _ ↦ ?_) _
  have hμ0 : 0 < μ := by linarith
  have hμ1 : 0 < μ - 1 := sub_pos.mpr hμ
  have hΛk := hΛ k
  have hβk := hβbar k
  have hβik := hβinf k
  have hnum : 0 < ((P / σSq) * Λ k * Γ ^ 2 * μ * βinf k) ^ η :=
    Real.rpow_pos_of_pos (by positivity) η
  have hden : 0 < (P / σSq) * Λ k * Γ ^ 2 * βbar k * (μ - 1) := by positivity
  exact div_pos hnum hden

/-- **High-SNR element count equivalence (Section IV.B, Eq. (22) $\iff$ Eq. (23))**: for positive
system parameters, $K \ge 1$, and $\mu > 1$, the high-SNR product inequality Eq. (22) holds if
and only if $N \ge \mathrm{highSnrMinElements}\;P\;\sigma^2\;\Gamma\;\Lambda\;\bar{\beta}\;
\beta_\infty\;\mu\;\eta$. -/
theorem high_snr_element_count_iff {K : ℕ} (hK : 1 ≤ K)
    {P σSq Γ μ : ℝ} (hP : 0 < P) (hσ : 0 < σSq) (hΓ : 0 < Γ) (hμ : 1 < μ)
    {Λ βbar βinf : Fin K → ℝ}
    (hΛ : ∀ k, 0 < Λ k) (hβbar : ∀ k, 0 < βbar k) (hβinf : ∀ k, 0 < βinf k)
    (N : ℕ) (η : ℝ) :
    1 ≤ ∏ k : Fin K,
      ((P / σSq) * Λ k * Γ ^ 2 * βbar k * (N : ℝ) * (μ - 1)) /
        ((P / σSq) * Λ k * Γ ^ 2 * μ * βinf k) ^ η ↔
      highSnrMinElements P σSq Γ Λ βbar βinf μ η ≤ (N : ℝ) := by
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hμ0 : 0 < μ := by linarith
  have hμ1 : 0 < μ - 1 := sub_pos.mpr hμ
  let u : Fin K → ℝ := fun k ↦ (P / σSq) * Λ k * Γ ^ 2 * βbar k * (μ - 1)
  let v : Fin K → ℝ := fun k ↦ ((P / σSq) * Λ k * Γ ^ 2 * μ * βinf k) ^ η
  have hu_pos : ∀ k : Fin K, 0 < u k := fun k ↦ by
    have hΛk := hΛ k
    have hβk := hβbar k
    dsimp [u]
    positivity
  have hv_pos : ∀ k : Fin K, 0 < v k := fun k ↦ by
    have hΛk := hΛ k
    have hβik := hβinf k
    exact Real.rpow_pos_of_pos (by positivity) η
  let P_ratio : ℝ := ∏ k : Fin K, v k / u k
  have hP_pos : 0 < P_ratio := Finset.prod_pos fun k _ ↦ div_pos (hv_pos k) (hu_pos k)
  have hprod_eq : (∏ k : Fin K,
      ((P / σSq) * Λ k * Γ ^ 2 * βbar k * (N : ℝ) * (μ - 1)) /
        ((P / σSq) * Λ k * Γ ^ 2 * μ * βinf k) ^ η) =
      P_ratio⁻¹ * (N : ℝ) ^ K := by
    have hterm : ∀ k : Fin K,
        ((P / σSq) * Λ k * Γ ^ 2 * βbar k * (N : ℝ) * (μ - 1)) /
          ((P / σSq) * Λ k * Γ ^ 2 * μ * βinf k) ^ η =
          (v k / u k)⁻¹ * (N : ℝ) := fun k ↦ by
      dsimp [u, v]
      rw [inv_div]
      ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    dsimp [P_ratio]
  have hpow_cancel : ((N : ℝ) ^ K) ^ ((1 : ℝ) / (K : ℝ)) = (N : ℝ) := by
    rw [← Real.rpow_natCast (N : ℝ) K, ← Real.rpow_mul (Nat.cast_nonneg N),
      mul_one_div_cancel hK_pos.ne', Real.rpow_one]
  rw [hprod_eq, highSnrMinElements_def]
  change 1 ≤ P_ratio⁻¹ * (N : ℝ) ^ K ↔ P_ratio ^ ((1 : ℝ) / (K : ℝ)) ≤ (N : ℝ)
  calc 1 ≤ P_ratio⁻¹ * (N : ℝ) ^ K
      ↔ P_ratio ≤ (N : ℝ) ^ K := by
        rw [inv_mul_eq_div, one_le_div hP_pos]
    _ ↔ P_ratio ^ ((1 : ℝ) / (K : ℝ)) ≤ ((N : ℝ) ^ K) ^ ((1 : ℝ) / (K : ℝ)) :=
        (Real.rpow_le_rpow_iff hP_pos.le (by positivity) (by positivity)).symm
    _ ↔ P_ratio ^ ((1 : ℝ) / (K : ℝ)) ≤ (N : ℝ) := by
        rw [hpow_cancel]

/-- **Sufficiency of per-user high-SNR element threshold (Section IV.B)**: for $0 \le \eta \le 1$
and $\mu > 1$, if $N$ meets every user's individual high-SNR threshold
$$N \ge \frac{\left(\frac{P}{\sigma^2}\Lambda_k\Gamma^2\mu\beta_\infty^k\right)^\eta}
{\frac{P}{\sigma^2}\Lambda_k\Gamma^2\bar{\beta}^k(\mu - 1)},$$
then $\hat{\epsilon} \ge \eta$ holds unconditionally. -/
theorem sufficient_element_count_of_per_user_high_snr {K : ℕ} (hK : 1 ≤ K)
    {P σSq Γ μ η : ℝ} (hP : 0 < P) (hσ : 0 < σSq) (hΓ : 0 < Γ) (hμ : 1 < μ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {Λ βbar βinf : Fin K → ℝ}
    (hΛ : ∀ k, 0 < Λ k) (hβbar : ∀ k, 0 < βbar k) (hβinf : ∀ k, 0 < βinf k)
    (N : ℕ)
    (hN : ∀ k : Fin K,
      ((P / σSq) * Λ k * Γ ^ 2 * μ * βinf k) ^ η /
        ((P / σSq) * Λ k * Γ ^ 2 * βbar k * (μ - 1)) ≤ (N : ℝ)) :
    rateToCapacityRatioLowerBound P σSq Γ N Λ βbar βinf μ ≥ η := by
  have hμ0 : 0 < μ := by linarith
  have hμ1 : 0 < μ - 1 := sub_pos.mpr hμ
  have hden : 0 < ∑ k : Fin K, Real.logb 2 (1 + (P / σSq) * Λ k * Γ ^ 2 * μ * βinf k) := by
    refine Finset.sum_pos (fun k _ ↦ ?_) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    have hΛk := hΛ k
    have hβik := hβinf k
    have hterm : 0 < (P / σSq) * Λ k * Γ ^ 2 * μ * βinf k := by positivity
    exact Real.logb_pos (by norm_num) (by linarith)
  rw [iff_rateToCapacityRatioLowerBound_ge hP.le hσ hμ.le N
    (fun k ↦ (hΛ k).le) (fun k ↦ (hβbar k).le) (fun k ↦ (hβinf k).le) hden]
  refine Finset.one_le_prod₀ fun k _ ↦ ?_
  have hΛk := hΛ k
  have hβk := hβbar k
  have hβik := hβinf k
  let X : ℝ := (P / σSq) * Λ k * Γ ^ 2 * βbar k * (N : ℝ) * (μ - 1)
  let Y : ℝ := (P / σSq) * Λ k * Γ ^ 2 * μ * βinf k
  have hY_pos : 0 < Y := by dsimp [Y]; positivity
  have hden_pos : 0 < (P / σSq) * Λ k * Γ ^ 2 * βbar k * (μ - 1) := by positivity
  have hYX : Y ^ η ≤ X := by
    have hk := (div_le_iff₀ hden_pos).mp (hN k)
    calc Y ^ η ≤ (N : ℝ) * ((P / σSq) * Λ k * Γ ^ 2 * βbar k * (μ - 1)) := hk
      _ = X := by dsimp [X]; ring
  have hrpow : (1 + Y) ^ η ≤ 1 + Y ^ η := by
    simpa using Real.rpow_add_le_add_rpow zero_le_one hY_pos.le hη0 hη1
  have h1Y_pos : 0 < (1 + Y) ^ η := Real.rpow_pos_of_pos (by linarith) η
  change 1 ≤ (1 + X) / (1 + Y) ^ η
  rw [one_le_div h1Y_pos]
  linarith

/-- **BS-antenna vs. RIS-element trade-off monotonicity (Section VI)**: for $0 \le \eta \le 1$,
increasing the antenna-to-user ratio $\mu = M/K > 1$ monotonically decreases the required
high-SNR number of RIS reflective elements `highSnrMinElements`. -/
theorem element_threshold_antitone_in_antenna_ratio {K : ℕ} (hK : 1 ≤ K)
    {P σSq Γ η : ℝ} (hP : 0 < P) (hσ : 0 < σSq) (hΓ : 0 < Γ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {Λ βbar βinf : Fin K → ℝ}
    (hΛ : ∀ k, 0 < Λ k) (hβbar : ∀ k, 0 < βbar k) (hβinf : ∀ k, 0 < βinf k)
    {μ₁ μ₂ : ℝ} (hμ₁ : 1 < μ₁) (hμ : μ₁ ≤ μ₂) :
    highSnrMinElements P σSq Γ Λ βbar βinf μ₂ η ≤
      highSnrMinElements P σSq Γ Λ βbar βinf μ₁ η := by
  have _ := hη0
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hμ₁0 : 0 < μ₁ := by linarith
  have hμ₂0 : 0 < μ₂ := by linarith
  have hμ₁1 : 0 < μ₁ - 1 := sub_pos.mpr hμ₁
  have hμ₂1 : 0 < μ₂ - 1 := by linarith
  have hratio_ge : 1 ≤ μ₂ / μ₁ := (one_le_div hμ₁0).mpr hμ
  have hpow_le : (μ₂ / μ₁) ^ η ≤ μ₂ / μ₁ := by
    calc (μ₂ / μ₁) ^ η ≤ (μ₂ / μ₁) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hratio_ge hη1
      _ = μ₂ / μ₁ := Real.rpow_one _
  have hμ_step : μ₂ ^ η / (μ₂ - 1) ≤ μ₁ ^ η / (μ₁ - 1) := by
    rw [Real.div_rpow hμ₂0.le hμ₁0.le,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hμ₁0 η) hμ₁0] at hpow_le
    have hlin : μ₂ * (μ₁ - 1) ≤ μ₁ * (μ₂ - 1) := by nlinarith
    rw [div_le_div_iff₀ hμ₂1 hμ₁1]
    nlinarith [Real.rpow_pos_of_pos hμ₁0 η]
  rw [highSnrMinElements_def, highSnrMinElements_def]
  refine Real.rpow_le_rpow
    (Finset.prod_nonneg fun k _ ↦ ?_)
    (Finset.prod_le_prod₀ (fun k _ ↦ ?_) fun k _ ↦ ?_)
    (by positivity)
  · have hΛk := hΛ k
    have hβk := hβbar k
    have hβik := hβinf k
    exact div_nonneg (Real.rpow_nonneg (by positivity) η) (by positivity)
  · have hΛk := hΛ k
    have hβk := hβbar k
    have hβik := hβinf k
    exact div_nonneg (Real.rpow_nonneg (by positivity) η) (by positivity)
  · have hΛk := hΛ k
    have hβk := hβbar k
    have hβik := hβinf k
    let c : ℝ := (P / σSq) * Λ k * Γ ^ 2 * βinf k
    let d : ℝ := (P / σSq) * Λ k * Γ ^ 2 * βbar k
    have hc : 0 < c := by dsimp [c]; positivity
    have hd : 0 < d := by dsimp [d]; positivity
    have hrewrite (μ : ℝ) (hμ0 : 0 < μ) :
        ((P / σSq) * Λ k * Γ ^ 2 * μ * βinf k) ^ η /
          ((P / σSq) * Λ k * Γ ^ 2 * βbar k * (μ - 1)) =
          (c ^ η / d) * (μ ^ η / (μ - 1)) := by
      have heq : (P / σSq) * Λ k * Γ ^ 2 * μ * βinf k = c * μ := by dsimp [c]; ring
      rw [heq, Real.mul_rpow hc.le hμ0.le, div_mul_div_comm]
    rw [hrewrite μ₂ hμ₂0, hrewrite μ₁ hμ₁0]
    exact mul_le_mul_of_nonneg_left hμ_step (by positivity)

/-- **Intended-domain non-vacuity witness (matching Section V)**: instantiates a concrete
multi-user RIS-assisted MISO network with $M = 10$ BS antennas, $K = 5$ single-antenna users,
$N = 100$ reflective elements ($a = b = 0.02\text{ m}$, $\Gamma = 1$, $z_0 = 25\text{ m}$,
$x_0 = 50\text{ m}$, $\lambda = 0.05\text{ m}$, $A = 1$, uniform power allocation
$\Lambda_k = 1/5$, and target ratio $\eta = 3/4$), confirming joint satisfiability of all standing
hypotheses, the exact inverse Wishart expectation, and strict positivity of $\hat{\epsilon}$. -/
theorem exists_nondegenerate_ris_system_witness :
    ∃ (P σSq Γ A a b z₀ lam x₀ η : ℝ) (z Λ βbar βinf : Fin 5 → ℝ),
      0 < P ∧ 0 < σSq ∧ 0 < Γ ∧ 0 < A ∧ 0 < a ∧ 0 < b ∧ 0 < z₀ ∧ 0 < lam ∧ 0 < η ∧
      (∀ k : Fin 5, 0 < z k) ∧
      (∀ k : Fin 5, 0 < Λ k) ∧
      (∑ k : Fin 5, Λ k) = 1 ∧
      (∀ k : Fin 5, 0 < βbar k) ∧
      (∀ k : Fin 5, 0 < βinf k) ∧
      βbar = (fun k ↦ elementChannelGain A a b z₀ lam x₀ (z k) 0 0) ∧
      βinf = (fun k ↦ asymptoticChannelGainLimit A z₀ (z k) lam) ∧
      (let G : Matrix (Fin 10) (Fin 5) ℂ → Matrix (Fin 5) (Fin 10) ℂ :=
        fun Z ↦ risChannelMatrix βbar (((Γ * Real.sqrt (100 : ℝ) : ℝ) : ℂ) • Z)
       (∀ k : Fin 5,
         (∫ Z, ((G Z * (G Z)ᴴ)⁻¹ k k).re ∂stdComplexGaussianMatrix 10 5) =
           1 / ((100 : ℝ) * Γ ^ 2 * βbar k * ((10 : ℝ) - (5 : ℝ)))) ∧
       0 < rateToCapacityRatioLowerBound P σSq Γ 100 Λ βbar βinf ((10 : ℝ) / (5 : ℝ)) ∧
       rateToCapacityRatioLowerBound P σSq Γ 100 Λ βbar βinf ((10 : ℝ) / (5 : ℝ)) ≤
         rateToCapacityRatio
           (∑ k : Fin 5, zfUserRate (stdComplexGaussianMatrix 10 5) P σSq Λ G k)
           (asymptoticCapacityLimit P σSq Γ 10 Λ βinf) ∧
       0 < highSnrMinElements P σSq Γ Λ βbar βinf ((10 : ℝ) / (5 : ℝ)) η) := by
  let P : ℝ := 40
  let σSq : ℝ := 1 / 10 ^ 12
  let Γ : ℝ := 1
  let A : ℝ := 1
  let a : ℝ := 1 / 50
  let b : ℝ := 1 / 50
  let z₀ : ℝ := 25
  let lam : ℝ := 1 / 20
  let x₀ : ℝ := 50
  let η : ℝ := 3 / 4
  let z : Fin 5 → ℝ := fun _ ↦ 3 / 2
  let Λ : Fin 5 → ℝ := fun _ ↦ 1 / 5
  let βbar : Fin 5 → ℝ := fun k ↦ elementChannelGain A a b z₀ lam x₀ (z k) 0 0
  let βinf : Fin 5 → ℝ := fun k ↦ asymptoticChannelGainLimit A z₀ (z k) lam
  have hβbar : ∀ k : Fin 5, 0 < βbar k := fun k ↦ by
    dsimp [βbar]
    rw [elementChannelGain_def]
    have hd1 : 0 < elementToUserDistSq x₀ (z k) 0 0 :=
      elementToUserDistSq_pos x₀ (by norm_num [z]) 0 0
    have hd2 : 0 < bsToElementDistSq x₀ z₀ 0 0 :=
      bsToElementDistSq_pos x₀ (by norm_num [z₀]) 0 0
    have hpow : 0 < (bsToElementDistSq x₀ z₀ 0 0) ^ ((5 : ℝ) / 2) :=
      Real.rpow_pos_of_pos hd2 _
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp [A, a, b, z₀, lam]
    positivity
  have hβinf : ∀ k : Fin 5, 0 < βinf k := fun k ↦
    asymptoticChannelGainLimit_pos (by norm_num [A]) (by norm_num [z₀])
      (by norm_num [z₀, z]) (by norm_num [lam])
  refine ⟨P, σSq, Γ, A, a, b, z₀, lam, x₀, η, z, Λ, βbar, βinf,
    by norm_num [P], by norm_num [σSq], by norm_num [Γ], by norm_num [A],
    by norm_num [a], by norm_num [b], by norm_num [z₀], by norm_num [lam], by norm_num [η],
    fun _ ↦ by norm_num [z], fun _ ↦ by norm_num [Λ], by simp [Λ],
    hβbar, hβinf, rfl, rfl, ?_⟩
  dsimp only
  refine ⟨fun k ↦ expected_inv_risChannel_diag_wishart (by decide : 5 < 10) (by decide : 1 ≤ 100)
    (by norm_num [Γ]) hβbar k, ?_,
    proposition_rate_ratio_lower_bound (by decide : 5 < 10) (by decide : 1 ≤ 100)
      (by norm_num [P]) (by norm_num [σSq]) (by norm_num [Γ])
      (fun _ ↦ by norm_num [Λ]) hβbar (fun k ↦ (hβinf k).le),
    highSnrMinElements_pos (by norm_num [P]) (by norm_num [σSq]) (by norm_num [Γ])
      (by norm_num) (fun _ ↦ by norm_num [Λ]) hβbar hβinf η⟩
  rw [rateToCapacityRatioLowerBound_def]
  refine div_pos
    (Finset.sum_pos (fun k _ ↦ ?_) ⟨0, Finset.mem_univ _⟩)
    (Finset.sum_pos (fun k _ ↦ ?_) ⟨0, Finset.mem_univ _⟩)
  · have hβk := hβbar k
    have hterm : 0 < (P / σSq) * Λ k * Γ ^ 2 * βbar k * (100 : ℝ) * ((10 : ℝ) / (5 : ℝ) - 1) := by
      dsimp [P, σSq, Γ, Λ]
      positivity
    exact Real.logb_pos (by norm_num) (by linarith)
  · have hβik := hβinf k
    have hterm : 0 < (P / σSq) * Λ k * Γ ^ 2 * ((10 : ℝ) / (5 : ℝ)) * βinf k := by
      dsimp [P, σSq, Γ, Λ]
      positivity
    exact Real.logb_pos (by norm_num) (by linarith)

end

end Papers.arxiv_2012_10736
