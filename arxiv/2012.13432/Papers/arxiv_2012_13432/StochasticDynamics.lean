module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitra C. Antonopoulou, Marina Bitsaki, and Georgia Karali, "The multi-dimensional Stochastic
Stefan Financial Model for a portfolio of assets", arXiv:2012.13432 (v1),
https://arxiv.org/abs/2012.13432v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import Papers.arxiv_2012_13432.OstwaldDynamics

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.Probability.BrownianMotion.QuadraticVariation
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# First-Order Stochastic Stefan Dynamics and Three-Dimensional Exterior Volatility

Three-dimensional exterior volatility integrals, polar evaluation and decay criteria, and the
first-order stochastic `(I + 1)`-dimensional Stefan SDE system of `arXiv:2012.13432v1`, proved
under standard Lean axioms.

## Main declarations & source correspondence
* Section 4.3 (, , , Remark 4.4) & Section 4.4.1:
  `exteriorVolatilityIntegral`, `setIntegral_exterior_infDist_sphere_eq`, `invOneAddSq`,
  `remark44_inv_sq_not_integrableOn_exterior`, `integrableOn_exterior_of_rpow_decay`,
  `SolvesFirstOrderStochasticSystem`, `SolvesReducedNoiseSDE`, `SolvesPathwiseReducedSDE`,
  `exists_solvesPathwiseReducedSDE`, `eqOn_of_solvesPathwiseReducedSDE`,
  `not_exists_solvesFirstOrderStochasticSystem_const_radius`.
* **Erratum (Remark 4.4)**: omits `4π (R + r)²`, and `O(r^{-(1 + a)})` (`a > 0`) fails at `a = 1`.
-/

public section
noncomputable section
namespace Papers.arxiv_2012_13432
open Filter Function MeasureTheory Measure Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology
/-! ### Three-Dimensional Exterior Volatility Integral and Decay Criteria -/

/-- Exterior volume integral `∫_{ℝ³ \ ⋃ B(xc_i, R_i)} σ(dist(x, ⋃ ∂B(xc_i, R_i))) dx`. -/
def exteriorVolatilityIntegral {I : ℕ} (σ : ℝ → ℝ) (xc : Fin I → EuclideanSpace ℝ (Fin 3))
    (R : Fin I → ℝ) : ℝ := ∫ x in (solidPhase xc R)ᶜ, σ (Metric.infDist x (solidBoundary xc R))
theorem exteriorVolatilityIntegral_def {I : ℕ} (σ : ℝ → ℝ) (xc : Fin I → EuclideanSpace ℝ (Fin 3))
    (R : Fin I → ℝ) : exteriorVolatilityIntegral σ xc R =
      ∫ x in (solidPhase xc R)ᶜ, σ (Metric.infDist x (solidBoundary xc R)) := (rfl)
@[simp, grind =] theorem exteriorVolatilityIntegral_zero (σ : ℝ → ℝ)
    (xc : Fin 0 → EuclideanSpace ℝ (Fin 3)) (R : Fin 0 → ℝ) :
    exteriorVolatilityIntegral σ xc R = 0 := by
  rw [exteriorVolatilityIntegral_def, solidPhase_zero, solidBoundary_zero, compl_empty,
    Measure.restrict_univ, show (fun x : EuclideanSpace ℝ (Fin 3) ↦ σ (Metric.infDist x ∅)) =
      fun _ ↦ σ 0 by ext x; rw [Metric.infDist_empty], integral_const, smul_eq_mul,
    Measure.real_def, measure_univ_of_isAddLeftInvariant, ENNReal.toReal_top, zero_mul]
/-- Single-ball (`I = 1`) reduction of `exteriorVolatilityIntegral`. -/
theorem exteriorVolatilityIntegral_one (σ : ℝ → ℝ) (xc : Fin 1 → EuclideanSpace ℝ (Fin 3))
    (R : Fin 1 → ℝ) : exteriorVolatilityIntegral σ xc R =
      ∫ x in (Metric.ball (xc 0) (R 0))ᶜ, σ (Metric.infDist x (Metric.sphere (xc 0) (R 0))) := by
  rw [exteriorVolatilityIntegral_def, solidPhase_def, solidBoundary_def,
    show (⋃ i : Fin 1, Metric.ball (xc i) (R i)) = Metric.ball (xc 0) (R 0) by ext x; simp,
    show (⋃ i : Fin 1, Metric.sphere (xc i) (R i)) = Metric.sphere (xc 0) (R 0) by ext x; simp]
/-- Outside `Metric.ball c R` (`0 < R`), `Metric.infDist x (Metric.sphere c R) = ‖x - c‖ - R`. -/
theorem infDist_sphere_of_notMem_ball {c x : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (hR : 0 < R)
    (hx : x ∉ Metric.ball c R) : Metric.infDist x (Metric.sphere c R) = ‖x - c‖ - R := by
  have hle : R ≤ ‖x - c‖ := by rwa [Metric.mem_ball, dist_eq_norm, not_lt] at hx
  have hpos : 0 < ‖x - c‖ := lt_of_lt_of_le hR hle
  let y₀ : EuclideanSpace ℝ (Fin 3) := c + (R / ‖x - c‖) • (x - c)
  have hy₀ : y₀ ∈ Metric.sphere c R := by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg hR.le hpos.le), div_mul_cancel₀ _ hpos.ne']
  have hdist : dist x y₀ = ‖x - c‖ - R := by
    rw [dist_eq_norm, show x - y₀ = (1 - R / ‖x - c‖) • (x - c) by
        dsimp only [y₀]; rw [sub_smul, one_smul]; abel, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hpos).mpr hle)), sub_mul, one_mul,
      div_mul_cancel₀ _ hpos.ne']
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hy₀).trans_eq hdist)
    ((Metric.le_infDist ⟨y₀, hy₀⟩).mpr fun y hy ↦ ?_)
  have htri := dist_triangle x y c; rw [dist_eq_norm, Metric.mem_sphere.mp hy] at htri; linarith
private lemma sphere_exterior_indicator_eq {α : Type*} [Zero α] {c y : EuclideanSpace ℝ (Fin 3)}
    {R r : ℝ} (hR : 0 < R) (hr_ne : r ≠ R) (hy : y ∈ Metric.sphere c r) (f : ℝ → α) :
    ((Metric.ball c R)ᶜ).indicator (fun x ↦ f (Metric.infDist x (Metric.sphere c R))) y =
      (Set.Ioi R).indicator (fun t ↦ f (t - R)) r := by
  rcases lt_or_gt_of_ne hr_ne with hr_lt | hr_gt
  · rw [Set.indicator_of_notMem (not_not.mpr (by rwa [Metric.mem_ball, Metric.mem_sphere.mp hy])),
      Set.indicator_of_notMem (not_lt.mpr hr_lt.le)]
  · have hnot : y ∉ Metric.ball c R := by
      rw [Metric.mem_ball, Metric.mem_sphere.mp hy]; exact not_lt.mpr hr_gt.le
    rw [Set.indicator_of_mem hnot, Set.indicator_of_mem hr_gt,
      infDist_sphere_of_notMem_ball hR hnot, mem_sphere_iff_norm.mp hy]
private lemma indicator_Ioi_add_shift {α : Type*} [Zero α] (R : ℝ) (f : ℝ → ℝ → α) :
    (fun u : ℝ ↦ (Set.Ioi R).indicator (fun t ↦ f t (t - R)) (R + u)) =
      (Set.Ioi (0 : ℝ)).indicator (fun u ↦ f (R + u) u) := by
  ext u; by_cases hu : 0 < u
  · simp [hu, lt_add_of_pos_right R hu]
  · rw [Set.indicator_of_notMem (by simp; linarith), Set.indicator_of_notMem hu]
private lemma lintegral_exterior_infDist_sphere_eq (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (hR : 0 < R) {σ : ℝ → ℝ} (hσ : Measurable σ) :
    ∫⁻ x in (Metric.ball c R)ᶜ, ENNReal.ofReal |σ (Metric.infDist x (Metric.sphere c R))| =
      ENNReal.ofReal (4 * Real.pi) * ∫⁻ r in Set.Ioi 0, ENNReal.ofReal |(R + r) ^ 2 * σ r| := by
  let g := ((Metric.ball c R)ᶜ).indicator fun x ↦
    ENNReal.ofReal |σ (Metric.infDist x (Metric.sphere c R))|
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
    (hσ.comp (Metric.continuous_infDist_pt _).measurable))).indicator
    Metric.isOpen_ball.isClosed_compl.measurableSet
  rw [← lintegral_indicator Metric.isOpen_ball.isClosed_compl.measurableSet]; change ∫⁻ x, g x = _
  rw [TauCeti.lintegral_eq_lintegral_Ioi_setLIntegral_sphere c hg, finrank_euclideanSpace_fin]
  norm_num only
  have hrad : (∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ y in Metric.sphere c r, g y ∂μHE[2]) = ∫⁻ r in
      Set.Ioi (0 : ℝ), (Set.Ioi R).indicator
        (fun t ↦ ENNReal.ofReal (4 * Real.pi * t ^ 2 * |σ (t - R)|)) r := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (Measure.ae_ne volume R)]
      with r (hr0 : 0 < r) hr_ne
    rw [setLIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦
        sphere_exterior_indicator_eq hR hr_ne hy (fun d ↦ ENNReal.ofReal |σ d|),
      setLIntegral_const, euclideanHausdorffMeasure_sphere_fin_three c hr0]
    by_cases hrR : R < r
    · rw [Set.indicator_of_mem hrR, Set.indicator_of_mem hrR, ← ENNReal.ofReal_mul (abs_nonneg _)]
      congr 1; ring
    · rw [Set.indicator_of_notMem hrR, Set.indicator_of_notMem hrR, zero_mul]
  rw [hrad, ← lintegral_indicator measurableSet_Ioi, Set.indicator_indicator,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hR.le), ← lintegral_add_left_eq_self _ R,
    indicator_Ioi_add_shift (f := fun t d ↦ ENNReal.ofReal (4 * Real.pi * t ^ 2 * |σ d|)),
    show (fun u ↦ ENNReal.ofReal (4 * Real.pi * (R + u) ^ 2 * |σ u|)) =
      fun u ↦ ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal |(R + u) ^ 2 * σ u| by
      ext u; rw [← ENNReal.ofReal_mul (by positivity), abs_mul, abs_of_nonneg (sq_nonneg (R + u))]
      congr 1; ring, lintegral_indicator measurableSet_Ioi, lintegral_const_mul]
  exact ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp (((measurable_const.add measurable_id).pow_const 2).mul hσ))
/-- **Three-dimensional exterior spherical integrability equivalence** (`0 < R`, measurable `σ`). -/
theorem integrableOn_exterior_infDist_sphere_iff (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R)
    {σ : ℝ → ℝ} (hσ : Measurable σ) :
    IntegrableOn (fun x ↦ σ (Metric.infDist x (Metric.sphere c R))) (Metric.ball c R)ᶜ volume ↔
      IntegrableOn (fun r ↦ (R + r) ^ 2 * σ r) (Set.Ioi 0) volume := by
  have hx_sm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      σ (Metric.infDist x (Metric.sphere c R))) (volume.restrict (Metric.ball c R)ᶜ) :=
    (hσ.comp (Metric.continuous_infDist_pt _).measurable).aestronglyMeasurable
  have hr_sm : AEStronglyMeasurable (fun r : ℝ ↦ (R + r) ^ 2 * σ r) (volume.restrict (Set.Ioi 0)) :=
    (((measurable_const.add measurable_id).pow_const 2).mul hσ).aestronglyMeasurable
  simp only [IntegrableOn, Integrable, hx_sm, hr_sm, true_and, hasFiniteIntegral_iff_eNorm]
  rw [setLIntegral_congr_fun Metric.isOpen_ball.isClosed_compl.measurableSet
      fun _ _ ↦ Real.eNorm_eq_ofReal_abs _, setLIntegral_congr_fun measurableSet_Ioi
      fun _ _ ↦ Real.eNorm_eq_ofReal_abs _, lintegral_exterior_infDist_sphere_eq c hR hσ]
  refine ⟨fun h ↦ ?_, fun h ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top h⟩
  rcases ENNReal.mul_lt_top_iff.mp h with ⟨_, hb⟩ | ha | hb
  · exact hb
  · exact absurd ha (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · exact hb ▸ ENNReal.zero_lt_top
/-- **Exact polar evaluation** of the single-sphere exterior volatility integral (`0 < R`). -/
theorem setIntegral_exterior_infDist_sphere_eq (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R)
    {σ : ℝ → ℝ} (hσ : Measurable σ) (hint : IntegrableOn (fun r ↦ (R + r) ^ 2 * σ r) (Set.Ioi 0)) :
    ∫ x in (Metric.ball c R)ᶜ, σ (Metric.infDist x (Metric.sphere c R)) =
      4 * Real.pi * ∫ r in Set.Ioi 0, (R + r) ^ 2 * σ r := by
  have hf := (integrable_indicator_iff Metric.isOpen_ball.isClosed_compl.measurableSet).mpr
    ((integrableOn_exterior_infDist_sphere_iff c hR hσ).mpr hint)
  rw [← integral_indicator Metric.isOpen_ball.isClosed_compl.measurableSet,
    TauCeti.integral_eq_integral_Ioi_setIntegral_sphere c hf, finrank_euclideanSpace_fin]
  norm_num only
  have hrad : (∫ r in Set.Ioi (0 : ℝ), ∫ y in Metric.sphere c r, ((Metric.ball c R)ᶜ).indicator
        (fun x ↦ σ (Metric.infDist x (Metric.sphere c R))) y ∂μHE[2]) = ∫ r in Set.Ioi (0 : ℝ),
        (Set.Ioi R).indicator (fun t ↦ 4 * Real.pi * t ^ 2 * σ (t - R)) r := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (Measure.ae_ne volume R)]
      with r (hr0 : 0 < r) hr_ne
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦
        sphere_exterior_indicator_eq hR hr_ne hy σ, setIntegral_const,
      measureReal_sphere_fin_three c hr0, smul_eq_mul]
    by_cases hrR : R < r <;> simp [hrR]
  rw [hrad, ← integral_indicator measurableSet_Ioi, Set.indicator_indicator,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hR.le), ← integral_add_left_eq_self _ R,
    indicator_Ioi_add_shift (f := fun t d ↦ 4 * Real.pi * t ^ 2 * σ d),
    show (fun u ↦ 4 * Real.pi * (R + u) ^ 2 * σ u) =
      fun u ↦ 4 * Real.pi * ((R + u) ^ 2 * σ u) by ext u; ring,
    integral_indicator measurableSet_Ioi, integral_const_mul]
/-- **Vanishing-radius limit** of the single-sphere exterior volatility integral as `R → 0⁺`. -/
theorem tendsto_setIntegral_exterior_infDist_sphere_zero (c : EuclideanSpace ℝ (Fin 3)) {σ : ℝ → ℝ}
    (hσ : Measurable σ) (hdom : IntegrableOn (fun r ↦ (1 + r ^ 2) * |σ r|) (Set.Ioi 0) volume) :
    Tendsto (fun R ↦ ∫ x in (Metric.ball c R)ᶜ, σ (Metric.infDist x (Metric.sphere c R)))
      (𝓝[Set.Ioi 0] 0) (𝓝 (4 * Real.pi * ∫ r in Set.Ioi 0, r ^ 2 * σ r)) := by
  have hev : ∀ᶠ R in 𝓝[Set.Ioi 0] 0, R ∈ Set.Ioc (0 : ℝ) 1 := eventually_nhdsWithin_iff.mpr
    (Filter.Eventually.mono (Iio_mem_nhds zero_lt_one) fun _ hR1 hR0 ↦ ⟨hR0, hR1.le⟩)
  have hb : ∀ {R : ℝ}, R ∈ Set.Ioc (0 : ℝ) 1 → ∀ r > 0, ‖(R + r) ^ 2 * σ r‖ ≤
      2 * ((1 + r ^ 2) * |σ r|) := fun {R} hR r _ ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (R + r)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by linarith [hR.1])
      (by linarith [hR.2] : R + r ≤ 1 + r) 2).trans (by nlinarith [sq_nonneg (1 - r)]))
      (abs_nonneg _)
  have heq : (fun R ↦ ∫ x in (Metric.ball c R)ᶜ, σ (Metric.infDist x (Metric.sphere c R)))
      =ᶠ[𝓝[Set.Ioi 0] 0] fun R ↦ 4 * Real.pi * ∫ r in Set.Ioi 0, (R + r) ^ 2 * σ r := by
    filter_upwards [hev] with R hR; refine setIntegral_exterior_infDist_sphere_eq c hR.1 hσ
      ((hdom.const_mul 2).mono' ((((measurable_const.add measurable_id).pow_const 2).mul
        hσ).aestronglyMeasurable) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using hb hR r hr
  refine Tendsto.congr' heq.symm (tendsto_const_nhds.mul
    (tendsto_integral_filter_of_dominated_convergence (fun r ↦ 2 * ((1 + r ^ 2) * |σ r|))
      (Filter.Eventually.of_forall fun _ ↦ (((measurable_const.add measurable_id).pow_const 2).mul
        hσ).aestronglyMeasurable) ?_ (hdom.const_mul 2) (Filter.Eventually.of_forall fun r ↦ ?_)))
  · filter_upwards [hev] with R hR
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using hb hR r hr
  · have hc : Continuous (fun R : ℝ ↦ (R + r) ^ 2 * σ r) :=
      ((continuous_id.add (continuous_const (y := r))).pow 2).mul (continuous_const (y := σ r))
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
/-- Inverse-square radial volatility profile `invOneAddSq r = (1 + r) ^ (-2)`. -/
def invOneAddSq (r : ℝ) : ℝ := (1 + r) ^ (-2 : ℝ)
theorem invOneAddSq_def (r : ℝ) : invOneAddSq r = (1 + r) ^ (-2 : ℝ) := (rfl)
/-- **Inverse-square exterior non-integrability in `ℝ³`** (`invOneAddSq r = (1 + r) ^ (-2)`). -/
theorem remark44_inv_sq_not_integrableOn_exterior : ContDiffOn ℝ (⊤ : ℕ∞) invOneAddSq (Set.Ici 0) ∧
    (∀ r > 0, 0 < invOneAddSq r ∧ invOneAddSq r ≤ r ^ (-(1 + 1 : ℝ))) ∧
    (IntegrableOn invOneAddSq (Set.Ioi 0) volume ∧ ∫ r in Set.Ioi 0, invOneAddSq r = 1) ∧
    ∀ (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ}, 0 < R → ¬ IntegrableOn
      (fun x ↦ invOneAddSq (Metric.infDist x (Metric.sphere c R))) (Metric.ball c R)ᶜ volume := by
  have hinv_eq : ∀ r ∈ Set.Ici (0 : ℝ), invOneAddSq r = ((1 + r) ^ 2)⁻¹ := fun r _ ↦ by
    rw [invOneAddSq_def, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
      zpow_neg, zpow_two, sq]
  have hint : IntegrableOn invOneAddSq (Set.Ioi 0) volume :=
    (integrableOn_add_rpow_Ioi_of_lt (a := (-2 : ℝ)) (c := 0) (m := 1) (by norm_num) (by norm_num))
      |>.congr_fun (fun r _ ↦ by rw [invOneAddSq_def, add_comm]) measurableSet_Ioi
  have hd : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ -((1 + t)⁻¹)) (invOneAddSq r) r :=
    fun r hr ↦ (((hasDerivAt_id' r).const_add 1).inv
      (by linarith [Set.mem_Ici.mp hr] : (0 : ℝ) < 1 + r).ne').neg.congr_deriv
      (by rw [hinv_eq r hr]; ring)
  have hlim : Tendsto (fun t : ℝ ↦ -((1 + t)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left (atTop : Filter ℝ) (1 : ℝ) tendsto_id)).neg
  refine ⟨(((contDiffOn_const.add contDiffOn_id).pow 2).inv fun x hx ↦ pow_ne_zero 2
      (by change 1 + x ≠ 0; linarith [Set.mem_Ici.mp hx])).congr hinv_eq, fun r hr ↦ by
      rw [invOneAddSq_def, show -(1 + 1 : ℝ) = (-2 : ℝ) by norm_num]
      exact ⟨Real.rpow_pos_of_pos (by linarith) _,
        Real.rpow_le_rpow_of_nonpos hr (by linarith) (by norm_num)⟩,
    ⟨hint, by simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim⟩,
    fun c {R} hR hInt ↦ ?_⟩
  have hmeas := funext invOneAddSq_def ▸ (measurable_const.add measurable_id).pow_const _
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 / 4 : ℝ)) (Set.Ioi 1) volume := by
    refine (((integrableOn_exterior_infDist_sphere_iff c hR hmeas).mp hInt).mono_set
      (Set.Ioi_subset_Ioi zero_le_one)).mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
    rw [Real.norm_of_nonneg (by positivity), hinv_eq r (Set.mem_Ici.mpr (by linarith)),
      ← div_eq_mul_inv, ← div_pow]
    have hratio : (1 / 2 : ℝ) ≤ (R + r) / (1 + r) := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  rw [integrableOn_const_iff] at hconst
  rcases hconst with h0 | htop <;> [norm_num at h0; simp at htop]
/-- **Power-law decay criterion** (`2 < a`) for three-dimensional exterior integrability. -/
theorem integrableOn_exterior_of_rpow_decay {σ : ℝ → ℝ} (hσ : Measurable σ) {C a : ℝ} (ha : 2 < a)
    (hdecay : ∀ r > 0, |σ r| ≤ C * (1 + r) ^ (-(1 + a))) (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (hR : 0 < R) :
    IntegrableOn (fun x ↦ σ (Metric.infDist x (Metric.sphere c R))) (Metric.ball c R)ᶜ volume := by
  rw [integrableOn_exterior_infDist_sphere_iff c hR hσ]
  have hC : 0 ≤ C := (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos (by norm_num) _)).mp
    ((abs_nonneg _).trans (hdecay 1 zero_lt_one))
  let K : ℝ := C * (max 1 R) ^ 2
  refine ((integrableOn_add_rpow_Ioi_of_lt (a := 1 - a) (c := 0) (m := 1) (by linarith)
    (by norm_num)).const_mul K).mono'
    ((((measurable_const.add measurable_id).pow_const 2).mul hσ).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  have hsq : (R + r) ^ 2 ≤ (max 1 R) ^ 2 * (1 + r) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith)
      (by nlinarith [le_max_left (1 : ℝ) R, le_max_right (1 : ℝ) R]) 2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (R + r))]
  calc (R + r) ^ 2 * |σ r| ≤ ((max 1 R) ^ 2 * (1 + r) ^ 2) * (C * (1 + r) ^ (-(1 + a))) :=
        mul_le_mul hsq (hdecay r hr) (abs_nonneg _) (by positivity)
    _ = K * ((1 + r) ^ (2 : ℝ) * (1 + r) ^ (-(1 + a))) := by dsimp [K]; rw [Real.rpow_two]; ring
    _ = K * (r + 1) ^ (1 - a) := by
        rw [← Real.rpow_add (by linarith : 0 < 1 + r), add_comm 1 r]; congr 2; ring
/-- Compactly supported continuous `σ` gives an integrable exterior volatility integrand in `ℝ³`. -/
theorem integrableOn_exterior_of_hasCompactSupport {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hsupp : HasCompactSupport σ) (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x ↦ σ (Metric.infDist x (Metric.sphere c R))) (Metric.ball c R)ᶜ volume := by
  obtain ⟨M, hM⟩ := hsupp.isCompact.isBounded.subset_closedBall 0; let M₀ : ℝ := max 0 M
  have hball : IntegrableOn (fun x ↦ σ (Metric.infDist x (Metric.sphere c R)))
      (Metric.closedBall c (R + M₀)) volume :=
    (hσ.comp (Metric.continuous_infDist_pt _)).continuousOn.integrableOn_compact
      (isCompact_closedBall c (R + M₀))
  have htail : IntegrableOn (fun x ↦ σ (Metric.infDist x (Metric.sphere c R)))
      ((Metric.ball c R)ᶜ \ Metric.closedBall c (R + M₀)) volume := by
    refine integrableOn_zero.congr_fun (fun x ⟨hx_out, hx_far⟩ ↦ ?_)
      (Metric.isOpen_ball.isClosed_compl.measurableSet.diff isClosed_closedBall.measurableSet)
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx_far
    change (0 : ℝ) = σ (Metric.infDist x (Metric.sphere c R))
    rw [infDist_sphere_of_notMem_ball hR hx_out]; by_contra hnz
    have hle := Metric.mem_closedBall.mp
      (hM (subset_tsupport σ (Function.mem_support.mpr (Ne.symm hnz))))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [le_max_left (0 : ℝ) M])] at hle
    linarith [le_max_right (0 : ℝ) M]
  exact (hball.union htail).mono_set fun x hx ↦
    by_cases (fun hcb : x ∈ Metric.closedBall c (R + M₀) ↦ Or.inl hcb) fun hcb ↦ Or.inr ⟨hx, hcb⟩

/-! ### First-Order Stochastic Approximating SDE System and Pathwise Well-Posedness -/

private lemma integral_Iic_nnvolume_eq_intervalIntegral {g : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Set.Iic t, g s ∂nnvolume = ∫ x in (0 : ℝ)..(t : ℝ), g x.toNNReal := by
  have hIic : nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
    rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
  have hsub : Set.Ioc (0 : ℝ) (t : ℝ) ⊆ Set.range ((↑) : ℝ≥0 → ℝ) := fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (nnvolume.restrict (Set.Ioc 0 t)) =
      volume.restrict (Set.Ioc 0 (t : ℝ)) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
      Measure.restrict_restrict NNReal.isClosedEmbedding_coe.isClosed_range.measurableSet,
      Set.inter_eq_right.mpr hsub]
  rw [hIic, intervalIntegral.integral_of_le t.coe_nonneg, ← hmap,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]; simp only [Real.toNNReal_coe]
private lemma continuousOn_meanFieldDrift {I : ℕ} {α T : ℝ} {R : ℝ → Fin I → ℝ} {vInf : ℝ → ℝ}
    (hR : ∀ i, ContinuousOn (fun s ↦ R s i) (Set.Icc 0 T)) (hv : ContinuousOn vInf (Set.Icc 0 T)) :
    ContinuousOn (fun s ↦ meanFieldDrift α (R s) (vInf s)) (Set.Icc 0 T) := by
  simp_rw [meanFieldDrift_def]; exact continuousOn_const.mul
    (continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.sub ((hR i).mul hv))
private lemma continuousOn_radiiDrift {T : ℝ} {r vInf : ℝ → ℝ} (hpos : ∀ s ∈ Set.Icc 0 T, 0 < r s)
    (hr : ContinuousOn r (Set.Icc 0 T)) (hv : ContinuousOn vInf (Set.Icc 0 T)) :
    ContinuousOn (fun s ↦ radiiDrift (vInf s) (r s)) (Set.Icc 0 T) := by
  simp_rw [radiiDrift_def]; exact (hv.div hr fun s hs ↦ (hpos s hs).ne').sub
    (continuousOn_const.div (hr.pow 2) fun s hs ↦ pow_ne_zero 2 (hpos s hs).ne')
private lemma hasDerivWithinAt_of_integral_Icc {g f : ℝ → ℝ} {T t : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T)
    (heq : ∀ s ∈ Set.Icc 0 T, g s = g 0 + ∫ u in (0 : ℝ)..s, f u) :
    HasDerivWithinAt g (f t) (Set.Icc 0 T) t := by
  have : Fact (t ∈ Set.Icc 0 T) := ⟨ht⟩
  exact ((intervalIntegral.integral_hasDerivWithinAt_right
    (hf.mono (uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)).const_add
    (g 0)).congr (fun s hs ↦ heq s hs) (heq t ht)

section FilteredProcess
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
/-- Solution predicate on `[0, T]` (`0 < α`, `0 < T`) for the first-order stochastic `(I + 1)`-SDE
system driven by a filtered pre-Brownian motion `W`. -/
def SolvesFirstOrderStochasticSystem {I : ℕ} (hW : IsFilteredPreBrownianReal ℱ W P) (α : ℝ)
    (σ : ℝ → ℝ) (xc : Fin I → EuclideanSpace ℝ (Fin 3)) (R : ℝ≥0 → Ω → Fin I → ℝ)
    (vInf : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : Prop :=
  0 < α ∧ 0 < T ∧ Adapted ℱ vInf ∧ (∀ i, Adapted ℱ (fun t ω ↦ R t ω i)) ∧
  (∀ᵐ ω ∂P, Continuous (fun t ↦ vInf t ω)) ∧ (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ R t ω i)) ∧
  (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, 0 < R t ω i) ∧ LocallyBrownianIntegrable ℱ P (fun s ω ↦
    (Set.Iic T).indicator (fun _ ↦ α ^ (-4 / 3 : ℝ) * exteriorVolatilityIntegral σ xc (R s ω)) s) ∧
  (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, R t ω i = R 0 ω i + ∫ s in Set.Iic t, radiiDrift (vInf s ω) (R s ω i)
    ∂nnvolume) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, vInf t ω = vInf 0 ω + hW.localItoIntegral (fun s ω' ↦
      (Set.Iic T).indicator (fun _ ↦ α ^ (-4 / 3 : ℝ) * exteriorVolatilityIntegral σ xc (R s ω')) s)
      t ω + ∫ s in Set.Iic t, meanFieldDrift α (R s ω) (vInf s ω) ∂nnvolume)
@[simp, grind =]
theorem solvesFirstOrderStochasticSystem_iff {I : ℕ} {hW : IsFilteredPreBrownianReal ℱ W P} {α : ℝ}
    {σ : ℝ → ℝ} {xc : Fin I → EuclideanSpace ℝ (Fin 3)} {R : ℝ≥0 → Ω → Fin I → ℝ}
    {vInf : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} : SolvesFirstOrderStochasticSystem hW α σ xc R vInf T ↔
  0 < α ∧ 0 < T ∧ Adapted ℱ vInf ∧ (∀ i, Adapted ℱ (fun t ω ↦ R t ω i)) ∧
  (∀ᵐ ω ∂P, Continuous (fun t ↦ vInf t ω)) ∧ (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ R t ω i)) ∧
  (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, 0 < R t ω i) ∧ LocallyBrownianIntegrable ℱ P (fun s ω ↦
    (Set.Iic T).indicator (fun _ ↦ α ^ (-4 / 3 : ℝ) * exteriorVolatilityIntegral σ xc (R s ω)) s) ∧
  (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, R t ω i = R 0 ω i + ∫ s in Set.Iic t, radiiDrift (vInf s ω) (R s ω i)
    ∂nnvolume) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, vInf t ω = vInf 0 ω + hW.localItoIntegral (fun s ω' ↦
      (Set.Iic T).indicator (fun _ ↦ α ^ (-4 / 3 : ℝ) * exteriorVolatilityIntegral σ xc (R s ω')) s)
      t ω + ∫ s in Set.Iic t, meanFieldDrift α (R s ω) (vInf s ω) ∂nnvolume) := (Iff.rfl)
/-- Solution predicate on `[0, T]` (`0 < α`, `0 < T`) for the `c₀`-reduced additive-noise SDE. -/
def SolvesReducedNoiseSDE {I : ℕ} (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (α c₀ : ℝ) (R : ℝ≥0 → Ω → Fin I → ℝ) (vInf : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : Prop :=
  0 < α ∧ 0 < T ∧ Adapted ℱ vInf ∧ (∀ i, Adapted ℱ (fun t ω ↦ R t ω i)) ∧
  (∀ᵐ ω ∂P, Continuous (fun t ↦ vInf t ω)) ∧ (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ R t ω i)) ∧
  (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, 0 < R t ω i) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, R t ω i = R 0 ω i +
    ∫ s in Set.Iic t, radiiDrift (vInf s ω) (R s ω i) ∂nnvolume) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, vInf t ω =
      vInf 0 ω + α ^ (-4 / 3 : ℝ) * c₀ * (W t ω - W 0 ω) + ∫ s in Set.Iic t,
        meanFieldDrift α (R s ω) (vInf s ω) ∂nnvolume)
@[simp, grind =]
theorem solvesReducedNoiseSDE_iff {I : ℕ} {α c₀ : ℝ} {R : ℝ≥0 → Ω → Fin I → ℝ} {vInf : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} : SolvesReducedNoiseSDE ℱ W P α c₀ R vInf T ↔
  0 < α ∧ 0 < T ∧ Adapted ℱ vInf ∧ (∀ i, Adapted ℱ (fun t ω ↦ R t ω i)) ∧
  (∀ᵐ ω ∂P, Continuous (fun t ↦ vInf t ω)) ∧ (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ R t ω i)) ∧
  (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, 0 < R t ω i) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, R t ω i = R 0 ω i +
    ∫ s in Set.Iic t, radiiDrift (vInf s ω) (R s ω i) ∂nnvolume) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, vInf t ω =
      vInf 0 ω + α ^ (-4 / 3 : ℝ) * c₀ * (W t ω - W 0 ω) + ∫ s in Set.Iic t,
        meanFieldDrift α (R s ω) (vInf s ω) ∂nnvolume) := (Iff.rfl)
private lemma ae_localItoIntegral_indicator_Iic_const (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (c : ℝ) (T : ℝ≥0) : ∀ᵐ ω ∂P, ∀ t ≤ T,
      hW.localItoIntegral (fun s _ ↦ (Set.Iic T).indicator (fun _ ↦ c) s) t ω =
        c * (W t ω - W 0 ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH := (brownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr ⟨stronglyMeasurable_const,
    memLp_const c⟩
  have hHT : hW.localItoIntegral (fun s _ ↦ (Set.Iic T).indicator (fun _ ↦ c) s) ≡ᵐ[P]
      fun t ω ↦ hW.itoIntegral (fun _ _ ↦ c) (min t T) ω := by
    rw [show (fun s (_ : Ω) ↦ (Set.Iic T).indicator (fun _ ↦ c) s) =
      fun s _ ↦ if s ≤ T then c else 0 by ext s _; by_cases hs : s ≤ T <;> simp [hs]]
    exact (hW.localItoIntegral_eq_itoIntegral_indist hc (hH.ite_le_const T)).trans
      (hW.itoIntegral_indicator_Iic_indist hc hH T)
  filter_upwards [hHT, hW.itoIntegral_const_indist hc stronglyMeasurable_const (memLp_const c)]
    with ω h1 h2 t ht using by rw [h1 t, min_eq_left ht, h2 t]
/-- Equivalence of `SolvesReducedNoiseSDE` with its `localItoIntegral` formulation. -/
theorem solvesReducedNoiseSDE_iff_localItoIntegral {I : ℕ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (α c₀ : ℝ) (R : ℝ≥0 → Ω → Fin I → ℝ)
    (vInf : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : SolvesReducedNoiseSDE ℱ W P α c₀ R vInf T ↔
  0 < α ∧ 0 < T ∧ Adapted ℱ vInf ∧ (∀ i, Adapted ℱ (fun t ω ↦ R t ω i)) ∧
  (∀ᵐ ω ∂P, Continuous (fun t ↦ vInf t ω)) ∧ (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ R t ω i)) ∧
  (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, 0 < R t ω i) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, R t ω i = R 0 ω i +
    ∫ s in Set.Iic t, radiiDrift (vInf s ω) (R s ω i) ∂nnvolume) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, vInf t ω =
      vInf 0 ω + hW.localItoIntegral (fun s _ ↦ (Set.Iic T).indicator (fun _ ↦ α ^ (-4 / 3 : ℝ) *
        c₀) s) t ω + ∫ s in Set.Iic t, meanFieldDrift α (R s ω) (vInf s ω) ∂nnvolume) := by
  have hae := ae_localItoIntegral_indicator_Iic_const hW hc (α ^ (-4 / 3 : ℝ) * c₀) T
  rw [solvesReducedNoiseSDE_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  filter_upwards [h, hae] with ω hω hito t ht
  · rw [hito t ht]; exact hω t ht
  · rw [← hito t ht]; exact hω t ht
/-- **Zero-volatility reduction**: for `σ = 0`, almost every trajectory solves the ODE system. -/
theorem solvesDeterministicRadiiODE_of_solvesFirstOrderStochasticSystem_zero {I : ℕ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {α : ℝ}
    {xc : Fin I → EuclideanSpace ℝ (Fin 3)} {R : ℝ≥0 → Ω → Fin I → ℝ} {vInf : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} (hsol : SolvesFirstOrderStochasticSystem hW α 0 xc R vInf T) {R₀ : Fin I → ℝ}
    {vInf₀ : ℝ} (hR₀ : ∀ᵐ ω ∂P, R 0 ω = R₀) (hv₀ : ∀ᵐ ω ∂P, vInf 0 ω = vInf₀) :
    ∀ᵐ ω ∂P, R 0 ω = R₀ ∧ vInf 0 ω = vInf₀ ∧ SolvesDeterministicRadiiODE α
      (fun t : ℝ ↦ R t.toNNReal ω) (fun t : ℝ ↦ vInf t.toNNReal ω) (T : ℝ) := by
  obtain ⟨_, hT, _, _, hv_cont, hR_cont, hpos, _, hR_eq, hv_eq⟩ :=
    solvesFirstOrderStochasticSystem_iff.mp hsol
  let H₀ : ℝ≥0 → Ω → ℝ := fun s ω' ↦ (Set.Iic T).indicator
    (fun _ ↦ α ^ (-4 / 3 : ℝ) * exteriorVolatilityIntegral (0 : ℝ → ℝ) xc (R s ω')) s
  have hloc : hW.localItoIntegral H₀ ≡ᵐ[P] 0 :=
    (show H₀ = 0 by ext s ω'; simp [H₀, exteriorVolatilityIntegral_def]) ▸
      hW.localItoIntegral_zero_indist hc
  filter_upwards [hv_cont, ae_all_iff.mpr hR_cont, hpos, hR_eq, hv_eq, hloc, hR₀, hv₀]
    with ω hc_v hc_R hpos_ω hR_ω hv_ω hloc_ω hR0_ω hv0_ω
  have hpos_r : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ i, 0 < R t.toNNReal ω i := fun t ht i ↦
    hpos_ω t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) i
  have hcR := fun i ↦ ((hc_R i).comp continuous_real_toNNReal).continuousOn (s := Set.Icc 0 (T : ℝ))
  have hcv := (hc_v.comp continuous_real_toNNReal).continuousOn (s := Set.Icc 0 (T : ℝ))
  refine ⟨hR0_ω, hv0_ω, solvesDeterministicRadiiODE_iff.mpr ⟨NNReal.coe_pos.mpr hT, hpos_r,
    fun t ht ↦ hasDerivWithinAt_of_integral_Icc (continuousOn_meanFieldDrift hcR hcv) ht
      fun s hs ↦ ?_, fun i t ht ↦ hasDerivWithinAt_of_integral_Icc
        (continuousOn_radiiDrift (fun s hs ↦ hpos_r s hs i) (hcR i) hcv) ht fun s hs ↦ ?_⟩⟩
  · have h1 := hv_ω s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    have h0 : hW.localItoIntegral H₀ s.toNNReal ω = 0 := hloc_ω s.toNNReal
    change vInf s.toNNReal ω = vInf 0 ω + hW.localItoIntegral H₀ s.toNNReal ω + _ at h1
    rw [h0, add_zero, integral_Iic_nnvolume_eq_intervalIntegral, Real.coe_toNNReal s hs.1] at h1
    simpa [Real.toNNReal_zero] using h1
  · simpa [integral_Iic_nnvolume_eq_intervalIntegral, Real.coe_toNNReal s hs.1,
      Real.toNNReal_zero] using hR_ω s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) i
/-- Almost sure agreement of `σ = 0` solutions with `SolvesDeterministicRadiiODE`. -/
theorem ae_eqOn_deterministic_of_solvesFirstOrderStochasticSystem_zero {I : ℕ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {α : ℝ}
    {xc : Fin I → EuclideanSpace ℝ (Fin 3)} {R : ℝ≥0 → Ω → Fin I → ℝ} {vInf : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} (hsol : SolvesFirstOrderStochasticSystem hW α 0 xc R vInf T)
    {Rdet : ℝ → Fin I → ℝ} {vInfdet : ℝ → ℝ} (hdet : SolvesDeterministicRadiiODE α Rdet vInfdet T)
    (hR₀ : ∀ᵐ ω ∂P, R 0 ω = Rdet 0) (hv₀ : ∀ᵐ ω ∂P, vInf 0 ω = vInfdet 0) :
    ∀ᵐ ω ∂P, Set.EqOn (fun t : ℝ ↦ R t.toNNReal ω) Rdet (Set.Icc 0 (T : ℝ)) ∧
      Set.EqOn (fun t : ℝ ↦ vInf t.toNNReal ω) vInfdet (Set.Icc 0 (T : ℝ)) := by
  have hα := (solvesFirstOrderStochasticSystem_iff.mp hsol).1
  filter_upwards [solvesDeterministicRadiiODE_of_solvesFirstOrderStochasticSystem_zero hW hc hsol
    hR₀ hv₀] with ω ⟨hR0_ω, hv0_ω, hode_ω⟩ using eqOn_of_solvesDeterministicRadiiODE hα hode_ω hdet
      (by simpa [Real.toNNReal_zero] using hR0_ω) (by simpa [Real.toNNReal_zero] using hv0_ω)
end FilteredProcess

/-- Pathwise solution predicate on `Set.Icc 0 τ` (`0 < α`, `0 < τ`) for the reduced SDE. -/
def SolvesPathwiseReducedSDE {I : ℕ} (α c₀ : ℝ) (w : ℝ → ℝ) (R : ℝ → Fin I → ℝ) (vInf : ℝ → ℝ)
    (τ : ℝ) : Prop :=
  0 < α ∧ 0 < τ ∧ (∀ t ∈ Set.Icc 0 τ, ∀ i, 0 < R t i) ∧ ContinuousOn vInf (Set.Icc 0 τ) ∧
  (∀ i, ContinuousOn (fun t ↦ R t i) (Set.Icc 0 τ)) ∧
  (∀ t ∈ Set.Icc 0 τ, ∀ i, R t i = R 0 i + ∫ s in (0 : ℝ)..t, radiiDrift (vInf s) (R s i)) ∧
  (∀ t ∈ Set.Icc 0 τ, vInf t = vInf 0 + α ^ (-4 / 3 : ℝ) * c₀ * (w t - w 0) +
    ∫ s in (0 : ℝ)..t, meanFieldDrift α (R s) (vInf s))
@[simp, grind =]
theorem solvesPathwiseReducedSDE_iff {I : ℕ} {α c₀ : ℝ} {w : ℝ → ℝ} {R : ℝ → Fin I → ℝ}
    {vInf : ℝ → ℝ} {τ : ℝ} : SolvesPathwiseReducedSDE α c₀ w R vInf τ ↔
  0 < α ∧ 0 < τ ∧ (∀ t ∈ Set.Icc 0 τ, ∀ i, 0 < R t i) ∧ ContinuousOn vInf (Set.Icc 0 τ) ∧
  (∀ i, ContinuousOn (fun t ↦ R t i) (Set.Icc 0 τ)) ∧
  (∀ t ∈ Set.Icc 0 τ, ∀ i, R t i = R 0 i + ∫ s in (0 : ℝ)..t, radiiDrift (vInf s) (R s i)) ∧
  (∀ t ∈ Set.Icc 0 τ, vInf t = vInf 0 + α ^ (-4 / 3 : ℝ) * c₀ * (w t - w 0) +
    ∫ s in (0 : ℝ)..t, meanFieldDrift α (R s) (vInf s)) := (Iff.rfl)
/-- Almost every sample path of `SolvesReducedNoiseSDE` solves `SolvesPathwiseReducedSDE`. -/
theorem solvesPathwiseReducedSDE_of_solvesReducedNoiseSDE {I : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {α c₀ : ℝ}
    {R : ℝ≥0 → Ω → Fin I → ℝ} {vInf : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hsol : SolvesReducedNoiseSDE ℱ W P α c₀ R vInf T) : ∀ᵐ ω ∂P, SolvesPathwiseReducedSDE α c₀
      (fun t ↦ W t.toNNReal ω) (fun t ↦ R t.toNNReal ω) (fun t ↦ vInf t.toNNReal ω) (T : ℝ) := by
  obtain ⟨hα, hT, _, _, hv_cont, hR_cont, hpos, hR_eq, hv_eq⟩ := solvesReducedNoiseSDE_iff.mp hsol
  filter_upwards [hv_cont, ae_all_iff.mpr hR_cont, hpos, hR_eq, hv_eq]
    with ω hc_v hc_R hpos_ω hR_ω hv_ω
  refine solvesPathwiseReducedSDE_iff.mpr ⟨hα, NNReal.coe_pos.mpr hT,
    fun t ht i ↦ hpos_ω t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) i,
    (hc_v.comp continuous_real_toNNReal).continuousOn,
    fun i ↦ ((hc_R i).comp continuous_real_toNNReal).continuousOn,
    fun t ht i ↦ by simpa [integral_Iic_nnvolume_eq_intervalIntegral, Real.coe_toNNReal t ht.1,
      Real.toNNReal_zero] using hR_ω t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) i,
    fun t ht ↦ by simpa [integral_Iic_nnvolume_eq_intervalIntegral, Real.coe_toNNReal t ht.1,
      Real.toNNReal_zero] using hv_ω t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)⟩
private def autonomousField {I : ℕ} (α : ℝ) (p : ℝ × (Fin I → ℝ)) : ℝ × (Fin I → ℝ) :=
  (meanFieldDrift α p.2 p.1, fun i ↦ radiiDrift p.1 (p.2 i))
private def shiftedVectorField {I : ℕ} (α c₀ : ℝ) (w : ℝ → ℝ) (t : ℝ) (p : ℝ × (Fin I → ℝ)) :
    ℝ × (Fin I → ℝ) := autonomousField α (p.1 + α ^ (-4 / 3 : ℝ) * c₀ * (w t - w 0), p.2)
private lemma continuous_shiftedVectorField_eval {I : ℕ} (α c₀ : ℝ) {w : ℝ → ℝ} (hw : Continuous w)
    (p : ℝ × (Fin I → ℝ)) : Continuous (fun t ↦ shiftedVectorField α c₀ w t p) := by
  have hv : Continuous (fun t ↦ p.1 + α ^ (-4 / 3 : ℝ) * c₀ * (w t - w 0)) :=
    continuous_const.add (continuous_const.mul (hw.sub continuous_const))
  refine Continuous.prodMk (by
      change Continuous fun t ↦ meanFieldDrift α p.2 (p.1 + α ^ (-4 / 3 : ℝ) * c₀ * (w t - w 0))
      simp_rw [meanFieldDrift_def]; exact continuous_const.mul
        (continuous_finsetSum Finset.univ fun _ _ ↦ continuous_const.sub (continuous_const.mul hv)))
    (continuous_pi fun i ↦ by
      change Continuous fun t ↦ radiiDrift (p.1 + α ^ (-4 / 3 : ℝ) * c₀ * (w t - w 0)) (p.2 i)
      simp_rw [radiiDrift_def]; exact (hv.div_const _).sub continuous_const)
private lemma eq_add_integral_of_hasDerivWithinAt_Icc {g f : ℝ → ℝ} {τ : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 τ)) (hf : ContinuousOn f (Set.Icc 0 τ))
    (hd : ∀ s ∈ Set.Icc 0 τ, HasDerivWithinAt g (f s) (Set.Icc 0 τ) s) {t : ℝ}
    (ht : t ∈ Set.Icc 0 τ) : g t = g 0 + ∫ s in (0 : ℝ)..t, f s := by
  have hf_int : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((hf.mono (Set.Icc_subset_Icc_right ht.2)).integrableOn_Icc)
  linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hg.mono (Set.Icc_subset_Icc_right ht.2)) (fun s hs ↦ (hd s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
      |>.hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))) hf_int]
/-- **Additive-noise shift equivalence** between `SolvesPathwiseReducedSDE` and the shifted ODE. -/
theorem solvesPathwiseReducedSDE_iff_shiftedODE {I : ℕ} {α c₀ τ : ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    {R : ℝ → Fin I → ℝ} {vInf : ℝ → ℝ} : SolvesPathwiseReducedSDE α c₀ w R vInf τ ↔
      0 < α ∧ 0 < τ ∧ (∀ t ∈ Set.Icc 0 τ, ∀ i, 0 < R t i) ∧ ∀ t ∈ Set.Icc 0 τ, HasDerivWithinAt
        (fun s ↦ (vInf s - α ^ (-4 / 3 : ℝ) * c₀ * (w s - w 0), R s))
        (meanFieldDrift α (R t) (vInf t), fun i ↦ radiiDrift (vInf t) (R t i)) (Set.Icc 0 τ) t := by
  let shift : ℝ → ℝ := fun s ↦ α ^ (-4 / 3 : ℝ) * c₀ * (w s - w 0)
  rw [solvesPathwiseReducedSDE_iff]
  refine ⟨fun ⟨hα, hτ, hpos, hv_cont, hR_cont, hR_eq, hv_eq⟩ ↦ ⟨hα, hτ, hpos, fun t ht ↦
      (hasDerivWithinAt_of_integral_Icc (continuousOn_meanFieldDrift hR_cont hv_cont) ht
        fun s hs ↦ by rw [sub_self, mul_zero, sub_zero, hv_eq s hs]; ring).prodMk
      (hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_of_integral_Icc
        (continuousOn_radiiDrift (fun s hs ↦ hpos s hs i) (hR_cont i) hv_cont) ht
        fun s hs ↦ hR_eq s hs i)⟩, fun ⟨hα, hτ, hpos, hderiv⟩ ↦ ?_⟩
  have hγ_cont := HasDerivWithinAt.continuousOn hderiv
  have hu_cont : ContinuousOn (fun s ↦ vInf s - shift s) (Set.Icc 0 τ) :=
    continuousOn_fst.comp hγ_cont (Set.mapsTo_univ _ _)
  have hv_cont : ContinuousOn vInf (Set.Icc 0 τ) :=
    (show vInf = (fun s ↦ vInf s - shift s) + shift by ext s; simp) ▸
      hu_cont.add (continuous_const.mul (hw.sub continuous_const)).continuousOn
  have hR_cont : ∀ i, ContinuousOn (fun s ↦ R s i) (Set.Icc 0 τ) := fun i ↦
    (continuous_apply i).comp_continuousOn (continuousOn_snd.comp hγ_cont (Set.mapsTo_univ _ _))
  refine ⟨hα, hτ, hpos, hv_cont, hR_cont, fun t ht i ↦ eq_add_integral_of_hasDerivWithinAt_Icc
      (hR_cont i) (continuousOn_radiiDrift (fun s hs ↦ hpos s hs i) (hR_cont i) hv_cont)
      (fun s hs ↦ ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin I → ℝ))).hasFDerivAt.comp_hasDerivWithinAt s
        (hderiv s hs)) ht, fun t ht ↦ ?_⟩
  have hsub := eq_add_integral_of_hasDerivWithinAt_Icc hu_cont
    (continuousOn_meanFieldDrift hR_cont hv_cont) (fun s hs ↦
      (ContinuousLinearMap.fst ℝ ℝ (Fin I → ℝ)).hasFDerivAt.comp_hasDerivWithinAt s (hderiv s hs))
    ht
  dsimp only [shift] at hsub ⊢; linarith
private def boundedRadiiDomain (I : ℕ) (M δ : ℝ) : Set (ℝ × (Fin I → ℝ)) :=
  {p | ‖p‖ ≤ M ∧ ∀ i, δ ≤ p.2 i}
private lemma exists_pos_min_coord {I : ℕ} {v : Fin I → ℝ} (hv : ∀ i, 0 < v i) :
    ∃ m > 0, ∀ i, m ≤ v i := by
  by_cases hI : 0 < I
  · exact ⟨Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hI⟩⟩) v,
      (Finset.lt_inf'_iff _).mpr fun i _ ↦ hv i, fun i ↦ Finset.inf'_le v (Finset.mem_univ i)⟩
  · exact ⟨1, zero_lt_one, fun i ↦ absurd (lt_of_le_of_lt (Nat.zero_le i.1) i.2) hI⟩
private lemma exists_lipschitzOnWith_shiftedVectorField {I : ℕ} (α c₀ : ℝ) {w : ℝ → ℝ}
    (hw : Continuous w) {M δ T : ℝ} (hδ : 0 < δ) : ∃ K : ℝ≥0, ∀ t ∈ Set.Icc (0 : ℝ) T,
      LipschitzOnWith K (shiftedVectorField α c₀ w t) (boundedRadiiDomain I M δ) := by
  let shift : ℝ → ℝ := fun t ↦ α ^ (-4 / 3 : ℝ) * c₀ * (w t - w 0)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) T)
    (continuous_const.mul (hw.sub continuous_const) : Continuous shift).continuousOn
  let N : ℝ := max 0 M + max 0 B
  let S : Set (ℝ × (Fin I → ℝ)) := closedBall (0 : ℝ) N ×ˢ Set.pi Set.univ fun _ ↦ Set.Icc δ N
  have hfst := (ContinuousLinearMap.fst ℝ ℝ (Fin I → ℝ)).contDiff.contDiffOn (n := 1) (s := S)
  have hproj := fun i ↦ ((ContinuousLinearMap.proj (R := ℝ) i).comp
    (ContinuousLinearMap.snd ℝ ℝ (Fin I → ℝ))).contDiff.contDiffOn (n := 1) (s := S)
  have hne : ∀ i, ∀ p ∈ S, p.2 i ≠ 0 := fun i p hp ↦ (lt_of_lt_of_le hδ (hp.2 i trivial).1).ne'
  have hcd₁ : ContDiffOn ℝ 1 (fun p : ℝ × (Fin I → ℝ) ↦ meanFieldDrift α p.2 p.1) S := by
    simp_rw [meanFieldDrift_def]
    exact contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ contDiffOn_const.sub ((hproj i).mul hfst))
  have hcd : ContDiffOn ℝ 1 (autonomousField α) S := hcd₁.prodMk (contDiffOn_pi.mpr fun i ↦ by
    change ContDiffOn ℝ 1 (fun p : ℝ × (Fin I → ℝ) ↦ radiiDrift p.1 (p.2 i)) S
    simp_rw [radiiDrift_def]; exact (hfst.div (hproj i) (hne i)).sub
      (contDiffOn_const.div ((hproj i).pow 2) fun p hp ↦ pow_ne_zero 2 (hne i p hp)))
  obtain ⟨K, hLipF⟩ := hcd.exists_lipschitzOnWith one_ne_zero
    ((convex_closedBall 0 N).prod (convex_pi fun _ _ ↦ convex_Icc δ N))
    ((isCompact_closedBall 0 N).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  refine ⟨K, fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
  have hmem : ∀ {r : ℝ × (Fin I → ℝ)}, r ∈ boundedRadiiDomain I M δ → (r.1 + shift t, r.2) ∈ S :=
    fun {r} hr ↦ ⟨mem_closedBall_zero_iff.mpr ((abs_add_le r.1 (shift t)).trans (add_le_add
      (((norm_fst_le r).trans hr.1).trans (le_max_right 0 M)) ((Real.norm_eq_abs _).symm.trans_le
        ((hB t ht).trans (le_max_right 0 B))))), fun i _ ↦ ⟨hr.2 i,
          (((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
            ((norm_le_pi_norm r.2 i).trans ((norm_snd_le r).trans hr.1)))).trans
              (le_max_right 0 M)).trans (le_add_of_nonneg_right (le_max_left 0 B))⟩⟩
  simpa [shiftedVectorField, Prod.dist_eq, dist_add_right] using
    hLipF.dist_le_mul (p.1 + shift t, p.2) (hmem hp) (q.1 + shift t, q.2) (hmem hq)
/-- **Pathwise local Picard–Lindelöf existence** for `SolvesPathwiseReducedSDE`. -/
theorem exists_solvesPathwiseReducedSDE {I : ℕ} {α : ℝ} (hα : 0 < α) {w : ℝ → ℝ} (hw : Continuous w)
    {R₀ : Fin I → ℝ} (hR₀ : ∀ i, 0 < R₀ i) (vInf₀ c₀ : ℝ) : ∃ τ > 0, ∃ R : ℝ → Fin I → ℝ,
      ∃ vInf : ℝ → ℝ, R 0 = R₀ ∧ vInf 0 = vInf₀ ∧ SolvesPathwiseReducedSDE α c₀ w R vInf τ := by
  let shift : ℝ → ℝ := fun t ↦ α ^ (-4 / 3 : ℝ) * c₀ * (w t - w 0)
  let x₀ : ℝ × (Fin I → ℝ) := (vInf₀, R₀)
  obtain ⟨rMin, hrMin_pos, hrMin_le⟩ := exists_pos_min_coord hR₀
  let δ : ℝ := rMin / 2; have hδ : 0 < δ := half_pos hrMin_pos
  let a : ℝ≥0 := δ.toNNReal; have ha : (a : ℝ) = δ := Real.coe_toNNReal δ hδ.le
  have hsub : closedBall x₀ a ⊆ boundedRadiiDomain I (‖x₀‖ + δ) δ := fun p hp ↦ by
    rw [mem_closedBall, dist_eq_norm, ha] at hp
    refine ⟨(norm_le_norm_sub_add p x₀).trans (by linarith), fun i ↦ ?_⟩
    have hi := ((norm_le_pi_norm (p.2 - R₀) i).trans (norm_snd_le (p - x₀))).trans hp
    rw [Pi.sub_apply, Real.norm_eq_abs] at hi
    linarith [(abs_le.mp hi).1, hrMin_le i, show δ = rMin / 2 from rfl]
  obtain ⟨K, hLip⟩ := exists_lipschitzOnWith_shiftedVectorField α c₀ hw (M := ‖x₀‖ + δ) (T := 1) hδ
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) (continuous_shiftedVectorField_eval α c₀ hw x₀).continuousOn
  let L : ℝ≥0 := ((K : ℝ) * δ + max 0 L₀).toNNReal; let τ : ℝ := min 1 (δ / ((L : ℝ) + 1))
  have hτ : 0 < τ := lt_min zero_lt_one (div_pos hδ (by positivity))
  have hI1 : Set.Icc (0 : ℝ) τ ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right (min_le_left _ _)
  have hPL : IsPicardLindelof (shiftedVectorField α c₀ w) ⟨0, ⟨le_rfl, hτ.le⟩⟩ x₀ a 0 L K :=
    { lipschitzOnWith := fun t ht ↦ (hLip t (hI1 ht)).mono hsub
      continuousOn := fun p _ ↦ (continuous_shiftedVectorField_eval α c₀ hw p).continuousOn
      norm_le := fun t ht p hp ↦ by
        rw [Real.coe_toNNReal _ (by positivity)]
        have hdist := ((hLip t (hI1 ht)).mono hsub).dist_le_mul p hp x₀ (mem_closedBall_self a.2)
        rw [dist_eq_norm, dist_eq_norm] at hdist
        have hp' : ‖p - x₀‖ ≤ δ := by simpa [mem_closedBall, dist_eq_norm, ha] using hp
        exact (norm_le_norm_sub_add _ (shiftedVectorField α c₀ w t x₀)).trans (add_le_add
          (hdist.trans (mul_le_mul_of_nonneg_left hp' K.2))
          ((hL₀ t (hI1 ht)).trans (le_max_right 0 _)))
      mul_max_le := by
        simp only [NNReal.coe_zero, sub_zero, max_eq_left hτ.le, ha]
        calc (L : ℝ) * τ ≤ (L : ℝ) * (δ / ((L : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (min_le_right 1 _) L.2
          _ = ((L : ℝ) / ((L : ℝ) + 1)) * δ := by ring
          _ ≤ 1 * δ := by gcongr; rw [div_le_one (by positivity)]; linarith
          _ = δ := one_mul δ }
  obtain ⟨γ, hγ0, hγderiv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (((hγderiv 0 ⟨le_rfl, hτ.le⟩)
    |>.continuousWithinAt).preimage_mem_nhdsWithin (hγ0.symm ▸ Metric.ball_mem_nhds x₀ hδ))
  let τ' : ℝ := min τ (ε / 2); have hτ' : 0 < τ' := lt_min hτ (half_pos hε)
  have hsub' : Set.Icc 0 τ' ⊆ Set.Icc 0 τ := Set.Icc_subset_Icc_right (min_le_left _ _)
  refine ⟨τ', hτ', fun t ↦ (γ t).2, fun t ↦ (γ t).1 + shift t, congrArg Prod.snd hγ0,
    by dsimp only [shift]; rw [congrArg Prod.fst hγ0, sub_self, mul_zero, add_zero],
    (solvesPathwiseReducedSDE_iff_shiftedODE hw).mpr ⟨hα, hτ', fun t ht i ↦ ?_, fun t ht ↦ ?_⟩⟩
  · have ht_b : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (ht.2.trans (min_le_right τ (ε / 2))) (half_lt_self hε)
    exact lt_of_lt_of_le hδ
      ((hsub ((ball_subset_closedBall.trans (by rw [ha, hγ0])) (hball ⟨ht_b, hsub' ht⟩))).2 i)
  · have heq : (fun s ↦ ((γ s).1 + shift s - shift s, (γ s).2)) = γ := by ext s <;> simp
    simpa only [shift, heq, shiftedVectorField, autonomousField] using
      (hγderiv t (hsub' ht)).mono hsub'
/-- **Pathwise interval uniqueness** for `SolvesPathwiseReducedSDE` on `Set.Icc 0 T`. -/
theorem eqOn_of_solvesPathwiseReducedSDE {I : ℕ} {α c₀ T : ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    {R₁ R₂ : ℝ → Fin I → ℝ} {vInf₁ vInf₂ : ℝ → ℝ}
    (hsol₁ : SolvesPathwiseReducedSDE α c₀ w R₁ vInf₁ T)
    (hsol₂ : SolvesPathwiseReducedSDE α c₀ w R₂ vInf₂ T)
    (hR₀ : R₁ 0 = R₂ 0) (hv₀ : vInf₁ 0 = vInf₂ 0) :
    Set.EqOn R₁ R₂ (Set.Icc 0 T) ∧ Set.EqOn vInf₁ vInf₂ (Set.Icc 0 T) := by
  obtain ⟨_, hT_pos, hpos₁, hd₁⟩ := (solvesPathwiseReducedSDE_iff_shiftedODE hw).mp hsol₁
  obtain ⟨_, _, hpos₂, hd₂⟩ := (solvesPathwiseReducedSDE_iff_shiftedODE hw).mp hsol₂
  let shift : ℝ → ℝ := fun t ↦ α ^ (-4 / 3 : ℝ) * c₀ * (w t - w 0)
  let γ₁ : ℝ → ℝ × (Fin I → ℝ) := fun t ↦ (vInf₁ t - shift t, R₁ t)
  let γ₂ : ℝ → ℝ × (Fin I → ℝ) := fun t ↦ (vInf₂ t - shift t, R₂ t)
  have hc₁ := HasDerivWithinAt.continuousOn hd₁; have hc₂ := HasDerivWithinAt.continuousOn hd₂
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂
  have hex_min : ∀ i : Fin I, ∃ m > 0, ∀ t ∈ Set.Icc 0 T, m ≤ R₁ t i ∧ m ≤ R₂ t i := fun i ↦ by
    have hp : Continuous fun p : ℝ × (Fin I → ℝ) ↦ p.2 i := (continuous_apply i).comp continuous_snd
    obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT_pos.le⟩
      ((hp.comp_continuousOn hc₁).inf (hp.comp_continuousOn hc₂))
    exact ⟨min (R₁ tm i) (R₂ tm i), lt_min (hpos₁ tm htm i) (hpos₂ tm htm i), fun t ht ↦
      ⟨(hmin ht).trans (min_le_left _ _), (hmin ht).trans (min_le_right _ _)⟩⟩
  choose mVal hm_pos hm_le using hex_min; obtain ⟨δ, hδ, hδ_le⟩ := exists_pos_min_coord hm_pos
  obtain ⟨K, hLip⟩ := exists_lipschitzOnWith_shiftedVectorField α c₀ hw (M := max M₁ M₂) (T := T) hδ
  have heq : Set.EqOn γ₁ γ₂ (Set.Icc 0 T) :=
    ODE_solution_unique_of_mem_Icc_right (K := K) (s := fun _ ↦ boundedRadiiDomain I (max M₁ M₂) δ)
      (fun t ht ↦ hLip t ⟨ht.1, ht.2.le⟩) hc₁ (fun t ht ↦ by
        simpa [γ₁, shiftedVectorField, autonomousField, shift] using (hd₁ t ⟨ht.1, ht.2.le⟩)
          |>.mono_of_mem_nhdsWithin (mem_of_superset (Ico_mem_nhdsGE ht.2) fun _ hu ↦
            ⟨ht.1.trans hu.1, hu.2.le⟩))
      (fun t ht ↦ ⟨(hM₁ t ⟨ht.1, ht.2.le⟩).trans (le_max_left M₁ M₂),
        fun i ↦ (hδ_le i).trans (hm_le i t ⟨ht.1, ht.2.le⟩).1⟩) hc₂ (fun t ht ↦ by
        simpa [γ₂, shiftedVectorField, autonomousField, shift] using (hd₂ t ⟨ht.1, ht.2.le⟩)
          |>.mono_of_mem_nhdsWithin (mem_of_superset (Ico_mem_nhdsGE ht.2) fun _ hu ↦
            ⟨ht.1.trans hu.1, hu.2.le⟩))
      (fun t ht ↦ ⟨(hM₂ t ⟨ht.1, ht.2.le⟩).trans (le_max_right M₁ M₂),
        fun i ↦ (hδ_le i).trans (hm_le i t ⟨ht.1, ht.2.le⟩).2⟩)
      (Prod.ext (by dsimp only [γ₁, γ₂]; rw [hv₀]) hR₀)
  refine ⟨fun t ht ↦ congrArg Prod.snd (heq ht), fun t ht ↦ ?_⟩
  have hfst := congrArg Prod.fst (heq ht); dsimp only [γ₁, γ₂] at hfst; linarith

/-! ### Single-Sphere Stochastic Non-Stationarity and Inhabitation Benchmarks -/

section SingleSphereBenchmarks
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
/-- **Single-sphere stochastic non-stationarity** for `SolvesReducedNoiseSDE` (`c₀ ≠ 0`). -/
theorem not_exists_solvesReducedNoiseSDE_const_radius (hW : IsFilteredPreBrownianReal ℱ W P)
    {α c₀ r₀ : ℝ} (hc₀ : c₀ ≠ 0) {T : ℝ≥0} :
    ¬ ∃ vInf : ℝ≥0 → Ω → ℝ, SolvesReducedNoiseSDE ℱ W P α c₀ (fun _ _ (_ : Fin 1) ↦ r₀) vInf T := by
  rintro ⟨vInf, hsol⟩
  obtain ⟨hα, hT, _, _, hv_cont, _, hpos, hR_eq, hv_eq⟩ := solvesReducedNoiseSDE_iff.mp hsol
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨_, hpos₀⟩ := hpos.exists; have hr₀ : 0 < r₀ := hpos₀ 0 (zero_le : (0 : ℝ≥0) ≤ T) 0
  have hW_zero : ∀ᵐ ω ∂P, W T ω - W 0 ω = 0 := by
    filter_upwards [hv_cont, hR_eq, hv_eq] with ω hc_v hR_ω hv_ω
    let f : ℝ → ℝ := fun s ↦ radiiDrift (vInf s.toNNReal ω) r₀
    have hf_cont : ContinuousOn f (Set.Icc 0 (T : ℝ)) :=
      continuousOn_radiiDrift (fun _ _ ↦ hr₀) continuousOn_const
        (hc_v.comp continuous_real_toNNReal).continuousOn
    have hv_const : ∀ t ≤ T, vInf t ω = 1 / r₀ := fun t ht ↦ by
      have ht_m : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
      have hUD := uniqueDiffOn_Icc (NNReal.coe_pos.mpr hT) _ ht_m
      have hFTC := hasDerivWithinAt_of_integral_Icc (g := fun _ ↦ (0 : ℝ)) hf_cont ht_m
        fun s hs ↦ by
          have h1 := hR_ω s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) 0
          rw [integral_Iic_nnvolume_eq_intervalIntegral, Real.coe_toNNReal s hs.1] at h1; linarith
      have hft : f (t : ℝ) = 0 := by
        rw [← hFTC.derivWithin hUD, (hasDerivWithinAt_const _ _ 0).derivWithin hUD]
      dsimp only [f] at hft; rw [Real.toNNReal_coe, radiiDrift_def] at hft
      have hr₀_ne := hr₀.ne'; field_simp at hft ⊢; linarith
    have hmf_zero : ∫ s in Set.Iic T, meanFieldDrift α (fun _ : Fin 1 ↦ r₀) (vInf s ω) ∂nnvolume =
        0 := setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      have hr₀_ne := hr₀.ne'; rw [meanFieldDrift_def, Fin.sum_univ_one, hv_const s hs]
      field_simp; ring
    have hT_eq := hv_ω T le_rfl
    rw [hv_const T le_rfl, hv_const 0 (zero_le : (0 : ℝ≥0) ≤ T), hmf_zero, add_zero] at hT_eq
    exact (mul_eq_zero.mp (by linarith : α ^ (-4 / 3 : ℝ) * c₀ * (W T ω - W 0 ω) = 0)).resolve_left
      (mul_ne_zero (Real.rpow_pos_of_pos hα _).ne' hc₀)
  have hlaw := hW.hasLaw_sub_of_le (zero_le : (0 : ℝ≥0) ≤ T)
  have hmap0 : P ((W T - W 0) ⁻¹' {0}) = gaussianReal 0 (T - 0) {0} := by
    rw [← hlaw.map_eq,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0)]
  rw [(measure_congr (hW_zero.mono fun _ hω ↦ by simp [hω])).trans measure_univ,
    @measure_singleton _ _ (gaussianReal 0 (T - 0))
      (nullSingletonClass_gaussianReal (by rw [tsub_zero]; exact hT.ne')) 0] at hmap0
  exact one_ne_zero hmap0
/-- **Single-sphere stochastic non-stationarity** for `SolvesFirstOrderStochasticSystem`. -/
theorem not_exists_solvesFirstOrderStochasticSystem_const_radius
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {α : ℝ}
    {σ : ℝ → ℝ} {xc : Fin 1 → EuclideanSpace ℝ (Fin 3)} {r₀ : ℝ}
    (hc₀ : exteriorVolatilityIntegral σ xc (fun _ ↦ r₀) ≠ 0) {T : ℝ≥0} : ¬ ∃ vInf : ℝ≥0 → Ω → ℝ,
      SolvesFirstOrderStochasticSystem hW α σ xc (fun _ _ (_ : Fin 1) ↦ r₀) vInf T := by
  rintro ⟨vInf, hsol⟩
  obtain ⟨hα, hT, had_v, had_R, hv_c, hR_c, hpos, _, hR_eq, hv_eq⟩ :=
    solvesFirstOrderStochasticSystem_iff.mp hsol
  exact not_exists_solvesReducedNoiseSDE_const_radius hW hc₀ ⟨vInf,
    (solvesReducedNoiseSDE_iff_localItoIntegral hW hc α _ _ vInf T).mpr
      ⟨hα, hT, had_v, had_R, hv_c, hR_c, hpos, hR_eq, hv_eq⟩⟩
/-- **Zero-volatility stationary inhabitation** of `SolvesFirstOrderStochasticSystem`. -/
theorem solvesFirstOrderStochasticSystem_const_zero_volatility {I : ℕ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {α : ℝ}
    (hα : 0 < α) (xc : Fin I → EuclideanSpace ℝ (Fin 3)) {r₀ : ℝ} (hr₀ : 0 < r₀) {T : ℝ≥0}
    (hT : 0 < T) :
    SolvesFirstOrderStochasticSystem hW α 0 xc (fun _ _ _ ↦ r₀) (fun _ _ ↦ 1 / r₀) T := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hzero_fn : (fun s (_ : Ω) ↦ (Set.Iic T).indicator
      (fun _ ↦ α ^ (-4 / 3 : ℝ) * exteriorVolatilityIntegral (0 : ℝ → ℝ) xc (fun _ ↦ r₀)) s) =
      0 := by ext s ω; simp [exteriorVolatilityIntegral_def]
  refine solvesFirstOrderStochasticSystem_iff.mpr ⟨hα, hT,
    fun _ ↦ stronglyMeasurable_const.measurable, fun _ _ ↦ stronglyMeasurable_const.measurable,
    Filter.Eventually.of_forall fun _ ↦ continuous_const,
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ continuous_const,
    Filter.Eventually.of_forall fun _ _ _ _ ↦ hr₀, ?_, Filter.Eventually.of_forall fun _ _ _ _ ↦
      by rw [one_div, radiiDrift_inv_self hr₀.ne', integral_zero, add_zero], ?_⟩
  · rw [hzero_fn]; exact ((brownianIntegrable_const_iff (P := P)).mpr
      ⟨stronglyMeasurable_const, memLp_const 0⟩).locallyBrownianIntegrable
  · filter_upwards [hW.localItoIntegral_zero_indist hc] with ω hω t _
    have h0 : hW.localItoIntegral 0 t ω = 0 := hω t; have hr₀_ne := hr₀.ne'
    have hmf : (fun _ : ℝ≥0 ↦ meanFieldDrift α (fun _ : Fin I ↦ r₀) (1 / r₀)) = fun _ ↦ 0 := by
      ext _; rw [meanFieldDrift_def]
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦ by field_simp; ring)
    rw [hzero_fn, h0, hmf, integral_const, smul_zero, add_zero, add_zero]
end SingleSphereBenchmarks
/-- **Nonzero-noise single-sphere local pathwise inhabitation** (`I = 1`, `α = 100`). -/
theorem exists_solvesPathwiseReducedSDE_singleSphere {w : ℝ → ℝ} (hw : Continuous w) :
    IsMeanFieldScaled 100 ![(1 : ℝ)] ∧ ∃ τ > 0, ∃ R : ℝ → Fin 1 → ℝ, ∃ vInf : ℝ → ℝ,
      R 0 = ![(1 : ℝ)] ∧ vInf 0 = initialMeanField ![(1 : ℝ)] ∧
        SolvesPathwiseReducedSDE 100 1 w R vInf τ := by
  have hR₀ : ∀ i : Fin 1, 0 < ![(1 : ℝ)] i := fun i ↦ by fin_cases i; norm_num
  refine ⟨isMeanFieldScaled_iff.mpr ⟨by norm_num, hR₀, ?_⟩,
    exists_solvesPathwiseReducedSDE (by norm_num) hw hR₀ (initialMeanField ![(1 : ℝ)]) 1⟩
  have hsup : Finset.univ.sup' Finset.univ_nonempty ![(1 : ℝ)] = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i; norm_num)
      (Finset.le_sup' ![(1 : ℝ)] (Finset.mem_univ (0 : Fin 1)))
  rw [Nat.cast_one, one_mul, hsup]; exact Real.one_lt_rpow (by norm_num) (by norm_num)
end Papers.arxiv_2012_13432
end
