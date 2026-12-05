module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajan Puri, "Beta Critical for the
   Schrodinger Operator with Delta Potential", arXiv:2003.03475 (v1),
   https://arxiv.org/abs/2003.03475. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_03475.TwoDimRadial
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient

/-!
# 2D `H¹₀` Regularity and Weak Eigenfunction Verification

Exponential `L²` / `H¹` decay and polar integration-by-parts verification showing that
`twoDimCircleEigen a k` is a genuine weak `H¹₀({‖x‖ > 1})` eigenfunction of
`-Δ u - β δ_{1 + a} u = λ u` at coupling `β = trueCircleCoupling a k` and eigenvalue `λ = -k²`.

## Main declarations

* `Papers.arxiv_2003_03475.memLp_twoDimCircleEigen`,
  `Papers.arxiv_2003_03475.memLp_gradient_twoDimCircleEigen`:
  square-integrability of `twoDimCircleEigen a k` and `∇ (twoDimCircleEigen a k)` on
  `twoDimExterior`.
* `Papers.arxiv_2003_03475.integrableOn_polarCoord_of_measurable`,
  `Papers.arxiv_2003_03475.intervalIntegral_neg_pi_to_pi_eq_two_pi`,
  `Papers.arxiv_2003_03475.hasDerivAt_polarPoint_const_angle`:
  polar coordinate integration and radial-ray differentiation helpers on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2003_03475.isCircleDeltaDirichletEigen_twoDimCircleEigen`:
  full weak-form eigenfunction verification `IsCircleDeltaDirichletEigen` at
  `trueCircleCoupling a k` and `-(k ^ 2)`.

## Source correspondence

Corresponds to `beta_critical.tex` (`arXiv:2003.03475v1`),
Section 3.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Gradient InnerProductSpace Topology ContDiff Real

namespace Papers.arxiv_2003_03475

/-! ### Exponential `H¹` Decay -/

private lemma integrable_exp_neg_mul_abs_real {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ Real.exp (-c * |t|)) := by
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-c * |t|)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun t ht ↦ by rw [abs_of_pos ht]) measurableSet_Ioi
  have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-c * |t|)) (Set.Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg,
      (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff]
    simpa [Function.comp_def] using hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma memLp_exp_neg_mul_norm {k : ℝ} (hk : 0 < k) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-k * ‖x‖)) 2 volume := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hprod : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-k * |p.1|) * Real.exp (-k * |p.2|))
      volume := by
    rw [Measure.volume_eq_prod]
    exact (integrable_exp_neg_mul_abs_real hk).mul_prod (integrable_exp_neg_mul_abs_real hk)
  have heuc : Integrable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-k * |x 0|) * Real.exp (-k * |x 1|))
      volume := by
    have hcomp : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Real.exp (-k * |x 0|) * Real.exp (-k * |x 1|)) =
        (fun p : ℝ × ℝ ↦ Real.exp (-k * |p.1|) * Real.exp (-k * |p.2|)) ∘ e := rfl
    rw [hcomp]
    exact he_mp.integrable_comp_of_integrable hprod
  refine heuc.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h0 : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 0
  have h1 : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 1
  nlinarith

/-- Square-integrability `MemLp (twoDimCircleEigen a k) 2 (volume.restrict twoDimExterior)`. -/
theorem memLp_twoDimCircleEigen {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    MemLp (twoDimCircleEigen a k) 2 (volume.restrict twoDimExterior) := by
  have ha1 : 0 < 1 + a := by linarith
  have hka : 0 < k * (1 + a) := mul_pos hk ha1
  have hKa : 0 < Real.besselK 0 (k * (1 + a)) := Real.besselK_pos 0 hka
  have hcont_in : ContinuousOn (radialCircleInner a k) (Set.Icc 1 (1 + a)) := fun r hr ↦
    (contDiffAt_radialCircleInner hk (by linarith [hr.1])).continuousAt.continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hcont_in.norm
  let C₁ : ℝ := max M₁ 0 * Real.exp (k * (1 + a))
  let C₂ : ℝ := √(2 / (k * (1 + a))) / Real.besselK 0 (k * (1 + a))
  have haesm : AEStronglyMeasurable (twoDimCircleEigen a k) (volume.restrict twoDimExterior) :=
    ((continuousOn_twoDimCircleEigen_closed ha hk).mono fun _ hx ↦
      mem_twoDimClosedExterior_iff.mpr (mem_twoDimExterior_iff.mp hx).le).aestronglyMeasurable
      isOpen_twoDimExterior.measurableSet
  refine (memLp_exp_neg_mul_norm hk).restrict twoDimExterior |>.of_le_mul
    (c := max C₁ C₂) haesm ?_
  refine ae_restrict_of_forall_mem isOpen_twoDimExterior.measurableSet fun x hx ↦ ?_
  rw [mem_twoDimExterior_iff] at hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, twoDimCircleEigen_apply]
  rcases le_or_gt ‖x‖ (1 + a) with hle | hgt
  · rw [radialCircleProfile_inner hle]
    have hbd : ‖radialCircleInner a k ‖x‖‖ ≤ max M₁ 0 :=
      (hM₁ ⟨‖x‖, ⟨hx.le, hle⟩, rfl⟩).trans (le_max_left _ _)
    have hexp : 1 ≤ Real.exp (k * (1 + a)) * Real.exp (-k * ‖x‖) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc ‖radialCircleInner a k ‖x‖‖
        ≤ max M₁ 0 * (Real.exp (k * (1 + a)) * Real.exp (-k * ‖x‖)) := by
          nlinarith [le_max_right M₁ 0]
      _ ≤ max C₁ C₂ * Real.exp (-k * ‖x‖) := by
          dsimp [C₁]; nlinarith [le_max_left C₁ C₂, Real.exp_pos (-k * ‖x‖)]
  · rw [radialCircleProfile_outer hgt, radialCircleOuter_apply, Real.norm_eq_abs,
      abs_div, abs_of_pos (Real.besselK_pos 0 (mul_pos hk (by linarith))), abs_of_pos hKa]
    have hk_le := Real.besselK_zero_le_sqrt_two_div_mul_exp_neg
      (mul_pos hk (by linarith : 0 < ‖x‖))
    have hsq_le : √(2 / (k * ‖x‖)) ≤ √(2 / (k * (1 + a))) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left zero_le_two hka (by nlinarith))
    have hnum : Real.besselK 0 (k * ‖x‖) ≤ √(2 / (k * (1 + a))) * Real.exp (-k * ‖x‖) := by
      simpa [neg_mul] using hk_le.trans (mul_le_mul_of_nonneg_right hsq_le (Real.exp_pos _).le)
    refine (div_le_div_of_nonneg_right hnum hKa.le).trans ?_
    dsimp [C₂]; rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.exp_pos _).le

/-- Square-integrability of the gradient
`MemLp (∇ (twoDimCircleEigen a k)) 2 (volume.restrict twoDimExterior)`. -/
theorem memLp_gradient_twoDimCircleEigen {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    MemLp (∇ (twoDimCircleEigen a k)) 2 (volume.restrict twoDimExterior) := by
  have hka : 0 < k * (1 + a) := mul_pos hk (by linarith)
  have hKa : 0 < Real.besselK 0 (k * (1 + a)) := Real.besselK_pos 0 hka
  let dIn : ℝ → ℝ := fun r ↦
    k * (Real.besselK 0 k * Real.besselI 1 (k * r) +
      Real.besselI 0 k * Real.besselK 1 (k * r)) / circleRadialDet a k
  have hdIn_cont : ContinuousOn dIn (Set.Icc 1 (1 + a)) := by
    have hI1 : Continuous (fun r : ℝ ↦ Real.besselI 1 (k * r)) :=
      (by simpa using (Real.contDiff_besselI_int 1).continuous : Continuous (Real.besselI 1)).comp
        (continuous_const.mul continuous_id)
    have hK1 : ContinuousOn (fun r : ℝ ↦ Real.besselK 1 (k * r)) (Set.Icc 1 (1 + a)) :=
      (Real.contDiffOn_besselK_Ioi 1).continuousOn.comp (continuous_const.mul
        continuous_id).continuousOn fun r hr ↦ mul_pos hk (by linarith [hr.1])
    exact (continuousOn_const.mul ((continuousOn_const.mul hI1.continuousOn).add
      (continuousOn_const.mul hK1))).div_const _
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hdIn_cont.norm
  let C₁ : ℝ := max M₁ 0 * Real.exp (k * (1 + a))
  let C_out : ℝ := k * √(2 * Real.pi / (k * (1 + a))) *
    Real.exp (1 / (2 * (k * (1 + a)))) / Real.besselK 0 (k * (1 + a))
  refine (memLp_exp_neg_mul_norm hk).restrict twoDimExterior |>.of_le_mul (c := max C₁ C_out)
    (TauCeti.measurable_gradient (twoDimCircleEigen a k)).aestronglyMeasurable ?_
  have hsphere : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂(volume.restrict twoDimExterior),
      x ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 + a) :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr
      (Measure.addHaar_sphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0 (1 + a)))
  filter_upwards [ae_restrict_mem isOpen_twoDimExterior.measurableSet, hsphere] with x hx hsph
  rw [mem_twoDimExterior_iff] at hx
  have hne_eq : ‖x‖ ≠ 1 + a := fun heq ↦
    hsph (by simpa [Metric.mem_sphere, dist_zero_right] using heq)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases lt_or_gt_of_ne hne_eq with hlt | hgt
  · have hxin : x ∈ twoDimInnerAnnulus a := mem_twoDimInnerAnnulus_iff.mpr ⟨hx, hlt⟩
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hgrad_eq : ∇ (twoDimCircleEigen a k) x = dIn ‖x‖ • (‖x‖⁻¹ • x) := by
      rw [(twoDimCircleEigen_eventuallyEq_inner hxin).gradient_eq]
      exact ((hasDerivAt_radialCircleInner hk (by linarith)).comp_hasGradientAt
        (hasGradientAt_norm_euclid hx0)).gradient
    have hnorm_grad : ‖∇ (twoDimCircleEigen a k) x‖ = ‖dIn ‖x‖‖ := by
      rw [hgrad_eq, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0), mul_one]
    have hbd : ‖dIn ‖x‖‖ ≤ max M₁ 0 := (hM₁ ⟨‖x‖, ⟨hx.le, hlt.le⟩, rfl⟩).trans (le_max_left _ _)
    have hexp : 1 ≤ Real.exp (k * (1 + a)) * Real.exp (-k * ‖x‖) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    rw [hnorm_grad]
    calc ‖dIn ‖x‖‖ ≤ max M₁ 0 * (Real.exp (k * (1 + a)) * Real.exp (-k * ‖x‖)) := by
          nlinarith [le_max_right M₁ 0]
      _ ≤ max C₁ C_out * Real.exp (-k * ‖x‖) := by
          dsimp [C₁]; nlinarith [le_max_left C₁ C_out, Real.exp_pos (-k * ‖x‖)]
  · have hxout : x ∈ twoDimOuterRegion a := mem_twoDimOuterRegion_iff.mpr hgt
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hgrad_eq : ∇ (twoDimCircleEigen a k) x =
        (-k * Real.besselK 1 (k * ‖x‖) / Real.besselK 0 (k * (1 + a))) • (‖x‖⁻¹ • x) := by
      rw [(twoDimCircleEigen_eventuallyEq_outer hxout).gradient_eq]
      exact ((hasDerivAt_radialCircleOuter hk (by linarith)).comp_hasGradientAt
        (hasGradientAt_norm_euclid hx0)).gradient
    have hnorm_grad : ‖∇ (twoDimCircleEigen a k) x‖ =
        k * Real.besselK 1 (k * ‖x‖) / Real.besselK 0 (k * (1 + a)) := by
      rw [hgrad_eq, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0), mul_one, Real.norm_eq_abs, abs_div,
        abs_of_pos hKa, abs_mul, abs_neg, abs_of_pos hk,
        abs_of_pos (Real.besselK_pos 1 (mul_pos hk (by linarith)))]
    have hk1_le := Real.besselK_le_sqrt_two_mul_pi_div_mul_exp 1
      (mul_pos hk (by linarith : 0 < ‖x‖))
    have hsq_le : √(2 * Real.pi / (k * ‖x‖)) ≤ √(2 * Real.pi / (k * (1 + a))) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hka (by nlinarith))
    have hexp_le : Real.exp (-(k * ‖x‖) + 1 ^ 2 / (2 * (k * ‖x‖))) ≤
        Real.exp (1 / (2 * (k * (1 + a)))) * Real.exp (-k * ‖x‖) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hdiv : 1 ^ 2 / (2 * (k * ‖x‖)) ≤ 1 / (2 * (k * (1 + a))) := by
        rw [one_pow]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      linarith
    have hnum : k * Real.besselK 1 (k * ‖x‖) ≤
        k * √(2 * Real.pi / (k * (1 + a))) * Real.exp (1 / (2 * (k * (1 + a)))) *
          Real.exp (-k * ‖x‖) := by
      calc k * Real.besselK 1 (k * ‖x‖)
          ≤ k * (√(2 * Real.pi / (k * (1 + a))) *
              (Real.exp (1 / (2 * (k * (1 + a)))) * Real.exp (-k * ‖x‖))) :=
            (mul_le_mul_of_nonneg_left hk1_le hk.le).trans
              (mul_le_mul_of_nonneg_left (mul_le_mul hsq_le hexp_le (Real.exp_pos _).le
                (Real.sqrt_nonneg _)) hk.le)
        _ = _ := by ring
    rw [hnorm_grad]
    refine (div_le_div_of_nonneg_right hnum hKa.le).trans ?_
    dsimp [C_out]; rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right C₁ C_out) (Real.exp_pos _).le

/-! ### Polar Integration by Parts and Weak PDE Verification -/

/-- Polar change-of-variables integrability and integral identity on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrableOn_polarCoord_of_measurable
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable f volume) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * f (MagneticSchrodinger.polarPoint p.1 p.2))
      polarCoord.target ∧
      ∫ x, f x =
        ∫ p in polarCoord.target, p.1 * f (MagneticSchrodinger.polarPoint p.1 p.2) := by
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow.symm).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      (volume_preserving_finTwoArrow ℝ).symm
  have he_polar : ∀ p : ℝ × ℝ,
      e (polarCoord.symm p) = MagneticSchrodinger.polarPoint p.1 p.2 := fun p ↦ by
    ext i; fin_cases i
    · simp [e, polarCoord_symm_apply, MagneticSchrodinger.polarPoint_apply_zero]
    · simp [e, polarCoord_symm_apply, MagneticSchrodinger.polarPoint_apply_one]
  have hcomp_int : Integrable (f ∘ e) volume :=
    (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hf_int
  have hint_eq : ∫ x, f x =
      ∫ p in polarCoord.target, p.1 * f (MagneticSchrodinger.polarPoint p.1 p.2) := by
    rw [← he_mp.integral_comp e.measurableEmbedding f]
    change ∫ q, (f ∘ e) q = _
    rw [← integral_comp_polarCoord_symm (f ∘ e)]
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p _ ↦ ?_
    simp only [Function.comp_apply, he_polar, smul_eq_mul]
  have haesm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ p.1 * f (MagneticSchrodinger.polarPoint p.1 p.2))
      (volume.restrict polarCoord.target) :=
    (continuous_fst.measurable.mul
      (hf_meas.comp MagneticSchrodinger.continuous_polarPoint.measurable)).aestronglyMeasurable
  have hfin : HasFiniteIntegral
      (fun p : ℝ × ℝ ↦ p.1 * f (MagneticSchrodinger.polarPoint p.1 p.2))
      (volume.restrict polarCoord.target) := by
    rw [HasFiniteIntegral]
    have hlin : ∫⁻ p in polarCoord.target, ‖p.1 * f (MagneticSchrodinger.polarPoint p.1 p.2)‖ₑ =
        ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • ‖(f ∘ e) (polarCoord.symm p)‖ₑ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
      rw [polarCoord_target] at hp
      rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_pos hp.1, smul_eq_mul,
        Function.comp_apply, he_polar]
    rw [hlin, lintegral_comp_polarCoord_symm (fun q ↦ ‖(f ∘ e) q‖ₑ)]
    exact hcomp_int.hasFiniteIntegral
  exact ⟨⟨haesm, hfin⟩, hint_eq⟩

/-- Equality of `(-π, π)` and `[0, 2π]` integrals for `(2π)`-periodic functions. -/
theorem intervalIntegral_neg_pi_to_pi_eq_two_pi {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, f θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using
    hf.intervalIntegral_add_eq (-Real.pi) 0

/-- Radial derivative along the ray `t ↦ polarPoint t θ`. -/
theorem hasDerivAt_polarPoint_const_angle (r θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ MagneticSchrodinger.polarPoint t θ)
      (MagneticSchrodinger.polarPoint 1 θ) r := by
  have heq : (fun t : ℝ ↦ MagneticSchrodinger.polarPoint t θ) =
      fun t : ℝ ↦ t • MagneticSchrodinger.polarPoint 1 θ := by
    ext t i; fin_cases i
    · simp [MagneticSchrodinger.polarPoint_apply_zero]
    · simp [MagneticSchrodinger.polarPoint_apply_one]
  rw [heq]; simpa using (hasDerivAt_id r).smul_const (MagneticSchrodinger.polarPoint 1 θ)

private lemma polarPoint_inv_smul {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    r⁻¹ • MagneticSchrodinger.polarPoint r θ = MagneticSchrodinger.polarPoint 1 θ := by
  ext i; fin_cases i
  · simp [MagneticSchrodinger.polarPoint_apply_zero, hr]
  · simp [MagneticSchrodinger.polarPoint_apply_one, hr]

private lemma integrable_inner_of_memLp {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (f x) (g x))

private lemma memLp_of_isExteriorAnnulusTestFn {a : ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : IsExteriorAnnulusTestFn a φ) :
    MemLp φ 2 (volume.restrict twoDimExterior) := by
  rw [isExteriorAnnulusTestFn_iff] at hφ
  obtain ⟨hφ_cont, _, ⟨R, _, hφ_R⟩, _, _, _⟩ := hφ
  let B : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∩ twoDimClosedExterior
  have hB_comp : IsCompact B :=
    (isCompact_closedBall 0 R).inter_right isClosed_twoDimClosedExterior
  have haesm_φ : AEStronglyMeasurable φ (volume.restrict twoDimExterior) :=
    (hφ_cont.mono fun _ hx ↦ mem_twoDimClosedExterior_iff.mpr
      (mem_twoDimExterior_iff.mp hx).le).aestronglyMeasurable isOpen_twoDimExterior.measurableSet
  rw [memLp_two_iff_integrable_sq haesm_φ]
  have h_sq_B : IntegrableOn (fun x ↦ φ x ^ 2) B :=
    ((hφ_cont.mono inter_subset_right).pow 2).integrableOn_compact hB_comp
  refine (h_sq_B.mono_set (inter_subset_left (t := twoDimExterior))).of_ae_sdiff_eq_zero
    isOpen_twoDimExterior.measurableSet.nullMeasurableSet (Eventually.of_forall fun x hx ↦ ?_)
  have hxr : R < ‖x‖ := by
    by_contra! hle
    exact hx.2 ⟨⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
      mem_twoDimClosedExterior_iff.mpr (mem_twoDimExterior_iff.mp hx.1).le⟩, hx.1⟩
  rw [hφ_R x hxr.le, sq, zero_mul]

private lemma measurableSet_openAnnulus (r₁ r₂ : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | r₁ < ‖x‖ ∧ ‖x‖ < r₂} :=
  ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).measurableSet

private lemma annulus_ibp_integrable_and_polar {r₁ r₂ k : ℝ} (hr₁ : 1 ≤ r₁)
    {u φ : EuclideanSpace ℝ (Fin 2) → ℝ} {g : ℝ → ℝ}
    (hu_eq : ∀ x : EuclideanSpace ℝ (Fin 2), r₁ < ‖x‖ → ‖x‖ < r₂ → u x = g ‖x‖)
    (hg_c2 : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) (r₂ + 1), ContDiffAt ℝ 2 g r)
    (hφ_c1 : ∀ x : EuclideanSpace ℝ (Fin 2), r₁ ≤ ‖x‖ → ‖x‖ ≤ r₂ → ContDiffAt ℝ 1 φ x) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 2) | r₁ < ‖x‖ ∧ ‖x‖ < r₂},
        (⟪∇ u x, ∇ φ x⟫_ℝ + k ^ 2 * u x * φ x) =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, ∫ r in Set.Ioo r₁ r₂,
        r * (⟪deriv g r • MagneticSchrodinger.polarPoint 1 θ,
          ∇ φ (MagneticSchrodinger.polarPoint r θ)⟫_ℝ +
          k ^ 2 * g r * φ (MagneticSchrodinger.polarPoint r θ)) := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {x | r₁ < ‖x‖ ∧ ‖x‖ < r₂}
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
  have hA_open : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hA_meas : MeasurableSet A := hA_open.measurableSet
  have hAK : A ⊆ K := fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩
  have hK_compact : IsCompact K := by
    have heq : K = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂ ∩ {x | r₁ ≤ ‖x‖} := by
      ext x; simp [K, Metric.mem_closedBall, dist_zero_right, and_comm]
    rw [heq]
    exact (isCompact_closedBall 0 r₂).inter_right (isClosed_le continuous_const continuous_norm)
  have hg_on : ContDiffOn ℝ 2 g (Set.Ioo (1 / 2 : ℝ) (r₂ + 1)) := fun r hr ↦
    (hg_c2 r hr).contDiffWithinAt
  have hg_cont : ContinuousOn g (Set.Icc r₁ r₂) :=
    hg_on.continuousOn.mono fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hg'_cont : ContinuousOn (deriv g) (Set.Icc r₁ r₂) :=
    ((hg_on.deriv_of_isOpen isOpen_Ioo (by norm_num) : ContDiffOn ℝ 1 _ _).continuousOn).mono
      fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hφ_cont_K : ContinuousOn φ K := fun x hx ↦
    (hφ_c1 x hx.1 hx.2).continuousAt.continuousWithinAt
  have hgrad_φ_cont_K : ContinuousOn (∇ φ) K := fun x hx ↦
    ((hφ_c1 x hx.1 hx.2).gradient_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  let I_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪∇ u x, ∇ φ x⟫_ℝ + k ^ 2 * u x * φ x
  let I_rad : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    ⟪deriv g ‖x‖ • (‖x‖⁻¹ • x), ∇ φ x⟫_ℝ + k ^ 2 * g ‖x‖ * φ x
  have hu_eq_on : ∀ x ∈ A, I_fn x = I_rad x := fun x hx ↦ by
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [hx.1])
    have hev : u =ᶠ[𝓝 x] fun y ↦ g ‖y‖ := by
      filter_upwards [hA_open.mem_nhds hx] with y hy; exact hu_eq y hy.1 hy.2
    have hgu : ∇ u x = deriv g ‖x‖ • (‖x‖⁻¹ • x) := by
      rw [hev.gradient_eq]
      exact (((hg_c2 ‖x‖ ⟨by linarith [hx.1], by linarith [hx.2]⟩).differentiableAt
        (by norm_num)).hasDerivAt.comp_hasGradientAt (hasGradientAt_norm_euclid hx0)).gradient
    dsimp [I_fn, I_rad]; rw [hgu, hu_eq x hx.1 hx.2]
  have hI_rad_cont : ContinuousOn I_rad K :=
    (((hg'_cont.comp continuous_norm.continuousOn fun _ hx ↦ hx).smul
      ((continuous_norm.continuousOn.inv₀ fun x hx ↦ by linarith [hx.1]).smul
        continuous_id.continuousOn)).inner hgrad_φ_cont_K).add
      ((continuousOn_const.mul (hg_cont.comp continuous_norm.continuousOn fun _ hx ↦ hx)).mul
        hφ_cont_K)
  have hI_int_A : IntegrableOn I_fn A :=
    ((hI_rad_cont.integrableOn_compact hK_compact).mono_set hAK).congr_fun
      (fun x hx ↦ (hu_eq_on x hx).symm) hA_meas
  have hI_meas : Measurable (A.indicator I_fn) := by
    have h_ind_eq : A.indicator I_fn = A.piecewise I_rad (fun _ ↦ 0) := by
      ext x; by_cases hx : x ∈ A <;> simp [Set.piecewise, hx, hu_eq_on]
    rw [h_ind_eq]; exact (hI_rad_cont.mono hAK).measurable_piecewise continuousOn_const hA_meas
  have h_polar := integrableOn_polarCoord_of_measurable hI_meas
    ((integrable_indicator_iff hA_meas).mpr hI_int_A)
  let J : ℝ × ℝ → ℝ := fun p ↦
    p.1 * (⟪deriv g p.1 • MagneticSchrodinger.polarPoint 1 p.2,
      ∇ φ (MagneticSchrodinger.polarPoint p.1 p.2)⟫_ℝ +
      k ^ 2 * g p.1 * φ (MagneticSchrodinger.polarPoint p.1 p.2))
  let S : Set (ℝ × ℝ) := Set.Ioo r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hS_sub : S ⊆ polarCoord.target := fun p hp ↦ by
    rw [polarCoord_target]; exact ⟨Set.mem_Ioi.mpr (by linarith [hp.1.1]), hp.2⟩
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have h_eq_on_S : Set.EqOn
      (fun p : ℝ × ℝ ↦ p.1 * A.indicator I_fn (MagneticSchrodinger.polarPoint p.1 p.2)) J S :=
    fun p hp ↦ by
    have hp_pos : 0 < p.1 := by linarith [hp.1.1]
    have hn := MagneticSchrodinger.norm_polarPoint hp_pos.le p.2
    have hmem : MagneticSchrodinger.polarPoint p.1 p.2 ∈ A := by
      change r₁ < ‖_‖ ∧ ‖_‖ < r₂; rw [hn]; exact hp.1
    dsimp only; rw [indicator_of_mem hmem, hu_eq_on _ hmem]
    dsimp only [I_rad, J]; rw [hn, polarPoint_inv_smul hp_pos.ne' p.2]
  have h_zero_off_S : ∀ p ∈ polarCoord.target, p ∉ S →
      p.1 * A.indicator I_fn (MagneticSchrodinger.polarPoint p.1 p.2) = 0 := fun p hp hpS ↦ by
    rw [polarCoord_target] at hp
    have hna : MagneticSchrodinger.polarPoint p.1 p.2 ∉ A := fun hm ↦ by
      change r₁ < ‖_‖ ∧ ‖_‖ < r₂ at hm
      rw [MagneticSchrodinger.norm_polarPoint hp.1.le p.2] at hm; exact hpS ⟨hm, hp.2⟩
    rw [indicator_of_notMem hna, mul_zero]
  have h_lhs : ∫ x in A, I_fn x = ∫ p in S, J p := by
    rw [← integral_indicator hA_meas, h_polar.2,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero polarCoord.open_target.measurableSet
        hS_sub fun p hp ↦ h_zero_off_S p hp.1 hp.2]
    exact setIntegral_congr_fun hS_meas h_eq_on_S
  have hJ_prod : IntegrableOn J (Set.Ioo r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (h_polar.1.mono_set hS_sub).congr_fun h_eq_on_S hS_meas
  rw [h_lhs]
  change ∫ p in Set.Ioo r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi, J p ∂(volume.prod volume) = _
  rw [← setIntegral_prod_swap]
  exact setIntegral_prod (fun z : ℝ × ℝ ↦ J z.swap) hJ_prod.swap

private lemma annulus_ibp_ftc {r₁ r₂ k : ℝ} (hr₁ : 1 ≤ r₁) (hr₁₂ : r₁ < r₂)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {g : ℝ → ℝ}
    (hg_c2 : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) (r₂ + 1), ContDiffAt ℝ 2 g r)
    (hg_ode : ∀ r ∈ Set.Icc r₁ r₂, deriv (deriv g) r + r⁻¹ * deriv g r = k ^ 2 * g r)
    (hφ_c1 : ∀ x : EuclideanSpace ℝ (Fin 2), r₁ ≤ ‖x‖ → ‖x‖ ≤ r₂ → ContDiffAt ℝ 1 φ x) (θ : ℝ) :
    ∫ r in Set.Ioo r₁ r₂,
        r * (⟪deriv g r • MagneticSchrodinger.polarPoint 1 θ,
          ∇ φ (MagneticSchrodinger.polarPoint r θ)⟫_ℝ +
          k ^ 2 * g r * φ (MagneticSchrodinger.polarPoint r θ)) =
      r₂ * deriv g r₂ * φ (MagneticSchrodinger.polarPoint r₂ θ) -
        r₁ * deriv g r₁ * φ (MagneticSchrodinger.polarPoint r₁ θ) := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
  have hg_on : ContDiffOn ℝ 2 g (Set.Ioo (1 / 2 : ℝ) (r₂ + 1)) := fun r hr ↦
    (hg_c2 r hr).contDiffWithinAt
  have hg'_on : ContDiffOn ℝ 1 (deriv g) (Set.Ioo (1 / 2 : ℝ) (r₂ + 1)) :=
    hg_on.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hg_cont : ContinuousOn g (Set.Icc r₁ r₂) :=
    hg_on.continuousOn.mono fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hg'_cont : ContinuousOn (deriv g) (Set.Icc r₁ r₂) :=
    hg'_on.continuousOn.mono fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hφ_cont_K : ContinuousOn φ K := fun x hx ↦
    (hφ_c1 x hx.1 hx.2).continuousAt.continuousWithinAt
  have hgrad_φ_cont_K : ContinuousOn (∇ φ) K := fun x hx ↦
    ((hφ_c1 x hx.1 hx.2).gradient_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have h_p_in_K : ∀ r ∈ Set.Icc r₁ r₂, MagneticSchrodinger.polarPoint r θ ∈ K := fun r hr ↦ by
    change r₁ ≤ ‖_‖ ∧ ‖_‖ ≤ r₂
    rw [MagneticSchrodinger.norm_polarPoint (by linarith [hr.1]) θ]; exact hr
  have hp_cont : Continuous (fun r : ℝ ↦ MagneticSchrodinger.polarPoint r θ) :=
    MagneticSchrodinger.continuous_polarPoint.comp (continuous_id.prodMk continuous_const)
  have hF_cont : ContinuousOn
      (fun r ↦ r * deriv g r * φ (MagneticSchrodinger.polarPoint r θ)) (Set.Icc r₁ r₂) :=
    (continuousOn_id.mul hg'_cont).mul (hφ_cont_K.comp hp_cont.continuousOn h_p_in_K)
  have hJ_cont : ContinuousOn (fun r ↦ r * (⟪deriv g r • MagneticSchrodinger.polarPoint 1 θ,
        ∇ φ (MagneticSchrodinger.polarPoint r θ)⟫_ℝ +
        k ^ 2 * g r * φ (MagneticSchrodinger.polarPoint r θ))) (Set.Icc r₁ r₂) :=
    continuousOn_id.mul (((hg'_cont.smul continuousOn_const).inner
      (hgrad_φ_cont_K.comp hp_cont.continuousOn h_p_in_K)).add
      ((continuousOn_const.mul hg_cont).mul (hφ_cont_K.comp hp_cont.continuousOn h_p_in_K)))
  have hF_deriv : ∀ r ∈ Set.Ioo r₁ r₂,
      HasDerivAt (fun t ↦ t * deriv g t * φ (MagneticSchrodinger.polarPoint t θ))
        (r * (⟪deriv g r • MagneticSchrodinger.polarPoint 1 θ,
          ∇ φ (MagneticSchrodinger.polarPoint r θ)⟫_ℝ +
          k ^ 2 * g r * φ (MagneticSchrodinger.polarPoint r θ))) r := fun r hr ↦ by
    have hr_in : r ∈ Set.Ioo (1 / 2 : ℝ) (r₂ + 1) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hd_g' := ((hg'_on.differentiableOn (by norm_num) r hr_in).differentiableAt
      (isOpen_Ioo.mem_nhds hr_in)).hasDerivAt
    have hp_mem := h_p_in_K r ⟨hr.1.le, hr.2.le⟩
    have hφ_diff := (hφ_c1 _ hp_mem.1 hp_mem.2).differentiableAt (by norm_num)
    have hd_φ : HasDerivAt (fun t ↦ φ (MagneticSchrodinger.polarPoint t θ))
        ⟪∇ φ (MagneticSchrodinger.polarPoint r θ), MagneticSchrodinger.polarPoint 1 θ⟫_ℝ r := by
      have hc := hφ_diff.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_polarPoint_const_angle r θ)
      rwa [← inner_gradient_left] at hc
    refine (((hasDerivAt_id r).mul hd_g').mul hd_φ).congr_deriv ?_
    have hode := hg_ode r ⟨hr.1.le, hr.2.le⟩
    have hode' : deriv g r + r * deriv (deriv g) r = r * (k ^ 2 * g r) := by
      have hm : r * (r⁻¹ * deriv g r) = deriv g r := by field_simp [(by linarith [hr.1] : r ≠ 0)]
      linarith [congrArg (r * ·) hode]
    simp only [id_eq, Pi.mul_apply, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    linear_combination φ (MagneticSchrodinger.polarPoint r θ) * hode'
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr₁₂.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr₁₂.le hF_cont hF_deriv
    (hJ_cont.intervalIntegrable_of_Icc hr₁₂.le)

private lemma annulus_ibp_polar {r₁ r₂ k : ℝ} (hr₁ : 1 ≤ r₁) (hr₁₂ : r₁ < r₂)
    {u φ : EuclideanSpace ℝ (Fin 2) → ℝ} {g : ℝ → ℝ}
    (hu_eq : ∀ x : EuclideanSpace ℝ (Fin 2), r₁ < ‖x‖ → ‖x‖ < r₂ → u x = g ‖x‖)
    (hg_c2 : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) (r₂ + 1), ContDiffAt ℝ 2 g r)
    (hg_ode : ∀ r ∈ Set.Icc r₁ r₂, deriv (deriv g) r + r⁻¹ * deriv g r = k ^ 2 * g r)
    (hφ_c1 : ∀ x : EuclideanSpace ℝ (Fin 2), r₁ ≤ ‖x‖ → ‖x‖ ≤ r₂ → ContDiffAt ℝ 1 φ x) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 2) | r₁ < ‖x‖ ∧ ‖x‖ < r₂},
        (⟪∇ u x, ∇ φ x⟫_ℝ + k ^ 2 * u x * φ x) =
      r₂ * deriv g r₂ *
          (∫ θ in Set.Ioo (-Real.pi) Real.pi, φ (MagneticSchrodinger.polarPoint r₂ θ)) -
        r₁ * deriv g r₁ *
          ∫ θ in Set.Ioo (-Real.pi) Real.pi, φ (MagneticSchrodinger.polarPoint r₁ θ) := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
  have hφ_cont_K : ContinuousOn φ K := fun x hx ↦
    (hφ_c1 x hx.1 hx.2).continuousAt.continuousWithinAt
  have h_ftc : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
      ∫ r in Set.Ioo r₁ r₂,
        r * (⟪deriv g r • MagneticSchrodinger.polarPoint 1 θ,
          ∇ φ (MagneticSchrodinger.polarPoint r θ)⟫_ℝ +
          k ^ 2 * g r * φ (MagneticSchrodinger.polarPoint r θ)) =
        r₂ * deriv g r₂ * φ (MagneticSchrodinger.polarPoint r₂ θ) -
          r₁ * deriv g r₁ * φ (MagneticSchrodinger.polarPoint r₁ θ) := fun θ _ ↦
    annulus_ibp_ftc hr₁ hr₁₂ hg_c2 hg_ode hφ_c1 θ
  rw [annulus_ibp_integrable_and_polar hr₁ hu_eq hg_c2 hφ_c1,
    setIntegral_congr_fun measurableSet_Ioo h_ftc]
  have h_int_r : ∀ r₀ ∈ Set.Icc r₁ r₂,
      IntegrableOn (fun θ : ℝ ↦ φ (MagneticSchrodinger.polarPoint r₀ θ))
        (Set.Ioo (-Real.pi) Real.pi) := fun r₀ hr₀ ↦ by
    have hc : ContinuousOn (fun θ : ℝ ↦ φ (MagneticSchrodinger.polarPoint r₀ θ))
        (Set.Icc (-Real.pi) Real.pi) :=
      hφ_cont_K.comp (MagneticSchrodinger.continuous_polarPoint.comp
        (continuous_const.prodMk continuous_id)).continuousOn fun θ _ ↦ by
        change r₁ ≤ ‖_‖ ∧ ‖_‖ ≤ r₂
        rw [MagneticSchrodinger.norm_polarPoint (by linarith [hr₀.1]) θ]; exact hr₀
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [integral_sub ((h_int_r r₂ ⟨hr₁₂.le, le_rfl⟩).const_mul _)
    ((h_int_r r₁ ⟨le_rfl, hr₁₂.le⟩).const_mul _), integral_const_mul, integral_const_mul]

private lemma tendsto_setIntegral_openAnnulus {r₁ r₂ : ℕ → ℝ} {R₁ R₂ : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : IntegrableOn F {x | R₁ < ‖x‖ ∧ ‖x‖ < R₂})
    (hsub : ∀ n, R₁ ≤ r₁ n ∧ r₂ n ≤ R₂)
    (ht1 : Tendsto r₁ atTop (𝓝 R₁)) (ht2 : Tendsto r₂ atTop (𝓝 R₂)) :
    Tendsto (fun n ↦ ∫ x in {x : EuclideanSpace ℝ (Fin 2) | r₁ n < ‖x‖ ∧ ‖x‖ < r₂ n}, F x)
      atTop (𝓝 (∫ x in {x : EuclideanSpace ℝ (Fin 2) | R₁ < ‖x‖ ∧ ‖x‖ < R₂}, F x)) := by
  have h_ind : ∀ n,
      ∫ x in {x : EuclideanSpace ℝ (Fin 2) | r₁ n < ‖x‖ ∧ ‖x‖ < r₂ n}, F x =
        ∫ x in {x : EuclideanSpace ℝ (Fin 2) | R₁ < ‖x‖ ∧ ‖x‖ < R₂},
          ({x : EuclideanSpace ℝ (Fin 2) | r₁ n < ‖x‖ ∧ ‖x‖ < r₂ n}).indicator F x := fun n ↦ by
    have hBA : {x : EuclideanSpace ℝ (Fin 2) | r₁ n < ‖x‖ ∧ ‖x‖ < r₂ n} ⊆
        {x : EuclideanSpace ℝ (Fin 2) | R₁ < ‖x‖ ∧ ‖x‖ < R₂} := fun x hx ↦
      ⟨lt_of_le_of_lt (hsub n).1 hx.1, lt_of_lt_of_le hx.2 (hsub n).2⟩
    rw [setIntegral_indicator (measurableSet_openAnnulus (r₁ n) (r₂ n)),
      inter_eq_self_of_subset_right hBA]
  simp_rw [h_ind]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖F x‖)
    (fun n ↦ hF.aestronglyMeasurable.indicator (measurableSet_openAnnulus (r₁ n) (r₂ n)))
    hF.norm (fun _ ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self F x) ?_
  refine ae_restrict_of_forall_mem (measurableSet_openAnnulus R₁ R₂) fun x hx ↦ ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht1.eventually (Iio_mem_nhds hx.1), ht2.eventually (Ioi_mem_nhds hx.2)] with
    n hn1 hn2
  exact (indicator_of_mem (⟨hn1, hn2⟩ : x ∈ {y | r₁ n < ‖y‖ ∧ ‖y‖ < r₂ n}) F).symm

/-- The radial modified Bessel profile `twoDimCircleEigen a k` is a genuine weak `H¹₀`
eigenfunction of the 2D exterior Dirichlet circle delta-potential Schrödinger operator at
coupling `trueCircleCoupling a k` and negative eigenvalue `-(k ^ 2)`. -/
theorem isCircleDeltaDirichletEigen_twoDimCircleEigen {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    IsCircleDeltaDirichletEigen a (trueCircleCoupling a k) (-(k ^ 2))
      (twoDimCircleEigen a k) := by
  rw [isCircleDeltaDirichletEigen_iff]
  refine ⟨continuousOn_twoDimCircleEigen_closed ha hk,
    fun x hx ↦ by rw [twoDimCircleEigen_apply, hx, radialCircleProfile_one ha.le],
    memLp_twoDimCircleEigen ha hk, memLp_gradient_twoDimCircleEigen ha hk,
    ⟨MagneticSchrodinger.polarPoint (1 + a) 0,
      by rw [mem_twoDimExterior_iff, MagneticSchrodinger.norm_polarPoint (by linarith) 0]
         linarith,
      by rw [twoDimCircleEigen_apply, MagneticSchrodinger.norm_polarPoint (by linarith) 0,
          radialCircleProfile_one_add ha hk]; exact one_ne_zero⟩,
    contDiffOn_twoDimCircleEigen_inner hk, contDiffOn_twoDimCircleEigen_outer ha hk,
    fun x hx ↦ laplacian_twoDimCircleEigen_inner hk hx,
    fun x hx ↦ laplacian_twoDimCircleEigen_outer ha hk hx, ?_⟩
  intro φ hφ
  have hφ_lp : MemLp φ 2 (volume.restrict twoDimExterior) := memLp_of_isExteriorAnnulusTestFn hφ
  rw [isExteriorAnnulusTestFn_iff] at hφ
  obtain ⟨hφ_cont, hφ_one, ⟨R₀, _, hφ_R₀⟩, hφ_c1_in, hφ_c1_out, hφ_grad⟩ := hφ
  let R := max R₀ (1 + 2 * a)
  have hR : 1 + 2 * a ≤ R := le_max_right _ _
  have hφ_R : ∀ x : EuclideanSpace ℝ (Fin 2), R ≤ ‖x‖ → φ x = 0 := fun x hx ↦
    hφ_R₀ x ((le_max_left _ _).trans hx)
  let u := twoDimCircleEigen a k
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪∇ u x, ∇ φ x⟫_ℝ - -(k ^ 2) * u x * φ x
  have hF_eq : ∀ x, F x = ⟪∇ u x, ∇ φ x⟫_ℝ + k ^ 2 * u x * φ x := fun x ↦ by dsimp [F]; ring
  have hF_int : IntegrableOn F twoDimExterior :=
    (integrable_inner_of_memLp (memLp_gradient_twoDimCircleEigen ha hk) hφ_grad).sub
      (((memLp_twoDimCircleEigen ha hk).integrable_mul hφ_lp).const_mul (-(k ^ 2)) |>.congr
        (Eventually.of_forall fun x ↦ by dsimp [u]; ring))
  let A_in : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 < ‖x‖ ∧ ‖x‖ < 1 + a}
  let A_out : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 + a < ‖x‖ ∧ ‖x‖ < R + 1}
  have h_split : ∫ x in twoDimExterior, F x = (∫ x in A_in, F x) + ∫ x in A_out, F x := by
    have hdisj : Disjoint A_in A_out :=
      Set.disjoint_left.mpr fun _ (h1 : 1 < _ ∧ _ < 1 + a) (h2 : 1 + a < _ ∧ _ < R + 1) ↦
        by linarith [h1.2, h2.1]
    rw [← setIntegral_union hdisj (measurableSet_openAnnulus (1 + a) (R + 1))
      (hF_int.mono_set fun _ (hx : 1 < _ ∧ _) ↦ mem_twoDimExterior_iff.mpr hx.1)
      (hF_int.mono_set fun _ (hx : 1 + a < _ ∧ _) ↦
        mem_twoDimExterior_iff.mpr (by linarith [hx.1]))]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      isOpen_twoDimExterior.measurableSet.nullMeasurableSet ?_ ?_
    · rintro x (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact mem_twoDimExterior_iff.mpr h1
      · exact mem_twoDimExterior_iff.mpr (by linarith)
    · filter_upwards [compl_mem_ae_iff.mpr
        (Measure.addHaar_sphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0 (1 + a))] with
        x hsph hx
      have hx_ext := mem_twoDimExterior_iff.mp hx.1
      have hne : ‖x‖ ≠ 1 + a := fun heq ↦
        hsph (by simpa [Metric.mem_sphere, dist_zero_right] using heq)
      have hge : R + 1 ≤ ‖x‖ := by
        by_contra! hlt
        rcases lt_or_gt_of_ne hne with h1 | h2
        · exact hx.2 (Or.inl ⟨hx_ext, h1⟩)
        · exact hx.2 (Or.inr ⟨h2, hlt⟩)
      have hgrad0 : ∇ φ x = 0 := by
        have hev : φ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
            (show R < ‖x‖ by linarith)] with y hy
          exact hφ_R y hy.le
        simpa using hev.gradient_eq
      dsimp [F]; rw [hgrad0, hφ_R x (by linarith), inner_zero_right, mul_zero, sub_zero]
  let δ : ℕ → ℝ := fun n ↦ (a / 4) * ((n : ℝ) + 1)⁻¹
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by dsimp [δ]; positivity
  have hδ_lt : ∀ n, δ n ≤ a / 4 := fun n ↦ by
    dsimp [δ]
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    nlinarith
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_const_nhds (x := a / 4)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  let I_ang : ℝ → ℝ :=
    fun r ↦ ∫ θ in Set.Ioo (-Real.pi) Real.pi, φ (MagneticSchrodinger.polarPoint r θ)
  have h_ang_cont : ContinuousOn I_ang (Set.Icc 1 (R + 1)) := by
    obtain ⟨Mφ, hMφ⟩ := ((isCompact_closedBall 0 (R + 1)).inter_right
      isClosed_twoDimClosedExterior).bddAbove_image (hφ_cont.mono inter_subset_right).norm
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.mpr fun r₀ ↦ ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max Mφ 0)
      (Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun r ↦ Eventually.of_forall
        fun θ ↦ ?_) (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      (Eventually.of_forall fun θ ↦ ?_)
    · refine (hφ_cont.comp_continuous (MagneticSchrodinger.continuous_polarPoint.comp
        (continuous_const.prodMk continuous_id)) fun θ ↦ ?_).aestronglyMeasurable
      exact mem_twoDimClosedExterior_iff.mpr
        ((MagneticSchrodinger.norm_polarPoint (r := r.1) (by linarith [r.2.1]) θ).symm ▸ r.2.1)
    · have hn := MagneticSchrodinger.norm_polarPoint (by linarith [r.2.1] : 0 ≤ r.1) θ
      exact (hMφ ⟨_, ⟨by simpa [Metric.mem_closedBall, dist_zero_right, hn] using r.2.2,
        mem_twoDimClosedExterior_iff.mpr (by rw [hn]; exact r.2.1)⟩, rfl⟩).trans (le_max_left _ _)
    · refine (hφ_cont.comp_continuous (MagneticSchrodinger.continuous_polarPoint.comp
        (continuous_subtype_val.prodMk continuous_const)) fun r ↦ ?_).continuousAt
      exact mem_twoDimClosedExterior_iff.mpr
        ((MagneticSchrodinger.norm_polarPoint (r := r.1) (by linarith [r.2.1]) θ).symm ▸ r.2.1)
  have h_ang_1 : I_ang 1 = 0 :=
    (setIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (0 : ℝ)) fun θ _ ↦
      hφ_one _ (MagneticSchrodinger.norm_polarPoint zero_le_one θ)).trans (by simp)
  have h_ang_R1 : I_ang (R + 1) = 0 :=
    (setIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (0 : ℝ)) fun θ _ ↦
      hφ_R _ (by rw [MagneticSchrodinger.norm_polarPoint (by linarith) θ]; linarith)).trans
      (by simp)
  have h_tendsto_in := tendsto_setIntegral_openAnnulus
    (R₁ := 1) (R₂ := 1 + a) (r₁ := fun n ↦ 1 + δ n) (r₂ := fun n ↦ 1 + a - δ n)
    (hF_int.mono_set fun _ (hx : 1 < _ ∧ _) ↦ mem_twoDimExterior_iff.mpr hx.1)
    (fun n ↦ ⟨by linarith [hδ_pos n], by linarith [hδ_pos n]⟩)
    (by simpa using tendsto_const_nhds.add hδ_tendsto)
    (by simpa using tendsto_const_nhds.sub hδ_tendsto)
  have h_eval_in : ∀ n, ∫ x in {x : EuclideanSpace ℝ (Fin 2) | 1 + δ n < ‖x‖ ∧ ‖x‖ < 1 + a - δ n},
      F x = (1 + a - δ n) * deriv (radialCircleInner a k) (1 + a - δ n) * I_ang (1 + a - δ n) -
        (1 + δ n) * deriv (radialCircleInner a k) (1 + δ n) * I_ang (1 + δ n) := fun n ↦ by
    have hδp := hδ_pos n; have hδl := hδ_lt n
    rw [setIntegral_congr_fun (measurableSet_openAnnulus _ _) fun x _ ↦ hF_eq x]
    exact annulus_ibp_polar (r₁ := 1 + δ n) (r₂ := 1 + a - δ n) (u := u)
      (by linarith) (by linarith) (g := radialCircleInner a k)
      (fun x _ hx2 ↦ by
        dsimp [u]; rw [twoDimCircleEigen_apply, radialCircleProfile_inner (by linarith)])
      (fun r hr ↦ contDiffAt_radialCircleInner hk (by linarith [hr.1]))
      (fun r hr ↦ radial_ode_radialCircleInner hk (by linarith [hr.1]))
      (fun x hx1 hx2 ↦ hφ_c1_in.contDiffAt ((isOpen_twoDimInnerAnnulus a).mem_nhds
        (mem_twoDimInnerAnnulus_iff.mpr ⟨by linarith, by linarith⟩)))
  have h_deriv_in_cont : ContinuousOn (deriv (radialCircleInner a k)) (Set.Ioi 0) :=
    (ContDiffOn.deriv_of_isOpen (fun r hr ↦ (contDiffAt_radialCircleInner hk hr).contDiffWithinAt)
      isOpen_Ioi (by norm_num) : ContDiffOn ℝ 1 _ _).continuousOn
  have ha1_pos : (0 : ℝ) < 1 + a := by linarith
  have h_lim_in : ∫ x in A_in, F x =
      (1 + a) * deriv (radialCircleInner a k) (1 + a) * I_ang (1 + a) := by
    have ht1 : Tendsto (fun n ↦ 1 + a - δ n) atTop (𝓝 (1 + a)) := by
      simpa using tendsto_const_nhds.sub hδ_tendsto
    have ht2 : Tendsto (fun n ↦ 1 + δ n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hδ_tendsto
    have h_rhs : Tendsto (fun n ↦
        (1 + a - δ n) * deriv (radialCircleInner a k) (1 + a - δ n) * I_ang (1 + a - δ n) -
          (1 + δ n) * deriv (radialCircleInner a k) (1 + δ n) * I_ang (1 + δ n)) atTop
        (𝓝 ((1 + a) * deriv (radialCircleInner a k) (1 + a) * I_ang (1 + a) -
          1 * deriv (radialCircleInner a k) 1 * I_ang 1)) :=
      Tendsto.sub
        ((ht1.mul ((h_deriv_in_cont.continuousAt (isOpen_Ioi.mem_nhds ha1_pos)).tendsto.comp
          ht1)).mul ((h_ang_cont (1 + a) ⟨by linarith, by linarith⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht1
              (Eventually.of_forall fun n ↦ ⟨by linarith [hδ_lt n], by linarith [hδ_pos n]⟩))))
        ((ht2.mul ((h_deriv_in_cont.continuousAt (isOpen_Ioi.mem_nhds zero_lt_one)).tendsto.comp
          ht2)).mul ((h_ang_cont 1 ⟨le_rfl, by linarith⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht2
              (Eventually.of_forall fun n ↦ ⟨by linarith [hδ_pos n], by linarith [hδ_lt n]⟩))))
    have h_lim_eq : ∫ x in A_in, F x =
        (1 + a) * deriv (radialCircleInner a k) (1 + a) * I_ang (1 + a) -
          1 * deriv (radialCircleInner a k) 1 * I_ang 1 :=
      tendsto_nhds_unique (h_tendsto_in.congr fun n ↦ h_eval_in n) h_rhs
    rw [h_lim_eq, h_ang_1]; ring
  have h_tendsto_out := tendsto_setIntegral_openAnnulus
    (R₁ := 1 + a) (R₂ := R + 1) (r₁ := fun n ↦ 1 + a + δ n) (r₂ := fun _ ↦ R + 1)
    (hF_int.mono_set fun _ (hx : 1 + a < _ ∧ _) ↦ mem_twoDimExterior_iff.mpr (by linarith [hx.1]))
    (fun n ↦ ⟨by linarith [hδ_pos n], le_rfl⟩)
    (by simpa using tendsto_const_nhds.add hδ_tendsto) tendsto_const_nhds
  have h_eval_out : ∀ n, ∫ x in {x : EuclideanSpace ℝ (Fin 2) | 1 + a + δ n < ‖x‖ ∧ ‖x‖ < R + 1},
      F x = - ((1 + a + δ n) * deriv (radialCircleOuter a k) (1 + a + δ n) *
        I_ang (1 + a + δ n)) := fun n ↦ by
    have hδp := hδ_pos n; have hδl := hδ_lt n
    rw [setIntegral_congr_fun (measurableSet_openAnnulus _ _) fun x _ ↦ hF_eq x]
    have hibp := annulus_ibp_polar (r₁ := 1 + a + δ n) (r₂ := R + 1) (u := u)
      (by linarith) (by linarith) (g := radialCircleOuter a k)
      (fun x hx1 _ ↦ by
        dsimp [u]; rw [twoDimCircleEigen_apply, radialCircleProfile_outer (by linarith)])
      (fun r hr ↦ contDiffAt_radialCircleOuter hk (by linarith [hr.1]))
      (fun r hr ↦ radial_ode_radialCircleOuter hk (by linarith [hr.1]))
      (fun x hx1 _ ↦ hφ_c1_out.contDiffAt ((isOpen_twoDimOuterRegion a).mem_nhds
        (mem_twoDimOuterRegion_iff.mpr (by linarith))))
    change ∫ x in {x : EuclideanSpace ℝ (Fin 2) | 1 + a + δ n < ‖x‖ ∧ ‖x‖ < R + 1},
      (⟪∇ u x, ∇ φ x⟫_ℝ + k ^ 2 * u x * φ x) =
      (R + 1) * deriv (radialCircleOuter a k) (R + 1) * I_ang (R + 1) -
        (1 + a + δ n) * deriv (radialCircleOuter a k) (1 + a + δ n) *
          I_ang (1 + a + δ n) at hibp
    rw [hibp, h_ang_R1]; ring
  have h_deriv_out_cont : ContinuousOn (deriv (radialCircleOuter a k)) (Set.Ioi 0) :=
    (ContDiffOn.deriv_of_isOpen (fun r hr ↦ (contDiffAt_radialCircleOuter hk hr).contDiffWithinAt)
      isOpen_Ioi (by norm_num) : ContDiffOn ℝ 1 _ _).continuousOn
  have h_lim_out : ∫ x in A_out, F x =
      - ((1 + a) * deriv (radialCircleOuter a k) (1 + a) * I_ang (1 + a)) := by
    have ht : Tendsto (fun n ↦ 1 + a + δ n) atTop (𝓝 (1 + a)) := by
      simpa using tendsto_const_nhds.add hδ_tendsto
    have h_rhs : Tendsto (fun n ↦ - ((1 + a + δ n) * deriv (radialCircleOuter a k) (1 + a + δ n) *
        I_ang (1 + a + δ n))) atTop
        (𝓝 (- ((1 + a) * deriv (radialCircleOuter a k) (1 + a) * I_ang (1 + a)))) :=
      ((ht.mul ((h_deriv_out_cont.continuousAt (isOpen_Ioi.mem_nhds ha1_pos)).tendsto.comp
        ht)).mul ((h_ang_cont (1 + a) ⟨by linarith, by linarith⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
            (Eventually.of_forall fun n ↦ ⟨by linarith [hδ_pos n], by linarith [hδ_lt n]⟩)))).neg
    exact tendsto_nhds_unique (h_tendsto_out.congr fun n ↦ h_eval_out n) h_rhs
  rw [show (∫ x in twoDimExterior, (⟪∇ u x, ∇ φ x⟫_ℝ - -(k ^ 2) * u x * φ x)) =
    ∫ x in twoDimExterior, F x from rfl, h_split, h_lim_in, h_lim_out]
  have h_jump : (1 + a) * deriv (radialCircleInner a k) (1 + a) * I_ang (1 + a) +
      - ((1 + a) * deriv (radialCircleOuter a k) (1 + a) * I_ang (1 + a)) =
      trueCircleCoupling a k * (1 + a) * I_ang (1 + a) := by
    rw [← deriv_radialCircleProfile_inner_sub_outer ha hk]; ring
  rw [h_jump]
  have h_per : Function.Periodic (fun θ ↦ φ (MagneticSchrodinger.polarPoint (1 + a) θ))
      (2 * Real.pi) := fun θ ↦ by dsimp only; rw [MagneticSchrodinger.polarPoint_add_two_pi]
  have h_u_circle : ∀ θ : ℝ,
      twoDimCircleEigen a k (MagneticSchrodinger.polarPoint (1 + a) θ) = 1 := fun θ ↦ by
    rw [twoDimCircleEigen_apply, MagneticSchrodinger.norm_polarPoint (by linarith) θ,
      radialCircleProfile_one_add ha hk]
  dsimp [I_ang]
  rw [intervalIntegral_neg_pi_to_pi_eq_two_pi h_per]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ by rw [h_u_circle, one_mul]

end Papers.arxiv_2003_03475
