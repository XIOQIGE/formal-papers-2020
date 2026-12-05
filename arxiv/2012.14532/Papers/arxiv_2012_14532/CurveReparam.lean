module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyang Lu, Dejan Slepcev,
   "Average-distance problem with curvature penalization for data parameterization: regularity
   of minimizers", arXiv:2012.14532v1, https://arxiv.org/abs/2012.14532. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14532.CurvatureEnergy
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Curve Reparameterization, Orientation-Reversal Invariance, and Velocity Maps

Orientation-reversal invariance of `H²` regularity, squared curvature, and `ℰ_μ^{λ,ε,p}` on `𝒞`,
the inverse arc-length reparameterization `ConstSpeedCurve.toArcLength : 𝒞* → 𝒞`, affine
Sobolev/weak-derivative pullbacks on open intervals, and the continuous velocity map on `𝒞*`.

## Main declarations

- `Papers.«arxiv-2012.14532».ArcLengthCurve.curvatureVec_reverse`,
  `ArcLengthCurve.curvatureSqIntegral_reverse`, `ArcLengthCurve.memH2_reverse_iff`,
  `curvPenalizedEnergy_reverse`: orientation-reversal invariance on `𝒞`.
- `Papers.«arxiv-2012.14532».ConstSpeedCurve.toArcLength`, `ConstSpeedCurve.memH2_toArcLength_iff`,
  `ConstSpeedCurve.curvatureSqIntegral_toArcLength`: arc-length reparameterization `𝒞* → 𝒞`
  inverse to `ArcLengthCurve.toConstSpeed` (`Φ`) and preservation of `H²` / scaled curvature.
- `Papers.«arxiv-2012.14532».constSpeedVelMap` and velocity/curvature identities for `H²`
  constant-speed curves (`unitTangent_ftc_constSpeed`, `constSpeedVelMap_sub_sq_le`).

## Source correspondence

- `curve-pen-arXiv.tex`, Section 2 orientation invariance and `\eqref{note}` (lines 558–585,
  1192–1209)
- `curve-pen-arXiv.tex`, `Φ⁻¹` arc-length reparameterization (`lines 1244–1250`)

-/

public section

namespace Papers.arxiv_2012_14532

open MeasureTheory Metric Set Filter TauCeti TopologicalSpace
open scoped ENNReal NNReal Real InnerProductSpace Topology ContDiff Distributions

/-! ### Continuous/L² bounds and affine Sobolev pullbacks on open intervals -/

/-- Uniform pointwise norm bound for a continuous function on a closed interval `[a, b]`. -/
theorem bdd_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) : ∃ C ≥ 0, ∀ t ∈ Icc a b, ‖f t‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (continuous_norm.comp_continuousOn hf)
  exact ⟨max C 0, le_max_right _ _, fun t ht ↦ (hC (mem_image_of_mem _ ht)).trans (le_max_left _ _)⟩

/-- A function continuous on `[a, b]` lies in `Lᵖ((a, b))` for every `p`. -/
theorem memLp_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨C, _, hC⟩ := bdd_of_continuousOn_Icc hf
  exact MemLp.of_bound ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
    ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ hC t (Ioo_subset_Icc_self ht)))

private theorem eLpNorm_two_toReal_eq_sqrt {μ : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ t, (f t) ^ 2 ∂μ) := by
  have hsq : ‖hf.toLp f‖ ^ 2 = ∫ t, (f t) ^ 2 ∂μ :=
    hf.norm_toLp_sq.trans (integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs]))
  rw [← eLpNorm_congr_ae hf.coeFn_toLp, ← Lp.norm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Cauchy–Schwarz `L²` inequality in `eLpNorm` and `Real.sqrt` form. -/
theorem abs_integral_mul_le_l2 {μ : Measure ℝ} {u v : ℝ → ℝ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    |∫ t, u t * v t ∂μ| ≤ (eLpNorm u 2 μ).toReal * Real.sqrt (∫ t, (v t) ^ 2 ∂μ) := by
  simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
    eLpNorm_two_toReal_eq_sqrt hv] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top hu.eLpNorm_ne_top hv.eLpNorm_ne_top)
      (TauCeti.enorm_integral_mul_le (p := 2) (q := 2) (μ := μ) (u := u) (v := v))

private theorem setIntegral_Ioo_one_le_sqrt_sq {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∫ t in Ioo (0 : ℝ) 1, g t ≤ Real.sqrt (∫ t in Ioo (0 : ℝ) 1, (g t) ^ 2) := by
  have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_of_continuousOn_Icc continuousOn_const 2
  have hle := abs_integral_mul_le_l2 h1 hg
  have hnorm1 : (eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo (0 : ℝ) 1))).toReal = 1 := by
    rw [eLpNorm_two_toReal_eq_sqrt h1]; simp [measureReal_def, Real.volume_Ioo]
  rw [hnorm1, one_mul] at hle
  simpa only [one_mul] using (le_abs_self (∫ t in Ioo (0 : ℝ) 1, 1 * g t)).trans hle

/-- Non-degenerate affine maps between open intervals are quasi-measure-preserving for Lebesgue
measure. -/
theorem qmp_affine_Ioo {a b c d c' d' : ℝ} (ha : a ≠ 0)
    (hmaps : MapsTo (fun t : ℝ ↦ a * t + b) (Ioo c d) (Ioo c' d')) :
    QuasiMeasurePreserving (fun t : ℝ ↦ a * t + b)
      (volume.restrict (Ioo c d)) (volume.restrict (Ioo c' d')) := by
  have hmeas : Measurable (fun t : ℝ ↦ a * t + b) :=
    (measurable_const.mul measurable_id).add measurable_const
  have hq : QuasiMeasurePreserving (fun t : ℝ ↦ a * t + b) volume volume := by
    simpa [add_comm, smul_eq_mul] using (Measure.quasiMeasurePreserving_add_smul (μ := volume) b ha)
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs)]
  rw [Measure.restrict_apply hs] at hs0
  have hsub : (fun t : ℝ ↦ a * t + b) ⁻¹' s ∩ Ioo c d ⊆
      (fun t : ℝ ↦ a * t + b) ⁻¹' (s ∩ Ioo c' d') := fun t ⟨ht1, ht2⟩ ↦ ⟨ht1, hmaps ht2⟩
  exact measure_mono_null hsub (hq.preimage_null hs0)

/-- Pullback of a 1D weak derivative along an affine map `t ↦ a * t + b` (`a ≠ 0`). -/
theorem hasWeakLineDerivOn_comp_affine {Ω₁ Ω₂ : Opens ℝ} {a b : ℝ} (ha : a ≠ 0)
    (hmaps : MapsTo (fun t : ℝ ↦ a * t + b) (Ω₁ : Set ℝ) (Ω₂ : Set ℝ))
    {f g : ℝ → ℝ} (h : HasWeakLineDerivOn volume Ω₂ f g 1)
    (hf : LocallyIntegrableOn (fun t ↦ f (a * t + b)) (Ω₁ : Set ℝ) volume)
    (hg : LocallyIntegrableOn (fun t ↦ a * g (a * t + b)) (Ω₁ : Set ℝ) volume) :
    HasWeakLineDerivOn volume Ω₁ (fun t ↦ f (a * t + b)) (fun t ↦ a * g (a * t + b)) 1 := by
  rw [hasWeakLineDerivOn_iff hf hg]; intro χ hχ hχc hχs
  let T : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)
  let ψ : ℝ → ℝ := fun y ↦ χ (a⁻¹ * (y - b))
  have hψ_eq : ψ = χ ∘ T.symm := funext fun y ↦ by
    change χ (a⁻¹ * (y - b)) = χ (a⁻¹ * (y + -b)); rw [sub_eq_add_neg]
  have hψ_smooth : ContDiff ℝ ∞ ψ := hχ.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hψ_tsupp : tsupport ψ ⊆ (Ω₂ : Set ℝ) := by
    rw [hψ_eq, tsupport_comp_eq_preimage χ T.symm]; intro y hy
    have hm : a * T.symm y + b ∈ (Ω₂ : Set ℝ) := hmaps (hχs hy)
    have hTy : a * T.symm y + b = y := T.apply_symm_apply y
    rwa [hTy] at hm
  have hderiv_ψ : ∀ t : ℝ, deriv χ t = a * deriv ψ (a * t + b) := fun t ↦ by
    have hcomp : HasDerivAt ψ (deriv χ (a⁻¹ * (a * t + b - b)) * a⁻¹) (a * t + b) :=
      ((hχ.differentiable (by simp)).differentiableAt.hasDerivAt).comp (a * t + b)
        (by simpa using ((hasDerivAt_id (a * t + b)).sub_const b).const_mul a⁻¹)
    rw [add_sub_cancel_right, inv_mul_cancel_left₀ ha] at hcomp; rw [hcomp.deriv]; field_simp [ha]
  have hld : ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → ∀ t, lineDeriv ℝ φ t 1 = deriv φ t := fun hφ t ↦ by
    rw [((hφ.differentiable (by simp)).differentiableAt (x := t)).lineDeriv_eq_fderiv]; rfl
  have hweak := (hasWeakLineDerivOn_iff h.locallyIntegrableOn h.locallyIntegrableOn_deriv).1 h
    ψ hψ_smooth (hψ_eq ▸ hχc.comp_homeomorph T.symm) hψ_tsupp
  have hscale : ∀ F : ℝ → ℝ, ∫ t : ℝ, F (a * t + b) = |a⁻¹| * ∫ y : ℝ, F y := fun F ↦ by
    have h1 := Measure.integral_comp_mul_left (fun s ↦ F (s + b)) a
    rw [(measurePreserving_add_right volume b).integral_comp
      (Homeomorph.addRight b).measurableEmbedding F] at h1; simpa [smul_eq_mul] using h1
  have hL : ∫ t : ℝ, lineDeriv ℝ χ t 1 • f (a * t + b) =
      a * |a⁻¹| * ∫ y : ℝ, lineDeriv ℝ ψ y 1 • f y := by
    rw [show (fun t : ℝ ↦ lineDeriv ℝ χ t 1 • f (a * t + b)) =
      fun t ↦ a * (lineDeriv ℝ ψ (a * t + b) 1 • f (a * t + b)) from funext fun t ↦ by
        simp only [smul_eq_mul, hld hχ, hld hψ_smooth, hderiv_ψ, mul_assoc],
      integral_const_mul, hscale (fun y ↦ lineDeriv ℝ ψ y 1 • f y), mul_assoc]
  have hR : ∫ t : ℝ, χ t • (a * g (a * t + b)) = a * |a⁻¹| * ∫ y : ℝ, ψ y • g y := by
    rw [show (fun t : ℝ ↦ χ t • (a * g (a * t + b))) =
      fun t ↦ a * (ψ (a * t + b) • g (a * t + b)) from funext fun t ↦ by
        simp only [ψ, add_sub_cancel_right, inv_mul_cancel_left₀ ha, smul_eq_mul]; ring,
      integral_const_mul, hscale (fun y ↦ ψ y • g y), mul_assoc]
  rw [hL, hR, hweak, mul_neg]

/-- Pullback of `L²` membership on an open interval along an affine bijection. -/
theorem memLp_two_comp_affine_Ioo {a b c d c' d' : ℝ} (ha : a ≠ 0)
    (hcd : c ≤ d) (hc'd' : c' ≤ d') (himg : (fun t : ℝ ↦ a * t + b) '' Icc c d ⊆ Icc c' d')
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo c' d'))) :
    MemLp (fun t ↦ f (a * t + b)) 2 (volume.restrict (Ioo c d)) := by
  have hc_mem := himg ⟨c, left_mem_Icc.2 hcd, rfl⟩
  have hd_mem := himg ⟨d, right_mem_Icc.2 hcd, rfl⟩
  have hmaps : MapsTo (fun t : ℝ ↦ a * t + b) (Ioo c d) (Ioo c' d') := fun t ht ↦ by
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · exact ⟨lt_of_le_of_lt hd_mem.1 (by nlinarith [ht.2]),
        lt_of_lt_of_le (by nlinarith [ht.1]) hc_mem.2⟩
    · exact ⟨lt_of_le_of_lt hc_mem.1 (by nlinarith [ht.1]),
        lt_of_lt_of_le (by nlinarith [ht.2]) hd_mem.2⟩
  have haesm : AEStronglyMeasurable (fun t ↦ f (a * t + b)) (volume.restrict (Ioo c d)) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving (qmp_affine_Ioo ha hmaps)
  rw [memLp_two_iff_integrable_sq_norm haesm]
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le hc'd').2
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
  have hsub : uIcc (a * c + b) (a * d + b) ⊆ uIcc c' d' := by
    rw [uIcc_of_le hc'd']; exact uIcc_subset_Icc hc_mem hd_mem
  have h1 : IntervalIntegrable (fun x ↦ ‖f (x + b)‖ ^ 2) volume (a * c) (a * d) := by
    simpa [add_sub_cancel_right] using (hint.mono_set hsub).comp_add_right b
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).1
    (by simpa [mul_div_cancel_left₀ _ ha] using h1.comp_mul_left (c := a))

private theorem wkp_comp_affine {a b c d c' d' : ℝ} (ha : a ≠ 0) (hcd : c ≤ d) (hc'd' : c' ≤ d')
    (himg : (fun t : ℝ ↦ a * t + b) '' Icc c d ⊆ Icc c' d')
    (hmaps : MapsTo (fun t : ℝ ↦ a * t + b) (Ioo c d) (Ioo c' d'))
    {f : ℝ → ℝ} (u : Wkp volume ⟨Ioo c' d', isOpen_Ioo⟩ 2 2)
    (hu : Wkp.value 2 u =ᵐ[volume.restrict (Ioo c' d')] f) :
    ∃ w : Wkp volume ⟨Ioo c d, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 w =ᵐ[volume.restrict (Ioo c d)] fun t ↦ f (a * t + b) := by
  have : IsFiniteMeasure (volume.restrict (Ioo c d)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let v₁ : ℝ → ℝ := fun t ↦ W1p.value (Wkp.lowerOrder 1 u) t
  let v₂ : ℝ → ℝ := fun t ↦ W1p.gradient (Wkp.lowerOrder 1 u) t
  let v₃ : ℝ → ℝ := fun t ↦ W1p.gradient (Wkp.derivW1pL c' d' 2 u) t
  have hm₁ : MemLp (fun t ↦ v₁ (a * t + b)) 2 (volume.restrict (Ioo c d)) :=
    memLp_two_comp_affine_Ioo ha hcd hc'd' himg (Lp.memLp _)
  have hm₂0 : MemLp (fun t ↦ v₂ (a * t + b)) 2 (volume.restrict (Ioo c d)) :=
    memLp_two_comp_affine_Ioo ha hcd hc'd' himg (Lp.memLp _)
  have hm₂ : MemLp (fun t ↦ a * v₂ (a * t + b)) 2 (volume.restrict (Ioo c d)) := hm₂0.const_mul a
  have hm₃0 : MemLp (fun t ↦ a * v₃ (a * t + b)) 2 (volume.restrict (Ioo c d)) :=
    (memLp_two_comp_affine_Ioo ha hcd hc'd' himg (Lp.memLp _)).const_mul a
  have hd₁ : HasWeakLineDerivOn volume ⟨Ioo c d, isOpen_Ioo⟩
      (fun t ↦ v₁ (a * t + b)) (fun t ↦ a * v₂ (a * t + b)) 1 :=
    hasWeakLineDerivOn_comp_affine ha hmaps
      (by simpa [v₁, v₂] using (W1p.hasWeakFDerivOn (Wkp.lowerOrder 1 u)).hasWeakLineDerivOn 1)
      (IntegrableOn.locallyIntegrableOn (hm₁.integrable one_le_two))
      (IntegrableOn.locallyIntegrableOn (hm₂.integrable one_le_two))
  have hd₂_orig : HasWeakLineDerivOn volume ⟨Ioo c' d', isOpen_Ioo⟩ v₂ v₃ 1 := by
    have h0 := (W1p.hasWeakFDerivOn (Wkp.derivW1pL c' d' 2 u)).hasWeakLineDerivOn 1
    rw [Wkp.value_derivW1pL] at h0; simpa [v₂, v₃] using h0
  have hd₂ : HasWeakLineDerivOn volume ⟨Ioo c d, isOpen_Ioo⟩
      (fun t ↦ a * v₂ (a * t + b)) (fun t ↦ a * (a * v₃ (a * t + b))) 1 := by
    have hloc₂ : LocallyIntegrableOn (fun t ↦ v₂ (a * t + b)) (Ioo c d) volume :=
      IntegrableOn.locallyIntegrableOn (hm₂0.integrable one_le_two)
    have hloc₃ : LocallyIntegrableOn (fun t ↦ a * v₃ (a * t + b)) (Ioo c d) volume :=
      IntegrableOn.locallyIntegrableOn (hm₃0.integrable one_le_two)
    simpa only [Pi.smul_def, smul_eq_mul] using
      (hasWeakLineDerivOn_comp_affine ha hmaps hd₂_orig hloc₂ hloc₃).const_smul a
  obtain ⟨w, hw_val, -, -⟩ :=
    Wkp.exists_two_of_hasWeakLineDerivOn hm₁ hm₂ (hm₃0.const_mul a) hd₁ hd₂
  rw [Wkp.value_succ, Wkp.value_one] at hu
  exact ⟨w, hw_val.trans ((qmp_affine_Ioo ha hmaps).ae hu)⟩

/-! ### Orientation-reversal invariance on `𝒞` and arc-length inverse `toArcLength` -/

private theorem deriv_comp_const_sub_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (c t : ℝ) : deriv (fun s ↦ f (c - s)) t = -deriv f (c - t) := by
  by_cases hf : DifferentiableAt ℝ f (c - t)
  · have hlin : HasDerivAt (fun s : ℝ ↦ c - s) (-1) t :=
      ((hasDerivAt_const t c).sub (hasDerivAt_id t)).congr_deriv (zero_sub 1)
    exact ((hf.hasDerivAt.scomp t hlin).congr_deriv (neg_one_smul ℝ _)).deriv
  · have hg : ¬ DifferentiableAt ℝ (fun s ↦ f (c - s)) t := fun hdiff ↦ hf (by
      have hlin := (hasDerivAt_const (c - t) c).sub (hasDerivAt_id (c - t))
      have hd' : HasDerivAt (fun s ↦ f (c - s)) (deriv (fun s ↦ f (c - s)) t) (c - (c - t)) := by
        simpa [sub_sub_cancel] using hdiff.hasDerivAt
      simpa [Function.comp_def, sub_sub_cancel] using (hd'.scomp (c - t) hlin).differentiableAt)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hg, neg_zero]

/-- Time reversal preserves the curvature vector up to reparameterization. -/
theorem ArcLengthCurve.curvatureVec_reverse {d : ℕ} (φ : ArcLengthCurve d) (t : ℝ) :
    φ.reverse.curvatureVec t = φ.curvatureVec (φ.length - t) := by
  rw [ArcLengthCurve.curvatureVec_def, ArcLengthCurve.curvatureVec_def]
  have hd : ∀ s : ℝ, deriv φ.reverse s = -deriv φ (φ.length - s) := fun s ↦ by
    rw [show (φ.reverse : ℝ → EuclideanSpace ℝ (Fin d)) = fun r ↦ φ (φ.length - r) from
      funext φ.reverse_apply]
    exact deriv_comp_const_sub_aux φ φ.length s
  rw [show (fun s ↦ ‖deriv φ.reverse s‖⁻¹ • deriv φ.reverse s) =
      -(fun s ↦ ‖deriv φ (φ.length - s)‖⁻¹ • deriv φ (φ.length - s)) from funext fun s ↦ by
        simp only [Pi.neg_apply, hd s, norm_neg, smul_neg],
    deriv.neg, deriv_comp_const_sub_aux (fun r ↦ ‖deriv φ r‖⁻¹ • deriv φ r) φ.length t, neg_neg]

/-- Orientation-reversal invariance of integrated squared curvature on `𝒞`. -/
@[simp]
theorem ArcLengthCurve.curvatureSqIntegral_reverse {d : ℕ} (φ : ArcLengthCurve d) :
    φ.reverse.curvatureSqIntegral = φ.curvatureSqIntegral := by
  rw [ArcLengthCurve.curvatureSqIntegral_def, ArcLengthCurve.curvatureSqIntegral_def,
    ArcLengthCurve.reverse_length]; simp_rw [ArcLengthCurve.curvatureVec_reverse]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le φ.length_nonneg,
    intervalIntegral.integral_comp_sub_left (fun r ↦ ‖φ.curvatureVec r‖ ^ 2) φ.length,
    sub_self, sub_zero, intervalIntegral.integral_of_le φ.length_nonneg,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private theorem ArcLengthCurve.memH2_reverse_of_memH2 {d : ℕ} {φ : ArcLengthCurve d}
    (hH2 : φ.MemH2) : φ.reverse.MemH2 := by
  rw [ArcLengthCurve.memH2_def]; intro hL_rev i
  have hL : 0 < φ.length := by simpa using hL_rev
  rw [ArcLengthCurve.reverse_length]
  obtain ⟨w, hw⟩ := wkp_comp_affine (neg_ne_zero.2 one_ne_zero) hL.le hL.le
    (by rintro _ ⟨t, ht, rfl⟩; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (φ.wkpCoord hL hH2 i) (φ.value_wkpCoord_ae hL hH2 i)
  refine ⟨w, hw.trans (Eventually.of_forall fun t ↦ ?_)⟩
  dsimp only; rw [show (-1 : ℝ) * t + φ.length = φ.length - t by ring, ArcLengthCurve.reverse_apply]

/-- Orientation-reversal invariance of `H²` regularity on `𝒞`. -/
@[simp]
theorem ArcLengthCurve.memH2_reverse_iff {d : ℕ} (φ : ArcLengthCurve d) :
    φ.reverse.MemH2 ↔ φ.MemH2 :=
  ⟨fun h ↦ by simpa using ArcLengthCurve.memH2_reverse_of_memH2 h,
    ArcLengthCurve.memH2_reverse_of_memH2⟩

/-- Orientation-reversal invariance of `ℰ_μ^{λ,ε,p}`. -/
@[simp]
theorem curvPenalizedEnergy_reverse {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (lam eps p : ℝ) (φ : ArcLengthCurve d) :
    curvPenalizedEnergy μ lam eps p φ.reverse = curvPenalizedEnergy μ lam eps p φ := by
  by_cases h : φ.MemH2
  · rw [curvPenalizedEnergy_of_memH2 _ _ _ _ (φ.memH2_reverse_iff.2 h),
      curvPenalizedEnergy_of_memH2 _ _ _ _ h, avgDistCurveEnergy_reverse,
      ArcLengthCurve.curvatureSqIntegral_reverse]
  · rw [curvPenalizedEnergy_of_not_memH2 _ _ _ _ (by rwa [ArcLengthCurve.memH2_reverse_iff]),
      curvPenalizedEnergy_of_not_memH2 _ _ _ _ h]

private theorem ae_toArcLength_deriv {d : ℕ} (γ : ConstSpeedCurve d) (hL : 0 < γ.length) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 γ.length)),
      ‖deriv (fun s : ℝ ↦ γ ((projIcc 0 γ.length hL.le s : ℝ) / γ.length)) t‖ = 1 := by
  have hae0 := (ae_restrict_iff' measurableSet_Ioo).1 γ.ae_norm_deriv_eq_length
  have hmap : QuasiMeasurePreserving (fun t : ℝ ↦ t / γ.length) volume volume := by
    simpa [div_eq_inv_mul, smul_eq_mul] using
      (Measure.quasiMeasurePreserving_add_smul (μ := volume) (0 : ℝ) (inv_ne_zero hL.ne'))
  rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards [hmap.ae hae0] with t ht ht_mem
  have hmem1 : t / γ.length ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ht_mem.1 hL, (div_lt_one hL).2 ht_mem.2⟩
  have heq : (fun s : ℝ ↦ γ ((projIcc 0 γ.length hL.le s : ℝ) / γ.length)) =ᶠ[𝓝 t]
      fun s : ℝ ↦ γ (s / γ.length) := by
    filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs
    rw [projIcc_of_mem hL.le (Ioo_subset_Icc_self hs)]
  rw [heq.deriv_eq]
  have hlin : HasDerivAt (fun s : ℝ ↦ s / γ.length) γ.length⁻¹ t := by
    simpa using (hasDerivAt_id t).div_const γ.length
  by_cases hdiff : DifferentiableAt ℝ γ (t / γ.length)
  · have hcomp : HasDerivAt (fun s : ℝ ↦ γ (s / γ.length))
        (γ.length⁻¹ • deriv γ (t / γ.length)) t :=
      HasDerivAt.scomp t hdiff.hasDerivAt hlin
    rw [hcomp.deriv, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hL), ht hmem1, inv_mul_cancel₀ hL.ne']
  · have h1 := ht hmem1; rw [deriv_zero_of_not_differentiableAt hdiff, norm_zero] at h1
    exact (hL.ne h1).elim

/-- Arc-length reparameterization `𝒞* → 𝒞` inverse to `ArcLengthCurve.toConstSpeed` (`Φ`). -/
noncomputable def ConstSpeedCurve.toArcLength {d : ℕ} (γ : ConstSpeedCurve d) :
    ArcLengthCurve d :=
  if hL : 0 < γ.length then
    { domainLen := γ.length
      domainLen_nonneg := hL.le
      toFun := fun t ↦ γ ((projIcc 0 γ.length hL.le t : ℝ) / γ.length)
      eq_projIcc := fun t ↦ by
        rw [congrArg Subtype.val (projIcc_of_mem hL.le (projIcc 0 γ.length hL.le t).2)]
      lipschitzOn := ⟨1, fun s hs t ht ↦ by
        simp only [projIcc_of_mem hL.le hs, projIcc_of_mem hL.le ht]
        refine (γ.lipschitzWith_length _ _).trans_eq ?_
        rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← sub_div,
          abs_div, abs_of_pos hL, ENNReal.ofReal_div_of_pos hL]
        change ENNReal.ofReal γ.length * (ENNReal.ofReal |s - t| / ENNReal.ofReal γ.length) = _
        rw [mul_comm, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 hL).ne' ENNReal.ofReal_ne_top]⟩
      unit_speed := ae_toArcLength_deriv γ hL }
  else ArcLengthCurve.singleton (γ 0)

@[simp]
theorem ConstSpeedCurve.length_toArcLength {d : ℕ} (γ : ConstSpeedCurve d) :
    γ.toArcLength.length = γ.length := by
  unfold ConstSpeedCurve.toArcLength; split_ifs with hL
  · rw [ArcLengthCurve.length_eq_domainLen]
  · simp [le_antisymm (not_lt.1 hL) γ.length_nonneg]

theorem ConstSpeedCurve.toArcLength_apply_of_mem {d : ℕ} (γ : ConstSpeedCurve d)
    (hL : 0 < γ.length) {t : ℝ} (ht : t ∈ Icc 0 γ.length) :
    γ.toArcLength t = γ (t / γ.length) := by
  have hdef : γ.toArcLength t = γ ((projIcc 0 γ.length hL.le t : ℝ) / γ.length) := by
    unfold ConstSpeedCurve.toArcLength; split_ifs; rfl
  rw [hdef, projIcc_of_mem hL.le ht]

@[simp]
theorem ConstSpeedCurve.toConstSpeed_toArcLength {d : ℕ} (γ : ConstSpeedCurve d) :
    γ.toArcLength.toConstSpeed = γ := by
  refine ConstSpeedCurve.ext_on fun t ht ↦ ?_
  rw [ArcLengthCurve.toConstSpeed_apply_of_mem _ ht, ConstSpeedCurve.length_toArcLength]
  by_cases hL : 0 < γ.length
  · rw [γ.toArcLength_apply_of_mem hL ⟨mul_nonneg ht.1 hL.le, mul_le_of_le_one_left hL.le ht.2⟩,
      mul_div_cancel_right₀ _ hL.ne']
  · have hL0 : γ.length = 0 := le_antisymm (not_lt.1 hL) γ.length_nonneg
    have hdist := γ.lipschitzWith_length.dist_le_mul t 0
    rw [hL0, Real.toNNReal_zero, NNReal.coe_zero, zero_mul] at hdist
    have hsing : γ.toArcLength (t * γ.length) = γ 0 := by
      unfold ConstSpeedCurve.toArcLength; split_ifs; exact ArcLengthCurve.singleton_apply _ _
    rw [hsing, dist_le_zero.1 hdist]

/-- On positive-length curves `φ ∈ 𝒞`, `toArcLength ∘ toConstSpeed` is the identity. -/
theorem ArcLengthCurve.toArcLength_toConstSpeed {d : ℕ} {φ : ArcLengthCurve d} (hL : 0 < φ.length) :
    φ.toConstSpeed.toArcLength = φ := by
  have hLcs : 0 < φ.toConstSpeed.length := by simpa using hL
  have hdom : φ.toConstSpeed.toArcLength.domainLen = φ.domainLen := by
    rw [← ArcLengthCurve.length_eq_domainLen, ConstSpeedCurve.length_toArcLength,
      ArcLengthCurve.length_toConstSpeed, ArcLengthCurve.length_eq_domainLen]
  refine ArcLengthCurve.ext_on hdom fun t ht ↦ ?_
  rw [hdom, ← ArcLengthCurve.length_eq_domainLen] at ht
  rw [φ.toConstSpeed.toArcLength_apply_of_mem hLcs (by simpa using ht),
    ArcLengthCurve.length_toConstSpeed,
    ArcLengthCurve.toConstSpeed_apply_of_mem _ ⟨div_nonneg ht.1 hL.le, (div_le_one hL).2 ht.2⟩,
    div_mul_cancel₀ _ hL.ne']

/-- For `γ ∈ 𝒞*` with `0 < L(γ)`, `γ.toArcLength.MemH2 ↔ γ.MemH2`. -/
theorem ConstSpeedCurve.memH2_toArcLength_iff {d : ℕ} (γ : ConstSpeedCurve d)
    (hL : 0 < γ.length) : γ.toArcLength.MemH2 ↔ γ.MemH2 := by
  have hL' : 0 < γ.toArcLength.length := by simpa using hL
  constructor
  · intro hH2; rw [ConstSpeedCurve.memH2_def]; intro i
    obtain ⟨w, hw⟩ := wkp_comp_affine (b := 0) hL.ne' zero_le_one hL'.le
      (by rintro _ ⟨t, ht, rfl⟩; rw [ConstSpeedCurve.length_toArcLength]
          exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)
      (fun t ht ↦ by rw [ConstSpeedCurve.length_toArcLength]
                     exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)
      (γ.toArcLength.wkpCoord hL' hH2 i) (γ.toArcLength.value_wkpCoord_ae hL' hH2 i)
    refine ⟨w, hw.trans ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ ?_))⟩
    dsimp only; rw [add_zero,
      γ.toArcLength_apply_of_mem hL ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩,
      mul_div_cancel_left₀ _ hL.ne']
  · intro hH2; rw [ConstSpeedCurve.memH2_def] at hH2; rw [ArcLengthCurve.memH2_def]; intro _ i
    obtain ⟨u, hu⟩ := hH2 i
    obtain ⟨w, hw⟩ := wkp_comp_affine (b := 0) (inv_ne_zero hL.ne') hL'.le zero_le_one
      (by rintro _ ⟨t, ht, rfl⟩; rw [ConstSpeedCurve.length_toArcLength] at ht; dsimp only
          rw [add_zero, inv_mul_eq_div]; exact ⟨div_nonneg ht.1 hL.le, (div_le_one hL).2 ht.2⟩)
      (fun t ht ↦ by rw [ConstSpeedCurve.length_toArcLength] at ht; dsimp only
                     rw [add_zero, inv_mul_eq_div]; exact ⟨div_pos ht.1 hL, (div_lt_one hL).2 ht.2⟩)
      u hu
    refine ⟨w, hw.trans ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ ?_))⟩
    rw [ConstSpeedCurve.length_toArcLength] at ht; dsimp only
    rw [add_zero, inv_mul_eq_div, γ.toArcLength_apply_of_mem hL (Ioo_subset_Icc_self ht)]

/-- Reparameterization curvature identity for `ConstSpeedCurve.toArcLength`. -/
theorem ConstSpeedCurve.curvatureSqIntegral_toArcLength {d : ℕ} (γ : ConstSpeedCurve d)
    (hL : 0 < γ.length) (hH2 : γ.MemH2) :
    γ.toArcLength.curvatureSqIntegral = γ.length * γ.curvatureSqIntegral := by
  have h := γ.toArcLength.curvatureSqIntegral_toConstSpeed (by simpa using hL)
    ((γ.memH2_toArcLength_iff hL).2 hH2)
  rw [ConstSpeedCurve.toConstSpeed_toArcLength, ConstSpeedCurve.length_toArcLength] at h
  exact ((eq_div_iff hL.ne').1 h).symm.trans (mul_comm _ _)

/-! ### Continuous velocity map and curvature identities on `𝒞*` -/

/-- Continuous velocity representative of a positive-length `H²` constant-speed curve on
`[0, 1]`. -/
noncomputable def constSpeedVelMap {d : ℕ} (γ : ConstSpeedCurve d)
    (hL : 0 < γ.length) (hH2 : γ.MemH2) : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d)) where
  toFun t := γ.length •
    γ.toArcLength.tangentMap (by simpa using hL) ((γ.memH2_toArcLength_iff hL).2 hH2)
      ⟨t.1 * γ.length, by
        rw [ConstSpeedCurve.length_toArcLength]
        exact ⟨mul_nonneg t.2.1 hL.le, mul_le_of_le_one_left hL.le t.2.2⟩⟩
  continuous_toFun := Continuous.const_smul
    ((γ.toArcLength.tangentMap (by simpa using hL)
      ((γ.memH2_toArcLength_iff hL).2 hH2)).continuous.comp
      ((continuous_subtype_val.mul continuous_const).subtype_mk _)) γ.length

/-- Unfolding formula for `constSpeedVelMap`. -/
theorem constSpeedVelMap_def {d : ℕ} (γ : ConstSpeedCurve d)
    (hL : 0 < γ.length) (hH2 : γ.MemH2) (t : Icc (0 : ℝ) 1) :
    constSpeedVelMap γ hL hH2 t = γ.length •
      γ.toArcLength.tangentMap (by simpa using hL) ((γ.memH2_toArcLength_iff hL).2 hH2)
        ⟨t.1 * γ.length, by
          rw [ConstSpeedCurve.length_toArcLength]
          exact ⟨mul_nonneg t.2.1 hL.le, mul_le_of_le_one_left hL.le t.2.2⟩⟩ := by
  rfl

/-- Constant-speed norm identity `‖constSpeedVelMap γ hL hH2 t‖ = γ.length`. -/
@[simp]
theorem constSpeedVelMap_norm {d : ℕ} (γ : ConstSpeedCurve d)
    (hL : 0 < γ.length) (hH2 : γ.MemH2) (t : Icc (0 : ℝ) 1) :
    ‖constSpeedVelMap γ hL hH2 t‖ = γ.length := by
  rw [constSpeedVelMap_def, norm_smul, Real.norm_eq_abs, abs_of_pos hL,
    ArcLengthCurve.norm_tangentMap, mul_one]

/-- Pointwise classical derivative along `(0, 1)` for `H²` constant-speed curves. -/
theorem deriv_constSpeed_of_memH2 {d : ℕ} (γ : ConstSpeedCurve d)
    (hL : 0 < γ.length) (hH2 : γ.MemH2) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    deriv γ s = constSpeedVelMap γ hL hH2 ⟨s, Ioo_subset_Icc_self hs⟩ := by
  set φ := γ.toArcLength
  have hLφ : 0 < φ.length := by simpa [φ] using hL
  have hH2φ : φ.MemH2 := (γ.memH2_toArcLength_iff hL).2 hH2
  have hsL : s * γ.length ∈ Ioo 0 φ.length := by
    rw [ConstSpeedCurve.length_toArcLength]
    exact ⟨mul_pos hs.1 hL, by simpa using mul_lt_mul_of_pos_right hs.2 hL⟩
  have heq : (γ : ℝ → EuclideanSpace ℝ (Fin d)) =ᶠ[𝓝 s] fun r ↦ φ (r * γ.length) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    simpa only [φ, ArcLengthCurve.toConstSpeed_apply_of_mem _ (Ioo_subset_Icc_self hr),
      ConstSpeedCurve.length_toArcLength] using
      (congrArg (fun c : ConstSpeedCurve d ↦ c r) γ.toConstSpeed_toArcLength).symm
  have hcomp : HasDerivAt (fun r ↦ φ (r * γ.length))
      (γ.length • φ.tangentMap hLφ hH2φ ⟨s * γ.length, Ioo_subset_Icc_self hsL⟩) s :=
    HasDerivAt.scomp s (φ.hasDerivAt_of_memH2 hLφ hH2φ hsL)
      ((hasDerivAt_id s).mul_const γ.length |>.congr_deriv (by ring))
  rw [heq.deriv_eq, hcomp.deriv]; rfl

/-- Almost-everywhere identification `γ.curvatureVec s = γ.toArcLength.curvatureVec (s * L(γ))`. -/
theorem ae_curvatureVec_constSpeed_eq {d : ℕ} (γ : ConstSpeedCurve d)
    (hL : 0 < γ.length) (hH2 : γ.MemH2) :
    γ.curvatureVec =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun s ↦ γ.toArcLength.curvatureVec (s * γ.length) := by
  set φ := γ.toArcLength
  have hLφ : 0 < φ.length := by simpa [φ] using hL
  have hH2φ : φ.MemH2 := (γ.memH2_toArcLength_iff hL).2 hH2
  have hmap : QuasiMeasurePreserving (fun s : ℝ ↦ s * γ.length) volume volume := by
    simpa [mul_comm] using (Measure.quasiMeasurePreserving_add_smul (μ := volume) (0 : ℝ) hL.ne')
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hmap.ae (φ.ae_hasDerivAt_tangentMap hLφ hH2φ)] with s hs hs_mem
  have hsL : s * γ.length ∈ Ioo 0 φ.length := by
    rw [ConstSpeedCurve.length_toArcLength]
    exact ⟨mul_pos hs_mem.1 hL, by simpa using mul_lt_mul_of_pos_right hs_mem.2 hL⟩
  rw [ConstSpeedCurve.curvatureVec_def, deriv_constSpeed_of_memH2 γ hL hH2 hs_mem,
    constSpeedVelMap_norm]
  have heq_u : (fun r ↦ ‖deriv γ r‖⁻¹ • deriv γ r) =ᶠ[𝓝 s]
      fun r ↦ φ.tangentMap hLφ hH2φ (projIcc 0 φ.length hLφ.le (r * γ.length)) := by
    filter_upwards [Ioo_mem_nhds hs_mem.1 hs_mem.2] with r hr
    have hrL : r * γ.length ∈ Ioo 0 φ.length := by
      rw [ConstSpeedCurve.length_toArcLength]
      exact ⟨mul_pos hr.1 hL, by simpa using mul_lt_mul_of_pos_right hr.2 hL⟩
    rw [deriv_constSpeed_of_memH2 γ hL hH2 hr, constSpeedVelMap_norm,
      inv_smul_eq_iff₀ hL.ne', constSpeedVelMap_def]
    congr 2; symm; exact projIcc_of_mem hLφ.le (Ioo_subset_Icc_self hrL)
  rw [heq_u.deriv_eq, (by
      simpa [Function.comp_def] using HasDerivAt.scomp s (hs hsL)
        ((hasDerivAt_id s).mul_const γ.length |>.congr_deriv (by ring)) :
      HasDerivAt (fun r ↦ φ.tangentMap hLφ hH2φ (projIcc 0 φ.length hLφ.le (r * γ.length)))
        (γ.length • WithLp.toLp 2 fun i ↦
          (W1p.gradient (Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hLφ hH2φ i)) : ℝ → ℝ)
            (s * γ.length)) s).deriv,
    inv_smul_smul₀ hL.ne', φ.curvatureVec_eq_deriv_deriv hLφ hH2φ hsL]
  have heq_d : deriv φ =ᶠ[𝓝 (s * γ.length)]
      fun u ↦ φ.tangentMap hLφ hH2φ (projIcc 0 φ.length hLφ.le u) := by
    filter_upwards [Ioo_mem_nhds hsL.1 hsL.2] with u hu
    rw [φ.deriv_of_memH2 hLφ hH2φ hu, projIcc_of_mem hLφ.le (Ioo_subset_Icc_self hu)]
  rw [heq_d.deriv_eq, (hs hsL).deriv]

/-- Integrability of `γ.curvatureVec` on `(0, 1)` for positive-length `H²` constant-speed curves. -/
theorem integrableOn_curvatureVec_constSpeed {d : ℕ} (γ : ConstSpeedCurve d)
    (hL : 0 < γ.length) (hH2 : γ.MemH2) :
    IntegrableOn γ.curvatureVec (Ioo (0 : ℝ) 1) volume := by
  have hint_φ : IntervalIntegrable γ.toArcLength.curvatureVec volume 0 γ.toArcLength.length :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by simpa using hL.le)).2
      (γ.toArcLength.integrableOn_curvatureVec_Icc ((γ.memH2_toArcLength_iff hL).2 hH2))
  have hcomp : IntervalIntegrable
      (fun s ↦ γ.toArcLength.curvatureVec (s * γ.length)) volume 0 1 := by
    simpa [ConstSpeedCurve.length_toArcLength, zero_div, div_self hL.ne'] using
      hint_φ.comp_mul_right (c := γ.length)
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hcomp).congr
    (ae_curvatureVec_constSpeed_eq γ hL hH2).symm

/-- `L¹`-`L²` bound on `γ.curvatureVec` over `(0, 1)`. -/
theorem integral_norm_curvatureVec_constSpeed_le {d : ℕ} (γ : ConstSpeedCurve d)
    (hL : 0 < γ.length) (hH2 : γ.MemH2) :
    ∫ t in Ioo (0 : ℝ) 1, ‖γ.curvatureVec t‖ ≤ Real.sqrt γ.curvatureSqIntegral := by
  have hint1 := (integrableOn_curvatureVec_constSpeed γ hL hH2).norm
  have hφ2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by simpa using hL.le)).2
    (γ.toArcLength.integrableOn_curvatureVec_sq ((γ.memH2_toArcLength_iff hL).2 hH2))
  have hcomp : IntervalIntegrable
      (fun s ↦ ‖γ.toArcLength.curvatureVec (s * γ.length)‖ ^ 2) volume 0 1 := by
    simpa [ConstSpeedCurve.length_toArcLength, zero_div, div_self hL.ne'] using
      hφ2.comp_mul_right (c := γ.length)
  have hint2 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hcomp).congr
    ((ae_curvatureVec_constSpeed_eq γ hL hH2).symm.mono fun _ hs ↦ congrArg (‖·‖ ^ 2) hs)
  rw [ConstSpeedCurve.curvatureSqIntegral_def]
  exact setIntegral_Ioo_one_le_sqrt_sq
    ((memLp_two_iff_integrable_sq hint1.aestronglyMeasurable).2 hint2)

/-- Fundamental theorem of calculus for the unit tangent `L(γ)⁻¹ • constSpeedVelMap` on `[0, 1]`. -/
theorem unitTangent_ftc_constSpeed {d : ℕ} (γ : ConstSpeedCurve d)
    (hL : 0 < γ.length) (hH2 : γ.MemH2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ.length⁻¹ • constSpeedVelMap γ hL hH2 ⟨t, ht⟩ =
      γ.length⁻¹ • constSpeedVelMap γ hL hH2 ⟨0, left_mem_Icc.2 zero_le_one⟩ +
        ∫ s in (0 : ℝ)..t, γ.length • γ.curvatureVec s := by
  set φ := γ.toArcLength
  have hLφ : 0 < φ.length := by simpa [φ] using hL
  have hH2φ : φ.MemH2 := (γ.memH2_toArcLength_iff hL).2 hH2
  have htL : t * γ.length ∈ Icc 0 φ.length := by
    rw [ConstSpeedCurve.length_toArcLength]
    exact ⟨mul_nonneg ht.1 hL.le, mul_le_of_le_one_left hL.le ht.2⟩
  have hsub := φ.derivWithin_sub_eq_intervalIntegral_curvatureVec hLφ hH2φ
    (left_mem_Icc.2 hLφ.le) htL
  rw [φ.derivWithin_Icc_of_memH2 hLφ hH2φ htL,
    φ.derivWithin_Icc_of_memH2 hLφ hH2φ (left_mem_Icc.2 hLφ.le)] at hsub
  have hcomp := intervalIntegral.integral_comp_mul_right φ.curvatureVec hL.ne' (a := 0) (b := t)
  rw [zero_mul] at hcomp
  have hae_ivl : ∫ s in (0 : ℝ)..t, γ.length • γ.curvatureVec s =
      γ.length • ∫ s in (0 : ℝ)..t, φ.curvatureVec (s * γ.length) := by
    rw [← intervalIntegral.integral_smul, intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_of_le ht.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact integral_congr_ae (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl)
      ((ae_curvatureVec_constSpeed_eq γ hL hH2).mono fun _ hs ↦ congrArg (γ.length • ·) hs))
  rw [hae_ivl, ← (inv_smul_eq_iff₀ hL.ne').1 hcomp.symm, ← hsub]
  simp only [constSpeedVelMap_def, inv_smul_smul₀ hL.ne']
  change φ.tangentMap hLφ hH2φ ⟨t * γ.length, htL⟩ =
    φ.tangentMap hLφ hH2φ ⟨0 * γ.length, by
      rw [ConstSpeedCurve.length_toArcLength]; simp [hL.le]⟩ +
      (φ.tangentMap hLφ hH2φ ⟨t * γ.length, htL⟩ - φ.tangentMap hLφ hH2φ ⟨0, left_mem_Icc.2 hLφ.le⟩)
  have hEq0 : φ.tangentMap hLφ hH2φ ⟨0 * γ.length, by
        rw [ConstSpeedCurve.length_toArcLength]; simp [hL.le]⟩ =
      φ.tangentMap hLφ hH2φ ⟨0, left_mem_Icc.2 hLφ.le⟩ := by congr 1; ext; simp
  rw [hEq0, add_sub_cancel]

/-- Hölder-`1/2` equicontinuity estimate for `constSpeedVelMap` on `[0, 1]`. -/
theorem constSpeedVelMap_sub_sq_le {d : ℕ} (γ : ConstSpeedCurve d)
    (hL : 0 < γ.length) (hH2 : γ.MemH2) (s t : Icc (0 : ℝ) 1) :
    ‖constSpeedVelMap γ hL hH2 t - constSpeedVelMap γ hL hH2 s‖ ^ 2 ≤
      γ.length ^ 4 * γ.curvatureSqIntegral * |t.1 - s.1| := by
  set φ := γ.toArcLength
  have hLφ : 0 < φ.length := by simpa [φ] using hL
  have hH2φ : φ.MemH2 := (γ.memH2_toArcLength_iff hL).2 hH2
  have hsL : s.1 * γ.length ∈ Icc 0 φ.length := by
    rw [ConstSpeedCurve.length_toArcLength]
    exact ⟨mul_nonneg s.2.1 hL.le, mul_le_of_le_one_left hL.le s.2.2⟩
  have htL : t.1 * γ.length ∈ Icc 0 φ.length := by
    rw [ConstSpeedCurve.length_toArcLength]
    exact ⟨mul_nonneg t.2.1 hL.le, mul_le_of_le_one_left hL.le t.2.2⟩
  have hcs := φ.norm_derivWithin_sub_sq_le_mul_curvatureSqIntegral hH2φ hsL htL
  rw [φ.derivWithin_Icc_of_memH2 hLφ hH2φ htL, φ.derivWithin_Icc_of_memH2 hLφ hH2φ hsL] at hcs
  have heq : constSpeedVelMap γ hL hH2 t - constSpeedVelMap γ hL hH2 s =
      γ.length • (φ.tangentMap hLφ hH2φ ⟨t.1 * γ.length, htL⟩ -
        φ.tangentMap hLφ hH2φ ⟨s.1 * γ.length, hsL⟩) := by
    simp only [constSpeedVelMap_def, φ, ← smul_sub]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hL, mul_pow]
  have habs : |t.1 * γ.length - s.1 * γ.length| = |t.1 - s.1| * γ.length := by
    rw [← sub_mul, abs_mul, abs_of_pos hL]
  calc
    γ.length ^ 2 * ‖φ.tangentMap hLφ hH2φ ⟨t.1 * γ.length, htL⟩ -
        φ.tangentMap hLφ hH2φ ⟨s.1 * γ.length, hsL⟩‖ ^ 2 ≤
        γ.length ^ 2 * ((|t.1 - s.1| * γ.length) * φ.curvatureSqIntegral) := by
      gcongr; rwa [← habs]
    _ = γ.length ^ 4 * γ.curvatureSqIntegral * |t.1 - s.1| := by
      rw [γ.curvatureSqIntegral_toArcLength hL hH2]; ring

/-- Fundamental theorem of calculus for `γ ∈ 𝒞*` on `[0, 1]`. -/
theorem constSpeedCurve_sub_eq_intervalIntegral_deriv {d : ℕ}
    (γ : ConstSpeedCurve d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ t - γ 0 = ∫ s in (0 : ℝ)..t, deriv γ s := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hint : IntegrableOn (deriv γ) (Ioo (0 : ℝ) 1) volume :=
    Integrable.of_bound (aestronglyMeasurable_deriv γ _) γ.length
      (γ.ae_norm_deriv_eq_length.mono fun _ h ↦ h.le)
  exact (γ.absolutelyContinuousOnInterval.hasWeakLineDerivOn.integral_eq_sub hint
    γ.continuous.continuousOn EventuallyEq.rfl (left_mem_Icc.2 zero_le_one) ht).symm

/-- Integral recovery of an `H²` constant-speed curve from `constSpeedVelMap`. -/
theorem constSpeedCurve_sub_eq_integral_velMap {d : ℕ} (γ : ConstSpeedCurve d)
    (hL : 0 < γ.length) (hH2 : γ.MemH2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ t - γ 0 = ∫ s in (0 : ℝ)..t, constSpeedVelMap γ hL hH2 (projIcc 0 1 zero_le_one s) := by
  rw [constSpeedCurve_sub_eq_intervalIntegral_deriv γ ht, intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact integral_congr_ae (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs ↦ by
      rw [deriv_constSpeed_of_memH2 γ hL hH2 hs]
      change constSpeedVelMap γ hL hH2 ⟨s, Ioo_subset_Icc_self hs⟩ =
        constSpeedVelMap γ hL hH2 (projIcc 0 1 zero_le_one s)
      congr 1; symm; exact projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs))))

end Papers.arxiv_2012_14532
