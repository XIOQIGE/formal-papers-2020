module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Kamm, Stefano Pagliarani, Andrea
   Pascucci, "On the Stochastic Magnus Expansion and Its Application to SPDEs",
   arXiv:2001.01098v5 (2022-05-19), https://arxiv.org/abs/2001.01098, DOI:
   https://doi.org/10.1007/s10915-021-01633-6. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2001_01098.ParametricFlowSDE

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultiIto
import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2001_01098.RawHittingTime
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Probability.Process.Filtration.Progressive
import TauCeti.Probability.Process.StochasticInterval

/-!
# Pathwise Uniqueness and Real Specialization of Linear Matrix SDEs

Establishes pathwise uniqueness (`paramLinearSDE_unique_ae`) on `[0, T]` for the complex-parameter
linear matrix Itô SDE `\label{eq:SDE_linear_eps}` in Kamm, Pagliarani, and Pascucci
(`arXiv:2001.01098v5`), together with the real-parameter specialization `realFlow`,
`realFlow_isLinearSDESolution`, and `linearSDE_unique_ae` for `\label{eq:SDE_linear_b}`.

## Main declarations

- `Papers.arxiv_2001_01098.paramLinearSDE_unique_ae`
- `Papers.arxiv_2001_01098.realFlow`, `Papers.arxiv_2001_01098.realFlow_def`,
  `Papers.arxiv_2001_01098.map_ofReal_realFlow`
- `Papers.arxiv_2001_01098.realFlow_isLinearSDESolution`
- `Papers.arxiv_2001_01098.linearSDE_unique_ae`

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`, Lemma 2.10
  `\label{lem:preliminary}` uniqueness and Remark at lines 1733–1735 and 1806–1811).
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

/-! ### 1. Pathwise Uniqueness for the Complex-Parameter Linear Matrix SDE -/

private def clampFrob {d : ℕ} (R : ℝ) (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  if Matrix.matrixFrobNorm M ≤ R then M else ((R / Matrix.matrixFrobNorm M : ℝ) : ℂ) • M

private lemma measurable_clampFrob {d : ℕ} (R : ℝ) :
    Measurable (clampFrob (d := d) R) := by
  unfold clampFrob
  refine Measurable.ite
    (measurableSet_le Matrix.continuous_matrixFrobNorm.measurable measurable_const)
    measurable_id ?_
  exact (Complex.continuous_ofReal.measurable.comp
    (measurable_const.div Matrix.continuous_matrixFrobNorm.measurable)).smul measurable_id

private lemma frobNorm_clampFrob_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.matrixFrobNorm (clampFrob R M) ≤ R := by
  unfold clampFrob; split_ifs with hle
  · exact hle
  · have hpos : 0 < Matrix.matrixFrobNorm M := hR.trans_lt (not_le.mp hle)
    rw [Matrix.matrixFrobNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ _ hpos.ne']

private lemma clampFrob_eq_of_le {d : ℕ} {R : ℝ} {M : Matrix (Fin d) (Fin d) ℂ}
    (h : Matrix.matrixFrobNorm M ≤ R) : clampFrob R M = M := by
  unfold clampFrob; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

private lemma measurableSet_le_withTop (r : WithTop ℝ≥0) :
    MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ r} := by
  cases r with
  | top =>
    have heq : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ⊤} = Set.univ :=
      Set.ext fun s ↦ iff_true_intro (le_top : (s : WithTop ℝ≥0) ≤ ⊤)
    exact heq ▸ MeasurableSet.univ
  | coe u =>
    have heq : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} = Iic u :=
      Set.ext fun _ ↦ WithTop.coe_le_coe
    exact heq ▸ measurableSet_Iic

private lemma stoppedProcess_matTimeIntegral_complex {Ω : Type*} {d : ℕ}
    (M : ℝ≥0 → Matrix (Fin d) (Fin d) ℂ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess (fun u _ ↦ matTimeIntegral M u) τ t ω =
      matTimeIntegral (fun s ↦ if (s : WithTop ℝ≥0) ≤ τ ω then M s else 0) t := by
  ext a b; simp only [stoppedProcess_eq_stoppedValue_apply, stoppedValue, matTimeIntegral_apply]
  rw [show (fun s : ℝ≥0 ↦ (if (s : WithTop ℝ≥0) ≤ τ ω then M s else 0) a b) =
      {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}.indicator (fun s ↦ M s a b) by
    ext s; simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> simp,
    setIntegral_indicator (measurableSet_le_withTop (τ ω))]
  congr 2; cases hτ : τ ω with
  | top =>
    exact Set.ext fun s ↦ ⟨fun h ↦ ⟨h, show (s : WithTop ℝ≥0) ≤ ⊤ from le_top⟩, fun h ↦ h.1⟩
  | coe u =>
    rw [show (min (t : WithTop ℝ≥0) (u : WithTop ℝ≥0)).untopA = min t u by
      rw [← WithTop.coe_min]; rfl]
    exact Set.ext fun s ↦ by
      simp only [Set.mem_Iic, Set.mem_inter_iff, Set.mem_ofPred_eq, le_min_iff]
      exact and_congr_right fun _ ↦ WithTop.coe_le_coe.symm

private lemma untopA_le_and_min {r : WithTop ℝ≥0} {T : ℝ≥0} (hr : r ≤ T) (s : ℝ≥0) :
    r.untopA ≤ T ∧ (min (s : WithTop ℝ≥0) r).untopA = min s r.untopA := by
  rcases WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hr) with ⟨u, hu⟩
  subst hu; exact ⟨WithTop.coe_le_coe.mp hr, by rw [← WithTop.coe_min]; rfl⟩

private lemma paramDiff_zero_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j)) (ε δ : ℂ)
    {X₁ X₂ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ}
    (hX₁ : IsParamLinearSDESolution ℱ P hW T A B ε δ X₁)
    (hX₂ : IsParamLinearSDESolution ℱ P hW T A B ε δ X₂) :
    ∀ᵐ ω ∂P, X₁ 0 ω - X₂ 0 ω = 0 := by
  have hX0 {X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ}
      (hX : IsParamLinearSDESolution ℱ P hW T A B ε δ X) : ∀ᵐ ω ∂P, X 0 ω = 1 := by
    have := hW.isProbabilityMeasure
    have hloc (φ : ℂ →L[ℝ] ℝ) (hφ : ∀ z, ‖φ z‖ ≤ ‖z‖) (j : Fin q) (r c : Fin d) :=
      locallyBrownianIntegrable_paramDiff_clm hA ε hX.adapted_on hX.ae_continuousOn φ hφ j r c
    filter_upwards [hX.ae_integral_eq,
      ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦
        hW.multiLocalItoIntegral_zero_time_ae_eq hc
          (fun j ↦ hloc Complex.reCLM Complex.abs_re_le_norm j r c),
      ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦
        hW.multiLocalItoIntegral_zero_time_ae_eq hc
          (fun j ↦ hloc Complex.imCLM Complex.abs_im_le_norm j r c)] with ω h hre him
    simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
    rw [h 0 zero_le, matTimeIntegral_zero_time, add_zero]
    ext r c; simp only [Matrix.add_apply, matLocalItoIntegralComplex_apply]
    have hr : multiLocalItoIntegral hW (fun j s ω' ↦
        (paramDiffIntegrand ℱ T A ε X j s ω' r c).re) 0 ω = 0 :=
      by simpa only [Pi.zero_apply] using hre r c
    have hi : multiLocalItoIntegral hW (fun j s ω' ↦
        (paramDiffIntegrand ℱ T A ε X j s ω' r c).im) 0 ω = 0 :=
      by simpa only [Pi.zero_apply] using him r c
    rw [hr, hi]; simp
  filter_upwards [hX0 hX₁, hX0 hX₂] with ω h1 h2
  rw [h1, h2, sub_self]

private lemma paramDiff_sde {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (ε δ : ℂ)
    {X₁ X₂ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ}
    (hX₁ : IsParamLinearSDESolution ℱ P hW T A B ε δ X₁)
    (hX₂ : IsParamLinearSDESolution ℱ P hW T A B ε δ X₂) :
    let D : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ := fun t ω ↦ X₁ t ω - X₂ t ω
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      D t ω =
        matTimeIntegral (fun s ↦ δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom *
          D s ω) t +
        matLocalItoIntegralComplex hW (paramDiffIntegrand ℱ T A ε D) t ω := by
  have := hW.isProbabilityMeasure
  intro D
  have hD_ad : ∀ t ≤ T, Measurable[ℱ t] (D t) :=
    fun t ht ↦ (hX₁.adapted_on t ht).sub (hX₂.adapted_on t ht)
  have hD_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ D t ω) (Icc 0 T) :=
    (hX₁.ae_continuousOn.and hX₂.ae_continuousOn).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2
  have hloc_X₁ (φ : ℂ →L[ℝ] ℝ) (hφ : ∀ z, ‖φ z‖ ≤ ‖z‖) (j : Fin q) (r c : Fin d) :=
    locallyBrownianIntegrable_paramDiff_clm hA ε hX₁.adapted_on hX₁.ae_continuousOn φ hφ j r c
  have hloc_X₂ (φ : ℂ →L[ℝ] ℝ) (hφ : ∀ z, ‖φ z‖ ≤ ‖z‖) (j : Fin q) (r c : Fin d) :=
    locallyBrownianIntegrable_paramDiff_clm hA ε hX₂.adapted_on hX₂.ae_continuousOn φ hφ j r c
  have hloc_D (φ : ℂ →L[ℝ] ℝ) (hφ : ∀ z, ‖φ z‖ ≤ ‖z‖) (j : Fin q) (r c : Fin d) :=
    locallyBrownianIntegrable_paramDiff_clm hA ε hD_ad hD_cont φ hφ j r c
  have hito_sub (φ : ℂ →L[ℝ] ℝ) (hφ : ∀ z, ‖φ z‖ ≤ ‖z‖) (r c : Fin d) :
      (fun t ω ↦
        multiLocalItoIntegral hW (fun j s ω' ↦ φ (paramDiffIntegrand ℱ T A ε X₁ j s ω' r c)) t ω -
        multiLocalItoIntegral hW (fun j s ω' ↦ φ (paramDiffIntegrand ℱ T A ε X₂ j s ω' r c)) t ω)
      ≡ᵐ[P]
      multiLocalItoIntegral hW (fun j s ω' ↦ φ (paramDiffIntegrand ℱ T A ε D j s ω' r c)) := by
    have h1 := multiLocalItoIntegral_sub_indist hW hc
      (fun j ↦ hloc_X₁ φ hφ j r c) (fun j ↦ hloc_X₂ φ hφ j r c)
    have hsub_loc (j : Fin q) : LocallyBrownianIntegrable ℱ P (fun s ω ↦
        φ (paramDiffIntegrand ℱ T A ε X₁ j s ω r c) -
          φ (paramDiffIntegrand ℱ T A ε X₂ j s ω r c)) :=
      (hloc_X₁ φ hφ j r c).sub (hloc_X₂ φ hφ j r c)
    have h2 := multiLocalItoIntegral_congr_indist hW hc hsub_loc
      (fun j ↦ (hloc_D φ hφ j r c).1) fun j S ↦ by
        filter_upwards [hX₁.ae_continuousOn, hX₂.ae_continuousOn] with ω hc1 hc2
        refine .of_forall fun s ↦ ?_
        have hc1_cap : Continuous (fun u : ℝ≥0 ↦ X₁ (min u T) ω) :=
          hc1.comp_continuous (continuous_id.min continuous_const)
            fun u ↦ ⟨zero_le, min_le_right u T⟩
        have hc2_cap : Continuous (fun u : ℝ≥0 ↦ X₂ (min u T) ω) :=
          hc2.comp_continuous (continuous_id.min continuous_const)
            fun u ↦ ⟨zero_le, min_le_right u T⟩
        have hcD_cap : Continuous (fun u : ℝ≥0 ↦ D (min u T) ω) := hc1_cap.sub hc2_cap
        rw [paramDiffIntegrand_def, paramDiffIntegrand_def, paramDiffIntegrand_def]
        split_ifs with hs
        · rw [predictableLeftSample_eq_of_continuous hc1_cap s,
            predictableLeftSample_eq_of_continuous hc2_cap s,
            predictableLeftSample_eq_of_continuous hcD_cap s,
            ← map_sub, ← Matrix.sub_apply, ← Matrix.mul_sub]
        · simp
    filter_upwards [h1, h2] with ω hω1 hω2 t
    exact (hω1 t).symm.trans (hω2 t)
  have hB1 := (isBoundedProgMatrixProcess_def ℱ P T B ▸ hB).1
  have hB_meas : Measurable (Function.uncurry (clampedPredMatrix ℱ P T B)) :=
    ((isStronglyPredictable_clampedPredMatrix P T hB1).mono ℱ.predictable_le_prod).measurable
  filter_upwards [hX₁.ae_integral_eq, hX₂.ae_integral_eq,
    hX₁.ae_continuousOn, hX₂.ae_continuousOn, ae_progToPred_eq_clamped_and_self hB,
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦
      hito_sub Complex.reCLM Complex.abs_re_le_norm r c,
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦
      hito_sub Complex.imCLM Complex.abs_im_le_norm r c]
    with ω h1 h2 hc1 hc2 hBeq hsub_re hsub_im t ht
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hsub_re hsub_im
  have := isFiniteMeasure_nnvolume_Iic t
  have hmeas_B : Measurable (fun s : ℝ≥0 ↦ clampedPredMatrix ℱ P T B s ω) :=
    hB_meas.comp (measurable_id.prodMk measurable_const)
  have hswap (Z : ℝ≥0 → Matrix (Fin d) (Fin d) ℂ) :
      matTimeIntegral (fun s ↦ δ • (B s ω).map Complex.ofRealHom * Z s) t =
      matTimeIntegral (fun s ↦ δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom *
        Z s) t := by
    refine matTimeIntegral_congr_ae ?_
    rw [ae_restrict_iff' measurableSet_Icc] at hBeq
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Iic]
    filter_upwards [hBeq] with s hs hst
    rw [(hs ⟨zero_le, hst.trans ht⟩).2]
  have hint_Z (Z : ℝ≥0 → Matrix (Fin d) (Fin d) ℂ) (hZc : ContinuousOn Z (Icc 0 T)) :
      ∀ r c, IntegrableOn (fun s ↦
        (δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom * Z s) r c)
        (Iic t) nnvolume := by
    intro r c
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Matrix.continuous_matrixFrobNorm.comp_continuousOn hZc)
    have hZc_meas : AEMeasurable (fun s : ℝ≥0 ↦ Z s) (nnvolume.restrict (Iic t)) :=
      (hZc.mono fun (s : ℝ≥0) (hs : s ∈ Iic t) ↦ ⟨zero_le, hs.trans ht⟩).aemeasurable
        measurableSet_Iic
    have hprod_meas : AEMeasurable (fun s : ℝ≥0 ↦
        (δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom * Z s) r c)
        (nnvolume.restrict (Iic t)) :=
      ((continuous_apply c).comp (continuous_apply r :
        Continuous (fun X : Matrix (Fin d) (Fin d) ℂ ↦ X r))).measurable.comp_aemeasurable
        (continuous_mul.measurable.comp_aemeasurable
          (((continuous_const_smul δ).comp continuous_map_ofRealMatrix).measurable.comp_aemeasurable
            hmeas_B.aemeasurable |>.prodMk hZc_meas))
    refine (integrable_const (‖δ‖ * procFrobSupNorm P T B * M)).mono'
      hprod_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    calc ‖(δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom * Z s) r c‖
        ≤ Matrix.matrixFrobNorm
            (δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom * Z s) :=
          (Matrix.norm_apply_le_l2_opNorm _ r c).trans (Matrix.l2_opNorm_le_matrixFrobNorm _)
      _ ≤ ‖δ‖ * procFrobSupNorm P T B * M := by
          rw [Matrix.smul_mul, Matrix.matrixFrobNorm_smul]
          refine (mul_le_mul_of_nonneg_left ((frobNorm_mul_le _ _).trans (mul_le_mul
            ((frobNorm_ofReal_matrix _).symm ▸ (frobNorm_clampedPredMatrix_le ℱ P T B s ω).1)
            (by simpa [Real.norm_of_nonneg (Matrix.matrixFrobNorm_nonneg _)] using
              hM s ⟨zero_le, hs.trans ht⟩)
            (Matrix.matrixFrobNorm_nonneg _) (procFrobSupNorm_nonneg P T B)))
            (norm_nonneg δ)).trans_eq (mul_assoc _ _ _).symm
  have hD_eq : D t ω = (matTimeIntegral (fun s ↦
      δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom * X₁ s ω) t -
      matTimeIntegral (fun s ↦
        δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom * X₂ s ω) t) +
      (matLocalItoIntegralComplex hW (paramDiffIntegrand ℱ T A ε X₁) t ω -
        matLocalItoIntegralComplex hW (paramDiffIntegrand ℱ T A ε X₂) t ω) := by
    dsimp only [D]; rw [h1 t ht, h2 t ht, hswap (fun s ↦ X₁ s ω), hswap (fun s ↦ X₂ s ω)]; abel
  rw [hD_eq, ← matTimeIntegral_sub (hint_Z (fun s ↦ X₁ s ω) hc1) (hint_Z (fun s ↦ X₂ s ω) hc2)]
  congr 1
  · exact matTimeIntegral_congr_ae (.of_forall fun s ↦ (Matrix.mul_sub _ _ _).symm)
  · ext r c
    simp only [Matrix.sub_apply, matLocalItoIntegralComplex_apply]
    have hre := hsub_re r c t
    have him := hsub_im r c t
    have hc_eq (x y : ℝ) : (x : ℂ) + Complex.I * (y : ℂ) = ⟨x, y⟩ :=
      Complex.ext (by simp) (by simp)
    rw [hc_eq, hc_eq, hc_eq]
    apply Complex.ext
    · rw [Complex.sub_re]; exact hre
    · rw [Complex.sub_im]; exact him

private def diffTruncNorm {Ω : Type*} {d : ℕ} (T : ℝ≥0)
    (D : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t = 0 then 0
  else if t ≤ T then min (Matrix.matrixFrobNorm (D t ω)) ((n : ℝ) + 2)
  else min (Matrix.matrixFrobNorm (D T ω)) ((n : ℝ) + 2)

private lemma diffTruncNorm_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {T : ℝ≥0} {d : ℕ}
    {D : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ}
    (hD_ad : ∀ t ≤ T, Measurable[ℱ t] (D t)) (n : ℕ) (t : ℝ≥0) :
    Measurable[ℱ t] (diffTruncNorm T D n t) := by
  unfold diffTruncNorm
  by_cases ht0 : t = 0
  · simp only [ht0, ↓reduceIte]; exact measurable_const
  · simp only [ht0, ↓reduceIte]
    by_cases htT : t ≤ T
    · simp only [htT, ↓reduceIte]
      exact (Matrix.continuous_matrixFrobNorm.measurable.comp (hD_ad t htT)).min measurable_const
    · simp only [htT, ↓reduceIte]
      exact (Matrix.continuous_matrixFrobNorm.measurable.comp
        ((hD_ad T le_rfl).mono (ℱ.mono (le_of_not_ge htT)) le_rfl)).min measurable_const

private lemma diffTruncNorm_bounds {Ω : Type*} {d : ℕ} (T : ℝ≥0)
    (D : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ diffTruncNorm T D n t ω ∧ diffTruncNorm T D n t ω ≤ (n : ℝ) + 2 := by
  dsimp only [diffTruncNorm]; split_ifs
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨le_min (Matrix.matrixFrobNorm_nonneg _) (by positivity), min_le_right _ _⟩
  · exact ⟨le_min (Matrix.matrixFrobNorm_nonneg _) (by positivity), min_le_right _ _⟩

private lemma diffTruncNorm_zero {Ω : Type*} {d : ℕ} (T : ℝ≥0)
    (D : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (ω : Ω) :
    diffTruncNorm T D n 0 ω = 0 := by
  simp [diffTruncNorm]

private lemma diffTruncNorm_ae_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T : ℝ≥0} {d : ℕ} {D : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ}
    (hD_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ D t ω) (Icc 0 T))
    (hD0_ae : ∀ᵐ ω ∂P, D 0 ω = 0) (n : ℕ) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ diffTruncNorm T D n t ω) := by
  filter_upwards [hD_cont, hD0_ae] with ω hcD h0
  have hc_cap : Continuous
      (fun t : ℝ≥0 ↦ min (Matrix.matrixFrobNorm (D (min t T) ω)) ((n : ℝ) + 2)) :=
    (Matrix.continuous_matrixFrobNorm.comp
      (hcD.comp_continuous (continuous_id.min continuous_const)
        fun u ↦ ⟨zero_le, min_le_right u T⟩)).min continuous_const
  refine hc_cap.congr fun t ↦ ?_
  dsimp only [diffTruncNorm]
  by_cases ht0 : t = 0
  · subst ht0; simp [h0, min_eq_left (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]
  · by_cases htT : t ≤ T
    · simp [ht0, htT]
    · simp [ht0, htT, min_eq_right (le_of_not_ge htT)]

private lemma paramDiff_stopped_gronwall_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} (hT_pos : 0 < T)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (ε δ : ℂ)
    {D : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ}
    (hD_ad : ∀ t ≤ T, Measurable[ℱ t] (D t))
    (hD_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ D t ω) (Icc 0 T))
    (hD0_ae : ∀ᵐ ω ∂P, D 0 ω = 0)
    (hD_sde : ∀ᵐ ω ∂P, ∀ t ≤ T,
      D t ω =
        matTimeIntegral (fun s ↦ δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom *
          D s ω) t +
        matLocalItoIntegralComplex hW (paramDiffIntegrand ℱ T A ε D) t ω) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      stoppedProcess (fun u ω' ↦ D (min u T) ω')
        (rawHittingTime (diffTruncNorm T D n) ((n : ℝ) + 1) T) t ω = 0 := by
  have := hW.isProbabilityMeasure
  let Dcap (t : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℂ := D (min t T) ω
  let τ : Ω → WithTop ℝ≥0 := rawHittingTime (diffTruncNorm T D n) ((n : ℝ) + 1) T
  let D_stop := stoppedProcess Dcap τ
  have hτ_st : IsStoppingTime ℱ τ :=
    isStoppingTime_rawHittingTime ℱ (diffTruncNorm_measurable ℱ hD_ad n)
      (diffTruncNorm_bounds T D n) (diffTruncNorm_zero T D n) (by positivity) T
  have hτ_pos_le (ω : Ω) : 0 < τ ω ∧ τ ω ≤ T :=
    pos_and_le_rawHittingTime (diffTruncNorm_bounds T D n) (diffTruncNorm_zero T D n)
      (by positivity) hT_pos ω
  have hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ diffTruncNorm T D n t ω) :=
    diffTruncNorm_ae_continuous hD_cont hD0_ae n
  have hloc_D (φ : ℂ →L[ℝ] ℝ) (hφ : ∀ z, ‖φ z‖ ≤ ‖z‖) (j : Fin q) (r c : Fin d) :=
    locallyBrownianIntegrable_paramDiff_clm hA ε hD_ad hD_cont φ hφ j r c
  have hDcap_left_pred : IsStronglyPredictable ℱ (predictableLeftSample Dcap) :=
    isStronglyPredictable_predictableLeftSample fun t ↦
      ((hD_ad (min t T) (min_le_right t T)).mono
        (ℱ.mono (min_le_left t T)) le_rfl).stronglyMeasurable
  have hbound_ae : ∀ᵐ ω ∂P,
      (∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω → Matrix.matrixFrobNorm (D s ω) ≤ (n : ℝ) + 1) ∧
      (∀ t : ℝ≥0, Matrix.matrixFrobNorm (D_stop t ω) ≤ (n : ℝ) + 1) ∧
      Continuous (fun t ↦ D_stop t ω) := by
    filter_upwards [hD_cont, hD0_ae, hY_cont] with ω hcD h0 hcY
    have hc_cap : Continuous (fun t : ℝ≥0 ↦ Dcap t ω) :=
      hcD.comp_continuous (continuous_id.min continuous_const)
        fun u ↦ ⟨zero_le, min_le_right u T⟩
    have hτ_le := (hτ_pos_le ω).2
    have hτ_pos := (hτ_pos_le ω).1
    obtain ⟨τ₀, hτ₀⟩ :=
      WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hτ_le)
    have hτ₀_le : τ₀ ≤ T := WithTop.coe_le_coe.mp (hτ₀ ▸ hτ_le)
    have hτ₀_pos : 0 < τ₀ := WithTop.coe_lt_coe.mp (hτ₀ ▸ hτ_pos)
    have hlt_le (s : ℝ≥0) (hs : s < τ₀) : Matrix.matrixFrobNorm (D s ω) ≤ (n : ℝ) + 1 := by
      have hlt := rawHittingTime_lt_bound (diffTruncNorm_bounds T D n) (diffTruncNorm_zero T D n)
        (by positivity) hcY (hτ₀.symm ▸ WithTop.coe_lt_coe.mpr hs)
      by_cases hs0 : s = 0
      · rw [hs0, h0, Matrix.matrixFrobNorm_zero]; positivity
      · have hsT : s ≤ T := hs.le.trans hτ₀_le
        dsimp only [diffTruncNorm] at hlt; simp only [hs0, hsT, ↓reduceIte] at hlt
        by_contra hgt; push Not at hgt
        have hmin : min (Matrix.matrixFrobNorm (D s ω)) ((n : ℝ) + 2) ≥ (n : ℝ) + 1 :=
          le_min hgt.le (by linarith)
        linarith
    have hle_all (s : ℝ≥0) (hs : (s : WithTop ℝ≥0) ≤ τ ω) :
        Matrix.matrixFrobNorm (D s ω) ≤ (n : ℝ) + 1 := by
      have hs' : s ≤ τ₀ := WithTop.coe_le_coe.mp (hτ₀ ▸ hs)
      rcases eq_or_lt_of_le hs' with hs_eq | hlt
      · let seq (k : ℕ) : ℝ≥0 := τ₀ * ((k : ℝ≥0) / ((k : ℝ≥0) + 1))
        have hseq_lt (k : ℕ) : seq k < τ₀ := by
          have hk : (k : ℝ≥0) / ((k : ℝ≥0) + 1) < 1 :=
            (div_lt_one (by positivity)).mpr (lt_add_one (k : ℝ≥0))
          simpa [seq] using mul_lt_mul_of_pos_left hk hτ₀_pos
        have hseq_lim : Tendsto seq atTop (𝓝 τ₀) := by
          have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 1) := by
            have : (fun k : ℕ ↦ ((k : ℝ) / ((k : ℝ) + 1))) =
                fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1) := funext fun k ↦ by
              have hk : (k : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hk]; ring
            rw [this]
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          have h2 : Tendsto (fun k ↦ (seq k : ℝ)) atTop (𝓝 (τ₀ : ℝ)) := by
            simpa [seq] using h1.const_mul (τ₀ : ℝ)
          exact NNReal.tendsto_coe.mp h2
        have hf_lim : Tendsto (fun k ↦ Matrix.matrixFrobNorm (Dcap (seq k) ω)) atTop
            (𝓝 (Matrix.matrixFrobNorm (Dcap τ₀ ω))) :=
          (Matrix.continuous_matrixFrobNorm.comp hc_cap).continuousAt.tendsto.comp hseq_lim
        have hres := le_of_tendsto hf_lim (.of_forall fun k ↦ by
          dsimp only [Dcap]; rw [min_eq_left ((hseq_lt k).le.trans hτ₀_le)]
          exact hlt_le (seq k) (hseq_lt k))
        dsimp only [Dcap] at hres; rw [min_eq_left hτ₀_le] at hres
        rw [hs_eq]; exact hres
      · exact hlt_le s hlt
    have hDstop_eq (t : ℝ≥0) : D_stop t ω = D (min t τ₀) ω := by
      dsimp only [D_stop]
      rw [stoppedProcess_eq_stoppedValue_apply, stoppedValue, ← hτ₀,
        show (min (t : WithTop ℝ≥0) (τ₀ : WithTop ℝ≥0)).untopA = min t τ₀ by
          rw [← WithTop.coe_min]; rfl]
      dsimp only [Dcap]; rw [min_eq_left ((min_le_right t τ₀).trans hτ₀_le)]
    refine ⟨hle_all, fun t ↦ ?_, ?_⟩
    · rw [hDstop_eq t]
      exact hle_all (min t τ₀) (hτ₀ ▸ WithTop.coe_le_coe.mpr (min_le_right t τ₀))
    · have heq : (fun t : ℝ≥0 ↦ D_stop t ω) = fun t ↦ Dcap (min t τ₀) ω := funext fun t ↦ by
        rw [hDstop_eq t]; dsimp only [Dcap]; rw [min_eq_left ((min_le_right t τ₀).trans hτ₀_le)]
      rw [heq]; exact hc_cap.comp (continuous_id.min continuous_const)
  let Kn (φ : ℂ →L[ℝ] ℝ) (r c : Fin d) (j : Fin q) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if (s : WithTop ℝ≥0) ≤ τ ω then
      φ ((ε • (clampedPredMatrix ℱ P T (A j) s ω).map Complex.ofRealHom *
        clampFrob ((n : ℝ) + 1) (predictableLeftSample Dcap s ω)) r c)
    else 0
  have hKn_bi (φ : ℂ →L[ℝ] ℝ) (hφ : ∀ z, ‖φ z‖ ≤ ‖z‖) (r c : Fin d) (j : Fin q) :
      BrownianIntegrable ℱ P (Kn φ r c j) := by
    have hAj := (isBoundedProgMatrixProcess_def ℱ P T (A j) ▸ hA j).1
    have hA_pred := continuous_map_ofRealMatrix.comp_stronglyMeasurable
      (isStronglyPredictable_clampedPredMatrix P T hAj)
    have hclamp_pred : IsStronglyPredictable ℱ
        (fun s ω ↦ clampFrob ((n : ℝ) + 1) (predictableLeftSample Dcap s ω)) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact ((measurable_clampFrob ((n : ℝ) + 1)).comp
        hDcap_left_pred.measurable).stronglyMeasurable
    have hbase : IsStronglyPredictable ℱ (fun s ω ↦
        φ ((ε • (clampedPredMatrix ℱ P T (A j) s ω).map Complex.ofRealHom *
          clampFrob ((n : ℝ) + 1) (predictableLeftSample Dcap s ω)) r c)) :=
      (φ.continuous.comp ((continuous_apply c).comp (continuous_apply r :
        Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M r)))).comp_stronglyMeasurable
        (continuous_mul.comp_stronglyMeasurable
          (((continuous_const_smul ε).comp_stronglyMeasurable hA_pred).prodMk hclamp_pred))
    have hpred : IsStronglyPredictable ℱ (Kn φ r c j) :=
      isStronglyPredictable_ite_le_stopping hτ_st hbase
    refine ⟨hpred, fun S ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    have := isFiniteMeasure_nnvolume_Ioc S
    refine (memLp_top_of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (‖ε‖ * procFrobSupNorm P T (A j) * ((n : ℝ) + 1))
      (.of_forall fun ⟨s, ω⟩ ↦ ?_)).mono_exponent le_top
    change ‖Kn φ r c j s ω‖ ≤ ‖ε‖ * procFrobSupNorm P T (A j) * ((n : ℝ) + 1)
    dsimp only [Kn]; split_ifs with hs
    · calc ‖φ ((ε • (clampedPredMatrix ℱ P T (A j) s ω).map Complex.ofRealHom *
              clampFrob ((n : ℝ) + 1) (predictableLeftSample Dcap s ω)) r c)‖
          ≤ Matrix.matrixFrobNorm (ε • (clampedPredMatrix ℱ P T (A j) s ω).map Complex.ofRealHom *
              clampFrob ((n : ℝ) + 1) (predictableLeftSample Dcap s ω)) :=
            (hφ _).trans ((Matrix.norm_apply_le_l2_opNorm _ r c).trans
              (Matrix.l2_opNorm_le_matrixFrobNorm _))
        _ ≤ ‖ε‖ * procFrobSupNorm P T (A j) * ((n : ℝ) + 1) := by
            rw [Matrix.smul_mul, Matrix.matrixFrobNorm_smul]
            refine (mul_le_mul_of_nonneg_left ((frobNorm_mul_le _ _).trans (mul_le_mul
              ((frobNorm_ofReal_matrix _).symm ▸
                (frobNorm_clampedPredMatrix_le ℱ P T (A j) s ω).1)
              (frobNorm_clampFrob_le (by positivity) _)
              (Matrix.matrixFrobNorm_nonneg _) (procFrobSupNorm_nonneg P T (A j))))
              (norm_nonneg ε)).trans_eq (mul_assoc _ _ _).symm
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (procFrobSupNorm_nonneg P T (A j)))
        (by positivity)
  have hstop_ito_eq (φ : ℂ →L[ℝ] ℝ) (hφ : ∀ z, ‖φ z‖ ≤ ‖z‖) (r c : Fin d) :
      stoppedProcess (multiLocalItoIntegral hW
        (fun j s ω ↦ φ (paramDiffIntegrand ℱ T A ε D j s ω r c))) τ ≡ᵐ[P]
      indepMultiIto hW (Kn φ r c) := by
    have h1 := hW.stoppedProcess_multiLocalItoIntegral_indist hc
      (fun j ↦ hloc_D φ hφ j r c) hτ_st
    have hloc_ite (j : Fin q) : LocallyBrownianIntegrable ℱ P (fun s ω ↦
        if (s : WithTop ℝ≥0) ≤ τ ω then φ (paramDiffIntegrand ℱ T A ε D j s ω r c) else 0) :=
      ⟨isStronglyPredictable_ite_le_stopping hτ_st (hloc_D φ hφ j r c).1,
        (hloc_D φ hφ j r c).2.mono fun ω hω S ↦ by
          refine (hω S).mono ?_ (.of_forall fun s ↦ ?_)
          · exact ((isStronglyPredictable_ite_le_stopping hτ_st
              (hloc_D φ hφ j r c).1).mono ℱ.predictable_le_prod).measurable.comp
              (measurable_id.prodMk measurable_const) |>.aestronglyMeasurable
          · split_ifs
            · exact le_rfl
            · rw [norm_zero]; exact norm_nonneg _⟩
    have h2 := multiLocalItoIntegral_congr_indist hW hc hloc_ite
      (fun j ↦ (hKn_bi φ hφ r c j).1) fun j S ↦ by
        filter_upwards [hbound_ae, hD_cont, ae_progToPred_eq_clamped_and_self (hA j)]
          with ω hbd hcD hAeq
        have hc_cap : Continuous (fun u : ℝ≥0 ↦ Dcap u ω) :=
          hcD.comp_continuous (continuous_id.min continuous_const)
            fun u ↦ ⟨zero_le, min_le_right u T⟩
        rw [ae_restrict_iff' measurableSet_Icc] at hAeq
        filter_upwards [hAeq.filter_mono (ae_mono Measure.restrict_le_self)] with s hsA
        dsimp only [Kn]
        by_cases hs_tau : (s : WithTop ℝ≥0) ≤ τ ω
        · simp only [hs_tau, ↓reduceIte]
          have hsT : s ≤ T := WithTop.coe_le_coe.mp (hs_tau.trans (hτ_pos_le ω).2)
          rw [paramDiffIntegrand_def]; simp only [hsT, ↓reduceIte]
          have hleft : predictableLeftSample Dcap s ω = D s ω := by
            rw [predictableLeftSample_eq_of_continuous hc_cap s]; dsimp only [Dcap]
            rw [min_eq_left hsT]
          have hA_eq : progToPredMatrix ℱ (A j) s ω = clampedPredMatrix ℱ P T (A j) s ω := by
            have ⟨h1, h2⟩ := hsA ⟨zero_le, hsT⟩; rw [h1, h2]
          rw [hA_eq, show predictableLeftSample (fun u ω' ↦ D (min u T) ω') s ω = D s ω from
            hleft, clampFrob_eq_of_le (hbd.1 s hs_tau)]
        · simp only [hs_tau, ↓reduceIte]
    have h3 := hW.multiLocalItoIntegral_eq_indepMultiIto_indist hc (hKn_bi φ hφ r c)
    filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3 t
    exact ((hω1 t).trans (hω2 t)).trans (hω3 t)
  let Ito_n (t : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun r c ↦
      (indepMultiIto hW (Kn Complex.reCLM r c) t ω : ℂ) +
        Complex.I * (indepMultiIto hW (Kn Complex.imCLM r c) t ω : ℂ)
  have hDstop_eq_ae : ∀ᵐ ω ∂P, ∀ t ≤ T,
      D_stop t ω =
        matTimeIntegral (fun s ↦ if (s : WithTop ℝ≥0) ≤ τ ω then
          δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom * D_stop s ω else 0) t +
        Ito_n t ω := by
    filter_upwards [hD_sde, hD_cont,
      ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦
        hstop_ito_eq Complex.reCLM Complex.abs_re_le_norm r c,
      ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦
        hstop_ito_eq Complex.imCLM Complex.abs_im_le_norm r c] with ω hsde hcD hre him t ht
    have hτ_le := (hτ_pos_le ω).2
    have hmin := untopA_le_and_min hτ_le t
    let u := (min (t : WithTop ℝ≥0) (τ ω)).untopA
    have huT : u ≤ T := by dsimp only [u]; rw [hmin.2]; exact (min_le_left t _).trans ht
    have hD_u : D_stop t ω = D u ω := by
      dsimp only [D_stop, Dcap]
      rw [stoppedProcess_eq_stoppedValue_apply, stoppedValue, min_eq_left huT]
    rw [hD_u, hsde u huT]
    congr 1
    · have h1 := stoppedProcess_matTimeIntegral_complex
        (fun s ↦ δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom * D s ω) τ t ω
      rw [stoppedProcess_eq_stoppedValue_apply, stoppedValue] at h1
      rw [h1]
      refine matTimeIntegral_congr_ae (.of_forall fun s ↦ ?_)
      by_cases hs : (s : WithTop ℝ≥0) ≤ τ ω
      · simp only [hs, ↓reduceIte]
        have hsT : s ≤ T := WithTop.coe_le_coe.mp (hs.trans hτ_le)
        have hDs : D_stop s ω = D s ω := by
          dsimp only [D_stop]; rw [stoppedProcess_eq_of_le hs]; dsimp only [Dcap]
          rw [min_eq_left hsT]
        rw [hDs]
      · simp only [hs, ↓reduceIte]
    · ext r c
      simp only [Ito_n, Matrix.of_apply, matLocalItoIntegralComplex_apply]
      have hre_u := hre r c t
      have him_u := him r c t
      simp only [stoppedProcess_eq_stoppedValue_apply, stoppedValue,
        Complex.reCLM_apply, Complex.imCLM_apply] at hre_u him_u
      change _ = (indepMultiIto hW (Kn Complex.reCLM r c) t ω : ℂ) +
        Complex.I * (indepMultiIto hW (Kn Complex.imCLM r c) t ω : ℂ)
      rw [← hre_u, ← him_u]
  let φ (t : ℝ) : ℝ := ∫ ω, Matrix.matrixFrobNorm (D_stop (Real.toNNReal t) ω) ^ 2 ∂P
  have hD_stop_meas (t : ℝ≥0) : AEStronglyMeasurable (fun ω ↦ D_stop t ω) P := by
    have h1 : StronglyMeasurable
        (fun ω ↦ stoppedProcess (predictableLeftSample Dcap) τ t ω) :=
      (hDcap_left_pred.isStronglyProgressive.stronglyAdapted_stoppedProcess hτ_st t).mono
        (ℱ.le t)
    refine h1.aestronglyMeasurable.congr (hD_cont.mono fun ω hcD ↦ ?_)
    have hc_cap : Continuous (fun u : ℝ≥0 ↦ Dcap u ω) :=
      hcD.comp_continuous (continuous_id.min continuous_const)
        fun u ↦ ⟨zero_le, min_le_right u T⟩
    dsimp only [D_stop]
    simp only [stoppedProcess_eq_stoppedValue_apply, stoppedValue]
    exact predictableLeftSample_eq_of_continuous hc_cap _
  have hD_stop_prod_aem : AEStronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (D_stop p.1 p.2) ^ 2)
      ((nnvolume.restrict (Ioc 0 T)).prod P) := by
    have hsp : IsStronglyProgressive ℱ
        (stoppedProcess (predictableLeftSample Dcap) τ) :=
      hDcap_left_pred.isStronglyProgressive.stoppedProcess hτ_st
    have hmeas : Measurable
        (Function.uncurry (stoppedProcess (predictableLeftSample Dcap) τ)) :=
      hsp.isProgressive.measurable
    have haesm : AEStronglyMeasurable
        (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm
          (stoppedProcess (predictableLeftSample Dcap) τ p.1 p.2) ^ 2)
        ((nnvolume.restrict (Ioc 0 T)).prod P) :=
      ((Matrix.continuous_matrixFrobNorm.measurable.comp hmeas).pow_const 2).aestronglyMeasurable
    refine haesm.congr ((Measure.quasiMeasurePreserving_snd.ae hD_cont).mono
      fun ⟨s, ω⟩ hcD ↦ ?_)
    have hc_cap : Continuous (fun u : ℝ≥0 ↦ Dcap u ω) :=
      hcD.comp_continuous (continuous_id.min continuous_const)
        fun u ↦ ⟨zero_le, min_le_right u T⟩
    dsimp only [D_stop]
    simp only [stoppedProcess_eq_stoppedValue_apply, stoppedValue]
    rw [predictableLeftSample_eq_of_continuous hc_cap]
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) (T : ℝ)) := by
    refine (continuous_of_dominated (bound := fun _ : Ω ↦ ((n : ℝ) + 1) ^ 2)
      (fun t ↦ (Matrix.continuous_matrixFrobNorm.comp_aestronglyMeasurable
        (hD_stop_meas (Real.toNNReal t))).pow 2)
      (fun t ↦ hbound_ae.mono fun ω hω ↦ by
        dsimp only [Pi.pow_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _) (hω.2.1 _) 2)
      (integrable_const _)
      (hbound_ae.mono fun ω hω ↦
        ((Matrix.continuous_matrixFrobNorm.comp hω.2.2).comp
          continuous_real_toNNReal).pow 2)).continuousOn
  let K : ℝ := 2 * ((T : ℝ) * (‖δ‖ * procFrobSupNorm P T B) ^ 2 +
    ∑ j : Fin q, (‖ε‖ * procFrobSupNorm P T (A j)) ^ 2)
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hgronwall_ineq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (T : ℝ)) :
      φ t ≤ 0 + K * ∫ s in (0 : ℝ)..t, φ s := by
    let t₀ : ℝ≥0 := Real.toNNReal t
    have ht₀_coe : (t₀ : ℝ) = t := Real.coe_toNNReal t ht.1
    have ht₀_T : t₀ ≤ T := NNReal.coe_le_coe.mp (ht₀_coe.symm ▸ ht.2)
    have := isFiniteMeasure_nnvolume_Ioc t₀
    have hDstop_prod_int : Integrable
        (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (D_stop p.1 p.2) ^ 2)
        ((nnvolume.restrict (Ioc 0 t₀)).prod P) := by
      refine (integrable_const (((n : ℝ) + 1) ^ 2)).mono'
        (hD_stop_prod_aem.mono_measure (Measure.prod_mono
          (Measure.restrict_mono (Ioc_subset_Ioc_right ht₀_T) le_rfl) le_rfl)) ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hbound_ae] with ⟨s, ω⟩ hbd
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _) (hbd.2.1 s) 2
    have hIto_aem : AEStronglyMeasurable (fun ω ↦ Ito_n t₀ ω) P := by
      have heq : (fun ω ↦ Ito_n t₀ ω) = fun ω ↦ ∑ r : Fin d, ∑ c : Fin d,
          Matrix.single r c ((indepMultiIto hW (Kn Complex.reCLM r c) t₀ ω : ℂ) +
            Complex.I * (indepMultiIto hW (Kn Complex.imCLM r c) t₀ ω : ℂ)) := by
        ext ω i j
        simp only [Ito_n, Matrix.of_apply, Matrix.sum_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single i (fun r _ hr ↦ Finset.sum_eq_zero fun c _ ↦
              ite_eq_right (fun h ↦ hr h.1)) (fun hi ↦ (hi (Finset.mem_univ i)).elim),
          Finset.sum_eq_single j (fun c _ hc ↦ ite_eq_right (fun h ↦ hc h.2))
            (fun hj ↦ (hj (Finset.mem_univ j)).elim),
          ite_eq_left ⟨rfl, rfl⟩]
      rw [heq]
      refine Finset.aestronglyMeasurable_fun_sum _ fun r _ ↦
        Finset.aestronglyMeasurable_fun_sum _ fun c _ ↦ ?_
      have hsc : Continuous (fun z : ℂ ↦ Matrix.single r c z) :=
        continuous_matrix fun a b ↦ by
          by_cases h : r = a ∧ c = b
          · exact continuous_id.congr fun z ↦ by simp only [Matrix.single_apply, ite_eq_left h, id]
          · exact (continuous_const : Continuous fun _ : ℂ ↦ (0 : ℂ)).congr fun z ↦ by
              simp only [Matrix.single_apply, ite_eq_right h]
      have hr := (hW.memLp_indepMultiIto hc (hKn_bi Complex.reCLM Complex.abs_re_le_norm r c)
        t₀).aestronglyMeasurable
      have hi := (hW.memLp_indepMultiIto hc (hKn_bi Complex.imCLM Complex.abs_im_le_norm r c)
        t₀).aestronglyMeasurable
      exact hsc.comp_aestronglyMeasurable
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hr).add
          ((continuous_const_mul Complex.I).comp_aestronglyMeasurable
            (Complex.continuous_ofReal.comp_aestronglyMeasurable hi)))
    have hφ_int_eq : ∫ s in (0 : ℝ)..t, φ s =
        ∫ s in Ioc 0 t₀, (∫ ω, Matrix.matrixFrobNorm (D_stop s ω) ^ 2 ∂P) ∂nnvolume := by
      rw [intervalIntegral.integral_of_le ht.1]
      have hmap : (nnvolume.restrict (Ioc 0 t₀)).map ((↑) : ℝ≥0 → ℝ) =
          volume.restrict (Ioc 0 t) := by
        ext S hS
        rw [Measure.map_apply NNReal.continuous_coe.measurable hS,
          Measure.restrict_apply (NNReal.continuous_coe.measurable hS),
          Measure.restrict_apply hS, nnvolume_apply]
        congr 1; ext x; simp only [mem_image, mem_inter_iff, mem_preimage, mem_Ioc]
        exact ⟨by rintro ⟨u, ⟨huS, hu0, hut⟩, rfl⟩
                  exact ⟨huS, NNReal.coe_pos.mpr hu0, ht₀_coe ▸ NNReal.coe_le_coe.mpr hut⟩,
          fun ⟨hxS, hx0, hxt⟩ ↦
            ⟨⟨x, hx0.le⟩, ⟨hxS, hx0, NNReal.coe_le_coe.mp (ht₀_coe.symm ▸ hxt)⟩, rfl⟩⟩
      rw [← hmap, integral_map NNReal.continuous_coe.aemeasurable (by
        rw [hmap]
        exact (hφ_cont.mono
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).aestronglyMeasurable
          measurableSet_Ioc)]
      exact integral_congr_ae (.of_forall fun s ↦ by simp [φ])
    let Drift_n (ω : Ω) : Matrix (Fin d) (Fin d) ℂ :=
      matTimeIntegral (fun s ↦ if (s : WithTop ℝ≥0) ≤ τ ω then
        δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom * D_stop s ω else 0) t₀
    have hIto_int : Integrable (fun ω ↦ Matrix.matrixFrobNorm (Ito_n t₀ ω) ^ 2) P := by
      have heq : (fun ω ↦ Matrix.matrixFrobNorm (Ito_n t₀ ω) ^ 2) =
          fun ω ↦ ∑ r : Fin d, ∑ c : Fin d,
            (indepMultiIto hW (Kn Complex.reCLM r c) t₀ ω ^ 2 +
             indepMultiIto hW (Kn Complex.imCLM r c) t₀ ω ^ 2) := by
        ext ω; rw [Matrix.matrixFrobNorm_sq]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [Ito_n, Matrix.of_apply, Complex.sq_norm, Complex.normSq_apply,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero,
          Complex.add_im, Complex.mul_im, one_mul, zero_add]
        ring
      rw [heq]
      refine integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun c _ ↦ ?_
      exact ((memLp_two_iff_integrable_sq
        (hW.memLp_indepMultiIto hc (hKn_bi Complex.reCLM Complex.abs_re_le_norm r c)
          t₀).aestronglyMeasurable).mp
        (hW.memLp_indepMultiIto hc (hKn_bi Complex.reCLM Complex.abs_re_le_norm r c) t₀)).add
        ((memLp_two_iff_integrable_sq
          (hW.memLp_indepMultiIto hc (hKn_bi Complex.imCLM Complex.abs_im_le_norm r c)
            t₀).aestronglyMeasurable).mp
          (hW.memLp_indepMultiIto hc (hKn_bi Complex.imCLM Complex.abs_im_le_norm r c) t₀))
    have hIto_sq_eq : ∫ ω, Matrix.matrixFrobNorm (Ito_n t₀ ω) ^ 2 ∂P ≤
        (∑ j : Fin q, (‖ε‖ * procFrobSupNorm P T (A j)) ^ 2) *
          ∫ s in Ioc 0 t₀, (∫ ω, Matrix.matrixFrobNorm (D_stop s ω) ^ 2 ∂P) ∂nnvolume := by
      have hint_rc (r c : Fin d) (φc : ℂ →L[ℝ] ℝ) (hφc : ∀ z, ‖φc z‖ ≤ ‖z‖) :
          Integrable (fun ω ↦ indepMultiIto hW (Kn φc r c) t₀ ω ^ 2) P :=
        (memLp_two_iff_integrable_sq
          (hW.memLp_indepMultiIto hc (hKn_bi φc hφc r c) t₀).aestronglyMeasurable).mp
          (hW.memLp_indepMultiIto hc (hKn_bi φc hφc r c) t₀)
      have hIto_sum : ∫ ω, Matrix.matrixFrobNorm (Ito_n t₀ ω) ^ 2 ∂P =
          ∑ r : Fin d, ∑ c : Fin d,
            (∫ ω, indepMultiIto hW (Kn Complex.reCLM r c) t₀ ω ^ 2 ∂P +
             ∫ ω, indepMultiIto hW (Kn Complex.imCLM r c) t₀ ω ^ 2 ∂P) := by
        have heq : (fun ω ↦ Matrix.matrixFrobNorm (Ito_n t₀ ω) ^ 2) =
            fun ω ↦ ∑ r : Fin d, ∑ c : Fin d,
              (indepMultiIto hW (Kn Complex.reCLM r c) t₀ ω ^ 2 +
               indepMultiIto hW (Kn Complex.imCLM r c) t₀ ω ^ 2) := by
          ext ω; rw [Matrix.matrixFrobNorm_sq]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          simp only [Ito_n, Matrix.of_apply, Complex.sq_norm, Complex.normSq_apply,
            Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
            Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero,
            Complex.add_im, Complex.mul_im, one_mul, zero_add]
          ring
        rw [heq]; symm
        have hsplit :
            (∑ r : Fin d, ∑ c : Fin d,
              (∫ ω, indepMultiIto hW (Kn Complex.reCLM r c) t₀ ω ^ 2 ∂P +
               ∫ ω, indepMultiIto hW (Kn Complex.imCLM r c) t₀ ω ^ 2 ∂P)) =
            (∑ r : Fin d, ∑ c : Fin d,
              ∫ ω, indepMultiIto hW (Kn Complex.reCLM r c) t₀ ω ^ 2 ∂P) +
            (∑ r : Fin d, ∑ c : Fin d,
              ∫ ω, indepMultiIto hW (Kn Complex.imCLM r c) t₀ ω ^ 2 ∂P) := by
          simp_rw [Finset.sum_add_distrib]
        have hcoll (φc : ℂ →L[ℝ] ℝ) (hφc : ∀ z, ‖φc z‖ ≤ ‖z‖) :
            (∑ r : Fin d, ∑ c : Fin d, ∫ ω, indepMultiIto hW (Kn φc r c) t₀ ω ^ 2 ∂P) =
            ∫ ω, (∑ r : Fin d, ∑ c : Fin d, indepMultiIto hW (Kn φc r c) t₀ ω ^ 2) ∂P := by
          have hr (r : Fin d) :
              (∑ c : Fin d, ∫ ω, indepMultiIto hW (Kn φc r c) t₀ ω ^ 2 ∂P) =
              ∫ ω, (∑ c : Fin d, indepMultiIto hW (Kn φc r c) t₀ ω ^ 2) ∂P :=
            (integral_finsetSum _ fun c _ ↦ hint_rc r c φc hφc).symm
          simp_rw [hr]
          exact (integral_finsetSum _ fun r _ ↦
            integrable_finsetSum _ fun c _ ↦ hint_rc r c φc hφc).symm
        rw [hsplit, hcoll Complex.reCLM Complex.abs_re_le_norm,
          hcoll Complex.imCLM Complex.abs_im_le_norm,
          ← integral_add
            (integrable_finsetSum _ fun r _ ↦
              integrable_finsetSum _ fun c _ ↦ hint_rc r c Complex.reCLM Complex.abs_re_le_norm)
            (integrable_finsetSum _ fun r _ ↦
              integrable_finsetSum _ fun c _ ↦ hint_rc r c Complex.imCLM Complex.abs_im_le_norm)]
        exact integral_congr_ae (.of_forall fun ω ↦ by
          simp_rw [← Finset.sum_add_distrib])
      rw [hIto_sum]
      have hisom (r c : Fin d) (φc : ℂ →L[ℝ] ℝ) (hφc : ∀ z, ‖φc z‖ ≤ ‖z‖) :
          ∫ ω, indepMultiIto hW (Kn φc r c) t₀ ω ^ 2 ∂P =
            ∑ j : Fin q, ∫ ω, (∫ s in Ioc 0 t₀, (Kn φc r c j s ω) ^ 2 ∂nnvolume) ∂P := by
        rw [hW.integral_sq_indepMultiIto hc (hKn_bi φc hφc r c) t₀]
        simp only [multiItoQuadVar_apply, itoQuadVar_def]
        exact integral_finsetSum _ fun j _ ↦ by
          have hbi := hKn_bi φc hφc r c j
          have hprod := (memLp_two_iff_integrable_sq
            (hbi.1.mono ℱ.predictable_le_prod).aestronglyMeasurable).mp
            (by simpa [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hbi.2 t₀)
          exact hprod.integral_prod_right
      simp_rw [hisom _ _ Complex.reCLM Complex.abs_re_le_norm,
        hisom _ _ Complex.imCLM Complex.abs_im_le_norm]
      have hKn_prod_int (r c : Fin d) (φc : ℂ →L[ℝ] ℝ) (hφc : ∀ z, ‖φc z‖ ≤ ‖z‖) (j : Fin q) :
          Integrable (fun p : ℝ≥0 × Ω ↦ (Kn φc r c j p.1 p.2) ^ 2)
            ((nnvolume.restrict (Ioc 0 t₀)).prod P) :=
        (memLp_two_iff_integrable_sq
          ((hKn_bi φc hφc r c j).1.mono ℱ.predictable_le_prod).aestronglyMeasurable).mp
          (by simpa [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using
            (hKn_bi φc hφc r c j).2 t₀)
      have hsum_eq :
          ∑ r : Fin d, ∑ c : Fin d,
            ((∑ j : Fin q,
                ∫ ω, (∫ s in Ioc 0 t₀, (Kn Complex.reCLM r c j s ω) ^ 2 ∂nnvolume) ∂P) +
             (∑ j : Fin q,
                ∫ ω, (∫ s in Ioc 0 t₀, (Kn Complex.imCLM r c j s ω) ^ 2 ∂nnvolume) ∂P)) =
          ∑ j : Fin q, ∫ p : ℝ≥0 × Ω,
            (∑ r : Fin d, ∑ c : Fin d,
              ((Kn Complex.reCLM r c j p.1 p.2) ^ 2 + (Kn Complex.imCLM r c j p.1 p.2) ^ 2))
            ∂((nnvolume.restrict (Ioc 0 t₀)).prod P) := by
        have h1 (r c : Fin d) (φc : ℂ →L[ℝ] ℝ) (hφc : ∀ z, ‖φc z‖ ≤ ‖z‖) (j : Fin q) :
            ∫ ω, (∫ s in Ioc 0 t₀, (Kn φc r c j s ω) ^ 2 ∂nnvolume) ∂P =
              ∫ p : ℝ≥0 × Ω, (Kn φc r c j p.1 p.2) ^ 2
                ∂((nnvolume.restrict (Ioc 0 t₀)).prod P) :=
          (integral_prod_symm _ (hKn_prod_int r c φc hφc j)).symm
        simp_rw [h1 _ _ Complex.reCLM Complex.abs_re_le_norm,
          h1 _ _ Complex.imCLM Complex.abs_im_le_norm, ← Finset.sum_add_distrib]
        have hswap_cj :
            (∑ r : Fin d, ∑ c : Fin d, ∑ j : Fin q,
              (∫ p : ℝ≥0 × Ω, (Kn Complex.reCLM r c j p.1 p.2) ^ 2
                ∂((nnvolume.restrict (Ioc 0 t₀)).prod P) +
               ∫ p : ℝ≥0 × Ω, (Kn Complex.imCLM r c j p.1 p.2) ^ 2
                ∂((nnvolume.restrict (Ioc 0 t₀)).prod P))) =
            ∑ j : Fin q, ∑ r : Fin d, ∑ c : Fin d,
              (∫ p : ℝ≥0 × Ω, (Kn Complex.reCLM r c j p.1 p.2) ^ 2
                ∂((nnvolume.restrict (Ioc 0 t₀)).prod P) +
               ∫ p : ℝ≥0 × Ω, (Kn Complex.imCLM r c j p.1 p.2) ^ 2
                ∂((nnvolume.restrict (Ioc 0 t₀)).prod P)) := by
          rw [Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm, Finset.sum_comm]
        rw [hswap_cj]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsplit :
            (∑ r : Fin d, ∑ c : Fin d,
              (∫ p : ℝ≥0 × Ω, (Kn Complex.reCLM r c j p.1 p.2) ^ 2
                ∂((nnvolume.restrict (Ioc 0 t₀)).prod P) +
               ∫ p : ℝ≥0 × Ω, (Kn Complex.imCLM r c j p.1 p.2) ^ 2
                ∂((nnvolume.restrict (Ioc 0 t₀)).prod P))) =
            (∑ r : Fin d, ∑ c : Fin d,
              ∫ p : ℝ≥0 × Ω, (Kn Complex.reCLM r c j p.1 p.2) ^ 2
                ∂((nnvolume.restrict (Ioc 0 t₀)).prod P)) +
            (∑ r : Fin d, ∑ c : Fin d,
              ∫ p : ℝ≥0 × Ω, (Kn Complex.imCLM r c j p.1 p.2) ^ 2
                ∂((nnvolume.restrict (Ioc 0 t₀)).prod P)) := by
          simp_rw [Finset.sum_add_distrib]
        have hcoll (φc : ℂ →L[ℝ] ℝ) (hφc : ∀ z, ‖φc z‖ ≤ ‖z‖) :
            (∑ r : Fin d, ∑ c : Fin d,
              ∫ p : ℝ≥0 × Ω, (Kn φc r c j p.1 p.2) ^ 2
                ∂((nnvolume.restrict (Ioc 0 t₀)).prod P)) =
            ∫ p : ℝ≥0 × Ω, (∑ r : Fin d, ∑ c : Fin d, (Kn φc r c j p.1 p.2) ^ 2)
              ∂((nnvolume.restrict (Ioc 0 t₀)).prod P) := by
          have hr (r : Fin d) :
              (∑ c : Fin d, ∫ p : ℝ≥0 × Ω, (Kn φc r c j p.1 p.2) ^ 2
                ∂((nnvolume.restrict (Ioc 0 t₀)).prod P)) =
              ∫ p : ℝ≥0 × Ω, (∑ c : Fin d, (Kn φc r c j p.1 p.2) ^ 2)
                ∂((nnvolume.restrict (Ioc 0 t₀)).prod P) :=
            (integral_finsetSum _ fun c _ ↦ hKn_prod_int r c φc hφc j).symm
          simp_rw [hr]
          exact (integral_finsetSum _ fun r _ ↦
            integrable_finsetSum _ fun c _ ↦ hKn_prod_int r c φc hφc j).symm
        rw [hsplit, hcoll Complex.reCLM Complex.abs_re_le_norm,
          hcoll Complex.imCLM Complex.abs_im_le_norm,
          ← integral_add
            (integrable_finsetSum _ fun r _ ↦
              integrable_finsetSum _ fun c _ ↦
                hKn_prod_int r c Complex.reCLM Complex.abs_re_le_norm j)
            (integrable_finsetSum _ fun r _ ↦
              integrable_finsetSum _ fun c _ ↦
                hKn_prod_int r c Complex.imCLM Complex.abs_im_le_norm j)]
        exact integral_congr_ae (.of_forall fun p ↦ by
          simp_rw [← Finset.sum_add_distrib])
      rw [hsum_eq]
      have htonelli : ∫ p : ℝ≥0 × Ω, Matrix.matrixFrobNorm (D_stop p.1 p.2) ^ 2
          ∂((nnvolume.restrict (Ioc 0 t₀)).prod P) =
          ∫ s in Ioc 0 t₀, (∫ ω, Matrix.matrixFrobNorm (D_stop s ω) ^ 2 ∂P) ∂nnvolume :=
        integral_prod _ hDstop_prod_int
      rw [← htonelli, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← integral_const_mul]
      refine integral_mono_ae
        (integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun c _ ↦
          (hKn_prod_int r c Complex.reCLM Complex.abs_re_le_norm j).add
            (hKn_prod_int r c Complex.imCLM Complex.abs_im_le_norm j))
        (hDstop_prod_int.const_mul _) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
        Measure.quasiMeasurePreserving_snd.ae (hbound_ae.and hD_cont)] with ⟨s, ω⟩ hs ⟨hbd, hcD⟩
      have hc_cap : Continuous (fun u : ℝ≥0 ↦ Dcap u ω) :=
        hcD.comp_continuous (continuous_id.min continuous_const)
          fun u ↦ ⟨zero_le, min_le_right u T⟩
      by_cases hstau : (s : WithTop ℝ≥0) ≤ τ ω
      · have hleft : predictableLeftSample Dcap s ω = D_stop s ω := by
          rw [predictableLeftSample_eq_of_continuous hc_cap s]; dsimp only [D_stop]
          rw [stoppedProcess_eq_of_le hstau]
        have hclamp : clampFrob ((n : ℝ) + 1) (predictableLeftSample Dcap s ω) = D_stop s ω := by
          rw [hleft, clampFrob_eq_of_le (hbd.2.1 s)]
        have hsum_frob :
            ∑ r : Fin d, ∑ c : Fin d,
              ((Kn Complex.reCLM r c j s ω) ^ 2 + (Kn Complex.imCLM r c j s ω) ^ 2) =
            Matrix.matrixFrobNorm (ε • (clampedPredMatrix ℱ P T (A j) s ω).map Complex.ofRealHom *
              D_stop s ω) ^ 2 := by
          rw [Matrix.matrixFrobNorm_sq]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          simp only [Kn, hstau, ↓reduceIte, hclamp, Complex.reCLM_apply, Complex.imCLM_apply,
            Complex.sq_norm, Complex.normSq_apply]; ring
        rw [hsum_frob, Matrix.smul_mul, Matrix.matrixFrobNorm_smul]
        have hfrob : ‖ε‖ * Matrix.matrixFrobNorm
            ((clampedPredMatrix ℱ P T (A j) s ω).map Complex.ofRealHom * D_stop s ω) ≤
            (‖ε‖ * procFrobSupNorm P T (A j)) * Matrix.matrixFrobNorm (D_stop s ω) :=
          (mul_le_mul_of_nonneg_left ((frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((frobNorm_ofReal_matrix _).symm ▸ (frobNorm_clampedPredMatrix_le ℱ P T (A j) s ω).1)
            (Matrix.matrixFrobNorm_nonneg _))) (norm_nonneg ε)).trans_eq (mul_assoc _ _ _).symm
        exact (pow_le_pow_left₀
          (mul_nonneg (norm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)) hfrob 2).trans_eq
          (mul_pow _ _ 2)
      · simp only [Kn, hstau, ↓reduceIte, zero_pow two_ne_zero, add_zero, Finset.sum_const_zero]
        positivity
    have hDrift_aem : AEStronglyMeasurable
        (fun ω ↦ Matrix.matrixFrobNorm (Drift_n ω) ^ 2) P :=
      ((Matrix.continuous_matrixFrobNorm.comp_aestronglyMeasurable
        ((hD_stop_meas t₀).sub hIto_aem)).pow 2).congr
        (hDstop_eq_ae.mono fun ω hω ↦ by
          dsimp only [Pi.pow_apply, Pi.sub_apply]
          rw [← eq_sub_of_add_eq (hω t₀ ht₀_T).symm])
    have hDrift_int : Integrable (fun ω ↦ Matrix.matrixFrobNorm (Drift_n ω) ^ 2) P := by
      have hD_int : Integrable (fun ω ↦ Matrix.matrixFrobNorm (D_stop t₀ ω) ^ 2) P :=
        (integrable_const (((n : ℝ) + 1) ^ 2)).mono'
          ((Matrix.continuous_matrixFrobNorm.comp_aestronglyMeasurable (hD_stop_meas t₀)).pow 2)
          (hbound_ae.mono fun ω hbd ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _) (hbd.2.1 t₀) 2)
      refine ((hD_int.add hIto_int).const_mul 2).mono' hDrift_aem ?_
      filter_upwards [hDstop_eq_ae] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsub : Drift_n ω = D_stop t₀ ω - Ito_n t₀ ω := eq_sub_of_add_eq (hω t₀ ht₀_T).symm
      rw [hsub]
      have hle := frobNorm_sub_le (D_stop t₀ ω) (Ito_n t₀ ω)
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (Matrix.matrixFrobNorm (D_stop t₀ ω) -
        Matrix.matrixFrobNorm (Ito_n t₀ ω)),
        Matrix.matrixFrobNorm_nonneg (D_stop t₀ ω - Ito_n t₀ ω),
        Matrix.matrixFrobNorm_nonneg (D_stop t₀ ω),
        Matrix.matrixFrobNorm_nonneg (Ito_n t₀ ω)]
    have hDrift_sq_le : ∫ ω, Matrix.matrixFrobNorm (Drift_n ω) ^ 2 ∂P ≤
        ((T : ℝ) * (‖δ‖ * procFrobSupNorm P T B) ^ 2) *
          ∫ s in Ioc 0 t₀, (∫ ω, Matrix.matrixFrobNorm (D_stop s ω) ^ 2 ∂P) ∂nnvolume := by
      have hDrift_ae_le : ∀ᵐ ω ∂P,
          Matrix.matrixFrobNorm (Drift_n ω) ^ 2 ≤
            ((T : ℝ) * (‖δ‖ * procFrobSupNorm P T B) ^ 2) *
              ∫ s in Ioc 0 t₀, Matrix.matrixFrobNorm (D_stop s ω) ^ 2 ∂nnvolume := by
        have hB1 := (isBoundedProgMatrixProcess_def ℱ P T B ▸ hB).1
        have hB_meas : Measurable (Function.uncurry (clampedPredMatrix ℱ P T B)) :=
          ((isStronglyPredictable_clampedPredMatrix P T hB1).mono
            ℱ.predictable_le_prod).measurable
        filter_upwards [hbound_ae] with ω hbd
        have hmeas_B : Measurable (fun s : ℝ≥0 ↦ clampedPredMatrix ℱ P T B s ω) :=
          hB_meas.comp (measurable_id.prodMk measurable_const)
        let M (s : ℝ≥0) : Matrix (Fin d) (Fin d) ℂ :=
          if (s : WithTop ℝ≥0) ≤ τ ω then
            δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom * D_stop s ω
          else 0
        have hM_meas : Measurable M :=
          Measurable.ite (measurableSet_le_withTop (τ ω))
            (((continuous_const_smul δ).comp continuous_map_ofRealMatrix).measurable.comp hmeas_B
              |>.mul hbd.2.2.measurable) measurable_const
        have hM_sq (r c : Fin d) : IntegrableOn (fun s ↦ ‖M s r c‖ ^ 2) (Ioc 0 t₀) nnvolume := by
          refine (integrable_const ((‖δ‖ * procFrobSupNorm P T B * ((n : ℝ) + 1)) ^ 2)).mono'
            ((((continuous_apply c).comp (continuous_apply r :
              Continuous (fun X : Matrix (Fin d) (Fin d) ℂ ↦ X r))).measurable.comp
                hM_meas).aestronglyMeasurable.norm.pow 2) (.of_forall fun s ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hle : ‖M s r c‖ ≤ ‖δ‖ * procFrobSupNorm P T B * ((n : ℝ) + 1) := by
            dsimp only [M]; split_ifs with hs
            · refine ((Matrix.norm_apply_le_l2_opNorm _ r c).trans
                (Matrix.l2_opNorm_le_matrixFrobNorm _)).trans ?_
              rw [Matrix.smul_mul, Matrix.matrixFrobNorm_smul]
              refine (mul_le_mul_of_nonneg_left ((frobNorm_mul_le _ _).trans (mul_le_mul
                ((frobNorm_ofReal_matrix _).symm ▸
                  (frobNorm_clampedPredMatrix_le ℱ P T B s ω).1)
                (hbd.2.1 s) (Matrix.matrixFrobNorm_nonneg _) (procFrobSupNorm_nonneg P T B)))
                (norm_nonneg δ)).trans_eq (mul_assoc _ _ _).symm
            · rw [Matrix.zero_apply, norm_zero]
              exact mul_nonneg (mul_nonneg (norm_nonneg _) (procFrobSupNorm_nonneg P T B))
                (by positivity)
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        have hcs := frobNorm_sq_matTimeIntegral_le hM_sq fun r c ↦
          (((continuous_apply c).comp (continuous_apply r :
            Continuous (fun X : Matrix (Fin d) (Fin d) ℂ ↦ X r))).measurable.comp
              hM_meas).aestronglyMeasurable
        have hM_frob_le (s : ℝ≥0) : Matrix.matrixFrobNorm (M s) ^ 2 ≤
            (‖δ‖ * procFrobSupNorm P T B) ^ 2 * Matrix.matrixFrobNorm (D_stop s ω) ^ 2 := by
          dsimp only [M]; split_ifs with hs
          · rw [Matrix.smul_mul, Matrix.matrixFrobNorm_smul]
            have hf : ‖δ‖ * Matrix.matrixFrobNorm
                ((clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom * D_stop s ω) ≤
                (‖δ‖ * procFrobSupNorm P T B) * Matrix.matrixFrobNorm (D_stop s ω) :=
              (mul_le_mul_of_nonneg_left ((frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
                ((frobNorm_ofReal_matrix _).symm ▸
                  (frobNorm_clampedPredMatrix_le ℱ P T B s ω).1)
                (Matrix.matrixFrobNorm_nonneg _))) (norm_nonneg δ)).trans_eq
                (mul_assoc _ _ _).symm
            exact (pow_le_pow_left₀
              (mul_nonneg (norm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)) hf 2).trans_eq
              (mul_pow _ _ 2)
          · rw [Matrix.matrixFrobNorm_zero, zero_pow two_ne_zero]; positivity
        have hM_frob_int : IntegrableOn (fun s ↦ Matrix.matrixFrobNorm (M s) ^ 2) (Ioc 0 t₀)
            nnvolume := by
          have heq : (fun s ↦ Matrix.matrixFrobNorm (M s) ^ 2) =
              fun s ↦ ∑ r : Fin d, ∑ c : Fin d, ‖M s r c‖ ^ 2 :=
            funext fun s ↦ Matrix.matrixFrobNorm_sq (M s)
          rw [heq]; exact integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun c _ ↦
            hM_sq r c
        have hD_frob_int : IntegrableOn (fun s ↦ Matrix.matrixFrobNorm (D_stop s ω) ^ 2)
            (Ioc 0 t₀) nnvolume :=
          (integrable_const (((n : ℝ) + 1) ^ 2)).mono'
            ((Matrix.continuous_matrixFrobNorm.comp hbd.2.2).pow 2).aestronglyMeasurable
            (.of_forall fun s ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _) (hbd.2.1 s) 2)
        have hint_le : ∫ s in Ioc 0 t₀, Matrix.matrixFrobNorm (M s) ^ 2 ∂nnvolume ≤
            (‖δ‖ * procFrobSupNorm P T B) ^ 2 *
              ∫ s in Ioc 0 t₀, Matrix.matrixFrobNorm (D_stop s ω) ^ 2 ∂nnvolume := by
          rw [← integral_const_mul]
          exact integral_mono hM_frob_int (hD_frob_int.const_mul _) hM_frob_le
        calc Matrix.matrixFrobNorm (Drift_n ω) ^ 2
            ≤ (t₀ : ℝ) * ∫ s in Ioc 0 t₀, Matrix.matrixFrobNorm (M s) ^ 2 ∂nnvolume := hcs
          _ ≤ (T : ℝ) * ((‖δ‖ * procFrobSupNorm P T B) ^ 2 *
                ∫ s in Ioc 0 t₀, Matrix.matrixFrobNorm (D_stop s ω) ^ 2 ∂nnvolume) :=
              mul_le_mul (NNReal.coe_le_coe.mpr ht₀_T) hint_le
                (integral_nonneg fun _ ↦ sq_nonneg _) T.coe_nonneg
          _ = _ := by ring
      calc ∫ ω, Matrix.matrixFrobNorm (Drift_n ω) ^ 2 ∂P
          ≤ ∫ ω, ((T : ℝ) * (‖δ‖ * procFrobSupNorm P T B) ^ 2) *
              (∫ s in Ioc 0 t₀, Matrix.matrixFrobNorm (D_stop s ω) ^ 2 ∂nnvolume) ∂P :=
            integral_mono_ae hDrift_int ((hDstop_prod_int.integral_prod_right).const_mul _)
              hDrift_ae_le
        _ = ((T : ℝ) * (‖δ‖ * procFrobSupNorm P T B) ^ 2) *
              ∫ s in Ioc 0 t₀, (∫ ω, Matrix.matrixFrobNorm (D_stop s ω) ^ 2 ∂P) ∂nnvolume := by
            rw [integral_const_mul,
              ← integral_prod_symm (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (D_stop p.1 p.2) ^ 2)
                hDstop_prod_int,
              integral_prod _ hDstop_prod_int]
    have hD_int : Integrable (fun ω ↦ Matrix.matrixFrobNorm (D_stop t₀ ω) ^ 2) P :=
      (integrable_const (((n : ℝ) + 1) ^ 2)).mono'
        ((Matrix.continuous_matrixFrobNorm.comp_aestronglyMeasurable (hD_stop_meas t₀)).pow 2)
        (hbound_ae.mono fun ω hbd ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _) (hbd.2.1 t₀) 2)
    have hpt : ∀ᵐ ω ∂P, Matrix.matrixFrobNorm (D_stop t₀ ω) ^ 2 ≤
        2 * Matrix.matrixFrobNorm (Drift_n ω) ^ 2 + 2 * Matrix.matrixFrobNorm (Ito_n t₀ ω) ^ 2 := by
      filter_upwards [hDstop_eq_ae] with ω hω
      rw [hω t₀ ht₀_T]
      have hle := Matrix.matrixFrobNorm_add_le (Drift_n ω) (Ito_n t₀ ω)
      nlinarith [sq_nonneg (Matrix.matrixFrobNorm (Drift_n ω) -
        Matrix.matrixFrobNorm (Ito_n t₀ ω)),
        Matrix.matrixFrobNorm_nonneg (Drift_n ω + Ito_n t₀ ω)]
    have hstep1 : φ t ≤ 2 * ∫ ω, Matrix.matrixFrobNorm (Drift_n ω) ^ 2 ∂P +
        2 * ∫ ω, Matrix.matrixFrobNorm (Ito_n t₀ ω) ^ 2 ∂P := by
      dsimp only [φ]
      calc ∫ ω, Matrix.matrixFrobNorm (D_stop t₀ ω) ^ 2 ∂P
          ≤ ∫ ω, (2 * Matrix.matrixFrobNorm (Drift_n ω) ^ 2 +
              2 * Matrix.matrixFrobNorm (Ito_n t₀ ω) ^ 2) ∂P :=
            integral_mono_ae hD_int ((hDrift_int.const_mul 2).add (hIto_int.const_mul 2)) hpt
        _ = 2 * ∫ ω, Matrix.matrixFrobNorm (Drift_n ω) ^ 2 ∂P +
              2 * ∫ ω, Matrix.matrixFrobNorm (Ito_n t₀ ω) ^ 2 ∂P := by
            rw [integral_add (hDrift_int.const_mul 2) (hIto_int.const_mul 2),
              integral_const_mul, integral_const_mul]
    rw [zero_add, hφ_int_eq]
    dsimp only [K]
    linarith [hstep1, hDrift_sq_le, hIto_sq_eq]
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hK_nn hgronwall_ineq
  have hD_stop_zero_at (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂P, D_stop t ω = 0 := by
    have hle0 : φ (t : ℝ) ≤ 0 := by
      simpa using hgron (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    have hge0 : 0 ≤ φ (t : ℝ) := integral_nonneg fun _ ↦ sq_nonneg _
    have heq0 : ∫ ω, Matrix.matrixFrobNorm (D_stop t ω) ^ 2 ∂P = 0 := by
      have h1 : φ (t : ℝ) = 0 := le_antisymm hle0 hge0
      simpa [φ] using h1
    have hD_int : Integrable (fun ω ↦ Matrix.matrixFrobNorm (D_stop t ω) ^ 2) P :=
      (integrable_const (((n : ℝ) + 1) ^ 2)).mono'
        ((Matrix.continuous_matrixFrobNorm.comp_aestronglyMeasurable (hD_stop_meas t)).pow 2)
        (hbound_ae.mono fun ω hbd ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _) (hbd.2.1 t) 2)
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hD_int).mp heq0
    exact hae0.mono fun ω hω ↦
      norm_eq_zero.mp (le_antisymm
        ((Matrix.l2_opNorm_le_matrixFrobNorm _).trans_eq (sq_eq_zero_iff.mp hω)) (norm_nonneg _))
  filter_upwards [hbound_ae, hD_stop_zero_at T le_rfl,
    ae_all_iff.mpr fun q : ℚ≥0 ↦ hD_stop_zero_at (min (q : ℝ≥0) T) (min_le_right _ _)]
    with ω hbd hT0 hq0 t ht
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact hT0
  · by_contra hne
    have hpos : 0 < dist (D_stop t ω) 0 := dist_pos.mpr hne
    obtain ⟨δ', hδ', hball⟩ := Metric.continuousAt_iff.mp (hbd.2.2.continuousAt (x := t))
      (dist (D_stop t ω) 0) hpos
    obtain ⟨q_rat, htq, hqT⟩ := exists_rat_btwn
      (lt_min (NNReal.coe_lt_coe.mpr hlt) (lt_add_of_pos_right (t : ℝ) hδ'))
    let q : ℚ≥0 := ⟨q_rat, Rat.cast_nonneg.mp (t.coe_nonneg.trans_lt htq).le⟩
    have hq_le : (q : ℝ≥0) ≤ T := NNReal.coe_le_coe.mp (hqT.le.trans (min_le_left _ _))
    have hdist : dist (q : ℝ≥0) t < δ' := by
      have hq_coe : ((q : ℝ≥0) : ℝ) = q_rat := rfl
      rw [NNReal.dist_eq, hq_coe, abs_of_pos (sub_pos.mpr htq)]
      exact sub_lt_iff_lt_add'.mpr (hqT.trans_le (min_le_right _ _))
    have h0q : D_stop (q : ℝ≥0) ω = 0 := by simpa [min_eq_left hq_le] using hq0 q
    have hlt_self := hball hdist
    rw [h0q, dist_comm] at hlt_self
    exact lt_irrefl _ hlt_self

/-- Pathwise uniqueness (indistinguishability on `[0, T]`) for the complex-parameter linear matrix
Itô SDE `\label{eq:SDE_linear_eps}`. -/
theorem paramLinearSDE_unique_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (ε δ : ℂ)
    {X₁ X₂ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ}
    (hX₁ : IsParamLinearSDESolution ℱ P hW T A B ε δ X₁)
    (hX₂ : IsParamLinearSDESolution ℱ P hW T A B ε δ X₂) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X₁ t ω = X₂ t ω := by
  have := hW.isProbabilityMeasure
  let D (t : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℂ := X₁ t ω - X₂ t ω
  have hD_ad : ∀ t ≤ T, Measurable[ℱ t] (D t) :=
    fun t ht ↦ (hX₁.adapted_on t ht).sub (hX₂.adapted_on t ht)
  have hD_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ D t ω) (Icc 0 T) :=
    (hX₁.ae_continuousOn.and hX₂.ae_continuousOn).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2
  have hD0_ae : ∀ᵐ ω ∂P, D 0 ω = 0 := paramDiff_zero_ae hW hc hA ε δ hX₁ hX₂
  rcases eq_or_lt_of_le (zero_le : 0 ≤ T) with hT0 | hT_pos
  · subst hT0
    exact hD0_ae.mono fun ω hω t ht ↦ sub_eq_zero.mp (le_antisymm ht zero_le ▸ hω)
  have hD_sde := paramDiff_sde hW hc hA hB ε δ hX₁ hX₂
  have hD_stop_zero (n : ℕ) :=
    paramDiff_stopped_gronwall_zero hW hc hT_pos hA hB ε δ hD_ad hD_cont hD0_ae hD_sde n
  have hY_cont (n : ℕ) := diffTruncNorm_ae_continuous hD_cont hD0_ae n
  filter_upwards [hD_cont, hD0_ae, ae_all_iff.mpr hY_cont, ae_all_iff.mpr hD_stop_zero]
    with ω hcD h0 hcY hstop0
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Matrix.continuous_matrixFrobNorm.comp_continuousOn hcD)
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hlt (s : ℝ≥0) (hs : s ≤ T) : diffTruncNorm T D n s ω < (n : ℝ) + 1 := by
    dsimp only [diffTruncNorm]
    by_cases hs0 : s = 0
    · simp only [hs0, ↓reduceIte]; positivity
    · simp only [hs0, hs, ↓reduceIte]
      have hMs : Matrix.matrixFrobNorm (D s ω) ≤ M := by
        simpa [Real.norm_of_nonneg (Matrix.matrixFrobNorm_nonneg _)] using hM s ⟨zero_le, hs⟩
      exact (min_le_left _ _).trans_lt (hMs.trans_lt (hn.trans (lt_add_one (n : ℝ))))
  have hτ_eq : rawHittingTime (diffTruncNorm T D n) ((n : ℝ) + 1) T ω = T :=
    rawHittingTime_eq_horizon_of_lt (diffTruncNorm_bounds T D n) (diffTruncNorm_zero T D n)
      (by positivity) (hcY n) hlt
  intro t ht
  have hzero := hstop0 n t ht
  rw [stoppedProcess_eq_of_le (hτ_eq.symm ▸ WithTop.coe_le_coe.mpr ht)] at hzero
  dsimp only [D] at hzero
  rw [min_eq_left ht] at hzero
  exact sub_eq_zero.mp hzero

/-! ### 2. Real-Parameter Flow and Real Linear Matrix SDE -/

/-- Real-parameter linear matrix stochastic flow obtained by taking the entrywise real part of
`paramFlow` at real parameters `(ε, δ) ∈ ℝ × ℝ`. -/
def realFlow {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ε δ : ℝ) (t : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  (paramFlow hW T A B (ε : ℂ) (δ : ℂ) t ω).map Complex.re

/-- Definitional expansion of `realFlow`. -/
theorem realFlow_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ε δ : ℝ) (t : ℝ≥0) (ω : Ω) :
    realFlow hW T A B ε δ t ω = (paramFlow hW T A B (ε : ℂ) (δ : ℂ) t ω).map Complex.re := by
  unfold realFlow; rfl

/-- Complexifying `realFlow hW T A B ε δ` recovers `paramFlow hW T A B (ε : ℂ) (δ : ℂ)`. -/
theorem map_ofReal_realFlow {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ε δ : ℝ) (t : ℝ≥0) (ω : Ω) :
    (realFlow hW T A B ε δ t ω).map Complex.ofRealHom =
      paramFlow hW T A B (ε : ℂ) (δ : ℂ) t ω := by
  rw [realFlow_def, paramFlow_real_eq_map_ofReal]
  ext r c; simp

private lemma realDiffIntegrand_isStronglyPredictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {d q : ℕ}
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    {X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX_ad : ∀ t ≤ T, Measurable[ℱ t] (X t)) (j : Fin q) (r c : Fin d) :
    IsStronglyPredictable ℱ (fun s ω ↦ realDiffIntegrand ℱ T A X j s ω r c) := by
  have hAj := (isBoundedProgMatrixProcess_def ℱ P T (A j) ▸ hA j).1
  have hleft : IsStronglyPredictable ℱ (predictableLeftSample (fun u ω ↦ X (min u T) ω)) :=
    isStronglyPredictable_predictableLeftSample fun t ↦
      ((hX_ad (min t T) (min_le_right t T)).mono
        (ℱ.mono (min_le_left t T)) le_rfl).stronglyMeasurable
  have hbase : IsStronglyPredictable ℱ (fun s ω ↦
      (progToPredMatrix ℱ (A j) s ω *
        predictableLeftSample (fun u ω' ↦ X (min u T) ω') s ω) r c) :=
    ((continuous_apply c).comp (continuous_apply r :
      Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M r))).comp_stronglyMeasurable
      (continuous_mul.comp_stronglyMeasurable
        ((isStronglyPredictable_progToPredMatrix hAj).prodMk hleft))
  have heq : (fun s ω ↦ realDiffIntegrand ℱ T A X j s ω r c) =
      fun s ω ↦ if s ≤ T then (progToPredMatrix ℱ (A j) s ω *
        predictableLeftSample (fun u ω' ↦ X (min u T) ω') s ω) r c else 0 := by
    ext s ω; rw [realDiffIntegrand_def]; split_ifs <;> simp
  exact heq ▸ isStronglyPredictable_ite_le_const T hbase

/-- Strong existence for the real linear matrix Itô SDE `\label{eq:SDE_linear_b}`:
`realFlow hW T A B 1 1` satisfies `IsLinearSDESolution ℱ P hW T A B`. -/
theorem realFlow_isLinearSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) :
    IsLinearSDESolution ℱ P hW T A B (realFlow hW T A B 1 1) := by
  have := hW.isProbabilityMeasure
  have hsol := paramFlow_isParamLinearSDESolution hW hc hA hB (1 : ℂ) (1 : ℂ)
  let Xℝ := realFlow hW T A B 1 1
  let Xℂ := paramFlow hW T A B 1 1
  have hXeq (t : ℝ≥0) (ω : Ω) : Xℂ t ω = (Xℝ t ω).map Complex.ofRealHom := by
    simpa [Xℂ, Xℝ] using (map_ofReal_realFlow hW T A B 1 1 t ω).symm
  have hXℝ_ad : ∀ t ≤ T, Measurable[ℱ t] (Xℝ t) := fun t ht ↦ by
    have heq : Xℝ t = fun ω ↦ (Xℂ t ω).map Complex.re :=
      funext fun ω ↦ realFlow_def hW T A B 1 1 t ω
    rw [heq]; exact continuous_map_reMatrix.measurable.comp (hsol.adapted_on t ht)
  have hXℝ_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Xℝ t ω) (Icc 0 T) :=
    hsol.ae_continuousOn.mono fun ω hω ↦
      (continuous_map_reMatrix.comp_continuousOn hω).congr fun t _ ↦
        (realFlow_def hW T A B 1 1 t ω).symm
  refine ⟨hXℝ_ad, hXℝ_cont, ?_⟩
  have hito_eq (r c : Fin d) :
      multiLocalItoIntegral hW (fun j s ω ↦ (paramDiffIntegrand ℱ T A 1 Xℂ j s ω r c).re) ≡ᵐ[P]
      multiLocalItoIntegral hW (fun j s ω ↦ realDiffIntegrand ℱ T A Xℝ j s ω r c) := by
    have hloc1 (j : Fin q) :=
      locallyBrownianIntegrable_paramDiff_clm hA 1 hsol.adapted_on hsol.ae_continuousOn
        Complex.reCLM Complex.abs_re_le_norm j r c
    refine multiLocalItoIntegral_congr_indist hW hc hloc1
      (fun j ↦ realDiffIntegrand_isStronglyPredictable hA hXℝ_ad j r c) fun j _ ↦ ?_
    filter_upwards [hXℝ_cont, hsol.ae_continuousOn] with ω hcℝ hcℂ
    refine .of_forall fun s ↦ ?_
    have hcℝ_cap : Continuous (fun u : ℝ≥0 ↦ Xℝ (min u T) ω) :=
      hcℝ.comp_continuous (continuous_id.min continuous_const) fun u ↦ ⟨zero_le, min_le_right u T⟩
    have hcℂ_cap : Continuous (fun u : ℝ≥0 ↦ Xℂ (min u T) ω) :=
      hcℂ.comp_continuous (continuous_id.min continuous_const) fun u ↦ ⟨zero_le, min_le_right u T⟩
    rw [paramDiffIntegrand_def, realDiffIntegrand_def]
    split_ifs with hs
    · rw [predictableLeftSample_eq_of_continuous hcℂ_cap s,
        predictableLeftSample_eq_of_continuous hcℝ_cap s, hXeq, one_smul, ← Matrix.map_mul]
      simp
    · simp
  filter_upwards [hsol.ae_integral_eq,
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦ hito_eq r c] with ω hω hito t ht
  have h1 := congrArg (Matrix.map · Complex.re) (hω t ht)
  have hlhs : (Xℂ t ω).map Complex.re = Xℝ t ω := by
    rw [hXeq]; ext r c; simp
  have hdrift : (matTimeIntegral (fun s ↦ (1 : ℂ) • (B s ω).map Complex.ofRealHom * Xℂ s ω) t).map
      Complex.re = matTimeIntegral (fun s ↦ B s ω * Xℝ s ω) t := by
    have heq : (fun s ↦ (1 : ℂ) • (B s ω).map Complex.ofRealHom * Xℂ s ω) =
        fun s ↦ (B s ω * Xℝ s ω).map Complex.ofRealHom := funext fun s ↦ by
      rw [one_smul, hXeq, Matrix.map_mul]
    rw [heq, ← matTimeIntegral_map_ofReal]; ext r c; simp
  have hdiff : (matLocalItoIntegralComplex hW (paramDiffIntegrand ℱ T A 1 Xℂ) t ω).map Complex.re =
      matLocalItoIntegral hW (realDiffIntegrand ℱ T A Xℝ) t ω := by
    ext r c
    simp only [Matrix.map_apply, matLocalItoIntegralComplex_apply, matLocalItoIntegral_apply,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, add_zero]
    exact hito r c t
  have hrhs : (1 + matTimeIntegral (fun s ↦ (1 : ℂ) • (B s ω).map Complex.ofRealHom * Xℂ s ω) t +
      matLocalItoIntegralComplex hW (paramDiffIntegrand ℱ T A 1 Xℂ) t ω).map Complex.re =
      1 + matTimeIntegral (fun s ↦ B s ω * Xℝ s ω) t +
        matLocalItoIntegral hW (realDiffIntegrand ℱ T A Xℝ) t ω := by
    ext r c
    have h1r : ((1 : Matrix (Fin d) (Fin d) ℂ) r c).re = (1 : Matrix (Fin d) (Fin d) ℝ) r c := by
      by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc]
    simp only [Matrix.map_apply, Matrix.add_apply, Complex.add_re, h1r]
    rw [← Matrix.map_apply (f := Complex.re) (M := matTimeIntegral _ t), hdrift,
      ← Matrix.map_apply (f := Complex.re) (M := matLocalItoIntegralComplex _ _ t ω), hdiff]
  exact hlhs.symm.trans (h1.trans hrhs)

private lemma isLinearSDESolution_map_ofReal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    {X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsLinearSDESolution ℱ P hW T A B X) :
    IsParamLinearSDESolution ℱ P hW T A B 1 1 (fun t ω ↦ (X t ω).map Complex.ofRealHom) := by
  have := hW.isProbabilityMeasure
  let Xℂ (t : ℝ≥0) (ω : Ω) := (X t ω).map Complex.ofRealHom
  have hXℂ_ad : ∀ t ≤ T, Measurable[ℱ t] (Xℂ t) :=
    fun t ht ↦ continuous_map_ofRealMatrix.measurable.comp (hX.adapted_on t ht)
  have hXℂ_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Xℂ t ω) (Icc 0 T) :=
    hX.ae_continuousOn.mono fun _ hω ↦ continuous_map_ofRealMatrix.comp_continuousOn hω
  refine ⟨hXℂ_ad, hXℂ_cont, ?_⟩
  have hre_eq (r c : Fin d) :
      multiLocalItoIntegral hW (fun j s ω ↦ (paramDiffIntegrand ℱ T A 1 Xℂ j s ω r c).re) ≡ᵐ[P]
      multiLocalItoIntegral hW (fun j s ω ↦ realDiffIntegrand ℱ T A X j s ω r c) := by
    have hloc1 (j : Fin q) :=
      locallyBrownianIntegrable_paramDiff_clm hA 1 hXℂ_ad hXℂ_cont
        Complex.reCLM Complex.abs_re_le_norm j r c
    refine multiLocalItoIntegral_congr_indist hW hc hloc1
      (fun j ↦ realDiffIntegrand_isStronglyPredictable hA hX.adapted_on j r c) fun j _ ↦ ?_
    filter_upwards [hX.ae_continuousOn, hXℂ_cont] with ω hcℝ hcℂ
    refine .of_forall fun s ↦ ?_
    have hcℝ_cap : Continuous (fun u : ℝ≥0 ↦ X (min u T) ω) :=
      hcℝ.comp_continuous (continuous_id.min continuous_const) fun u ↦ ⟨zero_le, min_le_right u T⟩
    have hcℂ_cap : Continuous (fun u : ℝ≥0 ↦ Xℂ (min u T) ω) :=
      hcℂ.comp_continuous (continuous_id.min continuous_const) fun u ↦ ⟨zero_le, min_le_right u T⟩
    rw [paramDiffIntegrand_def, realDiffIntegrand_def]
    split_ifs with hs
    · rw [predictableLeftSample_eq_of_continuous hcℂ_cap s,
        predictableLeftSample_eq_of_continuous hcℝ_cap s]
      dsimp only [Xℂ]; rw [one_smul, ← Matrix.map_mul]; simp
    · simp
  have him_zero (r c : Fin d) :
      multiLocalItoIntegral hW (fun j s ω ↦ (paramDiffIntegrand ℱ T A 1 Xℂ j s ω r c).im) ≡ᵐ[P]
      0 := by
    have hloc1 (j : Fin q) :=
      locallyBrownianIntegrable_paramDiff_clm hA 1 hXℂ_ad hXℂ_cont
        Complex.imCLM Complex.abs_im_le_norm j r c
    have h0_pred : IsStronglyPredictable ℱ (fun _ _ ↦ (0 : ℝ)) := stronglyMeasurable_const
    have h1 := multiLocalItoIntegral_congr_indist hW hc hloc1 (fun _ ↦ h0_pred)
      fun j _ ↦ by
        filter_upwards [hX.ae_continuousOn, hXℂ_cont] with ω _ hcℂ
        refine .of_forall fun s ↦ ?_
        have hcℂ_cap : Continuous (fun u : ℝ≥0 ↦ Xℂ (min u T) ω) :=
          hcℂ.comp_continuous (continuous_id.min continuous_const)
            fun u ↦ ⟨zero_le, min_le_right u T⟩
        rw [paramDiffIntegrand_def]; split_ifs with hs
        · rw [predictableLeftSample_eq_of_continuous hcℂ_cap s]
          dsimp only [Xℂ]; rw [one_smul, ← Matrix.map_mul]; simp
        · simp
    simp only [Complex.imCLM_apply] at h1
    have h0 (j : Fin q) :=
      (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_zero_indist (hc j)
    filter_upwards [h1, ae_all_iff.mpr h0] with ω hω1 hω0 t
    rw [hω1 t, multiLocalItoIntegral_apply]
    simp only [Pi.zero_apply]
    exact Finset.sum_eq_zero fun j _ ↦ hω0 j t
  filter_upwards [hX.ae_integral_eq,
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦ hre_eq r c,
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦ him_zero r c] with ω hω hre him t ht
  have h1 := congrArg (Matrix.map · Complex.ofRealHom) (hω t ht)
  change ((X t ω).map Complex.ofRealHom) = _
  rw [h1]
  ext r c
  have hdrift : (matTimeIntegral (fun s ↦ B s ω * X s ω) t).map Complex.ofRealHom =
      matTimeIntegral (fun s ↦ (1 : ℂ) • (B s ω).map Complex.ofRealHom * Xℂ s ω) t := by
    rw [matTimeIntegral_map_ofReal]
    exact matTimeIntegral_congr_ae (.of_forall fun s ↦ by
      simp [Xℂ])
  have h1c : ((1 : Matrix (Fin d) (Fin d) ℝ) r c : ℂ) = (1 : Matrix (Fin d) (Fin d) ℂ) r c := by
    by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc]
  simp only [Matrix.map_apply, Matrix.add_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_add, h1c,
    matLocalItoIntegral_apply, matLocalItoIntegralComplex_apply]
  rw [← Complex.ofRealHom_eq_coe, ← Matrix.map_apply (f := Complex.ofRealHom)
    (M := matTimeIntegral _ t), hdrift, hre r c t, him r c t]
  simp [Xℂ]

/-- Pathwise uniqueness (indistinguishability on `[0, T]`) for the real linear matrix Itô SDE
`\label{eq:SDE_linear_b}`. -/
theorem linearSDE_unique_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B)
    {X₁ X₂ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX₁ : IsLinearSDESolution ℱ P hW T A B X₁)
    (hX₂ : IsLinearSDESolution ℱ P hW T A B X₂) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X₁ t ω = X₂ t ω := by
  have huniq := paramLinearSDE_unique_ae hW hc hA hB 1 1
    (isLinearSDESolution_map_ofReal hW hc hA hX₁)
    (isLinearSDESolution_map_ofReal hW hc hA hX₂)
  exact huniq.mono fun ω hω t ht ↦ by
    have h := congrArg (Matrix.map · Complex.re) (hω t ht)
    ext r c; simpa using congrFun (congrFun h r) c

end Papers.arxiv_2001_01098

end
end
