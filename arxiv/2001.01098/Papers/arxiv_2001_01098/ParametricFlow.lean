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

public import Papers.arxiv_2001_01098.ParametricLinearSDE

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bivariate Picard Stochastic Flow, Measurability, and `L^{2m}` Summability

Defines the bivariate Picard power-series stochastic flow `paramFlow`, its termwise formal
partial-derivative series `paramFlowEpsDeriv` and `paramFlowDelDeriv`, and its total-degree
partial sums `paramFlowPartialSum` for `\label{eq:SDE_linear_eps}` in Kamm, Pagliarani, and
Pascucci (`arXiv:2001.01098v5`), proving zero-time evaluation, real-parameter reduction,
filtration measurability, and `L^{2m}` (`1 ≤ m`) geometric-factorial summability.

## Main declarations

- `Papers.arxiv_2001_01098.paramFlow`, `paramFlow_def`, `paramFlow_zero_time`,
  `paramFlow_real_eq_map_ofReal`, `measurable_paramFlow`
- `Papers.arxiv_2001_01098.paramFlowEpsDeriv`, `paramFlowEpsDeriv_def`,
  `measurable_paramFlowEpsDeriv`
- `Papers.arxiv_2001_01098.paramFlowDelDeriv`, `paramFlowDelDeriv_def`,
  `measurable_paramFlowDelDeriv`
- `Papers.arxiv_2001_01098.paramFlowPartialSum`, `paramFlowPartialSum_def`
- `Papers.arxiv_2001_01098.summable_eLpNorm_sSup_frobNorm_picardBivCoeff`,
  `memLp_tsum_sSup_frobNorm_picardBivCoeff`

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`, supporting
  `\label{lem:preliminary}`, lines 1733–1806).
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

/-- Bivariate Picard power-series stochastic flow `X^{ε,δ}_t = ∑_{a,b ≥ 0} ε^a δ^b Z_{a,b}(t ∧ T)`
with complex parameters `(ε, δ) ∈ ℂ × ℂ`. -/
def paramFlow {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ε δ : ℂ) (t : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℂ :=
  ∑' p : ℕ × ℕ, (ε ^ p.1 * δ ^ p.2) •
    (picardBivCoeff hW T A B p.1 p.2 (min t T) ω).map Complex.ofRealHom

/-- Definitional expansion of `paramFlow`. -/
theorem paramFlow_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ε δ : ℂ) (t : ℝ≥0) (ω : Ω) :
    paramFlow hW T A B ε δ t ω =
      ∑' p : ℕ × ℕ, (ε ^ p.1 * δ ^ p.2) •
        (picardBivCoeff hW T A B p.1 p.2 (min t T) ω).map Complex.ofRealHom := by
  unfold paramFlow; rfl

/-- Termwise `ε`-derivative power series `∑_{a,b ≥ 0} (a + 1) ε^a δ^b Z_{a+1, b}(t ∧ T)`. -/
def paramFlowEpsDeriv {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ε δ : ℂ) (t : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℂ :=
  ∑' p : ℕ × ℕ, (((p.1 : ℂ) + 1) * ε ^ p.1 * δ ^ p.2) •
    (picardBivCoeff hW T A B (p.1 + 1) p.2 (min t T) ω).map Complex.ofRealHom

/-- Definitional expansion of `paramFlowEpsDeriv`. -/
theorem paramFlowEpsDeriv_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ε δ : ℂ) (t : ℝ≥0) (ω : Ω) :
    paramFlowEpsDeriv hW T A B ε δ t ω =
      ∑' p : ℕ × ℕ, (((p.1 : ℂ) + 1) * ε ^ p.1 * δ ^ p.2) •
        (picardBivCoeff hW T A B (p.1 + 1) p.2 (min t T) ω).map Complex.ofRealHom := by
  unfold paramFlowEpsDeriv; rfl

/-- Termwise `δ`-derivative power series `∑_{a,b ≥ 0} (b + 1) ε^a δ^b Z_{a, b+1}(t ∧ T)`. -/
def paramFlowDelDeriv {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ε δ : ℂ) (t : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℂ :=
  ∑' p : ℕ × ℕ, (((p.2 : ℂ) + 1) * ε ^ p.1 * δ ^ p.2) •
    (picardBivCoeff hW T A B p.1 (p.2 + 1) (min t T) ω).map Complex.ofRealHom

/-- Definitional expansion of `paramFlowDelDeriv`. -/
theorem paramFlowDelDeriv_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ε δ : ℂ) (t : ℝ≥0) (ω : Ω) :
    paramFlowDelDeriv hW T A B ε δ t ω =
      ∑' p : ℕ × ℕ, (((p.2 : ℂ) + 1) * ε ^ p.1 * δ ^ p.2) •
        (picardBivCoeff hW T A B p.1 (p.2 + 1) (min t T) ω).map Complex.ofRealHom := by
  unfold paramFlowDelDeriv; rfl

/-- Total-degree `≤ N` bivariate Picard partial sum `∑_{a + b ≤ N} ε^a δ^b Z_{a,b}(t ∧ T)`. -/
def paramFlowPartialSum {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (N : ℕ) (ε δ : ℂ) (t : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ p.1 + p.2 ≤ N),
    (ε ^ p.1 * δ ^ p.2) •
      (picardBivCoeff hW T A B p.1 p.2 (min t T) ω).map Complex.ofRealHom

/-- Definitional expansion of `paramFlowPartialSum`. -/
theorem paramFlowPartialSum_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (N : ℕ) (ε δ : ℂ) (t : ℝ≥0) (ω : Ω) :
    paramFlowPartialSum hW T A B N ε δ t ω =
      ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ p.1 + p.2 ≤ N),
        (ε ^ p.1 * δ ^ p.2) •
          (picardBivCoeff hW T A B p.1 p.2 (min t T) ω).map Complex.ofRealHom := by
  unfold paramFlowPartialSum; rfl

/-- Entrywise complexification of real matrices is continuous. -/
theorem continuous_map_ofRealMatrix {d : ℕ} :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.map Complex.ofRealHom) :=
  continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp
    ((continuous_apply j).comp (continuous_apply i :
      Continuous (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X i)))

/-- Entrywise real-part projection of complex matrices is continuous. -/
theorem continuous_map_reMatrix {d : ℕ} :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M.map Complex.re) :=
  continuous_matrix fun i j ↦ Complex.continuous_re.comp
    ((continuous_apply j).comp (continuous_apply i :
      Continuous (fun X : Matrix (Fin d) (Fin d) ℂ ↦ X i)))

/-- Frobenius norm invariance under entrywise complexification of real matrices. -/
theorem frobNorm_ofReal_matrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.matrixFrobNorm (M.map Complex.ofRealHom) = Matrix.matrixFrobNorm M := by
  simp [Matrix.matrixFrobNorm_def]

/-- Almost surely in `(ω, s)`, the predictable and clamped modifications of a bounded progressive
matrix process agree with the original process on `[0, T]`. -/
theorem ae_progToPred_eq_clamped_and_self {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {T : ℝ≥0} {d : ℕ}
    {M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hM : IsBoundedProgMatrixProcess ℱ P T M) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Icc 0 T)),
      progToPredMatrix ℱ M s ω = M s ω ∧ clampedPredMatrix ℱ P T M s ω = M s ω := by
  have hM1 := (isBoundedProgMatrixProcess_def ℱ P T M ▸ hM).1
  have hcap : Measurable (fun p : ℝ≥0 × Ω ↦ M (min p.1 T) p.2) :=
    ((hM1.isStronglyProgressive T).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le T))).measurable.comp
      (((measurable_fst.min measurable_const).subtype_mk (h := fun _ ↦ min_le_right _ _)).prodMk
        measurable_snd)
  have hmc : Measurable (Function.uncurry (clampedPredMatrix ℱ P T M)) :=
    ((isStronglyPredictable_clampedPredMatrix P T hM1).mono ℱ.predictable_le_prod).measurable
  have hmp : Measurable (Function.uncurry (progToPredMatrix ℱ M)) :=
    ((isStronglyPredictable_progToPredMatrix hM1).mono ℱ.predictable_le_prod).measurable
  have hm_set : MeasurableSet {p : ℝ≥0 × Ω |
      progToPredMatrix ℱ M p.1 p.2 = M (min p.1 T) p.2 ∧
        clampedPredMatrix ℱ P T M p.1 p.2 = M (min p.1 T) p.2} :=
    (measurableSet_eq_fun hmp hcap).inter (measurableSet_eq_fun hmc hcap)
  have hnull : ((nnvolume.restrict (Icc 0 T)).prod P) ((Icc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc.compl,
      compl_inter_self, measure_empty, zero_mul]
  have hprod : ∀ᵐ p : ℝ≥0 × Ω ∂((nnvolume.restrict (Icc 0 T)).prod P),
      progToPredMatrix ℱ M p.1 p.2 = M (min p.1 T) p.2 ∧
        clampedPredMatrix ℱ P T M p.1 p.2 = M (min p.1 T) p.2 := by
    filter_upwards [progToPredMatrix_ae_eq_prod P T hM1, clampedPredMatrix_ae_eq_prod hM,
      compl_mem_ae_iff.mpr hnull] with ⟨s, ω⟩ h1 h2 hmem
    have hs : s ≤ T := by by_contra hnot; exact hmem ⟨fun hs0T ↦ hnot hs0T.2, trivial⟩
    simpa only [Function.uncurry, min_eq_left hs] using ⟨h1, h2⟩
  refine ((Measure.ae_ae_comm hm_set).mp ((Measure.ae_prod_iff_ae_ae hm_set).mp hprod)).mono
    fun ω hω ↦ ?_
  filter_upwards [hω, ae_restrict_mem measurableSet_Icc] with s hs hsT
  simpa only [min_eq_left hsT.2] using hs

/-- `BrownianIntegrable` for an `ℝ`-linear projection of `c • clamped(M) * Z`. -/
theorem brownianIntegrable_clamped_mul_clm {𝕜 Ω : Type*} [RCLike 𝕜]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} (T : ℝ≥0)
    {M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) 𝕜}
    (hM : IsBoundedProgMatrixProcess ℱ P T M) (hZ_pred : IsStronglyPredictable ℱ Z)
    (hZ_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Z t ω) (Icc 0 T))
    (hZ_int : Integrable (fun ω ↦
      sSup ((fun u ↦ Matrix.matrixFrobNorm (Z u ω)) '' Icc 0 T) ^ 2) P)
    (c : 𝕜) (φ : 𝕜 →L[ℝ] ℝ) (hφ : ∀ z : 𝕜, ‖φ z‖ ≤ ‖z‖) (r col : Fin d) :
    BrownianIntegrable ℱ P (fun s ω ↦
      φ ((c • (clampedPredMatrix ℱ P T M s ω).map (algebraMap ℝ 𝕜) * Z s ω) r col)) := by
  have hM1 := (isBoundedProgMatrixProcess_def ℱ P T M ▸ hM).1
  have hmap_cont : Continuous (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X.map (algebraMap ℝ 𝕜)) :=
    continuous_matrix fun i j ↦ RCLike.continuous_ofReal.comp
      ((continuous_apply j).comp (continuous_apply i :
        Continuous (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X i)))
  have hm_pred := hmap_cont.comp_stronglyMeasurable
    (isStronglyPredictable_clampedPredMatrix P T hM1)
  have hp := continuous_mul.comp_stronglyMeasurable
    (((continuous_const_smul c).comp_stronglyMeasurable hm_pred).prodMk hZ_pred)
  have hab : IsStronglyPredictable ℱ (fun s ω ↦
      φ ((c • (clampedPredMatrix ℱ P T M s ω).map (algebraMap ℝ 𝕜) * Z s ω) r col)) :=
    (φ.continuous.comp ((continuous_apply col).comp (continuous_apply r :
      Continuous (fun X : Matrix (Fin d) (Fin d) 𝕜 ↦ X r)))).comp_stronglyMeasurable hp
  refine ⟨hab, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  refine (memLp_two_iff_integrable_sq
    (hab.mono ℱ.predictable_le_prod).aestronglyMeasurable).mpr ?_
  let K := ‖c‖ * procFrobSupNorm P T M
  let SupZ (ω : Ω) := sSup ((fun u ↦ Matrix.matrixFrobNorm (Z u ω)) '' Icc 0 T)
  have hdom : Integrable (fun p : ℝ≥0 × Ω ↦ (K * SupZ p.2) ^ 2) ((timeMeasure S).prod P) :=
    ((integrable_const (1 : ℝ)).mul_prod (by simpa [SupZ] using hZ_int.const_mul (K ^ 2))).congr
      (.of_forall fun p ↦ by dsimp [K, SupZ]; ring)
  refine hdom.mono' ((hab.mono ℱ.predictable_le_prod).aestronglyMeasurable.pow 2) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hZ_cont] with ⟨s, ω⟩ hcω
  rw [Real.norm_of_nonneg (sq_nonneg _), Function.uncurry_apply_pair]
  by_cases hs : s ≤ T
  · have hb := (isCompact_Icc.image_of_continuousOn
      (Matrix.continuous_matrixFrobNorm.comp_continuousOn hcω)).bddAbove
    have hfrob : Matrix.matrixFrobNorm
        (c • (clampedPredMatrix ℱ P T M s ω).map (algebraMap ℝ 𝕜) * Z s ω) ≤ K * SupZ ω := by
      rw [Matrix.smul_mul, Matrix.matrixFrobNorm_smul]
      have hmul := (Matrix.matrixFrobNorm_mul_le_l2_opNorm_mul
        ((clampedPredMatrix ℱ P T M s ω).map (algebraMap ℝ 𝕜)) (Z s ω)).trans
        (mul_le_mul_of_nonneg_right
          (Matrix.l2_opNorm_le_matrixFrobNorm
            ((clampedPredMatrix ℱ P T M s ω).map (algebraMap ℝ 𝕜)))
          (Matrix.matrixFrobNorm_nonneg _))
      have hfm : ∀ X : Matrix (Fin d) (Fin d) ℝ,
          Matrix.matrixFrobNorm (X.map (algebraMap ℝ 𝕜)) = Matrix.matrixFrobNorm X := fun X ↦ by
        simp [Matrix.matrixFrobNorm_def]
      rw [hfm] at hmul
      exact (mul_le_mul_of_nonneg_left (hmul.trans (mul_le_mul
        (frobNorm_clampedPredMatrix_le ℱ P T M s ω).1 (le_csSup hb ⟨s, ⟨zero_le, hs⟩, rfl⟩)
        (Matrix.matrixFrobNorm_nonneg _) (procFrobSupNorm_nonneg P T M))) (norm_nonneg c)).trans_eq
        (mul_assoc _ _ _).symm
    have hle : |φ ((c • (clampedPredMatrix ℱ P T M s ω).map (algebraMap ℝ 𝕜) * Z s ω) r col)| ≤
        K * SupZ ω :=
      (hφ _).trans (((Matrix.norm_apply_le_l2_opNorm _ r col).trans
        (Matrix.l2_opNorm_le_matrixFrobNorm _)).trans hfrob)
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hle 2)
  · rw [(frobNorm_clampedPredMatrix_le ℱ P T M s ω).2 (not_le.mp hs),
      show (0 : Matrix (Fin d) (Fin d) ℝ).map (algebraMap ℝ 𝕜) = 0 from by ext i j; simp,
      smul_zero, Matrix.zero_mul, Matrix.zero_apply, map_zero, zero_pow two_ne_zero]
    exact sq_nonneg _

/-- Real specialization of `brownianIntegrable_clamped_mul_clm`. -/
theorem brownianIntegrable_clamped_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} (T : ℝ≥0) {M Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM : IsBoundedProgMatrixProcess ℱ P T M) (hZ_pred : IsStronglyPredictable ℱ Z)
    (hZ_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Z t ω) (Icc 0 T))
    (hZ_int : Integrable (fun ω ↦
      sSup ((fun u ↦ Matrix.matrixFrobNorm (Z u ω)) '' Icc 0 T) ^ 2) P) (r col : Fin d) :
    BrownianIntegrable ℱ P (fun s ω ↦ (clampedPredMatrix ℱ P T M s ω * Z s ω) r col) := by
  simpa using brownianIntegrable_clamped_mul_clm T hM hZ_pred hZ_cont hZ_int
    (1 : ℝ) (ContinuousLinearMap.id ℝ ℝ) (fun _ ↦ le_rfl) r col

private lemma ae_picardBivCoeff_zero_time {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (a b : ℕ) :
    ∀ᵐ ω ∂P, picardBivCoeff hW T A B a b 0 ω = if a = 0 ∧ b = 0 then 1 else 0 := by
  have := hW.isProbabilityMeasure
  rcases a with _ | a'
  · rcases b with _ | b'
    · exact .of_forall fun ω ↦ by simp [picardBivCoeff_zero_zero]
    · exact .of_forall fun ω ↦ by simp [picardBivCoeff_zero_succ, matTimeIntegral_zero_time]
  · have hbi (j : Fin q) (r c : Fin d) := brownianIntegrable_clamped_mul T (hA j)
      (isStronglyPredictable_picardBivCoeff hW hc hA hB a' b)
      ((ae_continuous_picardBivCoeff hW hc hA hB a' b).mono fun _ h ↦ h.continuousOn)
      (integral_pow_sSup_frobNorm_picardBivCoeff_le hW hc hA hB a' b (m := 1) le_rfl le_rfl).1 r c
    filter_upwards [ae_all_iff.mpr fun r : Fin d ↦ ae_all_iff.mpr fun c : Fin d ↦
      hW.indepMultiIto_zero_time_ae_eq hc (hbi · r c)] with ω hω
    ext r c
    have h0 : indepMultiIto hW (fun j s ω' ↦
        (clampedPredMatrix ℱ P T (A j) s ω' * picardBivCoeff hW T A B a' b s ω') r c) 0 ω = 0 :=
      by simpa only [Pi.zero_apply] using hω r c
    rcases b with _ | b'
    · rw [picardBivCoeff_succ_zero, matItoIntegral_apply, h0,
        ite_eq_right_iff.mpr (by omega), Matrix.zero_apply]
    · rw [picardBivCoeff_succ_succ, Matrix.add_apply, matItoIntegral_apply, h0,
        matTimeIntegral_zero_time, Matrix.zero_apply, add_zero,
        ite_eq_right_iff.mpr (by omega), Matrix.zero_apply]

/-- `P`-almost surely, `paramFlow hW T A B ε δ 0 ω = 1` simultaneously for all `ε, δ : ℂ`. -/
theorem paramFlow_zero_time {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) :
    ∀ᵐ ω ∂P, ∀ ε δ : ℂ, paramFlow hW T A B ε δ 0 ω = 1 := by
  filter_upwards [ae_all_iff.mpr fun p : ℕ × ℕ ↦
    ae_picardBivCoeff_zero_time hW hc hA hB p.1 p.2] with ω hω ε δ
  rw [paramFlow_def, min_eq_left zero_le]
  refine (tsum_eq_single (0, 0) fun p hp ↦ ?_).trans (by simp [hω (0, 0)])
  have hnot : ¬ (p.1 = 0 ∧ p.2 = 0) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
  rw [hω p, ite_eq_right hnot,
    show (0 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofRealHom = 0 by ext i j; simp, smul_zero]

/-- Real-parameter specialization: for `ε, δ : ℝ`, `paramFlow hW T A B (ε : ℂ) (δ : ℂ) t ω`
equals the complexification of the real bivariate Picard series. -/
theorem paramFlow_real_eq_map_ofReal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (ε δ : ℝ) (t : ℝ≥0) (ω : Ω) :
    paramFlow hW T A B (ε : ℂ) (δ : ℂ) t ω =
      (∑' p : ℕ × ℕ, (ε ^ p.1 * δ ^ p.2) •
        picardBivCoeff hW T A B p.1 p.2 (min t T) ω).map Complex.ofRealHom := by
  have hd_sq : Real.sqrt ((Fintype.card (Fin d) * Fintype.card (Fin d) : ℕ) : ℝ) = (d : ℝ) := by
    rw [Fintype.card_fin, Nat.cast_mul, ← sq, Real.sqrt_sq (Nat.cast_nonneg d)]
  let ofR : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M.map Complex.ofRealHom,
        map_add' := fun _ _ ↦ by ext i j; simp, map_smul' := fun _ _ ↦ by ext i j; simp }
      (d : ℝ) fun M ↦ (Matrix.l2_opNorm_le_matrixFrobNorm _).trans <|
        (frobNorm_ofReal_matrix M ▸
          Matrix.matrixFrobNorm_le_sqrt_card_mul_l2_opNorm M).trans_eq (by rw [hd_sq])
  let reM : Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M.map Complex.re,
        map_add' := fun _ _ ↦ by ext i j; simp, map_smul' := fun _ _ ↦ by ext i j; simp }
      (d : ℝ) fun M ↦ (Matrix.l2_opNorm_le_matrixFrobNorm _).trans <| by
        have hf : Matrix.matrixFrobNorm (M.map Complex.re) ≤ Matrix.matrixFrobNorm M :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (by simpa using Complex.abs_re_le_norm (M i j)) 2)
        exact (hf.trans (Matrix.matrixFrobNorm_le_sqrt_card_mul_l2_opNorm M)).trans_eq
          (by rw [hd_sq])
  let fℝ : ℕ × ℕ → Matrix (Fin d) (Fin d) ℝ :=
    fun p ↦ (ε ^ p.1 * δ ^ p.2) • picardBivCoeff hW T A B p.1 p.2 (min t T) ω
  have hterm (p : ℕ × ℕ) : ofR (fℝ p) = ((ε : ℂ) ^ p.1 * (δ : ℂ) ^ p.2) •
      (picardBivCoeff hW T A B p.1 p.2 (min t T) ω).map Complex.ofRealHom := by
    ext i j; simp [ofR, fℝ]
  rw [paramFlow_def]; simp_rw [← hterm]
  change ∑' p, ofR (fℝ p) = ofR (∑' p, fℝ p)
  by_cases hsum : Summable fℝ
  · exact (ofR.map_tsum hsum).symm
  · have hnsum : ¬ Summable (fun p ↦ ofR (fℝ p)) := fun h ↦ hsum <|
      (reM.summable h).congr fun p ↦ by ext i j; simp [reM, ofR]
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hnsum, map_zero]

private lemma measurable_tsum_matrix {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    {f : ℕ × ℕ → Ω → Matrix (Fin d) (Fin d) ℂ} (hf : ∀ p, Measurable (f p)) :
    Measurable (fun ω ↦ ∑' p : ℕ × ℕ, f p ω) := by
  let s (k : ℕ) : Finset (ℕ × ℕ) := Finset.range k ×ˢ Finset.range k
  have hs_cof : Tendsto s atTop atTop := tendsto_atTop_atTop.mpr fun A ↦
    ⟨max (A.sup Prod.fst) (A.sup Prod.snd) + 1, fun k hk ⟨a, b⟩ hab ↦ Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ((Finset.le_sup (f := Prod.fst) hab).trans
        (le_max_left _ _) |>.trans_lt hk),
       Finset.mem_range.mpr ((Finset.le_sup (f := Prod.snd) hab).trans
        (le_max_right _ _) |>.trans_lt hk)⟩⟩
  let C : Set Ω := {ω | Summable (fun p ↦ f p ω)}
  have hC_eq : C = ⋂ n : ℕ, ⋃ k : ℕ, ⋂ A : Finset (ℕ × ℕ), ⋂ (_ : Disjoint A (s k)),
      {ω | ‖∑ p ∈ A, f p ω‖ < 1 / ((n : ℝ) + 1)} := by
    ext ω; simp only [C, mem_ofPred_eq, mem_iInter, mem_iUnion, summable_iff_vanishing_norm]
    exact ⟨fun h n ↦ let ⟨s₀, hs₀⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
      let ⟨k, hk⟩ := (tendsto_atTop.mp hs_cof s₀).exists; ⟨k, fun A hA ↦ hs₀ A (hA.mono_right hk)⟩,
      fun h ε hε ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt hε; let ⟨k, hk⟩ := h n
      ⟨s k, fun A hA ↦ (hk A hA).trans hn⟩⟩
  have hC_meas : MeasurableSet C := hC_eq ▸ MeasurableSet.iInter fun n ↦
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iInter fun A ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (continuous_norm.measurable.comp (Finset.measurable_sum A fun p _ ↦ hf p))
        measurable_const
  have hlim : StronglyMeasurable (fun ω ↦ limUnder atTop (fun k ↦ ∑ p ∈ s k, f p ω)) :=
    StronglyMeasurable.limUnder fun k ↦
      (Finset.measurable_sum (s k) fun p _ ↦ hf p).stronglyMeasurable
  rw [show (fun ω ↦ ∑' p : ℕ × ℕ, f p ω) =
      C.indicator (fun ω ↦ limUnder atTop (fun k ↦ ∑ p ∈ s k, f p ω)) from funext fun ω ↦ by
    by_cases hω : ω ∈ C
    · rw [indicator_of_mem hω]; exact (hω.hasSum.comp hs_cof).limUnder_eq.symm
    · rw [indicator_of_notMem hω, tsum_eq_zero_of_not_summable hω]]
  exact (hlim.indicator hC_meas).measurable

private lemma measurable_bivSeries {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (aOff bOff : ℕ) (c : ℕ × ℕ → ℂ) (t : ℝ≥0) :
    Measurable[ℱ t] (fun ω ↦ ∑' p : ℕ × ℕ, c p •
      (picardBivCoeff hW T A B (p.1 + aOff) (p.2 + bOff) (min t T) ω).map Complex.ofRealHom) := by
  let : MeasurableSpace Ω := ℱ t
  exact measurable_tsum_matrix fun p ↦ (continuous_const_smul _).measurable.comp
    (continuous_map_ofRealMatrix.measurable.comp
      (((isStronglyPredictable_picardBivCoeff hW hc hA hB (p.1 + aOff)
        (p.2 + bOff)).stronglyAdapted (min t T)).mono (ℱ.mono (min_le_left t T)) |>.measurable))

/-- `paramFlow hW T A B ε δ t` is `ℱ t`-measurable on any raw filtration `ℱ`. -/
theorem measurable_paramFlow {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (ε δ : ℂ) (t : ℝ≥0) :
    Measurable[ℱ t] (paramFlow hW T A B ε δ t) :=
  (funext (paramFlow_def hW T A B ε δ t)) ▸
    measurable_bivSeries hW hc hA hB 0 0 (fun p ↦ ε ^ p.1 * δ ^ p.2) t

/-- `paramFlowEpsDeriv hW T A B ε δ t` is `ℱ t`-measurable on any raw filtration `ℱ`. -/
theorem measurable_paramFlowEpsDeriv {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (ε δ : ℂ) (t : ℝ≥0) :
    Measurable[ℱ t] (paramFlowEpsDeriv hW T A B ε δ t) :=
  (funext (paramFlowEpsDeriv_def hW T A B ε δ t)) ▸
    measurable_bivSeries hW hc hA hB 1 0 (fun p ↦ ((p.1 : ℂ) + 1) * ε ^ p.1 * δ ^ p.2) t

/-- `paramFlowDelDeriv hW T A B ε δ t` is `ℱ t`-measurable on any raw filtration `ℱ`. -/
theorem measurable_paramFlowDelDeriv {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (ε δ : ℂ) (t : ℝ≥0) :
    Measurable[ℱ t] (paramFlowDelDeriv hW T A B ε δ t) :=
  (funext (paramFlowDelDeriv_def hW T A B ε δ t)) ▸
    measurable_bivSeries hW hc hA hB 0 1 (fun p ↦ ((p.2 : ℂ) + 1) * ε ^ p.1 * δ ^ p.2) t

private lemma summable_pow_div_factorial_rpow {X : ℝ} (hX : 0 ≤ X) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun a : ℕ ↦ X ^ a / ((a.factorial : ℝ) ^ (1 / (k : ℝ)))) := by
  let N := Nat.ceil ((2 * X) ^ k)
  let u (a : ℕ) := X ^ a / ((a.factorial : ℝ) ^ (1 / (k : ℝ)))
  have hstep (a : ℕ) (ha : N ≤ a) : u (a + 1) ≤ (1 / 2 : ℝ) * u a := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have ha1 : (2 * X) ^ k ≤ (a : ℝ) + 1 :=
      (Nat.le_ceil _).trans (by linarith [show (N : ℝ) ≤ a by exact_mod_cast ha])
    have h2X : 2 * X ≤ ((a : ℝ) + 1) ^ (1 / (k : ℝ)) := by
      have hr : ((2 * X) ^ k) ^ (1 / (k : ℝ)) = 2 * X := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hk_pos.ne', Real.rpow_one]
      exact hr ▸ Real.rpow_le_rpow (by positivity) ha1 (by positivity)
    have hfac : (((a + 1).factorial : ℝ) ^ (1 / (k : ℝ))) =
        ((a : ℝ) + 1) ^ (1 / (k : ℝ)) * (a.factorial : ℝ) ^ (1 / (k : ℝ)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      push_cast; rfl
    have heq : u (a + 1) = (X / ((a : ℝ) + 1) ^ (1 / (k : ℝ))) * u a := by
      dsimp [u]; rw [pow_succ, hfac]; ring
    exact heq ▸ mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (by linarith))
      (by positivity)
  have hbound (j : ℕ) : u (N + j) ≤ u N * (1 / 2 : ℝ) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, pow_succ]
      exact (hstep (N + j) (Nat.le_add_right N j)).trans
        ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (by ring))
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun j ↦ by simpa only [add_comm N j] using hbound j) (summable_geometric_two.mul_left (u N))

private lemma sSup_Icc_eq_max_iSup_rat {g : ℝ≥0 → ℝ} {t : ℝ≥0} (hg : ContinuousOn g (Icc 0 t))
    (hg0 : ∀ r, 0 ≤ g r) :
    sSup (g '' Icc 0 t) = max (g t) (⨆ q : ℚ≥0, if (q : ℝ≥0) ≤ t then g q else 0) := by
  have hbdd : BddAbove (g '' Icc 0 t) := (isCompact_Icc.image_of_continuousOn hg).bddAbove
  have hbdd_q : BddAbove (range fun q : ℚ≥0 ↦ if (q : ℝ≥0) ≤ t then g q else 0) :=
    ⟨sSup (g '' Icc 0 t), by
      rintro _ ⟨q, rfl⟩; dsimp only; split_ifs with hqt
      { exact le_csSup hbdd ⟨_, ⟨zero_le, hqt⟩, rfl⟩ }
      { exact (hg0 0).trans (le_csSup hbdd ⟨0, left_mem_Icc.mpr zero_le, rfl⟩) }⟩
  refine le_antisymm (csSup_le ⟨g 0, 0, left_mem_Icc.mpr zero_le, rfl⟩ ?_) (max_le
    (le_csSup hbdd ⟨t, right_mem_Icc.mpr zero_le, rfl⟩) (ciSup_le fun q ↦ by
      split_ifs with hqt
      · exact le_csSup hbdd ⟨_, ⟨zero_le, hqt⟩, rfl⟩
      · exact (hg0 0).trans (le_csSup hbdd ⟨0, left_mem_Icc.mpr zero_le, rfl⟩)))
  rintro _ ⟨r, hr, rfl⟩; rcases eq_or_lt_of_le hr.2 with rfl | hrt
  · exact le_max_left _ _
  · refine le_max_of_le_right (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hg r hr) ε hε
    obtain ⟨q_rat, hrq, hqt⟩ := exists_rat_btwn
      (lt_min (NNReal.coe_lt_coe.mpr hrt) (lt_add_of_pos_right (r : ℝ) hδ))
    let q : ℚ≥0 := ⟨q_rat, Rat.cast_nonneg.mp (r.coe_nonneg.trans_lt hrq).le⟩
    have hqt' : (q : ℝ≥0) ≤ t := NNReal.coe_le_coe.mp (hqt.le.trans (min_le_left _ _))
    have hdist : dist (q : ℝ≥0) r < δ := by
      have hq_coe : ((q : ℝ≥0) : ℝ) = q_rat := rfl
      rw [NNReal.dist_eq, hq_coe, abs_of_pos (sub_pos.mpr hrq)]
      exact sub_lt_iff_lt_add'.mpr (hqt.trans_le (min_le_right _ _))
    have hgq := (abs_lt.mp (by simpa only [Real.dist_eq] using hball ⟨zero_le, hqt'⟩ hdist)).1
    linarith [le_ciSup_of_le hbdd_q q (by rw [ite_eq_left hqt'])]

/-- `AEStronglyMeasurable` of the running-maximum Frobenius norm over `[0, t]`. -/
theorem aestronglyMeasurable_sSup_frob_Icc {𝕜 Ω : Type*} [RCLike 𝕜] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} {t : ℝ≥0} {Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) 𝕜}
    (hZ_meas : ∀ r : ℝ≥0, r ≤ t → Measurable (fun ω ↦ Z r ω))
    (hZ_cont : ∀ᵐ ω ∂P, ContinuousOn (fun r ↦ Z r ω) (Icc 0 t)) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun r ↦ Matrix.matrixFrobNorm (Z r ω)) '' Icc 0 t)) P := by
  have hm : Measurable (fun ω ↦ max (Matrix.matrixFrobNorm (Z t ω))
      (⨆ q : ℚ≥0, if (q : ℝ≥0) ≤ t then Matrix.matrixFrobNorm (Z q ω) else 0)) :=
    (Matrix.continuous_matrixFrobNorm.measurable.comp (hZ_meas t le_rfl)).max
      (Measurable.iSup fun q ↦ by
        by_cases hqt : (q : ℝ≥0) ≤ t
        · simp only [hqt, ↓reduceIte]
          exact Matrix.continuous_matrixFrobNorm.measurable.comp (hZ_meas q hqt)
        · simp only [hqt, ↓reduceIte]; exact measurable_const)
  exact hm.aestronglyMeasurable.congr (hZ_cont.mono fun ω hω ↦
    (sSup_Icc_eq_max_iSup_rat (Matrix.continuous_matrixFrobNorm.comp_continuousOn hω)
      fun _ ↦ Matrix.matrixFrobNorm_nonneg _).symm)

/-- Nonnegativity of `sSup_{r ∈ [0, t]} ‖picardBivCoeff hW T A B a b r ω‖_F`. -/
theorem sSup_frobNorm_picard_nonneg {d q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {T : ℝ≥0}
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (a b : ℕ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B a b r ω)) '' Icc 0 t) := by
  by_cases hbdd : BddAbove
      ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B a b r ω)) '' Icc 0 t)
  · exact (Matrix.matrixFrobNorm_nonneg _).trans (le_csSup hbdd ⟨0, left_mem_Icc.mpr zero_le, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

private lemma lintegral_enorm_rpow_eq_ofReal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {m : ℕ} {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable (fun ω ↦ f ω ^ (2 * m)) P) :
    ∫⁻ ω, ‖f ω‖ₑ ^ ((2 * m : ℕ) : ℝ) ∂P = ENNReal.ofReal (∫ ω, f ω ^ (2 * m) ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall fun ω ↦ pow_nonneg (hf_nn ω) _)]
  exact lintegral_congr fun ω ↦ by
    rw [Real.eNorm_eq_ofReal (hf_nn ω), ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (hf_nn ω)]

/-- `MemLp f (2 * m) P` criterion from integrability of `f ^ (2 * m)` for nonnegative `f`. -/
theorem memLp_two_mul_of_integrable_pow {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {m : ℕ} (hm : 1 ≤ m) {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_aem : AEStronglyMeasurable f P) (hf_int : Integrable (fun ω ↦ f ω ^ (2 * m)) P) :
    MemLp f (2 * m : ℕ) P := by
  have hne0 : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hne0 (ENNReal.natCast_ne_top _)
    hf_aem, ENNReal.toReal_natCast, lintegral_enorm_rpow_eq_ofReal hf_nn hf_int]
  exact ENNReal.ofReal_lt_top

/-- `L^{2m}` (`1 ≤ m`) geometric-factorial summability of the running-maximum Frobenius norms of
`picardBivCoeff hW T A B a b` on `[0, t]`. -/
theorem summable_eLpNorm_sSup_frobNorm_picardBivCoeff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ≥0} (ht : t ≤ T) {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun p : ℕ × ℕ ↦ R ^ (p.1 + p.2) *
      (eLpNorm (fun ω ↦ sSup ((fun r ↦ Matrix.matrixFrobNorm
        (picardBivCoeff hW T A B p.1 p.2 r ω)) '' Icc 0 t)) (2 * m : ℕ) P).toReal) := by
  have := hW.isProbabilityMeasure
  let C1 := picardDiffConst m d q P T A; let C2 := picardDriftConst m P T B
  have hC1 : 0 ≤ C1 := picardDiffConst_nonneg hm d q P T A
  have hC2 : 0 ≤ C2 := picardDriftConst_nonneg m P T B
  let expInv : ℝ := 1 / ((2 * m : ℕ) : ℝ)
  have hexp_pos : 0 < expInv := by positivity
  let X1 : ℝ := R * (C1 ^ expInv) * ((t : ℝ) ^ (1 / 2 : ℝ))
  let X2 : ℝ := R * (C2 ^ expInv) * (t : ℝ)
  have hprod : Summable (fun p : ℕ × ℕ ↦ ((d : ℝ) ^ (1 / 2 : ℝ)) *
      (X1 ^ p.1 / ((p.1.factorial : ℝ) ^ expInv) *
        (X2 ^ p.2 / ((p.2.factorial : ℝ) ^ expInv)))) :=
    ((summable_pow_div_factorial_rpow (X := X1) (by positivity) (k := 2 * m)
      (by omega)).mul_of_nonneg (summable_pow_div_factorial_rpow (X := X2) (by positivity)
        (k := 2 * m) (by omega)) (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (pow_nonneg hR _) ENNReal.toReal_nonneg)
    (fun p ↦ ?_) hprod
  let S (ω : Ω) :=
    sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B p.1 p.2 r ω)) '' Icc 0 t)
  obtain ⟨hint, hbd⟩ := integral_pow_sSup_frobNorm_picardBivCoeff_le hW hc hA hB p.1 p.2 hm ht
  have haesm : AEStronglyMeasurable S P := aestronglyMeasurable_sSup_frob_Icc
    (fun r _ ↦ ((isStronglyPredictable_picardBivCoeff hW hc hA hB p.1 p.2).stronglyAdapted r).mono
      (ℱ.le r) |>.measurable)
    ((ae_continuous_picardBivCoeff hW hc hA hB p.1 p.2).mono fun _ hω ↦ hω.continuousOn)
  have hne0 : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne0 (ENNReal.natCast_ne_top _) haesm,
    ENNReal.toReal_natCast,
    lintegral_enorm_rpow_eq_ofReal (sSup_frobNorm_picard_nonneg hW p.1 p.2 t) hint,
    ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun ω ↦
      pow_nonneg (sSup_frobNorm_picard_nonneg hW _ _ _ ω) _)]
  have hint_nn : 0 ≤ ∫ ω, S ω ^ (2 * m) ∂P :=
    integral_nonneg fun ω ↦ pow_nonneg (sSup_frobNorm_picard_nonneg hW p.1 p.2 t ω) _
  have hrpow_bd := Real.rpow_le_rpow hint_nn hbd hexp_pos.le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpow_mul (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : (x ^ k) ^ expInv = (x ^ expInv) ^ k := by
    rw [← Real.rpow_natCast x k, ← Real.rpow_natCast (x ^ expInv) k, ← Real.rpow_mul hx,
      ← Real.rpow_mul hx, mul_comm]
  have h_eq : R ^ (p.1 + p.2) * ((d : ℝ) ^ m * C1 ^ p.1 * C2 ^ p.2 *
      (t : ℝ) ^ (m * p.1 + 2 * m * p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) ^ expInv =
      ((d : ℝ) ^ (1 / 2 : ℝ)) * (X1 ^ p.1 / ((p.1.factorial : ℝ) ^ expInv) *
        (X2 ^ p.2 / ((p.2.factorial : ℝ) ^ expInv))) := by
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), hpow_mul C1 hC1 p.1, hpow_mul C2 hC2 p.2]
    have hd_rpow : ((d : ℝ) ^ m) ^ expInv = (d : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (d : ℝ) m, ← Real.rpow_mul (Nat.cast_nonneg d)]
      congr 1; dsimp [expInv]; push_cast; field_simp [hm_pos.ne']
    have ht_rpow : ((t : ℝ) ^ (m * p.1 + 2 * m * p.2)) ^ expInv =
        ((t : ℝ) ^ (1 / 2 : ℝ)) ^ p.1 * (t : ℝ) ^ p.2 := by
      rw [pow_add, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (t : ℝ) (m * p.1), ← Real.rpow_natCast (t : ℝ) (2 * m * p.2),
        ← Real.rpow_mul t.coe_nonneg, ← Real.rpow_mul t.coe_nonneg,
        ← Real.rpow_natCast ((t : ℝ) ^ (1 / 2 : ℝ)) p.1, ← Real.rpow_mul t.coe_nonneg,
        ← Real.rpow_natCast (t : ℝ) p.2]
      congr 1 <;> [congr 1; skip] <;> [dsimp [expInv]; dsimp [expInv]] <;>
        push_cast <;> field_simp [hm_pos.ne']
    rw [hd_rpow, ht_rpow, pow_add]; dsimp [X1, X2]; rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
  exact (mul_le_mul_of_nonneg_left hrpow_bd (pow_nonneg hR _)).trans_eq h_eq

private lemma memLp_tsum_nonneg_of_summable_eLpNorm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {m : ℕ} (hm : 1 ≤ m) {f : ℕ × ℕ → Ω → ℝ}
    (hf_nn : ∀ p ω, 0 ≤ f p ω) (hf_lp : ∀ p, MemLp (f p) (2 * m : ℕ) P)
    (hsum : Summable (fun p ↦ (eLpNorm (f p) (2 * m : ℕ) P).toReal)) :
    (∀ᵐ ω ∂P, Summable (fun p ↦ f p ω)) ∧ MemLp (fun ω ↦ ∑' p, f p ω) (2 * m : ℕ) P := by
  have hp0 : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
  have h1p : Fact ((1 : ℝ≥0∞) ≤ (2 * m : ℕ)) := ⟨by exact_mod_cast (by omega : 1 ≤ 2 * m)⟩
  let Flp (p : ℕ × ℕ) : Lp ℝ (2 * m : ℕ) P := (hf_lp p).toLp (f p)
  have hsum_lp : Summable Flp :=
    Summable.of_norm (hsum.congr fun p ↦ (Lp.norm_toLp (f p) (hf_lp p)).symm)
  let Glp : Lp ℝ (2 * m : ℕ) P := ∑' p, Flp p
  let s (k : ℕ) : Finset (ℕ × ℕ) := Finset.range k ×ˢ Finset.range k
  let Lk (k : ℕ) (ω : Ω) : ℝ := ∑ p ∈ s k, f p ω
  have hLk_ae (S : Finset (ℕ × ℕ)) : ⇑(∑ p ∈ S, Flp p) =ᵐ[P] fun ω ↦ ∑ p ∈ S, f p ω := by
    classical
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact (Lp.coeFn_zero ℝ (2 * m : ℕ) P).mono fun _ h ↦ h
    | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (Flp a) (∑ p ∈ S, Flp p), (hf_lp a).coeFn_toLp, ih]
        with ω h1 h2 h3
      rw [Finset.sum_insert ha]
      change (⇑(Flp a + ∑ p ∈ S, Flp p)) ω = _
      rw [h1, Pi.add_apply, h2, h3]
  have hs_cof : Tendsto s atTop atTop := tendsto_atTop_atTop.mpr fun A ↦
    ⟨max (A.sup Prod.fst) (A.sup Prod.snd) + 1, fun k hk ⟨a, b⟩ hab ↦ Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ((Finset.le_sup (f := Prod.fst) hab).trans
        (le_max_left _ _) |>.trans_lt hk),
       Finset.mem_range.mpr ((Finset.le_sup (f := Prod.snd) hab).trans
        (le_max_right _ _) |>.trans_lt hk)⟩⟩
  have heLp_tendsto :
      Tendsto (fun k ↦ eLpNorm (fun ω ↦ Lk k ω - Glp ω) (2 * m : ℕ) P) atTop (𝓝 0) := by
    have heq (k : ℕ) : eLpNorm (fun ω ↦ Lk k ω - Glp ω) (2 * m : ℕ) P =
        ENNReal.ofReal ‖(∑ p ∈ s k, Flp p) - Glp‖ := by
      have hsub : (fun ω ↦ Lk k ω - Glp ω) =ᵐ[P] ⇑((∑ p ∈ s k, Flp p) - Glp) := by
        filter_upwards [hLk_ae (s k), Lp.coeFn_sub (∑ p ∈ s k, Flp p) Glp] with ω h1 h2
        dsimp only [Lk]; rw [h2, Pi.sub_apply, h1]
      rw [eLpNorm_congr_ae hsub, Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
    simp_rw [heq]
    have hnorm : Tendsto (fun k ↦ ‖(∑ p ∈ s k, Flp p) - Glp‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp <|
        (sub_self Glp) ▸ ((hsum_lp.hasSum.comp hs_cof).sub (tendsto_const_nhds (x := Glp)))
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hnorm |>.congr (fun _ ↦ rfl) |>.trans
      (by simp only [ENNReal.ofReal_zero]; exact tendsto_id)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hp0 heLp_tendsto).exists_seq_tendsto_ae
  have hae : ∀ᵐ ω ∂P, Summable (fun p ↦ f p ω) ∧ ∑' p, f p ω = Glp ω := by
    filter_upwards [hφ_ae] with ω hω
    have hbd (A : Finset (ℕ × ℕ)) : ∑ p ∈ A, f p ω ≤ Glp ω := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hs_cof A)
      have hle (j : ℕ) (hj : N ≤ φ j) : ∑ p ∈ A, f p ω ≤ Lk (φ j) ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (hN _ hj) fun _ _ _ ↦ hf_nn _ _
      exact ge_of_tendsto hω ((eventually_ge_atTop N).mono fun j hj ↦
        hle j (hj.trans (hφ_mono.id_le j)))
    have hsum_ω := summable_of_sum_le (fun p ↦ hf_nn p ω) hbd
    exact ⟨hsum_ω, tendsto_nhds_unique ((hsum_ω.hasSum.comp hs_cof).comp hφ_mono.tendsto_atTop) hω⟩
  exact ⟨hae.mono fun _ h ↦ h.1, (Lp.memLp Glp).ae_eq (hae.mono fun _ h ↦ h.2.symm)⟩

/-- `P`-a.s. geometric-factorial summability and `L^{2m}` (`1 ≤ m`) integrability of the majorant
series `∑_{a,b} R^{a+b} sup_{r ∈ [0, t]} ‖picardBivCoeff hW T A B a b r‖_F`. -/
theorem memLp_tsum_sSup_frobNorm_picardBivCoeff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ≥0} (ht : t ≤ T) {R : ℝ} (hR : 0 ≤ R) :
    (∀ᵐ ω ∂P, Summable (fun p : ℕ × ℕ ↦ R ^ (p.1 + p.2) *
      sSup ((fun r ↦ Matrix.matrixFrobNorm
        (picardBivCoeff hW T A B p.1 p.2 r ω)) '' Icc 0 t))) ∧
    MemLp (fun ω ↦ ∑' p : ℕ × ℕ, R ^ (p.1 + p.2) *
      sSup ((fun r ↦ Matrix.matrixFrobNorm
        (picardBivCoeff hW T A B p.1 p.2 r ω)) '' Icc 0 t)) (2 * m : ℕ) P := by
  have := hW.isProbabilityMeasure
  let S (p : ℕ × ℕ) (ω : Ω) :=
    sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B p.1 p.2 r ω)) '' Icc 0 t)
  have hS_lp (p : ℕ × ℕ) : MemLp (S p) (2 * m : ℕ) P := memLp_two_mul_of_integrable_pow hm
    (sSup_frobNorm_picard_nonneg hW p.1 p.2 t) (aestronglyMeasurable_sSup_frob_Icc
      (fun r _ ↦ ((isStronglyPredictable_picardBivCoeff hW hc hA hB p.1 p.2).stronglyAdapted r).mono
        (ℱ.le r) |>.measurable)
      ((ae_continuous_picardBivCoeff hW hc hA hB p.1 p.2).mono fun _ hω ↦ hω.continuousOn))
    (integral_pow_sSup_frobNorm_picardBivCoeff_le hW hc hA hB p.1 p.2 hm ht).1
  have hsum_bd : Summable (fun p : ℕ × ℕ ↦
      (eLpNorm (fun ω ↦ R ^ (p.1 + p.2) * S p ω) (2 * m : ℕ) P).toReal) :=
    (summable_eLpNorm_sSup_frobNorm_picardBivCoeff hW hc hA hB hm ht hR).congr fun p ↦ by
      change R ^ (p.1 + p.2) * (eLpNorm (S p) _ P).toReal =
        (eLpNorm (R ^ (p.1 + p.2) • S p) _ P).toReal
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal (pow_nonneg hR _),
        ENNReal.toReal_ofReal (pow_nonneg hR _)]
  exact memLp_tsum_nonneg_of_summable_eLpNorm hm
    (fun p ω ↦ mul_nonneg (pow_nonneg hR _) (sSup_frobNorm_picard_nonneg hW p.1 p.2 t ω))
    (fun p ↦ (hS_lp p).const_mul (R ^ (p.1 + p.2))) hsum_bd

end Papers.arxiv_2001_01098

end
end
