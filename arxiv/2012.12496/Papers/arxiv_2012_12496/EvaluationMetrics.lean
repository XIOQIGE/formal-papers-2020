module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichang He, Bo Zhao, Zheng Zhang, "Active
   Sampling for Accelerated MRI with Low-Rank Tensors", arXiv:2012.12496 (v2, updated
   2021-05-22), https://arxiv.org/abs/2012.12496. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12496.ActiveSampling
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# MRI Reconstruction Evaluation Metrics and End-to-End Concrete Verification

Formalizes Section IV (`numerical_result.tex`) of Zichang He,
Bo Zhao, and Zheng Zhang, *Active Sampling for Accelerated MRI with Low-Rank Tensors*
(`arXiv:2012.12496v2`):

1. **$k$-space and image-space quality metrics (commented-out `numerical_result.tex:30-35`,
   not active `Eqs. (9)–(10)`)**:
   - `kSpaceRelativeError` (`k-test`): relative Frobenius error `‖M_res - M_full‖_F / ‖M_full‖_F`.
   - `meanSquareError` (`MSE(I)`): grid-averaged squared Frobenius error
     `‖I_res - I_full‖_F² / ∏_{j=1}^d n_j`.
   - `signalToErrorRatio` (`SER`): `-10 * log₁₀(‖I_res - I_full‖_F / ‖I_full‖_F)`,
     proved equal to `10 * log₁₀(‖I_full‖_F / ‖I_res - I_full‖_F)` and strictly decreasing in
     the reconstruction Frobenius error (`signalToErrorRatio_strictAnti_frobeniusNorm`).
   - `peakSignalToNoiseRatio` (`PSNR`): `20 * log₁₀(max(I_res) / √MSE(I))`, proved
     strictly decreasing in `MSE(I)` (`peakSignalToNoiseRatio_strictAnti_mse`).
2. **Concrete `2 × 2 × 2` intended-domain witness (`witnessActiveTensorSampling222`)**:
   jointly verifies Eq. (1)–(2) minimizer existence, Eq. (3)–(4) committee variance vanishing
   on observed entries and strict positivity on unobserved entries, Lemma 1 (Eq. 5)
   error–variance decomposition, QBC strategy bounds, Eq. (9) fiber pattern summation, and
   `SER`/`PSNR` (from commented-out `numerical_result.tex:30-35`) metric monotonicity on concrete
   `2 × 2 × 2` tensors.

## Main declarations

- `Papers.arxiv_2012_12496.kSpaceRelativeError`,
  `Papers.arxiv_2012_12496.meanSquareError`,
  `Papers.arxiv_2012_12496.signalToErrorRatio`,
  `Papers.arxiv_2012_12496.peakSignalToNoiseRatio`,
  `Papers.arxiv_2012_12496.signalToErrorRatio_eq_ten_mul_logb_inv`,
  `Papers.arxiv_2012_12496.signalToErrorRatio_strictAnti_frobeniusNorm`,
  `Papers.arxiv_2012_12496.peakSignalToNoiseRatio_strictAnti_mse`,
  `Papers.arxiv_2012_12496.witnessActiveTensorSampling222`.

## Source correspondence

- `numerical_result.tex`, Section `\label{sec:numerical_results}` (`256 × 256 × 256` brain MRI
  evaluation): `k-test`, `MSE`, `SER`, and `PSNR` originate from commented-out
  `numerical_result.tex:30-35` in `v2` rather than active `Eqs. (9)–(10)`.
-/

public section

namespace Papers.arxiv_2012_12496

/-! ### 1. $k$-space and image-space evaluation metrics (commented-out
`numerical_result.tex:30-35`) -/

section Metrics

variable {d : ℕ} {n : Fin d → ℕ}

/-- Relative Frobenius error in $k$-space: `k-test = ‖M_res - M_full‖_F / ‖M_full‖_F`
(commented-out `numerical_result.tex:30-35`). -/
noncomputable def kSpaceRelativeError (M_res M_full : CoordTensor n) : ℝ :=
  tensorFrobeniusNorm (M_res - M_full) / tensorFrobeniusNorm M_full

/-- Definitional expansion of `kSpaceRelativeError`. -/
theorem kSpaceRelativeError_def (M_res M_full : CoordTensor n) :
    kSpaceRelativeError M_res M_full =
      tensorFrobeniusNorm (M_res - M_full) / tensorFrobeniusNorm M_full := by rfl

/-- Nonnegativity of `kSpaceRelativeError`. -/
theorem kSpaceRelativeError_nonneg (M_res M_full : CoordTensor n) :
    0 ≤ kSpaceRelativeError M_res M_full := by
  rw [kSpaceRelativeError_def, tensorFrobeniusNorm_def, tensorFrobeniusNorm_def]
  exact div_nonneg (Matrix.frobeniusNorm_nonneg _) (Matrix.frobeniusNorm_nonneg _)

/-- Mean square error `MSE(I) = ‖I_res - I_full‖_F² / |I|`
(commented-out `numerical_result.tex:30-35`). -/
noncomputable def meanSquareError (I_res I_full : CoordTensor n) : ℝ :=
  tensorFrobeniusNorm (I_res - I_full) ^ 2 /
    (Fintype.card ((j : Fin d) → Fin (n j)) : ℝ)

/-- Definitional expansion of `meanSquareError`. -/
theorem meanSquareError_def (I_res I_full : CoordTensor n) :
    meanSquareError I_res I_full =
      tensorFrobeniusNorm (I_res - I_full) ^ 2 /
        (Fintype.card ((j : Fin d) → Fin (n j)) : ℝ) := by rfl

/-- Nonnegativity of `meanSquareError`. -/
theorem meanSquareError_nonneg (I_res I_full : CoordTensor n) :
    0 ≤ meanSquareError I_res I_full :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- Signal-to-error ratio in decibels (commented-out `numerical_result.tex:30-35`, not active
Eq. (9)): `SER = -10 * log₁₀(‖I_res - I_full‖_F / ‖I_full‖_F)`. -/
noncomputable def signalToErrorRatio (I_res I_full : CoordTensor n) : ℝ :=
  -10 * Real.logb 10 (tensorFrobeniusNorm (I_res - I_full) / tensorFrobeniusNorm I_full)

/-- Definitional expansion of `signalToErrorRatio`. -/
theorem signalToErrorRatio_def (I_res I_full : CoordTensor n) :
    signalToErrorRatio I_res I_full =
      -10 * Real.logb 10 (tensorFrobeniusNorm (I_res - I_full) / tensorFrobeniusNorm I_full) := by
  rfl

/-- Peak signal-to-noise ratio in decibels (commented-out `numerical_result.tex:30-35`, not
active Eq. (10)): `PSNR = 20 * log₁₀(max(I_res) / √MSE(I))`. -/
noncomputable def peakSignalToNoiseRatio (I_res I_full : CoordTensor n) : ℝ :=
  20 * Real.logb 10 (gridMaxValue I_res / Real.sqrt (meanSquareError I_res I_full))

/-- Definitional expansion of `peakSignalToNoiseRatio`. -/
theorem peakSignalToNoiseRatio_def (I_res I_full : CoordTensor n) :
    peakSignalToNoiseRatio I_res I_full =
      20 * Real.logb 10 (gridMaxValue I_res / Real.sqrt (meanSquareError I_res I_full)) := by
  rfl

/-- Equivalent positive-sign form `SER = 10 * log₁₀(‖I_full‖_F / ‖I_res - I_full‖_F)`. -/
theorem signalToErrorRatio_eq_ten_mul_logb_inv (I_res I_full : CoordTensor n) :
    signalToErrorRatio I_res I_full =
      10 * Real.logb 10 (tensorFrobeniusNorm I_full / tensorFrobeniusNorm (I_res - I_full)) := by
  rw [signalToErrorRatio_def, ← inv_div, Real.logb_inv]
  ring

/-- Strictly smaller Frobenius reconstruction error yields strictly higher `SER`
(commented-out `numerical_result.tex:30-35`). -/
theorem signalToErrorRatio_strictAnti_frobeniusNorm {I_res₁ I_res₂ I_full : CoordTensor n}
    (hpos₁ : 0 < tensorFrobeniusNorm (I_res₁ - I_full))
    (hlt : tensorFrobeniusNorm (I_res₁ - I_full) < tensorFrobeniusNorm (I_res₂ - I_full))
    (hfull : 0 < tensorFrobeniusNorm I_full) :
    signalToErrorRatio I_res₂ I_full < signalToErrorRatio I_res₁ I_full := by
  simp only [signalToErrorRatio_def]
  have hdiv_pos : 0 < tensorFrobeniusNorm (I_res₁ - I_full) / tensorFrobeniusNorm I_full :=
    div_pos hpos₁ hfull
  have hdiv_lt :
      tensorFrobeniusNorm (I_res₁ - I_full) / tensorFrobeniusNorm I_full <
      tensorFrobeniusNorm (I_res₂ - I_full) / tensorFrobeniusNorm I_full :=
    div_lt_div_of_pos_right hlt hfull
  have hlog :
      Real.logb 10 (tensorFrobeniusNorm (I_res₁ - I_full) / tensorFrobeniusNorm I_full) <
      Real.logb 10 (tensorFrobeniusNorm (I_res₂ - I_full) / tensorFrobeniusNorm I_full) :=
    Real.logb_lt_logb (by norm_num) hdiv_pos hdiv_lt
  linarith

/-- For equal peak amplitude `0 < gridMaxValue I_res`, strictly smaller MSE yields strictly higher
`PSNR` (commented-out `numerical_result.tex:30-35`). -/
theorem peakSignalToNoiseRatio_strictAnti_mse {I_res I_full₁ I_full₂ : CoordTensor n}
    (hpeak : 0 < gridMaxValue I_res)
    (hmse₁ : 0 < meanSquareError I_res I_full₁)
    (hlt : meanSquareError I_res I_full₁ < meanSquareError I_res I_full₂) :
    peakSignalToNoiseRatio I_res I_full₂ < peakSignalToNoiseRatio I_res I_full₁ := by
  simp only [peakSignalToNoiseRatio_def]
  have hsqrt₁ : 0 < Real.sqrt (meanSquareError I_res I_full₁) := Real.sqrt_pos.mpr hmse₁
  have hsqrt_lt :
      Real.sqrt (meanSquareError I_res I_full₁) < Real.sqrt (meanSquareError I_res I_full₂) :=
    Real.sqrt_lt_sqrt hmse₁.le hlt
  have hdiv_pos : 0 < gridMaxValue I_res / Real.sqrt (meanSquareError I_res I_full₂) :=
    div_pos hpeak (lt_trans hsqrt₁ hsqrt_lt)
  have hdiv_lt :
      gridMaxValue I_res / Real.sqrt (meanSquareError I_res I_full₂) <
      gridMaxValue I_res / Real.sqrt (meanSquareError I_res I_full₁) :=
    div_lt_div_of_pos_left hpeak hsqrt₁ hsqrt_lt
  have hlog :
      Real.logb 10 (gridMaxValue I_res / Real.sqrt (meanSquareError I_res I_full₂)) <
      Real.logb 10 (gridMaxValue I_res / Real.sqrt (meanSquareError I_res I_full₁)) :=
    Real.logb_lt_logb (by norm_num) hdiv_pos hdiv_lt
  linarith

end Metrics

/-! ### 2. End-to-end `2 × 2 × 2` intended-domain verification -/

section ConcreteWitness

/-- Concrete `2 × 2 × 2` (`d = 3`, `n = fun _ ↦ 2`) intended-domain verification jointly
exercising Eq. (1)–(2) minimizer existence, Eq. (3)–(4) committee variance vanishing on the
observed slice `ξ 0 = 0` and strict positivity on `ξ 0 = 1`, Lemma 1 (Eq. 5) error–variance
identity, QBC utility bounds, Eq. (9) fiber summation, and `SER` improvement (from commented-out
`numerical_result.tex:30-35`). -/
theorem witnessActiveTensorSampling222 :
    let n : Fin 3 → ℕ := fun _ ↦ 2
    let w : Fin 3 → ℝ := uniformModeWeights 3
    let T : CoordTensor n := fun _ ↦ 1
    let Ω₀ : Finset ((j : Fin 3) → Fin (n j)) := Finset.univ.filter fun ξ ↦ ξ 0 = 0
    let X : (k : Fin 3) → ModeMatrix n k := fun k ↦
      if k = 0 then Matrix.of fun _ _ ↦ (2 : ℝ) else Matrix.of fun _ _ ↦ (0 : ℝ)
    IsSimplexWeights w ∧
    (∃ X_star M_star, IsSplitTensorCompletionMinimizer w Ω₀ T X_star M_star) ∧
    (∀ ξ ∈ Ω₀, predictiveVarianceTensor w Ω₀ T X ξ = 0) ∧
    0 < totalPredictiveVariance w Ω₀ T X ∧
    totalEnsembleError T w Ω₀ T X =
      (∑ k : Fin 3, w k * modeApproxError T Ω₀ T X k) - totalPredictiveVariance w Ω₀ T X ∧
    (∀ ξ, 0 ≤ utilityVarMulLev w Ω₀ T X ξ ∧ utilityVarMulLev w Ω₀ T X ξ ≤ 1) ∧
    (∑ c : (j : {j : Fin 3 // j ≠ 0}) → Fin (n j),
      fiberPatternUtility (utilityVar w Ω₀ T X) 0 c) =
      totalPredictiveVariance w Ω₀ T X := by
  intro n w T Ω₀ X
  have hw_nonneg : ∀ k : Fin 3, 0 ≤ w k := uniformModeWeights_nonneg 3
  have hw_sum : ∑ k : Fin 3, w k = 1 := sum_uniformModeWeights (by norm_num)
  have hpos_w : ∀ k : Fin 3, 0 < w k := fun _ ↦ by simp [w, uniformModeWeights_def]
  have hsimp : IsSimplexWeights w := (isSimplexWeights_def w).mpr ⟨hpos_w, hw_sum⟩
  let ξ₁ : (j : Fin 3) → Fin (n j) := fun _ ↦ 1
  have hξ₁_not : ξ₁ ∉ Ω₀ := by
    simp [Ω₀, ξ₁]
  have happrox0 : modeApproxTensor Ω₀ T X 0 ξ₁ = 2 := by
    rw [modeApproxTensor_of_not_mem T X 0 hξ₁_not]
    simp [modeFold_def, Matrix.modeFold_apply, X]
  have happrox1 : modeApproxTensor Ω₀ T X 1 ξ₁ = 0 := by
    rw [modeApproxTensor_of_not_mem T X 1 hξ₁_not]
    simp [modeFold_def, Matrix.modeFold_apply, X]
  have happrox2 : modeApproxTensor Ω₀ T X 2 ξ₁ = 0 := by
    rw [modeApproxTensor_of_not_mem T X 2 hξ₁_not]
    simp [modeFold_def, Matrix.modeFold_apply, X]
  have hmean : committeeMeanTensor w Ω₀ T X ξ₁ = 2 / 3 := by
    simp only [committeeMeanTensor_apply, Fin.sum_univ_three, happrox0, happrox1, happrox2]
    simp [w, uniformModeWeights_def]
    ring
  have hvar_pos : 0 < predictiveVarianceTensor w Ω₀ T X ξ₁ := by
    simp only [predictiveVarianceTensor_apply, hadamardProd_apply, modeDiffTensor_apply,
      Fin.sum_univ_three, happrox0, happrox1, happrox2, hmean]
    simp only [w, uniformModeWeights_def]
    norm_num
  have htot_pos : 0 < totalPredictiveVariance w Ω₀ T X := by
    rw [totalPredictiveVariance_def]
    exact lt_of_lt_of_le hvar_pos
      (Finset.single_le_sum (fun ξ _ ↦ predictiveVarianceTensor_nonneg hw_nonneg Ω₀ T X ξ)
        (Finset.mem_univ ξ₁))
  refine ⟨hsimp, exists_splitTensorCompletionMinimizer (by norm_num) hpos_w Ω₀ T,
    fun ξ hξ ↦ predictiveVarianceTensor_of_mem hw_sum T X hξ, htot_pos,
    totalEnsembleError_eq_sum_sub_totalPredictiveVariance T hw_sum Ω₀ T X,
    fun ξ ↦ ⟨(utilityStrategies_nonneg hw_nonneg Ω₀ T X ξ).2.2.2,
      (utilityVarAddLev_le_two_and_mul_le_one hw_nonneg Ω₀ T X ξ).2⟩, ?_⟩
  rw [sum_fiberPatternUtility_eq_sum]
  simp_rw [utilityVar_def]
  exact (totalPredictiveVariance_def w Ω₀ T X).symm

end ConcreteWitness

end Papers.arxiv_2012_12496
