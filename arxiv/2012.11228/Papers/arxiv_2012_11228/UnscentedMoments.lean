module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clara Menzen, Manon Kok, Kim Batselier,
   "Alternating Linear Scheme in a Bayesian Framework for Low-Rank Tensor Approximation",
   arXiv:2012.11228, https://arxiv.org/abs/2012.11228, DOI: https://doi.org/10.1137/20m1386414.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_11228.BayesianALS
public import Papers.arxiv_2012_11228.UnscentedPropagation

/-!
# Tensor-Train Unscented Moments, Algorithm 5.1, and Uncertainty Quantification

Formalization of the TT-format unscented mean `m_UT`, TTm-format unscented covariance `P_UT`,
exactness theorems, and Algorithm 5.1 (`alg:UTalg`, Steps 4–5) of Section 5 (`5_UT.tex`, lines
79–111, including `TikZ/fig_UT_mean.tex` right and `TikZ/fig_UT_outerprod.tex`), together with the
fast TTm uncertainty-quantification extractors (`utMarginalVar`, `utConfidenceInterval95`,
`TTMatrix.traceFast`, `TTMatrix.frobeniusNormFast`) of Sections 6.2–6.3 (`6_NumExp.tex`, lines
43–79, , ) and nontrivial `d = 2` and `d = 3` (`5 × 5 × 5`)
TT-UT witnesses for Clara Menzen, Manon Kok, and Kim Batselier, *Alternating Linear Scheme in a
Bayesian Framework for Low-Rank Tensor Approximation* (`arXiv:2012.11228`).

## Main declarations

* **TT-format UT mean, TTm-format UT covariance, and Algorithm 5.1 (`eq:UT_mean`, `eq:covUT`,
  `fig:UT_mean` right, `fig:UT_op`, `alg:UTalg`)**:
  `utMeanRank`, `utCovRank`, `utMeanTT`, `utMeanStackTTMatrix`, `utCenteredPosTTMatrix`,
  `utCenteredNegTTMatrix`, `utCenteredZeroTT`, `utCovTTMatrix`, `eval_utMeanTT`,
  `eval_utMeanTT_eq_fin`, `evalMatrix_utCenteredPosTTMatrix_singleColIdx`,
  `evalMatrix_utCenteredNegTTMatrix_singleColIdx`, `eval_utCenteredZeroTT`,
  `evalMatrix_utCovTTMatrix`, `evalMatrix_utCovTTMatrix_eq_fin`, `isSymm_evalMatrix_utCovTTMatrix`,
  `posSemidef_evalMatrix_utCovTTMatrix`, `evalMatrix_utCovTTMatrix_zero_factor`,
  `utAlgorithmCholesky_exact`.
* **Uncertainty-quantification extraction (`6_NumExp.tex` Sections 6.2–6.3, `fig:P`,
  `fig:signal`)**:
  `utMarginalVar`, `utMarginalVar_eq_evalMatrix_diag`, `utMarginalVar_eq_utCov_diag`,
  `utMarginalVar_nonneg`, `utConfidenceInterval95`, `mem_utConfidenceInterval95_iff`,
  `eval_utMeanTT_mem_utConfidenceInterval95`, `utConfidenceInterval95_eq_utMean_utCov`,
  `traceFast_utCovTTMatrix_eq_trace_utCov`, `traceFast_utCovTTMatrix_nonneg`,
  `sq_frobeniusNormFast_utCovTTMatrix`.
* **Nontrivial `d = 2` and `d = 3` (`5 × 5 × 5`) TT-UT witnesses**:
  `exists_nontrivial_utTT_fin_two`, `exists_nontrivial_utTT_fin_three`.

## Source correspondence

* `5_UT.tex` (`arXiv:2012.11228`):
  , ,  (right), ,
  and  (Steps 4–5).
* `6_NumExp.tex` (`arXiv:2012.11228`): Sections 6.2–6.3
  (, , lines 43–79, and the `5 × 5 × 5` 3-core TT setup).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Matrix TensorTrain
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2012_11228

/-! ### 1. TT-Format UT Mean, TTm-Format UT Covariance, and Algorithm 5.1 (`alg:UTalg`) -/

section MeanAndCovTT

/-- Bond-rank profile of the TT-format unscented mean `utMeanTT`. -/
abbrev utMeanRank (d : ℕ) (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) : Fin (d + 1) → ℕ :=
  sumRank (sumRank r (iterSumRank r (storageCount d I r))) (iterSumRank r (storageCount d I r))

/-- Bond-rank profile of the TTm-format unscented covariance `utCovTTMatrix`. -/
abbrev utCovRank (d : ℕ) (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) : Fin (d + 1) → ℕ :=
  let rZero := sumRank r (utMeanRank d I r)
  let rCent := sumRank (iterSumRank r (storageCount d I r)) (utMeanRank d I r)
  sumRank (sumRank (fun k ↦ rZero k * rZero k) (fun k ↦ rCent k * rCent k))
    (fun k ↦ rCent k * rCent k)

section Constructions
variable {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
  (m : TTParamIdx d I r → ℝ) (L : Matrix (TTParamIdx d I r) (TTParamIdx d I r) ℝ) (lam : ℝ)

section MeanAndCentered
variable (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)

/-- **TT-format Unscented Mean (`fig:UT_mean` right, `alg:UTalg` Step 4)**: absorbs `w^m • 1_M`
into mode `0` of `utPosTTMatrix` and `utNegTTMatrix` via `TTMatrix.contractFirstCol`, scales
`S^{(0)}` by `utMeanWeight0 M lam`, and sums the three TT vectors via `TTDecomposition.add`. -/
noncomputable def utMeanTT : TTDecomposition d I (utMeanRank d I r) ℝ :=
  ((((ttStackEquiv I r ℝ).symm m).smul (utMeanWeight0 (storageCount d I r) lam)).add
    ((utPosTTMatrix m L lam hr0 hrd).contractFirstCol
      (fun _ ↦ utSideWeight (storageCount d I r) lam))
    hr0 hrd (iterSumRank_zero_of_eq_one hr0 _) (iterSumRank_last_of_eq_one hrd _)).add
    ((utNegTTMatrix m L lam hr0 hrd).contractFirstCol
      (fun _ ↦ utSideWeight (storageCount d I r) lam))
    (sumRank_zero _ _) (sumRank_last _ _)
    (iterSumRank_zero_of_eq_one hr0 _) (iterSumRank_last_of_eq_one hrd _)

theorem utMeanTT_def :
    utMeanTT m L lam hr0 hrd =
      ((((ttStackEquiv I r ℝ).symm m).smul (utMeanWeight0 (storageCount d I r) lam)).add
        ((utPosTTMatrix m L lam hr0 hrd).contractFirstCol
          (fun _ ↦ utSideWeight (storageCount d I r) lam))
        hr0 hrd (iterSumRank_zero_of_eq_one hr0 _) (iterSumRank_last_of_eq_one hrd _)).add
        ((utNegTTMatrix m L lam hr0 hrd).contractFirstCol
          (fun _ ↦ utSideWeight (storageCount d I r) lam))
        (sumRank_zero _ _) (sumRank_last _ _)
        (iterSumRank_zero_of_eq_one hr0 _) (iterSumRank_last_of_eq_one hrd _) := by rfl

/-- TTm representation `m_UT * 1_Mᵀ` stacking `utMeanTT` `M` times side by side. -/
noncomputable def utMeanStackTTMatrix :
    TTMatrix d I (TTMatrix.singleColDim d (storageCount d I r)) (utMeanRank d I r) ℝ :=
  TTMatrix.ofTTVecOuterVec (utMeanTT m L lam hr0 hrd) (fun _ ↦ 1)

theorem utMeanStackTTMatrix_def :
    utMeanStackTTMatrix m L lam hr0 hrd =
      TTMatrix.ofTTVecOuterVec (utMeanTT m L lam hr0 hrd) (fun _ ↦ 1) := by rfl

/-- Centered positive sigma-point TTm `Δ_+ = utPosTTMatrix - m_UT * 1_Mᵀ`. -/
noncomputable def utCenteredPosTTMatrix :
    TTMatrix d I (TTMatrix.singleColDim d (storageCount d I r))
      (sumRank (iterSumRank r (storageCount d I r)) (utMeanRank d I r)) ℝ :=
  (utPosTTMatrix m L lam hr0 hrd).add ((utMeanStackTTMatrix m L lam hr0 hrd).smul (-1))
    (iterSumRank_zero_of_eq_one hr0 _) (iterSumRank_last_of_eq_one hrd _)
    (sumRank_zero _ _) (sumRank_last _ _)

theorem utCenteredPosTTMatrix_def :
    utCenteredPosTTMatrix m L lam hr0 hrd =
      (utPosTTMatrix m L lam hr0 hrd).add ((utMeanStackTTMatrix m L lam hr0 hrd).smul (-1))
        (iterSumRank_zero_of_eq_one hr0 _) (iterSumRank_last_of_eq_one hrd _)
        (sumRank_zero _ _) (sumRank_last _ _) := by rfl

/-- Centered negative sigma-point TTm `Δ_- = utNegTTMatrix - m_UT * 1_Mᵀ`. -/
noncomputable def utCenteredNegTTMatrix :
    TTMatrix d I (TTMatrix.singleColDim d (storageCount d I r))
      (sumRank (iterSumRank r (storageCount d I r)) (utMeanRank d I r)) ℝ :=
  (utNegTTMatrix m L lam hr0 hrd).add ((utMeanStackTTMatrix m L lam hr0 hrd).smul (-1))
    (iterSumRank_zero_of_eq_one hr0 _) (iterSumRank_last_of_eq_one hrd _)
    (sumRank_zero _ _) (sumRank_last _ _)

theorem utCenteredNegTTMatrix_def :
    utCenteredNegTTMatrix m L lam hr0 hrd =
      (utNegTTMatrix m L lam hr0 hrd).add ((utMeanStackTTMatrix m L lam hr0 hrd).smul (-1))
        (iterSumRank_zero_of_eq_one hr0 _) (iterSumRank_last_of_eq_one hrd _)
        (sumRank_zero _ _) (sumRank_last _ _) := by rfl

/-- Centered central sigma-point TT decomposition `S^{(0)} - m_UT`. -/
noncomputable def utCenteredZeroTT : TTDecomposition d I (sumRank r (utMeanRank d I r)) ℝ :=
  ((ttStackEquiv I r ℝ).symm m).add ((utMeanTT m L lam hr0 hrd).smul (-1))
    hr0 hrd (sumRank_zero _ _) (sumRank_last _ _)

theorem utCenteredZeroTT_def :
    utCenteredZeroTT m L lam hr0 hrd =
      ((ttStackEquiv I r ℝ).symm m).add ((utMeanTT m L lam hr0 hrd).smul (-1))
        hr0 hrd (sumRank_zero _ _) (sumRank_last _ _) := by rfl

end MeanAndCentered

/-- **TTm-format Unscented Covariance (`fig:UT_op`, `eq:covUT`, `alg:UTalg` Step 5)**: combines
`w_0^P • (S^{(0)} - m_UT)(S^{(0)} - m_UT)ᵀ` with `Δ_+.gramFirstCol w^P` and
`Δ_-.gramFirstCol w^P` via `TTMatrix.add`. -/
noncomputable def utCovTTMatrix (α β : ℝ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) :
    TTMatrix d I I (utCovRank d I r) ℝ :=
  (((TTMatrix.ofTTVecOuterTTVec (utCenteredZeroTT m L lam hr0 hrd)
      (utCenteredZeroTT m L lam hr0 hrd)).smul (utCovWeight0 (storageCount d I r) lam α β)).add
    ((utCenteredPosTTMatrix m L lam hr0 hrd).gramFirstCol (utSideWeight (storageCount d I r) lam))
    (by simp) (by simp) (by simp) (by simp)).add
    ((utCenteredNegTTMatrix m L lam hr0 hrd).gramFirstCol (utSideWeight (storageCount d I r) lam))
    (sumRank_zero _ _) (sumRank_last _ _) (by simp) (by simp)

theorem utCovTTMatrix_def (α β : ℝ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) :
    utCovTTMatrix m L lam α β hr0 hrd =
      (((TTMatrix.ofTTVecOuterTTVec (utCenteredZeroTT m L lam hr0 hrd)
          (utCenteredZeroTT m L lam hr0 hrd)).smul (utCovWeight0 (storageCount d I r) lam α β)).add
        ((utCenteredPosTTMatrix m L lam hr0 hrd).gramFirstCol
          (utSideWeight (storageCount d I r) lam))
        (by simp) (by simp) (by simp) (by simp)).add
        ((utCenteredNegTTMatrix m L lam hr0 hrd).gramFirstCol
          (utSideWeight (storageCount d I r) lam))
        (sumRank_zero _ _) (sumRank_last _ _) (by simp) (by simp) := by rfl

end Constructions

section Exactness
variable {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
  (m : TTParamIdx d I r → ℝ) (L : Matrix (TTParamIdx d I r) (TTParamIdx d I r) ℝ)

/-- **Main Theorem 5.1 (Exactness of TT-format Unscented Mean, `eq:UT_mean`)**: for `0 < d` and
`r 0 = 1`, `r (Fin.last d) = 1`, `(utMeanTT m L lam hr0 hrd).eval = utMean m L lam ttNonlinearMap`
identically entry-by-entry. -/
theorem eval_utMeanTT (lam : ℝ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (hd : 0 < d) :
    (utMeanTT m L lam hr0 hrd).eval = utMean m L lam ttNonlinearMap := by
  rw [utMeanTT_def, TTDecomposition.eval_add _ _ _ _ _ _ hd,
    TTDecomposition.eval_add _ _ _ _ _ _ hd, TTDecomposition.eval_smul _ _ hd,
    TTMatrix.eval_contractFirstCol _ _ hd, TTMatrix.eval_contractFirstCol _ _ hd,
    utMean_eq_three_parts, card_ttParamIdx, ← ttNonlinearMap_def]
  have hpos (k) := funext fun idx ↦ evalMatrix_utPosTTMatrix_singleColIdx m L lam hr0 hrd hd idx k
  have hneg (k) := funext fun idx ↦ evalMatrix_utNegTTMatrix_singleColIdx m L lam hr0 hrd hd idx k
  simp_rw [hpos, hneg, ← Finset.smul_sum]
  rw [← (ttParamFinEquiv d I r).symm.sum_comp, ← (ttParamFinEquiv d I r).symm.sum_comp]

/-- Flat `Fin (storageCount d I r)` version of `eval_utMeanTT`. -/
theorem eval_utMeanTT_eq_fin (lam : ℝ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (hd : 0 < d) :
    (utMeanTT m L lam hr0 hrd).eval =
      utMean (ttFinMean m) (ttFinFactor L) lam (ttNonlinearMapFin (I := I) (r := r)) := by
  rw [eval_utMeanTT m L lam hr0 hrd hd, utMean_ttFinMean_eq]

private lemma evalMatrix_sub_utMeanStack {rA : Fin (d + 1) → ℕ} [NeZero (rA 0)]
    [NeZero (rA (Fin.last d))]
    (A : TTMatrix d I (TTMatrix.singleColDim d (storageCount d I r)) rA ℝ)
    (lam : ℝ) (hrA0 : rA 0 = 1) (hrAd : rA (Fin.last d) = 1) (hr0 : r 0 = 1)
    (hrd : r (Fin.last d) = 1) (hd : 0 < d) (idx : (p : Fin d) → Fin (I p))
    (k : Fin (storageCount d I r)) :
    (A.add ((utMeanStackTTMatrix m L lam hr0 hrd).smul (-1)) hrA0 hrAd
      (sumRank_zero _ _) (sumRank_last _ _)).evalMatrix idx (TTMatrix.singleColIdx k) =
      A.evalMatrix idx (TTMatrix.singleColIdx k) - utMean m L lam ttNonlinearMap idx := by
  rw [TTMatrix.evalMatrix_add _ _ _ _ _ _ hd, Matrix.add_apply, TTMatrix.evalMatrix_smul _ _ hd,
    Matrix.smul_apply, utMeanStackTTMatrix_def, TTMatrix.evalMatrix_ofTTVecOuterVec _ _ hd,
    one_mul, eval_utMeanTT m L lam hr0 hrd hd]; ring

/-- Exact columnwise evaluation of `utCenteredPosTTMatrix`. -/
theorem evalMatrix_utCenteredPosTTMatrix_singleColIdx (lam : ℝ) (hr0 : r 0 = 1)
    (hrd : r (Fin.last d) = 1) (hd : 0 < d) (idx : (p : Fin d) → Fin (I p))
    (k : Fin (storageCount d I r)) :
    (utCenteredPosTTMatrix m L lam hr0 hrd).evalMatrix idx (TTMatrix.singleColIdx k) =
      (ttNonlinearMap (utSigmaPoint m L lam (some (Sum.inl ((ttParamFinEquiv d I r).symm k)))) -
        utMean m L lam ttNonlinearMap) idx := by
  rw [utCenteredPosTTMatrix_def, evalMatrix_sub_utMeanStack _ _ _ _ _ _ hr0 hrd hd idx k,
    evalMatrix_utPosTTMatrix_singleColIdx m L lam hr0 hrd hd idx k, Pi.sub_apply]

/-- Exact columnwise evaluation of `utCenteredNegTTMatrix`. -/
theorem evalMatrix_utCenteredNegTTMatrix_singleColIdx (lam : ℝ) (hr0 : r 0 = 1)
    (hrd : r (Fin.last d) = 1) (hd : 0 < d) (idx : (p : Fin d) → Fin (I p))
    (k : Fin (storageCount d I r)) :
    (utCenteredNegTTMatrix m L lam hr0 hrd).evalMatrix idx (TTMatrix.singleColIdx k) =
      (ttNonlinearMap (utSigmaPoint m L lam (some (Sum.inr ((ttParamFinEquiv d I r).symm k)))) -
        utMean m L lam ttNonlinearMap) idx := by
  rw [utCenteredNegTTMatrix_def, evalMatrix_sub_utMeanStack _ _ _ _ _ _ hr0 hrd hd idx k,
    evalMatrix_utNegTTMatrix_singleColIdx m L lam hr0 hrd hd idx k, Pi.sub_apply]

/-- Exact tensor evaluation of `utCenteredZeroTT`: equals `f_T(m) - utMean m L lam ttNonlinearMap`.
-/
theorem eval_utCenteredZeroTT (lam : ℝ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (hd : 0 < d) :
    (utCenteredZeroTT m L lam hr0 hrd).eval =
      ttNonlinearMap m - utMean m L lam ttNonlinearMap := by
  rw [utCenteredZeroTT_def, TTDecomposition.eval_add _ _ _ _ _ _ hd,
    TTDecomposition.eval_smul _ _ hd, eval_utMeanTT m L lam hr0 hrd hd, ← ttNonlinearMap_def]
  ext idx; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- **Main Theorem 5.2 (Exactness of TTm-format Unscented Covariance, `eq:covUT`)**: for `0 < d`
and `r 0 = 1`, `r (Fin.last d) = 1`, `(utCovTTMatrix m L lam α β hr0 hrd).evalMatrix` equals
`ProbabilityTheory.utCov m L lam α β ttNonlinearMap` identically entry-by-entry. -/
theorem evalMatrix_utCovTTMatrix (lam α β : ℝ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (hd : 0 < d) :
    (utCovTTMatrix m L lam α β hr0 hrd).evalMatrix = utCov m L lam α β ttNonlinearMap := by
  rw [utCovTTMatrix_def, TTMatrix.evalMatrix_add _ _ _ _ _ _ hd,
    TTMatrix.evalMatrix_add _ _ _ _ _ _ hd, TTMatrix.evalMatrix_smul _ _ hd,
    TTMatrix.evalMatrix_ofTTVecOuterTTVec, eval_utCenteredZeroTT m L lam hr0 hrd hd,
    TTMatrix.evalMatrix_gramFirstCol _ _ hd, TTMatrix.evalMatrix_gramFirstCol _ _ hd,
    utCov_eq_three_parts, card_ttParamIdx]
  have hpos (k) :=
    funext fun idx ↦ evalMatrix_utCenteredPosTTMatrix_singleColIdx m L lam hr0 hrd hd idx k
  have hneg (k) :=
    funext fun idx ↦ evalMatrix_utCenteredNegTTMatrix_singleColIdx m L lam hr0 hrd hd idx k
  simp_rw [hpos, hneg, ← Finset.smul_sum]
  rw [← (ttParamFinEquiv d I r).symm.sum_comp, ← (ttParamFinEquiv d I r).symm.sum_comp]

/-- Flat `Fin (storageCount d I r)` version of `evalMatrix_utCovTTMatrix`. -/
theorem evalMatrix_utCovTTMatrix_eq_fin (lam α β : ℝ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (hd : 0 < d) :
    (utCovTTMatrix m L lam α β hr0 hrd).evalMatrix =
      utCov (ttFinMean m) (ttFinFactor L) lam α β (ttNonlinearMapFin (I := I) (r := r)) := by
  rw [evalMatrix_utCovTTMatrix m L lam α β hr0 hrd hd, utCov_ttFinMean_eq]

/-- `(utCovTTMatrix ...).evalMatrix` is symmetric for all UT parameters `(lam, α, β)`. -/
theorem isSymm_evalMatrix_utCovTTMatrix (lam α β : ℝ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (hd : 0 < d) : (utCovTTMatrix m L lam α β hr0 hrd).evalMatrix.IsSymm := by
  rw [evalMatrix_utCovTTMatrix m L lam α β hr0 hrd hd]
  exact isSymm_utCov m L lam α β ttNonlinearMap

/-- `(utCovTTMatrix ...).evalMatrix` is positive semidefinite under nonnegative UT weights. -/
theorem posSemidef_evalMatrix_utCovTTMatrix {lam α β : ℝ}
    (hw0 : 0 ≤ utCovWeight0 (storageCount d I r) lam α β)
    (hlam : 0 ≤ (storageCount d I r : ℝ) + lam)
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (hd : 0 < d) :
    (utCovTTMatrix m L lam α β hr0 hrd).evalMatrix.PosSemidef := by
  rw [evalMatrix_utCovTTMatrix m L lam α β hr0 hrd hd]
  exact posSemidef_utCov m L (by rwa [card_ttParamIdx]) (by rwa [card_ttParamIdx]) ttNonlinearMap

end Exactness

section AlgorithmAndZeroFactor
variable {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]

/-- At zero spread factor `L = 0` with `storageCount d I r + lam ≠ 0`, `utCovTTMatrix` evaluates
identically to `0`. -/
theorem evalMatrix_utCovTTMatrix_zero_factor (m : TTParamIdx d I r → ℝ) {lam : ℝ} (α β : ℝ)
    (hlam : (storageCount d I r : ℝ) + lam ≠ 0)
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (hd : 0 < d) :
    (utCovTTMatrix m 0 lam α β hr0 hrd).evalMatrix = 0 := by
  rw [evalMatrix_utCovTTMatrix m 0 lam α β hr0 hrd hd]
  have hpt : ∀ s : UTIdx (TTParamIdx d I r), utSigmaPoint m 0 lam s = m := by
    rintro (_ | (i | i)); · rfl
    · ext x; simp
    · ext x; simp
  have hmean : utMean m 0 lam ttNonlinearMap = ttNonlinearMap m := by
    ext idx; rw [utMean_apply]; simp_rw [hpt, ← Finset.sum_mul]
    rw [sum_utMeanWeight_eq_one (by rwa [card_ttParamIdx]), one_mul]
  ext idx₁ idx₂; rw [utCov_apply, hmean, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun s _ ↦ by rw [hpt s, sub_self, zero_mul, mul_zero]

/-- **Algorithm 5.1 (`alg:UTalg`) End-to-End Exactness with Per-Core Cholesky Factors**: given
posterior core means `m : TTDecomposition d I r ℝ` and positive-definite core covariances `P`,
`L = Matrix.blockDiagonal' (fun p ↦ ttCoreCholeskyFactor I r p (hP p))` factors the covariance of
`ttStackedGaussian m P` and yields exact TT mean and symmetric TTm covariance. -/
theorem utAlgorithmCholesky_exact (m : TTDecomposition d I r ℝ)
    {P : (p : Fin d) → Matrix (TTCoreIdx I r p) (TTCoreIdx I r p) ℝ}
    (hP : ∀ p, (P p).PosDef) (lam α β : ℝ)
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (hd : 0 < d) :
    let mVec := ttStackEquiv I r ℝ m
    let L := Matrix.blockDiagonal' (fun p ↦ ttCoreCholeskyFactor I r p (hP p))
    L * Lᵀ = TauCeti.covMatrix (ttStackedGaussian m P) ∧
      (utMeanTT mVec L lam hr0 hrd).eval = utMean mVec L lam ttNonlinearMap ∧
      (utCovTTMatrix mVec L lam α β hr0 hrd).evalMatrix = utCov mVec L lam α β ttNonlinearMap ∧
      (utCovTTMatrix mVec L lam α β hr0 hrd).evalMatrix.IsSymm := by
  refine ⟨?_, eval_utMeanTT _ _ lam hr0 hrd hd, evalMatrix_utCovTTMatrix _ _ lam α β hr0 hrd hd,
    isSymm_evalMatrix_utCovTTMatrix _ _ lam α β hr0 hrd hd⟩
  rw [blockDiagonal'_ttCoreCholeskyFactor_mul_transpose hP,
    covMatrix_ttStackedGaussian m (fun p ↦ (hP p).posSemidef)]

end AlgorithmAndZeroFactor
end MeanAndCovTT

/-! ### 2. Section 6.2–6.3 Uncertainty Quantification Extraction -/

section UncertaintyQuantification
variable {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
  (m : TTParamIdx d I r → ℝ) (L : Matrix (TTParamIdx d I r) (TTParamIdx d I r) ℝ)

section Definitions
variable (lam α β : ℝ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)

/-- Pointwise marginal variance `P_UT(idx, idx)` extracted via `TTMatrix.diagTT` from
`utCovTTMatrix` without forming the dense covariance matrix (`6_NumExp.tex` Section 6.3). -/
noncomputable def utMarginalVar (idx : (p : Fin d) → Fin (I p)) : ℝ :=
  (utCovTTMatrix m L lam α β hr0 hrd).diagTT.eval idx

theorem utMarginalVar_def (idx : (p : Fin d) → Fin (I p)) :
    utMarginalVar m L lam α β hr0 hrd idx =
      (utCovTTMatrix m L lam α β hr0 hrd).diagTT.eval idx := by rfl

/-- `utMarginalVar` equals the `(idx, idx)` diagonal entry of `(utCovTTMatrix ...).evalMatrix`. -/
theorem utMarginalVar_eq_evalMatrix_diag (idx : (p : Fin d) → Fin (I p)) :
    utMarginalVar m L lam α β hr0 hrd idx =
      (utCovTTMatrix m L lam α β hr0 hrd).evalMatrix idx idx :=
  (utCovTTMatrix m L lam α β hr0 hrd).eval_diagTT idx

/-- Pointwise 95% confidence interval `[m_UT(idx) - 1.96 √P_UT(idx, idx), m_UT(idx) + 1.96
√P_UT(idx, idx)]` extracted from `utMeanTT` and `utMarginalVar` (`6_NumExp.tex`, line 71). -/
noncomputable def utConfidenceInterval95 (idx : (p : Fin d) → Fin (I p)) : Set ℝ :=
  let r95 := (196 / 100 : ℝ) * Real.sqrt (utMarginalVar m L lam α β hr0 hrd idx)
  Set.Icc ((utMeanTT m L lam hr0 hrd).eval idx - r95) ((utMeanTT m L lam hr0 hrd).eval idx + r95)

theorem utConfidenceInterval95_def (idx : (p : Fin d) → Fin (I p)) :
    utConfidenceInterval95 m L lam α β hr0 hrd idx =
      Set.Icc ((utMeanTT m L lam hr0 hrd).eval idx -
          (196 / 100 : ℝ) * Real.sqrt (utMarginalVar m L lam α β hr0 hrd idx))
        ((utMeanTT m L lam hr0 hrd).eval idx +
          (196 / 100 : ℝ) * Real.sqrt (utMarginalVar m L lam α β hr0 hrd idx)) := by rfl

/-- Membership in `utConfidenceInterval95` is equivalent to `|y - m_UT(idx)| ≤ 1.96 √P_UT(idx,idx)`.
-/
@[simp, grind =] theorem mem_utConfidenceInterval95_iff (idx : (p : Fin d) → Fin (I p)) (y : ℝ) :
    y ∈ utConfidenceInterval95 m L lam α β hr0 hrd idx ↔
      |y - (utMeanTT m L lam hr0 hrd).eval idx| ≤
        (196 / 100 : ℝ) * Real.sqrt (utMarginalVar m L lam α β hr0 hrd idx) := by
  rw [utConfidenceInterval95_def, Set.mem_Icc, abs_sub_le_iff]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- `(utMeanTT m L lam hr0 hrd).eval idx` always belongs to `utConfidenceInterval95`. -/
theorem eval_utMeanTT_mem_utConfidenceInterval95 (idx : (p : Fin d) → Fin (I p)) :
    (utMeanTT m L lam hr0 hrd).eval idx ∈ utConfidenceInterval95 m L lam α β hr0 hrd idx := by
  rw [mem_utConfidenceInterval95_iff, sub_self, abs_zero]; positivity

end Definitions

section UQExactness
variable [NeZero (r 0)] [NeZero (r (Fin.last d))]

/-- For `0 < d`, `utMarginalVar` equals `utCov m L lam α β ttNonlinearMap idx idx`. -/
theorem utMarginalVar_eq_utCov_diag (lam α β : ℝ) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (hd : 0 < d) (idx : (p : Fin d) → Fin (I p)) :
    utMarginalVar m L lam α β hr0 hrd idx = utCov m L lam α β ttNonlinearMap idx idx := by
  rw [utMarginalVar_eq_evalMatrix_diag, evalMatrix_utCovTTMatrix m L lam α β hr0 hrd hd]

/-- Pointwise marginal variance `utMarginalVar` is nonnegative under nonnegative UT weights. -/
theorem utMarginalVar_nonneg {lam α β : ℝ} (hw0 : 0 ≤ utCovWeight0 (storageCount d I r) lam α β)
    (hlam : 0 ≤ (storageCount d I r : ℝ) + lam) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (hd : 0 < d) (idx : (p : Fin d) → Fin (I p)) :
    0 ≤ utMarginalVar m L lam α β hr0 hrd idx := by
  rw [utMarginalVar_eq_evalMatrix_diag]
  exact (posSemidef_evalMatrix_utCovTTMatrix m L hw0 hlam hr0 hrd hd).diag_nonneg

/-- Fast TTm trace of `utCovTTMatrix` equals `Matrix.trace (utCov m L lam α β ttNonlinearMap)`. -/
theorem traceFast_utCovTTMatrix_eq_trace_utCov (lam α β : ℝ) (hr0 : r 0 = 1)
    (hrd : r (Fin.last d) = 1) (hd : 0 < d) :
    (utCovTTMatrix m L lam α β hr0 hrd).traceFast =
      Matrix.trace (utCov m L lam α β ttNonlinearMap) := by
  rw [TTMatrix.traceFast_eq_trace_evalMatrix, evalMatrix_utCovTTMatrix m L lam α β hr0 hrd hd]

/-- Fast TTm trace of `utCovTTMatrix` is nonnegative under valid PSD UT weights. -/
theorem traceFast_utCovTTMatrix_nonneg {lam α β : ℝ}
    (hw0 : 0 ≤ utCovWeight0 (storageCount d I r) lam α β)
    (hlam : 0 ≤ (storageCount d I r : ℝ) + lam)
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (hd : 0 < d) :
    0 ≤ (utCovTTMatrix m L lam α β hr0 hrd).traceFast := by
  rw [TTMatrix.traceFast_eq_trace_evalMatrix]
  exact (posSemidef_evalMatrix_utCovTTMatrix m L hw0 hlam hr0 hrd hd).trace_nonneg

/-- Fast TTm squared Frobenius norm of `utCovTTMatrix` equals the sum of squared entries of
`utCov m L lam α β ttNonlinearMap` (`6_NumExp.tex` Section 6.2 `fig:P` right). -/
theorem sq_frobeniusNormFast_utCovTTMatrix (lam α β : ℝ) (hr0 : r 0 = 1)
    (hrd : r (Fin.last d) = 1) (hd : 0 < d) :
    (utCovTTMatrix m L lam α β hr0 hrd).frobeniusNormFast ^ 2 =
      ∑ i : (p : Fin d) → Fin (I p), ∑ j : (p : Fin d) → Fin (I p),
        (utCov m L lam α β ttNonlinearMap i j) ^ 2 := by
  rw [TTMatrix.sq_frobeniusNormFast, evalMatrix_utCovTTMatrix m L lam α β hr0 hrd hd]

/-- Exact agreement of `utConfidenceInterval95` with dense `utMean` and `utCov` for `0 < d`. -/
theorem utConfidenceInterval95_eq_utMean_utCov (lam α β : ℝ) (hr0 : r 0 = 1)
    (hrd : r (Fin.last d) = 1) (hd : 0 < d) (idx : (p : Fin d) → Fin (I p)) :
    utConfidenceInterval95 m L lam α β hr0 hrd idx =
      Set.Icc (utMean m L lam ttNonlinearMap idx -
          (196 / 100 : ℝ) * Real.sqrt (utCov m L lam α β ttNonlinearMap idx idx))
        (utMean m L lam ttNonlinearMap idx +
          (196 / 100 : ℝ) * Real.sqrt (utCov m L lam α β ttNonlinearMap idx idx)) := by
  rw [utConfidenceInterval95_def, eval_utMeanTT m L lam hr0 hrd hd,
    utMarginalVar_eq_utCov_diag m L lam α β hr0 hrd hd idx]

end UQExactness
end UncertaintyQuantification

/-! ### 3. Nontrivial `d = 2` and `d = 3` (`5 × 5 × 5`) TT-UT Witnesses -/

section Witnesses

/-- **Nontrivial `d = 2`, `I = ![2, 2]` TT-UT Witness**: exhibits a 2-mode TT mean `m_TT` with
unit ranks `r = fun _ ↦ 1`, positive-definite core covariances `P`, block-diagonal factor `L`,
and valid scaled-UT parameters `(lam, α, β)` such that `(utMeanTT ...).eval = utMean ...`,
`(utCovTTMatrix ...).evalMatrix = utCov ...`, `(utCovTTMatrix ...).evalMatrix.PosSemidef`, and
`(utCovTTMatrix ...).evalMatrix ≠ 0`. -/
theorem exists_nontrivial_utTT_fin_two :
    ∃ (m_TT : TTDecomposition 2 ![2, 2] (fun _ ↦ 1) ℝ)
      (P : (p : Fin 2) → Matrix (TTCoreIdx ![2, 2] (fun _ ↦ 1) p)
        (TTCoreIdx ![2, 2] (fun _ ↦ 1) p) ℝ)
      (L : Matrix (TTParamIdx 2 ![2, 2] (fun _ ↦ 1)) (TTParamIdx 2 ![2, 2] (fun _ ↦ 1)) ℝ)
      (lam α β : ℝ),
      let m := ttStackEquiv ![2, 2] (fun _ ↦ 1) ℝ m_TT
      (∀ p, (P p).PosDef) ∧ L * Lᵀ = Matrix.blockDiagonal' P ∧
      (utMeanTT m L lam rfl rfl).eval = utMean m L lam ttNonlinearMap ∧
      (utCovTTMatrix m L lam α β rfl rfl).evalMatrix = utCov m L lam α β ttNonlinearMap ∧
      (utCovTTMatrix m L lam α β rfl rfl).evalMatrix.PosSemidef ∧
      (utCovTTMatrix m L lam α β rfl rfl).evalMatrix ≠ 0 := by
  let m_TT : TTDecomposition 2 ![2, 2] (fun _ ↦ 1) ℝ :=
    { cores := fun p _ _ _ ↦ if p.1 = 0 then 0 else 1 }
  let P : (p : Fin 2) → Matrix (TTCoreIdx ![2, 2] (fun _ ↦ 1) p)
      (TTCoreIdx ![2, 2] (fun _ ↦ 1) p) ℝ := fun _ ↦ 1
  let L := Matrix.blockDiagonal' P
  let m := ttStackEquiv ![2, 2] (fun _ ↦ 1) ℝ m_TT
  have hcard : storageCount 2 ![2, 2] (fun _ ↦ 1) = 4 := by
    rw [storageCount_def, Fin.sum_univ_two]; rfl
  have hw0 : 0 ≤ utCovWeight0 (storageCount 2 ![2, 2] (fun _ ↦ 1)) 0 1 2 := by
    rw [hcard, utCovWeight0_def, utMeanWeight0_def]; norm_num
  have hlam : 0 ≤ (storageCount 2 ![2, 2] (fun _ ↦ 1) : ℝ) + 0 := by rw [hcard]; norm_num
  refine ⟨m_TT, P, L, 0, 1, 2, fun _ ↦ Matrix.PosDef.one, ?_,
    eval_utMeanTT m L 0 rfl rfl (by decide), evalMatrix_utCovTTMatrix m L 0 1 2 rfl rfl (by decide),
    posSemidef_evalMatrix_utCovTTMatrix m L hw0 hlam rfl rfl (by decide), ?_⟩
  · rw [ProbabilityTheory.utBlockDiagonal_mul_transpose]; congr 1; funext p; simp [P]
  · intro hzero
    rw [evalMatrix_utCovTTMatrix m L 0 1 2 rfl rfl (by decide)] at hzero
    let idx₀ : (p : Fin 2) → Fin (![2, 2] p) := fun p ↦ ⟨0, by fin_cases p <;> decide⟩
    let c₀ : TTCoreIdx ![2, 2] (fun _ ↦ 1) 0 := (0, ⟨0, by decide⟩, 0)
    let c₁ : TTCoreIdx ![2, 2] (fun _ ↦ 1) 1 := (0, ⟨0, by decide⟩, 0)
    let x₀ : TTParamIdx 2 ![2, 2] (fun _ ↦ 1) := ⟨0, c₀⟩
    have hdiag := congr_fun (congr_fun hzero idx₀) idx₀
    rw [utCov_apply, Matrix.zero_apply] at hdiag
    have hnonneg : ∀ s ∈ (Finset.univ : Finset (UTIdx (TTParamIdx 2 ![2, 2] (fun _ ↦ 1)))),
        0 ≤ utCovWeight (TTParamIdx 2 ![2, 2] (fun _ ↦ 1)) 0 1 2 s *
          ((ttNonlinearMap (utSigmaPoint m L 0 s) idx₀ - utMean m L 0 ttNonlinearMap idx₀) *
            (ttNonlinearMap (utSigmaPoint m L 0 s) idx₀ - utMean m L 0 ttNonlinearMap idx₀)) := by
      intro s _; refine mul_nonneg ?_ (mul_self_nonneg _)
      rcases s with _ | (i | i)
      · rw [utCovWeight_none, card_ttParamIdx]; exact hw0
      · rw [utCovWeight_inl, card_ttParamIdx]; exact utSideWeight_nonneg hlam
      · rw [utCovWeight_inr, card_ttParamIdx]; exact utSideWeight_nonneg hlam
    have hzero_pt (s : UTIdx (TTParamIdx 2 ![2, 2] (fun _ ↦ 1)))
        (hsw : utCovWeight (TTParamIdx 2 ![2, 2] (fun _ ↦ 1)) 0 1 2 s ≠ 0) :
        ttNonlinearMap (utSigmaPoint m L 0 s) idx₀ = utMean m L 0 ttNonlinearMap idx₀ :=
      sub_eq_zero.mp (mul_self_eq_zero.mp ((mul_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiag s (Finset.mem_univ s))).resolve_left
        hsw))
    have heq_pos := hzero_pt (some (Sum.inl x₀))
      (by rw [utCovWeight_inl, card_ttParamIdx, hcard, utSideWeight_def]; norm_num)
    have heq_neg := hzero_pt (some (Sum.inr x₀))
      (by rw [utCovWeight_inr, card_ttParamIdx, hcard, utSideWeight_def]; norm_num)
    have hm0 : m ⟨0, c₀⟩ = 0 := by dsimp only [m]; rw [ttStackEquiv_def]; simp [m_TT, c₀]
    have hm1 : m ⟨1, c₁⟩ = 1 := by dsimp only [m]; rw [ttStackEquiv_def]; simp [m_TT, c₁]
    have heval (v : TTParamIdx 2 ![2, 2] (fun _ ↦ 1) → ℝ) :
        ttNonlinearMap v idx₀ = v x₀ * v ⟨1, c₁⟩ := by
      rw [ttNonlinearMap_apply, TTDecomposition.eval_def, TTDecomposition.prefixMat_succ,
        TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul,
        Matrix.mul_apply, Fin.sum_univ_one, TTDecomposition.slice_apply,
        TTDecomposition.slice_apply, ttStackEquiv_symm_cores, ttStackEquiv_symm_cores]; rfl
    have hsqrt4 : Real.sqrt (((4 : ℕ) : ℝ) + 0) = 2 := by
      push_cast; rw [add_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hval_pos : ttNonlinearMap (utSigmaPoint m L 0 (some (Sum.inl x₀))) idx₀ = 2 := by
      rw [heval]
      have h1 : utSigmaPoint m (Matrix.blockDiagonal' P) 0 (some (Sum.inl ⟨0, c₀⟩)) ⟨0, c₀⟩ = 2 :=
        by rw [utSigmaPoint_blockDiagonal'_inl_eq, card_ttParamIdx, hcard, hsqrt4, hm0]
           simp [P]
      have h2 : utSigmaPoint m (Matrix.blockDiagonal' P) 0 (some (Sum.inl ⟨0, c₀⟩)) ⟨1, c₁⟩ = 1 :=
        by rw [utSigmaPoint_blockDiagonal'_inl_ne m P 0 (by decide) c₀ c₁, hm1]
      change utSigmaPoint m (Matrix.blockDiagonal' P) 0 (some (Sum.inl ⟨0, c₀⟩)) ⟨0, c₀⟩ *
        utSigmaPoint m (Matrix.blockDiagonal' P) 0 (some (Sum.inl ⟨0, c₀⟩)) ⟨1, c₁⟩ = 2
      rw [h1, h2]; norm_num
    have hval_neg : ttNonlinearMap (utSigmaPoint m L 0 (some (Sum.inr x₀))) idx₀ = -2 := by
      rw [heval]
      have h1 : utSigmaPoint m (Matrix.blockDiagonal' P) 0 (some (Sum.inr ⟨0, c₀⟩)) ⟨0, c₀⟩ = -2 :=
        by rw [utSigmaPoint_blockDiagonal'_inr_eq, card_ttParamIdx, hcard, hsqrt4, hm0]
           simp [P]
      have h2 : utSigmaPoint m (Matrix.blockDiagonal' P) 0 (some (Sum.inr ⟨0, c₀⟩)) ⟨1, c₁⟩ = 1 :=
        by rw [utSigmaPoint_blockDiagonal'_inr_ne m P 0 (by decide) c₀ c₁, hm1]
      change utSigmaPoint m (Matrix.blockDiagonal' P) 0 (some (Sum.inr ⟨0, c₀⟩)) ⟨0, c₀⟩ *
        utSigmaPoint m (Matrix.blockDiagonal' P) 0 (some (Sum.inr ⟨0, c₀⟩)) ⟨1, c₁⟩ = -2
      rw [h1, h2]; norm_num
    linarith

/-- **Nontrivial `d = 3`, `I = ![5, 5, 5]` TT-UT Witness (`6_NumExp.tex` Section 6 setup)**:
exhibits a 3-core TT mean `m_TT` on `5 × 5 × 5` tensors, positive-definite core covariances `P`,
block-diagonal factor `L`, and scaled-UT parameters `(lam, α, β) = (0, 1, 2)` with exact TT mean
and covariance, positive semidefinite nonzero `evalMatrix`, strictly positive marginal variance,
and strictly positive `traceFast`. -/
theorem exists_nontrivial_utTT_fin_three :
    ∃ (m_TT : TTDecomposition 3 ![5, 5, 5] (fun _ ↦ 1) ℝ)
      (P : (p : Fin 3) → Matrix (TTCoreIdx ![5, 5, 5] (fun _ ↦ 1) p)
        (TTCoreIdx ![5, 5, 5] (fun _ ↦ 1) p) ℝ)
      (L : Matrix (TTParamIdx 3 ![5, 5, 5] (fun _ ↦ 1)) (TTParamIdx 3 ![5, 5, 5] (fun _ ↦ 1)) ℝ)
      (lam α β : ℝ),
      let m := ttStackEquiv ![5, 5, 5] (fun _ ↦ 1) ℝ m_TT
      let idx₀ : (p : Fin 3) → Fin (![5, 5, 5] p) := fun p ↦ ⟨0, by fin_cases p <;> decide⟩
      (∀ p, (P p).PosDef) ∧ L * Lᵀ = Matrix.blockDiagonal' P ∧
      (utMeanTT m L lam rfl rfl).eval = utMean m L lam ttNonlinearMap ∧
      (utCovTTMatrix m L lam α β rfl rfl).evalMatrix = utCov m L lam α β ttNonlinearMap ∧
      (utCovTTMatrix m L lam α β rfl rfl).evalMatrix.PosSemidef ∧
      (utCovTTMatrix m L lam α β rfl rfl).evalMatrix ≠ 0 ∧
      0 < utMarginalVar m L lam α β rfl rfl idx₀ ∧
      0 < (utCovTTMatrix m L lam α β rfl rfl).traceFast := by
  let m_TT : TTDecomposition 3 ![5, 5, 5] (fun _ ↦ 1) ℝ :=
    { cores := fun p _ _ _ ↦ if p.1 = 0 then 0 else 1 }
  let P : (p : Fin 3) → Matrix (TTCoreIdx ![5, 5, 5] (fun _ ↦ 1) p)
      (TTCoreIdx ![5, 5, 5] (fun _ ↦ 1) p) ℝ := fun _ ↦ 1
  let L := Matrix.blockDiagonal' P
  let m := ttStackEquiv ![5, 5, 5] (fun _ ↦ 1) ℝ m_TT
  let idx₀ : (p : Fin 3) → Fin (![5, 5, 5] p) := fun p ↦ ⟨0, by fin_cases p <;> decide⟩
  have hcard : storageCount 3 ![5, 5, 5] (fun _ ↦ 1) = 15 := by
    rw [storageCount_def, Fin.sum_univ_three]; rfl
  have hw0 : 0 ≤ utCovWeight0 (storageCount 3 ![5, 5, 5] (fun _ ↦ 1)) 0 1 2 := by
    rw [hcard, utCovWeight0_def, utMeanWeight0_def]; norm_num
  have hlam : 0 ≤ (storageCount 3 ![5, 5, 5] (fun _ ↦ 1) : ℝ) + 0 := by rw [hcard]; norm_num
  have hpsd := posSemidef_evalMatrix_utCovTTMatrix m L hw0 hlam rfl rfl (by decide)
  have hvar : 0 < utMarginalVar m L 0 1 2 rfl rfl idx₀ := by
    rw [utMarginalVar_eq_utCov_diag m L 0 1 2 rfl rfl (by decide) idx₀, utCov_apply]
    let c₀ : TTCoreIdx ![5, 5, 5] (fun _ ↦ 1) 0 := (0, ⟨0, by decide⟩, 0)
    let c₁ : TTCoreIdx ![5, 5, 5] (fun _ ↦ 1) 1 := (0, ⟨0, by decide⟩, 0)
    let c₂ : TTCoreIdx ![5, 5, 5] (fun _ ↦ 1) 2 := (0, ⟨0, by decide⟩, 0)
    let x₀ : TTParamIdx 3 ![5, 5, 5] (fun _ ↦ 1) := ⟨0, c₀⟩
    have hnonneg : ∀ s ∈ (Finset.univ : Finset (UTIdx (TTParamIdx 3 ![5, 5, 5] (fun _ ↦ 1)))),
        0 ≤ utCovWeight (TTParamIdx 3 ![5, 5, 5] (fun _ ↦ 1)) 0 1 2 s *
          ((ttNonlinearMap (utSigmaPoint m L 0 s) idx₀ - utMean m L 0 ttNonlinearMap idx₀) *
            (ttNonlinearMap (utSigmaPoint m L 0 s) idx₀ - utMean m L 0 ttNonlinearMap idx₀)) := by
      intro s _; refine mul_nonneg ?_ (mul_self_nonneg _)
      rcases s with _ | (i | i)
      · rw [utCovWeight_none, card_ttParamIdx]; exact hw0
      · rw [utCovWeight_inl, card_ttParamIdx]; exact utSideWeight_nonneg hlam
      · rw [utCovWeight_inr, card_ttParamIdx]; exact utSideWeight_nonneg hlam
    have hm0 : m ⟨0, c₀⟩ = 0 := by dsimp only [m]; rw [ttStackEquiv_def]; simp [m_TT, c₀]
    have hm1 : m ⟨1, c₁⟩ = 1 := by dsimp only [m]; rw [ttStackEquiv_def]; simp [m_TT, c₁]
    have hm2 : m ⟨2, c₂⟩ = 1 := by dsimp only [m]; rw [ttStackEquiv_def]; simp [m_TT, c₂]
    have heval (v : TTParamIdx 3 ![5, 5, 5] (fun _ ↦ 1) → ℝ) :
        ttNonlinearMap v idx₀ = v x₀ * v ⟨1, c₁⟩ * v ⟨2, c₂⟩ := by
      rw [ttNonlinearMap_apply, TTDecomposition.eval_def, TTDecomposition.prefixMat_succ,
        TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
        TTDecomposition.prefixMat_zero, Matrix.one_mul, Matrix.mul_apply, Fin.sum_univ_one,
        Matrix.mul_apply, Fin.sum_univ_one, TTDecomposition.slice_apply,
        TTDecomposition.slice_apply, TTDecomposition.slice_apply,
        ttStackEquiv_symm_cores, ttStackEquiv_symm_cores, ttStackEquiv_symm_cores]; rfl
    have hval_pos :
        ttNonlinearMap (utSigmaPoint m L 0 (some (Sum.inl x₀))) idx₀ = Real.sqrt 15 := by
      rw [heval]
      have h1 : utSigmaPoint m (Matrix.blockDiagonal' P) 0 (some (Sum.inl ⟨0, c₀⟩)) ⟨0, c₀⟩ =
          Real.sqrt 15 := by
        rw [utSigmaPoint_blockDiagonal'_inl_eq, card_ttParamIdx, hcard, hm0]; simp [P]
      have h2 : utSigmaPoint m (Matrix.blockDiagonal' P) 0 (some (Sum.inl ⟨0, c₀⟩)) ⟨1, c₁⟩ = 1 :=
        by rw [utSigmaPoint_blockDiagonal'_inl_ne m P 0 (by decide) c₀ c₁, hm1]
      have h3 : utSigmaPoint m (Matrix.blockDiagonal' P) 0 (some (Sum.inl ⟨0, c₀⟩)) ⟨2, c₂⟩ = 1 :=
        by rw [utSigmaPoint_blockDiagonal'_inl_ne m P 0 (by decide) c₀ c₂, hm2]
      change utSigmaPoint m (Matrix.blockDiagonal' P) 0 (some (Sum.inl ⟨0, c₀⟩)) ⟨0, c₀⟩ *
        utSigmaPoint m (Matrix.blockDiagonal' P) 0 (some (Sum.inl ⟨0, c₀⟩)) ⟨1, c₁⟩ *
        utSigmaPoint m (Matrix.blockDiagonal' P) 0 (some (Sum.inl ⟨0, c₀⟩)) ⟨2, c₂⟩ = Real.sqrt 15
      rw [h1, h2, h3, mul_one, mul_one]
    have hval_neg :
        ttNonlinearMap (utSigmaPoint m L 0 (some (Sum.inr x₀))) idx₀ = -Real.sqrt 15 := by
      rw [heval]
      have h1 : utSigmaPoint m (Matrix.blockDiagonal' P) 0 (some (Sum.inr ⟨0, c₀⟩)) ⟨0, c₀⟩ =
          -Real.sqrt 15 := by
        rw [utSigmaPoint_blockDiagonal'_inr_eq, card_ttParamIdx, hcard, hm0]; simp [P]
      have h2 : utSigmaPoint m (Matrix.blockDiagonal' P) 0 (some (Sum.inr ⟨0, c₀⟩)) ⟨1, c₁⟩ = 1 :=
        by rw [utSigmaPoint_blockDiagonal'_inr_ne m P 0 (by decide) c₀ c₁, hm1]
      have h3 : utSigmaPoint m (Matrix.blockDiagonal' P) 0 (some (Sum.inr ⟨0, c₀⟩)) ⟨2, c₂⟩ = 1 :=
        by rw [utSigmaPoint_blockDiagonal'_inr_ne m P 0 (by decide) c₀ c₂, hm2]
      change utSigmaPoint m (Matrix.blockDiagonal' P) 0 (some (Sum.inr ⟨0, c₀⟩)) ⟨0, c₀⟩ *
        utSigmaPoint m (Matrix.blockDiagonal' P) 0 (some (Sum.inr ⟨0, c₀⟩)) ⟨1, c₁⟩ *
        utSigmaPoint m (Matrix.blockDiagonal' P) 0 (some (Sum.inr ⟨0, c₀⟩)) ⟨2, c₂⟩ = -Real.sqrt 15
      rw [h1, h2, h3, mul_one, mul_one]
    by_cases hdiff :
        ttNonlinearMap (utSigmaPoint m L 0 (some (Sum.inl x₀))) idx₀ =
          utMean m L 0 ttNonlinearMap idx₀
    · refine Finset.sum_pos' hnonneg ⟨some (Sum.inr x₀), Finset.mem_univ _, mul_pos ?_ ?_⟩
      · rw [utCovWeight_inr, card_ttParamIdx, hcard, utSideWeight_def]; norm_num
      · have hsq : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
        have hne_neg : ttNonlinearMap (utSigmaPoint m L 0 (some (Sum.inr x₀))) idx₀ -
            utMean m L 0 ttNonlinearMap idx₀ ≠ 0 := by linarith
        exact mul_self_pos.mpr hne_neg
    · refine Finset.sum_pos' hnonneg ⟨some (Sum.inl x₀), Finset.mem_univ _, mul_pos ?_ ?_⟩
      · rw [utCovWeight_inl, card_ttParamIdx, hcard, utSideWeight_def]; norm_num
      · exact mul_self_pos.mpr (sub_ne_zero.mpr hdiff)
  refine ⟨m_TT, P, L, 0, 1, 2, fun _ ↦ Matrix.PosDef.one, ?_,
    eval_utMeanTT m L 0 rfl rfl (by decide), evalMatrix_utCovTTMatrix m L 0 1 2 rfl rfl (by decide),
    hpsd, ?_, hvar, ?_⟩
  · rw [ProbabilityTheory.utBlockDiagonal_mul_transpose]; congr 1; funext p; simp [P]
  · intro hzero
    have hv := utMarginalVar_eq_evalMatrix_diag m L 0 1 2 rfl rfl idx₀
    rw [hzero, Matrix.zero_apply] at hv
    linarith
  · rw [TTMatrix.traceFast_eq_trace_evalMatrix, Matrix.trace]
    refine lt_of_lt_of_le hvar ?_
    rw [utMarginalVar_eq_evalMatrix_diag]
    exact Finset.single_le_sum (fun idx _ ↦ hpsd.diag_nonneg (i := idx)) (Finset.mem_univ idx₀)

end Witnesses

/-! ### 4. End-to-End Bayesian ALS & Orthogonalized Bayesian ALS to TT-UT Pipeline -/

section EndToEndPipeline

/-- **End-to-End Pipeline (Algorithm 3.1 → Algorithm 5.1)**: given prior TT core means `m₀`,
positive-definite prior covariances `P₀`, noisy observation `y`, and noise std `σ ≠ 0`, running a
Bayesian ALS sweep `T_post = bayesianALSTTSweep m₀ P₀ σ y T_init` with posterior covariances
`P_post p = bayesianALSTTStepCov P₀ T_post σ p` produces positive-definite core covariances whose
traces strictly do not exceed the prior traces, and whose block-diagonal Cholesky factor `L` yields
exact TT-format UT mean, symmetric PSD TTm-format UT covariance (at `α = 1`, `λ = 0`, `β = 2`),
and exact 95% confidence intervals matching `utMean` and `utCov`. -/
theorem bayesianALSTTSweep_ut_endToEnd {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (hd : 0 < d) (m₀ : (p : Fin d) → Fin (r p.castSucc) → Fin (I p) → Fin (r p.succ) → ℝ)
    {P₀ : (p : Fin d) → Matrix (TTCoreIdx I r p) (TTCoreIdx I r p) ℝ}
    (hP₀ : ∀ p, (P₀ p).PosDef) {σ : ℝ} (hσ : σ ≠ 0) (y : ((q : Fin d) → Fin (I q)) → ℝ)
    (T_init : TTDecomposition d I r ℝ) (idx : (p : Fin d) → Fin (I p)) :
    let T_post := bayesianALSTTSweep m₀ P₀ σ y T_init
    let P_post : (p : Fin d) → Matrix (TTCoreIdx I r p) (TTCoreIdx I r p) ℝ :=
      bayesianALSTTStepCov P₀ T_post σ
    let mVec := ttStackEquiv I r ℝ T_post
    let L := Matrix.blockDiagonal' fun p ↦ ttCoreCholeskyFactor I r p
      (posDef_bayesianALSTTStepCov hP₀ T_post hσ p)
    let lam := utLambda (storageCount d I r) 1 0
    (∀ p, (P_post p).PosDef ∧ Matrix.trace (P_post p) ≤ Matrix.trace (P₀ p)) ∧
      L * Lᵀ = TauCeti.covMatrix (ttStackedGaussian T_post P_post) ∧
      (utMeanTT mVec L lam hr0 hrd).eval = utMean mVec L lam ttNonlinearMap ∧
      (utCovTTMatrix mVec L lam 1 2 hr0 hrd).evalMatrix = utCov mVec L lam 1 2 ttNonlinearMap ∧
      (utCovTTMatrix mVec L lam 1 2 hr0 hrd).evalMatrix.PosSemidef ∧
      utConfidenceInterval95 mVec L lam 1 2 hr0 hrd idx =
        Set.Icc (utMean mVec L lam ttNonlinearMap idx -
            (196 / 100 : ℝ) * Real.sqrt (utCov mVec L lam 1 2 ttNonlinearMap idx idx))
          (utMean mVec L lam ttNonlinearMap idx +
            (196 / 100 : ℝ) * Real.sqrt (utCov mVec L lam 1 2 ttNonlinearMap idx idx)) := by
  intro T_post P_post mVec L lam
  have hPpost : ∀ p, (P_post p).PosDef := posDef_bayesianALSTTStepCov hP₀ T_post hσ
  have hlam_def : lam = utLambda (storageCount d I r) 1 0 := rfl
  have hlam_eq : lam = 0 := by rw [hlam_def, utLambda_def]; ring
  have hw0 : 0 ≤ utCovWeight0 (storageCount d I r) lam 1 2 := by
    rw [hlam_def]; exact (utCovWeight0_unit_alpha_pos (storageCount d I r)).le
  have hlam_nn : 0 ≤ (storageCount d I r : ℝ) + lam := by rw [hlam_eq]; positivity
  have hut := utAlgorithmCholesky_exact T_post hPpost lam 1 2 hr0 hrd hd
  refine ⟨fun p ↦ ⟨hPpost p, ?_⟩, hut.1, hut.2.1, hut.2.2.1,
    posSemidef_evalMatrix_utCovTTMatrix _ _ hw0 hlam_nn hr0 hrd hd,
    utConfidenceInterval95_eq_utMean_utCov mVec L lam 1 2 hr0 hrd hd idx⟩
  dsimp only [P_post]; rw [bayesianALSTTStepCov_def]
  exact trace_bayesianALSPostCov_le (hP₀ p) (ttEnvMatrixFull T_post p) hσ

/-- Positive definiteness of the site-`n`-mixed-canonical Bayesian ALS posterior covariance. -/
theorem posDef_orthoBayesianALSPostCov {K : Type*} [Fintype K] [DecidableEq K]
    {P₀ : Matrix K K ℝ} (hP₀ : P₀.PosDef) {σ : ℝ} (hσ : σ ≠ 0) :
    (orthoBayesianALSPostCov P₀ σ).PosDef := by
  have h := posDef_bayesianALSPostCov hP₀ (1 : Matrix K K ℝ) hσ
  rwa [bayesianALSPostCov_def, Matrix.transpose_one, Matrix.one_mul, ← orthoBayesianALSPostCov_def]
    at h

/-- Trace contraction for the site-`n`-mixed-canonical Bayesian ALS posterior covariance. -/
theorem trace_orthoBayesianALSPostCov_le {K : Type*} [Fintype K] [DecidableEq K]
    {P₀ : Matrix K K ℝ} (hP₀ : P₀.PosDef) {σ : ℝ} (hσ : σ ≠ 0) :
    Matrix.trace (orthoBayesianALSPostCov P₀ σ) ≤ Matrix.trace P₀ := by
  have h := trace_bayesianALSPostCov_le hP₀ (1 : Matrix K K ℝ) hσ
  rwa [bayesianALSPostCov_def, Matrix.transpose_one, Matrix.one_mul, ← orthoBayesianALSPostCov_def]
    at h

/-- An `orthoBayesianALSForwardStep` with invertible `R_L` preserves positive definiteness of both
posterior and prior covariances across every core `p`. -/
theorem posDef_orthoBayesianALSForwardStep {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (st : OrthoBayesianALSState d I r)
    (n : Fin d) (hn : n.1 + 1 < d) {σ : ℝ} (hσ : σ ≠ 0) (y : ((q : Fin d) → Fin (I q)) → ℝ)
    (Q_L : LRQMat I r n ℝ) {R_L : LRRMat r n ℝ} (hR : IsUnit R_L)
    (hcov : ∀ p, (st.2.1 p).PosDef) (hP₀ : ∀ p, (st.2.2.2 p).PosDef) :
    let st' := orthoBayesianALSForwardStep st n hn σ y Q_L R_L
    (∀ p, (st'.2.1 p).PosDef) ∧ (∀ p, (st'.2.2.2 p).PosDef) := by
  intro st'
  have hunitL := isUnit_kronLeftOrthOp (r n.castSucc) (I n) (r n.succ) hR
  have hunitR : ∀ (p : Fin d) (h : n.1 + 1 = p.1), IsUnit (kronRightAbsorbLeftOp (r p.castSucc)
      (I p) (r p.succ) (R_L.submatrix (Fin.cast (congrArg r (Fin.ext h.symm)))
        (Fin.cast (congrArg r (Fin.ext h.symm))))) := fun p h ↦ by
    refine isUnit_kronRightAbsorbLeftOp _ _ _ ?_
    let e : Fin (r p.castSucc) ≃ Fin (r n.succ) := finCongr (congrArg r (Fin.ext h.symm))
    rcases hR with ⟨⟨_, B, hAB, hBA⟩, hEq⟩
    have hAB' : R_L * B = 1 := hEq ▸ hAB; have hBA' : B * R_L = 1 := hEq ▸ hBA
    refine ⟨⟨R_L.submatrix e e, B.submatrix e e, ?_, ?_⟩, rfl⟩
    · rw [Matrix.submatrix_mul_equiv R_L B e e e, hAB', Matrix.submatrix_one_equiv e]
    · rw [Matrix.submatrix_mul_equiv B R_L e e e, hBA', Matrix.submatrix_one_equiv e]
  refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩ <;> dsimp only [st']
  · rw [orthoBayesianALSForwardStep_cov]
    split_ifs with hp hnext
    · subst hp; exact posDef_mul_mul_transpose (posDef_orthoBayesianALSPostCov (hP₀ p) hσ) hunitL
    · exact posDef_mul_mul_transpose (hcov p) (hunitR p hnext)
    · exact hcov p
  · rw [orthoBayesianALSForwardStep_priorCov]
    split_ifs with hp hnext
    · subst hp; exact posDef_mul_mul_transpose (hP₀ p) hunitL
    · exact posDef_mul_mul_transpose (hP₀ p) (hunitR p hnext)
    · exact hP₀ p

/-- **End-to-End Orthogonalized Step → TT-UT Pipeline (Algorithm 4.1 → Algorithm 5.1)**:
a forward orthogonalized Bayesian ALS step with invertible `R_L` preserves mixed-canonicality at
`n + 1`, keeps covariances `PosDef`, and feeds into exact TT-format UT moments and intervals. -/
theorem orthoBayesianALSForwardStep_ut_endToEnd {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (hd : 0 < d) (st : OrthoBayesianALSState d I r) (n : Fin d) (hn : n.1 + 1 < d)
    (hcan : IsSiteMixedCanonical st.1 n) {σ : ℝ} (hσ : σ ≠ 0)
    (y : ((q : Fin d) → Fin (I q)) → ℝ) {Q_L : LRQMat I r n ℝ} (hQ : Q_L.IsOrthonormalCols)
    {R_L : LRRMat r n ℝ} (hR : IsUnit R_L)
    (hcov : ∀ p, (st.2.1 p).PosDef) (hP₀ : ∀ p, (st.2.2.2 p).PosDef)
    (idx : (p : Fin d) → Fin (I p)) :
    let st' := orthoBayesianALSForwardStep st n hn σ y Q_L R_L
    let hP' := (posDef_orthoBayesianALSForwardStep st n hn hσ y Q_L hR hcov hP₀).1
    let mVec := ttStackEquiv I r ℝ st'.1
    let L := Matrix.blockDiagonal' fun p ↦ ttCoreCholeskyFactor I r p (hP' p)
    let lam := utLambda (storageCount d I r) 1 0
    IsSiteMixedCanonical st'.1 ⟨n.1 + 1, hn⟩ ∧
      bayesianALSPostCov (st'.2.2.2 ⟨n.1 + 1, hn⟩) (ttEnvMatrixFull st'.1 ⟨n.1 + 1, hn⟩) σ =
        orthoBayesianALSPostCov (st'.2.2.2 ⟨n.1 + 1, hn⟩) σ ∧
      L * Lᵀ = TauCeti.covMatrix (ttStackedGaussian st'.1 st'.2.1) ∧
      (utMeanTT mVec L lam hr0 hrd).eval = utMean mVec L lam ttNonlinearMap ∧
      (utCovTTMatrix mVec L lam 1 2 hr0 hrd).evalMatrix = utCov mVec L lam 1 2 ttNonlinearMap ∧
      utConfidenceInterval95 mVec L lam 1 2 hr0 hrd idx =
        Set.Icc (utMean mVec L lam ttNonlinearMap idx -
            (196 / 100 : ℝ) * Real.sqrt (utCov mVec L lam 1 2 ttNonlinearMap idx idx))
          (utMean mVec L lam ttNonlinearMap idx +
            (196 / 100 : ℝ) * Real.sqrt (utCov mVec L lam 1 2 ttNonlinearMap idx idx)) := by
  intro st' hP' mVec L lam
  have hcan' := isSiteMixedCanonical_orthoBayesianALSForwardStep st n hn hcan σ y hQ R_L
  have hut := utAlgorithmCholesky_exact st'.1 hP' lam 1 2 hr0 hrd hd
  exact ⟨hcan', bayesianALSPostCov_siteMixedCanonical hcan' hr0 hrd _ σ, hut.1, hut.2.1, hut.2.2.1,
    utConfidenceInterval95_eq_utMean_utCov mVec L lam 1 2 hr0 hrd hd idx⟩

/-- **Concrete `d = 3` End-to-End Witness** instantiating `bayesianALSTTSweep_ut_endToEnd` on a
`5 × 5 × 5` tensor train with `y = 1` and unit prior covariances `P₀ = fun _ ↦ 1`. -/
theorem exists_bayesianALSTTSweep_ut_fin_three_witness :
    let I : Fin 3 → ℕ := ![5, 5, 5]; let r : Fin 4 → ℕ := (fun _ ↦ 1)
    let m₀ : (p : Fin 3) → Fin (r p.castSucc) → Fin (I p) → Fin (r p.succ) → ℝ :=
      fun p _ _ _ ↦ if p.1 = 0 then 0 else 1
    let P₀ : (p : Fin 3) → Matrix (TTCoreIdx I r p) (TTCoreIdx I r p) ℝ := fun _ ↦ 1
    let y : ((q : Fin 3) → Fin (I q)) → ℝ := fun _ ↦ 1
    let T_post := bayesianALSTTSweep m₀ P₀ 1 y ⟨m₀⟩
    let P_post : (p : Fin 3) → Matrix (TTCoreIdx I r p) (TTCoreIdx I r p) ℝ :=
      bayesianALSTTStepCov P₀ T_post 1
    let mVec := ttStackEquiv I r ℝ T_post
    let L := Matrix.blockDiagonal' fun p ↦ ttCoreCholeskyFactor I r p
      (posDef_bayesianALSTTStepCov (fun _ ↦ Matrix.PosDef.one) T_post one_ne_zero p)
    let lam := utLambda (storageCount 3 I r) 1 0
    (∀ p, (P_post p).PosDef ∧ Matrix.trace (P_post p) ≤ Matrix.trace (P₀ p)) ∧
      L * Lᵀ = TauCeti.covMatrix (ttStackedGaussian T_post P_post) ∧
      (utMeanTT mVec L lam rfl rfl).eval = utMean mVec L lam ttNonlinearMap ∧
      (utCovTTMatrix mVec L lam 1 2 rfl rfl).evalMatrix = utCov mVec L lam 1 2 ttNonlinearMap := by
  intro I r m₀ P₀ y T_post P_post mVec L lam
  have h := bayesianALSTTSweep_ut_endToEnd rfl rfl (by decide : 0 < 3) m₀
    (fun _ ↦ Matrix.PosDef.one) one_ne_zero y ⟨m₀⟩ fun p ↦ ⟨0, by fin_cases p <;> decide⟩
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end EndToEndPipeline

end Papers.arxiv_2012_11228
