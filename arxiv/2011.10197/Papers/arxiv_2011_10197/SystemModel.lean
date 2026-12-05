module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodan Shao, Xiaoming Chen, Derrick Wing
   Kwan Ng, Caijun Zhong, Zhaoyang Zhang, "Cooperative Activity Detection: Sourced and Unsourced
   Massive Random Access Paradigms", arXiv:2011.10197 (v1), https://arxiv.org/abs/2011.10197v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Statistics.Robust.ScatterMEstimator
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Cooperative Activity Detection: System Model and Local Estimators

Formalizes Section II (System Model), Section III.A.1 (Covariance-Based Local Estimator),
Section IV (Cooperative Unsourced Random Access inner/outer code structure), Section V.A
(computational complexity and communication cost), and Section VI.B (unsourced detection error
metrics) of *Cooperative Activity Detection: Sourced and Unsourced Massive Random Access Paradigms*
(`arXiv:2011.10197v1`).

## Source correspondence

- `activeDevices`, `activeDeviceCount`, `deviceStateVector`, `receivedSignal_eq_matrixProd`:
  Section II and Equation `(1)` (, `Final.tex:61, 70-73`).
- `linearObservationMatrix_mulVec_elim`, `receivedColumn_law`, `receivedColumn_cov_entry`:
  Equation `(2)` (, `Final.tex:89`).
- `mlCost`, `mlCost_eq_gaussScatterLoss`, `gaussianLikelihood`, `det_pi_smul_modelCov`,
  `neg_log_gaussianLikelihood_div_eq_mlCost`: Equations `(3)-(4)` (, ,
  `Final.tex:95-101`).
- `IsValidTreeCodePartition`, `treeCode_bBar_le`, `unsourcedSignal_eq_matrixProd`,
  `unsourcedCov_eq_modelCov`, `unsourcedColumn_law`: Section IV.A and Equations `(29)-(30)`
  (, , `Final.tex:300-312`).
- `unsourcedActiveList`, `unsourcedOuterDecodedList`: Section IV.B and Equation `(31)`
  (, `Final.tex:323-327`).
- `cadTimeComplexity`, `ampTimeComplexity`, `oampMmvTimeComplexity`, `sourcedCommCost`,
  `unsourcedCommCost`, `unsourcedCommCost_lt_sourcedCommCost`: Table I and Section V.A
  (`Final.tex:352-369`).
- `unsourcedMissedDetectionRate`, `unsourcedFalseAlarmRate`, `unsourcedErrorProb`: Section VI.B
  (`Final.tex:589`).

## Formalization notes

Equation `(4)` (, `Final.tex:100`) writes $f(\boldsymbol{\gamma}_b) =
-P(\mathbf{Y}_b|\boldsymbol{\gamma}_b) = \ln\det(\boldsymbol{\Sigma}_b) +
\mathrm{tr}(\boldsymbol{\Sigma}_b^{-1}\hat{\boldsymbol{\Sigma}}_{b\mathbf{y}})$, abbreviating
$-\frac{1}{M}\ln P(\mathbf{Y}_b|\boldsymbol{\gamma}_b) - L\ln\pi$; we formalize `mlCost` as the
explicit formula on the right-hand side and relate it to `gaussianLikelihood`.
-/

public section

namespace Papers.arxiv_2011_10197

open scoped ComplexConjugate ComplexOrder Matrix

section DeviceStateAndSignal

/-- Device state vector $\gamma_{b,n} = \chi_n g_{b,n}$ at an access point. -/
noncomputable def deviceStateVector {ιN : Type*} (χ : ιN → Bool) (g : ιN → ℝ) :
    EuclideanSpace ℝ ιN := WithLp.toLp 2 (fun n ↦ if χ n then g n else 0)

theorem deviceStateVector_def {ιN : Type*} (χ : ιN → Bool) (g : ιN → ℝ) :
    deviceStateVector χ g = WithLp.toLp 2 (fun n ↦ if χ n then g n else 0) := by rfl

@[simp]
theorem deviceStateVector_apply {ιN : Type*} (χ : ιN → Bool) (g : ιN → ℝ) (n : ιN) :
    deviceStateVector χ g n = if χ n then g n else 0 := by rfl

theorem deviceStateVector_nonneg {ιN : Type*} {χ : ιN → Bool} {g : ιN → ℝ}
    (hg : ∀ n, 0 ≤ g n) (n : ιN) : 0 ≤ deviceStateVector χ g n := by
  by_cases h : χ n <;> simp [h, hg n]

/-- Received signal at an access point as the sum over active devices plus additive noise. -/
noncomputable def receivedSignalSum {ιL ιN ιM : Type*} [Fintype ιN] (χ : ιN → Bool)
    (S : Matrix ιL ιN ℂ) (g : ιN → ℝ) (H : Matrix ιN ιM ℂ) (W : Matrix ιL ιM ℂ) :
    Matrix ιL ιM ℂ :=
  (∑ n : ιN,
    if χ n then (Real.sqrt (g n) : ℂ) • Matrix.vecMulVec (fun l ↦ S l n) (fun m ↦ H n m) else 0) +
    W

theorem receivedSignalSum_def {ιL ιN ιM : Type*} [Fintype ιN] (χ : ιN → Bool)
    (S : Matrix ιL ιN ℂ) (g : ιN → ℝ) (H : Matrix ιN ιM ℂ) (W : Matrix ιL ιM ℂ) :
    receivedSignalSum χ S g H W =
      (∑ n : ιN, if χ n then
        (Real.sqrt (g n) : ℂ) • Matrix.vecMulVec (fun l ↦ S l n) (fun m ↦ H n m) else 0) + W := by
  rfl

@[simp]
theorem receivedSignalSum_apply {ιL ιN ιM : Type*} [Fintype ιN] (χ : ιN → Bool)
    (S : Matrix ιL ιN ℂ) (g : ιN → ℝ) (H : Matrix ιN ιM ℂ) (W : Matrix ιL ιM ℂ)
    (l : ιL) (m : ιM) :
    receivedSignalSum χ S g H W l m =
      (∑ n : ιN, if χ n then (Real.sqrt (g n) : ℂ) * (S l n * H n m) else 0) + W l m := by
  simp only [receivedSignalSum_def, Matrix.add_apply, Matrix.sum_apply]
  refine congrArg (· + W l m) (Finset.sum_congr rfl fun n _ ↦ ?_)
  by_cases h : χ n <;> simp [h, Matrix.vecMulVec_apply]

/-- Active device set $\mathcal{K} = \{n : \chi_n = 1\}$ at a given time slot. -/
def activeDevices {ιN : Type*} [Fintype ιN] (χ : ιN → Bool) : Finset ιN :=
  Finset.univ.filter (fun n ↦ χ n = true)

theorem activeDevices_def {ιN : Type*} [Fintype ιN] (χ : ιN → Bool) :
    activeDevices χ = Finset.univ.filter (fun n ↦ χ n = true) := by rfl

@[simp]
theorem mem_activeDevices_iff {ιN : Type*} [Fintype ιN] (χ : ιN → Bool) (n : ιN) :
    n ∈ activeDevices χ ↔ χ n = true := by simp [activeDevices_def]

/-- Number of active devices $K = |\mathcal{K}|_c$. -/
def activeDeviceCount {ιN : Type*} [Fintype ιN] (χ : ιN → Bool) : ℕ := (activeDevices χ).card

theorem activeDeviceCount_def {ιN : Type*} [Fintype ιN] (χ : ιN → Bool) :
    activeDeviceCount χ = (activeDevices χ).card := by rfl

theorem activeDeviceCount_le_card {ιN : Type*} [Fintype ιN] (χ : ιN → Bool) :
    activeDeviceCount χ ≤ Fintype.card ιN := by
  rw [activeDeviceCount_def, activeDevices_def]; exact Finset.card_filter_le _ _

/-- Equivalence between `receivedSignalSum` and the explicit sum over `activeDevices χ`. -/
theorem receivedSignalSum_eq_sum_activeDevices {ιL ιN ιM : Type*} [Fintype ιN]
    (χ : ιN → Bool) (S : Matrix ιL ιN ℂ) (g : ιN → ℝ) (H : Matrix ιN ιM ℂ)
    (W : Matrix ιL ιM ℂ) :
    receivedSignalSum χ S g H W =
      (∑ n ∈ activeDevices χ,
        (Real.sqrt (g n) : ℂ) • Matrix.vecMulVec (fun l ↦ S l n) (fun m ↦ H n m)) + W := by
  rw [receivedSignalSum_def, activeDevices_def, Finset.sum_filter]

/-- Square-root diagonal matrix $\boldsymbol{\Gamma}_b^{1/2}$ of a real device state vector. -/
noncomputable def sqrtDiagMatrix {ιN : Type*} [DecidableEq ιN] (γ : EuclideanSpace ℝ ιN) :
    Matrix ιN ιN ℂ := Matrix.diagonal (fun n ↦ (Real.sqrt (γ n) : ℂ))

theorem sqrtDiagMatrix_def {ιN : Type*} [DecidableEq ιN] (γ : EuclideanSpace ℝ ιN) :
    sqrtDiagMatrix γ = Matrix.diagonal (fun n ↦ (Real.sqrt (γ n) : ℂ)) := by rfl

@[simp]
theorem sqrtDiagMatrix_apply {ιN : Type*} [DecidableEq ιN] (γ : EuclideanSpace ℝ ιN) (i j : ιN) :
    sqrtDiagMatrix γ i j = if i = j then (Real.sqrt (γ i) : ℂ) else 0 := by
  rw [sqrtDiagMatrix_def, Matrix.diagonal_apply]

/-- Equivalence between the active-device sum and the matrix product
$\mathbf{S} \boldsymbol{\Gamma}_b^{1/2} \mathbf{H}_b + \mathbf{W}_b$. -/
theorem receivedSignal_eq_matrixProd {ιL ιN ιM : Type*} [Fintype ιN] [DecidableEq ιN]
    (χ : ιN → Bool) (S : Matrix ιL ιN ℂ) (g : ιN → ℝ) (H : Matrix ιN ιM ℂ)
    (W : Matrix ιL ιM ℂ) :
    receivedSignalSum χ S g H W = S * sqrtDiagMatrix (deviceStateVector χ g) * H + W := by
  ext l m; rw [receivedSignalSum_apply, Matrix.add_apply, Matrix.mul_apply]
  refine congrArg (· + W l m) (Finset.sum_congr rfl fun n _ ↦ ?_)
  rw [sqrtDiagMatrix_def, Matrix.mul_diagonal]
  by_cases h : χ n <;> simp [h, mul_assoc, mul_left_comm]

end DeviceStateAndSignal

section CovarianceAndEstimator

/-- Model covariance matrix
$\boldsymbol{\Sigma}_b(\boldsymbol{\gamma}_b) =
\mathbf{S} \boldsymbol{\Gamma}_b \mathbf{S}^H + \sigma^2 \mathbf{I}_L$. -/
noncomputable def modelCov {ιL ιN : Type*} [Fintype ιN] [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (γ : EuclideanSpace ℝ ιN) : Matrix ιL ιL ℂ :=
  S * Matrix.diagonal (fun n ↦ (γ n : ℂ)) * Sᴴ + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix ιL ιL ℂ)

theorem modelCov_def {ιL ιN : Type*} [Fintype ιN] [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (γ : EuclideanSpace ℝ ιN) :
    modelCov S σ γ = S * Matrix.diagonal (fun n ↦ (γ n : ℂ)) * Sᴴ +
      ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix ιL ιL ℂ) := by rfl

/-- Leave-one-out covariance matrix
$\boldsymbol{\Sigma}_{bn} = \boldsymbol{\Sigma}_b - \gamma_{bn} \mathbf{s}_n \mathbf{s}_n^H$. -/
noncomputable def modelCovLoo {ιL ιN : Type*} [Fintype ιN] [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (γ : EuclideanSpace ℝ ιN) (n : ιN) : Matrix ιL ιL ℂ :=
  modelCov S σ γ - (γ n : ℂ) • Matrix.vecMulVec (fun l ↦ S l n) (star (fun l ↦ S l n))

theorem modelCovLoo_def {ιL ιN : Type*} [Fintype ιN] [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (γ : EuclideanSpace ℝ ιN) (n : ιN) :
    modelCovLoo S σ γ n = modelCov S σ γ -
      (γ n : ℂ) • Matrix.vecMulVec (fun l ↦ S l n) (star (fun l ↦ S l n)) := by rfl

theorem modelCov_eq_loo_add_rankOne {ιL ιN : Type*} [Fintype ιN] [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (γ : EuclideanSpace ℝ ιN) (n : ιN) :
    modelCov S σ γ = modelCovLoo S σ γ n +
      (γ n : ℂ) • Matrix.vecMulVec (fun l ↦ S l n) (star (fun l ↦ S l n)) := by
  rw [modelCovLoo_def, sub_add_cancel]

private theorem diag_mul_conjTranspose_eq_sum {ιL ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (w : ιN → ℝ) :
    S * Matrix.diagonal (fun n ↦ (w n : ℂ)) * Sᴴ =
      ∑ n : ιN, (w n : ℂ) • Matrix.vecMulVec (fun l ↦ S l n) (star (fun l ↦ S l n)) := by
  ext i j; rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Pi.star_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

theorem modelCovLoo_eq_modelCov_update_zero {ιL ιN : Type*} [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (γ : EuclideanSpace ℝ ιN) (n : ιN) :
    modelCovLoo S σ γ n = modelCov S σ (WithLp.toLp 2 (Function.update γ n 0)) := by
  rw [modelCovLoo_def, modelCov_def, modelCov_def]
  simp only [diag_mul_conjTranspose_eq_sum]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
  have h0 : ((WithLp.toLp 2 (Function.update γ.ofLp n 0) : EuclideanSpace ℝ ιN) n : ℂ) •
      Matrix.vecMulVec (fun l ↦ S l n) (star (fun l ↦ S l n)) = 0 := by simp
  have hrest :
      (∑ k ∈ Finset.univ.erase n,
          ((WithLp.toLp 2 (Function.update γ.ofLp n 0) : EuclideanSpace ℝ ιN) k : ℂ) •
            Matrix.vecMulVec (fun l ↦ S l k) (star (fun l ↦ S l k))) =
        ∑ k ∈ Finset.univ.erase n,
          (γ k : ℂ) • Matrix.vecMulVec (fun l ↦ S l k) (star (fun l ↦ S l k)) :=
    Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
  rw [h0, zero_add, hrest]; abel

theorem modelCov_isHermitian {ιL ιN : Type*} [Fintype ιN] [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (γ : EuclideanSpace ℝ ιN) : (modelCov S σ γ).IsHermitian := by
  rw [modelCov_def, Matrix.IsHermitian]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.diagonal_conjTranspose]
  have hdiag : Matrix.diagonal (star fun n ↦ (γ n : ℂ)) =
      Matrix.diagonal fun n ↦ (γ n : ℂ) := by congr 1; ext n; simp
  have hσ : star ((σ ^ 2 : ℝ) : ℂ) = ((σ ^ 2 : ℝ) : ℂ) := by simp
  rw [hdiag, hσ, Matrix.mul_assoc]

private theorem modelCov_eq_gram_add_noise {ιL ιN : Type*} [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN] (S : Matrix ιL ιN ℂ) (σ : ℝ)
    {γ : EuclideanSpace ℝ ιN} (hγ : ∀ n, 0 ≤ γ n) :
    modelCov S σ γ = (S * sqrtDiagMatrix γ) * (S * sqrtDiagMatrix γ)ᴴ +
      ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix ιL ιL ℂ) := by
  rw [modelCov_def, Matrix.conjTranspose_mul]
  have hsqrtH : (sqrtDiagMatrix γ)ᴴ = sqrtDiagMatrix γ := by
    rw [sqrtDiagMatrix_def, Matrix.diagonal_conjTranspose]; congr 1; ext n; simp
  have hsq : sqrtDiagMatrix γ * sqrtDiagMatrix γ = Matrix.diagonal (fun n ↦ (γ n : ℂ)) := by
    rw [sqrtDiagMatrix_def, Matrix.diagonal_mul_diagonal]
    congr 1; ext n; norm_cast; exact Real.mul_self_sqrt (hγ n)
  rw [hsqrtH, Matrix.mul_assoc S (sqrtDiagMatrix γ), ← Matrix.mul_assoc (sqrtDiagMatrix γ), hsq,
    ← Matrix.mul_assoc]

theorem modelCov_posDef {ιL ιN : Type*} [Finite ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) {σ : ℝ} (hσ : σ ≠ 0)
    {γ : EuclideanSpace ℝ ιN} (hγ : ∀ n, 0 ≤ γ n) : (modelCov S σ γ).PosDef := by
  rw [modelCov_eq_gram_add_noise S σ hγ, add_comm]
  have hbase : (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix ιL ιL ℂ)).PosDef := by
    convert (Matrix.PosDef.one (n := ιL) (R := ℂ)).smul (sq_pos_of_ne_zero hσ) using 1
  have hgram : ((S * sqrtDiagMatrix γ) * (S * sqrtDiagMatrix γ)ᴴ).PosSemidef := by
    simpa [Matrix.mul_one] using
      (Matrix.PosSemidef.one (n := ιN) (R := ℂ)).mul_mul_conjTranspose_same (S * sqrtDiagMatrix γ)
  exact hbase.add_posSemidef hgram

theorem modelCovLoo_posDef {ιL ιN : Type*} [Finite ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) {σ : ℝ} (hσ : σ ≠ 0)
    {γ : EuclideanSpace ℝ ιN} (n : ιN) (hγ : ∀ k, k ≠ n → 0 ≤ γ k) :
    (modelCovLoo S σ γ n).PosDef := by
  rw [modelCovLoo_eq_modelCov_update_zero]
  refine modelCov_posDef S hσ fun k ↦ ?_
  change 0 ≤ Function.update γ.ofLp n 0 k
  by_cases hk : k = n <;> simp [hk, hγ]

theorem modelCov_det_re_pos {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN] (S : Matrix ιL ιN ℂ) {σ : ℝ} (hσ : σ ≠ 0)
    {γ : EuclideanSpace ℝ ιN} (hγ : ∀ n, 0 ≤ γ n) : 0 < (modelCov S σ γ).det.re :=
  (modelCov_posDef S hσ hγ).det_re_pos

theorem modelCovLoo_det_re_pos {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN] (S : Matrix ιL ιN ℂ) {σ : ℝ} (hσ : σ ≠ 0)
    {γ : EuclideanSpace ℝ ιN} (n : ιN) (hγ : ∀ k, k ≠ n → 0 ≤ γ k) :
    0 < (modelCovLoo S σ γ n).det.re :=
  (modelCovLoo_posDef S hσ n hγ).det_re_pos

/-- Sample covariance matrix $\hat{\boldsymbol{\Sigma}}_{b\mathbf{y}} =
\frac{1}{M} \mathbf{Y}_b \mathbf{Y}_b^H$. -/
noncomputable abbrev sampleCov {ιL ιM : Type*} [Fintype ιM] (Y : Matrix ιL ιM ℂ) :
    Matrix ιL ιL ℂ := Y.sampleCovariance

theorem sampleCov_eq_inv_card_mul {ιL ιM : Type*} [Fintype ιM] (Y : Matrix ιL ιM ℂ) :
    sampleCov Y = (1 / (Fintype.card ιM : ℝ)) • (Y * Yᴴ) := Matrix.sampleCovariance_def Y

theorem sampleCov_posSemidef {ιL ιM : Type*} [Finite ιL] [Fintype ιM] (Y : Matrix ιL ιM ℂ) :
    (sampleCov Y).PosSemidef := Matrix.posSemidef_sampleCovariance Y

/-- Block covariance matrix $\mathrm{diag}(\mathbf{I}_N, \sigma^2 \mathbf{I}_L)$ of the
joint small-scale fading and noise vector $(\mathbf{h}_{bm}, \mathbf{w}_{bm})$. -/
noncomputable def fadingNoiseCov (ιN ιL : Type*) [DecidableEq ιN] [DecidableEq ιL] (σ : ℝ) :
    Matrix (ιN ⊕ ιL) (ιN ⊕ ιL) ℂ :=
  Matrix.fromBlocks (1 : Matrix ιN ιN ℂ) 0 0 (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix ιL ιL ℂ))

theorem fadingNoiseCov_def {ιN ιL : Type*} [DecidableEq ιN] [DecidableEq ιL] (σ : ℝ) :
    fadingNoiseCov ιN ιL σ = Matrix.fromBlocks (1 : Matrix ιN ιN ℂ) 0 0
      (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix ιL ιL ℂ)) := by rfl

theorem fadingNoiseCov_posSemidef {ιN ιL : Type*} [Finite ιN] [Finite ιL]
    [DecidableEq ιN] [DecidableEq ιL] (σ : ℝ) : (fadingNoiseCov ιN ιL σ).PosSemidef := by
  cases nonempty_fintype ιN; cases nonempty_fintype ιL; rw [fadingNoiseCov_def]
  let B : Matrix (ιN ⊕ ιL) (ιN ⊕ ιL) ℂ :=
    Matrix.fromBlocks (1 : Matrix ιN ιN ℂ) 0 0 ((σ : ℂ) • (1 : Matrix ιL ιL ℂ))
  have hfac : Matrix.fromBlocks (1 : Matrix ιN ιN ℂ) 0 0
      (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix ιL ιL ℂ)) = B * Bᴴ := by
    simp only [B, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add,
      Matrix.mul_smul, smul_smul, smul_zero]
    congr 2; push_cast; ring
  rw [hfac]
  simpa [Matrix.mul_one] using
    (Matrix.PosSemidef.one (n := ιN ⊕ ιL) (R := ℂ)).mul_mul_conjTranspose_same B

private theorem elim_one_mul_fadingNoiseCov {ιL ιK : Type*} [Fintype ιL] [Fintype ιK]
    [DecidableEq ιL] [DecidableEq ιK] (M : Matrix ιL ιK ℂ) (σ : ℝ) :
    (Matrix.of fun l j ↦ Sum.elim (M l) ((1 : Matrix ιL ιL ℂ) l) j) * fadingNoiseCov ιK ιL σ *
        (Matrix.of fun l j ↦ Sum.elim (M l) ((1 : Matrix ιL ιL ℂ) l) j)ᴴ =
      M * Mᴴ + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix ιL ιL ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
    fadingNoiseCov_def, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
    Matrix.one_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    smul_eq_mul, ite_mul, zero_mul]
  simp [eq_comm]

/-- Linear observation map sending $(\mathbf{h}_{bm}, \mathbf{w}_{bm})$ to
$\mathbf{S} \boldsymbol{\Gamma}_b^{1/2} \mathbf{h}_{bm} + \mathbf{w}_{bm}$. -/
noncomputable def linearObservationMatrix {ιL ιN : Type*} [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (γ : EuclideanSpace ℝ ιN) : Matrix ιL (ιN ⊕ ιL) ℂ :=
  Matrix.of fun l j ↦ Sum.elim ((S * sqrtDiagMatrix γ) l) ((1 : Matrix ιL ιL ℂ) l) j

theorem linearObservationMatrix_def {ιL ιN : Type*} [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN] (S : Matrix ιL ιN ℂ) (γ : EuclideanSpace ℝ ιN) :
    linearObservationMatrix S γ =
      Matrix.of fun l j ↦ Sum.elim ((S * sqrtDiagMatrix γ) l) ((1 : Matrix ιL ιL ℂ) l) j := by
  rfl

theorem linearObservationMatrix_mulVec_elim {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (γ : EuclideanSpace ℝ ιN) (h : ιN → ℂ) (w : ιL → ℂ) :
    linearObservationMatrix S γ *ᵥ Sum.elim h w = (S * sqrtDiagMatrix γ) *ᵥ h + w := by
  ext l
  simp [linearObservationMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.one_apply]

theorem linearObservationMatrix_mul_cov {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    {S : Matrix ιL ιN ℂ} {σ : ℝ} {γ : EuclideanSpace ℝ ιN} (hγ : ∀ n, 0 ≤ γ n) :
    linearObservationMatrix S γ * fadingNoiseCov ιN ιL σ * (linearObservationMatrix S γ)ᴴ =
      modelCov S σ γ := by
  rw [modelCov_eq_gram_add_noise S σ hγ, linearObservationMatrix_def]
  exact elim_one_mul_fadingNoiseCov (S * sqrtDiagMatrix γ) σ

/-- Each received antenna column $\mathbf{y}_{bm} =
\mathbf{S} \boldsymbol{\Gamma}_b^{1/2} \mathbf{h}_{bm} + \mathbf{w}_{bm}$ follows the proper
complex Gaussian distribution $\mathcal{CN}(\mathbf{0}, \boldsymbol{\Sigma}_b)$. -/
theorem receivedColumn_law {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) {γ : EuclideanSpace ℝ ιN} (hγ : ∀ n, 0 ≤ γ n) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : ιN ⊕ ιL → ℂ)
        (fadingNoiseCov ιN ιL σ)).map
        (fun z ↦ linearObservationMatrix S γ *ᵥ z) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : ιL → ℂ) (modelCov S σ γ) := by
  have hlaw := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (0 : ιN ⊕ ιL → ℂ) (fadingNoiseCov_posSemidef (ιN := ιN) (ιL := ιL) σ)
    (linearObservationMatrix S γ) 0
  simpa [Matrix.mulVec_zero, linearObservationMatrix_mul_cov hγ] using hlaw

/-- Entrywise second moment $\mathbb{E}[y_i \overline{y_j}] = (\boldsymbol{\Sigma}_b)_{ij}$ of
each received antenna column under $\mathcal{CN}(\mathbf{0}, \boldsymbol{\Sigma}_b)$. -/
theorem receivedColumn_cov_entry {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) {γ : EuclideanSpace ℝ ιN} (hγ : ∀ n, 0 ≤ γ n) (i j : ιL) :
    ∫ z, z i * star (z j) ∂
        TauCeti.Probability.properComplexGaussianMeasure (0 : ιL → ℂ) (modelCov S σ γ) =
      modelCov S σ γ i j := by
  have hpsd : (modelCov S σ γ).PosSemidef := by
    rw [← linearObservationMatrix_mul_cov hγ]
    exact (fadingNoiseCov_posSemidef σ).mul_mul_conjTranspose_same (linearObservationMatrix S γ)
  simpa using TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
    (0 : ιL → ℂ) hpsd i j

/-- Covariance-based maximum likelihood local estimator
$f(\boldsymbol{\gamma}_b) = \ln \det(\boldsymbol{\Sigma}_b) +
\mathrm{tr}(\boldsymbol{\Sigma}_b^{-1} \hat{\boldsymbol{\Sigma}}_{b\mathbf{y}})$. -/
noncomputable def mlCost {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (SigmaHat : Matrix ιL ιL ℂ) (γ : EuclideanSpace ℝ ιN) : ℝ :=
  Real.log (modelCov S σ γ).det.re + ((modelCov S σ γ)⁻¹ * SigmaHat).trace.re

theorem mlCost_def {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (SigmaHat : Matrix ιL ιL ℂ) (γ : EuclideanSpace ℝ ιN) :
    mlCost S σ SigmaHat γ =
      Real.log (modelCov S σ γ).det.re + ((modelCov S σ γ)⁻¹ * SigmaHat).trace.re := by rfl

/-- Connection between `mlCost` and `ProbabilityTheory.scatterMObjective` with Gaussian scatter
loss. -/
theorem mlCost_eq_gaussScatterLoss {ιL ιN ιM : Type*} [Fintype ιL] [Fintype ιN] [Fintype ιM]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) {σ : ℝ} (hσ : σ ≠ 0) (Y : Matrix ιL ιM ℂ)
    {γ : EuclideanSpace ℝ ιN} (hγ : ∀ n, 0 ≤ γ n) :
    mlCost S σ (sampleCov Y) γ =
      ProbabilityTheory.scatterMObjective ProbabilityTheory.gaussScatterLoss 1 Y
        (modelCov S σ γ) := by
  rw [mlCost_def,
    ProbabilityTheory.scatterMObjective_gaussScatterLoss (modelCov_posDef S hσ hγ), add_comm]

/-- Likelihood density factor $\det(\pi \boldsymbol{\Sigma}_b)^{-M}
\exp(-\mathrm{tr}(\boldsymbol{\Sigma}_b^{-1} \mathbf{Y}_b \mathbf{Y}_b^H))$ and its exact
negative log relationship with `mlCost`. -/
noncomputable def gaussianLikelihood {ιL ιN ιM : Type*} [Fintype ιL] [Fintype ιN] [Fintype ιM]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (Y : Matrix ιL ιM ℂ) (γ : EuclideanSpace ℝ ιN) : ℝ :=
  ((Real.pi ^ Fintype.card ιL * (modelCov S σ γ).det.re) ^ Fintype.card ιM)⁻¹ *
    Real.exp (-((modelCov S σ γ)⁻¹ * (Y * Yᴴ)).trace.re)

theorem gaussianLikelihood_def {ιL ιN ιM : Type*} [Fintype ιL] [Fintype ιN] [Fintype ιM]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (Y : Matrix ιL ιM ℂ) (γ : EuclideanSpace ℝ ιN) :
    gaussianLikelihood S σ Y γ =
      ((Real.pi ^ Fintype.card ιL * (modelCov S σ γ).det.re) ^ Fintype.card ιM)⁻¹ *
        Real.exp (-((modelCov S σ γ)⁻¹ * (Y * Yᴴ)).trace.re) := by rfl

theorem det_pi_smul_modelCov {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN] (S : Matrix ιL ιN ℂ) (σ : ℝ) (γ : EuclideanSpace ℝ ιN) :
    (((Real.pi : ℂ) • modelCov S σ γ).det).re =
      Real.pi ^ Fintype.card ιL * (modelCov S σ γ).det.re := by
  rw [Matrix.det_smul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem neg_log_gaussianLikelihood_div_eq_mlCost {ιL ιN ιM : Type*}
    [Fintype ιL] [Fintype ιN] [Fintype ιM] [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) {σ : ℝ} (hσ : σ ≠ 0) (Y : Matrix ιL ιM ℂ)
    (hM : 0 < Fintype.card ιM) {γ : EuclideanSpace ℝ ιN} (hγ : ∀ n, 0 ≤ γ n) :
    -(Real.log (gaussianLikelihood S σ Y γ)) / (Fintype.card ιM : ℝ) =
      mlCost S σ (sampleCov Y) γ + (Fintype.card ιL : ℝ) * Real.log Real.pi := by
  have hMne : (Fintype.card ιM : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hdet : 0 < (modelCov S σ γ).det.re := modelCov_det_re_pos S hσ hγ
  have hpi : 0 < Real.pi ^ Fintype.card ιL := pow_pos Real.pi_pos _
  have hpow : 0 < (Real.pi ^ Fintype.card ιL * (modelCov S σ γ).det.re) ^ Fintype.card ιM :=
    pow_pos (mul_pos hpi hdet) _
  rw [gaussianLikelihood_def, Real.log_mul (inv_ne_zero hpow.ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_pow, Real.log_mul hpi.ne' hdet.ne', Real.log_pow, Real.log_exp]
  rw [mlCost_def, sampleCov_eq_inv_card_mul, Matrix.mul_smul, Matrix.trace_smul]
  have hre :
      ((1 / (Fintype.card ιM : ℝ)) • ((modelCov S σ γ)⁻¹ * (Y * Yᴴ)).trace).re =
        (1 / (Fintype.card ιM : ℝ)) * ((modelCov S σ γ)⁻¹ * (Y * Yᴴ)).trace.re := by
    simp [Complex.real_smul]
  rw [hre]; field_simp [hMne]; ring

end CovarianceAndEstimator

section UnsourcedAndCosts

/-- Tree-code subblock message bit partition condition (`Final.tex:300`): for $\mathcal{Z} > 0$
subblocks and subblock bit length $J > 0$, $q_1 = J$, $q_i < J$ for $i > 1$, and
$\sum_{i=1}^{\mathcal{Z}} q_i = \bar{b}$. -/
def IsValidTreeCodePartition (Z J bBar : ℕ) (q : Fin Z → ℕ) : Prop :=
  0 < Z ∧ 0 < J ∧ (∀ i : Fin Z, i.1 = 0 → q i = J) ∧
    (∀ i : Fin Z, i.1 ≠ 0 → q i < J) ∧ (∑ i : Fin Z, q i = bBar)

theorem isValidTreeCodePartition_def (Z J bBar : ℕ) (q : Fin Z → ℕ) :
    IsValidTreeCodePartition Z J bBar q =
      (0 < Z ∧ 0 < J ∧ (∀ i : Fin Z, i.1 = 0 → q i = J) ∧
        (∀ i : Fin Z, i.1 ≠ 0 → q i < J) ∧ (∑ i : Fin Z, q i = bBar)) := by rfl

@[simp]
theorem isValidTreeCodePartition_iff {Z J bBar : ℕ} {q : Fin Z → ℕ} :
    IsValidTreeCodePartition Z J bBar q ↔
      (0 < Z ∧ 0 < J ∧ (∀ i : Fin Z, i.1 = 0 → q i = J) ∧
        (∀ i : Fin Z, i.1 ≠ 0 → q i < J) ∧ (∑ i : Fin Z, q i = bBar)) := Iff.rfl

theorem treeCode_bBar_le {Z J bBar : ℕ} {q : Fin Z → ℕ}
    (hq : IsValidTreeCodePartition Z J bBar q) : bBar ≤ Z * J := by
  rcases hq with ⟨_, _, h0, hlt, hsum⟩; rw [← hsum]
  calc ∑ i : Fin Z, q i
      ≤ ∑ _i : Fin Z, J := Finset.sum_le_sum fun i _ ↦
        if hi : i.1 = 0 then (h0 i hi).le else (hlt i hi).le
    _ = Z * J := by simp

/-- Binary selection matrix $\boldsymbol{\Xi}_{b,i} \in \{0,1\}^{2^J \times N}$ mapping each
active device $k \in \mathcal{K}$ to its transmitted codebook column $e_k(i)$. -/
noncomputable def selectionMatrix {ιC ιN : Type*} [DecidableEq ιC]
    (isActive : ιN → Bool) (e : ιN → ιC) : Matrix ιC ιN ℂ :=
  Matrix.of fun r k ↦ if isActive k ∧ e k = r then 1 else 0

theorem selectionMatrix_def {ιC ιN : Type*} [DecidableEq ιC]
    (isActive : ιN → Bool) (e : ιN → ιC) :
    selectionMatrix isActive e =
      Matrix.of fun r k ↦ if isActive k ∧ e k = r then 1 else 0 := by rfl

@[simp]
theorem selectionMatrix_apply {ιC ιN : Type*} [DecidableEq ιC]
    (isActive : ιN → Bool) (e : ιN → ιC) (r : ιC) (k : ιN) :
    selectionMatrix isActive e r k = if isActive k ∧ e k = r then 1 else 0 := by rfl

/-- Effective codeword state vector
$\gamma_{bi}^r = \sum_{k \in \mathcal{K}} g_{b,k} \xi_{r,k}^{b,i}$ for unsourced inner decoding. -/
noncomputable def unsourcedStateVector {ιC ιN : Type*} [Fintype ιN] [DecidableEq ιC]
    (isActive : ιN → Bool) (e : ιN → ιC) (g : ιN → ℝ) : EuclideanSpace ℝ ιC :=
  WithLp.toLp 2 (fun r ↦ ∑ k : ιN, if isActive k ∧ e k = r then g k else 0)

theorem unsourcedStateVector_def {ιC ιN : Type*} [Fintype ιN] [DecidableEq ιC]
    (isActive : ιN → Bool) (e : ιN → ιC) (g : ιN → ℝ) :
    unsourcedStateVector isActive e g =
      WithLp.toLp 2 (fun r ↦ ∑ k : ιN, if isActive k ∧ e k = r then g k else 0) := by rfl

@[simp]
theorem unsourcedStateVector_apply {ιC ιN : Type*} [Fintype ιN] [DecidableEq ιC]
    (isActive : ιN → Bool) (e : ιN → ιC) (g : ιN → ℝ) (r : ιC) :
    unsourcedStateVector isActive e g r =
      ∑ k : ιN, if isActive k ∧ e k = r then g k else 0 := by rfl

theorem unsourcedStateVector_nonneg {ιC ιN : Type*} [Fintype ιN] [DecidableEq ιC]
    {isActive : ιN → Bool} {e : ιN → ιC} {g : ιN → ℝ} (hg : ∀ k, 0 ≤ g k) (r : ιC) :
    0 ≤ unsourcedStateVector isActive e g r := by
  rw [unsourcedStateVector_apply]
  exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hg k; exact le_rfl]

/-- Algebraic equivalence between the active-device unsourced signal sum and the matrix product
$\mathbf{S} \boldsymbol{\Xi}_{b,i} \mathbf{G}_b^{1/2} \mathbf{H}_b + \mathbf{W}_{b,i}$. -/
theorem unsourcedSignal_eq_matrixProd {ιC ιN ιL ιM : Type*} [Fintype ιC] [Fintype ιN]
    [DecidableEq ιC] [DecidableEq ιN]
    (isActive : ιN → Bool) (e : ιN → ιC) (S : Matrix ιL ιC ℂ) (g : ιN → ℝ)
    (H : Matrix ιN ιM ℂ) (W : Matrix ιL ιM ℂ) :
    (∑ k : ιN, if isActive k then
        (Real.sqrt (g k) : ℂ) • Matrix.vecMulVec (fun l ↦ S l (e k)) (fun m ↦ H k m)
      else 0) + W =
      S * selectionMatrix isActive e * Matrix.diagonal (fun k ↦ (Real.sqrt (g k) : ℂ)) * H +
        W := by
  ext l m
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.mul_assoc (S * selectionMatrix isActive e), Matrix.mul_apply]
  refine congrArg (· + W l m) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Matrix.diagonal_mul, Matrix.mul_apply]
  by_cases hk : isActive k <;> simp [hk, Matrix.vecMulVec_apply, mul_left_comm]

/-- Reduction of the unsourced inner-code covariance $\mathbf{S} \boldsymbol{\Xi}_{b,i}
\mathbf{G}_b \boldsymbol{\Xi}_{b,i}^H \mathbf{S}^H + \sigma^2 \mathbf{I}$ to the sourced
covariance form `modelCov S σ (unsourcedStateVector isActive e g)`. -/
theorem unsourcedCov_eq_modelCov {ιC ιN ιL : Type*} [Fintype ιC] [Fintype ιN]
    [DecidableEq ιC] [DecidableEq ιN] [DecidableEq ιL]
    (isActive : ιN → Bool) (e : ιN → ιC) (S : Matrix ιL ιC ℂ) (σ : ℝ) (g : ιN → ℝ) :
    S * (selectionMatrix isActive e * Matrix.diagonal (fun k ↦ (g k : ℂ)) *
        (selectionMatrix isActive e)ᴴ) * Sᴴ +
        ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix ιL ιL ℂ) =
      modelCov S σ (unsourcedStateVector isActive e g) := by
  rw [modelCov_def]
  refine congrArg (· + ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix ιL ιL ℂ)) (congrArg (S * · * Sᴴ) ?_)
  ext r₁ r₂; rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, selectionMatrix_apply,
    Matrix.diagonal_apply, unsourcedStateVector_apply]
  by_cases hr : r₁ = r₂
  · subst hr; simp only [↓reduceIte, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases h : isActive k = true ∧ e k = r₁ <;> simp [h]
  · simp only [hr, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases h : isActive k = true ∧ e k = r₁ <;> simp [h, hr]

/-- Each received antenna column of $\mathbf{Y}_{b,i} =
\mathbf{S} \boldsymbol{\Xi}_{b,i} \mathbf{G}_b^{1/2} \mathbf{H}_b + \mathbf{W}_{b,i}$ follows
$\mathcal{CN}(\mathbf{0}, \mathbf{S} \boldsymbol{\Gamma}_{b,i} \mathbf{S}^H + \sigma^2 \mathbf{I})$
(`Final.tex:309-312`). -/
theorem unsourcedColumn_law {ιC ιN ιL : Type*} [Fintype ιC] [Fintype ιN] [Fintype ιL]
    [DecidableEq ιC] [DecidableEq ιN] [DecidableEq ιL]
    (isActive : ιN → Bool) (e : ιN → ιC) (S : Matrix ιL ιC ℂ) (σ : ℝ)
    {g : ιN → ℝ} (hg : ∀ k, 0 ≤ g k) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : ιN ⊕ ιL → ℂ)
        (fadingNoiseCov ιN ιL σ)).map
        (fun z ↦
          (S * selectionMatrix isActive e *
              Matrix.diagonal (fun k ↦ (Real.sqrt (g k) : ℂ))) *ᵥ (z ∘ Sum.inl) +
            (z ∘ Sum.inr)) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : ιL → ℂ)
        (modelCov S σ (unsourcedStateVector isActive e g)) := by
  let M : Matrix ιL ιN ℂ :=
    S * selectionMatrix isActive e * Matrix.diagonal (fun k ↦ (Real.sqrt (g k) : ℂ))
  let A : Matrix ιL (ιN ⊕ ιL) ℂ :=
    Matrix.of fun l j ↦ Sum.elim (M l) ((1 : Matrix ιL ιL ℂ) l) j
  have hmap : (fun z : ιN ⊕ ιL → ℂ ↦ M *ᵥ (z ∘ Sum.inl) + (z ∘ Sum.inr)) = (fun z ↦ A *ᵥ z) := by
    ext z l; simp [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  have hD :
      Matrix.diagonal (fun k ↦ (Real.sqrt (g k) : ℂ)) *
          (Matrix.diagonal (fun k ↦ (Real.sqrt (g k) : ℂ)))ᴴ =
        Matrix.diagonal (fun k ↦ (g k : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; ext k
    simpa [Complex.star_def] using congrArg (fun r : ℝ ↦ (r : ℂ)) (Real.mul_self_sqrt (hg k))
  have hcov :
      A * fadingNoiseCov ιN ιL σ * Aᴴ = modelCov S σ (unsourcedStateVector isActive e g) := by
    rw [elim_one_mul_fadingNoiseCov M σ, ← unsourcedCov_eq_modelCov isActive e S σ g, ← hD]
    simp only [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hlaw := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (0 : ιN ⊕ ιL → ℂ) (fadingNoiseCov_posSemidef (ιN := ιN) (ιL := ιL) σ) A 0
  rw [hmap]; simpa [Matrix.mulVec_zero, hcov] using hlaw

/-- Hard thresholding decision rule for sourced activity detection (`χ_n = 1` iff
`γhat_{bn} > ι_b = ω_b σ^2`). -/
noncomputable def sourcedActivityDecision (ω σ γhat : ℝ) : Bool := decide (ω * σ ^ 2 < γhat)

theorem sourcedActivityDecision_def (ω σ γhat : ℝ) :
    sourcedActivityDecision ω σ γhat = decide (ω * σ ^ 2 < γhat) := by rfl

@[simp]
theorem sourcedActivityDecision_eq_true_iff (ω σ γhat : ℝ) :
    sourcedActivityDecision ω σ γhat = true ↔ ω * σ ^ 2 < γhat := by
  rw [sourcedActivityDecision_def, decide_eq_true_iff]

/-- Active-column list $\mathcal{C}_{b,i} = \{r : \hat{\gamma}_{br}^i \ge \nu_{b,i} \sigma^2\}$
for the cooperative unsourced outer decoder. -/
noncomputable def unsourcedActiveList {ιC : Type*} [Fintype ιC] (ν σ : ℝ)
    (γhat : EuclideanSpace ℝ ιC) : Finset ιC :=
  @Finset.filter ιC (fun r ↦ ν * σ ^ 2 ≤ γhat r) (Classical.decPred _) Finset.univ

theorem unsourcedActiveList_def {ιC : Type*} [Fintype ιC] (ν σ : ℝ) (γhat : EuclideanSpace ℝ ιC) :
    unsourcedActiveList ν σ γhat =
      @Finset.filter ιC (fun r ↦ ν * σ ^ 2 ≤ γhat r) (Classical.decPred _) Finset.univ := by rfl

@[simp]
theorem mem_unsourcedActiveList_iff {ιC : Type*} [Fintype ιC] (ν σ : ℝ)
    (γhat : EuclideanSpace ℝ ιC) (r : ιC) :
    r ∈ unsourcedActiveList ν σ γhat ↔ ν * σ ^ 2 ≤ γhat r := by simp [unsourcedActiveList_def]

/-- Outer-decoded message list $\mathcal{L}_b$ (`Final.tex:326-327`), obtained by filtering
$\prod_{i=1}^{\mathcal{Z}} \mathcal{C}_{b,i}$ by the tree-code parity check. -/
noncomputable def unsourcedOuterDecodedList {ιC : Type*} [Fintype ιC]
    (Z : ℕ) (ν : Fin Z → ℝ) (σ : ℝ) (γhat : Fin Z → EuclideanSpace ℝ ιC)
    (parityCheck : (Fin Z → ιC) → Bool) : Finset (Fin Z → ιC) :=
  (Fintype.piFinset fun i ↦ unsourcedActiveList (ν i) σ (γhat i)).filter
    (fun msg ↦ parityCheck msg = true)

theorem unsourcedOuterDecodedList_def {ιC : Type*} [Fintype ιC]
    (Z : ℕ) (ν : Fin Z → ℝ) (σ : ℝ) (γhat : Fin Z → EuclideanSpace ℝ ιC)
    (parityCheck : (Fin Z → ιC) → Bool) :
    unsourcedOuterDecodedList Z ν σ γhat parityCheck =
      (Fintype.piFinset fun i ↦ unsourcedActiveList (ν i) σ (γhat i)).filter
        (fun msg ↦ parityCheck msg = true) := by rfl

@[simp]
theorem mem_unsourcedOuterDecodedList_iff {ιC : Type*} [Fintype ιC]
    (Z : ℕ) (ν : Fin Z → ℝ) (σ : ℝ) (γhat : Fin Z → EuclideanSpace ℝ ιC)
    (parityCheck : (Fin Z → ιC) → Bool) (msg : Fin Z → ιC) :
    msg ∈ unsourcedOuterDecodedList Z ν σ γhat parityCheck ↔
      (∀ i : Fin Z, ν i * σ ^ 2 ≤ γhat i (msg i)) ∧ parityCheck msg = true := by
  simp [unsourcedOuterDecodedList_def]

theorem unsourcedOuterDecodedList_subset_piFinset {ιC : Type*} [Fintype ιC]
    (Z : ℕ) (ν : Fin Z → ℝ) (σ : ℝ) (γhat : Fin Z → EuclideanSpace ℝ ιC)
    (parityCheck : (Fin Z → ιC) → Bool) :
    unsourcedOuterDecodedList Z ν σ γhat parityCheck ⊆
      Fintype.piFinset fun i ↦ unsourcedActiveList (ν i) σ (γhat i) := by
  rw [unsourcedOuterDecodedList_def]; exact Finset.filter_subset _ _

/-- Per-AP computational complexity factor $T L^2 + L^2 M$ of CAD (Table I, `Final.tex:360`). -/
def cadTimeComplexity (T L M : ℕ) : ℕ := T * L ^ 2 + L ^ 2 * M

theorem cadTimeComplexity_def (T L M : ℕ) :
    cadTimeComplexity T L M = T * L ^ 2 + L ^ 2 * M := by rfl

/-- Per-AP computational complexity factor $T(MNL + LM^2 + NM^3)$ of AMP (`Final.tex:362`). -/
def ampTimeComplexity (T L M N : ℕ) : ℕ := T * (M * N * L + L * M ^ 2 + N * M ^ 3)

theorem ampTimeComplexity_def (T L M N : ℕ) :
    ampTimeComplexity T L M N = T * (M * N * L + L * M ^ 2 + N * M ^ 3) := by rfl

/-- Per-AP computational complexity factor $T(MN\log_2 N + NM^3)$ of OAMP-MMV
(`Final.tex:363`). -/
def oampMmvTimeComplexity (T M N log2N : ℕ) : ℕ := T * (M * N * log2N + N * M ^ 3)

theorem oampMmvTimeComplexity_def (T M N log2N : ℕ) :
    oampMmvTimeComplexity T M N log2N = T * (M * N * log2N + N * M ^ 3) := by rfl

/-- Per-iteration communication cost $N \sum_{b=1}^B |\mathcal{N}_b^-|_c$ for cooperative
sourced random access. -/
def sourcedCommCost {ιB : Type*} [Fintype ιB] (N : ℕ) (neighborsExcl : ιB → Finset ιB) : ℕ :=
  N * ∑ b : ιB, (neighborsExcl b).card

theorem sourcedCommCost_def {ιB : Type*} [Fintype ιB] (N : ℕ) (neighborsExcl : ιB → Finset ιB) :
    sourcedCommCost N neighborsExcl = N * ∑ b : ιB, (neighborsExcl b).card := by rfl

/-- Per-iteration communication cost $2^J \sum_{b=1}^B |\mathcal{N}_b^-|_c$ for cooperative
unsourced random access (independent of $M$ and $N$). -/
def unsourcedCommCost {ιB : Type*} [Fintype ιB] (J : ℕ) (neighborsExcl : ιB → Finset ιB) : ℕ :=
  2 ^ J * ∑ b : ιB, (neighborsExcl b).card

theorem unsourcedCommCost_def {ιB : Type*} [Fintype ιB] (J : ℕ) (neighborsExcl : ιB → Finset ιB) :
    unsourcedCommCost J neighborsExcl = 2 ^ J * ∑ b : ιB, (neighborsExcl b).card := by rfl

theorem unsourcedCommCost_lt_sourcedCommCost {ιB : Type*} [Fintype ιB]
    (neighborsExcl : ιB → Finset ιB) {J N : ℕ} (hJN : 2 ^ J < N)
    (hne : ∃ b, (neighborsExcl b).Nonempty) :
    unsourcedCommCost J neighborsExcl < sourcedCommCost N neighborsExcl := by
  rw [unsourcedCommCost_def, sourcedCommCost_def]
  rcases hne with ⟨b, hb⟩
  exact Nat.mul_lt_mul_of_pos_right hJN <| lt_of_lt_of_le hb.card_pos
    (Finset.single_le_sum (f := fun b' : ιB ↦ (neighborsExcl b').card)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b))

/-- Unsourced missed-detection fraction
$|\{m_{b,k} : k \in \mathcal{K}\} \setminus \mathcal{L}_b|_c / |\mathcal{K}|_c$ at AP $b$,
guarded on a nonempty transmitted message set. -/
noncomputable def unsourcedMissedDetectionRate {Msg : Type*} [DecidableEq Msg]
    (sent L_b : Finset Msg) : ℝ := ((sent \ L_b).card : ℝ) / (sent.card : ℝ)

theorem unsourcedMissedDetectionRate_def {Msg : Type*} [DecidableEq Msg] (sent L_b : Finset Msg) :
    unsourcedMissedDetectionRate sent L_b = ((sent \ L_b).card : ℝ) / (sent.card : ℝ) := by rfl

theorem unsourcedMissedDetectionRate_nonneg {Msg : Type*} [DecidableEq Msg]
    (sent L_b : Finset Msg) : 0 ≤ unsourcedMissedDetectionRate sent L_b := by
  rw [unsourcedMissedDetectionRate_def]; positivity

theorem unsourcedMissedDetectionRate_le_one {Msg : Type*} [DecidableEq Msg]
    {sent : Finset Msg} (hsent : sent.Nonempty) (L_b : Finset Msg) :
    unsourcedMissedDetectionRate sent L_b ≤ 1 := by
  rw [unsourcedMissedDetectionRate_def, div_le_one (Nat.cast_pos.mpr hsent.card_pos)]
  exact Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)

/-- Unsourced false-alarm fraction
$|\mathcal{L}_b \setminus \{m_{b,k} : k \in \mathcal{K}\}|_c / |\mathcal{L}_b|_c$ at AP $b$,
guarded on a nonempty decoded message list. -/
noncomputable def unsourcedFalseAlarmRate {Msg : Type*} [DecidableEq Msg]
    (L_b sent : Finset Msg) : ℝ := ((L_b \ sent).card : ℝ) / (L_b.card : ℝ)

theorem unsourcedFalseAlarmRate_def {Msg : Type*} [DecidableEq Msg] (L_b sent : Finset Msg) :
    unsourcedFalseAlarmRate L_b sent = ((L_b \ sent).card : ℝ) / (L_b.card : ℝ) := by rfl

theorem unsourcedFalseAlarmRate_nonneg {Msg : Type*} [DecidableEq Msg]
    (L_b sent : Finset Msg) : 0 ≤ unsourcedFalseAlarmRate L_b sent := by
  rw [unsourcedFalseAlarmRate_def]; positivity

theorem unsourcedFalseAlarmRate_le_one {Msg : Type*} [DecidableEq Msg]
    {L_b : Finset Msg} (hL : L_b.Nonempty) (sent : Finset Msg) :
    unsourcedFalseAlarmRate L_b sent ≤ 1 := by
  rw [unsourcedFalseAlarmRate_def, div_le_one (Nat.cast_pos.mpr hL.card_pos)]
  exact Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)

/-- Network-wide unsourced detection error probability
$P_e = \frac{1}{B} \sum_{b=1}^B (P_b^{\mathrm{MD}} + P_b^{\mathrm{FA}})$ (`Final.tex:589`). -/
noncomputable def unsourcedErrorProb {ιB Msg : Type*} [Fintype ιB] [DecidableEq Msg]
    (sent : Finset Msg) (L : ιB → Finset Msg) : ℝ :=
  (∑ b : ιB, (unsourcedMissedDetectionRate sent (L b) + unsourcedFalseAlarmRate (L b) sent)) /
    (Fintype.card ιB : ℝ)

theorem unsourcedErrorProb_def {ιB Msg : Type*} [Fintype ιB] [DecidableEq Msg]
    (sent : Finset Msg) (L : ιB → Finset Msg) :
    unsourcedErrorProb sent L =
      (∑ b : ιB, (unsourcedMissedDetectionRate sent (L b) + unsourcedFalseAlarmRate (L b) sent)) /
        (Fintype.card ιB : ℝ) := by rfl

theorem unsourcedErrorProb_nonneg {ιB Msg : Type*} [Fintype ιB] [DecidableEq Msg]
    (sent : Finset Msg) (L : ιB → Finset Msg) : 0 ≤ unsourcedErrorProb sent L := by
  rw [unsourcedErrorProb_def]
  exact div_nonneg
    (Finset.sum_nonneg fun b _ ↦
      add_nonneg (unsourcedMissedDetectionRate_nonneg _ _) (unsourcedFalseAlarmRate_nonneg _ _))
    (Nat.cast_nonneg _)

theorem unsourcedErrorProb_le_two {ιB Msg : Type*} [Fintype ιB] [DecidableEq Msg]
    {sent : Finset Msg} (hsent : sent.Nonempty) {L : ιB → Finset Msg}
    (hL : ∀ b, (L b).Nonempty) (hB : 0 < Fintype.card ιB) :
    unsourcedErrorProb sent L ≤ 2 := by
  rw [unsourcedErrorProb_def, div_le_iff₀ (Nat.cast_pos.mpr hB)]
  calc ∑ b : ιB, (unsourcedMissedDetectionRate sent (L b) + unsourcedFalseAlarmRate (L b) sent)
      ≤ ∑ _b : ιB, ((1 : ℝ) + 1) := Finset.sum_le_sum fun b _ ↦ add_le_add
        (unsourcedMissedDetectionRate_le_one hsent (L b))
          (unsourcedFalseAlarmRate_le_one (hL b) sent)
    _ = 2 * (Fintype.card ιB : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring

end UnsourcedAndCosts

end Papers.arxiv_2011_10197

end
