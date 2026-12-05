module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Tong, Kei Kobayashi,
   "Entropy-regularized optimal transport on multivariate normal and q-normal distributions",
   arXiv:2012.10623, https://arxiv.org/abs/2012.10623. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10623.KantorovichEstimator
import PaperLib.InformationTheory.Entropy.Differential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Wasserstein Barycenters, SPD Manifold Gradient Descent, and Newton--Schulz Convergence

This module establishes the symmetry and singleton-reduction properties of the Shannon-entropic
Wasserstein barycenter objective, verifies the Riemannian metric axioms, induced gradient identity,
positive-definiteness preservation, and first-order retraction consistency on the symmetric positive
definite manifold, and proves global quadratic-residual contraction and convergence to `CFC.sqrt A`
for the scaled Newton--Schulz matrix square-root iteration.

## Main declarations

- `entropicOTCost_sqDistCost_comm`, `shannonBarycenterCost_unique`,
  `shannonBarycenterCost_unique_kantorovichEstimator_le`,
  `shannonBarycenterCost_unique_eq_kantorovichEstimator_iff`: symmetry of Shannon-entropic squared
  Euclidean optimal transport and `m = 1` reduction of the entropic barycenter problem to
  `kantorovichEstimator`.
- `spdInnerProduct_comm`, `spdInnerProduct_self_nonneg`,
  `spdInnerProduct_self_pos_of_ne_zero`, `spdInnerProduct_conj`, `isSymm_matrixSymGrad`,
  `isSymm_spdGrad`, `spdInnerProduct_spdGrad_eq_fderiv`, `spdRetraction_eq_sqrt_exp_sqrt`,
  `isSymm_spdRetraction`, `posDef_spdRetraction`, `posDef_spdGradUpdate`, `spdRetraction_zero`,
  `hasDerivAt_spdRetraction`: affine-invariant metric properties, Riemannian gradient
  representation, symmetric exponential retraction stability, and first-order consistency on
  positive definite matrices.
- `newtonSchulzErr`, `commute_newtonSchulzIter`, `newtonSchulzIter_fst_sq_eq`,
  `newtonSchulzErr_succ`, `norm_newtonSchulzErr_zero_lt_one`, `norm_newtonSchulzErr_le`,
  `tendsto_newtonSchulzApprox_sqrt`: algebraic invariants, cubic residual recurrence, quadratic
  contraction, and convergence of `newtonSchulzApprox A eps k` to `CFC.sqrt A`.

## Source correspondence

- `paper_eng.tex`, Section 6.2 (L886--905, Definition and `\label{eq:barycenter}`):
  `entropicOTCost_sqDistCost_comm`, `shannonBarycenterCost_unique`,
  `shannonBarycenterCost_unique_kantorovichEstimator_le`,
  `shannonBarycenterCost_unique_eq_kantorovichEstimator_iff`.
- `paper_eng.tex`, Section 6.3 (L937--981, eq. `\label{inner}` and Algorithm `\label{alg:grad}`):
  `spdInnerProduct_comm`, `spdInnerProduct_self_nonneg`,
  `spdInnerProduct_self_pos_of_ne_zero`, `spdInnerProduct_conj`, `isSymm_matrixSymGrad`,
  `isSymm_spdGrad`, `spdInnerProduct_spdGrad_eq_fderiv`, `spdRetraction_eq_sqrt_exp_sqrt`,
  `isSymm_spdRetraction`, `posDef_spdRetraction`, `posDef_spdGradUpdate`, `spdRetraction_zero`,
  `hasDerivAt_spdRetraction`.
- `paper_eng.tex`, Section 6.4 (L963--997, Algorithm `\label{alg:newton}`):
  `newtonSchulzErr`, `commute_newtonSchulzIter`, `newtonSchulzIter_fst_sq_eq`,
  `newtonSchulzErr_succ`, `norm_newtonSchulzErr_zero_lt_one`, `norm_newtonSchulzErr_le`,
  `tendsto_newtonSchulzApprox_sqrt`.
-/

public section

noncomputable section

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix.Norms.L2Operator MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2012_10623

/-! ### 1. Symmetry and Singleton Reduction of the Entropic Barycenter Objective -/

section BarycenterSymmetry

private lemma boltzmannEntropy_map_swap {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {m μ : Measure (X × Y)}
    [SigmaFinite m] [SigmaFinite μ] :
    TauCeti.boltzmannEntropy (m.map Prod.swap) (μ.map Prod.swap) =
      TauCeti.boltzmannEntropy m μ := by
  let e : X × Y ≃ᵐ Y × X := MeasurableEquiv.prodComm
  have he : (Prod.swap : X × Y → Y × X) = ⇑e := rfl
  have hf : MeasurableEmbedding (e : X × Y → Y × X) := e.measurableEmbedding
  have := hf.sigmaFinite_map (μ := m); have := hf.sigmaFinite_map (μ := μ)
  rw [he]
  by_cases hac : μ ≪ m
  · rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous (hf.absolutelyContinuous_map hac),
      TauCeti.boltzmannEntropy_of_absolutelyContinuous hac,
      TauCeti.potentialEnergy_map (by fun_prop) hf.measurable.aemeasurable]
    exact TauCeti.potentialEnergy_congr_ae ((hf.rnDeriv_map μ m).mono fun x hx ↦ by simp [hx])
  · have hac' : ¬ μ.map e ≪ m.map e := fun h ↦ hac <|
      Measure.AbsolutelyContinuous.mk fun s hs hms ↦ by
        have h1 : (m.map e) (e '' s) = 0 := by
          rw [hf.map_apply]; simpa [Set.preimage_image_eq s hf.injective] using hms
        have h2 := h h1; rwa [hf.map_apply, Set.preimage_image_eq s hf.injective] at h2
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac,
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac']

private lemma relDiffEntropy_prod_swap {X : Type*} [MeasurableSpace X]
    {m : Measure X} [SigmaFinite m] {γ : Measure (X × X)} [SigmaFinite γ] :
    relDiffEntropy (m.prod m) (γ.map Prod.swap) = relDiffEntropy (m.prod m) γ := by
  have hmp : (m.prod m).map Prod.swap = m.prod m := Measure.measurePreserving_swap.map_eq
  rw [relDiffEntropy_def, relDiffEntropy_def]
  conv_lhs => rw [← hmp, boltzmannEntropy_map_swap]

private lemma entropicOTPlanObj_sqDistCost_swap {ι : Type*} [Fintype ι] (lam : ℝ)
    (γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) [SigmaFinite γ] :
    entropicOTPlanObj (volume.prod volume) sqDistCost lam (γ.map Prod.swap) =
      entropicOTPlanObj (volume.prod volume) sqDistCost lam γ := by
  have hcost : ∫⁻ z, sqDistCost z ∂γ.map Prod.swap = ∫⁻ z, sqDistCost z ∂γ := by
    rw [lintegral_map measurable_sqDistCost measurable_swap]
    exact lintegral_congr fun z ↦ sqDistCost_swap z
  by_cases hc : ∫⁻ z, sqDistCost z ∂γ = ⊤
  · rw [entropicOTPlanObj_def, entropicOTPlanObj_def, hcost]; simp [hc]
  · have hc' : ∫⁻ z, sqDistCost z ∂γ.map Prod.swap ≠ ⊤ := hcost ▸ hc
    rw [entropicOTPlanObj_of_ne_top _ _ _ hc', entropicOTPlanObj_of_ne_top _ _ _ hc, hcost,
      relDiffEntropy_prod_swap]

/-- Symmetry of the squared-Euclidean Shannon-entropic optimal transport cost:
`C_λ(P, Q) = C_λ(Q, P)`. -/
theorem entropicOTCost_sqDistCost_comm {ι : Type*} [Fintype ι] (lam : ℝ)
    (P Q : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    entropicOTCost (volume.prod volume) sqDistCost lam P Q =
      entropicOTCost (volume.prod volume) sqDistCost lam Q P := by
  refine le_antisymm ?_ ?_
  · refine le_entropicOTCost _ _ _ fun γ hγ ↦ ?_
    have _ : IsFiniteMeasure γ := hγ.isFiniteMeasure_of_right
    exact (entropicOTCost_le _ _ _ hγ.swap).trans_eq (entropicOTPlanObj_sqDistCost_swap lam γ)
  · refine le_entropicOTCost _ _ _ fun γ hγ ↦ ?_
    have _ : IsFiniteMeasure γ := hγ.isFiniteMeasure_of_right
    exact (entropicOTCost_le _ _ _ hγ.swap).trans_eq (entropicOTPlanObj_sqDistCost_swap lam γ)

/-- Singleton (`m = 1`) reduction of the Shannon-entropic Wasserstein barycenter objective:
`∑ i : J, C_λ(P, P₀) = C_λ(P₀, P)` when `Unique J`. -/
theorem shannonBarycenterCost_unique {ι : Type*} [Fintype ι] {J : Type*} [Fintype J] [Unique J]
    (lam : ℝ) (P₀ P : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure P₀] [IsFiniteMeasure P] :
    shannonBarycenterCost lam (fun _ : J ↦ P₀) P =
      entropicOTCost (volume.prod volume) sqDistCost lam P₀ P := by
  rw [shannonBarycenterCost_def, Fintype.sum_unique, entropicOTCost_sqDistCost_comm]

/-- Global minimization of the singleton Shannon-entropic Wasserstein barycenter objective by the
Kantorovich estimator `kantorovichEstimator P₀ lam`. -/
theorem shannonBarycenterCost_unique_kantorovichEstimator_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Type*} [Fintype J] [Unique J] {P₀ Q : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P₀] [IsFiniteMeasure Q] (hP₀2 : MemLp id 2 P₀)
    (hQ2 : MemLp id 2 Q) {lam : ℝ} (hlam : 0 < lam) :
    shannonBarycenterCost lam (fun _ : J ↦ P₀) (kantorovichEstimator P₀ lam) ≤
      shannonBarycenterCost lam (fun _ : J ↦ P₀) Q := by
  have _ := (kantorovichEstimator_properties hP₀2 hlam).1
  rw [shannonBarycenterCost_unique, shannonBarycenterCost_unique]
  exact entropicOTCost_kantorovichEstimator_le hP₀2 hQ2 hlam

/-- Strict uniqueness of the minimizer `kantorovichEstimator P₀ lam` for the singleton
Shannon-entropic Wasserstein barycenter objective when `P₀` has finite differential entropy. -/
theorem shannonBarycenterCost_unique_eq_kantorovichEstimator_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] {J : Type*} [Fintype J] [Unique J] {P₀ Q : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q] (hP₀2 : MemLp id 2 P₀)
    {lam : ℝ} (hlam : 0 < lam)
    (hH : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P₀ ≠ ⊥) :
    shannonBarycenterCost lam (fun _ : J ↦ P₀) Q =
        shannonBarycenterCost lam (fun _ : J ↦ P₀) (kantorovichEstimator P₀ lam) ↔
      Q = kantorovichEstimator P₀ lam := by
  have _ := (kantorovichEstimator_properties hP₀2 hlam).1
  rw [shannonBarycenterCost_unique, shannonBarycenterCost_unique]
  exact entropicOTCost_eq_kantorovichEstimator_iff hP₀2 hlam hH

/-- When `P = N(μ, Γᵀ diag(d) Γ)` is a multivariate normal distribution diagonalized by an
orthogonal matrix `Γ`, its entropy-regularized Kantorovich estimator `kantorovichEstimator P lam`
is simultaneously diagonalizable by `Γ` with eigenvalues `d i + lam / 2`. -/
theorem kantorovichEstimator_multivariateGaussian_diagonal {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {Γ : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ) {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i)
    {lam : ℝ} (hlam : 0 < lam) :
    kantorovichEstimator
        (multivariateGaussian μ (Γᵀ * Matrix.diagonal d * Γ)) lam =
      multivariateGaussian μ (Γᵀ * Matrix.diagonal (fun i ↦ d i + lam / 2) * Γ) := by
  have hΓΓ : Γᵀ * Γ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hΓ
  have hpsd : (Γᵀ * Matrix.diagonal d * Γ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.diagonal hd).conjTranspose_mul_mul_same Γ
  rw [kantorovichEstimator_multivariateGaussian μ hpsd hlam]
  congr 1
  calc Γᵀ * Matrix.diagonal d * Γ + (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
      = Γᵀ * Matrix.diagonal d * Γ + Γᵀ * Matrix.diagonal (fun _ ↦ lam / 2) * Γ := by
          congr 1
          calc (lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
              = (lam / 2) • (Γᵀ * Γ) := by rw [hΓΓ]
            _ = Γᵀ * ((lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) * Γ := by
                rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.one_mul]
            _ = Γᵀ * Matrix.diagonal (fun _ ↦ lam / 2) * Γ := by
                congr 1; congr 1
                ext i j; by_cases hij : i = j <;> simp [hij]
    _ = Γᵀ * Matrix.diagonal (fun i ↦ d i + lam / 2) * Γ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_add, ← Matrix.add_mul, Matrix.diagonal_add]

end BarycenterSymmetry

/-! ### 2. Affine-Invariant SPD Metric, Gradient, and Retraction -/

section SPDManifold

private lemma trace_eq_sum_diag {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    A.trace = ∑ i, A i i := rfl

/-- Symmetry of the affine-invariant Riemannian inner product `g_X(Y, Z) = tr(Y X⁻¹ Z X⁻¹)`. -/
theorem spdInnerProduct_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y Z : Matrix ι ι ℝ) : spdInnerProduct X Y Z = spdInnerProduct X Z Y := by
  rw [spdInnerProduct_def, spdInnerProduct_def]
  calc (Y * X⁻¹ * Z * X⁻¹).trace
      = ((Y * X⁻¹) * (Z * X⁻¹)).trace := by simp only [mul_assoc]
    _ = ((Z * X⁻¹) * (Y * X⁻¹)).trace := Matrix.trace_mul_comm _ _
    _ = (Z * X⁻¹ * Y * X⁻¹).trace := by simp only [mul_assoc]

/-- Nonnegativity of `spdInnerProduct X Y Y` for `X.PosDef` and symmetric tangent matrix `Y`. -/
theorem spdInnerProduct_self_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.IsSymm) : 0 ≤ spdInnerProduct X Y Y := by
  let S := CFC.sqrt X⁻¹
  let W := S * Y * S
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X⁻¹)
  have hS_symm : S.IsSymm := Matrix.IsHermitian.isSymm hS_psd.isHermitian
  have hW_symm : W.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hS_symm.eq, hY.eq, ← mul_assoc]
  have htr : spdInnerProduct X Y Y = (Wᴴ * W).trace := by
    rw [spdInnerProduct_def, ← hX.inv.posSemidef.trace_sqrt_mul_mul_sqrt_mul_self Y,
      Matrix.conjTranspose_eq_transpose_of_trivial, hW_symm.eq]
  rw [htr]; exact (Matrix.posSemidef_conjTranspose_mul_self W).trace_nonneg

/-- Strict positivity of `spdInnerProduct X Y Y` for `X.PosDef` and nonzero symmetric `Y`. -/
theorem spdInnerProduct_self_pos_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.IsSymm) (hY0 : Y ≠ 0) :
    0 < spdInnerProduct X Y Y := by
  refine lt_of_le_of_ne (spdInnerProduct_self_nonneg hX hY) (fun h0 ↦ hY0 ?_)
  let S := CFC.sqrt X⁻¹
  let W := S * Y * S
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X⁻¹)
  have hS_symm : S.IsSymm := Matrix.IsHermitian.isSymm hS_psd.isHermitian
  have hW_symm : W.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hS_symm.eq, hY.eq, ← mul_assoc]
  have htr : (Wᴴ * W).trace = 0 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hW_symm.eq,
      show (W * W).trace = (Y * X⁻¹ * Y * X⁻¹).trace from
        hX.inv.posSemidef.trace_sqrt_mul_mul_sqrt_mul_self Y,
      ← spdInnerProduct_def]
    exact h0.symm
  have hW0 : W = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr
  have hS_unit : IsUnit S := (Matrix.isStrictlyPositive_iff_posDef.mpr hX.inv).isUnit_cfcSqrt
  exact hS_unit.mul_left_cancel (hS_unit.mul_right_cancel (by simpa [W] using hW0))

/-- Congruence invariance of the affine-invariant metric:
`g_{G X Gᵀ}(G Y Gᵀ, G Z Gᵀ) = g_X(Y, Z)` whenever `G` is invertible. -/
theorem spdInnerProduct_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G X Y Z : Matrix ι ι ℝ} (hG : IsUnit G) :
    spdInnerProduct (G * X * Gᵀ) (G * Y * Gᵀ) (G * Z * Gᵀ) = spdInnerProduct X Y Z := by
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hGtdet : IsUnit Gᵀ.det := by simpa [Matrix.det_transpose] using hGdet
  have hGXG_inv : (G * X * Gᵀ)⁻¹ = (Gᵀ)⁻¹ * X⁻¹ * G⁻¹ := by
    rw [Matrix.mul_inv_rev (G * X) Gᵀ, Matrix.mul_inv_rev G X, mul_assoc]
  rw [spdInnerProduct_def, spdInnerProduct_def, hGXG_inv]
  have h1 : G * Y * Gᵀ * ((Gᵀ)⁻¹ * X⁻¹ * G⁻¹) = G * (Y * X⁻¹) * G⁻¹ := by
    calc G * Y * Gᵀ * ((Gᵀ)⁻¹ * X⁻¹ * G⁻¹)
        = G * Y * (Gᵀ * (Gᵀ)⁻¹) * (X⁻¹ * G⁻¹) := by simp only [mul_assoc]
      _ = G * (Y * X⁻¹) * G⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hGtdet, mul_one]; simp only [mul_assoc]
  have h2 : G * Z * Gᵀ * ((Gᵀ)⁻¹ * X⁻¹ * G⁻¹) = G * (Z * X⁻¹) * G⁻¹ := by
    calc G * Z * Gᵀ * ((Gᵀ)⁻¹ * X⁻¹ * G⁻¹)
        = G * Z * (Gᵀ * (Gᵀ)⁻¹) * (X⁻¹ * G⁻¹) := by simp only [mul_assoc]
      _ = G * (Z * X⁻¹) * G⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hGtdet, mul_one]; simp only [mul_assoc]
  rw [mul_assoc (G * Y * Gᵀ * ((Gᵀ)⁻¹ * X⁻¹ * G⁻¹)) _ _, h1, h2]
  calc (G * (Y * X⁻¹) * G⁻¹ * (G * (Z * X⁻¹) * G⁻¹)).trace
      = (G * ((Y * X⁻¹) * (G⁻¹ * G) * (Z * X⁻¹)) * G⁻¹).trace := by simp only [mul_assoc]
    _ = (G * ((Y * X⁻¹) * (Z * X⁻¹)) * G⁻¹).trace := by
          rw [Matrix.nonsing_inv_mul _ hGdet, mul_one]
    _ = ((Y * X⁻¹) * (Z * X⁻¹) * (G⁻¹ * G)).trace := by
          rw [mul_assoc G _ G⁻¹, Matrix.trace_mul_comm]; simp only [mul_assoc]
    _ = (Y * X⁻¹ * Z * X⁻¹).trace := by
          rw [Matrix.nonsing_inv_mul _ hGdet, mul_one]; simp only [mul_assoc]

/-- The symmetrized Euclidean gradient `matrixSymGrad f X` is symmetric. -/
theorem isSymm_matrixSymGrad {ι : Type*} [DecidableEq ι] (f : Matrix ι ι ℝ → ℝ)
    (X : Matrix ι ι ℝ) : (matrixSymGrad f X).IsSymm := by
  rw [Matrix.IsSymm, matrixSymGrad_def, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]

/-- The induced Riemannian gradient `spdGrad f X = X (matrixSymGrad f X) X` is symmetric whenever
`X` is symmetric. -/
theorem isSymm_spdGrad {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Matrix ι ι ℝ → ℝ)
    {X : Matrix ι ι ℝ} (hX : X.IsSymm) : (spdGrad f X).IsSymm := by
  rw [Matrix.IsSymm, spdGrad_def, Matrix.transpose_mul, Matrix.transpose_mul, hX.eq,
    (isSymm_matrixSymGrad f X).eq, mul_assoc]

private lemma trace_mul_matrixSymGrad_eq_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Matrix ι ι ℝ → ℝ} {X V : Matrix ι ι ℝ} (hV : V.IsSymm) :
    (matrixSymGrad f X * V).trace = fderiv ℝ f X V := by
  let G : Matrix ι ι ℝ := Matrix.of fun i j ↦ fderiv ℝ f X (Matrix.single i j 1)
  have htr_G : (G * V).trace = fderiv ℝ f X V := by
    have hV_sum : V = ∑ i : ι, ∑ j : ι, V j i • Matrix.single i j (1 : ℝ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single V]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_single, smul_eq_mul, mul_one,
        show V i j = V j i from (congr_fun₂ hV.eq i j).symm]
    have hsum : fderiv ℝ f X V =
        ∑ i : ι, ∑ j : ι, V j i * fderiv ℝ f X (Matrix.single i j 1) := by
      conv_lhs => rw [hV_sum]
      simp only [map_sum, ContinuousLinearMap.map_smul, smul_eq_mul]
    rw [hsum, trace_eq_sum_diag]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [G, mul_comm]
  have htr_Gt : (Gᵀ * V).trace = fderiv ℝ f X V := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hV.eq,
      Matrix.trace_mul_comm, htr_G]
  rw [matrixSymGrad_def, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
    htr_G, htr_Gt, smul_eq_mul]; ring

/-- Riemannian gradient characterization under the affine-invariant metric:
for `X.PosDef` and symmetric tangent matrix `V`,
`spdInnerProduct X (spdGrad f X) V = fderiv ℝ f X V`. -/
theorem spdInnerProduct_spdGrad_eq_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Matrix ι ι ℝ → ℝ) {X V : Matrix ι ι ℝ} (hX : X.PosDef) (hV : V.IsSymm) :
    spdInnerProduct X (spdGrad f X) V = fderiv ℝ f X V := by
  have hXdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  rw [spdInnerProduct_def, spdGrad_def]
  calc (X * matrixSymGrad f X * X * X⁻¹ * V * X⁻¹).trace
      = (X * matrixSymGrad f X * (X * X⁻¹) * V * X⁻¹).trace := by simp only [mul_assoc]
    _ = ((X * (matrixSymGrad f X * V)) * X⁻¹).trace := by
          rw [Matrix.mul_nonsing_inv _ hXdet, mul_one]; simp only [mul_assoc]
    _ = (X⁻¹ * (X * (matrixSymGrad f X * V))).trace := Matrix.trace_mul_comm _ _
    _ = (matrixSymGrad f X * V).trace := by
          rw [← mul_assoc X⁻¹ X _, Matrix.nonsing_inv_mul _ hXdet, one_mul]
    _ = fderiv ℝ f X V := trace_mul_matrixSymGrad_eq_fderiv hV

/-- Symmetric congruence formula for the SPD retraction:
`X * exp(X⁻¹ V) = X^{1/2} * exp(X^{-1/2} V X^{-1/2}) * X^{1/2}`. -/
theorem spdRetraction_eq_sqrt_exp_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X V : Matrix ι ι ℝ} (hX : X.PosDef) :
    spdRetraction X V =
      CFC.sqrt X * NormedSpace.exp ((CFC.sqrt X)⁻¹ * V * (CFC.sqrt X)⁻¹) * CFC.sqrt X := by
  let S := CFC.sqrt X
  have hS_unit : IsUnit S := (Matrix.isStrictlyPositive_iff_posDef.mpr hX).isUnit_cfcSqrt
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hS_sq : S * S = X :=
    CFC.sqrt_mul_sqrt_self X (Matrix.nonneg_iff_posSemidef.mpr hX.posSemidef)
  have hS_inv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hS_det
  have hS_inv' : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS_det
  have hconj : S⁻¹ * V * S⁻¹ = S * (X⁻¹ * V) * S⁻¹ := by
    calc S⁻¹ * V * S⁻¹
        = (S * S⁻¹) * (S⁻¹ * V * S⁻¹) := by rw [hS_inv', one_mul]
      _ = S * ((S * S)⁻¹ * V) * S⁻¹ := by rw [Matrix.mul_inv_rev S S]; simp only [mul_assoc]
      _ = S * (X⁻¹ * V) * S⁻¹ := by rw [hS_sq]
  rw [spdRetraction_def, hconj, Matrix.exp_conj _ _ hS_unit]
  calc X * NormedSpace.exp (X⁻¹ * V)
      = S * S * NormedSpace.exp (X⁻¹ * V) * (S⁻¹ * S) := by rw [hS_sq, hS_inv, mul_one]
    _ = S * (S * NormedSpace.exp (X⁻¹ * V) * S⁻¹) * S := by simp only [mul_assoc]

/-- The SPD exponential retraction preserves matrix symmetry when `X.PosDef` and `V.IsSymm`. -/
theorem isSymm_spdRetraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X V : Matrix ι ι ℝ} (hX : X.PosDef) (hV : V.IsSymm) :
    (spdRetraction X V).IsSymm := by
  let S := CFC.sqrt X
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)
  have hS_symm : S.IsSymm := Matrix.IsHermitian.isSymm hS_psd.isHermitian
  have hSinv_symm : S⁻¹.IsSymm := hS_symm.inv
  have harg_symm : (S⁻¹ * V * S⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hSinv_symm.eq, hV.eq,
      ← mul_assoc]
  rw [spdRetraction_eq_sqrt_exp_sqrt hX, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    hS_symm.eq, harg_symm.exp.eq, ← mul_assoc]

/-- Positive-definiteness preservation of the SPD exponential retraction:
for `X.PosDef` and symmetric `V`, `(spdRetraction X V).PosDef`. -/
theorem posDef_spdRetraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X V : Matrix ι ι ℝ} (hX : X.PosDef) (hV : V.IsSymm) :
    (spdRetraction X V).PosDef := by
  let S := CFC.sqrt X
  have hS_unit : IsUnit S := (Matrix.isStrictlyPositive_iff_posDef.mpr hX).isUnit_cfcSqrt
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)
  have hS_symm : S.IsSymm := Matrix.IsHermitian.isSymm hS_psd.isHermitian
  have hSinv_symm : S⁻¹.IsSymm := hS_symm.inv
  have harg_herm : (S⁻¹ * V * S⁻¹).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, hSinv_symm.eq, hV.eq, ← mul_assoc]
  have hexp_pd : (NormedSpace.exp (S⁻¹ * V * S⁻¹)).PosDef := harg_herm.posDef_exp
  rw [spdRetraction_eq_sqrt_exp_sqrt hX]
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm.eq]
    using (hS_unit.posDef_star_right_conjugate_iff).mpr hexp_pd

/-- Every Riemannian gradient update `spdGradUpdate f η X` stays in the positive definite cone
whenever `X.PosDef`. -/
theorem posDef_spdGradUpdate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Matrix ι ι ℝ → ℝ) (η : ℝ) {X : Matrix ι ι ℝ} (hX : X.PosDef) :
    (spdGradUpdate f η X).PosDef := by
  rw [spdGradUpdate_def]
  exact posDef_spdRetraction hX ((isSymm_spdGrad f hX.isHermitian.isSymm).smul η)

/-- Zero-step consistency of the SPD retraction: `spdRetraction X 0 = X`. -/
theorem spdRetraction_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) :
    spdRetraction X 0 = X := by
  rw [spdRetraction_def, mul_zero, NormedSpace.exp_zero, mul_one]

/-- First-order consistency of the SPD retraction along any tangent direction `V`:
`(d/dt)|_{t=0} spdRetraction X (t • V) = V` whenever `X` is invertible
(in particular `X.PosDef`). -/
theorem hasDerivAt_spdRetraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℝ} (hX : IsUnit X) (V : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ ↦ spdRetraction X (t • V)) V 0 := by
  have hXdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  have hexp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • (X⁻¹ * V)))
      (NormedSpace.exp ((0 : ℝ) • (X⁻¹ * V)) * (X⁻¹ * V)) 0 :=
    hasDerivAt_exp_smul_const (X⁻¹ * V) 0
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at hexp
  have hmul : HasDerivAt (fun t : ℝ ↦ X * NormedSpace.exp (t • (X⁻¹ * V))) (X * (X⁻¹ * V)) 0 :=
    hexp.const_mul X
  rw [← mul_assoc, Matrix.mul_nonsing_inv _ hXdet, one_mul] at hmul
  refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [spdRetraction_def, mul_smul_comm]

end SPDManifold

/-! ### 3. Newton--Schulz Matrix Square Root Convergence -/

section NewtonSchulz

/-- Residual error matrix `E_k = 1 - Z_k * Y_k` along the Newton--Schulz iteration. -/
@[expose] def newtonSchulzErr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (eps : ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  1 - (newtonSchulzIter A eps k).2 * (newtonSchulzIter A eps k).1

/-- Definitional unfolding of `newtonSchulzErr`. -/
theorem newtonSchulzErr_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (eps : ℝ) (k : ℕ) :
    newtonSchulzErr A eps k = 1 - (newtonSchulzIter A eps k).2 * (newtonSchulzIter A eps k).1 := by
  rfl

private lemma newtonSchulzIter_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (eps : ℝ) :
    ∀ k : ℕ,
      let A₀ := (((1 + eps) * ‖A‖)⁻¹) • A
      let Y := (newtonSchulzIter A eps k).1
      let Z := (newtonSchulzIter A eps k).2
      Commute A₀ Y ∧ Commute A₀ Z ∧ Commute Y Z
  | 0 => by
    simp only [newtonSchulzIter_zero, Commute, SemiconjBy, mul_one, one_mul]
    exact ⟨trivial, trivial, trivial⟩
  | k + 1 => by
    obtain ⟨hcAY, hcAZ, hcYZ⟩ := newtonSchulzIter_comm A eps k
    set A₀ := (((1 + eps) * ‖A‖)⁻¹) • A
    set Y := (newtonSchulzIter A eps k).1
    set Z := (newtonSchulzIter A eps k).2
    set T : Matrix ι ι ℝ := (2⁻¹ : ℝ) • ((3 : ℝ) • (1 : Matrix ι ι ℝ) - Z * Y)
    have hcAT : Commute A₀ T :=
      Commute.smul_right (Commute.sub_right (Commute.smul_right (Commute.one_right A₀) 3)
        (hcAZ.mul_right hcAY)) 2⁻¹
    have hcYT : Commute Y T := by
      refine Commute.smul_right (Commute.sub_right (Commute.smul_right (Commute.one_right Y) 3)
        ?_) 2⁻¹
      simp only [Commute, SemiconjBy]
      calc Y * (Z * Y) = (Y * Z) * Y := (mul_assoc _ _ _).symm
        _ = (Z * Y) * Y := by rw [hcYZ.eq]
    have hcZT : Commute Z T := by
      refine Commute.smul_right (Commute.sub_right (Commute.smul_right (Commute.one_right Z) 3)
        ?_) 2⁻¹
      simp only [Commute, SemiconjBy]
      calc Z * (Z * Y) = Z * (Y * Z) := by rw [hcYZ.eq]
        _ = (Z * Y) * Z := (mul_assoc _ _ _).symm
    have hcYTZT : Commute (Y * T) (T * Z) := by
      simp only [Commute, SemiconjBy]
      calc Y * T * (T * Z) = Y * (T * (T * Z)) := by simp only [mul_assoc]
        _ = Y * (T * (Z * T)) := by rw [← hcZT.eq]
        _ = (Y * T) * Z * T := by simp only [mul_assoc]
        _ = (T * Y) * Z * T := by rw [hcYT.eq]
        _ = T * (Z * Y) * T := by rw [mul_assoc T Y Z, hcYZ.eq]
        _ = T * Z * (Y * T) := by simp only [mul_assoc]
    dsimp only; rw [newtonSchulzIter_succ, newtonSchulzStep_def]; dsimp only
    exact ⟨hcAY.mul_right hcAT, hcAT.mul_right hcAZ, hcYTZT⟩

private lemma newtonSchulzIter_comm_and_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (eps : ℝ) :
    ∀ k : ℕ,
      let A₀ := (((1 + eps) * ‖A‖)⁻¹) • A
      let Y := (newtonSchulzIter A eps k).1
      let Z := (newtonSchulzIter A eps k).2
      Commute A₀ Y ∧ Commute A₀ Z ∧ Commute Y Z ∧ Y.IsSymm ∧ Z.IsSymm
  | 0 => by
    simp only [newtonSchulzIter_zero, Commute, SemiconjBy, mul_one, one_mul]
    exact ⟨trivial, trivial, trivial, hA.smul _, Matrix.isSymm_one⟩
  | k + 1 => by
    obtain ⟨hcAY, hcAZ, hcYZ, hYs, hZs⟩ := newtonSchulzIter_comm_and_symm hA eps k
    obtain ⟨hcAY', hcAZ', hcYTZT⟩ := newtonSchulzIter_comm A eps (k + 1)
    set Y := (newtonSchulzIter A eps k).1
    set Z := (newtonSchulzIter A eps k).2
    set T : Matrix ι ι ℝ := (2⁻¹ : ℝ) • ((3 : ℝ) • (1 : Matrix ι ι ℝ) - Z * Y)
    have hcYT : Commute Y T := by
      refine Commute.smul_right (Commute.sub_right (Commute.smul_right (Commute.one_right Y) 3)
        ?_) 2⁻¹
      simp only [Commute, SemiconjBy]
      calc Y * (Z * Y) = (Y * Z) * Y := (mul_assoc _ _ _).symm
        _ = (Z * Y) * Y := by rw [hcYZ.eq]
    have hcZT : Commute Z T := by
      refine Commute.smul_right (Commute.sub_right (Commute.smul_right (Commute.one_right Z) 3)
        ?_) 2⁻¹
      simp only [Commute, SemiconjBy]
      calc Z * (Z * Y) = Z * (Y * Z) := by rw [hcYZ.eq]
        _ = (Z * Y) * Z := (mul_assoc _ _ _).symm
    have hTs : T.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.transpose_mul, hYs.eq, hZs.eq, hcYZ.eq]
    have hY's : (Y * T).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, hTs.eq, hYs.eq, hcYT.eq]
    have hZ's : (T * Z).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, hZs.eq, hTs.eq, hcZT.eq]
    dsimp only; rw [newtonSchulzIter_succ, newtonSchulzStep_def]; dsimp only
    exact ⟨by simpa [newtonSchulzIter_succ, newtonSchulzStep_def] using hcAY',
      by simpa [newtonSchulzIter_succ, newtonSchulzStep_def] using hcAZ',
      by simpa [newtonSchulzIter_succ, newtonSchulzStep_def] using hcYTZT, hY's, hZ's⟩

/-- Commutativity and symmetry invariants of the Newton--Schulz sequence `(Y_k, Z_k)`. -/
theorem commute_newtonSchulzIter {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (eps : ℝ) (k : ℕ) :
    Commute ((((1 + eps) * ‖A‖)⁻¹) • A) (newtonSchulzIter A eps k).1 ∧
      Commute ((((1 + eps) * ‖A‖)⁻¹) • A) (newtonSchulzIter A eps k).2 ∧
      Commute (newtonSchulzIter A eps k).1 (newtonSchulzIter A eps k).2 ∧
      (newtonSchulzIter A eps k).1.IsSymm ∧ (newtonSchulzIter A eps k).2.IsSymm :=
  newtonSchulzIter_comm_and_symm hA eps k

/-- Exact polynomial identity along Newton--Schulz:
`Y_k * Y_k = A₀ * (Z_k * Y_k) = A₀ * (1 - E_k)`. -/
theorem newtonSchulzIter_fst_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (eps : ℝ) (k : ℕ) :
    (newtonSchulzIter A eps k).1 * (newtonSchulzIter A eps k).1 =
      ((((1 + eps) * ‖A‖)⁻¹) • A) * (1 - newtonSchulzErr A eps k) := by
  rw [newtonSchulzErr_def, sub_sub_cancel]
  induction k with
  | zero => simp [newtonSchulzIter_zero]
  | succ k ih =>
    have hcYZ : Commute (newtonSchulzIter A eps k).1 (newtonSchulzIter A eps k).2 :=
      (newtonSchulzIter_comm A eps k).2.2
    set Y := (newtonSchulzIter A eps k).1
    set Z := (newtonSchulzIter A eps k).2
    set T : Matrix ι ι ℝ := (2⁻¹ : ℝ) • ((3 : ℝ) • (1 : Matrix ι ι ℝ) - Z * Y)
    rw [newtonSchulzIter_succ, newtonSchulzStep_def]
    dsimp only
    have hcTY : T * Y = Y * T := by
      dsimp only [T]
      simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one]
      conv_lhs => rw [← hcYZ.eq, mul_assoc]
    have hcZT : Z * T = T * Z := by
      dsimp only [T]
      simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one]
      conv_lhs => rw [← hcYZ.eq, ← mul_assoc]
    calc Y * T * (Y * T)
        = (Y * T * Y) * T := by simp only [mul_assoc]
      _ = (Y * (T * Y)) * T := by rw [mul_assoc Y T Y]
      _ = (Y * (Y * T)) * T := by rw [hcTY]
      _ = (Y * Y) * T * T := by rw [← mul_assoc Y Y T]
      _ = ((((1 + eps) * ‖A‖)⁻¹) • A) * (Z * Y) * T * T := by rw [ih]
      _ = ((((1 + eps) * ‖A‖)⁻¹) • A) * ((Z * (Y * T)) * T) := by simp only [mul_assoc]
      _ = ((((1 + eps) * ‖A‖)⁻¹) • A) * ((Z * (T * Y)) * T) := by rw [hcTY]
      _ = ((((1 + eps) * ‖A‖)⁻¹) • A) * (((Z * T) * Y) * T) := by rw [← mul_assoc Z T Y]
      _ = ((((1 + eps) * ‖A‖)⁻¹) • A) * (((T * Z) * Y) * T) := by rw [hcZT]
      _ = ((((1 + eps) * ‖A‖)⁻¹) • A) * (T * Z * (Y * T)) := by simp only [mul_assoc]

/-- Cubic residual recurrence for Newton--Schulz:
`E_{k+1} = (4⁻¹) • (E_k * E_k * (3 • 1 + E_k))`. -/
theorem newtonSchulzErr_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (eps : ℝ) (k : ℕ) :
    newtonSchulzErr A eps (k + 1) =
      (4⁻¹ : ℝ) • (newtonSchulzErr A eps k * newtonSchulzErr A eps k *
        ((3 : ℝ) • (1 : Matrix ι ι ℝ) + newtonSchulzErr A eps k)) := by
  set Y := (newtonSchulzIter A eps k).1
  set Z := (newtonSchulzIter A eps k).2
  set E := newtonSchulzErr A eps k
  have hZY : Z * Y = 1 - E := by
    dsimp only [E]; rw [newtonSchulzErr_def]; exact (sub_sub_cancel _ _).symm
  rw [newtonSchulzErr_def, newtonSchulzIter_succ, newtonSchulzStep_def]
  dsimp only
  have hstep : ((2⁻¹ : ℝ) • ((3 : ℝ) • (1 : Matrix ι ι ℝ) - Z * Y)) * Z *
      (Y * ((2⁻¹ : ℝ) • ((3 : ℝ) • (1 : Matrix ι ι ℝ) - Z * Y))) =
      (4⁻¹ : ℝ) • (((2 : ℝ) • (1 : Matrix ι ι ℝ) + E) * (1 - E) *
        ((2 : ℝ) • (1 : Matrix ι ι ℝ) + E)) := by
    rw [hZY, show (3 : ℝ) • (1 : Matrix ι ι ℝ) - (1 - E) = (2 : ℝ) • (1 : Matrix ι ι ℝ) + E by
      ext i j; simp; ring]
    rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul,
      show (2⁻¹ : ℝ) * 2⁻¹ = 4⁻¹ by norm_num]
    congr 1
    calc ((2 : ℝ) • (1 : Matrix ι ι ℝ) + E) * Z * (Y * ((2 : ℝ) • (1 : Matrix ι ι ℝ) + E))
        = ((2 : ℝ) • (1 : Matrix ι ι ℝ) + E) * (Z * Y) * ((2 : ℝ) • (1 : Matrix ι ι ℝ) + E) := by
            simp only [mul_assoc]
      _ = ((2 : ℝ) • (1 : Matrix ι ι ℝ) + E) * (1 - E) * ((2 : ℝ) • (1 : Matrix ι ι ℝ) + E) := by
            rw [hZY]
  rw [hstep]
  have hpoly : ((2 : ℝ) • (1 : Matrix ι ι ℝ) + E) * (1 - E) * ((2 : ℝ) • (1 : Matrix ι ι ℝ) + E) =
      (4 : ℝ) • (1 : Matrix ι ι ℝ) - E * E * ((3 : ℝ) • (1 : Matrix ι ι ℝ) + E) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, smul_add, smul_sub, smul_smul, mul_assoc]
    norm_num
    module
  rw [hpoly, smul_sub, smul_smul, show (4⁻¹ : ℝ) * 4 = 1 by norm_num, one_smul, sub_sub_cancel]

private lemma norm_sub_mul_one_sub_posDef_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) {eps : ℝ} (heps : 0 < eps) :
    ‖(1 : Matrix ι ι ℝ) - (((1 + eps) * ‖A‖)⁻¹) • A‖ < 1 := by
  have hA0 : A ≠ 0 := fun h ↦ hA.det_pos.ne' (by simp [h])
  have hAnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
  have hden_pos : 0 < (1 + eps) * ‖A‖ := mul_pos (by linarith) hAnorm_pos
  have hc_pos : 0 < ((1 + eps) * ‖A‖)⁻¹ := inv_pos.mpr hden_pos
  let c : ℝ := ((1 + eps) * ‖A‖)⁻¹
  have hE_herm : ((1 : Matrix ι ι ℝ) - c • A).IsHermitian :=
    Matrix.isHermitian_one.sub (hA.isHermitian.smul (IsSelfAdjoint.all c))
  rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hE_herm, pi_norm_lt_iff zero_lt_one]
  intro i
  have hmem : hE_herm.eigenvalues i ∈ spectrum ℝ ((1 : Matrix ι ι ℝ) - c • A) :=
    hE_herm.eigenvalues_mem_spectrum_real i
  have hspec_eq : (1 : Matrix ι ι ℝ) - c • A = cfc (fun x : ℝ ↦ 1 - c * x) A := by
    rw [cfc_sub (fun _ : ℝ ↦ 1) (fun x : ℝ ↦ c * x) A
        (continuous_const.continuousOn) (continuous_const.mul continuous_id').continuousOn,
      cfc_const_one ℝ A hA.isHermitian.isSelfAdjoint,
      cfc_const_mul_id c A hA.isHermitian.isSelfAdjoint]
  have hmem' : hE_herm.eigenvalues i ∈ (fun x : ℝ ↦ 1 - c * x) '' spectrum ℝ A := by
    have hmap := cfc_map_spectrum (f := fun x : ℝ ↦ 1 - c * x) (a := A)
      hA.isHermitian.isSelfAdjoint
      (continuous_const.sub (continuous_const.mul continuous_id')).continuousOn
    rw [← hmap, ← hspec_eq]
    exact hmem
  rcases hmem' with ⟨μ, hμ, hμeq⟩
  rw [Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues hA.isHermitian] at hμ
  rcases hμ with ⟨j, rfl⟩
  have hj_pos : 0 < hA.isHermitian.eigenvalues j := hA.eigenvalues_pos j
  have hj_le : hA.isHermitian.eigenvalues j ≤ ‖A‖ :=
    (Real.le_norm_self _).trans ((norm_le_pi_norm hA.isHermitian.eigenvalues j).trans_eq
      hA.isHermitian.l2_opNorm_eq_norm_eigenvalues.symm)
  have hcμ_pos : 0 < c * hA.isHermitian.eigenvalues j := mul_pos hc_pos hj_pos
  have hcμ_lt : c * hA.isHermitian.eigenvalues j < 1 := by
    dsimp only [c]
    calc ((1 + eps) * ‖A‖)⁻¹ * hA.isHermitian.eigenvalues j
        ≤ ((1 + eps) * ‖A‖)⁻¹ * ‖A‖ := mul_le_mul_of_nonneg_left hj_le hc_pos.le
      _ = (1 + eps)⁻¹ := by field_simp [hAnorm_pos.ne']
      _ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  rw [← hμeq, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Initial Newton--Schulz residual contraction: `‖E_0‖ < 1` for `[Nonempty ι]`, `A.PosDef`, and
`0 < eps`. -/
theorem norm_newtonSchulzErr_zero_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {eps : ℝ} (heps : 0 < eps) :
    ‖newtonSchulzErr A eps 0‖ < 1 := by
  rw [newtonSchulzErr_def, newtonSchulzIter_zero, one_mul]
  exact norm_sub_mul_one_sub_posDef_lt_one hA heps

/-- Quantitative quadratic convergence bound on the Newton--Schulz residual:
`‖E_k‖ ≤ ‖E_0‖ ^ (2 ^ k)` for all `k : ℕ`, whenever `‖E_0‖ ≤ 1`. -/
theorem norm_newtonSchulzErr_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {eps : ℝ} (heps : 0 < eps) (k : ℕ) :
    ‖newtonSchulzErr A eps k‖ ≤ ‖newtonSchulzErr A eps 0‖ ^ (2 ^ k) := by
  have hE0_lt : ‖newtonSchulzErr A eps 0‖ < 1 := norm_newtonSchulzErr_zero_lt_one hA heps
  induction k with
  | zero => simp
  | succ k ih =>
    have hEk_le_one : ‖newtonSchulzErr A eps k‖ ≤ 1 :=
      ih.trans (pow_le_one₀ (norm_nonneg _) hE0_lt.le)
    rw [newtonSchulzErr_succ, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h3 : ‖(3 : ℝ) • (1 : Matrix ι ι ℝ) + newtonSchulzErr A eps k‖ ≤ 4 := by
      calc ‖(3 : ℝ) • (1 : Matrix ι ι ℝ) + newtonSchulzErr A eps k‖
          ≤ ‖(3 : ℝ) • (1 : Matrix ι ι ℝ)‖ + ‖newtonSchulzErr A eps k‖ := norm_add_le _ _
        _ ≤ 3 * ‖(1 : Matrix ι ι ℝ)‖ + 1 := by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
              exact add_le_add le_rfl hEk_le_one
        _ ≤ 3 * 1 + 1 :=
              add_le_add (mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (by norm_num)) le_rfl
        _ = 4 := by norm_num
    calc 4⁻¹ * ‖newtonSchulzErr A eps k * newtonSchulzErr A eps k *
            ((3 : ℝ) • (1 : Matrix ι ι ℝ) + newtonSchulzErr A eps k)‖
        ≤ 4⁻¹ * (‖newtonSchulzErr A eps k * newtonSchulzErr A eps k‖ *
            ‖(3 : ℝ) • (1 : Matrix ι ι ℝ) + newtonSchulzErr A eps k‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
      _ ≤ 4⁻¹ * ((‖newtonSchulzErr A eps k‖ * ‖newtonSchulzErr A eps k‖) * 4) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (norm_mul_le _ _) h3 (norm_nonneg _) (by positivity)) (by positivity)
      _ = ‖newtonSchulzErr A eps k‖ ^ 2 := by ring
      _ ≤ (‖newtonSchulzErr A eps 0‖ ^ (2 ^ k)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ih 2
      _ = ‖newtonSchulzErr A eps 0‖ ^ (2 ^ (k + 1)) := by
          rw [← pow_mul, Nat.pow_succ]

private lemma posSemidef_newtonSchulzIter_fst {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) {eps : ℝ} (heps : 0 < eps) :
    ∀ k : ℕ, (newtonSchulzIter A eps k).1.PosSemidef := by
  have hE0_lt : ‖newtonSchulzErr A eps 0‖ < 1 := norm_newtonSchulzErr_zero_lt_one hA heps
  have hAnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr fun h ↦ hA.det_pos.ne' (by simp [h])
  have hc_pos : 0 < ((1 + eps) * ‖A‖)⁻¹ := inv_pos.mpr (mul_pos (by linarith) hAnorm_pos)
  intro k
  induction k with
  | zero =>
    rw [newtonSchulzIter_zero]
    exact hA.posSemidef.smul hc_pos.le
  | succ k ih =>
    set Y := (newtonSchulzIter A eps k).1
    set Z := (newtonSchulzIter A eps k).2
    set E := newtonSchulzErr A eps k
    have hEk_norm : ‖E‖ < 1 := (norm_newtonSchulzErr_le hA heps k).trans_lt
      (pow_lt_one₀ (norm_nonneg _) hE0_lt (by positivity))
    have hc := commute_newtonSchulzIter hA.isHermitian.isSymm eps k
    have hY_herm : Y.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hc.2.2.2.1
    have hZ_herm : Z.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hc.2.2.2.2
    have hE_herm : E.IsHermitian := by
      dsimp only [E]; rw [newtonSchulzErr_def]
      exact Matrix.isHermitian_one.sub
        (by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hY_herm.eq, hZ_herm.eq, hc.2.2.1.eq])
    have hcYT : Commute Y ((2⁻¹ : ℝ) • ((3 : ℝ) • (1 : Matrix ι ι ℝ) - Z * Y)) := by
      refine Commute.smul_right (Commute.sub_right (Commute.smul_right (Commute.one_right Y) 3)
        ?_) 2⁻¹
      simp only [Commute, SemiconjBy]
      calc Y * (Z * Y) = (Y * Z) * Y := (mul_assoc _ _ _).symm
        _ = (Z * Y) * Y := by rw [hc.2.2.1.eq]
    have hT_psd : ((2⁻¹ : ℝ) • ((3 : ℝ) • (1 : Matrix ι ι ℝ) - Z * Y)).PosSemidef := by
      have hZY_eq : Z * Y = 1 - E := by
        dsimp only [E]; rw [newtonSchulzErr_def]; exact (sub_sub_cancel _ _).symm
      have hT_eq : (2⁻¹ : ℝ) • ((3 : ℝ) • (1 : Matrix ι ι ℝ) - Z * Y) =
          (2⁻¹ : ℝ) • ((2 : ℝ) • (1 : Matrix ι ι ℝ) + E) := by
        rw [hZY_eq]; ext i j; simp; ring
      rw [hT_eq]
      refine Matrix.PosSemidef.smul ?_ (by positivity)
      have hspec_eq : (2 : ℝ) • (1 : Matrix ι ι ℝ) + E = cfc (fun x : ℝ ↦ 2 + x) E := by
        rw [cfc_const_add (2 : ℝ) (fun x : ℝ ↦ x) E continuousOn_id hE_herm.isSelfAdjoint,
          cfc_id' ℝ (a := E) hE_herm.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
      rw [← Matrix.nonneg_iff_posSemidef, hspec_eq]
      refine cfc_nonneg fun μ hμ ↦ ?_
      rw [Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues hE_herm] at hμ
      rcases hμ with ⟨j, rfl⟩
      have hle : |hE_herm.eigenvalues j| ≤ ‖E‖ := by
        rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hE_herm, ← Real.norm_eq_abs]
        exact norm_le_pi_norm hE_herm.eigenvalues j
      linarith [(abs_le.mp (hle.trans hEk_norm.le)).1]
    rw [newtonSchulzIter_succ, newtonSchulzStep_def]
    exact Matrix.nonneg_iff_posSemidef.mp (hcYT.mul_nonneg (Matrix.nonneg_iff_posSemidef.mpr ih)
      (Matrix.nonneg_iff_posSemidef.mpr hT_psd))

/-- Global convergence of the scaled Newton--Schulz approximant `newtonSchulzApprox A eps k` to
`CFC.sqrt A` for any positive definite matrix `A`, `[Nonempty ι]`, and `0 < eps`. -/
theorem tendsto_newtonSchulzApprox_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {eps : ℝ} (heps : 0 < eps) :
    Tendsto (fun k ↦ newtonSchulzApprox A eps k) atTop (𝓝 (CFC.sqrt A)) := by
  let c : ℝ := (1 + eps) * ‖A‖
  have hA0 : A ≠ 0 := fun h ↦ hA.det_pos.ne' (by simp [h])
  have hc_pos : 0 < c := mul_pos (by linarith) (norm_pos_iff.mpr hA0)
  have hE0_lt : ‖newtonSchulzErr A eps 0‖ < 1 := norm_newtonSchulzErr_zero_lt_one hA heps
  have hErr_tendsto : Tendsto (fun k ↦ newtonSchulzErr A eps k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) (norm_newtonSchulzErr_le hA heps) ?_
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hE0_lt).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hSq_tendsto : Tendsto (fun k ↦ (newtonSchulzIter A eps k).1 * (newtonSchulzIter A eps k).1)
      atTop (𝓝 (c⁻¹ • A)) := by
    have hlim : Tendsto (fun k ↦ (c⁻¹ • A) * (1 - newtonSchulzErr A eps k))
        atTop (𝓝 ((c⁻¹ • A) * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hErr_tendsto)
    rw [sub_zero, mul_one] at hlim
    exact hlim.congr fun k ↦ (newtonSchulzIter_fst_sq_eq A eps k).symm
  have hApproxSq_tendsto : Tendsto (fun k ↦ newtonSchulzApprox A eps k * newtonSchulzApprox A eps k)
      atTop (𝓝 A) := by
    have hscaled := hSq_tendsto.const_smul c
    rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul] at hscaled
    refine hscaled.congr fun k ↦ ?_
    rw [newtonSchulzApprox_def, smul_mul_smul_comm, Real.mul_self_sqrt hc_pos.le]
  have hpsd_sq :
      ∀ k, (0 : Matrix ι ι ℝ) ≤ newtonSchulzApprox A eps k * newtonSchulzApprox A eps k :=
    fun k ↦ by
      have hsymm : (newtonSchulzApprox A eps k).IsSymm := by
        rw [newtonSchulzApprox_def]
        exact (commute_newtonSchulzIter hA.isHermitian.isSymm eps k).2.2.2.1.smul _
      exact Matrix.nonneg_iff_posSemidef.mpr (by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hsymm.eq] using
          Matrix.posSemidef_conjTranspose_mul_self (newtonSchulzApprox A eps k))
  have hcont_within : ContinuousWithinAt (CFC.sqrt : Matrix ι ι ℝ → Matrix ι ι ℝ)
      {M : Matrix ι ι ℝ | 0 ≤ M} A :=
    (CFC.continuousOn_sqrt (A := Matrix ι ι ℝ)).continuousWithinAt
      (Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef)
  have hApproxSq_within : Tendsto (fun k ↦ newtonSchulzApprox A eps k * newtonSchulzApprox A eps k)
      atTop (𝓝[{M : Matrix ι ι ℝ | 0 ≤ M}] A) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hApproxSq_tendsto
      (Eventually.of_forall hpsd_sq)
  have hlim_sqrt :
      Tendsto (fun k ↦ CFC.sqrt (newtonSchulzApprox A eps k * newtonSchulzApprox A eps k))
      atTop (𝓝 (CFC.sqrt A)) := hcont_within.tendsto.comp hApproxSq_within
  refine hlim_sqrt.congr fun k ↦ ?_
  have hpsd : (newtonSchulzApprox A eps k).PosSemidef := by
    rw [newtonSchulzApprox_def]
    exact (posSemidef_newtonSchulzIter_fst hA heps k).smul (Real.sqrt_nonneg _)
  exact CFC.sqrt_mul_self (newtonSchulzApprox A eps k)
    (Matrix.nonneg_iff_posSemidef.mpr hpsd)

end NewtonSchulz

end Papers.arxiv_2012_10623
