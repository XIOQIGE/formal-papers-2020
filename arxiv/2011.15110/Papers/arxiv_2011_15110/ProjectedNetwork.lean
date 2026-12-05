module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas O'Leary-Roseberry, Umberto Villa,
   Peng Chen, and Omar Ghattas, "Derivative-Informed Projected Neural Networks for
   High-Dimensional Parametric Maps Governed by PDEs", arXiv:2011.15110 (v1),
   https://arxiv.org/abs/2011.15110. Original paper copyright (c) 2020 Thomas O'Leary-Roseberry,
   Umberto Villa, Peng Chen, and Omar Ghattas, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SpectralRangeFinder
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.ModelReduction.Snapshots
public import Papers.arxiv_2011_15110.Defs

import PaperLib.Analysis.Matrix.CompactSVD
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Projected Neural Networks, Risk Decomposition, and Scalable Subspace Computation

Formalization of projected feedforward neural networks, empirical and population least-squares
risk decomposition, Monte Carlo snapshot POD and matrix-free Gauss-Newton actions, single-pass
Gaussian randomized spectral bounds, and discrete fractional elliptic Matérn covariance operators
from O'Leary-Roseberry, Villa, Chen, and Ghattas (`arXiv:2011.15110v1`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2011_15110.ProjectedNN`, `Papers.arxiv_2011_15110.ProjectedNN.eval`,
  `Papers.arxiv_2011_15110.ProjectedNN.evalPrecond`,
  `Papers.arxiv_2011_15110.ProjectedNN.fixedBasisParamCount`,
  `Papers.arxiv_2011_15110.ProjectedNN.trainableOutputParamCount`,
  `Papers.arxiv_2011_15110.ProjectedNN.fixedInputParamCount`,
  `Papers.arxiv_2011_15110.fullSpaceANN`, `Papers.arxiv_2011_15110.fullParamCount`,
  `Papers.arxiv_2011_15110.fullParamCount_strictMono`,
  `Papers.arxiv_2011_15110.table1_convection_diffusion_param_comparison`,
  `Papers.arxiv_2011_15110.table2_helmholtz_param_comparison`,
  `Papers.arxiv_2011_15110.exampleMultiLayerProjectedNN`: projected neural networks on
  `NeuralNetwork.ANN`, mesh-dimension independence, full-space growth, and multi-layer witness.
- `Papers.arxiv_2011_15110.empiricalLeastSquaresRisk`,
  `Papers.arxiv_2011_15110.halfEmpiricalRisk`,
  `Papers.arxiv_2011_15110.integral_empiricalLeastSquaresRisk_eq_expectedL2ErrorSq`,
  `Papers.arxiv_2011_15110.representationError`, `Papers.arxiv_2011_15110.optimizationError`,
  `Papers.arxiv_2011_15110.normalizedProjectionError`,
  `Papers.arxiv_2011_15110.normalizedProjectionError_le_of_norm_ge`,
  `Papers.arxiv_2011_15110.relativeTestError`, `Papers.arxiv_2011_15110.percentageAccuracy`,
  `Papers.arxiv_2011_15110.expectedL2ErrorSq_eq_add_representationError`,
  `Papers.arxiv_2011_15110.expectedL2ErrorSq_eq_three_way_orthogonal_decomp`: empirical risk,
  unbiasedness, error/accuracy metrics, and exact $L^2(\nu)$ orthogonal risk decompositions.
- `Papers.arxiv_2011_15110.snapshotPODMatrix`,
  `Papers.arxiv_2011_15110.toEuclideanLin_snapshotPODMatrix_apply`,
  `Papers.arxiv_2011_15110.integral_snapshotPODMatrix_eq_outputCorrelationMatrix`,
  `Papers.arxiv_2011_15110.empiricalGaussNewtonAction`,
  `Papers.arxiv_2011_15110.integral_empiricalGaussNewtonAction_eq_gaussNewtonHessian`,
  `Papers.arxiv_2011_15110.empiricalGaussNewtonAction_parametricOutputMap`,
  `Papers.arxiv_2011_15110.IsOrderedOrthonormalEigenbasis.singularValues_eq_of_posSemidef`,
  `Papers.arxiv_2011_15110.randomized_psd_range_finder_error_le`,
  `Papers.arxiv_2011_15110.randomized_psd_range_finder_error_le_of_tol`,
  `Papers.arxiv_2011_15110.randomized_psd_two_sided_compression_error_le`: snapshot POD,
  matrix-free adjoint Gauss-Newton actions, and single-pass Gaussian randomized spectral bounds.
- `Papers.arxiv_2011_15110.discreteMaternCovariance`,
  `Papers.arxiv_2011_15110.posDef_discreteMaternCovariance`,
  `Papers.arxiv_2011_15110.posDef_discreteMaternCovariance_ellipticStiffness2`: discrete
  fractional elliptic Matérn covariance $(\delta I + \gamma K)^{-\alpha}$.

## Source correspondence

- Section 3 (`dim_reduced_nn.tex`, lines 551–620, 776–790, 950–964): Eq. (3.1) (`ProjectedNN`,
  `ProjectedNN.eval`, `ProjectedNN.evalPrecond`); Eq. (3.2) (`empiricalLeastSquaresRisk`,
  `integral_empiricalLeastSquaresRisk_eq_expectedL2ErrorSq`); Tables 1–2 (`fullSpaceANN`,
  `fullParamCount_strictMono`, `table1_convection_diffusion_param_comparison`,
  `table2_helmholtz_param_comparison`).
- Section 3.1 & Section 4 (`dim_reduced_nn.tex`, lines 621–668): Eq. (3.3)
  (`representationError`, `expectedL2ErrorSq_eq_add_representationError`,
  `expectedL2ErrorSq_eq_three_way_orthogonal_decomp`); Eqs. (3.4a)–(3.4b) (`optimizationError`,
  `optimizationError_eq_sub_of_isMinOn`, `empiricalLeastSquaresRisk_le_add_optimizationError`);
  Eqs. (4.1)–(4.4) (`normalizedProjectionError`, `normalizedProjectionError_le_of_norm_ge`,
  `halfEmpiricalRisk`, `relativeTestError`, `percentageAccuracy`, `percentageAccuracy_eq_100_iff`).
- Appendix A.0–A.1 & Appendix B.2 (`dim_reduced_nn.tex`, lines 1105–1130, 1194–1203): Eqs. (A.1)
  & (A.2) (`snapshotPODMatrix`, `toEuclideanLin_snapshotPODMatrix_apply`,
  `empiricalGaussNewtonAction`, `empiricalGaussNewtonAction_parametricOutputMap`); Eqs. (A.3)–(A.4)
  (`randomized_psd_range_finder_error_le`, `randomized_psd_range_finder_error_le_of_tol`,
  `randomized_psd_two_sided_compression_error_le`); Eq. (B.1) (`discreteMaternCovariance`,
  `posDef_discreteMaternCovariance`).

## Formalization Notes

None in this module (discrepancies in Eq. (2.3) and Appendix A.2 are documented in
`InputOutputBounds.lean`, `AdjointJacobian.lean`, and `README.md#formalization-notes`).
-/

public section

open Filter Matrix MeasureTheory PaperLib ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ContDiff MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2011_15110

/-! ### 1. Projected Feedforward Neural Network Architecture and Weight Parsimony -/

/-- Input-output projected feedforward neural network pairing fixed linear bases
$V_{r_M} \in \mathbb{R}^{d_M \times r_M}$ and $\Phi_{r_Q} \in \mathbb{R}^{d_Q \times r_Q}$ with
a reduced network `coreNet : NeuralNetwork.ANN` and shift $b_Q \in \mathbb{R}^{d_Q}$. -/
structure ProjectedNN (d_M r_M r_Q d_Q : ℕ) where
  /-- Linear input-projection basis $V_{r_M} \in \mathbb{R}^{d_M \times r_M}$. -/
  inputBasis : Matrix (Fin d_M) (Fin r_M) ℝ
  /-- Linear output-lifting basis $\Phi_{r_Q} \in \mathbb{R}^{d_Q \times r_Q}$. -/
  outputBasis : Matrix (Fin d_Q) (Fin r_Q) ℝ
  /-- Low-dimensional feedforward network mapping $\mathbb{R}^{r_M}$ to $\mathbb{R}^{r_Q}$. -/
  coreNet : NeuralNetwork.ANN
  /-- Input dimension compatibility `coreNet.inDim = r_M`. -/
  hIn : coreNet.inDim = r_M
  /-- Output dimension compatibility `coreNet.outDim = r_Q`. -/
  hOut : coreNet.outDim = r_Q
  /-- Affine output shift vector $b_Q \in \mathbb{R}^{d_Q}$. -/
  outputShift : EuclideanSpace ℝ (Fin d_Q)

namespace ProjectedNN

/-- Projected neural network evaluation
$f(m, \mathbf{w}) = \Phi_{r_Q} f_r(V_{r_M}^{\mathsf{T}} m, w) + b_Q$. -/
noncomputable def eval {d_M r_M r_Q d_Q : ℕ} (net : ProjectedNN d_M r_M r_Q d_Q) (act : ℝ → ℝ)
    (m : EuclideanSpace ℝ (Fin d_M)) : EuclideanSpace ℝ (Fin d_Q) :=
  projectedRidgeSurrogate net.inputBasis net.outputBasis net.outputShift
    (fun z ↦ WithLp.toLp 2 (net.coreNet.realizeAt act net.hIn net.hOut z.ofLp)) m

lemma eval_def {d_M r_M r_Q d_Q : ℕ} (net : ProjectedNN d_M r_M r_Q d_Q) (act : ℝ → ℝ) :
    net.eval act = projectedRidgeSurrogate net.inputBasis net.outputBasis net.outputShift
      (fun z ↦ WithLp.toLp 2 (net.coreNet.realizeAt act net.hIn net.hOut z.ofLp)) := by rfl

@[simp, grind =] lemma eval_apply {d_M r_M r_Q d_Q : ℕ} (net : ProjectedNN d_M r_M r_Q d_Q)
    (act : ℝ → ℝ) (m : EuclideanSpace ℝ (Fin d_M)) :
    net.eval act m = net.outputBasis.toEuclideanLin
      (WithLp.toLp 2 (net.coreNet.realizeAt act net.hIn net.hOut
        (net.inputBasisᵀ.toEuclideanLin m).ofLp)) + net.outputShift := by
  rw [eval_def, projectedRidgeSurrogate_apply]

/-- Covariance-preconditioned projected neural network evaluation
$m \mapsto \Phi_{r_Q} f_r(V_{r_M}^{\mathsf{T}} C^{-1} m, w) + b_Q$. -/
noncomputable def evalPrecond {d_M r_M r_Q d_Q : ℕ} (net : ProjectedNN d_M r_M r_Q d_Q)
    (C : Matrix (Fin d_M) (Fin d_M) ℝ) (act : ℝ → ℝ)
    (m : EuclideanSpace ℝ (Fin d_M)) : EuclideanSpace ℝ (Fin d_Q) :=
  precondProjectedRidgeSurrogate C net.inputBasis net.outputBasis net.outputShift
    (fun z ↦ WithLp.toLp 2 (net.coreNet.realizeAt act net.hIn net.hOut z.ofLp)) m

lemma evalPrecond_def {d_M r_M r_Q d_Q : ℕ} (net : ProjectedNN d_M r_M r_Q d_Q)
    (C : Matrix (Fin d_M) (Fin d_M) ℝ) (act : ℝ → ℝ) :
    net.evalPrecond C act = precondProjectedRidgeSurrogate C net.inputBasis net.outputBasis
      net.outputShift
      (fun z ↦ WithLp.toLp 2 (net.coreNet.realizeAt act net.hIn net.hOut z.ofLp)) := by rfl

@[simp, grind =] lemma evalPrecond_apply {d_M r_M r_Q d_Q : ℕ}
    (net : ProjectedNN d_M r_M r_Q d_Q) (C : Matrix (Fin d_M) (Fin d_M) ℝ) (act : ℝ → ℝ)
    (m : EuclideanSpace ℝ (Fin d_M)) :
    net.evalPrecond C act m = net.outputBasis.toEuclideanLin
      (WithLp.toLp 2 (net.coreNet.realizeAt act net.hIn net.hOut
        ((net.inputBasisᵀ * C⁻¹).toEuclideanLin m).ofLp)) + net.outputShift := by
  rw [evalPrecond_def, precondProjectedRidgeSurrogate_apply]

/-- Continuity of `ProjectedNN.eval` for any continuous scalar activation `act`. -/
theorem continuous_eval {d_M r_M r_Q d_Q : ℕ} (net : ProjectedNN d_M r_M r_Q d_Q)
    {act : ℝ → ℝ} (hact : Continuous act) : Continuous (net.eval act) := by
  have hcore : Continuous (fun z : EuclideanSpace ℝ (Fin r_M) ↦
      WithLp.toLp 2 (net.coreNet.realizeAt act net.hIn net.hOut z.ofLp)) :=
    (PiLp.continuous_toLp 2 _).comp
      ((net.coreNet.continuous_realizeAt hact net.hIn net.hOut).comp (PiLp.continuous_ofLp 2 _))
  have hdec : Continuous (outputDecoder net.outputBasis net.outputShift) := by
    rw [outputDecoder_def]
    exact net.outputBasis.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const
  rw [eval_def, projectedRidgeSurrogate_eq_stages]
  exact hdec.comp (hcore.comp (inputEncoder net.inputBasis).continuous)

/-- Trainable scalar parameter count when both $V_{r_M}$ and $(\Phi_{r_Q}, b_Q)$ are fixed. -/
def fixedBasisParamCount {d_M r_M r_Q d_Q : ℕ} (net : ProjectedNN d_M r_M r_Q d_Q) : ℕ :=
  net.coreNet.paramCount

lemma fixedBasisParamCount_def {d_M r_M r_Q d_Q : ℕ} (net : ProjectedNN d_M r_M r_Q d_Q) :
    net.fixedBasisParamCount = net.coreNet.paramCount := by rfl

@[simp, grind =] lemma fixedBasisParamCount_apply {d_M r_M r_Q d_Q : ℕ}
    (net : ProjectedNN d_M r_M r_Q d_Q) : net.fixedBasisParamCount = net.coreNet.paramCount := by
  rfl

/-- Trainable scalar parameter count $d_W = |w| + d_Q$ when $V_{r_M}$ and $\Phi_{r_Q}$ are fixed
while both reduced core weights $w$ and output shift $b_Q \in \mathbb{R}^{d_Q}$ are trained. -/
def trainableOutputParamCount {d_M r_M r_Q d_Q : ℕ} (net : ProjectedNN d_M r_M r_Q d_Q) : ℕ :=
  net.coreNet.paramCount + d_Q

lemma trainableOutputParamCount_def {d_M r_M r_Q d_Q : ℕ} (net : ProjectedNN d_M r_M r_Q d_Q) :
    net.trainableOutputParamCount = net.coreNet.paramCount + d_Q := by rfl

@[simp, grind =] lemma trainableOutputParamCount_apply {d_M r_M r_Q d_Q : ℕ}
    (net : ProjectedNN d_M r_M r_Q d_Q) :
    net.trainableOutputParamCount = net.coreNet.paramCount + d_Q := by rfl

/-- Trainable scalar parameter count $d_W = |w| + d_Q (r_Q + 1)$ when the input projector
$V_{r_M}$ is fixed while both the reduced core weights $w$ and the full affine output layer
$(\Phi_{r_Q}, b_Q) \in \mathbb{R}^{d_Q \times r_Q} \times \mathbb{R}^{d_Q}$ are trained. -/
def fixedInputParamCount {d_M r_M r_Q d_Q : ℕ} (net : ProjectedNN d_M r_M r_Q d_Q) : ℕ :=
  net.coreNet.paramCount + d_Q * (r_Q + 1)

lemma fixedInputParamCount_def {d_M r_M r_Q d_Q : ℕ} (net : ProjectedNN d_M r_M r_Q d_Q) :
    net.fixedInputParamCount = net.coreNet.paramCount + d_Q * (r_Q + 1) := by rfl

@[simp, grind =] lemma fixedInputParamCount_apply {d_M r_M r_Q d_Q : ℕ}
    (net : ProjectedNN d_M r_M r_Q d_Q) :
    net.fixedInputParamCount = net.coreNet.paramCount + d_Q * (r_Q + 1) := by rfl

/-- Retargeting a `ProjectedNN` to a new ambient parameter dimension `d_M'` via `V'`. -/
def retargetInput {d_M d_M' r_M r_Q d_Q : ℕ} (net : ProjectedNN d_M r_M r_Q d_Q)
    (V' : Matrix (Fin d_M') (Fin r_M) ℝ) : ProjectedNN d_M' r_M r_Q d_Q :=
  ⟨V', net.outputBasis, net.coreNet, net.hIn, net.hOut, net.outputShift⟩

@[simp, grind =] lemma coreNet_retargetInput {d_M d_M' r_M r_Q d_Q : ℕ}
    (net : ProjectedNN d_M r_M r_Q d_Q) (V' : Matrix (Fin d_M') (Fin r_M) ℝ) :
    (net.retargetInput V').coreNet = net.coreNet := by rfl

/-- Mesh-dimension independence of `fixedBasisParamCount`. -/
theorem fixedBasisParamCount_retargetInput {d_M d_M' r_M r_Q d_Q : ℕ}
    (net : ProjectedNN d_M r_M r_Q d_Q) (V' : Matrix (Fin d_M') (Fin r_M) ℝ) :
    (net.retargetInput V').fixedBasisParamCount = net.fixedBasisParamCount := by rfl

/-- Mesh-dimension independence of `trainableOutputParamCount`. -/
theorem trainableOutputParamCount_retargetInput {d_M d_M' r_M r_Q d_Q : ℕ}
    (net : ProjectedNN d_M r_M r_Q d_Q) (V' : Matrix (Fin d_M') (Fin r_M) ℝ) :
    (net.retargetInput V').trainableOutputParamCount = net.trainableOutputParamCount := by rfl

/-- Mesh-dimension independence of `fixedInputParamCount` when $V_{r_M}$ is fixed and the output
layer $(\Phi_{r_Q}, b_Q)$ is trained. -/
theorem fixedInputParamCount_retargetInput {d_M d_M' r_M r_Q d_Q : ℕ}
    (net : ProjectedNN d_M r_M r_Q d_Q) (V' : Matrix (Fin d_M') (Fin r_M) ℝ) :
    (net.retargetInput V').fixedInputParamCount = net.fixedInputParamCount := by rfl

/-- Equal core dimension tuples imply equal `fixedBasisParamCount` across arbitrary meshes. -/
theorem fixedBasisParamCount_eq_of_coreDims_eq {d_M₁ d_M₂ r_M r_Q d_Q₁ d_Q₂ : ℕ}
    (net₁ : ProjectedNN d_M₁ r_M r_Q d_Q₁) (net₂ : ProjectedNN d_M₂ r_M r_Q d_Q₂)
    (hdims : net₁.coreNet.dims = net₂.coreNet.dims) :
    net₁.fixedBasisParamCount = net₂.fixedBasisParamCount :=
  NeuralNetwork.ANN.paramCount_eq_of_dims_eq hdims

/-- Equal core dimension tuples and output dimension imply equal `trainableOutputParamCount`. -/
theorem trainableOutputParamCount_eq_of_coreDims_eq {d_M₁ d_M₂ r_M r_Q d_Q : ℕ}
    (net₁ : ProjectedNN d_M₁ r_M r_Q d_Q) (net₂ : ProjectedNN d_M₂ r_M r_Q d_Q)
    (hdims : net₁.coreNet.dims = net₂.coreNet.dims) :
    net₁.trainableOutputParamCount = net₂.trainableOutputParamCount := by
  simp [NeuralNetwork.ANN.paramCount_eq_of_dims_eq hdims]

end ProjectedNN

/-- Full-space feedforward network mapping $\mathbb{R}^{d_M}$ through first hidden width $h_1$. -/
def fullSpaceANN (d_M h₁ : ℕ) {d_Q : ℕ} (head : NeuralNetwork.AffineLayer d_M h₁)
    (tail : NeuralNetwork.ANNChain h₁ d_Q) : NeuralNetwork.ANN :=
  ⟨d_M, d_Q, NeuralNetwork.ANNChain.cons head tail⟩

/-- Total scalar parameter count $h_1 (d_M + 1) + p_{\mathrm{tail}}$ of a full-space network. -/
def fullParamCount (d_M h₁ tailParams : ℕ) : ℕ := h₁ * (d_M + 1) + tailParams

lemma fullParamCount_def (d_M h₁ tailParams : ℕ) :
    fullParamCount d_M h₁ tailParams = h₁ * (d_M + 1) + tailParams := by rfl

@[simp, grind =] lemma paramCount_fullSpaceANN (d_M h₁ : ℕ) {d_Q : ℕ}
    (head : NeuralNetwork.AffineLayer d_M h₁) (tail : NeuralNetwork.ANNChain h₁ d_Q) :
    (fullSpaceANN d_M h₁ head tail).paramCount = fullParamCount d_M h₁ tail.paramCount := by rfl

/-- Strict mesh-dimension growth of full-space networks when $h_1 > 0$ and $d_{M,1} < d_{M,2}$. -/
theorem fullParamCount_strictMono {d_M₁ d_M₂ h₁ tailParams : ℕ} (hh₁ : 0 < h₁)
    (hd : d_M₁ < d_M₂) :
    fullParamCount d_M₁ h₁ tailParams < fullParamCount d_M₂ h₁ tailParams :=
  Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hd) hh₁) tailParams

/-- Strict growth of `(fullSpaceANN d_M h₁ head tail).paramCount` with $d_M$ when $h_1 > 0$. -/
theorem paramCount_fullSpaceANN_lt_of_lt {d_M₁ d_M₂ h₁ d_Q : ℕ} (hh₁ : 0 < h₁)
    (hd : d_M₁ < d_M₂) (head₁ : NeuralNetwork.AffineLayer d_M₁ h₁)
    (head₂ : NeuralNetwork.AffineLayer d_M₂ h₁) (tail : NeuralNetwork.ANNChain h₁ d_Q) :
    (fullSpaceANN d_M₁ h₁ head₁ tail).paramCount <
      (fullSpaceANN d_M₂ h₁ head₂ tail).paramCount :=
  fullParamCount_strictMono hh₁ hd

/-- Coarse-versus-fine mesh parameter comparison for the 2D convection-reaction-diffusion
benchmark ($4225 < 37249$, hidden widths $100$, $d_Q = 100$): full-space parameter counts grow
from $442{,}800$ to $3{,}745{,}200$, while `ProjectedNN` core counts remain invariant. -/
theorem table1_convection_diffusion_param_comparison {r_M r_Q : ℕ}
    (netCoarse : ProjectedNN 4225 r_M r_Q 100) (VFine : Matrix (Fin 37249) (Fin r_M) ℝ) :
    let tail : NeuralNetwork.ANNChain 100 100 :=
      NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 100 100)
        (NeuralNetwork.ANNChain.single (⟨0, 0⟩ : NeuralNetwork.AffineLayer 100 100))
    let fsCoarse := fullSpaceANN 4225 100 ⟨0, 0⟩ tail
    let fsFine := fullSpaceANN 37249 100 ⟨0, 0⟩ tail
    4225 < 37249 ∧ fsCoarse.paramCount = 442800 ∧ fsFine.paramCount = 3745200 ∧
      fsCoarse.paramCount < fsFine.paramCount ∧
      (netCoarse.retargetInput VFine).fixedBasisParamCount = netCoarse.fixedBasisParamCount ∧
      (netCoarse.retargetInput VFine).trainableOutputParamCount =
        netCoarse.trainableOutputParamCount :=
  ⟨by decide, by decide, by decide,
    paramCount_fullSpaceANN_lt_of_lt (by decide) (by decide) _ _ _, rfl, rfl⟩

/-- Coarse-versus-fine mesh parameter comparison for the 2D Helmholtz benchmark
($4225 < 16641$, hidden widths $200$, $d_Q = 200$): full-space parameter counts grow strictly from
$925{,}600$ to $3{,}408{,}800$, while `ProjectedNN` core counts remain invariant. -/
theorem table2_helmholtz_param_comparison {r_M r_Q : ℕ}
    (netCoarse : ProjectedNN 4225 r_M r_Q 200) (VFine : Matrix (Fin 16641) (Fin r_M) ℝ) :
    let tail : NeuralNetwork.ANNChain 200 200 :=
      NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 200 200)
        (NeuralNetwork.ANNChain.single (⟨0, 0⟩ : NeuralNetwork.AffineLayer 200 200))
    let fsCoarse := fullSpaceANN 4225 200 ⟨0, 0⟩ tail
    let fsFine := fullSpaceANN 16641 200 ⟨0, 0⟩ tail
    4225 < 16641 ∧ fsCoarse.paramCount = 925600 ∧ fsFine.paramCount = 3408800 ∧
      fsCoarse.paramCount < fsFine.paramCount ∧
      (netCoarse.retargetInput VFine).fixedBasisParamCount = netCoarse.fixedBasisParamCount ∧
      (netCoarse.retargetInput VFine).trainableOutputParamCount =
        netCoarse.trainableOutputParamCount :=
  ⟨by decide, by decide, by decide,
    paramCount_fullSpaceANN_lt_of_lt (by decide) (by decide) _ _ _, rfl, rfl⟩

/-- Concrete non-trivial two-layer `ProjectedNN 3 2 2 3` with explicit nonzero `AffineLayer`
weights and biases (`ℝ² → ℝ³ → ℝ²` reduced core). -/
noncomputable def exampleMultiLayerProjectedNN : ProjectedNN 3 2 2 3 where
  inputBasis := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  outputBasis := Matrix.of ![![1, 0], ![0, 1], ![1, -1]]
  coreNet := ⟨2, 2, NeuralNetwork.ANNChain.cons
    { weight := Matrix.of ![![1, -1], ![2, 1], ![0, 1]], bias := ![1, 0, -1] }
    (NeuralNetwork.ANNChain.single
      { weight := Matrix.of ![![1, 1, -1], ![0, 2, 1]], bias := ![0, 1] })⟩
  hIn := rfl
  hOut := rfl
  outputShift := WithLp.toLp 2 ![1, -1, 0]

/-- Non-vacuity and nontrivial evaluation witness for `exampleMultiLayerProjectedNN` under ReLU
activation `t ↦ max t 0`: depth `2`, positive widths `[2, 3, 2]`, counts `17` and `20`, and
distinct outputs at `0` and `e₀`. -/
theorem exampleMultiLayerProjectedNN_properties :
    exampleMultiLayerProjectedNN.coreNet.length = 2 ∧
    exampleMultiLayerProjectedNN.coreNet.HasPosDims ∧
    exampleMultiLayerProjectedNN.fixedBasisParamCount = 17 ∧
    exampleMultiLayerProjectedNN.trainableOutputParamCount = 20 ∧
    exampleMultiLayerProjectedNN.eval (fun t ↦ max t 0) 0 ≠
      exampleMultiLayerProjectedNN.eval (fun t ↦ max t 0) (EuclideanSpace.single 0 1) := by
  refine ⟨rfl, by simp [exampleMultiLayerProjectedNN], rfl, rfl, fun heq ↦ ?_⟩
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) heq
  simp [exampleMultiLayerProjectedNN, NeuralNetwork.AffineLayer.eval_def,
    NeuralNetwork.multidimAct_def, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three,
    PiLp.ofLp_single] at h0
  norm_num [Matrix.vecHead, Matrix.vecTail] at h0

/-! ### 2. Empirical Risk, Error Metrics, and Exact $L^2(\nu)$ Population Risk Decomposition -/

private lemma integral_iid_smul_sum {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} (hN : 0 < N) (ν : Measure Ω) [IsProbabilityMeasure ν] {g : Ω → E}
    (hg : Integrable g ν) :
    ∫ s : Fin N → Ω, (N : ℝ)⁻¹ • ∑ i : Fin N, g (s i) ∂(Measure.pi fun _ : Fin N ↦ ν) =
      ∫ m, g m ∂ν := by
  let μN := Measure.pi fun _ : Fin N ↦ ν
  have hint (i : Fin N) : Integrable (fun s : Fin N → Ω ↦ g (s i)) μN :=
    (measurePreserving_eval (μ := fun _ : Fin N ↦ ν) i).integrable_comp_of_integrable hg
  have heq (i : Fin N) : (∫ s : Fin N → Ω, g (s i) ∂μN) = ∫ m, g m ∂ν := by
    have hmp := measurePreserving_eval (μ := fun _ : Fin N ↦ ν) i
    have him := (integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hg.aestronglyMeasurable)).symm
    rwa [hmp.map_eq] at him
  rw [integral_smul, integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_smul]

section EmpiricalMetrics

variable {N d_M d_Q : ℕ}

/-- Empirical least-squares regression risk
$N^{-1} \sum_{i=0}^{N-1} \lVert f(m_i) - q(m_i) \rVert_2^2$. -/
noncomputable def empiricalLeastSquaresRisk (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ‖f (samples i) - q (samples i)‖ ^ 2

lemma empiricalLeastSquaresRisk_def (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    empiricalLeastSquaresRisk samples q f =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖f (samples i) - q (samples i)‖ ^ 2 := by rfl

@[simp, grind =] lemma empiricalLeastSquaresRisk_self
    (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    empiricalLeastSquaresRisk samples q q = 0 := by simp [empiricalLeastSquaresRisk_def]

lemma empiricalLeastSquaresRisk_nonneg (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    0 ≤ empiricalLeastSquaresRisk samples q f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Half-scaled empirical least-squares objective
$(2 N)^{-1} \sum_{i=0}^{N-1} \lVert q(m_i) - f(m_i) \rVert_2^2$. -/
noncomputable def halfEmpiricalRisk (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, ‖q (samples i) - f (samples i)‖ ^ 2

lemma halfEmpiricalRisk_def (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    halfEmpiricalRisk samples q f =
      (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, ‖q (samples i) - f (samples i)‖ ^ 2 := by rfl

/-- Exact scaling relation `halfEmpiricalRisk = 2⁻¹ * empiricalLeastSquaresRisk`. -/
theorem halfEmpiricalRisk_eq_half_empiricalLeastSquaresRisk
    (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    halfEmpiricalRisk samples q f = 2⁻¹ * empiricalLeastSquaresRisk samples q f := by
  rw [halfEmpiricalRisk_def, empiricalLeastSquaresRisk_def, mul_inv, mul_assoc]
  simp_rw [norm_sub_rev (q _) (f _)]

/-- Monte Carlo i.i.d. unbiasedness of `empiricalLeastSquaresRisk` under `Measure.pi`. -/
theorem integral_empiricalLeastSquaresRisk_eq_expectedL2ErrorSq (hN : 0 < N)
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) [IsProbabilityMeasure ν]
    {q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : MemLp q 2 ν) (hf : MemLp f 2 ν) :
    ∫ samples : Fin N → EuclideanSpace ℝ (Fin d_M), empiricalLeastSquaresRisk samples q f
      ∂(Measure.pi fun _ : Fin N ↦ ν) = expectedL2ErrorSq ν q f := by
  have hg : Integrable (fun m ↦ ‖f m - q m‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (hf.sub hq).aestronglyMeasurable).mp (hf.sub hq)
  simpa only [empiricalLeastSquaresRisk_def, smul_eq_mul, expectedL2ErrorSq_def,
    norm_sub_rev (f _) (q _)] using integral_iid_smul_sum hN ν hg

/-- Neural network representation error $\int \lVert f(m) - q_r(m) \rVert_2^2 \, d\nu(m)$ relative
to `condExpRidge ν P q`. -/
noncomputable def representationError (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (P : Matrix (Fin d_M) (Fin d_M) ℝ)
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  ∫ m, ‖f m - condExpRidge ν P q m‖ ^ 2 ∂ν

lemma representationError_def (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (P : Matrix (Fin d_M) (Fin d_M) ℝ)
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    representationError ν P q f = ∫ m, ‖f m - condExpRidge ν P q m‖ ^ 2 ∂ν := by rfl

lemma representationError_nonneg (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (P : Matrix (Fin d_M) (Fin d_M) ℝ)
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    0 ≤ representationError ν P q f := integral_nonneg fun _ ↦ sq_nonneg _

@[simp, grind =] lemma representationError_condExpRidge_self
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) (P : Matrix (Fin d_M) (Fin d_M) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    representationError ν P q (condExpRidge ν P q) = 0 := by simp [representationError_def]

/-- Empirical risk optimization error $|\widehat{\mathcal{R}}(f^\dagger) -
\widehat{\mathcal{R}}(f^*)|$ between an approximate optimizer and a global minimizer. -/
noncomputable def optimizationError (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q f_approx f_opt : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  |empiricalLeastSquaresRisk samples q f_approx - empiricalLeastSquaresRisk samples q f_opt|

lemma optimizationError_def (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q f_approx f_opt : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    optimizationError samples q f_approx f_opt =
      |empiricalLeastSquaresRisk samples q f_approx -
        empiricalLeastSquaresRisk samples q f_opt| := by rfl

@[simp, grind =] lemma optimizationError_self (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    optimizationError samples q f f = 0 := by simp [optimizationError_def]

/-- When `f_opt` minimizes `empiricalLeastSquaresRisk` over `H` containing `f_approx`,
`optimizationError` equals the nonnegative excess empirical risk. -/
theorem optimizationError_eq_sub_of_isMinOn (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    {H : Set (EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))}
    {f_approx f_opt : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hf : f_approx ∈ H) (hmin : IsMinOn (empiricalLeastSquaresRisk samples q) H f_opt) :
    optimizationError samples q f_approx f_opt =
      empiricalLeastSquaresRisk samples q f_approx -
        empiricalLeastSquaresRisk samples q f_opt :=
  abs_of_nonneg (sub_nonneg.mpr (hmin hf))

/-- Triangle bound `empiricalLeastSquaresRisk f_approx ≤ empiricalLeastSquaresRisk f_opt +
optimizationError`. -/
theorem empiricalLeastSquaresRisk_le_add_optimizationError
    (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q f_approx f_opt : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    empiricalLeastSquaresRisk samples q f_approx ≤
      empiricalLeastSquaresRisk samples q f_opt +
        optimizationError samples q f_approx f_opt := by
  rw [optimizationError_def]
  linarith [le_abs_self (empiricalLeastSquaresRisk samples q f_approx -
    empiricalLeastSquaresRisk samples q f_opt)]

/-- Expected pointwise normalized input-output projection error
$\mathbb{E}_\nu[\lVert P_{\mathrm{POD}} q(P_{\mathrm{in}} m) - q(m) \rVert_2 /
\lVert q(m) \rVert_2]$. -/
noncomputable def normalizedProjectionError (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (P_in : Matrix (Fin d_M) (Fin d_M) ℝ) (P_pod : Matrix (Fin d_Q) (Fin d_Q) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  ∫ m, ‖P_pod.toEuclideanLin (q (P_in.toEuclideanLin m)) - q m‖ / ‖q m‖ ∂ν

lemma normalizedProjectionError_def (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (P_in : Matrix (Fin d_M) (Fin d_M) ℝ) (P_pod : Matrix (Fin d_Q) (Fin d_Q) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    normalizedProjectionError ν P_in P_pod q =
      ∫ m, ‖P_pod.toEuclideanLin (q (P_in.toEuclideanLin m)) - q m‖ / ‖q m‖ ∂ν := by rfl

@[simp, grind =] lemma normalizedProjectionError_one_one
    (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    normalizedProjectionError ν 1 1 q = 0 := by simp [normalizedProjectionError_def]

theorem normalizedProjectionError_nonneg (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (P_in : Matrix (Fin d_M) (Fin d_M) ℝ) (P_pod : Matrix (Fin d_Q) (Fin d_Q) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    0 ≤ normalizedProjectionError ν P_in P_pod q :=
  integral_nonneg fun _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- When $\lVert q(m) \rVert_2 \ge c > 0$ $\nu$-almost everywhere on a probability space,
`normalizedProjectionError` is bounded by $c^{-1}$ times the root-mean-square projection error
$\sqrt{\mathbb{E}_\nu[\lVert P_{\mathrm{POD}} q(P_{\mathrm{in}} m) - q(m) \rVert_2^2]}$. -/
theorem normalizedProjectionError_le_of_norm_ge
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) [IsProbabilityMeasure ν]
    {P_in : Matrix (Fin d_M) (Fin d_M) ℝ} {P_pod : Matrix (Fin d_Q) (Fin d_Q) ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} {c : ℝ}
    (hc : 0 < c) (hq_ge : ∀ᵐ m ∂ν, c ≤ ‖q m‖) (hq : MemLp q 2 ν)
    (hq_in : MemLp (fun m ↦ q (P_in.toEuclideanLin m)) 2 ν) :
    normalizedProjectionError ν P_in P_pod q ≤
      c⁻¹ * Real.sqrt (expectedL2ErrorSq ν q
        (fun m ↦ P_pod.toEuclideanLin (q (P_in.toEuclideanLin m)))) := by
  let f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q) :=
    fun m ↦ P_pod.toEuclideanLin (q (P_in.toEuclideanLin m))
  have hf : MemLp f 2 ν :=
    P_pod.toEuclideanLin.toContinuousLinearMap.comp_memLp' hq_in
  have hδ : MemLp (fun m ↦ f m - q m) 2 ν := hf.sub hq
  have hδ_int : Integrable (fun m ↦ ‖f m - q m‖) ν :=
    (hδ.integrable one_le_two).norm
  have hδ_sq_int : Integrable (fun m ↦ ‖f m - q m‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hδ.aestronglyMeasurable).mp hδ
  have hquot_aesm : AEStronglyMeasurable (fun m ↦ ‖f m - q m‖ / ‖q m‖) ν :=
    (hδ.aestronglyMeasurable.norm.aemeasurable.div
      hq.aestronglyMeasurable.norm.aemeasurable).aestronglyMeasurable
  have hquot_le : ∀ᵐ m ∂ν, ‖f m - q m‖ / ‖q m‖ ≤ c⁻¹ * ‖f m - q m‖ := by
    filter_upwards [hq_ge] with m hm
    rw [← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hc hm
  have hquot_int : Integrable (fun m ↦ ‖f m - q m‖ / ‖q m‖) ν :=
    (hδ_int.const_mul c⁻¹).mono' hquot_aesm
      (hquot_le.mono fun m hm ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact hm)
  have hint_le : normalizedProjectionError ν P_in P_pod q ≤ c⁻¹ * ∫ m, ‖f m - q m‖ ∂ν := by
    rw [normalizedProjectionError_def, ← integral_const_mul]
    exact integral_mono_ae hquot_int (hδ_int.const_mul c⁻¹) hquot_le
  let μ := ∫ m, ‖f m - q m‖ ∂ν
  have hμ_nonneg : 0 ≤ μ := integral_nonneg fun _ ↦ norm_nonneg _
  have hcs_sq : μ ^ 2 ≤ ∫ m, ‖f m - q m‖ ^ 2 ∂ν := by
    have hvar_nonneg : 0 ≤ ∫ m, (‖f m - q m‖ - μ) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
    have hvar_eq : ∫ m, (‖f m - q m‖ - μ) ^ 2 ∂ν = (∫ m, ‖f m - q m‖ ^ 2 ∂ν) - μ ^ 2 := by
      calc
        ∫ m, (‖f m - q m‖ - μ) ^ 2 ∂ν
          = ∫ m, ((‖f m - q m‖ ^ 2 - 2 * μ * ‖f m - q m‖) + μ ^ 2) ∂ν :=
            integral_congr_ae (Filter.Eventually.of_forall fun m ↦ by ring)
        _ = (∫ m, (‖f m - q m‖ ^ 2 - 2 * μ * ‖f m - q m‖) ∂ν) + ∫ _, μ ^ 2 ∂ν :=
            integral_add (hδ_sq_int.sub (hδ_int.const_mul (2 * μ))) (integrable_const (μ ^ 2))
        _ = ((∫ m, ‖f m - q m‖ ^ 2 ∂ν) - ∫ m, 2 * μ * ‖f m - q m‖ ∂ν) + μ ^ 2 := by
            rw [integral_sub hδ_sq_int (hδ_int.const_mul (2 * μ)), integral_const, probReal_univ,
              one_smul]
        _ = (∫ m, ‖f m - q m‖ ^ 2 ∂ν) - μ ^ 2 := by
            rw [integral_const_mul]
            change (∫ m, ‖f m - q m‖ ^ 2 ∂ν) - 2 * μ * μ + μ ^ 2 = _
            ring
    linarith
  have hnorm_symm : ∫ m, ‖f m - q m‖ ^ 2 ∂ν = expectedL2ErrorSq ν q f := by
    rw [expectedL2ErrorSq_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun m ↦ by dsimp only; rw [norm_sub_rev])
  refine hint_le.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc.le))
  change μ ≤ _
  rw [← hnorm_symm, ← Real.sqrt_sq hμ_nonneg]
  exact Real.sqrt_le_sqrt hcs_sq

/-- Relative $\ell^2$ testing error
$\sqrt{(\sum_i \lVert q(m_i) - f(m_i) \rVert_2^2) / (\sum_i \lVert q(m_i) \rVert_2^2)}$. -/
noncomputable def relativeTestError (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  Real.sqrt ((∑ i : Fin N, ‖q (samples i) - f (samples i)‖ ^ 2) /
    (∑ i : Fin N, ‖q (samples i)‖ ^ 2))

lemma relativeTestError_def (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    relativeTestError samples q f =
      Real.sqrt ((∑ i : Fin N, ‖q (samples i) - f (samples i)‖ ^ 2) /
        (∑ i : Fin N, ‖q (samples i)‖ ^ 2)) := by rfl

@[simp, grind =] lemma relativeTestError_self (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    relativeTestError samples q q = 0 := by simp [relativeTestError_def]

/-- Squared relative test error under positive output signal energy
$0 < \sum_i \lVert q(m_i) \rVert_2^2$ and $0 < N$. -/
theorem relativeTestError_sq_eq_div_empiricalLeastSquaresRisk (hN : 0 < N)
    {samples : Fin N → EuclideanSpace ℝ (Fin d_M)}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq_pos : 0 < ∑ i : Fin N, ‖q (samples i)‖ ^ 2)
    (f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    relativeTestError samples q f ^ 2 =
      empiricalLeastSquaresRisk samples q f / empiricalLeastSquaresRisk samples q 0 := by
  have hnum_nn : 0 ≤ ∑ i : Fin N, ‖q (samples i) - f (samples i)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hN_ne : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [relativeTestError_def, Real.sq_sqrt (div_nonneg hnum_nn hq_pos.le),
    empiricalLeastSquaresRisk_def, empiricalLeastSquaresRisk_def, mul_div_mul_left _ _ hN_ne]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · rw [norm_sub_rev]
  · simp

/-- Percentage generalization accuracy $100 (1 - \mathrm{relativeTestError})$. -/
noncomputable def percentageAccuracy (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  100 * (1 - relativeTestError samples q f)

lemma percentageAccuracy_def (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    percentageAccuracy samples q f = 100 * (1 - relativeTestError samples q f) := by rfl

theorem percentageAccuracy_le_100 (samples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    percentageAccuracy samples q f ≤ 100 := by
  rw [percentageAccuracy_def, relativeTestError_def]; linarith [Real.sqrt_nonneg
    ((∑ i : Fin N, ‖q (samples i) - f (samples i)‖ ^ 2) / ∑ i : Fin N, ‖q (samples i)‖ ^ 2)]

/-- Under positive output signal energy $0 < \sum_i \lVert q(m_i) \rVert_2^2$, a surrogate attains
`percentageAccuracy = 100` if and only if it matches `q` on every test sample. -/
theorem percentageAccuracy_eq_100_iff {samples : Fin N → EuclideanSpace ℝ (Fin d_M)}
    {q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq_pos : 0 < ∑ i : Fin N, ‖q (samples i)‖ ^ 2) :
    percentageAccuracy samples q f = 100 ↔ ∀ i : Fin N, f (samples i) = q (samples i) := by
  have hnum_nn : 0 ≤ ∑ i : Fin N, ‖q (samples i) - f (samples i)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [percentageAccuracy_def]
  refine ⟨fun hacc i ↦ ?_, fun heq ↦ ?_⟩
  · have hrel : relativeTestError samples q f = 0 := by linarith
    rw [relativeTestError_def, Real.sqrt_eq_zero (div_nonneg hnum_nn hq_pos.le),
      div_eq_zero_iff] at hrel
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      (hrel.resolve_right hq_pos.ne')
    exact (sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))))).symm
  · have hrel : relativeTestError samples q f = 0 := by simp [relativeTestError_def, heq]
    linarith

end EmpiricalMetrics

/-- Active-subspace invariance $f(P_{r_M} m) = f(m)$ of covariance-preconditioned projected
surrogates for any $C^{-1}$-orthonormal generalized eigenbasis $V$ and $r_M \le d_M$. -/
theorem precondProjectedRidgeSurrogate_comp_activeSubspaceProjector {d_M r_M r_Q d_Q : ℕ}
    {H_GN C V : Matrix (Fin d_M) (Fin d_M) ℝ} {lam : Fin d_M → ℝ}
    (hAS : IsActiveSubspaceEigenbasis H_GN C V lam) (hr_M : r_M ≤ d_M)
    (Φ_r : Matrix (Fin d_Q) (Fin r_Q) ℝ) (b_Q : EuclideanSpace ℝ (Fin d_Q))
    (f_r : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    precondProjectedRidgeSurrogate C (basisPrefix V hr_M) Φ_r b_Q f_r
      ((activeSubspaceProjector C (basisPrefix V hr_M)).toEuclideanLin m) =
      precondProjectedRidgeSurrogate C (basisPrefix V hr_M) Φ_r b_Q f_r m := by
  let V_r := basisPrefix V hr_M
  have hVtCV : Vᵀ * C⁻¹ * V = 1 := (isActiveSubspaceEigenbasis_iff.mp hAS).1
  have hVr_orth : V_rᵀ * C⁻¹ * V_r = 1 := by
    ext i j
    simpa [V_r, basisPrefix_def, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using
      congr_fun (congr_fun hVtCV (Fin.castLE hr_M i)) (Fin.castLE hr_M j)
  have hmat : (V_rᵀ * C⁻¹) * activeSubspaceProjector C V_r = V_rᵀ * C⁻¹ := by
    rw [activeSubspaceProjector_def]
    calc (V_rᵀ * C⁻¹) * (V_r * V_rᵀ * C⁻¹)
        = (V_rᵀ * C⁻¹ * V_r) * (V_rᵀ * C⁻¹) := by simp only [Matrix.mul_assoc]
      _ = V_rᵀ * C⁻¹ := by rw [hVr_orth, Matrix.one_mul]
  have hcoord : (V_rᵀ * C⁻¹).toEuclideanLin ((activeSubspaceProjector C V_r).toEuclideanLin m) =
      (V_rᵀ * C⁻¹).toEuclideanLin m := by
    rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hmat]
  simp only [precondProjectedRidgeSurrogate_apply, V_r, hcoord]

private lemma integrable_real_inner_of_memLp_local {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : α → E}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : Integrable (fun x ↦ inner ℝ (u x) (v x)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hu.toLp u) (hv.toLp v)).congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hux hvx; rw [hux, hvx]

/-- Exact $L^2(\nu)$ population risk Pythagorean decomposition under $\nu = \mathcal{N}(m_0, C)$:
the expected squared error of any square-integrable covariance-preconditioned projected surrogate
splits orthogonally into conditional-expectation projection error plus `representationError`. -/
theorem expectedL2ErrorSq_eq_add_representationError {d_M r_M r_Q d_Q : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin d_M)} {H_GN C V : Matrix (Fin d_M) (Fin d_M) ℝ}
    {lam : Fin d_M → ℝ} (hC : C.PosDef)
    (hAS : IsActiveSubspaceEigenbasis H_GN C V lam) (hr_M : r_M ≤ d_M)
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    {Φ_r : Matrix (Fin d_Q) (Fin r_Q) ℝ} {b_Q : EuclideanSpace ℝ (Fin d_Q)}
    {f_r : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q)}
    (hq : MemLp q 2 (multivariateGaussian m₀ C))
    (hf : MemLp (precondProjectedRidgeSurrogate C (basisPrefix V hr_M) Φ_r b_Q f_r) 2
      (multivariateGaussian m₀ C)) :
    let ν := multivariateGaussian m₀ C
    let P_r := activeSubspaceProjector C (basisPrefix V hr_M)
    let f := precondProjectedRidgeSurrogate C (basisPrefix V hr_M) Φ_r b_Q f_r
    expectedL2ErrorSq ν q f =
      expectedL2ErrorSq ν q (condExpRidge ν P_r q) + representationError ν P_r q f := by
  intro ν P_r f
  have hP : ActiveSubspace.IsCovOrthogonalProj C P_r :=
    hAS.isCovOrthogonalProj_activeSubspaceProjector hC hr_M
  have hP_idem : P_r * P_r = P_r := (ActiveSubspace.isCovOrthogonalProj_iff.mp hP).1
  let q_r := condExpRidge ν P_r q
  have hq_r : MemLp q_r 2 ν := by
    simpa only [q_r, condExpRidge_def] using
      ActiveSubspace.memLp_two_gaussianSubspaceCondExp hC.posSemidef hP hq
  let d : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q) := fun z ↦ q_r z - f z
  have hd_proj (m : EuclideanSpace ℝ (Fin d_M)) : d (P_r.toEuclideanLin m) = q_r m - f m := by
    have hqr_proj : q_r (P_r.toEuclideanLin m) = q_r m := by
      simpa only [q_r, condExpRidge_apply] using
        ActiveSubspace.gaussianSubspaceCondExp_toEuclideanLin ν hP_idem q m
    have hf_proj := precondProjectedRidgeSurrogate_comp_activeSubspaceProjector hAS hr_M Φ_r b_Q
      f_r m
    simp only [d, f, P_r, hqr_proj, hf_proj]
  have hd_mem : MemLp (fun m ↦ d (P_r.toEuclideanLin m)) 2 ν := by
    simp_rw [hd_proj]; exact hq_r.sub hf
  have herr_mem : MemLp (fun m ↦ q m - q_r m) 2 ν := hq.sub hq_r
  have herr_int : Integrable (fun m ↦ ‖q m - q_r m‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm herr_mem.aestronglyMeasurable).mp herr_mem
  have hd_int : Integrable (fun m ↦ ‖f m - q_r m‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (hf.sub hq_r).aestronglyMeasurable).mp (hf.sub hq_r)
  have hcross_int : Integrable (fun m ↦ 2 * inner ℝ (q m - q_r m) (d (P_r.toEuclideanLin m))) ν :=
    (integrable_real_inner_of_memLp_local herr_mem hd_mem).const_mul 2
  have hsum12_int : Integrable
      (fun m ↦ ‖q m - q_r m‖ ^ 2 + 2 * inner ℝ (q m - q_r m) (d (P_r.toEuclideanLin m))) ν :=
    herr_int.add hcross_int
  have horth : ∫ m, inner ℝ (q m - q_r m) (d (P_r.toEuclideanLin m)) ∂ν = 0 := by
    simpa only [q_r, condExpRidge_apply] using
      ActiveSubspace.integral_inner_sub_gaussianSubspaceCondExp_eq_zero hC.posSemidef hP hq hd_mem
  have hpt (m : EuclideanSpace ℝ (Fin d_M)) : ‖q m - f m‖ ^ 2 =
      (‖q m - q_r m‖ ^ 2 + 2 * inner ℝ (q m - q_r m) (d (P_r.toEuclideanLin m))) +
        ‖f m - q_r m‖ ^ 2 := by
    rw [show q m - f m = (q m - q_r m) + d (P_r.toEuclideanLin m) by rw [hd_proj]; abel,
      norm_add_sq_real, show ‖d (P_r.toEuclideanLin m)‖ = ‖f m - q_r m‖ by
        rw [hd_proj, norm_sub_rev]]
  rw [expectedL2ErrorSq_def, expectedL2ErrorSq_def, representationError_def]
  simp_rw [hpt]
  rw [integral_add hsum12_int hd_int, integral_add herr_int hcross_int,
    integral_const_mul, horth, mul_zero, add_zero]

private lemma inner_toEuclideanLin_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin n)) :
    inner ℝ y (M.toEuclideanLin w) = inner ℝ (Mᵀ.toEuclideanLin y) w := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_sq_sub_orthonormalCols_apply {d_Q r_Q : ℕ}
    {Φ_r : Matrix (Fin d_Q) (Fin r_Q) ℝ} (hΦ : Φ_rᵀ * Φ_r = 1)
    (y : EuclideanSpace ℝ (Fin d_Q)) (z : EuclideanSpace ℝ (Fin r_Q)) :
    ‖Φ_r.toEuclideanLin z - y‖ ^ 2 =
      ‖y - (Φ_r * Φ_rᵀ).toEuclideanLin y‖ ^ 2 + ‖Φ_rᵀ.toEuclideanLin y - z‖ ^ 2 := by
  let w : EuclideanSpace ℝ (Fin r_Q) := Φ_rᵀ.toEuclideanLin y - z
  have hproj : (Φ_r * Φ_rᵀ).toEuclideanLin y - Φ_r.toEuclideanLin z = Φ_r.toEuclideanLin w := by
    simp only [w, map_sub, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hsplit : y - Φ_r.toEuclideanLin z =
      (y - (Φ_r * Φ_rᵀ).toEuclideanLin y) + Φ_r.toEuclideanLin w := by rw [← hproj]; abel
  have horth : inner ℝ (y - (Φ_r * Φ_rᵀ).toEuclideanLin y) (Φ_r.toEuclideanLin w) = 0 := by
    rw [inner_toEuclideanLin_left, map_sub]
    have hmul : Φ_rᵀ.toEuclideanLin ((Φ_r * Φ_rᵀ).toEuclideanLin y) = Φ_rᵀ.toEuclideanLin y := by
      simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        ← Matrix.mul_assoc, hΦ, Matrix.one_mul]
    rw [hmul, sub_self, inner_zero_left]
  have hiso : ‖Φ_r.toEuclideanLin w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left]
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      hΦ, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [norm_sub_rev (Φ_r.toEuclideanLin z) y, hsplit, norm_add_sq_real, horth, mul_zero,
    add_zero, hiso]

/-- Three-way orthogonal $L^2(\nu)$ population risk decomposition: when
$\Phi_{r_Q}^{\mathsf{T}} \Phi_{r_Q} = I_{r_Q}$ and $b_Q = 0$, expected squared error splits into
input-subspace error, output-POD truncation error on $q_{r_M}$, and latent regression error. -/
theorem expectedL2ErrorSq_eq_three_way_orthogonal_decomp {d_M r_M r_Q d_Q : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin d_M)} {H_GN C V : Matrix (Fin d_M) (Fin d_M) ℝ}
    {lam : Fin d_M → ℝ} (hC : C.PosDef)
    (hAS : IsActiveSubspaceEigenbasis H_GN C V lam) (hr_M : r_M ≤ d_M)
    {Φ_r : Matrix (Fin d_Q) (Fin r_Q) ℝ} (hΦ : Φ_rᵀ * Φ_r = 1)
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    {f_r : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q)}
    (hq : MemLp q 2 (multivariateGaussian m₀ C))
    (hf : MemLp (precondProjectedRidgeSurrogate C (basisPrefix V hr_M) Φ_r 0 f_r) 2
      (multivariateGaussian m₀ C)) :
    let ν := multivariateGaussian m₀ C
    let V_r := basisPrefix V hr_M
    let P_r := activeSubspaceProjector C V_r
    let q_r := condExpRidge ν P_r q
    let f := precondProjectedRidgeSurrogate C V_r Φ_r 0 f_r
    expectedL2ErrorSq ν q f =
      expectedL2ErrorSq ν q q_r +
        (∫ m, ‖q_r m - (Φ_r * Φ_rᵀ).toEuclideanLin (q_r m)‖ ^ 2 ∂ν) +
        (∫ m, ‖Φ_rᵀ.toEuclideanLin (q_r m) - f_r ((V_rᵀ * C⁻¹).toEuclideanLin m)‖ ^ 2 ∂ν) := by
  intro ν V_r P_r q_r f
  have hpyth := expectedL2ErrorSq_eq_add_representationError hC hAS hr_M hq hf
  have hP : ActiveSubspace.IsCovOrthogonalProj C P_r :=
    hAS.isCovOrthogonalProj_activeSubspaceProjector hC hr_M
  have hq_r : MemLp q_r 2 ν := by
    simpa only [q_r, condExpRidge_def] using
      ActiveSubspace.memLp_two_gaussianSubspaceCondExp hC.posSemidef hP hq
  let L_perp := (1 - Φ_r * Φ_rᵀ).toEuclideanLin.toContinuousLinearMap
  have hperp_mem : MemLp (fun m ↦ q_r m - (Φ_r * Φ_rᵀ).toEuclideanLin (q_r m)) 2 ν := by
    have heq : (fun m ↦ q_r m - (Φ_r * Φ_rᵀ).toEuclideanLin (q_r m)) =
        fun m ↦ L_perp (q_r m) := by funext m; simp [L_perp, Matrix.toEuclideanLin]
    rw [heq]; exact L_perp.comp_memLp' hq_r
  have hperp_int : Integrable (fun m ↦ ‖q_r m - (Φ_r * Φ_rᵀ).toEuclideanLin (q_r m)‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hperp_mem.aestronglyMeasurable).mp hperp_mem
  let L_lat := Φ_rᵀ.toEuclideanLin.toContinuousLinearMap
  have hlat_mem :
      MemLp (fun m ↦ Φ_rᵀ.toEuclideanLin (q_r m) - f_r ((V_rᵀ * C⁻¹).toEuclideanLin m)) 2 ν := by
    have heq : (fun m ↦ Φ_rᵀ.toEuclideanLin (q_r m) - f_r ((V_rᵀ * C⁻¹).toEuclideanLin m)) =
        fun m ↦ L_lat (q_r m - f m) := by
      funext m
      have hpull : Φ_rᵀ.toEuclideanLin (f m) = f_r ((V_rᵀ * C⁻¹).toEuclideanLin m) := by
        simp only [f, precondProjectedRidgeSurrogate_apply, add_zero, Matrix.toEuclideanLin,
          ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hΦ, Matrix.toLpLin_one,
          LinearMap.id_apply]
      simp only [L_lat, LinearMap.coe_toContinuousLinearMap', map_sub, hpull]
    rw [heq]; exact L_lat.comp_memLp' (hq_r.sub hf)
  have hlat_int : Integrable
      (fun m ↦ ‖Φ_rᵀ.toEuclideanLin (q_r m) - f_r ((V_rᵀ * C⁻¹).toEuclideanLin m)‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hlat_mem.aestronglyMeasurable).mp hlat_mem
  have hrep : representationError ν P_r q f =
      (∫ m, ‖q_r m - (Φ_r * Φ_rᵀ).toEuclideanLin (q_r m)‖ ^ 2 ∂ν) +
        (∫ m, ‖Φ_rᵀ.toEuclideanLin (q_r m) - f_r ((V_rᵀ * C⁻¹).toEuclideanLin m)‖ ^ 2 ∂ν) := by
    rw [representationError_def, ← integral_add hperp_int hlat_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun m ↦ ?_)
    simpa only [f, precondProjectedRidgeSurrogate_apply, add_zero] using
      norm_sq_sub_orthonormalCols_apply hΦ (q_r m) (f_r ((V_rᵀ * C⁻¹).toEuclideanLin m))
  change expectedL2ErrorSq ν q f = _
  rw [hpyth, hrep, add_assoc]

/-! ### 3. Snapshot POD, Matrix-Free Gauss-Newton Actions, and HMT Randomized Bounds -/

/-- Method-of-snapshots empirical POD correlation matrix
$N^{-1} \sum_{s=0}^{N-1} q_s q_s^{\mathsf{T}} \in \mathbb{R}^{d_Q \times d_Q}$. -/
noncomputable def snapshotPODMatrix {N d_Q : ℕ}
    (qSamples : Fin N → EuclideanSpace ℝ (Fin d_Q)) : Matrix (Fin d_Q) (Fin d_Q) ℝ :=
  (N : ℝ)⁻¹ • ∑ s : Fin N, Matrix.of fun i j ↦ (qSamples s).ofLp i * (qSamples s).ofLp j

lemma snapshotPODMatrix_def {N d_Q : ℕ} (qSamples : Fin N → EuclideanSpace ℝ (Fin d_Q)) :
    snapshotPODMatrix qSamples =
      (N : ℝ)⁻¹ • ∑ s : Fin N,
        Matrix.of fun i j ↦ (qSamples s).ofLp i * (qSamples s).ofLp j := by rfl

@[simp, grind =] lemma snapshotPODMatrix_apply {N d_Q : ℕ}
    (qSamples : Fin N → EuclideanSpace ℝ (Fin d_Q)) (i j : Fin d_Q) :
    snapshotPODMatrix qSamples i j =
      (N : ℝ)⁻¹ * ∑ s : Fin N, (qSamples s).ofLp i * (qSamples s).ofLp j := by
  simp [snapshotPODMatrix_def, Matrix.sum_apply]

/-- Operator equivalence between `(snapshotPODMatrix qSamples).toEuclideanLin` and the canonical
Hilbert-space `ReducedOrder.snapshotPodOperator`. -/
@[simp, grind =] theorem toEuclideanLin_snapshotPODMatrix_apply {N d_Q : ℕ}
    (qSamples : Fin N → EuclideanSpace ℝ (Fin d_Q)) (v : EuclideanSpace ℝ (Fin d_Q)) :
    (snapshotPODMatrix qSamples).toEuclideanLin v =
      ReducedOrder.snapshotPodOperator qSamples v := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, snapshotPODMatrix_apply,
    ReducedOrder.snapshotPodOperator_def, WithLp.ofLp_smul, WithLp.ofLp_sum,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Symmetry of the empirical `snapshotPODMatrix`. -/
theorem isSymm_snapshotPODMatrix {N d_Q : ℕ}
    (qSamples : Fin N → EuclideanSpace ℝ (Fin d_Q)) : (snapshotPODMatrix qSamples).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, snapshotPODMatrix_apply, mul_comm]

/-- Positive semidefiniteness of `snapshotPODMatrix` for any snapshot ensemble. -/
theorem posSemidef_snapshotPODMatrix {N d_Q : ℕ}
    (qSamples : Fin N → EuclideanSpace ℝ (Fin d_Q)) : (snapshotPODMatrix qSamples).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian] using (isSymm_snapshotPODMatrix qSamples).eq, fun u ↦ ?_⟩
  rw [star_trivial, snapshotPODMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.sum_mulVec, dotProduct_sum]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun s _ ↦ ?_)
  have hterm :
      dotProduct u ((Matrix.of fun i j ↦ (qSamples s).ofLp i * (qSamples s).ofLp j) *ᵥ u) =
        (∑ i : Fin d_Q, u i * (qSamples s).ofLp i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sq]; rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hterm]; exact sq_nonneg _

/-- Entrywise Monte Carlo i.i.d. unbiasedness of `snapshotPODMatrix` under `Measure.pi`. -/
theorem integral_snapshotPODMatrix_apply {α : Type*} [MeasurableSpace α] {N d_Q : ℕ} (hN : 0 < N)
    (ν : Measure α) [IsProbabilityMeasure ν] {q : α → EuclideanSpace ℝ (Fin d_Q)}
    (hq : MemLp q 2 ν) (i j : Fin d_Q) :
    ∫ mSamples : Fin N → α, snapshotPODMatrix (fun s ↦ q (mSamples s)) i j
      ∂(Measure.pi fun _ : Fin N ↦ ν) = outputCorrelationMatrix ν q i j := by
  have hentry : Integrable (fun m ↦ (q m).ofLp i * (q m).ofLp j) ν :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hq).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hq)
  simpa only [snapshotPODMatrix_apply, smul_eq_mul, outputCorrelationMatrix_apply] using
    integral_iid_smul_sum hN ν hentry

/-- Matrix-level Monte Carlo i.i.d. unbiasedness of `snapshotPODMatrix` matching
`outputCorrelationMatrix ν q`. -/
theorem integral_snapshotPODMatrix_eq_outputCorrelationMatrix {α : Type*} [MeasurableSpace α]
    {N d_Q : ℕ} (hN : 0 < N) (ν : Measure α) [IsProbabilityMeasure ν]
    {q : α → EuclideanSpace ℝ (Fin d_Q)} (hq : MemLp q 2 ν) :
    (Matrix.of fun i j ↦ ∫ mSamples : Fin N → α, snapshotPODMatrix (fun s ↦ q (mSamples s)) i j
      ∂(Measure.pi fun _ : Fin N ↦ ν)) = outputCorrelationMatrix ν q := by
  ext i j; exact integral_snapshotPODMatrix_apply hN ν hq i j

/-- Matrix-free Monte Carlo Gauss-Newton operator action
$N^{-1} \sum_{s=0}^{N-1} \nabla q(m_s)^{\mathsf{T}} \nabla q(m_s) \omega_M$. -/
noncomputable def empiricalGaussNewtonAction {N d_M d_Q : ℕ}
    (mSamples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (ω_M : EuclideanSpace ℝ (Fin d_M)) : EuclideanSpace ℝ (Fin d_M) :=
  (N : ℝ)⁻¹ • ∑ s : Fin N,
    ((clmMatrix (fderiv ℝ q (mSamples s)))ᵀ *
      clmMatrix (fderiv ℝ q (mSamples s))).toEuclideanLin ω_M

lemma empiricalGaussNewtonAction_def {N d_M d_Q : ℕ}
    (mSamples : Fin N → EuclideanSpace ℝ (Fin d_M))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (ω_M : EuclideanSpace ℝ (Fin d_M)) :
    empiricalGaussNewtonAction mSamples q ω_M =
      (N : ℝ)⁻¹ • ∑ s : Fin N,
        ((clmMatrix (fderiv ℝ q (mSamples s)))ᵀ *
          clmMatrix (fderiv ℝ q (mSamples s))).toEuclideanLin ω_M := by rfl

private lemma integrable_gn_entry_local {d_M d_Q : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : ContDiff ℝ 1 q) (hdq : MemLp (fun m ↦ ‖fderiv ℝ q m‖) 2 ν) (i j : Fin d_M) :
    Integrable (fun m ↦ ((clmMatrix (fderiv ℝ q m))ᵀ * clmMatrix (fderiv ℝ q m)) i j) ν := by
  have hcol (l : Fin d_M) : MemLp (fun m ↦ fderiv ℝ q m (EuclideanSpace.single l 1)) 2 ν := by
    refine hdq.mono' ((hq.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).aestronglyMeasurable (Filter.Eventually.of_forall fun m ↦ ?_)
    have hle := (fderiv ℝ q m).le_opNorm (EuclideanSpace.single l (1 : ℝ))
    have h1 : ‖EuclideanSpace.single l (1 : ℝ)‖ = 1 := by
      rw [← EuclideanSpace.basisFun_apply]
      exact (EuclideanSpace.basisFun (Fin d_M) ℝ).orthonormal.1 l
    linarith [h1 ▸ hle]
  have heq : (fun m ↦ ((clmMatrix (fderiv ℝ q m))ᵀ * clmMatrix (fderiv ℝ q m)) i j) =
      fun m ↦ inner ℝ (fderiv ℝ q m (EuclideanSpace.single j 1))
        (fderiv ℝ q m (EuclideanSpace.single i 1)) := by
    funext m; simp [Matrix.mul_apply, PiLp.inner_apply]
  rw [heq]; exact integrable_real_inner_of_memLp_local (hcol j) (hcol i)

/-- Monte Carlo i.i.d. unbiasedness of `empiricalGaussNewtonAction` under `Measure.pi`. -/
theorem integral_empiricalGaussNewtonAction_eq_gaussNewtonHessian {N d_M d_Q : ℕ} (hN : 0 < N)
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) [IsProbabilityMeasure ν]
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : ContDiff ℝ 1 q) (hdq : MemLp (fun m ↦ ‖fderiv ℝ q m‖) 2 ν)
    (ω_M : EuclideanSpace ℝ (Fin d_M)) :
    ∫ mSamples : Fin N → EuclideanSpace ℝ (Fin d_M),
      empiricalGaussNewtonAction mSamples q ω_M ∂(Measure.pi fun _ : Fin N ↦ ν) =
      (gaussNewtonHessian ν q).toEuclideanLin ω_M := by
  let g : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_M) :=
    fun m ↦ ((clmMatrix (fderiv ℝ q m))ᵀ * clmMatrix (fderiv ℝ q m)).toEuclideanLin ω_M
  have hg_coord (i : Fin d_M) (m : EuclideanSpace ℝ (Fin d_M)) : (g m).ofLp i =
      ∑ j : Fin d_M,
        ((clmMatrix (fderiv ℝ q m))ᵀ * clmMatrix (fderiv ℝ q m)) i j * ω_M.ofLp j := by
    simp only [g, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hg_int : Integrable g ν := by
    have hdecomp : g = fun m ↦ ∑ i : Fin d_M, (g m).ofLp i • EuclideanSpace.single i 1 := by
      funext m; ext i; simp [Finset.sum_apply, PiLp.ofLp_single, Pi.single_apply]
    rw [hdecomp]; refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    simp_rw [hg_coord i]
    exact (integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_gn_entry_local hq hdq i j).mul_const (ω_M.ofLp j)).smul_const _
  rw [show (∫ s, empiricalGaussNewtonAction s q ω_M ∂(Measure.pi fun _ : Fin N ↦ ν)) =
      ∫ m, g m ∂ν from integral_iid_smul_sum hN ν hg_int]
  ext i
  have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hg_int).symm
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ m, g m ∂ν) = _
  rw [hproj, show (fun m ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) (g m)) = fun m ↦ (g m).ofLp i by
    funext m; simp [EuclideanSpace.proj, PiLp.proj_apply]]
  simp_rw [hg_coord i]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    (integrable_gn_entry_local hq hdq i j).mul_const (ω_M.ofLp j)]
  simp only [integral_mul_const, ← gaussNewtonHessian_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Matrix-free implicit-PDE adjoint Gauss-Newton bridge expressing each sample term of
`empiricalGaussNewtonAction` via `gaussNewtonMatrix_parametricOutputMap`. -/
theorem empiricalGaussNewtonAction_parametricOutputMap {N d_U d_M d_Q : ℕ}
    {q_state : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q)}
    {R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U)}
    {u : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U)}
    (mSamples : Fin N → EuclideanSpace ℝ (Fin d_M)) (hsol : IsImplicitPDESolution R u)
    (hR : ∀ s, DifferentiableAt ℝ (Function.uncurry R) (u (mSamples s), mSamples s))
    (hu : ∀ s, DifferentiableAt ℝ u (mSamples s))
    (hq : ∀ s, DifferentiableAt ℝ q_state (u (mSamples s)))
    (hA : ∀ s, IsUnit (stateJacobian R (u (mSamples s)) (mSamples s)))
    (ω_M : EuclideanSpace ℝ (Fin d_M)) :
    empiricalGaussNewtonAction mSamples (parametricOutputMap q_state u) ω_M =
      (N : ℝ)⁻¹ • ∑ s : Fin N,
        (let A_s := stateJacobian R (u (mSamples s)) (mSamples s)
         let B_s := outputStateJacobian q_state (u (mSamples s))
         let C_s := paramResidualJacobian R (u (mSamples s)) (mSamples s)
         (C_sᵀ * (A_s⁻¹)ᵀ * B_sᵀ * B_s * A_s⁻¹ * C_s).toEuclideanLin ω_M) := by
  have hsol_eq : (fun m' ↦ R (u m') m') = 0 := funext (isImplicitPDESolution_iff.mp hsol)
  rw [empiricalGaussNewtonAction_def]; congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hgn := (gaussNewtonMatrix_parametricOutputMap (Filter.EventuallyEq.of_eq hsol_eq)
    (hR s) (hu s) (hq s) (hA s)).2
  dsimp only at hgn ⊢; rw [hgn]

/-- Singular-value identification for positive-semidefinite $A \in \mathbb{R}^{n \times n}$ with
ordered orthonormal eigenbasis $(Q, d)$: $\sigma_k(A) = |d_k|$ for $k < n$ and $0$ otherwise. -/
theorem IsOrderedOrthonormalEigenbasis.singularValues_eq_of_posSemidef {n : ℕ}
    {A Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hQ : IsOrderedOrthonormalEigenbasis A Q d) (hA : A.PosSemidef) (k : ℕ) :
    (toEuclideanLin A).singularValues k = if hk : k < n then |d ⟨k, hk⟩| else 0 := by
  rcases isOrderedOrthonormalEigenbasis_iff.mp hQ with ⟨hQtQ, hd_anti, _⟩
  split_ifs with hk
  · let D₀ : Matrix.CompactSVD n n n := ⟨Q, d, Q⟩
    have hD₀ : D₀.IsCompactSVD A := by
      rw [Matrix.CompactSVD.isCompactSVD_iff]
      exact ⟨hQtQ, hQtQ, fun i ↦ hQ.eigenvalues_nonneg_of_posSemidef hA i,
        by rw [Matrix.CompactSVD.eval_def]; exact hQ.spectral_decomp.symm⟩
    let D : Matrix.CompactSVD n n (min n n) := D₀.castRank (min_self n).symm
    have hD_thin : D.IsOrderedThinSVD A := by
      rw [Matrix.CompactSVD.isOrderedThinSVD_iff]
      refine ⟨hD₀.castRank (min_self n).symm, ?_⟩
      rw [Matrix.CompactSVD.castRank_s]; exact fun _ _ hij ↦ hd_anti hij
    let idx : Fin (min n n) := ⟨k, Nat.lt_min.mpr ⟨hk, hk⟩⟩
    have hsv : (toEuclideanLin A).singularValues k = D.s idx :=
      (hD_thin.singularValues_eq idx).symm
    have hd_eq : D.s idx = d ⟨k, hk⟩ := by simp [D, D₀, idx, Matrix.CompactSVD.castRank_s]
    rw [hsv, hd_eq, abs_of_nonneg (hQ.eigenvalues_nonneg_of_posSemidef hA ⟨k, hk⟩)]
  · push Not at hk
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
    exact (Submodule.finrank_le _).trans (by simpa using hk)

/-- Single-pass Gaussian randomized range-finder spectral error bound for symmetric
positive-semidefinite $A \in \mathbb{R}^{n \times n}$ with oversampling $p \ge 2$. -/
theorem randomized_psd_range_finder_error_le {n k p : ℕ} (hp : 2 ≤ p)
    {A Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hA : A.PosSemidef) (hQ : IsOrderedOrthonormalEigenbasis A Q d) (hk : k < n) :
    ∫ Ω : Matrix (Fin n) (Fin (k + p)) ℝ,
        ‖(A - (A * Ω).rangeProjector * A).toEuclideanLin.toContinuousLinearMap‖
        ∂(stdGaussianMatrix n (k + p)) ≤
      (1 + 4 * (Real.sqrt ((n : ℝ) * ((k : ℝ) + p)) / ((p : ℝ) - 1))) * |d ⟨k, hk⟩| := by
  have h := Matrix.integral_opNorm_sub_rangeProjector_mul_le_hmt_sq (k := k) hp A
  rwa [hQ.singularValues_eq_of_posSemidef hA k, dite_eq_left hk] at h

/-- Adaptive rank-finding stopping guarantee when the eigenvalue error certificate is at most
$\varepsilon$. -/
theorem randomized_psd_range_finder_error_le_of_tol {n k p : ℕ} (hp : 2 ≤ p)
    {A Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hA : A.PosSemidef) (hQ : IsOrderedOrthonormalEigenbasis A Q d) (hk : k < n) {ε : ℝ}
    (hε : (1 + 4 * (Real.sqrt ((n : ℝ) * ((k : ℝ) + p)) / ((p : ℝ) - 1))) * |d ⟨k, hk⟩| ≤ ε) :
    ∫ Ω : Matrix (Fin n) (Fin (k + p)) ℝ,
        ‖(A - (A * Ω).rangeProjector * A).toEuclideanLin.toContinuousLinearMap‖
        ∂(stdGaussianMatrix n (k + p)) ≤ ε :=
  (randomized_psd_range_finder_error_le hp hA hQ hk).trans hε

/-- Expected spectral-norm bound for two-sided symmetric single-pass compression
$A - P_{A\Omega} A P_{A\Omega}$ of positive-semidefinite $A \in \mathbb{R}^{n \times n}$. -/
theorem randomized_psd_two_sided_compression_error_le {n k p : ℕ} (hp : 2 ≤ p)
    {A Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hA : A.PosSemidef) (hQ : IsOrderedOrthonormalEigenbasis A Q d) (hk : k < n) :
    ∫ Ω : Matrix (Fin n) (Fin (k + p)) ℝ,
        ‖(A - (A * Ω).rangeProjector * A *
          (A * Ω).rangeProjector).toEuclideanLin.toContinuousLinearMap‖
        ∂(stdGaussianMatrix n (k + p)) ≤
      2 * (1 + 4 * (Real.sqrt ((n : ℝ) * ((k : ℝ) + p)) / ((p : ℝ) - 1))) * |d ⟨k, hk⟩| := by
  have hA_symm : A.IsSymm :=
    show Aᵀ = A from by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hA.isHermitian
  have htwo := hA_symm.integral_opNorm_sub_mul_rangeProjector_mul_le_hmt (k := k) hp
  set σ : ℝ := (toEuclideanLin A).singularValues k
  have hσ_eq : σ = |d ⟨k, hk⟩| := by
    simpa only [σ, dite_eq_left hk] using hQ.singularValues_eq_of_posSemidef hA k
  have hσ_nn : 0 ≤ σ := (toEuclideanLin A).singularValues_nonneg k
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have htail : A.tailFrobeniusNorm k ≤ Real.sqrt (n : ℝ) * σ := by
    simpa only [min_self] using A.tailFrobeniusNorm_le_sqrt_min_mul_singularValues k
  have hterm1 : Real.sqrt ((k : ℝ) / ((p : ℝ) - 1)) ≤
      Real.sqrt ((n : ℝ) * ((k : ℝ) + p)) / ((p : ℝ) - 1) := by
    have hmul : (k : ℝ) * ((p : ℝ) - 1) ≤ (n : ℝ) * ((k : ℝ) + p) :=
      mul_le_mul (Nat.cast_le.mpr hk.le) (by have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)
        hp1_pos.le (Nat.cast_nonneg n)
    have hdiv : (k : ℝ) / ((p : ℝ) - 1) ≤ ((n : ℝ) * ((k : ℝ) + p)) / ((p : ℝ) - 1) ^ 2 := by
      rw [show (k : ℝ) / ((p : ℝ) - 1) = ((k : ℝ) * ((p : ℝ) - 1)) / ((p : ℝ) - 1) ^ 2 by
        rw [sq, mul_div_mul_right _ _ hp1_pos.ne']]
      exact div_le_div_of_nonneg_right hmul (sq_nonneg _)
    exact (Real.sqrt_le_sqrt hdiv).trans_eq <| by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hp1_pos.le]
  have hterm2 : (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / (p : ℝ)) * Real.sqrt (n : ℝ) ≤
      Real.exp 1 * (Real.sqrt ((n : ℝ) * ((k : ℝ) + p)) / ((p : ℝ) - 1)) := by
    calc (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / (p : ℝ)) * Real.sqrt (n : ℝ)
        = (Real.exp 1 * Real.sqrt ((n : ℝ) * ((k : ℝ) + p))) / (p : ℝ) := by
            rw [div_mul_eq_mul_div, mul_assoc, mul_comm (Real.sqrt _),
              ← Real.sqrt_mul (Nat.cast_nonneg n)]
      _ ≤ (Real.exp 1 * Real.sqrt ((n : ℝ) * ((k : ℝ) + p))) / ((p : ℝ) - 1) :=
            div_le_div_of_nonneg_left (by positivity) hp1_pos (by linarith)
      _ = Real.exp 1 * (Real.sqrt ((n : ℝ) * ((k : ℝ) + p)) / ((p : ℝ) - 1)) :=
            mul_div_assoc _ _ _
  have hcoeff : (1 + Real.sqrt ((k : ℝ) / ((p : ℝ) - 1))) +
      (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / (p : ℝ)) * Real.sqrt (n : ℝ) ≤
      1 + 4 * (Real.sqrt ((n : ℝ) * ((k : ℝ) + p)) / ((p : ℝ) - 1)) := by
    have hexp4 : 1 + Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have hq_nn : 0 ≤ Real.sqrt ((n : ℝ) * ((k : ℝ) + p)) / ((p : ℝ) - 1) :=
      div_nonneg (Real.sqrt_nonneg _) hp1_pos.le
    linarith [mul_le_mul_of_nonneg_right hexp4 hq_nn]
  rw [← hσ_eq]
  calc ∫ Ω, ‖(A - (A * Ω).rangeProjector * A *
          (A * Ω).rangeProjector).toEuclideanLin.toContinuousLinearMap‖
          ∂(stdGaussianMatrix n (k + p))
      ≤ 2 * (1 + Real.sqrt ((k : ℝ) / ((p : ℝ) - 1))) * σ +
          2 * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / (p : ℝ)) * (Real.sqrt (n : ℝ) * σ) :=
        htwo.trans (add_le_add_right (mul_le_mul_of_nonneg_left htail (by positivity)) _)
    _ = 2 * ((1 + Real.sqrt ((k : ℝ) / ((p : ℝ) - 1))) +
          (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / (p : ℝ)) * Real.sqrt (n : ℝ)) * σ := by ring
    _ ≤ 2 * (1 + 4 * (Real.sqrt ((n : ℝ) * ((k : ℝ) + p)) / ((p : ℝ) - 1))) * σ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff zero_le_two) hσ_nn

/-! ### 4. Discrete Fractional Elliptic Matérn Covariance Operator -/

/-- Discrete fractional elliptic Matérn covariance matrix
$C = ((\delta I + \gamma K)^{-1})^\alpha \in \mathbb{R}^{d_M \times d_M}$. -/
noncomputable def discreteMaternCovariance {d_M : ℕ} (δ γ : ℝ)
    (K : Matrix (Fin d_M) (Fin d_M) ℝ) (α : ℕ) : Matrix (Fin d_M) (Fin d_M) ℝ :=
  ((δ • (1 : Matrix (Fin d_M) (Fin d_M) ℝ) + γ • K)⁻¹) ^ α

lemma discreteMaternCovariance_def {d_M : ℕ} (δ γ : ℝ)
    (K : Matrix (Fin d_M) (Fin d_M) ℝ) (α : ℕ) :
    discreteMaternCovariance δ γ K α =
      ((δ • (1 : Matrix (Fin d_M) (Fin d_M) ℝ) + γ • K)⁻¹) ^ α := by rfl

@[simp, grind =] lemma discreteMaternCovariance_zero {d_M : ℕ} (δ γ : ℝ)
    (K : Matrix (Fin d_M) (Fin d_M) ℝ) : discreteMaternCovariance δ γ K 0 = 1 := by
  simp [discreteMaternCovariance_def]

@[simp, grind =] lemma discreteMaternCovariance_one {d_M : ℕ} (δ γ : ℝ)
    (K : Matrix (Fin d_M) (Fin d_M) ℝ) :
    discreteMaternCovariance δ γ K 1 =
      (δ • (1 : Matrix (Fin d_M) (Fin d_M) ℝ) + γ • K)⁻¹ := by
  simp [discreteMaternCovariance_def]

private lemma posDef_pow_nat {d_M : ℕ} {P : Matrix (Fin d_M) (Fin d_M) ℝ}
    (hP : P.PosDef) (α : ℕ) : (P ^ α).PosDef := by
  obtain ⟨U, hU⟩ := exists_isOrderedOrthonormalEigenbasis hP.isHermitian
  let lam : Fin d_M → ℝ := fun i ↦
    hP.isHermitian.eigenvalues₀ ((finCongr (Fintype.card_fin d_M)).symm i)
  change IsOrderedOrthonormalEigenbasis P U lam at hU
  rcases isOrderedOrthonormalEigenbasis_iff.mp hU with ⟨hUtU, _, _⟩
  have hlam_pos (i : Fin d_M) : 0 < lam i := by
    have hunit : dotProduct (U.col i) (U.col i) = 1 := by
      simpa [Matrix.mul_apply, dotProduct, Matrix.col_apply] using congr_fun (congr_fun hUtU i) i
    have hne : U.col i ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, dotProduct_zero] at hunit)
    simpa [star_trivial, hU.mulVec_col i, dotProduct_smul, hunit] using
      hP.dotProduct_mulVec_pos hne
  have hpow_eq : P ^ α = U * Matrix.diagonal (fun i ↦ lam i ^ α) * Uᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    induction α with
    | zero => simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hU.mul_transpose_self]
    | succ k ih =>
      rw [pow_succ, ih, ← hU.spectral_decomp]
      calc (U * Matrix.diagonal (fun i ↦ lam i ^ k) * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ)
          = (U * Matrix.diagonal (fun i ↦ lam i ^ k)) * (Uᵀ * U) *
              Matrix.diagonal lam * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i ↦ lam i ^ k) * Matrix.diagonal lam) * Uᵀ := by
              rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ lam i ^ (k + 1)) * Uᵀ := by
              simp only [Matrix.diagonal_mul_diagonal, pow_succ]
  have hinj : Function.Injective fun v : Fin d_M → ℝ ↦ v ᵥ* U := fun v₁ v₂ hv ↦ by
    simpa [Matrix.vecMul_vecMul, hU.mul_transpose_self] using congr_arg (fun w ↦ w ᵥ* Uᵀ) hv
  rw [hpow_eq]
  exact (Matrix.PosDef.diagonal fun i ↦ pow_pos (hlam_pos i) α).mul_mul_conjTranspose_same hinj

/-- Positive definiteness of `discreteMaternCovariance δ γ K α` whenever $\delta > 0$,
$\gamma \ge 0$, and $K \succeq 0$. -/
theorem posDef_discreteMaternCovariance {d_M : ℕ} {δ γ : ℝ}
    {K : Matrix (Fin d_M) (Fin d_M) ℝ} (hδ : 0 < δ) (hγ : 0 ≤ γ) (hK : K.PosSemidef)
    (α : ℕ) : (discreteMaternCovariance δ γ K α).PosDef := by
  have hshift : (δ • (1 : Matrix (Fin d_M) (Fin d_M) ℝ) + γ • K).PosDef :=
    (Matrix.PosDef.one.smul hδ).add_posSemidef (hK.smul hγ)
  rw [discreteMaternCovariance_def]
  exact posDef_pow_nat (Matrix.posDef_inv_iff.mpr hshift) α

/-- Concrete bi-Laplacian ($\alpha = 2$) Matérn covariance non-vacuity witness on
`ellipticStiffness2` with $\delta = 1$ and $\gamma = 1 / 10$. -/
theorem posDef_discreteMaternCovariance_ellipticStiffness2 :
    (discreteMaternCovariance 1 (1 / 10) ellipticStiffness2 2).PosDef :=
  posDef_discreteMaternCovariance one_pos (by norm_num) posDef_ellipticStiffness2.posSemidef 2

end Papers.arxiv_2011_15110
