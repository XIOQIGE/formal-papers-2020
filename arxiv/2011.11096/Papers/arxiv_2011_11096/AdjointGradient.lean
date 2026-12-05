module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryeongkyung Yoon, Harish S. Bhat, Braxton
   Osting, "A non-autonomous equation discovery method for time signal classification",
   arXiv:2011.11096 (v1), https://arxiv.org/abs/2011.11096v1, DOI:
   https://doi.org/10.1137/21M1405216. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11096.ModelExistence
public import PaperLib.Analysis.EllipticBoundarySystems.LegendreHadamard
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Adjoint Gradient Computation for Non-Autonomous Equation Discovery (NAED)

This module formalizes the continuous-time adjoint method and cross-entropy gradient formulas for
the Non-Autonomous Equation Discovery (NAED) classifier under standard Lean axioms:

1. **Cross-Entropy Loss Fréchet Derivatives with Respect to Logits, Readout Parameters, and
   Terminal Hidden States**:
   - Exact Fréchet derivative of the per-sample cross-entropy loss `naedSampleLoss` at any logit
     vector $z \in \mathbb{R}^{|\mathcal{Y}|}$ (`hasFDerivAt_naedSampleLoss`), simplifying to
     $\mathrm{innerSL}\ \mathbb{R}\ (-(y - \sigma(z)))$ whenever $\sum_{j \in \mathcal{Y}} y_j = 1$
     (`hasFDerivAt_naedSampleLoss_of_sum_eq_one`).
   - Dataset bias gradient `naedGradB` and its Fréchet derivative verification
     `hasFDerivAt_naedLoss_b`.
   - Euclidean outer product `euclideanOuter` (delegating to `Matrix.euclideanOuterProd`),
     Frobenius inner product `frobeniusInner` (delegating to `Matrix.frobInner`), dataset
     readout matrix gradient `naedGradA`, and Fréchet derivative verification
     `hasFDerivAt_naedLoss_A` connecting the operator Fréchet derivative `naedLossFDerivA` directly
     to the Frobenius inner product with `naedGradA`.
   - Terminal adjoint vector `naedAdjointTerminal` and Fréchet derivative of each sample loss term
     with respect to the terminal hidden state $h_i(T_i)$ (`hasFDerivAt_sampleTerm_hT`).

2. **Adjoint ODE, Lagrangian Integration by Parts, and Variational Pairing**:
   - Adjoint vector field `naedAdjointVectorField`, adjoint ODE solution predicate
     `IsNAEDAdjointSolutionOn`, and linearized state variation predicate `IsNAEDVariationOn`,
     defined directly in terms of the genuine Fréchet derivative `fderiv ℝ (naedDictMap ξ)`
     (with smart constructors `IsNAEDAdjointSolutionOn.of_hasDerivWithinAt` and
     `IsNAEDVariationOn.of_hasDerivWithinAt`).
   - Appendix A Lagrangian integration-by-parts identity `naedLagrangian_ibp` and dataset
     Lagrangian stationarity along forward solutions
     `naedDatasetLagrangian_eq_naedLoss_of_solutions`.
   - Pointwise adjoint-variation pairing derivative `hasDerivWithinAt_adjoint_inner_variation`,
     integrated pairing identity `adjoint_terminal_inner_eq_integral`, and outer-product Frobenius
     representations `inner_adjoint_dictMap_eq_frobeniusInner` and
     `inner_adjoint_input_eq_frobeniusInner`.

3. **Concrete 1D Counterexample to Simultaneous Minus Signs**:
   - Explicit 1D benchmark witness (`naed_adjoint_gradient_sign_counterexample`) demonstrating that
     imposing minus signs simultaneously in both the terminal condition and the parameter integral
     formulas reverses the sign of the gradient ($+1/2$ vs. the true derivative $-1/2$).

## Source correspondence

- : `Papers.arxiv_2011_11096.naedLoss`,
  `Papers.arxiv_2011_11096.naedDatasetLagrangian`,
  `Papers.arxiv_2011_11096.naedDatasetLagrangian_eq_naedLoss_of_solutions`
- , :
  `Papers.arxiv_2011_11096.hasFDerivAt_naedSampleLoss_of_sum_eq_one`,
  `Papers.arxiv_2011_11096.naedGradB`, `Papers.arxiv_2011_11096.hasFDerivAt_naedLoss_b`,
  `Papers.arxiv_2011_11096.naedGradA`, `Papers.arxiv_2011_11096.hasFDerivAt_naedLoss_A`,
  `Papers.arxiv_2011_11096.inner_adjoint_dictMap_eq_frobeniusInner`,
  `Papers.arxiv_2011_11096.inner_adjoint_input_eq_frobeniusInner`,
  `Papers.arxiv_2011_11096.naed_adjoint_gradient_sign_counterexample`
- : `Papers.arxiv_2011_11096.naedAdjointTerminal`,
  `Papers.arxiv_2011_11096.hasFDerivAt_sampleTerm_hT`,
  `Papers.arxiv_2011_11096.naedAdjointVectorField`,
  `Papers.arxiv_2011_11096.IsNAEDAdjointSolutionOn`,
  `Papers.arxiv_2011_11096.IsNAEDVariationOn`,
  `Papers.arxiv_2011_11096.naedLagrangian_ibp`,
  `Papers.arxiv_2011_11096.hasDerivWithinAt_adjoint_inner_variation`,
  `Papers.arxiv_2011_11096.adjoint_terminal_inner_eq_integral`

## Formalization notes

- In  ( `(10a)`–`(10b)` and  `(11b)`) and
  Appendix A (lines 1191, 1197, 1205–1206), the Lagrangian is written as
  $L = J(\Theta) + \sum_{i \in [N]} \int_0^{T_i} \lambda_i^t (\dot{h}_i - \Phi) \, dt$. Setting the
  terminal variation $\delta L = (\partial_{h_i(T_i)} J + \lambda_i^t(T_i)) \delta h_i(T_i)$ to
  zero yields $\lambda_i(T_i) = -\nabla_{h_i(T_i)} J = +\frac{1}{N} A^t (y_i - \sigma(A h_i(T_i) +
  b))$, under which $\nabla_\beta J = -\sum_i \int_0^{T_i} \lambda_i \Xi(h_i)^t \, dt$ holds with
  the minus sign in `(10a)`–`(10b)`. Conversely, under the terminal condition `(11b)`
  $\lambda_i(T_i) = -\frac{1}{N} A^t (y_i - \sigma(A h_i(T_i) + b)) = +\nabla_{h_i(T_i)} J$, the
  variational pairing `adjoint_terminal_inner_eq_integral` paired with
  `hasDerivAt_naedLoss_along_terminalVariation` yields parameter gradients
  $+\sum_i \int_0^{T_i} \lambda_i \Xi(h_i)^t \, dt$ and
  $+\sum_i \int_0^{T_i} \lambda_i x_i^t \, dt$. Keeping minus signs in both `(10a)`–`(10b)` and
  `(11b)` simultaneously negates the true gradient (`naed_adjoint_gradient_sign_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2011_11096

open Filter Function MeasureTheory Metric Set
open scoped BigOperators Matrix NNReal RealInnerProductSpace Topology

/-! ### Section 1: Per-Sample Cross-Entropy Loss Fréchet Derivative and Euclidean Gradient -/

/-- Exact Fréchet derivative of the per-sample cross-entropy loss `naedSampleLoss y` with respect
to the logit vector $z \in \mathbb{R}^{|\mathcal{Y}|}$: for arbitrary target weights
$y \in \mathbb{R}^{|\mathcal{Y}|}$,
$D_z (\mathrm{naedSampleLoss}\ y)(z) = \langle (\sum_{j \in \mathcal{Y}} y_j) \sigma(z) - y, \cdot
\rangle$. -/
theorem hasFDerivAt_naedSampleLoss {Y : Type*} [Fintype Y] (y z : EuclideanSpace ℝ Y) :
    HasFDerivAt (naedSampleLoss y) (innerSL ℝ ((∑ j : Y, y j) • softmax z - y)) z := by
  have h_term : ∀ j : Y,
      HasFDerivAt (fun w : EuclideanSpace ℝ Y ↦ y j * Real.log (softmax w j))
        (y j • ((EuclideanSpace.proj j : EuclideanSpace ℝ Y →L[ℝ] ℝ) -
          ∑ k : Y, softmax z k • (EuclideanSpace.proj k : EuclideanSpace ℝ Y →L[ℝ] ℝ))) z :=
    fun j ↦ (hasFDerivAt_log_softmax_apply z j).const_mul (y j)
  have h_sum : HasFDerivAt
      (fun w : EuclideanSpace ℝ Y ↦ ∑ j : Y, y j * Real.log (softmax w j))
      (∑ j : Y, y j • ((EuclideanSpace.proj j : EuclideanSpace ℝ Y →L[ℝ] ℝ) -
        ∑ k : Y, softmax z k • (EuclideanSpace.proj k : EuclideanSpace ℝ Y →L[ℝ] ℝ))) z :=
    HasFDerivAt.fun_sum fun j _ ↦ h_term j
  have h_neg : HasFDerivAt (naedSampleLoss y)
      (-(∑ j : Y, y j • ((EuclideanSpace.proj j : EuclideanSpace ℝ Y →L[ℝ] ℝ) -
        ∑ k : Y, softmax z k • (EuclideanSpace.proj k : EuclideanSpace ℝ Y →L[ℝ] ℝ)))) z :=
    h_sum.neg
  refine h_neg.congr_fderiv ?_
  ext v
  simp only [neg_apply, sum_apply, smul_apply, sub_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    PiLp.sub_apply, PiLp.smul_apply]
  calc
    - ∑ j : Y, y j * (v j - ∑ k : Y, softmax z k * v k)
      = (∑ j : Y, y j) * (∑ k : Y, softmax z k * v k) - ∑ j : Y, y j * v j := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    _ = (∑ k : Y, (∑ j : Y, y j) * (softmax z k * v k)) - ∑ k : Y, y k * v k := by
        rw [Finset.mul_sum]
    _ = ∑ k : Y, v k * ((∑ j : Y, y j) * softmax z k - y k) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- When $y$ is a probability mass function over the classes ($\sum_{j \in \mathcal{Y}} y_j = 1$),
the Fréchet derivative of `naedSampleLoss y` at $z$ is represented by the Euclidean gradient vector
$-(y - \sigma(z)) = \sigma(z) - y$. -/
theorem hasFDerivAt_naedSampleLoss_of_sum_eq_one {Y : Type*} [Fintype Y]
    (y z : EuclideanSpace ℝ Y) (hy : ∑ j : Y, y j = 1) :
    HasFDerivAt (naedSampleLoss y) (innerSL ℝ (-(y - softmax z))) z := by
  have h := hasFDerivAt_naedSampleLoss y z
  rw [hy, one_smul, ← neg_sub y (softmax z)] at h; exact h

/-- Equivalent form of `hasFDerivAt_naedSampleLoss_of_sum_eq_one` writing the Euclidean gradient of
`naedSampleLoss y` at $z$ as $\sigma(z) - y$. -/
theorem hasFDerivAt_naedSampleLoss_of_sum_eq_one' {Y : Type*} [Fintype Y]
    (y z : EuclideanSpace ℝ Y) (hy : ∑ j : Y, y j = 1) :
    HasFDerivAt (naedSampleLoss y) (innerSL ℝ (softmax z - y)) z := by
  have h := hasFDerivAt_naedSampleLoss y z
  rw [hy, one_smul] at h; exact h

/-- `naedSampleLoss y` is everywhere Fréchet differentiable on `EuclideanSpace ℝ Y`. -/
theorem differentiable_naedSampleLoss {Y : Type*} [Fintype Y] (y : EuclideanSpace ℝ Y) :
    Differentiable ℝ (naedSampleLoss y) :=
  fun z ↦ (hasFDerivAt_naedSampleLoss y z).differentiableAt

@[simp, grind =]
lemma fderiv_naedSampleLoss {Y : Type*} [Fintype Y] (y z : EuclideanSpace ℝ Y) :
    fderiv ℝ (naedSampleLoss y) z = innerSL ℝ ((∑ j : Y, y j) • softmax z - y) :=
  (hasFDerivAt_naedSampleLoss y z).fderiv

/-- When $\sum_{j \in \mathcal{Y}} y_j = 1$, a logit vector $z$ is a stationary point of
`naedSampleLoss y` if and only if the predicted softmax distribution $\sigma(z)$ equals $y$. -/
theorem fderiv_naedSampleLoss_eq_zero_iff {Y : Type*} [Fintype Y]
    (y z : EuclideanSpace ℝ Y) (hy : ∑ j : Y, y j = 1) :
    fderiv ℝ (naedSampleLoss y) z = 0 ↔ softmax z = y := by
  rw [(hasFDerivAt_naedSampleLoss_of_sum_eq_one' y z hy).fderiv]
  constructor
  · intro h
    have h_inner : ⟪softmax z - y, softmax z - y⟫ = 0 := by
      change innerSL ℝ (softmax z - y) (softmax z - y) = 0; rw [h, zero_apply]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h_inner)
  · intro h; ext v; simp [h]

/-! ### Section 2: Readout Gradients with Respect to $b$, $A$, and Terminal States $h_i(T_i)$ -/

/-- The gradient of the NAED dataset cross-entropy loss $J(\Theta)$ with respect to the readout
bias vector $b \in \mathbb{R}^{|\mathcal{Y}|}$:
$\nabla_b J = -\frac{1}{N} \sum_{i \in [N]} (y_i - \sigma(A h_i(T_i) + b))$. -/
noncomputable def naedGradB {m N : ℕ} {Y : Type*} [Fintype Y] (y : Fin N → EuclideanSpace ℝ Y)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (hT : Fin N → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ Y :=
  -(N : ℝ)⁻¹ • ∑ i : Fin N, (y i - softmax (A (hT i) + b))

lemma naedGradB_def {m N : ℕ} {Y : Type*} [Fintype Y] (y : Fin N → EuclideanSpace ℝ Y)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (hT : Fin N → EuclideanSpace ℝ (Fin m)) :
    naedGradB y A b hT = -(N : ℝ)⁻¹ • ∑ i : Fin N, (y i - softmax (A (hT i) + b)) := rfl

@[simp, grind =]
lemma naedGradB_apply {m N : ℕ} {Y : Type*} [Fintype Y] (y : Fin N → EuclideanSpace ℝ Y)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (hT : Fin N → EuclideanSpace ℝ (Fin m)) (j : Y) :
    naedGradB y A b hT j = -(N : ℝ)⁻¹ * ∑ i : Fin N, (y i j - softmax (A (hT i) + b) j) := by
  simp [naedGradB, PiLp.smul_apply, smul_eq_mul]

/-- Per-sample Fréchet derivative of $b' \mapsto \mathrm{naedSampleLoss}\ y_i\ (A h_{T,i} + b')$ at
$b$ when $\sum_{j \in \mathcal{Y}} (y_i)_j = 1$. -/
theorem hasFDerivAt_naedSampleLoss_bias {m : ℕ} {Y : Type*} [Fintype Y]
    (y_i : EuclideanSpace ℝ Y) (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h_Ti : EuclideanSpace ℝ (Fin m)) (hy : ∑ j : Y, y_i j = 1) :
    HasFDerivAt (fun b' : EuclideanSpace ℝ Y ↦ naedSampleLoss y_i (A h_Ti + b'))
      (innerSL ℝ (-(y_i - softmax (A h_Ti + b)))) b := by
  have h_aff : HasFDerivAt (fun b' : EuclideanSpace ℝ Y ↦ A h_Ti + b')
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ Y)) b := (hasFDerivAt_id b).const_add (A h_Ti)
  have h_comp := (hasFDerivAt_naedSampleLoss_of_sum_eq_one y_i (A h_Ti + b) hy).comp b h_aff
  exact h_comp.congr_fderiv (ContinuousLinearMap.comp_id _)

/-- **Dataset Bias Gradient Theorem**: when every target label $y_i$ is a probability mass function
($\sum_{j \in \mathcal{Y}} (y_i)_j = 1$), the Fréchet derivative of $b' \mapsto
\mathrm{naedLoss}\ y\ A\ b'\ h_T$ at $b$ is $\mathrm{innerSL}\ \mathbb{R}\ (\mathrm{naedGradB}\ y\
A\ b\ h_T)$. -/
theorem hasFDerivAt_naedLoss_b {m N : ℕ} {Y : Type*} [Fintype Y] (y : Fin N → EuclideanSpace ℝ Y)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (hT : Fin N → EuclideanSpace ℝ (Fin m)) (hy : ∀ i : Fin N, ∑ j : Y, y i j = 1) :
    HasFDerivAt (fun b' : EuclideanSpace ℝ Y ↦ naedLoss y A b' hT)
      (innerSL ℝ (naedGradB y A b hT)) b := by
  have h_sum : HasFDerivAt
      (fun b' : EuclideanSpace ℝ Y ↦ ∑ i : Fin N, naedSampleLoss (y i) (A (hT i) + b'))
      (∑ i : Fin N, innerSL ℝ (-(y i - softmax (A (hT i) + b)))) b :=
    HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_naedSampleLoss_bias (y i) A b (hT i) (hy i)
  have h_scaled := h_sum.const_mul (N : ℝ)⁻¹
  refine h_scaled.congr_fderiv ?_
  ext δb
  simp only [naedGradB, smul_apply, sum_apply, neg_apply, innerSL_apply_apply, map_neg, map_smul,
    map_sum, smul_eq_mul, Finset.sum_neg_distrib, mul_neg]
  ring

/-- Outer product $u v^t \in \mathbb{R}^{|\alpha| \times |\beta|}$ of two Euclidean vectors
$u \in \mathrm{EuclideanSpace}\ \mathbb{R}\ \alpha$ and
$v \in \mathrm{EuclideanSpace}\ \mathbb{R}\ \beta$, defined entrywise by $(u v^t)_{i,j} = u_i v_j$,
delegating to `Matrix.euclideanOuterProd`. -/
abbrev euclideanOuter {α β : Type*}
    (u : EuclideanSpace ℝ α) (v : EuclideanSpace ℝ β) : Matrix α β ℝ :=
  Matrix.euclideanOuterProd u v

lemma euclideanOuter_def {α β : Type*}
    (u : EuclideanSpace ℝ α) (v : EuclideanSpace ℝ β) :
    euclideanOuter u v = fun i j ↦ u i * v j :=
  Matrix.ext fun i j ↦ Matrix.euclideanOuterProd_apply u v i j

lemma euclideanOuter_apply {α β : Type*}
    (u : EuclideanSpace ℝ α) (v : EuclideanSpace ℝ β) (i : α) (j : β) :
    euclideanOuter u v i j = u i * v j :=
  Matrix.euclideanOuterProd_apply u v i j

lemma euclideanOuter_transpose {α β : Type*}
    (u : EuclideanSpace ℝ α) (v : EuclideanSpace ℝ β) :
    (euclideanOuter u v)ᵀ = euclideanOuter v u :=
  Matrix.transpose_euclideanOuterProd u v

/-- Frobenius inner product $\langle M_1, M_2 \rangle_F = \sum_{i,j} (M_1)_{i,j} (M_2)_{i,j}$ on
real matrices `Matrix α β ℝ`, delegating to `Matrix.frobInner`. -/
abbrev frobeniusInner {α β : Type*} [Fintype α] [Fintype β] (M₁ M₂ : Matrix α β ℝ) : ℝ :=
  Matrix.frobInner M₁ M₂

lemma frobeniusInner_def {α β : Type*} [Fintype α] [Fintype β] (M₁ M₂ : Matrix α β ℝ) :
    frobeniusInner M₁ M₂ = ∑ i : α, ∑ j : β, M₁ i j * M₂ i j :=
  Matrix.frobInner_eq_sum M₁ M₂

lemma frobeniusInner_comm {α β : Type*} [Fintype α] [Fintype β] (M₁ M₂ : Matrix α β ℝ) :
    frobeniusInner M₁ M₂ = frobeniusInner M₂ M₁ :=
  Matrix.frobInner_comm M₁ M₂

@[grind =]
lemma frobeniusInner_eq_trace_transpose_mul {α β : Type*} [Fintype α] [Fintype β]
    (M₁ M₂ : Matrix α β ℝ) : frobeniusInner M₁ M₂ = Matrix.trace (M₁ᵀ * M₂) := by
  rw [frobeniusInner_def]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

lemma frobeniusInner_smul_left {α β : Type*} [Fintype α] [Fintype β]
    (c : ℝ) (M₁ M₂ : Matrix α β ℝ) : frobeniusInner (c • M₁) M₂ = c * frobeniusInner M₁ M₂ :=
  Matrix.frobInner_smul_left c M₁ M₂

lemma frobeniusInner_neg_left {α β : Type*} [Fintype α] [Fintype β] (M₁ M₂ : Matrix α β ℝ) :
    frobeniusInner (-M₁) M₂ = -frobeniusInner M₁ M₂ :=
  Matrix.frobInner_neg_left M₁ M₂

lemma frobeniusInner_sum_left {α β ι : Type*} [Fintype α] [Fintype β]
    (s : Finset ι) (f : ι → Matrix α β ℝ) (M₂ : Matrix α β ℝ) :
    frobeniusInner (∑ k ∈ s, f k) M₂ = ∑ k ∈ s, frobeniusInner (f k) M₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Matrix.frobInner_zero_left]
  | insert _ _ ha ih =>
      dsimp only [frobeniusInner] at ih ⊢
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.frobInner_add_left, ih]

/-- The Frobenius inner product of a rank-one outer product $u v^t$ with the matrix representation
of a continuous linear operator $L : \mathrm{EuclideanSpace}\ \mathbb{R}\ \beta \to_L
\mathrm{EuclideanSpace}\ \mathbb{R}\ \alpha$ equals the Euclidean inner product $\langle u, L v
\rangle$. -/
theorem frobeniusInner_euclideanOuter_toMatrix_eq_inner
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (u : EuclideanSpace ℝ α) (v : EuclideanSpace ℝ β)
    (L : EuclideanSpace ℝ β →L[ℝ] EuclideanSpace ℝ α) :
    frobeniusInner (euclideanOuter u v)
      (LinearMap.toMatrix (EuclideanSpace.basisFun β ℝ).toBasis
        (EuclideanSpace.basisFun α ℝ).toBasis L.toLinearMap) = ⟪u, L v⟫ := by
  classical
  have h_mat := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun β ℝ).toBasis
    (EuclideanSpace.basisFun α ℝ).toBasis L.toLinearMap v
  simp only [frobeniusInner_def, euclideanOuter_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := congrArg (fun w : α → ℝ ↦ w i) h_mat
  dsimp only [Matrix.mulVec, dotProduct] at hi
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] at hi
  calc
    (∑ j : β, u i * v j *
        (LinearMap.toMatrix (EuclideanSpace.basisFun β ℝ).toBasis
          (EuclideanSpace.basisFun α ℝ).toBasis L.toLinearMap) i j)
      = u i * ∑ j : β,
          (LinearMap.toMatrix (EuclideanSpace.basisFun β ℝ).toBasis
            (EuclideanSpace.basisFun α ℝ).toBasis L.toLinearMap) i j * v j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (L.toLinearMap v) i * u i := by rw [hi, mul_comm]
    _ = L v i * u i := rfl

/-- The gradient matrix of the NAED dataset cross-entropy loss $J(\Theta)$ with respect to the
readout weight matrix $A \in \mathbb{R}^{|\mathcal{Y}| \times m}$:
$\nabla_A J = -\frac{1}{N} \sum_{i \in [N]} (y_i - \sigma(A h_i(T_i) + b)) h_i(T_i)^t$. -/
noncomputable def naedGradA {m N : ℕ} {Y : Type*} [Fintype Y] (y : Fin N → EuclideanSpace ℝ Y)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (hT : Fin N → EuclideanSpace ℝ (Fin m)) : Matrix Y (Fin m) ℝ :=
  -(N : ℝ)⁻¹ • ∑ i : Fin N, euclideanOuter (y i - softmax (A (hT i) + b)) (hT i)

lemma naedGradA_def {m N : ℕ} {Y : Type*} [Fintype Y] (y : Fin N → EuclideanSpace ℝ Y)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (hT : Fin N → EuclideanSpace ℝ (Fin m)) :
    naedGradA y A b hT =
      -(N : ℝ)⁻¹ • ∑ i : Fin N, euclideanOuter (y i - softmax (A (hT i) + b)) (hT i) := rfl

@[simp, grind =]
lemma naedGradA_apply {m N : ℕ} {Y : Type*} [Fintype Y] (y : Fin N → EuclideanSpace ℝ Y)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (hT : Fin N → EuclideanSpace ℝ (Fin m)) (j : Y) (k : Fin m) :
    naedGradA y A b hT j k =
      -(N : ℝ)⁻¹ * ∑ i : Fin N, (y i j - softmax (A (hT i) + b) j) * hT i k := by
  simp only [naedGradA, Matrix.smul_apply, Matrix.sum_apply, euclideanOuter_apply, PiLp.sub_apply,
    smul_eq_mul]

/-- The Fréchet derivative of $A' \mapsto \mathrm{naedLoss}\ y\ A'\ b\ h_T$ at $A$ as a continuous
linear functional on $\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ m) \to_L
\mathrm{EuclideanSpace}\ \mathbb{R}\ Y$. -/
noncomputable def naedLossFDerivA {m N : ℕ} {Y : Type*} [Fintype Y] (y : Fin N → EuclideanSpace ℝ Y)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (hT : Fin N → EuclideanSpace ℝ (Fin m)) :
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) →L[ℝ] ℝ :=
  -(N : ℝ)⁻¹ • ∑ i : Fin N,
    (innerSL ℝ (y i - softmax (A (hT i) + b))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ Y) (hT i))

@[simp, grind =]
lemma naedLossFDerivA_apply {m N : ℕ} {Y : Type*} [Fintype Y] (y : Fin N → EuclideanSpace ℝ Y)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (hT : Fin N → EuclideanSpace ℝ (Fin m))
    (δA : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) :
    naedLossFDerivA y A b hT δA =
      -(N : ℝ)⁻¹ * ∑ i : Fin N, ⟪y i - softmax (A (hT i) + b), δA (hT i)⟫ := by
  simp only [naedLossFDerivA, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]

/-- Evaluating `naedLossFDerivA` in direction $\delta A$ coincides with the Frobenius inner product
of the matrix gradient `naedGradA y A b hT` and the standard matrix of $\delta A$. -/
theorem naedLossFDerivA_apply_eq_frobeniusInner {m N : ℕ} {Y : Type*} [Fintype Y]
    (y : Fin N → EuclideanSpace ℝ Y) (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (hT : Fin N → EuclideanSpace ℝ (Fin m))
    (δA : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) :
    naedLossFDerivA y A b hT δA =
      frobeniusInner (naedGradA y A b hT)
        (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
          (EuclideanSpace.basisFun Y ℝ).toBasis δA.toLinearMap) := by
  rw [naedLossFDerivA_apply, naedGradA_def, neg_smul, frobeniusInner_neg_left,
    frobeniusInner_smul_left, frobeniusInner_sum_left, ← neg_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (frobeniusInner_euclideanOuter_toMatrix_eq_inner
    (y i - softmax (A (hT i) + b)) (hT i) δA).symm

/-- **Dataset Readout Matrix Gradient Theorem**: when every target label $y_i$ is a probability
mass function ($\sum_{j \in \mathcal{Y}} (y_i)_j = 1$), the Fréchet derivative of
$A' \mapsto \mathrm{naedLoss}\ y\ A'\ b\ h_T$ at $A$ is `naedLossFDerivA y A b hT`, whose
evaluation along any perturbation $\delta A$ equals the Frobenius inner product with
`naedGradA y A b hT`. -/
theorem hasFDerivAt_naedLoss_A {m N : ℕ} {Y : Type*} [Fintype Y] (y : Fin N → EuclideanSpace ℝ Y)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (hT : Fin N → EuclideanSpace ℝ (Fin m)) (hy : ∀ i : Fin N, ∑ j : Y, y i j = 1) :
    HasFDerivAt (fun A' : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y ↦ naedLoss y A' b hT)
      (naedLossFDerivA y A b hT) A := by
  have h_sample : ∀ i : Fin N,
      HasFDerivAt (fun A' : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y ↦
        naedSampleLoss (y i) (A' (hT i) + b))
        (-((innerSL ℝ (y i - softmax (A (hT i) + b))).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ Y) (hT i)))) A := fun i ↦ by
    have h_eval : HasFDerivAt
        (fun A' : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y ↦ A' (hT i) + b)
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ Y) (hT i)) A :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ Y) (hT i)).hasFDerivAt).add_const b
    have h_comp := (hasFDerivAt_naedSampleLoss_of_sum_eq_one (y i) (A (hT i) + b) (hy i)).comp
      A h_eval
    refine h_comp.congr_fderiv ?_; ext δA; simp
  have h_sum : HasFDerivAt
      (fun A' : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y ↦
        ∑ i : Fin N, naedSampleLoss (y i) (A' (hT i) + b))
      (∑ i : Fin N, -((innerSL ℝ (y i - softmax (A (hT i) + b))).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ Y) (hT i)))) A :=
    HasFDerivAt.fun_sum fun i _ ↦ h_sample i
  have h_scaled := h_sum.const_mul (N : ℝ)⁻¹
  refine h_scaled.congr_fderiv ?_; ext δA
  simp only [naedLossFDerivA, smul_apply, sum_apply, neg_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, ContinuousLinearMap.apply_apply, smul_eq_mul, Finset.sum_neg_distrib,
    mul_neg, neg_mul]

/-- The terminal adjoint vector at time $T_i$ for sample $i$:
$\lambda_i(T_i) = -\frac{1}{N} A^t (y_i - \sigma(A h_i(T_i) + b))$. -/
noncomputable def naedAdjointTerminal {m : ℕ} {Y : Type*} [Fintype Y]
    (N : ℕ) (y_i : EuclideanSpace ℝ Y) (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h_Ti : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  -(N : ℝ)⁻¹ • ContinuousLinearMap.adjoint A (y_i - softmax (A h_Ti + b))

lemma naedAdjointTerminal_def {m : ℕ} {Y : Type*} [Fintype Y]
    (N : ℕ) (y_i : EuclideanSpace ℝ Y) (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h_Ti : EuclideanSpace ℝ (Fin m)) :
    naedAdjointTerminal N y_i A b h_Ti =
      -(N : ℝ)⁻¹ • ContinuousLinearMap.adjoint A (y_i - softmax (A h_Ti + b)) := rfl

@[simp, grind =]
lemma inner_naedAdjointTerminal {m : ℕ} {Y : Type*} [Fintype Y]
    (N : ℕ) (y_i : EuclideanSpace ℝ Y) (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h_Ti v : EuclideanSpace ℝ (Fin m)) :
    ⟪naedAdjointTerminal N y_i A b h_Ti, v⟫ = -(N : ℝ)⁻¹ * ⟪y_i - softmax (A h_Ti + b), A v⟫ := by
  rw [naedAdjointTerminal_def, inner_smul_left, RCLike.conj_to_real,
    ContinuousLinearMap.adjoint_inner_left]

/-- **Terminal Hidden-State Gradient Theorem**: when $\sum_{j \in \mathcal{Y}} (y_i)_j = 1$, the
Fréchet derivative of the $i$-th scaled loss contribution
$h \mapsto N^{-1} \mathrm{naedSampleLoss}\ y_i\ (A h + b)$ at $h_{T,i}$ is represented by the
Euclidean gradient vector `naedAdjointTerminal N y_i A b h_Ti`. -/
theorem hasFDerivAt_sampleTerm_hT {m : ℕ} {Y : Type*} [Fintype Y]
    (N : ℕ) (y_i : EuclideanSpace ℝ Y) (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h_Ti : EuclideanSpace ℝ (Fin m)) (hy : ∑ j : Y, y_i j = 1) :
    HasFDerivAt (fun h : EuclideanSpace ℝ (Fin m) ↦ (N : ℝ)⁻¹ * naedSampleLoss y_i (A h + b))
      (innerSL ℝ (naedAdjointTerminal N y_i A b h_Ti)) h_Ti := by
  have h_aff : HasFDerivAt (fun h : EuclideanSpace ℝ (Fin m) ↦ A h + b) A h_Ti :=
    A.hasFDerivAt.add_const b
  have h_comp := ((hasFDerivAt_naedSampleLoss_of_sum_eq_one y_i (A h_Ti + b) hy).comp
    h_Ti h_aff).const_mul (N : ℝ)⁻¹
  refine h_comp.congr_fderiv ?_; ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_neg_left,
    inner_naedAdjointTerminal, smul_eq_mul]
  ring

/-- Chain-rule derivative of the dataset loss $s \mapsto \mathrm{naedLoss}\ y\ A\ b\ (h_T(s))$ along
any differentiable family of terminal hidden states $s \mapsto h_T(s)$:
$\frac{d}{ds} J(h_T(s)) = \sum_{i \in [N]} \langle \lambda_i(T_i), \delta h_i(T_i) \rangle$. -/
theorem hasDerivAt_naedLoss_along_terminalVariation {m N : ℕ} {Y : Type*} [Fintype Y]
    (y : Fin N → EuclideanSpace ℝ Y) (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (hT_curve : ℝ → Fin N → EuclideanSpace ℝ (Fin m))
    (δhT : Fin N → EuclideanSpace ℝ (Fin m)) (s₀ : ℝ) (hy : ∀ i : Fin N, ∑ j : Y, y i j = 1)
    (h_deriv : ∀ i : Fin N, HasDerivAt (fun s ↦ hT_curve s i) (δhT i) s₀) :
    HasDerivAt (fun s : ℝ ↦ naedLoss y A b (hT_curve s))
      (∑ i : Fin N, ⟪naedAdjointTerminal N (y i) A b (hT_curve s₀ i), δhT i⟫) s₀ := by
  have h_each : ∀ i : Fin N,
      HasDerivAt (fun s : ℝ ↦ (N : ℝ)⁻¹ * naedSampleLoss (y i) (A (hT_curve s i) + b))
        ⟪naedAdjointTerminal N (y i) A b (hT_curve s₀ i), δhT i⟫ s₀ := fun i ↦ by
    have h_comp := (hasFDerivAt_sampleTerm_hT N (y i) A b (hT_curve s₀ i) (hy i)).comp_hasDerivAt
      s₀ (h_deriv i)
    exact h_comp
  have h_sum : HasDerivAt
      (fun s : ℝ ↦ ∑ i : Fin N, (N : ℝ)⁻¹ * naedSampleLoss (y i) (A (hT_curve s i) + b))
      (∑ i : Fin N, ⟪naedAdjointTerminal N (y i) A b (hT_curve s₀ i), δhT i⟫) s₀ :=
    HasDerivAt.fun_sum fun i _ ↦ h_each i
  have h_fun : (fun s : ℝ ↦ ∑ i : Fin N, (N : ℝ)⁻¹ * naedSampleLoss (y i) (A (hT_curve s i) + b)) =
      fun s : ℝ ↦ naedLoss y A b (hT_curve s) := by ext s; rw [naedLoss_def, Finset.mul_sum]
  rwa [h_fun] at h_sum

/-! ### Section 3: Adjoint ODE, Lagrangian Integration by Parts, and Variational Pairing -/

/-- The NAED adjoint right-hand side vector field
$-(\beta \circ D\Xi(h_t))^* \lambda_t = -[\beta D_h \Xi(h_t)]^t \lambda_t$, where
$D_h \Xi(h_t) = \mathrm{fderiv}\ \mathbb{R}\ (\mathrm{naedDictMap}\ \xi)\ h_t$. -/
noncomputable def naedAdjointVectorField {m d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h_t lam_t : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  -ContinuousLinearMap.adjoint (β.comp (fderiv ℝ (naedDictMap ξ) h_t)) lam_t

lemma naedAdjointVectorField_def {m d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h_t lam_t : EuclideanSpace ℝ (Fin m)) :
    naedAdjointVectorField ξ β h_t lam_t =
      -ContinuousLinearMap.adjoint (β.comp (fderiv ℝ (naedDictMap ξ) h_t)) lam_t := rfl

/-- Fundamental duality pairing for `naedAdjointVectorField`:
$\langle -(\beta \circ D\Xi(h_t))^* \lambda_t, v \rangle =
-\langle \lambda_t, \beta (D\Xi(h_t) v) \rangle$. -/
@[simp, grind =]
lemma inner_naedAdjointVectorField_left {m d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h_t lam_t v : EuclideanSpace ℝ (Fin m)) :
    ⟪naedAdjointVectorField ξ β h_t lam_t, v⟫ =
      -⟪lam_t, β (fderiv ℝ (naedDictMap ξ) h_t v)⟫ := by
  rw [naedAdjointVectorField_def, inner_neg_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.comp_apply]

/-- Predicate asserting that $\lambda : \mathbb{R} \to \mathbb{R}^m$ solves the NAED adjoint
differential equation $\frac{d}{dt} \lambda(t) = -[\beta D_h \Xi(h(t))]^t \lambda(t)$ on a time
domain $S \subseteq \mathbb{R}$ with terminal condition $\lambda(T) = \lambda_T$. -/
structure IsNAEDAdjointSolutionOn {m d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EuclideanSpace ℝ (Fin m)) (T : ℝ) (lam_T : EuclideanSpace ℝ (Fin m)) (S : Set ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin m)) : Prop where
  /-- The adjoint trajectory satisfies the terminal condition $\lambda(T) = \lambda_T$. -/
  terminal : lam T = lam_T
  /-- The adjoint trajectory is continuous on the time domain $S$. -/
  continuousOn : ContinuousOn lam S
  /-- At every $t \in S$, $\lambda$ has derivative within $S$ equal to
  $-(\beta \circ D\Xi(h(t)))^* \lambda(t)$. -/
  hasDerivWithinAt : ∀ t ∈ S,
    HasDerivWithinAt lam (naedAdjointVectorField ξ β (h t) (lam t)) S t

lemma isNAEDAdjointSolutionOn_iff {m d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EuclideanSpace ℝ (Fin m)) (T : ℝ) (lam_T : EuclideanSpace ℝ (Fin m)) (S : Set ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsNAEDAdjointSolutionOn ξ β h T lam_T S lam ↔
      lam T = lam_T ∧ ContinuousOn lam S ∧
        ∀ t ∈ S, HasDerivWithinAt lam (naedAdjointVectorField ξ β (h t) (lam t)) S t :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Smart constructor for `IsNAEDAdjointSolutionOn` deducing `ContinuousOn lam S` from
`HasDerivWithinAt`. -/
lemma IsNAEDAdjointSolutionOn.of_hasDerivWithinAt {m d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {h : ℝ → EuclideanSpace ℝ (Fin m)} {T : ℝ} {lam_T : EuclideanSpace ℝ (Fin m)} {S : Set ℝ}
    {lam : ℝ → EuclideanSpace ℝ (Fin m)} (hterm : lam T = lam_T)
    (hderiv : ∀ t ∈ S, HasDerivWithinAt lam (naedAdjointVectorField ξ β (h t) (lam t)) S t) :
    IsNAEDAdjointSolutionOn ξ β h T lam_T S lam :=
  ⟨hterm, HasDerivWithinAt.continuousOn hderiv, hderiv⟩

/-- Predicate asserting that $\delta h : \mathbb{R} \to \mathbb{R}^m$ solves the linearized
variational sensitivity ODE
$\frac{d}{dt} \delta h(t) = \beta D\Xi(h(t)) \delta h(t) + \delta\beta\,\Xi(h(t)) + \delta B\,x(t)$
on $S \subseteq \mathbb{R}$ with zero initial variation $\delta h(0) = 0$. -/
structure IsNAEDVariationOn {m n d : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EuclideanSpace ℝ (Fin m)) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (S : Set ℝ) (δh : ℝ → EuclideanSpace ℝ (Fin m)) : Prop where
  /-- The state variation vanishes at $t = 0$ because the initial state $h(0) = h_0$ is fixed. -/
  init : δh 0 = 0
  /-- The state variation is continuous on $S$. -/
  continuousOn : ContinuousOn δh S
  /-- At every $t \in S$, $\delta h$ satisfies the linearized variational ODE within $S$. -/
  hasDerivWithinAt : ∀ t ∈ S,
    HasDerivWithinAt δh
      (β (fderiv ℝ (naedDictMap ξ) (h t) (δh t)) + δβ (naedDictMap ξ (h t)) + δB (x t)) S t

lemma isNAEDVariationOn_iff {m n d : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EuclideanSpace ℝ (Fin m)) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (S : Set ℝ) (δh : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsNAEDVariationOn ξ β δβ δB h x S δh ↔
      δh 0 = 0 ∧ ContinuousOn δh S ∧
        ∀ t ∈ S, HasDerivWithinAt δh
          (β (fderiv ℝ (naedDictMap ξ) (h t) (δh t)) + δβ (naedDictMap ξ (h t)) + δB (x t)) S t :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Smart constructor for `IsNAEDVariationOn` deducing `ContinuousOn δh S` from
`HasDerivWithinAt`. -/
lemma IsNAEDVariationOn.of_hasDerivWithinAt {m n d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {β δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {h : ℝ → EuclideanSpace ℝ (Fin m)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {S : Set ℝ} {δh : ℝ → EuclideanSpace ℝ (Fin m)} (hinit : δh 0 = 0)
    (hderiv : ∀ t ∈ S, HasDerivWithinAt δh
      (β (fderiv ℝ (naedDictMap ξ) (h t) (δh t)) + δβ (naedDictMap ξ (h t)) + δB (x t)) S t) :
    IsNAEDVariationOn ξ β δβ δB h x S δh :=
  ⟨hinit, HasDerivWithinAt.continuousOn hderiv, hderiv⟩

/-- **Appendix A Integration-by-Parts Identity for the NAED Lagrangian Constraint Integral**:
for $C^1$ hidden-state and adjoint trajectories $h_i, \lambda_i : \mathbb{R} \to \mathbb{R}^m$ on
$[0, T_i]$ and continuous forcing $x_i$ and dictionary $\Xi \circ h_i$,
$$\int_0^{T_i} \langle \lambda_i(t), \dot{h}_i(t) - \Phi(h_i(t), x_i(t)) \rangle \, dt
  = \langle \lambda_i(T_i), h_i(T_i) \rangle - \langle \lambda_i(0), h_i(0) \rangle
    - \int_0^{T_i} \left(\langle \dot{\lambda}_i(t), h_i(t) \rangle
      + \langle \lambda_i(t), \Phi(h_i(t), x_i(t)) \rangle\right) dt.$$ -/
theorem naedLagrangian_ibp {m n d : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x_i : ℝ → EuclideanSpace ℝ (Fin n)) (h_i lam_i : ℝ → EuclideanSpace ℝ (Fin m)) (T_i : ℝ)
    (hh_diff : ∀ t ∈ uIcc 0 T_i, DifferentiableAt ℝ h_i t)
    (hlam_diff : ∀ t ∈ uIcc 0 T_i, DifferentiableAt ℝ lam_i t)
    (hh_deriv_cont : ContinuousOn (deriv h_i) (uIcc 0 T_i))
    (hlam_deriv_cont : ContinuousOn (deriv lam_i) (uIcc 0 T_i))
    (hΦ_cont : ContinuousOn (fun t ↦ naedVectorField ξ β B (h_i t) (x_i t)) (uIcc 0 T_i)) :
    ∫ t in (0 : ℝ)..T_i, ⟪lam_i t, deriv h_i t - naedVectorField ξ β B (h_i t) (x_i t)⟫ =
      ⟪lam_i T_i, h_i T_i⟫ - ⟪lam_i 0, h_i 0⟫ -
        ∫ t in (0 : ℝ)..T_i,
          (⟪deriv lam_i t, h_i t⟫ + ⟪lam_i t, naedVectorField ξ β B (h_i t) (x_i t)⟫) := by
  have hh_cont : ContinuousOn h_i (uIcc 0 T_i) :=
    fun t ht ↦ (hh_diff t ht).continuousAt.continuousWithinAt
  have hlam_cont : ContinuousOn lam_i (uIcc 0 T_i) :=
    fun t ht ↦ (hlam_diff t ht).continuousAt.continuousWithinAt
  have h_prod_deriv : ∀ t ∈ uIcc 0 T_i,
      HasDerivAt (fun s ↦ ⟪lam_i s, h_i s⟫) (⟪lam_i t, deriv h_i t⟫ + ⟪deriv lam_i t, h_i t⟫) t :=
    fun t ht ↦ (hlam_diff t ht).hasDerivAt.inner ℝ (hh_diff t ht).hasDerivAt
  have h_int_lam_h' : IntervalIntegrable (fun t ↦ ⟪lam_i t, deriv h_i t⟫) volume 0 T_i :=
    (hlam_cont.inner hh_deriv_cont).intervalIntegrable
  have h_int_lam'_h : IntervalIntegrable (fun t ↦ ⟪deriv lam_i t, h_i t⟫) volume 0 T_i :=
    (hlam_deriv_cont.inner hh_cont).intervalIntegrable
  have h_int_lam_Φ : IntervalIntegrable
      (fun t ↦ ⟪lam_i t, naedVectorField ξ β B (h_i t) (x_i t)⟫) volume 0 T_i :=
    (hlam_cont.inner hΦ_cont).intervalIntegrable
  have h_ftc : ∫ t in (0 : ℝ)..T_i, (⟪lam_i t, deriv h_i t⟫ + ⟪deriv lam_i t, h_i t⟫) =
      ⟪lam_i T_i, h_i T_i⟫ - ⟪lam_i 0, h_i 0⟫ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt h_prod_deriv (h_int_lam_h'.add h_int_lam'_h)
  have h_split1 : ∫ t in (0 : ℝ)..T_i,
      ⟪lam_i t, deriv h_i t - naedVectorField ξ β B (h_i t) (x_i t)⟫ =
      (∫ t in (0 : ℝ)..T_i, ⟪lam_i t, deriv h_i t⟫) -
        ∫ t in (0 : ℝ)..T_i, ⟪lam_i t, naedVectorField ξ β B (h_i t) (x_i t)⟫ := by
    simp_rw [inner_sub_right]; exact intervalIntegral.integral_sub h_int_lam_h' h_int_lam_Φ
  have h_split2 : ∫ t in (0 : ℝ)..T_i,
      (⟪deriv lam_i t, h_i t⟫ + ⟪lam_i t, naedVectorField ξ β B (h_i t) (x_i t)⟫) =
      (∫ t in (0 : ℝ)..T_i, ⟪deriv lam_i t, h_i t⟫) +
        ∫ t in (0 : ℝ)..T_i, ⟪lam_i t, naedVectorField ξ β B (h_i t) (x_i t)⟫ :=
    intervalIntegral.integral_add h_int_lam'_h h_int_lam_Φ
  have h_split_ftc : (∫ t in (0 : ℝ)..T_i, ⟪lam_i t, deriv h_i t⟫) +
      (∫ t in (0 : ℝ)..T_i, ⟪deriv lam_i t, h_i t⟫) = ⟪lam_i T_i, h_i T_i⟫ - ⟪lam_i 0, h_i 0⟫ := by
    rw [← intervalIntegral.integral_add h_int_lam_h' h_int_lam'_h, h_ftc]
  linarith

/-- The ODE-constrained dataset Lagrangian
$L(\Theta, h, \lambda) = J(\Theta) + \sum_{i \in [N]} \int_0^{T_i} \langle \lambda_i(t),
\dot{h}_i(t) - \Phi(h_i(t), x_i(t)) \rangle \, dt$. -/
noncomputable def naedDatasetLagrangian {m n d N : ℕ} {Y : Type*} [Fintype Y]
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (y : Fin N → EuclideanSpace ℝ Y) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n)) (T : Fin N → ℝ)
    (h lam : Fin N → ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  naedLoss y A b (fun i ↦ h i (T i)) +
    ∑ i : Fin N, ∫ t in (0 : ℝ)..(T i),
      ⟪lam i t, deriv (h i) t - naedVectorField ξ β B (h i t) (x i t)⟫

/-- Along true solutions of the forward NAED system, the constraint integral in
`naedDatasetLagrangian` vanishes and the Lagrangian coincides with the dataset loss $J(\Theta)$. -/
theorem naedDatasetLagrangian_eq_naedLoss_of_solutions {m n d N : ℕ} {Y : Type*} [Fintype Y]
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (y : Fin N → EuclideanSpace ℝ Y) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n)) (T : Fin N → ℝ)
    (h lam : Fin N → ℝ → EuclideanSpace ℝ (Fin m))
    (h_sol : ∀ i : Fin N, ∀ t ∈ uIcc 0 (T i),
      HasDerivAt (h i) (naedVectorField ξ β B (h i t) (x i t)) t) :
    naedDatasetLagrangian ξ β B A b y x T h lam = naedLoss y A b (fun i ↦ h i (T i)) := by
  rw [naedDatasetLagrangian, add_eq_left]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h_zero : ∫ t in (0 : ℝ)..(T i),
      ⟪lam i t, deriv (h i) t - naedVectorField ξ β B (h i t) (x i t)⟫ =
      ∫ _t in (0 : ℝ)..(T i), (0 : ℝ) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [(h_sol i t ht).deriv, sub_self, inner_zero_right]
  rw [h_zero, intervalIntegral.integral_zero]

/-- **Pointwise Adjoint-Variation Pairing Derivative**: along any curve $\lambda$ satisfying the
adjoint ODE at $t \in S$ and any trajectory sensitivity $\delta h$ satisfying the linearized
variational ODE at $t \in S$, the inner product $s \mapsto \langle \lambda(s), \delta h(s) \rangle$
has derivative within $S$ equal to
$\langle \lambda(t), \delta\beta\,\Xi(h(t)) + \delta B\,x(t) \rangle =
\langle \lambda(t), \delta\beta\,\Xi(h(t)) \rangle + \langle \lambda(t), \delta B\,x(t) \rangle$. -/
theorem hasDerivWithinAt_adjoint_inner_variation {m n d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ℝ → EuclideanSpace ℝ (Fin m)) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (lam δh : ℝ → EuclideanSpace ℝ (Fin m)) (S : Set ℝ) (t : ℝ)
    (hlam : HasDerivWithinAt lam (naedAdjointVectorField ξ β (h t) (lam t)) S t)
    (hδh : HasDerivWithinAt δh
      (β (fderiv ℝ (naedDictMap ξ) (h t) (δh t)) + δβ (naedDictMap ξ (h t)) + δB (x t)) S t) :
    HasDerivWithinAt (fun s ↦ ⟪lam s, δh s⟫)
      (⟪lam t, δβ (naedDictMap ξ (h t)) + δB (x t)⟫) S t := by
  refine (hlam.inner ℝ hδh).congr_deriv ?_
  rw [inner_naedAdjointVectorField_left, add_assoc, inner_add_right]; ring

/-- At each time $t$, the directional pairing $\langle \lambda_i(t), \delta\beta\,\Xi(h_i(t))
\rangle$ equals the Frobenius inner product of the outer-product integrand
$\lambda_i(t) \Xi(h_i(t))^t$ with the standard matrix of $\delta\beta$. -/
theorem inner_adjoint_dictMap_eq_frobeniusInner {m d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h_t lam_t : EuclideanSpace ℝ (Fin m)) :
    ⟪lam_t, δβ (naedDictMap ξ h_t)⟫ =
      frobeniusInner (euclideanOuter lam_t (naedDictMap ξ h_t))
        (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin m) ℝ).toBasis δβ.toLinearMap) :=
  (frobeniusInner_euclideanOuter_toMatrix_eq_inner lam_t (naedDictMap ξ h_t) δβ).symm

/-- At each time $t$, the directional pairing $\langle \lambda_i(t), \delta B\,x_i(t) \rangle$
equals the Frobenius inner product of the outer-product integrand $\lambda_i(t) x_i(t)^t$ with the
standard matrix of $\delta B$. -/
theorem inner_adjoint_input_eq_frobeniusInner {m n : ℕ}
    (δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x_t : EuclideanSpace ℝ (Fin n)) (lam_t : EuclideanSpace ℝ (Fin m)) :
    ⟪lam_t, δB x_t⟫ =
      frobeniusInner (euclideanOuter lam_t x_t)
        (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin m) ℝ).toBasis δB.toLinearMap) :=
  (frobeniusInner_euclideanOuter_toMatrix_eq_inner lam_t x_t δB).symm

/-- **Integrated Adjoint-Variation Pairing Identity**: if $\lambda_i$ solves the adjoint ODE on
$\mathrm{uIcc}\ 0\ T_i$ with terminal value $\lambda_{T,i}$ and $\delta h_i$ solves the linearized
variational ODE on $\mathrm{uIcc}\ 0\ T_i$ with $\delta h_i(0) = 0$, then
$$\langle \lambda_{T,i}, \delta h_i(T_i) \rangle = \int_0^{T_i} \left(\langle \lambda_i(t),
\delta\beta\,\Xi(h_i(t)) \rangle + \langle \lambda_i(t), \delta B\,x_i(t) \rangle\right) dt.$$ -/
theorem adjoint_terminal_inner_eq_integral {m n d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (β δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h_i : ℝ → EuclideanSpace ℝ (Fin m)) (x_i : ℝ → EuclideanSpace ℝ (Fin n))
    (T_i : ℝ) (lam_Ti : EuclideanSpace ℝ (Fin m)) (lam_i δh_i : ℝ → EuclideanSpace ℝ (Fin m))
    (hlam : IsNAEDAdjointSolutionOn ξ β h_i T_i lam_Ti (uIcc 0 T_i) lam_i)
    (hδh : IsNAEDVariationOn ξ β δβ δB h_i x_i (uIcc 0 T_i) δh_i)
    (hΞ_cont : ContinuousOn (fun t ↦ naedDictMap ξ (h_i t)) (uIcc 0 T_i))
    (hx_cont : ContinuousOn x_i (uIcc 0 T_i)) :
    ⟪lam_Ti, δh_i T_i⟫ =
      ∫ t in (0 : ℝ)..T_i,
        (⟪lam_i t, δβ (naedDictMap ξ (h_i t))⟫ + ⟪lam_i t, δB (x_i t)⟫) := by
  have h_deriv : ∀ t ∈ uIcc 0 T_i,
      HasDerivWithinAt (fun s ↦ ⟪lam_i s, δh_i s⟫)
        (⟪lam_i t, δβ (naedDictMap ξ (h_i t))⟫ + ⟪lam_i t, δB (x_i t)⟫) (uIcc 0 T_i) t :=
    fun t ht ↦ (hasDerivWithinAt_adjoint_inner_variation ξ β δβ δB h_i x_i lam_i δh_i
      (uIcc 0 T_i) t (hlam.hasDerivWithinAt t ht) (hδh.hasDerivWithinAt t ht)).congr_deriv
      (inner_add_right _ _ _)
  have h_cont : ContinuousOn
      (fun t ↦ ⟪lam_i t, δβ (naedDictMap ξ (h_i t))⟫ + ⟪lam_i t, δB (x_i t)⟫) (uIcc 0 T_i) :=
    (hlam.continuousOn.inner (δβ.continuous.comp_continuousOn hΞ_cont)).add
      (hlam.continuousOn.inner (δB.continuous.comp_continuousOn hx_cont))
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (hlam.continuousOn.inner hδh.continuousOn)
    (fun t ht ↦
      ((h_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    h_cont.intervalIntegrable
  rw [hlam.terminal, hδh.init, inner_zero_right, sub_zero] at h_ftc
  exact h_ftc.symm

/-! ### Section 4: Concrete 1D Counterexample to Simultaneous Minus Signs -/

/-- Unit basis vector $e_0 = (1) \in \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 1)$ for the
1D adjoint-gradient benchmark system. -/
def naedCounterexampleE0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)

@[simp, grind =]
lemma naedCounterexampleE0_apply (i : Fin 1) : naedCounterexampleE0 i = 1 := rfl

@[grind =]
lemma inner_naedCounterexampleE0_self : ⟪naedCounterexampleE0, naedCounterexampleE0⟫ = 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one,
    naedCounterexampleE0_apply, mul_one]

/-- Target class probability vector $y_0 = (1, 0) \in \mathrm{EuclideanSpace}\ \mathbb{R}\
(\mathrm{Fin}\ 2)$ for the 1D adjoint-gradient benchmark system. -/
def naedCounterexampleY0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

@[grind =]
lemma sum_naedCounterexampleY0 : ∑ j : Fin 2, naedCounterexampleY0 j = 1 := by
  simp [naedCounterexampleY0, Fin.sum_univ_two]

/-- Readout continuous linear operator $A : \mathbb{R}^1 \to_L \mathbb{R}^2$ mapping $h \mapsto
(h_0, 0)$ for the 1D adjoint-gradient benchmark system. -/
noncomputable def naedCounterexampleReadout :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      ![EuclideanSpace.proj (0 : Fin 1), (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)])

@[simp, grind =]
lemma naedCounterexampleReadout_apply_zero (h : EuclideanSpace ℝ (Fin 1)) :
    naedCounterexampleReadout h 0 = h 0 := rfl

@[simp, grind =]
lemma naedCounterexampleReadout_apply_one (h : EuclideanSpace ℝ (Fin 1)) :
    naedCounterexampleReadout h 1 = 0 := rfl

/-- At logit $z = 0 \in \mathbb{R}^2$, the softmax coordinates are $\sigma(0)_0 = \sigma(0)_1 =
1/2$. -/
private lemma softmax_zero_fin2 (j : Fin 2) :
    softmax (0 : EuclideanSpace ℝ (Fin 2)) j = 1 / 2 := by
  rw [softmax_apply, Fin.sum_univ_two]; simp only [PiLp.zero_apply, Real.exp_zero]; norm_num

/-- For the 1D system with $A(h) = (h_0, 0)$, $b = 0$, $y_0 = (1, 0)$, and $h_T = 0$, the `(11b)`
terminal adjoint vector is $\mathrm{naedAdjointTerminal}\ 1\ y_0\ A\ 0\ 0 = (-1/2) e_0$. -/
lemma naedAdjointTerminal_counterexample_eq :
    naedAdjointTerminal 1 naedCounterexampleY0 naedCounterexampleReadout 0 0 =
      (-1 / 2 : ℝ) • naedCounterexampleE0 := by
  apply ext_inner_right ℝ; intro v
  rw [inner_naedAdjointTerminal, inner_smul_left, RCLike.conj_to_real]
  simp only [Nat.cast_one, inv_one, neg_one_mul, map_zero, add_zero,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_one, PiLp.sub_apply, softmax_zero_fin2,
    naedCounterexampleReadout_apply_zero, naedCounterexampleReadout_apply_one,
    naedCounterexampleE0_apply]
  dsimp only [naedCounterexampleY0]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- **Concrete 1D Counterexample to Simultaneous Minus Signs in `(10a)`–`(10b)` and `(11b)`**:
Consider the $1$-sample, $1$-dimensional NAED system ($N = 1, m = 1, d = 1, n = 1, \mathcal{Y} =
\mathrm{Fin}\ 2, T_1 = 1, h_0 = 0$) with constant dictionary $\xi_0(h) = 1$ (so
$D\Xi(h) = \mathrm{fderiv}\ \mathbb{R}\ (\mathrm{naedDictMap}\ \xi)\ h = 0$), constant forcing
$x_0(t) = (1)$, target label $y_0 = (1, 0)$ ($\sum_j (y_0)_j = 1$), readout $A(h) = (h_0, 0)$, and
bias $b = 0$:
1. For scalar parameters $\beta, B \in \mathbb{R}$, the curve $h_{\beta, B}(t) = (\beta + B) t e_0$
   is the unique solution of the forward NAED initial value problem on $[0, 1]$, with terminal state
   $h_{\beta, B}(1) = (\beta + B) e_0$.
2. At $(\beta, B) = (0, 0)$, the constant curve $\lambda_1(t) = (-1/2) e_0$ solves the adjoint ODE
   `(11a)` on $[0, 1]$ with the `(11b)` terminal condition
   $\lambda_1(1) = -\frac{1}{1} A^t (y_0 - \sigma(A h_{0,0}(1) + b)) = (-1/2) e_0$.
3. The true derivative of the dataset loss $J(\beta, 0)$ with respect to $\beta$ at $\beta = 0$ (and
   of $J(0, B)$ with respect to $B$ at $B = 0$) is $-1/2$, which agrees with the positive adjoint
   integral $+\int_0^1 \langle \lambda_1(t), \Xi(h_{0,0}(t)) \rangle \, dt = -1/2$, whereas the
   negated integral $-\int_0^1 \langle \lambda_1(t), \Xi(h_{0,0}(t)) \rangle \, dt = +1/2 \ne -1/2$
   has the opposite sign. -/
theorem naed_adjoint_gradient_sign_counterexample :
    let ξ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
    let x₀ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ naedCounterexampleE0
    let y : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ naedCounterexampleY0
    let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) := naedCounterexampleReadout
    let b : EuclideanSpace ℝ (Fin 2) := 0
    let paramOp : ℝ → (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
      fun c ↦ c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let h_sol : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun β_val B_val t ↦ ((β_val + B_val) * t) • naedCounterexampleE0
    let lam₁ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (-1 / 2 : ℝ) • naedCounterexampleE0
    (∀ i : Fin 1, ∑ j : Fin 2, y i j = 1) ∧
    (∀ w : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (naedDictMap ξ) (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) w ∧
        fderiv ℝ (naedDictMap ξ) w = 0) ∧
    (∀ β_val B_val : ℝ,
      IsNAEDSolutionOn ξ (paramOp β_val) (paramOp B_val) x₀ 0 (Icc 0 1) (h_sol β_val B_val)) ∧
    IsNAEDAdjointSolutionOn ξ (paramOp 0) (h_sol 0 0) 1
      (naedAdjointTerminal 1 (y 0) A b (h_sol 0 0 1)) (uIcc 0 1) lam₁ ∧
    HasDerivAt (fun β_val : ℝ ↦ naedLoss y A b (fun _ ↦ h_sol β_val 0 1)) (-1 / 2) 0 ∧
    HasDerivAt (fun B_val : ℝ ↦ naedLoss y A b (fun _ ↦ h_sol 0 B_val 1)) (-1 / 2) 0 ∧
    (∫ t in (0 : ℝ)..1, ⟪lam₁ t, naedDictMap ξ (h_sol 0 0 t)⟫) = -1 / 2 ∧
    -(∫ t in (0 : ℝ)..1, ⟪lam₁ t, naedDictMap ξ (h_sol 0 0 t)⟫) = 1 / 2 ∧
    -(∫ t in (0 : ℝ)..1, ⟪lam₁ t, naedDictMap ξ (h_sol 0 0 t)⟫) ≠ -1 / 2 := by
  intro ξ x₀ y A b paramOp h_sol lam₁
  have hy_sum : ∀ i : Fin 1, ∑ j : Fin 2, y i j = 1 := fun _ ↦ sum_naedCounterexampleY0
  have h_dict_const : naedDictMap ξ =
      Function.const (EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) := rfl
  have h_fderiv_zero : ∀ w : EuclideanSpace ℝ (Fin 1), fderiv ℝ (naedDictMap ξ) w = 0 := fun w ↦ by
    rw [h_dict_const]
    exact fderiv_const_apply (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))
  have h_dict_fderiv : ∀ w : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (naedDictMap ξ) (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) w ∧
        fderiv ℝ (naedDictMap ξ) w = 0 := fun w ↦
    ⟨hasFDerivAt_const (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) w, h_fderiv_zero w⟩
  have h_forward : ∀ β_val B_val : ℝ,
      IsNAEDSolutionOn ξ (paramOp β_val) (paramOp B_val) x₀ 0 (Icc 0 1) (h_sol β_val B_val) :=
    fun β_val B_val ↦ by
    refine IsNAEDSolutionOn.of_hasDerivWithinAt (by simp [h_sol]) fun t _ ↦ ?_
    have h_deriv : HasDerivAt (h_sol β_val B_val) ((β_val + B_val) • naedCounterexampleE0) t :=
      (((hasDerivAt_id t).const_mul (β_val + B_val)).smul_const naedCounterexampleE0).congr_deriv
        (by rw [mul_one])
    have h_rhs : naedVectorField ξ (paramOp β_val) (paramOp B_val) (h_sol β_val B_val t) (x₀ t) =
        (β_val + B_val) • naedCounterexampleE0 := by
      ext i; fin_cases i; rw [naedVectorField_def]; simp [naedDictMap_apply, ξ, paramOp, x₀]
    rw [h_rhs]; exact h_deriv.hasDerivWithinAt
  have h_h00_one : h_sol 0 0 1 = 0 := by simp [h_sol]
  have h_adj : IsNAEDAdjointSolutionOn ξ (paramOp 0) (h_sol 0 0) 1
      (naedAdjointTerminal 1 (y 0) A b (h_sol 0 0 1)) (uIcc 0 1) lam₁ := by
    refine IsNAEDAdjointSolutionOn.of_hasDerivWithinAt ?_ fun t _ ↦ ?_
    · dsimp only [lam₁, y, A, b]; rw [h_h00_one, naedAdjointTerminal_counterexample_eq]
    · have h_vf : naedAdjointVectorField ξ (paramOp 0) (h_sol 0 0 t) (lam₁ t) = 0 := by
        rw [naedAdjointVectorField_def, h_fderiv_zero (h_sol 0 0 t)]
        simp
      rw [h_vf]; exact (hasDerivAt_const t ((-1 / 2 : ℝ) • naedCounterexampleE0)).hasDerivWithinAt
  have h_deriv_β :
      HasDerivAt (fun β_val : ℝ ↦ naedLoss y A b (fun _ ↦ h_sol β_val 0 1)) (-1 / 2) 0 := by
    have h_vec : ∀ i : Fin 1,
        HasDerivAt (fun β_val : ℝ ↦ h_sol β_val 0 1) naedCounterexampleE0 0 := fun _ ↦
      ((((hasDerivAt_id (0 : ℝ)).add_const (0 : ℝ)).mul_const (1 : ℝ)).smul_const
        naedCounterexampleE0).congr_deriv (by rw [mul_one, one_smul])
    have h_loss := hasDerivAt_naedLoss_along_terminalVariation y A b
      (fun β_val _ ↦ h_sol β_val 0 1) (fun _ ↦ naedCounterexampleE0) 0 hy_sum h_vec
    refine h_loss.congr_deriv ?_; rw [Fin.sum_univ_one]; dsimp only [y, A, b]
    rw [h_h00_one, naedAdjointTerminal_counterexample_eq, inner_smul_left, RCLike.conj_to_real,
      inner_naedCounterexampleE0_self, mul_one]
  have h_deriv_B :
      HasDerivAt (fun B_val : ℝ ↦ naedLoss y A b (fun _ ↦ h_sol 0 B_val 1)) (-1 / 2) 0 := by
    have h_vec : ∀ i : Fin 1,
        HasDerivAt (fun B_val : ℝ ↦ h_sol 0 B_val 1) naedCounterexampleE0 0 := fun _ ↦
      ((((hasDerivAt_id (0 : ℝ)).const_add (0 : ℝ)).mul_const (1 : ℝ)).smul_const
        naedCounterexampleE0).congr_deriv (by rw [mul_one, one_smul])
    have h_loss := hasDerivAt_naedLoss_along_terminalVariation y A b
      (fun B_val _ ↦ h_sol 0 B_val 1) (fun _ ↦ naedCounterexampleE0) 0 hy_sum h_vec
    refine h_loss.congr_deriv ?_; rw [Fin.sum_univ_one]; dsimp only [y, A, b]
    rw [h_h00_one, naedAdjointTerminal_counterexample_eq, inner_smul_left, RCLike.conj_to_real,
      inner_naedCounterexampleE0_self, mul_one]
  have h_int : (∫ t in (0 : ℝ)..1, ⟪lam₁ t, naedDictMap ξ (h_sol 0 0 t)⟫) = -1 / 2 := by
    have h_const : ∀ t : ℝ, ⟪lam₁ t, naedDictMap ξ (h_sol 0 0 t)⟫ = -1 / 2 := fun t ↦ by
      simp [lam₁, naedDictMap_apply, ξ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp_rw [h_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  refine ⟨hy_sum, h_dict_fderiv, h_forward, h_adj, h_deriv_β, h_deriv_B, h_int, ?_, ?_⟩
  · rw [h_int]; ring
  · rw [h_int]; norm_num

end Papers.arxiv_2011_11096
