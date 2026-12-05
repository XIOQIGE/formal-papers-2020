module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saugata Purkayastha, Sukannya Purkayastha,
   "A Variant of Gradient Descent Algorithm Based on Gradient Averaging", arXiv:2012.02387 (v1),
   https://arxiv.org/abs/2012.02387. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2012_02387.Convergence
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Quadratic Form Analysis and Spectral Comparison of `Grad-Avg` and Gradient Descent

This module formalizes the mathematical analysis of quadratic form objectives
$f(x) = \frac{1}{2} \langle x, Q x \rangle$ (including the matrix form
$f(x) = \frac{1}{2} x^T Q x$ on
$\mathbb{R}^n = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ n)$) together with the
spectral formulas, operator-norm Lipschitz constant $L = \|Q\| = \max_i |\lambda_i|$, and
single-step and multi-step $O(\alpha^2)$ Taylor comparison between `Grad-Avg` and classical
gradient descent (`arXiv:2012.02387v1`, Section 5 and Appendix C).

For a symmetric continuous linear operator $Q : E \to_L[\mathbb{R}] E$ with orthonormal eigenbasis
$\{b_i\}$ and eigenvalues $\{\lambda_i\}$:
1. The quadratic objective $f(x) = \frac{1}{2} \langle x, Q x \rangle$ is smooth ($C^\infty$) with
   gradient $\nabla f(x) = Q x$, Hessian $D(\nabla f)(x) = Q$, and gradient Lipschitz constant
   $L = \|Q\| = \max_i |\lambda_i|$.
2. Classical gradient descent iterates satisfy the spectral expansion
   $$x_t = \sum_i (1 - \alpha \lambda_i)^t \langle b_i, x_0 \rangle b_i,$$
   converging to $0$ (when $Q$ is positive definite) or to the orthogonal projection onto $\ker Q$
   (when $Q$ is positive semidefinite) for $0 < \alpha < \frac{2}{L}$, and diverging to $-\infty$
   in objective value along negative-eigenvalue directions at strict saddles (extended to random /
   Lebesgue-almost-everywhere initialization in `Papers/arxiv_2012_02387/SaddleAnalysis.lean`).
3. For any objective $J : E \to \mathbb{R}$, the difference between a single `Grad-Avg` step and a
   gradient descent step is
   $$\mathrm{gradAvgStep}\ J\ \alpha\ x - \mathrm{gdStep}\ J\ \alpha\ x =
     -\frac{\alpha}{2}\bigl(\nabla J(x - \alpha \nabla J(x)) - \nabla J(x)\bigr),$$
   which is $O(\alpha^2)$ as $\alpha \to 0$ when $\nabla J$ is $L$-Lipschitz and satisfies the
   second-order Taylor expansion $x - \alpha \nabla J(x) + \frac{\alpha^2}{2} H(\nabla J(x)) +
   o(\alpha^2)$ when $\nabla J$ has Fréchet derivative $H$ at $x$.
4. On the quadratic form $f(x) = \frac{1}{2}\langle x, Q x \rangle$, the `Grad-Avg` iterates satisfy
   the exact spectral formula
   $$\theta_t = \sum_i \left(1 - \alpha \lambda_i + \frac{(\alpha \lambda_i)^2}{2}\right)^t
     \langle b_i, x_0 \rangle b_i,$$
   differ from the classical gradient descent iterate $x_t$ by $O(\alpha^2)$ at every fixed step
   $t \in \mathbb{N}$ as $\alpha \to 0$, and converge to the exact same minimizer as classical
   gradient descent for $0 < \alpha < \frac{2}{L}$.

## Main declarations

* `Papers.arxiv_2012_02387.quadraticFormObj`,
  `Papers.arxiv_2012_02387.isSymmetric_toEuclideanLin_of_isSymm`,
  `Papers.arxiv_2012_02387.quadraticFormObj_toEuclideanLin`,
  `Papers.arxiv_2012_02387.hasGradientAt_quadraticFormObj`,
  `Papers.arxiv_2012_02387.gradient_quadraticFormObj`,
  `Papers.arxiv_2012_02387.hasFDerivAt_gradient_quadraticFormObj`,
  `Papers.arxiv_2012_02387.fderiv_gradient_quadraticFormObj`,
  `Papers.arxiv_2012_02387.contDiff_quadraticFormObj`,
  `Papers.arxiv_2012_02387.lipschitzWith_gradient_quadraticFormObj`,
  `Papers.arxiv_2012_02387.abs_eigenvalue_le_opNorm`,
  `Papers.arxiv_2012_02387.opNorm_le_of_abs_eigenvalues_le`,
  `Papers.arxiv_2012_02387.opNorm_eq_sup'_abs_eigenvalues`: quadratic form objective
  $f(x) = \frac{1}{2}\langle x, Q x \rangle$, matrix form $\frac{1}{2} x^T Q x$, gradient
  $\nabla f(x) = Q x$, Hessian $D(\nabla f)(x) = Q$, smoothness, and
  $L = \|Q\| = \max_i |\lambda_i|$.
* `Papers.arxiv_2012_02387.gdStep_quadraticFormObj`,
  `Papers.arxiv_2012_02387.inner_eigenvec_gdIter_quadraticFormObj`,
  `Papers.arxiv_2012_02387.gdIter_quadraticFormObj_eigenbasis`,
  `Papers.arxiv_2012_02387.gdIter_quadraticFormObj_standardBasis`,
  `Papers.arxiv_2012_02387.tendsto_gdIter_quadraticFormObj_zero`,
  `Papers.arxiv_2012_02387.tendsto_gdIter_quadraticFormObj_ker`,
  `Papers.arxiv_2012_02387.apply_ker_proj_eq_zero`,
  `Papers.arxiv_2012_02387.quadraticFormObj_ker_proj_eq_zero`,
  `Papers.arxiv_2012_02387.quadraticFormObj_eigenbasis_eq_sum`,
  `Papers.arxiv_2012_02387.quadraticFormObj_ker_proj_le`,
  `Papers.arxiv_2012_02387.tendsto_quadraticFormObj_gdIter_atBot_of_neg_eigenvalue`: spectral
  convergence of gradient descent for $0 < \alpha < \frac{2}{L}$ to a global minimizer and
  divergence to $-\infty$ along negative-eigenvalue eigenvector rays.
* `Papers.arxiv_2012_02387.gradAvgStep_sub_gdStep`,
  `Papers.arxiv_2012_02387.norm_gradAvgStep_sub_gdStep_le`,
  `Papers.arxiv_2012_02387.isBigO_gradAvgStep_sub_gdStep`,
  `Papers.arxiv_2012_02387.isLittleO_gradAvgStep_taylor_secondOrder`: $O(\alpha^2)$ step
  comparison and second-order Taylor expansion of `Grad-Avg` for general objectives.
* `Papers.arxiv_2012_02387.gradAvgStep_quadraticFormObj`,
  `Papers.arxiv_2012_02387.gradAvgStep_sub_gdStep_quadraticFormObj`,
  `Papers.arxiv_2012_02387.norm_gradAvgStep_sub_gdStep_quadraticFormObj_le`,
  `Papers.arxiv_2012_02387.inner_eigenvec_gradAvgIter_quadraticFormObj`,
  `Papers.arxiv_2012_02387.gradAvgIter_quadraticFormObj_eigenbasis`,
  `Papers.arxiv_2012_02387.gradAvgIter_quadraticFormObj_standardBasis`,
  `Papers.arxiv_2012_02387.isBigO_gradAvgIter_sub_gdIter_quadraticFormObj`,
  `Papers.arxiv_2012_02387.tendsto_gradAvgIter_quadraticFormObj_zero`,
  `Papers.arxiv_2012_02387.tendsto_gradAvgIter_quadraticFormObj_ker`: exact quadratic update,
  spectral representation, multi-step $O(\alpha^2)$ comparison, and convergence of `Grad-Avg` on
  quadratic forms for $0 < \alpha < \frac{2}{L}$.

## Source correspondence

* Section 5 (`\label{sec:sec5}`, line 172): `quadraticFormObj`,
  `isSymmetric_toEuclideanLin_of_isSymm`, `quadraticFormObj_toEuclideanLin`,
  `hasGradientAt_quadraticFormObj`, `gradient_quadraticFormObj`,
  `hasFDerivAt_gradient_quadraticFormObj`, `fderiv_gradient_quadraticFormObj`,
  `contDiff_quadraticFormObj`, `lipschitzWith_gradient_quadraticFormObj`,
  `opNorm_eq_sup'_abs_eigenvalues`.
* Section 5 (Eq. (9) `\label{eq:9}`, lines 173–176): `gdStep_quadraticFormObj`,
  `inner_eigenvec_gdIter_quadraticFormObj`, `gdIter_quadraticFormObj_eigenbasis`,
  `gdIter_quadraticFormObj_standardBasis`, `tendsto_gdIter_quadraticFormObj_zero`,
  `tendsto_gdIter_quadraticFormObj_ker`, `apply_ker_proj_eq_zero`,
  `quadraticFormObj_ker_proj_eq_zero`, `quadraticFormObj_eigenbasis_eq_sum`,
  `quadraticFormObj_ker_proj_le`, `tendsto_quadraticFormObj_gdIter_atBot_of_neg_eigenvalue`.
* Section 5 (Taylor expansion and `Grad-Avg` vs. GD comparison, line 177) & Appendix C (line 45):
  `gradAvgStep_sub_gdStep`, `norm_gradAvgStep_sub_gdStep_le`, `isBigO_gradAvgStep_sub_gdStep`,
  `isLittleO_gradAvgStep_taylor_secondOrder`, `gradAvgStep_quadraticFormObj`,
  `gradAvgStep_sub_gdStep_quadraticFormObj`, `norm_gradAvgStep_sub_gdStep_quadraticFormObj_le`,
  `inner_eigenvec_gradAvgIter_quadraticFormObj`, `gradAvgIter_quadraticFormObj_eigenbasis`,
  `gradAvgIter_quadraticFormObj_standardBasis`, `isBigO_gradAvgIter_sub_gdIter_quadraticFormObj`,
  `tendsto_gradAvgIter_quadraticFormObj_zero`, `tendsto_gradAvgIter_quadraticFormObj_ker`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2012_02387/SaddleAnalysis.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2012_02387

open Asymptotics Filter InnerProductSpace Set
open scoped Gradient NNReal RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Section 5: Quadratic Form Objective, Gradient, and Hessian -/

/-- The quadratic form objective $f(x) = \frac{1}{2} \langle x, Q x \rangle$ associated with a
continuous linear operator $Q : E \to_L[\mathbb{R}] E$ on a real inner product space $E$. -/
noncomputable def quadraticFormObj (Q : E →L[ℝ] E) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ

omit [CompleteSpace E] in
theorem quadraticFormObj_def (Q : E →L[ℝ] E) (x : E) :
    quadraticFormObj Q x = (1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ :=
  rfl

omit [CompleteSpace E] in
@[simp, grind =]
theorem quadraticFormObj_zero (Q : E →L[ℝ] E) :
    quadraticFormObj Q 0 = 0 := by
  simp [quadraticFormObj]

omit [CompleteSpace E] in
theorem quadraticFormObj_smul (Q : E →L[ℝ] E) (c : ℝ) (x : E) :
    quadraticFormObj Q (c • x) = c ^ 2 * quadraticFormObj Q x := by
  simp only [quadraticFormObj, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

omit [CompleteSpace E] in
theorem quadraticFormObj_neg (Q : E →L[ℝ] E) (x : E) :
    quadraticFormObj Q (-x) = quadraticFormObj Q x := by
  simpa using quadraticFormObj_smul Q (-1) x

/-- When $Q : E \to_L[\mathbb{R}] E$ is symmetric
($\langle Q x, y \rangle = \langle x, Q y \rangle$), the quadratic objective
$f(x) = \frac{1}{2} \langle x, Q x \rangle$ has Fréchet derivative $\langle Q x, \cdot \rangle$
at $x$. -/
theorem hasFDerivAt_quadraticFormObj {Q : E →L[ℝ] E}
    (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) (x : E) :
    HasFDerivAt (quadraticFormObj Q) (toDual ℝ E (Q x)) x := by
  have hinner : HasFDerivAt (fun y : E ↦ ⟪y, Q y⟫_ℝ)
      ((fderivInnerCLM ℝ (x, Q x)).comp ((ContinuousLinearMap.id ℝ E).prod Q)) x :=
    (hasFDerivAt_id x).inner ℝ Q.hasFDerivAt
  refine (hinner.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    toDual_apply_apply, smul_eq_mul]
  have hsymm : ⟪x, Q v⟫_ℝ = ⟪Q x, v⟫_ℝ := (hQ x v).symm
  have hcomm : ⟪v, Q x⟫_ℝ = ⟪Q x, v⟫_ℝ := real_inner_comm (Q x) v
  linarith

/-- When $Q : E \to_L[\mathbb{R}] E$ is symmetric, the quadratic objective
$f(x) = \frac{1}{2} \langle x, Q x \rangle$ has gradient $\nabla f(x) = Q x$ at every $x \in E$. -/
theorem hasGradientAt_quadraticFormObj {Q : E →L[ℝ] E} (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) (x : E) :
    HasGradientAt (quadraticFormObj Q) (Q x) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_quadraticFormObj hQ x)

/-- For a symmetric continuous linear operator $Q$, the gradient of
$f(x) = \frac{1}{2} \langle x, Q x \rangle$ is $\nabla f(x) = Q x$. -/
@[simp, grind =]
theorem gradient_quadraticFormObj {Q : E →L[ℝ] E} (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) (x : E) :
    ∇ (quadraticFormObj Q) x = Q x :=
  (hasGradientAt_quadraticFormObj hQ x).gradient

/-- Function-level equality $\nabla f = Q$ for a symmetric operator $Q$. -/
theorem gradient_quadraticFormObj_eq {Q : E →L[ℝ] E} (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) :
    ∇ (quadraticFormObj Q) = Q :=
  funext (gradient_quadraticFormObj hQ)

/-- The Hessian (Fréchet derivative of the gradient $\nabla f$) of the quadratic form
$f(x) = \frac{1}{2} \langle x, Q x \rangle$ for symmetric $Q$ is $Q$ itself at every point $x$. -/
theorem hasFDerivAt_gradient_quadraticFormObj {Q : E →L[ℝ] E} (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric)
    (x : E) :
    HasFDerivAt (∇ (quadraticFormObj Q)) Q x := by
  rw [gradient_quadraticFormObj_eq hQ]
  exact Q.hasFDerivAt

/-- For symmetric $Q$, the Fréchet derivative of $\nabla f$ at $x$ equals $Q$ ($\nabla^2 f = Q$). -/
@[simp, grind =]
theorem fderiv_gradient_quadraticFormObj {Q : E →L[ℝ] E} (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric)
    (x : E) :
    fderiv ℝ (∇ (quadraticFormObj Q)) x = Q :=
  (hasFDerivAt_gradient_quadraticFormObj hQ x).fderiv

omit [CompleteSpace E] in
/-- The quadratic form objective $f(x) = \frac{1}{2} \langle x, Q x \rangle$ is $C^\infty$-smooth
on $E$. -/
theorem contDiff_quadraticFormObj (Q : E →L[ℝ] E) :
    ContDiff ℝ ⊤ (quadraticFormObj Q) :=
  contDiff_const.mul (contDiff_id.inner ℝ Q.contDiff)

omit [CompleteSpace E] in
/-- The quadratic form objective $f(x) = \frac{1}{2} \langle x, Q x \rangle$ is $C^2$ on $E$. -/
theorem contDiff_two_quadraticFormObj (Q : E →L[ℝ] E) :
    ContDiff ℝ 2 (quadraticFormObj Q) :=
  (contDiff_quadraticFormObj Q).of_le le_top

omit [CompleteSpace E] in
/-- The quadratic form objective $f(x) = \frac{1}{2} \langle x, Q x \rangle$ is $C^1$ on $E$. -/
theorem contDiff_one_quadraticFormObj (Q : E →L[ℝ] E) :
    ContDiff ℝ 1 (quadraticFormObj Q) :=
  (contDiff_quadraticFormObj Q).of_le le_top

/-- For symmetric $Q$, the gradient $\nabla f = Q$ is Lipschitz continuous with Lipschitz constant
$\|Q\|_+$. -/
theorem lipschitzWith_gradient_quadraticFormObj {Q : E →L[ℝ] E}
    (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) :
    LipschitzWith ‖Q‖₊ (∇ (quadraticFormObj Q)) := by
  rw [gradient_quadraticFormObj_eq hQ]
  exact Q.lipschitzWith

/-- A real symmetric $n \times n$ matrix $M$ induces a symmetric continuous linear operator on
$\mathbb{R}^n = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ n)$. -/
theorem isSymmetric_toEuclideanLin_of_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) :
    (M.toEuclideanLin.toContinuousLinearMap :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, LinearMap.coe_toContinuousLinearMap',
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : M j i = M i j := congrFun (congrFun hM i) j
  rw [hij]
  ring

/-- For an $n \times n$ real matrix $M$, `quadraticFormObj` agrees with the matrix quadratic form
$f(x) = \frac{1}{2} x^T M x$. -/
theorem quadraticFormObj_toEuclideanLin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadraticFormObj M.toEuclideanLin.toContinuousLinearMap x =
      (1 / 2 : ℝ) * dotProduct x.ofLp (M.mulVec x.ofLp) := by
  simp only [quadraticFormObj, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

omit [CompleteSpace E] in
/-- Every real eigenvalue $\lambda$ of a continuous linear operator $Q$ satisfies
$|\lambda| \le \|Q\|$. -/
theorem abs_eigenvalue_le_opNorm {Q : E →L[ℝ] E} {v : E} {lam : ℝ}
    (hv : Q v = lam • v) (hv_ne : v ≠ 0) :
    |lam| ≤ ‖Q‖ := by
  have h1 := Q.le_opNorm v
  rw [hv, norm_smul, Real.norm_eq_abs] at h1
  exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hv_ne)

omit [CompleteSpace E] in
/-- If $Q$ is diagonalized by a finite orthonormal eigenbasis $\{b_i\}$ with eigenvalues
$\{\lambda_i\}$ satisfying $|\lambda_i| \le L$ ($L \ge 0$), then $\|Q\| \le L$. -/
theorem opNorm_le_of_abs_eigenvalues_le {ι : Type*} [Fintype ι] {Q : E →L[ℝ] E}
    (b : OrthonormalBasis ι ℝ E) {eig : ι → ℝ} (heig : ∀ i, Q (b i) = eig i • b i)
    {L : ℝ} (hL : 0 ≤ L) (hle : ∀ i, |eig i| ≤ L) :
    ‖Q‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound Q hL fun x ↦ ?_
  have hQx : Q x = ∑ i, (eig i * ⟪b i, x⟫_ℝ) • b i := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, heig i, smul_smul, mul_comm]
  have hrepr : ∀ i, b.repr (Q x) i = eig i * b.repr x i := by
    intro i
    rw [b.repr_apply_apply, hQx, inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one,
        b.repr_apply_apply]
    · intro j _ hji
      rw [real_inner_smul_right, b.orthonormal.inner_eq_zero hji.symm, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hsq : ‖Q x‖ ^ 2 ≤ (L * ‖x‖) ^ 2 := by
    rw [← b.repr.norm_map (Q x), ← b.repr.norm_map x, mul_pow,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hrepr i, mul_pow]
    have heig_sq : eig i ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs (eig i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hle i) 2
    exact mul_le_mul_of_nonneg_right heig_sq (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hL (norm_nonneg x))

omit [CompleteSpace E] in
/-- For a continuous linear operator $Q$ with a nonempty finite orthonormal eigenbasis $\{b_i\}$ and
eigenvalues $\{\lambda_i\}$, the operator norm (gradient Lipschitz constant) equals
$\max_i |\lambda_i|$. -/
theorem opNorm_eq_sup'_abs_eigenvalues {ι : Type*} [Fintype ι] [Nonempty ι] {Q : E →L[ℝ] E}
    (b : OrthonormalBasis ι ℝ E) {eig : ι → ℝ} (heig : ∀ i, Q (b i) = eig i • b i) :
    ‖Q‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |eig i|) := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_of_abs_eigenvalues_le b heig ?_ fun i ↦ ?_
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact (abs_nonneg (eig i₀)).trans
        (Finset.le_sup' (f := fun i ↦ |eig i|) (Finset.mem_univ i₀))
    · exact Finset.le_sup' (f := fun i ↦ |eig i|) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact abs_eigenvalue_le_opNorm (heig i) (b.orthonormal.ne_zero i)

/-! ### Section 5: Spectral Formula and Convergence of Classical Gradient Descent -/

/-- A single step of classical gradient descent on $f(x) = \frac{1}{2} \langle x, Q x \rangle$
for symmetric $Q$ updates $x \mapsto x - \alpha Q x$. -/
theorem gdStep_quadraticFormObj {Q : E →L[ℝ] E} (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric)
    (α : ℝ) (x : E) :
    gdStep (quadraticFormObj Q) α x = x - α • Q x := by
  rw [gdStep_def, gradient_quadraticFormObj hQ]

/-- Along an eigenvector $v$ of a symmetric operator $Q$ with eigenvalue $\lambda$
($Q v = \lambda v$), the inner product $\langle v, x_t \rangle$ of the gradient descent iterate
$x_t$ evolves as $(1 - \alpha \lambda)^t \langle v, x_0 \rangle$. -/
theorem inner_eigenvec_gdIter_quadraticFormObj {Q : E →L[ℝ] E}
    (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) {v : E} {lam : ℝ} (hv : Q v = lam • v)
    (α : ℝ) (x₀ : E) (t : ℕ) :
    ⟪v, gdIter (quadraticFormObj Q) α x₀ t⟫_ℝ = (1 - α * lam) ^ t * ⟪v, x₀⟫_ℝ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [gdIter_succ, gdStep_quadraticFormObj hQ, inner_sub_right, real_inner_smul_right,
      ← hQ.apply_clm v _, hv, real_inner_smul_left, ih]
    ring

/-- Spectral expansion of the gradient descent iterates $x_t$ for the quadratic form
$f(x) = \frac{1}{2} \langle x, Q x \rangle$ in an orthonormal eigenbasis $\{b_i\}$ of $Q$ with
eigenvalues $\{\lambda_i\}$:
$$x_t = \sum_i (1 - \alpha \lambda_i)^t \langle b_i, x_0 \rangle b_i.$$ -/
theorem gdIter_quadraticFormObj_eigenbasis {ι : Type*} [Fintype ι] {Q : E →L[ℝ] E}
    (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) (b : OrthonormalBasis ι ℝ E) {eig : ι → ℝ}
    (heig : ∀ i, Q (b i) = eig i • b i) (α : ℝ) (x₀ : E) (t : ℕ) :
    gdIter (quadraticFormObj Q) α x₀ t =
      ∑ i, ((1 - α * eig i) ^ t * ⟪b i, x₀⟫_ℝ) • b i := by
  nth_rw 1 [← b.sum_repr' (gdIter (quadraticFormObj Q) α x₀ t)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_eigenvec_gdIter_quadraticFormObj hQ (heig i) α x₀ t]

/-- Spectral expansion of the gradient descent iterate at step $t + 1$ in an orthonormal
eigenbasis $\{b_i\}$ of $Q$:
$$x_{t+1} = \sum_i (1 - \alpha \lambda_i)^{t+1} \langle b_i, x_0 \rangle b_i.$$ -/
theorem gdIter_quadraticFormObj_eigenbasis_succ {ι : Type*} [Fintype ι] {Q : E →L[ℝ] E}
    (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) (b : OrthonormalBasis ι ℝ E) {eig : ι → ℝ}
    (heig : ∀ i, Q (b i) = eig i • b i) (α : ℝ) (x₀ : E) (t : ℕ) :
    gdIter (quadraticFormObj Q) α x₀ (t + 1) =
      ∑ i, ((1 - α * eig i) ^ (t + 1) * ⟪b i, x₀⟫_ℝ) • b i :=
  gdIter_quadraticFormObj_eigenbasis hQ b heig α x₀ (t + 1)

/-- Spectral expansion of the gradient descent iterate $x_{t+1}$ on
$\mathbb{R}^n = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ n)$ when the standard basis
vectors $e_i = \mathrm{EuclideanSpace.single}\ i\ 1$ are eigenvectors of $Q$ with eigenvalues
$\lambda_i$:
$$x_{t+1} = \sum_{i=1}^n (1 - \alpha \lambda_i)^{t+1} \langle e_i, x_0 \rangle e_i.$$ -/
theorem gdIter_quadraticFormObj_standardBasis {n : ℕ}
    {Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hQ : (Q : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric)
    {eig : Fin n → ℝ}
    (heig : ∀ i : Fin n,
      Q (EuclideanSpace.single i (1 : ℝ)) = eig i • EuclideanSpace.single i (1 : ℝ))
    (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    gdIter (quadraticFormObj Q) α x₀ (t + 1) =
      ∑ i : Fin n,
        ((1 - α * eig i) ^ (t + 1) * ⟪EuclideanSpace.single i (1 : ℝ), x₀⟫_ℝ) •
          EuclideanSpace.single i (1 : ℝ) := by
  have hbasis : ∀ i : Fin n,
      Q (EuclideanSpace.basisFun (Fin n) ℝ i) =
        eig i • EuclideanSpace.basisFun (Fin n) ℝ i := by
    intro i
    simpa only [EuclideanSpace.basisFun_apply] using heig i
  simpa only [EuclideanSpace.basisFun_apply] using
    gdIter_quadraticFormObj_eigenbasis_succ hQ (EuclideanSpace.basisFun (Fin n) ℝ) hbasis α x₀ t

/-- If $0 < \lambda \le L$, $L > 0$, and $0 < \alpha < \frac{2}{L}$, the gradient descent spectral
factor satisfies $|1 - \alpha \lambda| < 1$. -/
private theorem abs_one_sub_mul_lt_one {lam L α : ℝ} (hlam : 0 < lam) (hlamL : lam ≤ L)
    (hL : 0 < L) (hα₀ : 0 < α) (hαL : α < 2 / L) :
    |1 - α * lam| < 1 := by
  have hprod_pos : 0 < α * lam := mul_pos hα₀ hlam
  have hprod_le : α * lam ≤ α * L := mul_le_mul_of_nonneg_left hlamL hα₀.le
  have hαL' : α * L < 2 := (lt_div_iff₀ hL).mp hαL
  rw [abs_lt]
  constructor <;> linarith

/-- When $Q$ is symmetric and positive definite with eigenvalues $0 < \lambda_i \le L$ ($L > 0$) in
an orthonormal eigenbasis $\{b_i\}$ and the step size satisfies $0 < \alpha < \frac{2}{L}$, the
gradient descent iterates $x_t$ converge to the unique global minimizer $0$ as $t \to \infty$. -/
theorem tendsto_gdIter_quadraticFormObj_zero {ι : Type*} [Fintype ι] {Q : E →L[ℝ] E}
    (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) (b : OrthonormalBasis ι ℝ E) {eig : ι → ℝ} {L α : ℝ}
    (heig : ∀ i, Q (b i) = eig i • b i) (hpos : ∀ i, 0 < eig i) (hle : ∀ i, eig i ≤ L)
    (hL : 0 < L) (hα₀ : 0 < α) (hαL : α < 2 / L) (x₀ : E) :
    Tendsto (gdIter (quadraticFormObj Q) α x₀) atTop (𝓝 0) := by
  have hfun : gdIter (quadraticFormObj Q) α x₀ =
      fun t ↦ ∑ i, ((1 - α * eig i) ^ t * ⟪b i, x₀⟫_ℝ) • b i :=
    funext (gdIter_quadraticFormObj_eigenbasis hQ b heig α x₀)
  rw [hfun]
  have h : (0 : E) = ∑ _i : ι, (0 : E) := by simp
  rw [h]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  have habs : |1 - α * eig i| < 1 := abs_one_sub_mul_lt_one (hpos i) (hle i) hL hα₀ hαL
  have hpow : Tendsto (fun t : ℕ ↦ (1 - α * eig i) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
  have hmul : Tendsto (fun t : ℕ ↦ (1 - α * eig i) ^ t * ⟪b i, x₀⟫_ℝ) atTop (𝓝 0) := by
    simpa only [zero_mul] using hpow.mul_const ⟪b i, x₀⟫_ℝ
  simpa only [zero_smul] using hmul.smul_const (b i)

/-- When $Q$ is symmetric and positive semidefinite with eigenvalues $0 \le \lambda_i \le L$
($L > 0$) in an orthonormal eigenbasis $\{b_i\}$ and $0 < \alpha < \frac{2}{L}$, the gradient
descent iterates $x_t$ converge as $t \to \infty$ to the orthogonal projection of $x_0$ onto
$\ker Q$:
$$\lim_{t \to \infty} x_t = \sum_{i : \lambda_i = 0} \langle b_i, x_0 \rangle b_i.$$ -/
theorem tendsto_gdIter_quadraticFormObj_ker {ι : Type*} [Fintype ι] {Q : E →L[ℝ] E}
    (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) (b : OrthonormalBasis ι ℝ E) {eig : ι → ℝ}
    [DecidablePred (fun i ↦ eig i = 0)] {L α : ℝ}
    (heig : ∀ i, Q (b i) = eig i • b i) (hnonneg : ∀ i, 0 ≤ eig i) (hle : ∀ i, eig i ≤ L)
    (hL : 0 < L) (hα₀ : 0 < α) (hαL : α < 2 / L) (x₀ : E) :
    Tendsto (gdIter (quadraticFormObj Q) α x₀) atTop
      (𝓝 (∑ i ∈ Finset.univ.filter (fun i ↦ eig i = 0), ⟪b i, x₀⟫_ℝ • b i)) := by
  have hfun : gdIter (quadraticFormObj Q) α x₀ =
      fun t ↦ ∑ i, ((1 - α * eig i) ^ t * ⟪b i, x₀⟫_ℝ) • b i :=
    funext (gdIter_quadraticFormObj_eigenbasis hQ b heig α x₀)
  rw [hfun, Finset.sum_filter]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  by_cases h0 : eig i = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ (h h0).elim]
    have hconst : (fun t : ℕ ↦ ((1 - α * eig i) ^ t * ⟪b i, x₀⟫_ℝ) • b i) =
        fun _ ↦ ⟪b i, x₀⟫_ℝ • b i := by
      ext t
      simp [h0]
    rw [hconst]
    exact tendsto_const_nhds
  · rw [ite_eq_right_iff.mpr fun h ↦ (h0 h).elim]
    have hpos : 0 < eig i := lt_of_le_of_ne (hnonneg i) (Ne.symm h0)
    have habs : |1 - α * eig i| < 1 := abs_one_sub_mul_lt_one hpos (hle i) hL hα₀ hαL
    have hpow : Tendsto (fun t : ℕ ↦ (1 - α * eig i) ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
    have hmul : Tendsto (fun t : ℕ ↦ (1 - α * eig i) ^ t * ⟪b i, x₀⟫_ℝ) atTop (𝓝 0) := by
      simpa only [zero_mul] using hpow.mul_const ⟪b i, x₀⟫_ℝ
    simpa only [zero_smul] using hmul.smul_const (b i)

omit [CompleteSpace E] in
/-- The limit $\sum_{i : \lambda_i = 0} \langle b_i, x_0 \rangle b_i$ of gradient descent and
`Grad-Avg` in the positive semidefinite case lies in $\ker Q$. -/
theorem apply_ker_proj_eq_zero {ι : Type*} [Fintype ι] {Q : E →L[ℝ] E}
    (b : OrthonormalBasis ι ℝ E) {eig : ι → ℝ} [DecidablePred (fun i ↦ eig i = 0)]
    (heig : ∀ i, Q (b i) = eig i • b i) (x₀ : E) :
    Q (∑ i ∈ Finset.univ.filter (fun i ↦ eig i = 0), ⟪b i, x₀⟫_ℝ • b i) = 0 := by
  rw [map_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have h0 : eig i = 0 := (Finset.mem_filter.mp hi).2
  rw [map_smul, heig i, h0, zero_smul, smul_zero]

omit [CompleteSpace E] in
/-- The quadratic form objective vanishes at the kernel projection limit
$\sum_{i : \lambda_i = 0} \langle b_i, x_0 \rangle b_i$. -/
theorem quadraticFormObj_ker_proj_eq_zero {ι : Type*} [Fintype ι] {Q : E →L[ℝ] E}
    (b : OrthonormalBasis ι ℝ E) {eig : ι → ℝ} [DecidablePred (fun i ↦ eig i = 0)]
    (heig : ∀ i, Q (b i) = eig i • b i) (x₀ : E) :
    quadraticFormObj Q (∑ i ∈ Finset.univ.filter (fun i ↦ eig i = 0), ⟪b i, x₀⟫_ℝ • b i) = 0 := by
  rw [quadraticFormObj, apply_ker_proj_eq_zero b heig x₀, inner_zero_right, mul_zero]

omit [CompleteSpace E] in
/-- Spectral representation of the quadratic form objective
$f(x) = \frac{1}{2} \langle x, Q x \rangle$ in an orthonormal eigenbasis $\{b_i\}$ of $Q$ with
eigenvalues $\{\lambda_i\}$:
$$f(x) = \frac{1}{2} \sum_i \lambda_i \langle b_i, x \rangle^2.$$ -/
theorem quadraticFormObj_eigenbasis_eq_sum {ι : Type*} [Fintype ι] {Q : E →L[ℝ] E}
    (b : OrthonormalBasis ι ℝ E) {eig : ι → ℝ}
    (heig : ∀ i, Q (b i) = eig i • b i) (x : E) :
    quadraticFormObj Q x = (1 / 2 : ℝ) * ∑ i, eig i * ⟪b i, x⟫_ℝ ^ 2 := by
  rw [quadraticFormObj]
  congr 1
  have hQx : Q x = ∑ i, (⟪b i, x⟫_ℝ * eig i) • b i := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, heig i, smul_smul]
  rw [hQx, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, real_inner_comm (b i) x]
  ring

omit [CompleteSpace E] in
/-- When $Q$ is positive semidefinite ($\lambda_i \ge 0$ in an orthonormal eigenbasis $\{b_i\}$),
the kernel projection limit $\sum_{i : \lambda_i = 0} \langle b_i, x_0 \rangle b_i$ is a global
minimizer of `quadraticFormObj Q`. -/
theorem quadraticFormObj_ker_proj_le {ι : Type*} [Fintype ι] {Q : E →L[ℝ] E}
    (b : OrthonormalBasis ι ℝ E) {eig : ι → ℝ} [DecidablePred (fun i ↦ eig i = 0)]
    (heig : ∀ i, Q (b i) = eig i • b i) (hnonneg : ∀ i, 0 ≤ eig i) (x₀ y : E) :
    quadraticFormObj Q (∑ i ∈ Finset.univ.filter (fun i ↦ eig i = 0), ⟪b i, x₀⟫_ℝ • b i) ≤
      quadraticFormObj Q y := by
  rw [quadraticFormObj_ker_proj_eq_zero b heig x₀, quadraticFormObj_eigenbasis_eq_sum b heig y]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact mul_nonneg (hnonneg i) (sq_nonneg _)

/-- If $x_0 = c v$ lies along an eigenvector $v$ of symmetric $Q$ with eigenvalue $\lambda$, then
every gradient descent iterate remains on the ray spanned by $v$:
$x_t = ((1 - \alpha \lambda)^t c) v$. -/
theorem gdIter_quadraticFormObj_eigenvec {Q : E →L[ℝ] E} (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric)
    {v : E} {lam : ℝ} (hv : Q v = lam • v) (α c : ℝ) (t : ℕ) :
    gdIter (quadraticFormObj Q) α (c • v) t = ((1 - α * lam) ^ t * c) • v := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [gdIter_succ, ih, gdStep_quadraticFormObj hQ, map_smul, hv, smul_smul, smul_smul,
      ← sub_smul]
    congr 1
    ring

/-- At a strict saddle where $Q$ has a negative eigenvalue $\lambda < 0$ with eigenvector $v \ne 0$,
gradient descent with any positive step size $\alpha > 0$ initialized at $x_0 = c v$ ($c \ne 0$)
diverges to $-\infty$ in objective value:
$\lim_{t \to \infty} f(x_t) = -\infty$. -/
theorem tendsto_quadraticFormObj_gdIter_atBot_of_neg_eigenvalue {Q : E →L[ℝ] E}
    (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) {v : E} {lam α c : ℝ}
    (hv : Q v = lam • v) (hv_ne : v ≠ 0) (hlam : lam < 0) (hα : 0 < α) (hc : c ≠ 0) :
    Tendsto (fun t ↦ quadraticFormObj Q (gdIter (quadraticFormObj Q) α (c • v) t))
      atTop atBot := by
  have hval : (fun t ↦ quadraticFormObj Q (gdIter (quadraticFormObj Q) α (c • v) t)) =
      fun t ↦ ((1 - α * lam) ^ 2) ^ t * (c ^ 2 * ((1 / 2 : ℝ) * lam * ‖v‖ ^ 2)) := by
    ext t
    rw [gdIter_quadraticFormObj_eigenvec hQ hv α c t, quadraticFormObj_smul,
      quadraticFormObj, hv, real_inner_smul_right, real_inner_self_eq_norm_sq,
      mul_pow, ← pow_mul, mul_comm t 2, pow_mul]
    ring
  rw [hval]
  have hone_lt : 1 < (1 - α * lam) ^ 2 := by
    have h1 : 1 < 1 - α * lam := by nlinarith
    nlinarith
  have hpow : Tendsto (fun t : ℕ ↦ ((1 - α * lam) ^ 2) ^ t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hone_lt
  have hconst_neg : c ^ 2 * ((1 / 2 : ℝ) * lam * ‖v‖ ^ 2) < 0 := by
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    exact mul_neg_of_pos_of_neg hc2 (mul_neg_of_neg_of_pos (by linarith) hv2)
  exact hpow.atTop_mul_const_of_neg hconst_neg

/-! ### Section 5: Taylor Expansion and $O(\alpha^2)$ Comparison of `Grad-Avg` and GD -/

/-- Exact difference between a single `Grad-Avg` step and a classical gradient descent step for any
objective $J : E \to \mathbb{R}$:
$$\mathrm{gradAvgStep}\ J\ \alpha\ x - \mathrm{gdStep}\ J\ \alpha\ x =
  -\frac{\alpha}{2}\bigl(\nabla J(x - \alpha \nabla J(x)) - \nabla J(x)\bigr).$$ -/
theorem gradAvgStep_sub_gdStep (J : E → ℝ) (α : ℝ) (x : E) :
    gradAvgStep J α x - gdStep J α x =
      -(α / 2) • (∇ J (x - α • ∇ J x) - ∇ J x) := by
  rw [gradAvgStep_def, gradAvgPredictor_def, gdStep_def]
  set v₁ : E := ∇ J x
  set v₂ : E := ∇ J (x - α • v₁)
  have hhalf : α * (1 / 2 : ℝ) = α / 2 := by ring
  have h1 : α • (1 / 2 : ℝ) • (v₁ + v₂) = (α / 2) • v₁ + (α / 2) • v₂ := by
    rw [smul_smul, hhalf, smul_add]
  have h2 : α • v₁ = (α / 2) • v₁ + (α / 2) • v₁ := by
    rw [← add_smul, add_halves]
  rw [h1, smul_sub, neg_smul, neg_smul, h2]
  abel

/-- When $\nabla J$ is $L$-Lipschitz continuous, the norm of the difference between a single
`Grad-Avg` step and a classical gradient descent step is bounded by
$\frac{1}{2} L \|\nabla J(x)\| \alpha^2$. -/
theorem norm_gradAvgStep_sub_gdStep_le {J : E → ℝ} {L : ℝ≥0}
    (hLip : LipschitzWith L (∇ J)) (α : ℝ) (x : E) :
    ‖gradAvgStep J α x - gdStep J α x‖ ≤ (1 / 2 : ℝ) * (L : ℝ) * ‖∇ J x‖ * α ^ 2 := by
  rw [gradAvgStep_sub_gdStep, norm_smul, Real.norm_eq_abs, abs_neg, abs_div, Nat.abs_ofNat]
  have hpred : ‖∇ J (x - α • ∇ J x) - ∇ J x‖ ≤ (L : ℝ) * |α| * ‖∇ J x‖ :=
    norm_gradient_gradAvgPredictor_sub_le' hLip α x
  have hmul := mul_le_mul_of_nonneg_left hpred (by positivity : 0 ≤ |α| / 2)
  have hsq : |α| / 2 * ((L : ℝ) * |α| * ‖∇ J x‖) =
      (1 / 2 : ℝ) * (L : ℝ) * ‖∇ J x‖ * α ^ 2 := by
    calc |α| / 2 * ((L : ℝ) * |α| * ‖∇ J x‖)
        = (1 / 2 : ℝ) * (L : ℝ) * ‖∇ J x‖ * |α| ^ 2 := by ring
      _ = (1 / 2 : ℝ) * (L : ℝ) * ‖∇ J x‖ * α ^ 2 := by rw [sq_abs]
  linarith

/-- Under $L$-Lipschitz continuity of $\nabla J$, the single-step discrepancy between `Grad-Avg`
and classical gradient descent is $O(\alpha^2)$ as $\alpha \to 0$:
$$\mathrm{gradAvgStep}\ J\ \alpha\ x - \mathrm{gdStep}\ J\ \alpha\ x = O(\alpha^2).$$ -/
theorem isBigO_gradAvgStep_sub_gdStep {J : E → ℝ} {L : ℝ≥0}
    (hLip : LipschitzWith L (∇ J)) (x : E) :
    (fun α : ℝ ↦ gradAvgStep J α x - gdStep J α x) =O[𝓝 0] (fun α : ℝ ↦ α ^ 2) := by
  refine IsBigO.of_bound ((1 / 2 : ℝ) * (L : ℝ) * ‖∇ J x‖) (Eventually.of_forall fun α ↦ ?_)
  rw [Real.norm_eq_abs, abs_sq]
  exact norm_gradAvgStep_sub_gdStep_le hLip α x

/-- Second-order Taylor expansion of the `Grad-Avg` update: when $\nabla J$ has Fréchet derivative
(Hessian) $H : E \to_L[\mathbb{R}] E$ at $x$,
$$\mathrm{gradAvgStep}\ J\ \alpha\ x =
  x - \alpha \nabla J(x) + \frac{\alpha^2}{2} H(\nabla J(x)) + o(\alpha^2)
  \quad (\alpha \to 0).$$ -/
theorem isLittleO_gradAvgStep_taylor_secondOrder {J : E → ℝ} {H : E →L[ℝ] E} {x : E}
    (hH : HasFDerivAt (∇ J) H x) :
    (fun α : ℝ ↦ gradAvgStep J α x - (x - α • ∇ J x + (α ^ 2 / 2) • H (∇ J x))) =o[𝓝 0]
      (fun α : ℝ ↦ α ^ 2) := by
  set g : ℝ → E := (∇ J) ∘ fun α : ℝ ↦ x - α • ∇ J x
  have hγ : HasDerivAt (fun α : ℝ ↦ x - α • ∇ J x) (-∇ J x) 0 := by
    have h1 : HasDerivAt (fun α : ℝ ↦ α • ∇ J x) ((1 : ℝ) • ∇ J x) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const (∇ J x)
    rw [one_smul] at h1
    simpa using h1.const_sub x
  have hg0 : x - (0 : ℝ) • ∇ J x = x := by simp
  have hH0 : HasFDerivAt (∇ J) H (x - (0 : ℝ) • ∇ J x) := by
    rw [hg0]
    exact hH
  have hg : HasDerivAt g (-(H (∇ J x))) 0 := by
    have hcomp : HasDerivAt g (H (-∇ J x)) 0 := hH0.comp_hasDerivAt (0 : ℝ) hγ
    rwa [map_neg] at hcomp
  have hrem : (fun α : ℝ ↦ g α - g 0 - (α - 0) • (-(H (∇ J x)))) =o[𝓝 0]
      (fun α : ℝ ↦ α - 0) :=
    hg.hasFDerivAt.isLittleO.congr'
      (Eventually.of_forall fun α ↦ by simp)
      (Eventually.of_forall fun _ ↦ rfl)
  have hfactor : (fun α : ℝ ↦ -(α / 2)) =O[𝓝 0] (fun α : ℝ ↦ α) := by
    refine IsBigO.of_bound (1 / 2 : ℝ) (Eventually.of_forall fun α ↦ ?_)
    simp only [Real.norm_eq_abs, abs_neg, abs_div, Nat.abs_ofNat]
    linarith [abs_nonneg α]
  have hprod := hfactor.smul_isLittleO hrem
  refine (hprod.congr' (Eventually.of_forall fun α ↦ ?_) (Eventually.of_forall fun α ↦ ?_))
  · dsimp only [g, Function.comp_apply]
    have hdiff : gradAvgStep J α x - (x - α • ∇ J x + (α ^ 2 / 2) • H (∇ J x)) =
        (gradAvgStep J α x - gdStep J α x) - (α ^ 2 / 2) • H (∇ J x) := by
      rw [gdStep_def, sub_add_eq_sub_sub]
    rw [hdiff, gradAvgStep_sub_gdStep, zero_smul, sub_zero, sub_zero, smul_neg, sub_neg_eq_add,
      smul_add, smul_smul]
    have hsq : -(α / 2) * α = -(α ^ 2 / 2) := by ring
    rw [hsq, neg_smul (α ^ 2 / 2), ← sub_eq_add_neg]
  · simp [sq]

/-! ### Section 5: Exact `Grad-Avg` Update and Spectral Convergence on Quadratic Forms -/

/-- For the quadratic form $f(x) = \frac{1}{2} \langle x, Q x \rangle$ with symmetric $Q$, a single
`Grad-Avg` update is given explicitly by the second-order polynomial in $Q$:
$$\mathrm{gradAvgStep}\ f\ \alpha\ x = x - \alpha Q x + \frac{\alpha^2}{2} Q^2 x.$$ -/
theorem gradAvgStep_quadraticFormObj {Q : E →L[ℝ] E} (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric)
    (α : ℝ) (x : E) :
    gradAvgStep (quadraticFormObj Q) α x = x - α • Q x + (α ^ 2 / 2) • Q (Q x) := by
  have h := gradAvgStep_sub_gdStep (quadraticFormObj Q) α x
  rw [gdStep_quadraticFormObj hQ, gradient_quadraticFormObj hQ,
    gradient_quadraticFormObj hQ, map_sub, map_smul, sub_sub_cancel_left,
    smul_neg, neg_smul, neg_neg, smul_smul] at h
  have hsq : α / 2 * α = α ^ 2 / 2 := by ring
  rw [hsq] at h
  exact eq_add_of_sub_eq' h

/-- On the quadratic form $f(x) = \frac{1}{2} \langle x, Q x \rangle$ with symmetric $Q$, the
difference between a `Grad-Avg` step and a gradient descent step is exactly
$\frac{\alpha^2}{2} Q(Q x)$. -/
theorem gradAvgStep_sub_gdStep_quadraticFormObj {Q : E →L[ℝ] E}
    (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) (α : ℝ) (x : E) :
    gradAvgStep (quadraticFormObj Q) α x - gdStep (quadraticFormObj Q) α x =
      (α ^ 2 / 2) • Q (Q x) := by
  rw [gradAvgStep_quadraticFormObj hQ, gdStep_quadraticFormObj hQ, add_sub_cancel_left]

/-- Quantitative $O(\alpha^2)$ norm bound between `Grad-Avg` and classical gradient descent on the
quadratic form $f(x) = \frac{1}{2} \langle x, Q x \rangle$:
$$\|\mathrm{gradAvgStep}\ f\ \alpha\ x - \mathrm{gdStep}\ f\ \alpha\ x\| \le
  \frac{1}{2} \|Q\|^2 \|x\| \alpha^2.$$ -/
theorem norm_gradAvgStep_sub_gdStep_quadraticFormObj_le {Q : E →L[ℝ] E}
    (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) (α : ℝ) (x : E) :
    ‖gradAvgStep (quadraticFormObj Q) α x - gdStep (quadraticFormObj Q) α x‖ ≤
      (1 / 2 : ℝ) * ‖Q‖ ^ 2 * ‖x‖ * α ^ 2 := by
  rw [gradAvgStep_sub_gdStep_quadraticFormObj hQ, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ α ^ 2 / 2)]
  have hQQ : ‖Q (Q x)‖ ≤ ‖Q‖ ^ 2 * ‖x‖ := by
    calc ‖Q (Q x)‖ ≤ ‖Q‖ * ‖Q x‖ := Q.le_opNorm (Q x)
      _ ≤ ‖Q‖ * (‖Q‖ * ‖x‖) := mul_le_mul_of_nonneg_left (Q.le_opNorm x) (norm_nonneg Q)
      _ = ‖Q‖ ^ 2 * ‖x‖ := by ring
  have hmul := mul_le_mul_of_nonneg_left hQQ (by positivity : 0 ≤ α ^ 2 / 2)
  linarith

/-- Along an eigenvector $v$ of symmetric $Q$ with eigenvalue $\lambda$ ($Q v = \lambda v$), the
inner product $\langle v, \theta_t \rangle$ of the `Grad-Avg` iterate $\theta_t$ evolves as
$$\langle v, \theta_t \rangle =
  \left(1 - \alpha \lambda + \frac{(\alpha \lambda)^2}{2}\right)^t \langle v, x_0 \rangle.$$ -/
theorem inner_eigenvec_gradAvgIter_quadraticFormObj {Q : E →L[ℝ] E}
    (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) {v : E} {lam : ℝ} (hv : Q v = lam • v)
    (α : ℝ) (x₀ : E) (t : ℕ) :
    ⟪v, gradAvgIter (quadraticFormObj Q) α x₀ t⟫_ℝ =
      (1 - α * lam + (α * lam) ^ 2 / 2) ^ t * ⟪v, x₀⟫_ℝ := by
  induction t with
  | zero => simp
  | succ t ih =>
    set y := gradAvgIter (quadraticFormObj Q) α x₀ t
    have hQy : ⟪v, Q y⟫_ℝ = lam * ⟪v, y⟫_ℝ := by
      rw [← hQ.apply_clm v y, hv, real_inner_smul_left]
    have hQQy : ⟪v, Q (Q y)⟫_ℝ = lam ^ 2 * ⟪v, y⟫_ℝ := by
      rw [← hQ.apply_clm v (Q y), hv, real_inner_smul_left, hQy]
      ring
    rw [gradAvgIter_succ, gradAvgStep_quadraticFormObj hQ, inner_add_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, hQy, hQQy, ih]
    ring

/-- Spectral expansion of the `Grad-Avg` iterates $\theta_t$ for the quadratic form
$f(x) = \frac{1}{2} \langle x, Q x \rangle$ in an orthonormal eigenbasis $\{b_i\}$ of $Q$ with
eigenvalues $\{\lambda_i\}$:
$$\theta_t = \sum_i \left(1 - \alpha \lambda_i + \frac{(\alpha \lambda_i)^2}{2}\right)^t
  \langle b_i, x_0 \rangle b_i.$$ -/
theorem gradAvgIter_quadraticFormObj_eigenbasis {ι : Type*} [Fintype ι] {Q : E →L[ℝ] E}
    (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) (b : OrthonormalBasis ι ℝ E) {eig : ι → ℝ}
    (heig : ∀ i, Q (b i) = eig i • b i) (α : ℝ) (x₀ : E) (t : ℕ) :
    gradAvgIter (quadraticFormObj Q) α x₀ t =
      ∑ i, ((1 - α * eig i + (α * eig i) ^ 2 / 2) ^ t * ⟪b i, x₀⟫_ℝ) • b i := by
  nth_rw 1 [← b.sum_repr' (gradAvgIter (quadraticFormObj Q) α x₀ t)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_eigenvec_gradAvgIter_quadraticFormObj hQ (heig i) α x₀ t]

/-- Spectral expansion of the `Grad-Avg` iterate $\theta_{t+1}$ on
$\mathbb{R}^n = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ n)$ when the standard basis
vectors $e_i = \mathrm{EuclideanSpace.single}\ i\ 1$ are eigenvectors of $Q$ with eigenvalues
$\lambda_i$. -/
theorem gradAvgIter_quadraticFormObj_standardBasis {n : ℕ}
    {Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hQ : (Q : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric)
    {eig : Fin n → ℝ}
    (heig : ∀ i : Fin n,
      Q (EuclideanSpace.single i (1 : ℝ)) = eig i • EuclideanSpace.single i (1 : ℝ))
    (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    gradAvgIter (quadraticFormObj Q) α x₀ (t + 1) =
      ∑ i : Fin n,
        ((1 - α * eig i + (α * eig i) ^ 2 / 2) ^ (t + 1) *
          ⟪EuclideanSpace.single i (1 : ℝ), x₀⟫_ℝ) •
          EuclideanSpace.single i (1 : ℝ) := by
  have hbasis : ∀ i : Fin n,
      Q (EuclideanSpace.basisFun (Fin n) ℝ i) =
        eig i • EuclideanSpace.basisFun (Fin n) ℝ i := by
    intro i
    simpa only [EuclideanSpace.basisFun_apply] using heig i
  simpa only [EuclideanSpace.basisFun_apply] using
    gradAvgIter_quadraticFormObj_eigenbasis hQ (EuclideanSpace.basisFun (Fin n) ℝ) hbasis
      α x₀ (t + 1)

/-- For any scalar $\lambda \in \mathbb{R}$ and fixed step $t \in \mathbb{N}$, the spectral
multiplier difference between `Grad-Avg` and classical gradient descent is $O(\alpha^2)$ as
$\alpha \to 0$. -/
private theorem isBigO_gradAvgMultiplier_pow_sub_gdMultiplier_pow (lam : ℝ) (t : ℕ) :
    (fun α : ℝ ↦ (1 - α * lam + (α * lam) ^ 2 / 2) ^ t - (1 - α * lam) ^ t) =O[𝓝 0]
      (fun α : ℝ ↦ α ^ 2) := by
  induction t with
  | zero =>
    simpa using (isBigO_zero (fun α : ℝ ↦ α ^ 2) (𝓝 (0 : ℝ)))
  | succ t ih =>
    have hsplit :
        (fun α : ℝ ↦
          (1 - α * lam + (α * lam) ^ 2 / 2) ^ (t + 1) - (1 - α * lam) ^ (t + 1)) =
        fun α : ℝ ↦
          (1 - α * lam + (α * lam) ^ 2 / 2) *
              ((1 - α * lam + (α * lam) ^ 2 / 2) ^ t - (1 - α * lam) ^ t) +
            ((α * lam) ^ 2 / 2) * (1 - α * lam) ^ t := by
      ext α
      ring
    rw [hsplit]
    have ha_cont : Continuous (fun α : ℝ ↦ 1 - α * lam + (α * lam) ^ 2 / 2) := by fun_prop
    have hc_cont : Continuous (fun α : ℝ ↦ (1 - α * lam) ^ t) := by fun_prop
    have ha_O1 : (fun α : ℝ ↦ 1 - α * lam + (α * lam) ^ 2 / 2) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      (ha_cont.tendsto 0).isBigO_one ℝ
    have hc_O1 : (fun α : ℝ ↦ (1 - α * lam) ^ t) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      (hc_cont.tendsto 0).isBigO_one ℝ
    have hterm1 :
        (fun α : ℝ ↦ (1 - α * lam + (α * lam) ^ 2 / 2) *
          ((1 - α * lam + (α * lam) ^ 2 / 2) ^ t - (1 - α * lam) ^ t)) =O[𝓝 0]
          (fun α : ℝ ↦ α ^ 2) := by
      simpa only [one_mul] using ha_O1.mul ih
    have hdiff_O : (fun α : ℝ ↦ (α * lam) ^ 2 / 2) =O[𝓝 0] (fun α : ℝ ↦ α ^ 2) := by
      refine IsBigO.of_bound (lam ^ 2 / 2) (Eventually.of_forall fun α ↦ ?_)
      have hrewrite : (α * lam) ^ 2 / 2 = (lam ^ 2 / 2) * α ^ 2 := by ring
      rw [hrewrite, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ lam ^ 2 / 2)]
    have hterm2 :
        (fun α : ℝ ↦ ((α * lam) ^ 2 / 2) * (1 - α * lam) ^ t) =O[𝓝 0] (fun α : ℝ ↦ α ^ 2) := by
      simpa only [mul_one] using hdiff_O.mul hc_O1
    exact hterm1.add hterm2

/-- For the quadratic form $f(x) = \frac{1}{2} \langle x, Q x \rangle$ with symmetric $Q$ having a
finite orthonormal eigenbasis $\{b_i\}$, the `Grad-Avg` iterate $\theta_t$ agrees with the
classical gradient descent iterate $x_t$ up to $O(\alpha^2)$ as $\alpha \to 0$ for every fixed
step $t \in \mathbb{N}$:
$$\mathrm{gradAvgIter}\ f\ \alpha\ x_0\ t - \mathrm{gdIter}\ f\ \alpha\ x_0\ t = O(\alpha^2).$$ -/
theorem isBigO_gradAvgIter_sub_gdIter_quadraticFormObj {ι : Type*} [Fintype ι] {Q : E →L[ℝ] E}
    (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) (b : OrthonormalBasis ι ℝ E) {eig : ι → ℝ}
    (heig : ∀ i, Q (b i) = eig i • b i) (x₀ : E) (t : ℕ) :
    (fun α : ℝ ↦
      gradAvgIter (quadraticFormObj Q) α x₀ t - gdIter (quadraticFormObj Q) α x₀ t) =O[𝓝 0]
      (fun α : ℝ ↦ α ^ 2) := by
  have hfun :
      (fun α : ℝ ↦
        gradAvgIter (quadraticFormObj Q) α x₀ t - gdIter (quadraticFormObj Q) α x₀ t) =
      fun α : ℝ ↦ ∑ i : ι,
        (((1 - α * eig i + (α * eig i) ^ 2 / 2) ^ t - (1 - α * eig i) ^ t) *
          ⟪b i, x₀⟫_ℝ) • b i := by
    ext α
    rw [gradAvgIter_quadraticFormObj_eigenbasis hQ b heig α x₀ t,
      gdIter_quadraticFormObj_eigenbasis hQ b heig α x₀ t, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, ← sub_mul]
  rw [hfun]
  classical
  have hterm : ∀ i : ι,
      (fun α : ℝ ↦
        (((1 - α * eig i + (α * eig i) ^ 2 / 2) ^ t - (1 - α * eig i) ^ t) *
          ⟪b i, x₀⟫_ℝ) • b i) =O[𝓝 0] (fun α : ℝ ↦ α ^ 2) := by
    intro i
    have h1 := isBigO_gradAvgMultiplier_pow_sub_gdMultiplier_pow (eig i) t
    have h2 :
        (fun α : ℝ ↦
          ((1 - α * eig i + (α * eig i) ^ 2 / 2) ^ t - (1 - α * eig i) ^ t) * ⟪b i, x₀⟫_ℝ)
          =O[𝓝 0] (fun α : ℝ ↦ α ^ 2) := by
      simpa only [mul_comm] using h1.const_mul_left ⟪b i, x₀⟫_ℝ
    rw [Asymptotics.isBigO_iff] at h2 ⊢
    rcases h2 with ⟨C, hC⟩
    refine ⟨C, hC.mono fun α hα ↦ ?_⟩
    rw [norm_smul, b.orthonormal.1 i, mul_one]
    exact hα
  refine Finset.induction_on (Finset.univ : Finset ι) ?_ ?_
  · simpa using (isBigO_zero (fun α : ℝ ↦ α ^ 2) (𝓝 (0 : ℝ)))
  · intro i s his ih
    have hsum :
        (fun α : ℝ ↦ ∑ j ∈ insert i s,
          (((1 - α * eig j + (α * eig j) ^ 2 / 2) ^ t - (1 - α * eig j) ^ t) *
            ⟪b j, x₀⟫_ℝ) • b j) =
        fun α : ℝ ↦
          (((1 - α * eig i + (α * eig i) ^ 2 / 2) ^ t - (1 - α * eig i) ^ t) *
            ⟪b i, x₀⟫_ℝ) • b i +
          ∑ j ∈ s,
            (((1 - α * eig j + (α * eig j) ^ 2 / 2) ^ t - (1 - α * eig j) ^ t) *
              ⟪b j, x₀⟫_ℝ) • b j := by
      ext α
      exact Finset.sum_insert his
    rw [hsum]
    exact (hterm i).add ih

/-- For $0 < \lambda \le L$, $L > 0$, and $0 < \alpha < \frac{2}{L}$, the `Grad-Avg` spectral
multiplier $1 - \alpha \lambda + \frac{(\alpha \lambda)^2}{2}$ lies strictly in $(0, 1)$. -/
private theorem gradAvgMultiplier_mem_Ioo {lam L α : ℝ} (hlam : 0 < lam) (hlamL : lam ≤ L)
    (hL : 0 < L) (hα₀ : 0 < α) (hαL : α < 2 / L) :
    0 < 1 - α * lam + (α * lam) ^ 2 / 2 ∧ 1 - α * lam + (α * lam) ^ 2 / 2 < 1 := by
  have hu_pos : 0 < α * lam := mul_pos hα₀ hlam
  have hu_le : α * lam ≤ α * L := mul_le_mul_of_nonneg_left hlamL hα₀.le
  have hαL' : α * L < 2 := (lt_div_iff₀ hL).mp hαL
  have hu_lt : α * lam < 2 := lt_of_le_of_lt hu_le hαL'
  constructor
  · have hsq : 0 ≤ (α * lam - 1) ^ 2 := sq_nonneg (α * lam - 1)
    linarith
  · have hprod : 0 < (α * lam) * (2 - α * lam) := mul_pos hu_pos (by linarith)
    nlinarith

/-- For $0 < \lambda \le L$, $L > 0$, and $0 < \alpha < \frac{2}{L}$, the `Grad-Avg` spectral
multiplier satisfies $|1 - \alpha \lambda + \frac{(\alpha \lambda)^2}{2}| < 1$. -/
private theorem abs_gradAvgMultiplier_lt_one {lam L α : ℝ} (hlam : 0 < lam) (hlamL : lam ≤ L)
    (hL : 0 < L) (hα₀ : 0 < α) (hαL : α < 2 / L) :
    |1 - α * lam + (α * lam) ^ 2 / 2| < 1 := by
  obtain ⟨h1, h2⟩ := gradAvgMultiplier_mem_Ioo hlam hlamL hL hα₀ hαL
  rw [abs_lt]
  constructor <;> linarith

/-- When $Q$ is symmetric and positive definite with eigenvalues $0 < \lambda_i \le L$ ($L > 0$) in
an orthonormal eigenbasis $\{b_i\}$ and $0 < \alpha < \frac{2}{L}$, the `Grad-Avg` iterates
$\theta_t$ converge to the unique global minimizer $0$ as $t \to \infty$. -/
theorem tendsto_gradAvgIter_quadraticFormObj_zero {ι : Type*} [Fintype ι] {Q : E →L[ℝ] E}
    (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) (b : OrthonormalBasis ι ℝ E) {eig : ι → ℝ} {L α : ℝ}
    (heig : ∀ i, Q (b i) = eig i • b i) (hpos : ∀ i, 0 < eig i) (hle : ∀ i, eig i ≤ L)
    (hL : 0 < L) (hα₀ : 0 < α) (hαL : α < 2 / L) (x₀ : E) :
    Tendsto (gradAvgIter (quadraticFormObj Q) α x₀) atTop (𝓝 0) := by
  have hfun : gradAvgIter (quadraticFormObj Q) α x₀ =
      fun t ↦ ∑ i, ((1 - α * eig i + (α * eig i) ^ 2 / 2) ^ t * ⟪b i, x₀⟫_ℝ) • b i :=
    funext (gradAvgIter_quadraticFormObj_eigenbasis hQ b heig α x₀)
  rw [hfun]
  have h : (0 : E) = ∑ _i : ι, (0 : E) := by simp
  rw [h]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  have habs : |1 - α * eig i + (α * eig i) ^ 2 / 2| < 1 :=
    abs_gradAvgMultiplier_lt_one (hpos i) (hle i) hL hα₀ hαL
  have hpow : Tendsto (fun t : ℕ ↦ (1 - α * eig i + (α * eig i) ^ 2 / 2) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
  have hmul :
      Tendsto (fun t : ℕ ↦ (1 - α * eig i + (α * eig i) ^ 2 / 2) ^ t * ⟪b i, x₀⟫_ℝ) atTop
        (𝓝 0) := by
    simpa only [zero_mul] using hpow.mul_const ⟪b i, x₀⟫_ℝ
  simpa only [zero_smul] using hmul.smul_const (b i)

/-- When $Q$ is symmetric and positive semidefinite with eigenvalues $0 \le \lambda_i \le L$
($L > 0$) in an orthonormal eigenbasis $\{b_i\}$ and $0 < \alpha < \frac{2}{L}$, the `Grad-Avg`
iterates $\theta_t$ converge as $t \to \infty$ to the exact same limit
$\sum_{i : \lambda_i = 0} \langle b_i, x_0 \rangle b_i$ as classical gradient descent. -/
theorem tendsto_gradAvgIter_quadraticFormObj_ker {ι : Type*} [Fintype ι] {Q : E →L[ℝ] E}
    (hQ : (Q : E →ₗ[ℝ] E).IsSymmetric) (b : OrthonormalBasis ι ℝ E) {eig : ι → ℝ}
    [DecidablePred (fun i ↦ eig i = 0)] {L α : ℝ}
    (heig : ∀ i, Q (b i) = eig i • b i) (hnonneg : ∀ i, 0 ≤ eig i) (hle : ∀ i, eig i ≤ L)
    (hL : 0 < L) (hα₀ : 0 < α) (hαL : α < 2 / L) (x₀ : E) :
    Tendsto (gradAvgIter (quadraticFormObj Q) α x₀) atTop
      (𝓝 (∑ i ∈ Finset.univ.filter (fun i ↦ eig i = 0), ⟪b i, x₀⟫_ℝ • b i)) := by
  have hfun : gradAvgIter (quadraticFormObj Q) α x₀ =
      fun t ↦ ∑ i, ((1 - α * eig i + (α * eig i) ^ 2 / 2) ^ t * ⟪b i, x₀⟫_ℝ) • b i :=
    funext (gradAvgIter_quadraticFormObj_eigenbasis hQ b heig α x₀)
  rw [hfun, Finset.sum_filter]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  by_cases h0 : eig i = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ (h h0).elim]
    have hconst :
        (fun t : ℕ ↦ ((1 - α * eig i + (α * eig i) ^ 2 / 2) ^ t * ⟪b i, x₀⟫_ℝ) • b i) =
          fun _ ↦ ⟪b i, x₀⟫_ℝ • b i := by
      ext t
      simp [h0]
    rw [hconst]
    exact tendsto_const_nhds
  · rw [ite_eq_right_iff.mpr fun h ↦ (h0 h).elim]
    have hpos : 0 < eig i := lt_of_le_of_ne (hnonneg i) (Ne.symm h0)
    have habs : |1 - α * eig i + (α * eig i) ^ 2 / 2| < 1 :=
      abs_gradAvgMultiplier_lt_one hpos (hle i) hL hα₀ hαL
    have hpow : Tendsto (fun t : ℕ ↦ (1 - α * eig i + (α * eig i) ^ 2 / 2) ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
    have hmul :
        Tendsto (fun t : ℕ ↦ (1 - α * eig i + (α * eig i) ^ 2 / 2) ^ t * ⟪b i, x₀⟫_ℝ) atTop
          (𝓝 0) := by
      simpa only [zero_mul] using hpow.mul_const ⟪b i, x₀⟫_ℝ
    simpa only [zero_smul] using hmul.smul_const (b i)

end Papers.arxiv_2012_02387
