module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Deep Sarkar, "Boundary behaviour of
   the Span metric and its higher-order curvatures", arXiv:2011.15022 (v1),
   https://arxiv.org/abs/2011.15022v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AnnulusHolder.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2011_15022.SpanMetricModels
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import PaperLib.Analysis.Complex.ConformalRadius
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Wirtinger.LeviForm

/-!
# Higher-Order Curvatures of the Span Metric and Conformal Invariance

This module formalizes under standard Lean axioms the Wirtinger jet calculus, Burbea's
$n$-th order curvatures of the span metric, conformal invariance, the Gaussian curvature formula,
and exact constant evaluations on simply connected proper domains from Amar Deep Sarkar,
*Boundary behaviour of the Span metric and its higher-order curvatures* (`arXiv:2011.15022v1`):

1. **Bivariate holomorphic partials and Wirtinger polarization bridge**:
   bivariate partial operators `bivarPartialLeft`, `bivarPartialRight`, `iteratedBivarPartial` on
   `ℂ × ℂ → ℂ`, analyticity preservation, the anti-diagonal polarization bridge
   `Complex.iteratedWirtinger j k g z = iteratedBivarPartial j k P (z, conj z)` (built on
   `Complex.wirtingerPartial`, `Complex.wirtingerConjPartial`, and `Complex.iteratedWirtinger`),
   specialization to `spanMetric` via `reducedBergmanPolar`, and conjugate symmetry of mixed
   Wirtinger derivatives.
2. **Span jet matrix, higher-order curvatures, and Gaussian curvature**:
   `spanJetEntry`, `spanJetMatrix`, Hermitian symmetry and real determinant of `spanJetMatrix`,
   the universal limiting constant `spanCurvatureLimitConst`, `spanHigherCurvature`
   ($\kappa_n(z : s_D)$), `spanGaussianCurvature`, and the Laplacian / Wirtinger log-metric
   identities $\kappa_1 = -2\,\mathrm{Re}(\partial_z \partial_{\bar z} \log s_D) / s_D =
   -\Delta(\log s_D) / (2 s_D)$.
3. **Conformal invariance**: holomorphic jet transformation matrices for biholomorphisms,
   congruence transformation of `spanJetMatrix`, Jacobian scaling of `det (spanJetMatrix n D z)`,
   and unconditional biholomorphic invariance `spanHigherCurvature_conformal_invariant`.
4. **Exact constant evaluations on model and simply connected domains**: explicit diagonal
   evaluation of `spanJetMatrix n (Metric.ball 0 1) 0`, the squared superfactorial identity, and
   exact evaluation $\kappa_n(z : s_D) = -\bigl(\prod_{k=1}^{n+1} k!\bigr)^2$ on the unit disk,
   arbitrary proper simply connected open domains, Euclidean balls, the upper half-plane, and
   general open half-spaces `openHalfSpace ω` (`ω ≠ 0`), together with $\kappa_1 = -4$ and
   continuity of $\kappa_n$ under jet convergence.

## Main declarations

* `Papers.arxiv_2011_15022.bivarPartialLeft`, `Papers.arxiv_2011_15022.bivarPartialRight`,
  `Papers.arxiv_2011_15022.iteratedBivarPartial`,
  `Papers.arxiv_2011_15022.iteratedWirtinger_eq_iteratedBivarPartial`,
  `Papers.arxiv_2011_15022.iteratedWirtinger_spanMetric`,
  `Papers.arxiv_2011_15022.conj_iteratedWirtinger_spanMetric`.
* `Papers.arxiv_2011_15022.spanJetEntry`, `Papers.arxiv_2011_15022.spanJetMatrix`,
  `Papers.arxiv_2011_15022.isHermitian_spanJetMatrix`,
  `Papers.arxiv_2011_15022.spanCurvatureLimitConst`,
  `Papers.arxiv_2011_15022.spanHigherCurvature`,
  `Papers.arxiv_2011_15022.spanGaussianCurvature`,
  `Papers.arxiv_2011_15022.spanGaussianCurvature_eq_neg_two_mul_wirtinger_log_div`,
  `Papers.arxiv_2011_15022.spanGaussianCurvature_eq_neg_laplacian_log_div`.
* `Papers.arxiv_2011_15022.det_spanJetMatrix_biholomorph`,
  `Papers.arxiv_2011_15022.spanHigherCurvature_conformal_invariant`,
  `Papers.arxiv_2011_15022.spanGaussianCurvature_conformal_invariant`.
* `Papers.arxiv_2011_15022.spanHigherCurvature_unitDisk`,
  `Papers.arxiv_2011_15022.spanHigherCurvature_of_isSimplyConnected`,
  `Papers.arxiv_2011_15022.spanHigherCurvature_upperHalfPlane`,
  `Papers.arxiv_2011_15022.spanHigherCurvature_openHalfSpace`,
  `Papers.arxiv_2011_15022.spanGaussianCurvature_of_isSimplyConnected`,
  `Papers.arxiv_2011_15022.spanGaussianCurvature_openHalfSpace`.

## Source correspondence

* `main.tex`, Section 1 (lines 252, 261–279) and Section 3
  (lines 623–669).

## Formalization Notes

None.
-/

public section

open Filter Laplacian Metric Set Topology
open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2011_15022

/-! ### 1. Wirtinger Germ Congruence, Bivariate Partials, and Polarization Bridge -/

private lemma wirtingerPartial_congr_of_eventuallyEq {g₁ g₂ : ℂ → ℂ} {z : ℂ}
    (h : g₁ =ᶠ[𝓝 z] g₂) :
    Complex.wirtingerPartial g₁ z = Complex.wirtingerPartial g₂ z := by
  rw [Complex.wirtingerPartial_apply, Complex.wirtingerPartial_apply, h.wirtingerDeriv_eq]

private lemma wirtingerConjPartial_congr_of_eventuallyEq {g₁ g₂ : ℂ → ℂ} {z : ℂ}
    (h : g₁ =ᶠ[𝓝 z] g₂) :
    Complex.wirtingerConjPartial g₁ z = Complex.wirtingerConjPartial g₂ z := by
  rw [Complex.wirtingerConjPartial_apply, Complex.wirtingerConjPartial_apply,
    h.conjWirtingerDeriv_eq]

private lemma wirtingerPartial_eventuallyEq {g₁ g₂ : ℂ → ℂ} {z : ℂ} (h : g₁ =ᶠ[𝓝 z] g₂) :
    Complex.wirtingerPartial g₁ =ᶠ[𝓝 z] Complex.wirtingerPartial g₂ := by
  filter_upwards [h.eventually_nhds] with w hw using wirtingerPartial_congr_of_eventuallyEq hw

private lemma wirtingerConjPartial_eventuallyEq {g₁ g₂ : ℂ → ℂ} {z : ℂ} (h : g₁ =ᶠ[𝓝 z] g₂) :
    Complex.wirtingerConjPartial g₁ =ᶠ[𝓝 z] Complex.wirtingerConjPartial g₂ := by
  filter_upwards [h.eventually_nhds] with w hw using wirtingerConjPartial_congr_of_eventuallyEq hw

private lemma iterate_wirtingerPartial_eventuallyEq (j : ℕ) {g₁ g₂ : ℂ → ℂ} {z : ℂ}
    (h : g₁ =ᶠ[𝓝 z] g₂) :
    (Complex.wirtingerPartial)^[j] g₁ =ᶠ[𝓝 z] (Complex.wirtingerPartial)^[j] g₂ := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact wirtingerPartial_eventuallyEq ih

private lemma iterate_wirtingerConjPartial_eventuallyEq (k : ℕ) {g₁ g₂ : ℂ → ℂ} {z : ℂ}
    (h : g₁ =ᶠ[𝓝 z] g₂) :
    (Complex.wirtingerConjPartial)^[k] g₁ =ᶠ[𝓝 z] (Complex.wirtingerConjPartial)^[k] g₂ := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact wirtingerConjPartial_eventuallyEq ih

/-- Iterated Wirtinger derivatives depend only on the germ of `g` at `z`. -/
theorem iteratedWirtinger_congr_of_eventuallyEq (j k : ℕ) {g₁ g₂ : ℂ → ℂ} {z : ℂ}
    (h : g₁ =ᶠ[𝓝 z] g₂) :
    Complex.iteratedWirtinger j k g₁ z = Complex.iteratedWirtinger j k g₂ z := by
  rw [Complex.iteratedWirtinger_def, Complex.iteratedWirtinger_def]
  exact (iterate_wirtingerPartial_eventuallyEq j
    (iterate_wirtingerConjPartial_eventuallyEq k h)).eq_of_nhds

/-- Complex partial derivative with respect to the first variable of `P : ℂ × ℂ → ℂ`. -/
@[expose] noncomputable def bivarPartialLeft (P : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  deriv (fun u ↦ P (u, p.2)) p.1

/-- Definitional formula for `bivarPartialLeft`. -/
theorem bivarPartialLeft_def (P : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    bivarPartialLeft P p = deriv (fun u ↦ P (u, p.2)) p.1 := rfl

/-- Evaluation of `bivarPartialLeft` on a pair `(u, v)`. -/
@[simp, grind =]
theorem bivarPartialLeft_apply (P : ℂ × ℂ → ℂ) (u v : ℂ) :
    bivarPartialLeft P (u, v) = deriv (fun z ↦ P (z, v)) u := rfl

/-- Complex partial derivative with respect to the second variable of `P : ℂ × ℂ → ℂ`. -/
@[expose] noncomputable def bivarPartialRight (P : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  deriv (fun v ↦ P (p.1, v)) p.2

/-- Definitional formula for `bivarPartialRight`. -/
theorem bivarPartialRight_def (P : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    bivarPartialRight P p = deriv (fun v ↦ P (p.1, v)) p.2 := rfl

/-- Evaluation of `bivarPartialRight` on a pair `(u, v)`. -/
@[simp, grind =]
theorem bivarPartialRight_apply (P : ℂ × ℂ → ℂ) (u v : ℂ) :
    bivarPartialRight P (u, v) = deriv (fun w ↦ P (u, w)) v := rfl

/-- Iterated bivariate complex partial derivative $\partial_1^j \partial_2^k P$ on `ℂ × ℂ → ℂ`. -/
@[expose] noncomputable def iteratedBivarPartial (j k : ℕ) (P : ℂ × ℂ → ℂ) : ℂ × ℂ → ℂ :=
  (bivarPartialLeft)^[j] ((bivarPartialRight)^[k] P)

/-- Definitional formula for `iteratedBivarPartial`. -/
theorem iteratedBivarPartial_def (j k : ℕ) (P : ℂ × ℂ → ℂ) :
    iteratedBivarPartial j k P = (bivarPartialLeft)^[j] ((bivarPartialRight)^[k] P) := rfl

/-- Order-`(0, 0)` iterated bivariate partial derivative is the identity. -/
@[simp, grind =]
theorem iteratedBivarPartial_zero_zero (P : ℂ × ℂ → ℂ) :
    iteratedBivarPartial 0 0 P = P := rfl

/-- Step recurrence in the first-variable order for `iteratedBivarPartial`. -/
theorem iteratedBivarPartial_succ_left (j k : ℕ) (P : ℂ × ℂ → ℂ) :
    iteratedBivarPartial (j + 1) k P = bivarPartialLeft (iteratedBivarPartial j k P) :=
  Function.iterate_succ_apply' bivarPartialLeft j ((bivarPartialRight)^[k] P)

/-- Step recurrence in the second-variable order for `iteratedBivarPartial 0`. -/
theorem iteratedBivarPartial_zero_succ (k : ℕ) (P : ℂ × ℂ → ℂ) :
    iteratedBivarPartial 0 (k + 1) P = bivarPartialRight (iteratedBivarPartial 0 k P) :=
  Function.iterate_succ_apply' bivarPartialRight k P

/-- Iterating `bivarPartialLeft` `j` times computes the `j`-th slice derivative in variable 1. -/
theorem iterate_bivarPartialLeft_apply (j : ℕ) (P : ℂ × ℂ → ℂ) (u v : ℂ) :
    (bivarPartialLeft)^[j] P (u, v) = iteratedDeriv j (fun z ↦ P (z, v)) u := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', bivarPartialLeft_apply, iteratedDeriv_succ]
    exact congrArg (fun f ↦ deriv f u) (funext fun z ↦ ih z)

/-- Iterating `bivarPartialRight` `k` times computes the `k`-th slice derivative in variable 2. -/
theorem iterate_bivarPartialRight_apply (k : ℕ) (P : ℂ × ℂ → ℂ) (u v : ℂ) :
    (bivarPartialRight)^[k] P (u, v) = iteratedDeriv k (fun w ↦ P (u, w)) v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', bivarPartialRight_apply, iteratedDeriv_succ]
    exact congrArg (fun f ↦ deriv f v) (funext fun w ↦ ih w)

/-- Slice-by-slice representation of `iteratedBivarPartial` via one-variable `iteratedDeriv`. -/
theorem iteratedBivarPartial_eq_iteratedDeriv (j k : ℕ) (P : ℂ × ℂ → ℂ) (u v : ℂ) :
    iteratedBivarPartial j k P (u, v) =
      iteratedDeriv j (fun z ↦ iteratedDeriv k (fun w ↦ P (z, w)) v) u := by
  rw [iteratedBivarPartial_def, iterate_bivarPartialLeft_apply]
  exact congrArg (fun f ↦ iteratedDeriv j f u)
    (funext fun z ↦ iterate_bivarPartialRight_apply k P z v)

/-- Constant scalar factors pull out of `iteratedBivarPartial`. -/
theorem iteratedBivarPartial_const_mul (j k : ℕ) (c : ℂ) (P : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    iteratedBivarPartial j k (fun q ↦ c * P q) p = c * iteratedBivarPartial j k P p := by
  rcases p with ⟨u, v⟩
  rw [iteratedBivarPartial_eq_iteratedDeriv, iteratedBivarPartial_eq_iteratedDeriv]
  have h1 : (fun z ↦ iteratedDeriv k (fun w ↦ c * P (z, w)) v) =
      fun z ↦ c * iteratedDeriv k (fun w ↦ P (z, w)) v :=
    funext fun z ↦ iteratedDeriv_const_mul_field (x := v) c (fun w ↦ P (z, w))
  rw [h1, iteratedDeriv_const_mul_field]

/-- For `P` complex-differentiable at `p`, `bivarPartialLeft P p = fderiv ℂ P p (1, 0)`. -/
theorem bivarPartialLeft_eq_fderiv {P : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hP : DifferentiableAt ℂ P p) :
    bivarPartialLeft P p = fderiv ℂ P p (1, 0) := by
  have hin : HasDerivAt (fun u : ℂ ↦ (u, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hP.hasFDerivAt.comp_hasDerivAt p.1 hin).deriv

/-- For `P` complex-differentiable at `p`, `bivarPartialRight P p = fderiv ℂ P p (0, 1)`. -/
theorem bivarPartialRight_eq_fderiv {P : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hP : DifferentiableAt ℂ P p) :
    bivarPartialRight P p = fderiv ℂ P p (0, 1) := by
  have hin : HasDerivAt (fun v : ℂ ↦ (p.1, v)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hP.hasFDerivAt.comp_hasDerivAt p.2 hin).deriv

/-- If `P : ℂ × ℂ → ℂ` is complex-analytic at `p`, then `bivarPartialLeft P` is complex-analytic at
`p`. -/
theorem analyticAt_bivarPartialLeft {P : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hP : AnalyticAt ℂ P p) :
    AnalyticAt ℂ (bivarPartialLeft P) p := by
  have han : AnalyticAt ℂ (fun q ↦ fderiv ℂ P q (1, 0)) p :=
    (ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).analyticAt _ |>.comp hP.fderiv
  refine han.congr ?_
  filter_upwards [hP.eventually_analyticAt] with q hq
  exact (bivarPartialLeft_eq_fderiv hq.differentiableAt).symm

/-- If `P : ℂ × ℂ → ℂ` is complex-analytic at `p`, then `bivarPartialRight P` is complex-analytic at
`p`. -/
theorem analyticAt_bivarPartialRight {P : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hP : AnalyticAt ℂ P p) :
    AnalyticAt ℂ (bivarPartialRight P) p := by
  have han : AnalyticAt ℂ (fun q ↦ fderiv ℂ P q (0, 1)) p :=
    (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _ |>.comp hP.fderiv
  refine han.congr ?_
  filter_upwards [hP.eventually_analyticAt] with q hq
  exact (bivarPartialRight_eq_fderiv hq.differentiableAt).symm

/-- Complex analyticity of `bivarPartialLeft P` on `Ω` when `AnalyticOnNhd ℂ P Ω`. -/
theorem analyticOnNhd_bivarPartialLeft {P : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)}
    (hP : AnalyticOnNhd ℂ P Ω) : AnalyticOnNhd ℂ (bivarPartialLeft P) Ω :=
  fun _ hp ↦ analyticAt_bivarPartialLeft (hP _ hp)

/-- Complex analyticity of `bivarPartialRight P` on `Ω` when `AnalyticOnNhd ℂ P Ω`. -/
theorem analyticOnNhd_bivarPartialRight {P : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)}
    (hP : AnalyticOnNhd ℂ P Ω) : AnalyticOnNhd ℂ (bivarPartialRight P) Ω :=
  fun _ hp ↦ analyticAt_bivarPartialRight (hP _ hp)

private lemma analyticAt_iterate_bivarPartialLeft (j : ℕ) {P : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hP : AnalyticAt ℂ P p) : AnalyticAt ℂ ((bivarPartialLeft)^[j] P) p := by
  induction j with
  | zero => exact hP
  | succ j ih =>
    rw [Function.iterate_succ']
    exact analyticAt_bivarPartialLeft ih

private lemma analyticAt_iterate_bivarPartialRight (k : ℕ) {P : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hP : AnalyticAt ℂ P p) : AnalyticAt ℂ ((bivarPartialRight)^[k] P) p := by
  induction k with
  | zero => exact hP
  | succ k ih =>
    rw [Function.iterate_succ']
    exact analyticAt_bivarPartialRight ih

/-- Complex analyticity of `iteratedBivarPartial j k P` at `p` when `AnalyticAt ℂ P p`. -/
theorem analyticAt_iteratedBivarPartial (j k : ℕ) {P : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hP : AnalyticAt ℂ P p) : AnalyticAt ℂ (iteratedBivarPartial j k P) p :=
  analyticAt_iterate_bivarPartialLeft j (analyticAt_iterate_bivarPartialRight k hP)

/-- Complex analyticity of `iteratedBivarPartial j k P` on `Ω` when `AnalyticOnNhd ℂ P Ω`. -/
theorem analyticOnNhd_iteratedBivarPartial (j k : ℕ) {P : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)}
    (hP : AnalyticOnNhd ℂ P Ω) : AnalyticOnNhd ℂ (iteratedBivarPartial j k P) Ω :=
  fun _ hp ↦ analyticAt_iteratedBivarPartial j k (hP _ hp)

private lemma bivarPartialLeft_bivarPartialRight_comm {Q : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hQ : AnalyticAt ℂ Q p) :
    bivarPartialLeft (bivarPartialRight Q) p = bivarPartialRight (bivarPartialLeft Q) p := by
  have hevR : bivarPartialRight Q =ᶠ[𝓝 p] fun q ↦ fderiv ℂ Q q (0, 1) := by
    filter_upwards [hQ.eventually_analyticAt] with q hq
    exact bivarPartialRight_eq_fderiv hq.differentiableAt
  have hevL : bivarPartialLeft Q =ᶠ[𝓝 p] fun q ↦ fderiv ℂ Q q (1, 0) := by
    filter_upwards [hQ.eventually_analyticAt] with q hq
    exact bivarPartialLeft_eq_fderiv hq.differentiableAt
  have hdF : DifferentiableAt ℂ (fderiv ℂ Q) p := hQ.fderiv.differentiableAt
  have hdR : HasFDerivAt (fun q ↦ fderiv ℂ Q q (0, 1))
      ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).comp (fderiv ℂ (fderiv ℂ Q) p)) p :=
    (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).hasFDerivAt.comp p hdF.hasFDerivAt
  have hdL : HasFDerivAt (fun q ↦ fderiv ℂ Q q (1, 0))
      ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).comp (fderiv ℂ (fderiv ℂ Q) p)) p :=
    (ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).hasFDerivAt.comp p hdF.hasFDerivAt
  rw [bivarPartialLeft_eq_fderiv (analyticAt_bivarPartialRight hQ).differentiableAt,
    bivarPartialRight_eq_fderiv (analyticAt_bivarPartialLeft hQ).differentiableAt,
    hevR.fderiv_eq, hevL.fderiv_eq, hdR.fderiv, hdL.fderiv]
  exact hQ.contDiffAt.isSymmSndFDerivAt (n := 2) (by simp) (1, 0) (0, 1)

private lemma bivarPartialRight_iterate_bivarPartialLeft_comm (j : ℕ) {Q : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hQ : AnalyticAt ℂ Q p) :
    bivarPartialRight ((bivarPartialLeft)^[j] Q) p =
      (bivarPartialLeft)^[j] (bivarPartialRight Q) p := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← bivarPartialLeft_bivarPartialRight_comm (analyticAt_iterate_bivarPartialLeft j hQ)]
    have hev : bivarPartialRight ((bivarPartialLeft)^[j] Q) =ᶠ[𝓝 p]
        (bivarPartialLeft)^[j] (bivarPartialRight Q) := by
      filter_upwards [hQ.eventually_analyticAt] with q hq using ih hq
    have hslice : (fun u ↦ bivarPartialRight ((bivarPartialLeft)^[j] Q) (u, p.2)) =ᶠ[𝓝 p.1]
        fun u ↦ (bivarPartialLeft)^[j] (bivarPartialRight Q) (u, p.2) :=
      hev.comp_tendsto ((continuous_id.prodMk continuous_const).continuousAt)
    exact hslice.deriv_eq

private lemma iterate_bivarPartialRight_bivarPartialLeft_comm (j k : ℕ) {Q : ℂ × ℂ → ℂ}
    {p : ℂ × ℂ} (hQ : AnalyticAt ℂ Q p) :
    (bivarPartialRight)^[k] ((bivarPartialLeft)^[j] Q) p = iteratedBivarPartial j k Q p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', iteratedBivarPartial_def, Function.iterate_succ_apply']
    have hev : (bivarPartialRight)^[k] ((bivarPartialLeft)^[j] Q) =ᶠ[𝓝 p]
        (bivarPartialLeft)^[j] ((bivarPartialRight)^[k] Q) := by
      filter_upwards [hQ.eventually_analyticAt] with q hq using ih hq
    have hslice : (fun v ↦ (bivarPartialRight)^[k] ((bivarPartialLeft)^[j] Q) (p.1, v)) =ᶠ[𝓝 p.2]
        fun v ↦ (bivarPartialLeft)^[j] ((bivarPartialRight)^[k] Q) (p.1, v) :=
      hev.comp_tendsto ((continuous_const.prodMk continuous_id).continuousAt)
    rw [bivarPartialRight_def, hslice.deriv_eq, ← bivarPartialRight_def,
      bivarPartialRight_iterate_bivarPartialLeft_comm j (analyticAt_iterate_bivarPartialRight k hQ)]

private lemma wirtingerPartial_antidiag_of_differentiableAt {Q : ℂ × ℂ → ℂ} {z : ℂ}
    (hQ : DifferentiableAt ℂ Q (z, starRingEnd ℂ z)) :
    Complex.wirtingerPartial (fun w ↦ Q (w, starRingEnd ℂ w)) z =
      bivarPartialLeft Q (z, starRingEnd ℂ z) := by
  let δ : ℂ →L[ℝ] ℂ × ℂ :=
    (ContinuousLinearMap.id ℝ ℂ).prod Complex.conjCLE.toContinuousLinearMap
  let L : ℂ × ℂ →L[ℂ] ℂ := fderiv ℂ Q (z, starRingEnd ℂ z)
  have hd : HasFDerivAt (fun w ↦ Q (w, starRingEnd ℂ w)) ((L.restrictScalars ℝ).comp δ) z :=
    (hQ.hasFDerivAt.restrictScalars ℝ).comp z (δ.hasFDerivAt)
  rw [Complex.wirtingerPartial_apply, TauCeti.wirtingerDeriv_apply, hd.fderiv,
    bivarPartialLeft_eq_fderiv hQ]
  change (2 : ℂ)⁻¹ * (L (1, starRingEnd ℂ 1) - Complex.I * L (Complex.I • 1,
      starRingEnd ℂ (Complex.I • 1))) = L (1, 0)
  have h1 : ((1 : ℂ), starRingEnd ℂ (1 : ℂ)) = (1, 0) + (0, 1) := by ext <;> simp
  have hI : (Complex.I • (1 : ℂ), starRingEnd ℂ (Complex.I • (1 : ℂ))) =
      Complex.I • ((1 : ℂ), (0 : ℂ)) - Complex.I • ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  rw [h1, hI, map_add, map_sub, map_smul, map_smul]
  simp only [smul_eq_mul]
  calc (2 : ℂ)⁻¹ * (L (1, 0) + L (0, 1) - Complex.I * (Complex.I * L (1, 0) -
          Complex.I * L (0, 1)))
      = (2 : ℂ)⁻¹ * ((1 - Complex.I ^ 2) * L (1, 0) + (1 + Complex.I ^ 2) * L (0, 1)) := by ring
    _ = L (1, 0) := by rw [Complex.I_sq]; ring

private lemma wirtingerConjPartial_antidiag_of_differentiableAt {Q : ℂ × ℂ → ℂ} {z : ℂ}
    (hQ : DifferentiableAt ℂ Q (z, starRingEnd ℂ z)) :
    Complex.wirtingerConjPartial (fun w ↦ Q (w, starRingEnd ℂ w)) z =
      bivarPartialRight Q (z, starRingEnd ℂ z) := by
  let δ : ℂ →L[ℝ] ℂ × ℂ :=
    (ContinuousLinearMap.id ℝ ℂ).prod Complex.conjCLE.toContinuousLinearMap
  let L : ℂ × ℂ →L[ℂ] ℂ := fderiv ℂ Q (z, starRingEnd ℂ z)
  have hd : HasFDerivAt (fun w ↦ Q (w, starRingEnd ℂ w)) ((L.restrictScalars ℝ).comp δ) z :=
    (hQ.hasFDerivAt.restrictScalars ℝ).comp z (δ.hasFDerivAt)
  rw [Complex.wirtingerConjPartial_apply, TauCeti.conjWirtingerDeriv_apply, hd.fderiv,
    bivarPartialRight_eq_fderiv hQ]
  change (2 : ℂ)⁻¹ * (L (1, starRingEnd ℂ 1) + Complex.I * L (Complex.I • 1,
      starRingEnd ℂ (Complex.I • 1))) = L (0, 1)
  have h1 : ((1 : ℂ), starRingEnd ℂ (1 : ℂ)) = (1, 0) + (0, 1) := by ext <;> simp
  have hI : (Complex.I • (1 : ℂ), starRingEnd ℂ (Complex.I • (1 : ℂ))) =
      Complex.I • ((1 : ℂ), (0 : ℂ)) - Complex.I • ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  rw [h1, hI, map_add, map_sub, map_smul, map_smul]
  simp only [smul_eq_mul]
  calc (2 : ℂ)⁻¹ * (L (1, 0) + L (0, 1) + Complex.I * (Complex.I * L (1, 0) -
          Complex.I * L (0, 1)))
      = (2 : ℂ)⁻¹ * ((1 + Complex.I ^ 2) * L (1, 0) + (1 - Complex.I ^ 2) * L (0, 1)) := by ring
    _ = L (0, 1) := by rw [Complex.I_sq]; ring

private lemma iterate_wirtingerConjPartial_antidiag (k : ℕ) {Q : ℂ × ℂ → ℂ} {z : ℂ}
    (hQ : AnalyticAt ℂ Q (z, starRingEnd ℂ z)) :
    (Complex.wirtingerConjPartial)^[k] (fun w ↦ Q (w, starRingEnd ℂ w)) =ᶠ[𝓝 z]
      fun w ↦ (bivarPartialRight)^[k] Q (w, starRingEnd ℂ w) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have hev_an : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ Q (w, starRingEnd ℂ w) :=
      (continuous_id.prodMk Complex.continuous_conj).continuousAt.tendsto.eventually
        hQ.eventually_analyticAt
    filter_upwards [hev_an] with w hw
    have hdiff := (analyticAt_iterate_bivarPartialRight k hw).differentiableAt
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      wirtingerConjPartial_congr_of_eventuallyEq (ih hw),
      wirtingerConjPartial_antidiag_of_differentiableAt hdiff]

private lemma iterate_wirtingerPartial_antidiag (j : ℕ) {Q : ℂ × ℂ → ℂ} {z : ℂ}
    (hQ : AnalyticAt ℂ Q (z, starRingEnd ℂ z)) :
    (Complex.wirtingerPartial)^[j] (fun w ↦ Q (w, starRingEnd ℂ w)) =ᶠ[𝓝 z]
      fun w ↦ (bivarPartialLeft)^[j] Q (w, starRingEnd ℂ w) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    have hev_an : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ Q (w, starRingEnd ℂ w) :=
      (continuous_id.prodMk Complex.continuous_conj).continuousAt.tendsto.eventually
        hQ.eventually_analyticAt
    filter_upwards [hev_an] with w hw
    have hdiff := (analyticAt_iterate_bivarPartialLeft j hw).differentiableAt
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      wirtingerPartial_congr_of_eventuallyEq (ih hw),
      wirtingerPartial_antidiag_of_differentiableAt hdiff]

/-- **Polarization bridge (germ form)**: if `P : ℂ × ℂ → ℂ` is complex-analytic at `(z, conj z)`
and `g` agrees near `z` with `w ↦ P (w, conj w)`, then `Complex.iteratedWirtinger j k g z`
coincides with `iteratedBivarPartial j k P (z, conj z)`. -/
theorem iteratedWirtinger_eq_iteratedBivarPartial_of_analyticAt (j k : ℕ)
    {P : ℂ × ℂ → ℂ} {g : ℂ → ℂ} {z : ℂ}
    (hP : AnalyticAt ℂ P (z, starRingEnd ℂ z))
    (hg : g =ᶠ[𝓝 z] fun w ↦ P (w, starRingEnd ℂ w)) :
    Complex.iteratedWirtinger j k g z = iteratedBivarPartial j k P (z, starRingEnd ℂ z) := by
  rw [iteratedWirtinger_congr_of_eventuallyEq j k hg, Complex.iteratedWirtinger_def,
    iteratedBivarPartial_def]
  have h1 := iterate_wirtingerPartial_eventuallyEq j (iterate_wirtingerConjPartial_antidiag k hP)
  have h2 := iterate_wirtingerPartial_antidiag j (analyticAt_iterate_bivarPartialRight k hP)
  exact (h1.trans h2).eq_of_nhds

/-- **Polarization bridge (`AnalyticOnNhd` form)**: if `AnalyticOnNhd ℂ P Ω`, `(z, conj z) ∈ Ω`,
and `g =ᶠ[𝓝 z] fun w ↦ P (w, conj w)`, then
`Complex.iteratedWirtinger j k g z = iteratedBivarPartial j k P (z, conj z)`. -/
theorem iteratedWirtinger_eq_iteratedBivarPartial (j k : ℕ)
    {Ω : Set (ℂ × ℂ)} {P : ℂ × ℂ → ℂ} {g : ℂ → ℂ} {z : ℂ}
    (hP : AnalyticOnNhd ℂ P Ω) (hz : (z, starRingEnd ℂ z) ∈ Ω)
    (hg : g =ᶠ[𝓝 z] fun w ↦ P (w, starRingEnd ℂ w)) :
    Complex.iteratedWirtinger j k g z = iteratedBivarPartial j k P (z, starRingEnd ℂ z) :=
  iteratedWirtinger_eq_iteratedBivarPartial_of_analyticAt j k (hP _ hz) hg

/-- Iterated Wirtinger derivatives of `spanMetric D` at `z ∈ D` (`IsOpen D`) in terms of the
holomorphic polarization `reducedBergmanPolar D`. -/
theorem iteratedWirtinger_spanMetric (j k : ℕ) {D : Set ℂ} (hDo : IsOpen D)
    {z : ℂ} (hz : z ∈ D) :
    Complex.iteratedWirtinger j k (fun w ↦ (spanMetric D w : ℂ)) z =
      (Real.pi : ℂ) * iteratedBivarPartial j k (reducedBergmanPolar D) (z, starRingEnd ℂ z) := by
  have hmem : (z, starRingEnd ℂ z) ∈ D ×ˢ ((starRingEnd ℂ) '' D) := ⟨hz, z, hz, rfl⟩
  have hP : AnalyticOnNhd ℂ (fun p ↦ (Real.pi : ℂ) * reducedBergmanPolar D p)
      (D ×ˢ ((starRingEnd ℂ) '' D)) :=
    analyticOnNhd_const.mul (analyticOnNhd_reducedBergmanPolar hDo)
  have hev : (fun w ↦ (spanMetric D w : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ (Real.pi : ℂ) * reducedBergmanPolar D (w, starRingEnd ℂ w) := by
    filter_upwards [hDo.mem_nhds hz] with w hw
    rw [ofReal_spanMetric_eq_pi_mul_reducedBergmanKernel hDo hw, reducedBergmanPolar_apply,
      Complex.conj_conj]
  rw [iteratedWirtinger_eq_iteratedBivarPartial j k hP hmem hev,
    iteratedBivarPartial_const_mul]

private lemma iteratedDeriv_conj_comp_conj (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    iteratedDeriv n (fun w ↦ starRingEnd ℂ (f (starRingEnd ℂ w))) z =
      starRingEnd ℂ (iteratedDeriv n f (starRingEnd ℂ z)) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun w ↦ starRingEnd ℂ (f (starRingEnd ℂ w))) =
        (starRingEnd ℂ) ∘ iteratedDeriv n f ∘ (starRingEnd ℂ) :=
      funext fun w ↦ ih w
    rw [hfun]
    exact congrFun (deriv_conj_conj (f := iteratedDeriv n f)) z

/-- Conjugate-swap symmetry of `iteratedBivarPartial` on `reducedBergmanPolar D`. -/
theorem conj_iteratedBivarPartial_reducedBergmanPolar (j k : ℕ) {D : Set ℂ} (hDo : IsOpen D)
    {u v : ℂ} (hu : u ∈ D) (hv : starRingEnd ℂ v ∈ D) :
    starRingEnd ℂ (iteratedBivarPartial j k (reducedBergmanPolar D) (u, v)) =
      iteratedBivarPartial k j (reducedBergmanPolar D) (starRingEnd ℂ v, starRingEnd ℂ u) := by
  have hsymm : ∀ x y : ℂ,
      reducedBergmanPolar D (x, y) =
        starRingEnd ℂ (reducedBergmanPolar D (starRingEnd ℂ y, starRingEnd ℂ x)) := by
    intro x y
    rw [reducedBergmanPolar_apply, reducedBergmanPolar_apply, Complex.conj_conj,
      reducedBergmanKernel_conj_symm]
  have hinner : ∀ x : ℂ,
      iteratedDeriv k (fun y ↦ reducedBergmanPolar D (x, y)) v =
        starRingEnd ℂ ((bivarPartialLeft)^[k] (reducedBergmanPolar D)
          (starRingEnd ℂ v, starRingEnd ℂ x)) := by
    intro x
    have hf : (fun y ↦ reducedBergmanPolar D (x, y)) =
        fun y ↦ starRingEnd ℂ (reducedBergmanPolar D (starRingEnd ℂ y, starRingEnd ℂ x)) :=
      funext fun y ↦ hsymm x y
    rw [hf,
      iteratedDeriv_conj_comp_conj k (fun η ↦ reducedBergmanPolar D (η, starRingEnd ℂ x)) v,
      ← iterate_bivarPartialLeft_apply]
  rw [iteratedBivarPartial_eq_iteratedDeriv]
  have houter : (fun x ↦ iteratedDeriv k (fun y ↦ reducedBergmanPolar D (x, y)) v) =
      fun x ↦ starRingEnd ℂ ((bivarPartialLeft)^[k] (reducedBergmanPolar D)
        (starRingEnd ℂ v, starRingEnd ℂ x)) :=
    funext hinner
  rw [houter, iteratedDeriv_conj_comp_conj j
      (fun ξ ↦ (bivarPartialLeft)^[k] (reducedBergmanPolar D) (starRingEnd ℂ v, ξ)) u,
    RingHomCompTriple.comp_apply, RingHom.id_apply, ← iterate_bivarPartialRight_apply]
  have hmem : (starRingEnd ℂ v, starRingEnd ℂ u) ∈ D ×ˢ ((starRingEnd ℂ) '' D) :=
    ⟨hv, u, hu, rfl⟩
  exact iterate_bivarPartialRight_bivarPartialLeft_comm k j
    (analyticOnNhd_reducedBergmanPolar hDo _ hmem)

/-- Conjugate symmetry of iterated Wirtinger derivatives of the real-valued `spanMetric D`. -/
theorem conj_iteratedWirtinger_spanMetric (j k : ℕ) {D : Set ℂ} (hDo : IsOpen D)
    {z : ℂ} (hz : z ∈ D) :
    starRingEnd ℂ (Complex.iteratedWirtinger j k (fun w ↦ (spanMetric D w : ℂ)) z) =
      Complex.iteratedWirtinger k j (fun w ↦ (spanMetric D w : ℂ)) z := by
  rw [iteratedWirtinger_spanMetric j k hDo hz, iteratedWirtinger_spanMetric k j hDo hz,
    map_mul, Complex.conj_ofReal,
    conj_iteratedBivarPartial_reducedBergmanPolar j k hDo hz (by simpa using hz),
    Complex.conj_conj]

/-! ### 2. Span Jet Matrix, Higher-Order Curvature, and Gaussian Curvature -/

/-- The `(j, k)` Wirtinger jet entry $s_{j\bar{k}}(z) =
\frac{\partial^{j+k} s_D}{\partial z^j \partial \bar{z}^k}(z)$ of the span metric. -/
noncomputable def spanJetEntry (D : Set ℂ) (j k : ℕ) (z : ℂ) : ℂ :=
  Complex.iteratedWirtinger j k (fun w ↦ (spanMetric D w : ℂ)) z

/-- Definitional formula for `spanJetEntry`. -/
theorem spanJetEntry_def (D : Set ℂ) (j k : ℕ) (z : ℂ) :
    spanJetEntry D j k z =
      Complex.iteratedWirtinger j k (fun w ↦ (spanMetric D w : ℂ)) z := by rfl

/-- The `(0, 0)` entry of the span jet is `(spanMetric D z : ℂ)`. -/
@[simp, grind =]
theorem spanJetEntry_zero_zero (D : Set ℂ) (z : ℂ) :
    spanJetEntry D 0 0 z = (spanMetric D z : ℂ) := by
  simp [spanJetEntry_def]

/-- Expresses `spanJetEntry D j k z` via `iteratedBivarPartial j k (reducedBergmanPolar D)`. -/
theorem spanJetEntry_eq_pi_mul_iteratedBivarPartial {D : Set ℂ} (hDo : IsOpen D) (j k : ℕ)
    {z : ℂ} (hz : z ∈ D) :
    spanJetEntry D j k z =
      (Real.pi : ℂ) * iteratedBivarPartial j k (reducedBergmanPolar D) (z, starRingEnd ℂ z) :=
  iteratedWirtinger_spanMetric j k hDo hz

/-- Hermitian conjugation symmetry `conj (spanJetEntry D j k z) = spanJetEntry D k j z`. -/
theorem conj_spanJetEntry {D : Set ℂ} (hDo : IsOpen D) (j k : ℕ) {z : ℂ} (hz : z ∈ D) :
    starRingEnd ℂ (spanJetEntry D j k z) = spanJetEntry D k j z :=
  conj_iteratedWirtinger_spanMetric j k hDo hz

/-- The $(n+1) \times (n+1)$ Wirtinger jet matrix $[s_{j\bar{k}}(z)]_{j,k=0}^n$ of `spanMetric D`.
-/
@[expose] noncomputable def spanJetMatrix (n : ℕ) (D : Set ℂ) (z : ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun j k ↦ spanJetEntry D j.1 k.1 z

/-- Definitional formula for `spanJetMatrix`. -/
theorem spanJetMatrix_def (n : ℕ) (D : Set ℂ) (z : ℂ) :
    spanJetMatrix n D z = Matrix.of fun j k ↦ spanJetEntry D j.1 k.1 z := rfl

/-- Matrix entry evaluation for `spanJetMatrix`. -/
@[simp, grind =]
theorem spanJetMatrix_apply (n : ℕ) (D : Set ℂ) (z : ℂ) (j k : Fin (n + 1)) :
    spanJetMatrix n D z j k = spanJetEntry D j.1 k.1 z := rfl

/-- On an open set `D` at `z ∈ D`, `spanJetMatrix n D z` is a Hermitian matrix. -/
theorem isHermitian_spanJetMatrix {D : Set ℂ} (hDo : IsOpen D) (n : ℕ) {z : ℂ} (hz : z ∈ D) :
    (spanJetMatrix n D z).IsHermitian := by
  ext j k
  simp [Matrix.conjTranspose_apply, conj_spanJetEntry hDo k.1 j.1 hz]

/-- The determinant of `spanJetMatrix n D z` has vanishing imaginary part for `z ∈ D` (`IsOpen D`).
-/
@[simp]
theorem im_det_spanJetMatrix {D : Set ℂ} (hDo : IsOpen D) (n : ℕ) {z : ℂ} (hz : z ∈ D) :
    (Matrix.det (spanJetMatrix n D z)).im = 0 := by
  have hH := isHermitian_spanJetMatrix hDo n hz
  have hdet : star (Matrix.det (spanJetMatrix n D z)) = Matrix.det (spanJetMatrix n D z) := by
    rw [← Matrix.det_conjTranspose, hH.eq]
  exact Complex.conj_eq_iff_im.mp hdet

/-- On an open set `D`, `Matrix.det (spanJetMatrix n D z)` coincides with its real part. -/
theorem ofReal_re_det_spanJetMatrix {D : Set ℂ} (hDo : IsOpen D) (n : ℕ) {z : ℂ} (hz : z ∈ D) :
    ((Matrix.det (spanJetMatrix n D z)).re : ℂ) = Matrix.det (spanJetMatrix n D z) := by
  have h := Complex.re_add_im (Matrix.det (spanJetMatrix n D z))
  rw [im_det_spanJetMatrix hDo n hz, Complex.ofReal_zero, zero_mul, add_zero] at h
  exact h

/-- The universal constant $-\bigl(\prod_{k=1}^{n+1} k!\bigr)^2$ appearing as the curvature of any
proper simply connected domain and as the boundary limit of $\kappa_n(z : s_D)$. -/
@[expose] def spanCurvatureLimitConst (n : ℕ) : ℝ :=
  -(∏ k ∈ Finset.Icc 1 (n + 1), (k.factorial : ℝ)) ^ 2

/-- Definitional formula for `spanCurvatureLimitConst`. -/
theorem spanCurvatureLimitConst_def (n : ℕ) :
    spanCurvatureLimitConst n = -(∏ k ∈ Finset.Icc 1 (n + 1), (k.factorial : ℝ)) ^ 2 := rfl

/-- Evaluation `spanCurvatureLimitConst 0 = -1`. -/
@[simp]
theorem spanCurvatureLimitConst_zero : spanCurvatureLimitConst 0 = -1 := by
  simp [spanCurvatureLimitConst_def]

/-- Evaluation `spanCurvatureLimitConst 1 = -4`. -/
@[simp]
theorem spanCurvatureLimitConst_one : spanCurvatureLimitConst 1 = -4 := by
  rw [spanCurvatureLimitConst_def, Finset.prod_Icc_succ_top (by omega : 1 ≤ 1 + 1)]; norm_num

/-- Burbea's $n$-th order curvature of the span metric:
$\kappa_n(z : s_D) := -(n + 1)!\, s_D(z)^{-(n+1)(n+2)/2}\, \det[s_{j\bar{k}}(z)]_{j,k=0}^n$. -/
@[expose] noncomputable def spanHigherCurvature (n : ℕ) (D : Set ℂ) (z : ℂ) : ℝ :=
  -((n + 1).factorial : ℝ) *
    (spanMetric D z) ^ (-(((n + 1) * (n + 2) / 2 : ℕ) : ℤ)) *
    (Matrix.det (spanJetMatrix n D z)).re

/-- Definitional formula for `spanHigherCurvature`. -/
theorem spanHigherCurvature_def (n : ℕ) (D : Set ℂ) (z : ℂ) :
    spanHigherCurvature n D z =
      -((n + 1).factorial : ℝ) *
        (spanMetric D z) ^ (-(((n + 1) * (n + 2) / 2 : ℕ) : ℤ)) *
        (Matrix.det (spanJetMatrix n D z)).re := rfl

/-- Quotient reformulation of `spanHigherCurvature`. -/
theorem spanHigherCurvature_eq_div (n : ℕ) (D : Set ℂ) (z : ℂ) :
    spanHigherCurvature n D z =
      -((n + 1).factorial : ℝ) * (Matrix.det (spanJetMatrix n D z)).re /
        (spanMetric D z) ^ ((n + 1) * (n + 2) / 2) := by
  rw [spanHigherCurvature_def, zpow_neg, zpow_natCast]; ring

/-- The Gaussian curvature $\kappa(z : s_D) := \kappa_1(z : s_D)$ of the conformal metric
$s_D(z)\,|dz|^2$. -/
@[expose] noncomputable def spanGaussianCurvature (D : Set ℂ) (z : ℂ) : ℝ :=
  spanHigherCurvature 1 D z

/-- Definitional formula for `spanGaussianCurvature`. -/
theorem spanGaussianCurvature_def (D : Set ℂ) (z : ℂ) :
    spanGaussianCurvature D z = spanHigherCurvature 1 D z := rfl

/-- For any $C^2$ real-valued function `u : ℂ → ℝ` at `z`, the real Laplacian `Δ u z` equals
`4 * (Complex.wirtingerPartial (Complex.wirtingerConjPartial (fun w ↦ (u w : ℂ))) z).re`. -/
theorem laplacian_eq_four_mul_re_wirtingerPartial_wirtingerConjPartial {u : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    (Δ u) z =
      4 * (Complex.wirtingerPartial
        (Complex.wirtingerConjPartial (fun w ↦ (u w : ℂ))) z).re := by
  have hlevi :
      Complex.wirtingerPartial (Complex.wirtingerConjPartial (fun w ↦ (u w : ℂ))) z =
        TauCeti.leviForm u z 1 1 := by
    rw [Complex.wirtingerPartial_apply, Complex.wirtingerConjPartial_def]
    exact TauCeti.wirtingerDeriv_conjWirtingerDeriv_eq_leviForm hu 1 1
  rw [hlevi, TauCeti.re_leviForm_apply,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane u) z,
    iteratedFDeriv_two_apply u z ![1, 1],
    iteratedFDeriv_two_apply u z ![Complex.I, Complex.I]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
    mul_one]
  ring

private lemma wirtingerPartial_wirtingerConjPartial_log_spanMetric {D : Set ℂ} (hDo : IsOpen D)
    {z : ℂ} (hz : z ∈ D) (hs : 0 < spanMetric D z) :
    Complex.wirtingerPartial
        (Complex.wirtingerConjPartial (fun w ↦ (Real.log (spanMetric D w) : ℂ))) z =
      Matrix.det (spanJetMatrix 1 D z) / (spanMetric D z : ℂ) ^ 2 := by
  have hs_c2 : ContDiffAt ℝ 2 (spanMetric D) z :=
    (contDiffOn_spanMetric (n := 2) hDo).contDiffAt (hDo.mem_nhds hz)
  have hlog_c2 : ContDiffAt ℝ 2 Real.log (spanMetric D z) :=
    Real.contDiffAt_log.mpr hs.ne'
  have hcomp_c2 : ContDiffAt ℝ 2 (Real.log ∘ spanMetric D) z := hlog_c2.comp z hs_c2
  have hlevi_log :
      Complex.wirtingerPartial
          (Complex.wirtingerConjPartial (fun w ↦ (Real.log (spanMetric D w) : ℂ))) z =
        TauCeti.leviForm (Real.log ∘ spanMetric D) z 1 1 := by
    rw [Complex.wirtingerPartial_apply, Complex.wirtingerConjPartial_def]
    exact TauCeti.wirtingerDeriv_conjWirtingerDeriv_eq_leviForm hcomp_c2 1 1
  have hlevi_s : spanJetEntry D 1 1 z = TauCeti.leviForm (spanMetric D) z 1 1 := by
    rw [spanJetEntry_def, Complex.iteratedWirtinger_def]
    simp only [Function.iterate_one, Complex.wirtingerPartial_apply,
      Complex.wirtingerConjPartial_def]
    exact TauCeti.wirtingerDeriv_conjWirtingerDeriv_eq_leviForm hs_c2 1 1
  have hd2_log : iteratedDeriv 2 Real.log (spanMetric D z) = -((spanMetric D z) ^ 2)⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_log', deriv_inv]
  have hd_ofReal : HasFDerivAt (fun w ↦ (spanMetric D w : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (spanMetric D) z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (hs_c2.differentiableAt (by norm_num)).hasFDerivAt
  have hext_eq : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (spanMetric D) z) 1 =
      2 * spanJetEntry D 1 0 z := by
    rw [spanJetEntry_def, Complex.iteratedWirtinger_def]
    simp only [Function.iterate_zero, id_eq, Function.iterate_one,
      Complex.wirtingerPartial_apply, TauCeti.wirtingerDeriv_apply]
    rw [hd_ofReal.fderiv]
    apply Complex.ext <;> simp [StrongDual.extendRCLike_apply]
  have hconj_10 : starRingEnd ℂ (spanJetEntry D 1 0 z) = spanJetEntry D 0 1 z :=
    conj_spanJetEntry hDo 1 0 hz
  rw [hlevi_log, TauCeti.leviForm_scalar_comp_apply hlog_c2 hs_c2 1 1,
    Real.deriv_log, hd2_log, ← hlevi_s, hext_eq, map_mul, Complex.conj_ofNat, hconj_10,
    Matrix.det_fin_two]
  simp only [spanJetMatrix_apply, Fin.val_zero, Fin.val_one, spanJetEntry_zero_zero,
    Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_pow]
  have hs_ne : (spanMetric D z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp [hs_ne]
  ring

/-- Wirtinger log-metric formula for the Gaussian curvature of the span metric:
$\kappa(z : s_D) = -2\,\mathrm{Re}(\partial_z \partial_{\bar z} \log s_D(z)) / s_D(z)$. -/
theorem spanGaussianCurvature_eq_neg_two_mul_wirtinger_log_div
    {D : Set ℂ} (hDo : IsOpen D) {z : ℂ} (hz : z ∈ D) (hs : 0 < spanMetric D z) :
    spanGaussianCurvature D z =
      -2 * (Complex.wirtingerPartial
          (Complex.wirtingerConjPartial (fun w ↦ (Real.log (spanMetric D w) : ℂ))) z).re /
        spanMetric D z := by
  have hdet_eq : (Matrix.det (spanJetMatrix 1 D z)).re =
      (spanMetric D z) ^ 2 *
        (Complex.wirtingerPartial
          (Complex.wirtingerConjPartial (fun w ↦ (Real.log (spanMetric D w) : ℂ))) z).re := by
    have h := congrArg Complex.re
      (wirtingerPartial_wirtingerConjPartial_log_spanMetric hDo hz hs)
    rw [← Complex.ofReal_pow, Complex.div_ofReal_re] at h
    have hs2 : (spanMetric D z) ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
    rw [h]
    field_simp [hs2]
  rw [spanGaussianCurvature_def, spanHigherCurvature_eq_div, hdet_eq]
  have hnum : ((1 + 1).factorial : ℝ) = 2 := by norm_num
  have hexp : (1 + 1) * (1 + 2) / 2 = 3 := by norm_num
  rw [hnum, hexp]
  have hs_ne : spanMetric D z ≠ 0 := hs.ne'
  field_simp [hs_ne]

/-- Standard real-Laplacian formula for the Gaussian curvature of the span metric:
$\kappa(z : s_D) = -\Delta(\log s_D)(z) / (2 s_D(z))$. -/
theorem spanGaussianCurvature_eq_neg_laplacian_log_div {D : Set ℂ} (hDo : IsOpen D) {z : ℂ}
    (hz : z ∈ D) (hs : 0 < spanMetric D z) :
    spanGaussianCurvature D z =
      -(Δ (fun w ↦ Real.log (spanMetric D w)) z) / (2 * spanMetric D z) := by
  have hs_c2 : ContDiffAt ℝ 2 (spanMetric D) z :=
    (contDiffOn_spanMetric (n := 2) hDo).contDiffAt (hDo.mem_nhds hz)
  have hcomp_c2 : ContDiffAt ℝ 2 (fun w ↦ Real.log (spanMetric D w)) z :=
    (Real.contDiffAt_log.mpr hs.ne').comp z hs_c2
  rw [spanGaussianCurvature_eq_neg_two_mul_wirtinger_log_div hDo hz hs,
    laplacian_eq_four_mul_re_wirtingerPartial_wirtingerConjPartial hcomp_c2]
  have hs_ne : spanMetric D z ≠ 0 := hs.ne'
  field_simp [hs_ne]
  ring

/-! ### 3. Conformal Invariance of Jet Matrices and Higher-Order Curvatures -/

private noncomputable def jetChangeCoeffs (φ : ℂ → ℂ) : ℕ → ℕ → ℂ → ℂ
  | 0, 0 => deriv φ
  | 0, _ + 1 => 0
  | j + 1, p => fun z ↦
      deriv (jetChangeCoeffs φ j p) z +
        if p = 0 then 0 else jetChangeCoeffs φ j (p - 1) z * deriv φ z

private lemma jetChangeCoeffs_eq_zero_of_lt (φ : ℂ → ℂ) :
    ∀ {j p : ℕ}, j < p → jetChangeCoeffs φ j p = 0
  | 0, _ + 1, _ => rfl
  | j + 1, p + 1, hlt => by
    ext z
    have h1 : jetChangeCoeffs φ j (p + 1) = 0 :=
      jetChangeCoeffs_eq_zero_of_lt φ (by omega)
    have h2 : jetChangeCoeffs φ j p = 0 :=
      jetChangeCoeffs_eq_zero_of_lt φ (Nat.lt_of_succ_lt_succ hlt)
    simp [jetChangeCoeffs, h1, h2]

private lemma jetChangeCoeffs_diag (φ : ℂ → ℂ) (j : ℕ) (z : ℂ) :
    jetChangeCoeffs φ j j z = (deriv φ z) ^ (j + 1) := by
  induction j with
  | zero => simp [jetChangeCoeffs]
  | succ j ih =>
    have hzero : jetChangeCoeffs φ j (j + 1) = 0 :=
      jetChangeCoeffs_eq_zero_of_lt φ (Nat.lt_succ_self j)
    simp [jetChangeCoeffs, hzero, ih, pow_succ]

private lemma differentiableOn_jetChangeCoeffs {D₁ : Set ℂ} (hD₁ : IsOpen D₁) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ D₁) :
    ∀ j p : ℕ, DifferentiableOn ℂ (jetChangeCoeffs φ j p) D₁
  | 0, 0 => hφ.deriv hD₁
  | 0, _ + 1 => differentiableOn_const 0
  | j + 1, p => by
    refine ((differentiableOn_jetChangeCoeffs hD₁ hφ j p).deriv hD₁).add ?_
    split_ifs with hp
    · exact differentiableOn_const 0
    · exact (differentiableOn_jetChangeCoeffs hD₁ hφ j (p - 1)).fun_mul (hφ.deriv hD₁)

private lemma jetChangeCoeffs_conj_comp_conj (φ : ℂ → ℂ) :
    ∀ j p : ℕ,
      jetChangeCoeffs (fun v ↦ starRingEnd ℂ (φ (starRingEnd ℂ v))) j p =
        fun v ↦ starRingEnd ℂ (jetChangeCoeffs φ j p (starRingEnd ℂ v))
  | 0, 0 => by
    ext v
    exact congrFun (deriv_conj_conj (f := φ)) v
  | 0, _ + 1 => by
    ext v
    simp [jetChangeCoeffs]
  | j + 1, p => by
    ext v
    let ψ : ℂ → ℂ := fun u ↦ starRingEnd ℂ (φ (starRingEnd ℂ u))
    have ih_p := jetChangeCoeffs_conj_comp_conj φ j p
    have hd_p : deriv (jetChangeCoeffs ψ j p) v =
        starRingEnd ℂ (deriv (jetChangeCoeffs φ j p) (starRingEnd ℂ v)) := by
      change deriv (jetChangeCoeffs (fun u ↦ starRingEnd ℂ (φ (starRingEnd ℂ u))) j p) v = _
      rw [ih_p]
      exact congrFun (deriv_conj_conj (f := jetChangeCoeffs φ j p)) v
    have hd_ψ : deriv ψ v = starRingEnd ℂ (deriv φ (starRingEnd ℂ v)) :=
      congrFun (deriv_conj_conj (f := φ)) v
    change deriv (jetChangeCoeffs ψ j p) v +
        (if p = 0 then 0 else jetChangeCoeffs ψ j (p - 1) v * deriv ψ v) = _
    rw [hd_p, jetChangeCoeffs]
    by_cases hp : p = 0
    · simp [hp]
    · have ih_pm1 := congrFun (jetChangeCoeffs_conj_comp_conj φ j (p - 1)) v
      simp [hp, ψ, ih_pm1, hd_ψ]

private lemma differentiableOn_iteratedDeriv {D : Set ℂ} (hDo : IsOpen D) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h D) :
    ∀ p : ℕ, DifferentiableOn ℂ (iteratedDeriv p h) D
  | 0 => by simpa using hh
  | p + 1 => by
    rw [iteratedDeriv_succ]
    exact (differentiableOn_iteratedDeriv hDo hh p).deriv hDo

private lemma iteratedDeriv_comp_mul_deriv {D₁ D₂ : Set ℂ} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    {φ h : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ D₁) (hmaps : MapsTo φ D₁ D₂)
    (hh : DifferentiableOn ℂ h D₂) (j : ℕ) {z : ℂ} (hz : z ∈ D₁) :
    iteratedDeriv j (fun u ↦ h (φ u) * deriv φ u) z =
      ∑ p ∈ Finset.range (j + 1), jetChangeCoeffs φ j p z * iteratedDeriv p h (φ z) := by
  induction j generalizing z with
  | zero =>
    simp [jetChangeCoeffs, mul_comm]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j (fun u ↦ h (φ u) * deriv φ u) =ᶠ[𝓝 z]
        fun u ↦ ∑ p ∈ Finset.range (j + 1),
          jetChangeCoeffs φ j p u * iteratedDeriv p h (φ u) := by
      filter_upwards [hD₁.mem_nhds hz] with u hu using ih hu
    rw [hev.deriv_eq]
    have hdiff_term : ∀ p ∈ Finset.range (j + 1),
        DifferentiableAt ℂ (fun u ↦ jetChangeCoeffs φ j p u * iteratedDeriv p h (φ u)) z := by
      intro p _
      have hc := (differentiableOn_jetChangeCoeffs hD₁ hφ j p).differentiableAt (hD₁.mem_nhds hz)
      have hdφ := hφ.differentiableAt (hD₁.mem_nhds hz)
      have hdh := (differentiableOn_iteratedDeriv hD₂ hh p).differentiableAt
        (hD₂.mem_nhds (hmaps hz))
      exact hc.mul (hdh.comp z hdφ)
    have hsum_der : deriv (fun u ↦ ∑ p ∈ Finset.range (j + 1),
          jetChangeCoeffs φ j p u * iteratedDeriv p h (φ u)) z =
        ∑ p ∈ Finset.range (j + 1),
          (deriv (jetChangeCoeffs φ j p) z * iteratedDeriv p h (φ z) +
            (jetChangeCoeffs φ j p z * deriv φ z) * iteratedDeriv (p + 1) h (φ z)) := by
      rw [deriv_fun_sum hdiff_term]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hc := (differentiableOn_jetChangeCoeffs hD₁ hφ j p).differentiableAt (hD₁.mem_nhds hz)
      have hdφ := hφ.differentiableAt (hD₁.mem_nhds hz)
      have hdh := (differentiableOn_iteratedDeriv hD₂ hh p).differentiableAt
        (hD₂.mem_nhds (hmaps hz))
      have hd_prod : HasDerivAt
          (fun u ↦ jetChangeCoeffs φ j p u * iteratedDeriv p h (φ u))
          (deriv (jetChangeCoeffs φ j p) z * iteratedDeriv p h (φ z) +
            jetChangeCoeffs φ j p z * (deriv (iteratedDeriv p h) (φ z) * deriv φ z)) z :=
        hc.hasDerivAt.mul (hdh.hasDerivAt.comp z hdφ.hasDerivAt)
      rw [hd_prod.deriv, ← iteratedDeriv_succ]
      ring
    rw [hsum_der, Finset.sum_add_distrib]
    have h1 : ∑ p ∈ Finset.range (j + 1),
          deriv (jetChangeCoeffs φ j p) z * iteratedDeriv p h (φ z) =
        ∑ p ∈ Finset.range (j + 2),
          deriv (jetChangeCoeffs φ j p) z * iteratedDeriv p h (φ z) := by
      symm
      rw [Finset.sum_range_succ, jetChangeCoeffs_eq_zero_of_lt φ (Nat.lt_succ_self j)]
      simp
    have h2 : ∑ p ∈ Finset.range (j + 1),
          (jetChangeCoeffs φ j p z * deriv φ z) * iteratedDeriv (p + 1) h (φ z) =
        ∑ p ∈ Finset.range (j + 2),
          (if p = 0 then 0 else jetChangeCoeffs φ j (p - 1) z * deriv φ z) *
            iteratedDeriv p h (φ z) := by
      rw [Finset.sum_range_succ' _ (j + 1)]
      simp
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← add_mul]
    rfl

private lemma isOpen_conj_image {U : Set ℂ} (hU : IsOpen U) :
    IsOpen ((starRingEnd ℂ) '' U) := by
  have heq : (starRingEnd ℂ) '' U = (starRingEnd ℂ) ⁻¹' U := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hw
      exact ⟨starRingEnd ℂ w, hw, Complex.conj_conj w⟩
  rw [heq]
  exact Complex.continuous_conj.isOpen_preimage _ hU

private noncomputable def spanJetChangeMatrix (n : ℕ) (φ : ℂ → ℂ) (z : ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun j p ↦ jetChangeCoeffs φ j.1 p.1 z

private lemma spanJetMatrix_biholomorph_eq_conjTranspose_mul {D₁ D₂ : Set ℂ} {φ : ℂ → ℂ} {z : ℂ}
    (n : ℕ) (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (hφ : DifferentiableOn ℂ φ D₁)
    (hbij : BijOn φ D₁ D₂) (hz : z ∈ D₁) :
    spanJetMatrix n D₁ z =
      spanJetChangeMatrix n φ z * spanJetMatrix n D₂ (φ z) *
        (spanJetChangeMatrix n φ z).conjTranspose := by
  let U₁ : Set ℂ := (starRingEnd ℂ) '' D₁
  let U₂ : Set ℂ := (starRingEnd ℂ) '' D₂
  have hU₁ : IsOpen U₁ := isOpen_conj_image hD₁
  have hU₂ : IsOpen U₂ := isOpen_conj_image hD₂
  let ψ : ℂ → ℂ := fun v ↦ starRingEnd ℂ (φ (starRingEnd ℂ v))
  have hψ_diff : DifferentiableOn ℂ ψ U₁ := by
    rintro v ⟨ζ, hζ, rfl⟩
    exact (hφ.differentiableAt (hD₁.mem_nhds hζ)).star_star.differentiableWithinAt
  have hψ_maps : MapsTo ψ U₁ U₂ := by
    rintro v ⟨ζ, hζ, rfl⟩
    exact ⟨φ ζ, hbij.mapsTo hζ, by simp [ψ]⟩
  have hP₂_an := analyticOnNhd_reducedBergmanPolar hD₂
  ext j k
  rw [spanJetMatrix_apply, spanJetEntry_eq_pi_mul_iteratedBivarPartial hD₁ j.1 k.1 hz,
    iteratedBivarPartial_eq_iteratedDeriv]
  have hstep1 : ∀ u ∈ D₁,
      iteratedDeriv k.1 (fun v ↦ reducedBergmanPolar D₁ (u, v)) (starRingEnd ℂ z) =
        ∑ q ∈ Finset.range (k.1 + 1),
          starRingEnd ℂ (jetChangeCoeffs φ k.1 q z) *
            ((bivarPartialRight)^[q] (reducedBergmanPolar D₂)
                (φ u, starRingEnd ℂ (φ z)) * deriv φ u) := by
    intro u hu
    have hev_v : (fun v ↦ reducedBergmanPolar D₁ (u, v)) =ᶠ[𝓝 (starRingEnd ℂ z)]
        fun v ↦ deriv φ u * (reducedBergmanPolar D₂ (φ u, ψ v) * deriv ψ v) := by
      filter_upwards [hU₁.mem_nhds ⟨z, hz, rfl⟩] with v hv
      rcases hv with ⟨ζ, hζ, rfl⟩
      have hdψ : deriv ψ (starRingEnd ℂ ζ) = starRingEnd ℂ (deriv φ ζ) :=
        (congrFun (deriv_conj_conj (f := φ)) (starRingEnd ℂ ζ)).trans (by simp)
      rw [reducedBergmanPolar_apply, reducedBergmanPolar_apply, Complex.conj_conj,
        reducedBergmanKernel_biholomorph hD₁ hD₂ hφ hbij hu hζ, hdψ]
      simp only [ψ, Complex.conj_conj]
      ring
    have hh_u : DifferentiableOn ℂ (fun w ↦ reducedBergmanPolar D₂ (φ u, w)) U₂ := by
      intro w hw
      exact (hP₂_an (φ u, w) ⟨hbij.mapsTo hu, hw⟩).curry_right.differentiableAt
        |>.differentiableWithinAt
    rw [hev_v.iteratedDeriv_eq, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_mul_deriv hU₁ hU₂ hψ_diff hψ_maps hh_u k.1 ⟨z, hz, rfl⟩,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hcoeff := congrFun (jetChangeCoeffs_conj_comp_conj φ k.1 q) (starRingEnd ℂ z)
    simp only [Complex.conj_conj] at hcoeff
    rw [hcoeff]
    have hψz : ψ (starRingEnd ℂ z) = starRingEnd ℂ (φ z) := by simp [ψ]
    rw [hψz, ← iterate_bivarPartialRight_apply]
    ring
  have hev_u : (fun u ↦ iteratedDeriv k.1 (fun v ↦ reducedBergmanPolar D₁ (u, v))
        (starRingEnd ℂ z)) =ᶠ[𝓝 z]
      fun u ↦ ∑ q ∈ Finset.range (k.1 + 1),
        starRingEnd ℂ (jetChangeCoeffs φ k.1 q z) *
          ((bivarPartialRight)^[q] (reducedBergmanPolar D₂)
              (φ u, starRingEnd ℂ (φ z)) * deriv φ u) := by
    filter_upwards [hD₁.mem_nhds hz] with u hu using hstep1 u hu
  rw [hev_u.iteratedDeriv_eq]
  have hstep2 : ∀ q : ℕ,
      iteratedDeriv j.1 (fun u ↦
          starRingEnd ℂ (jetChangeCoeffs φ k.1 q z) *
            ((bivarPartialRight)^[q] (reducedBergmanPolar D₂)
                (φ u, starRingEnd ℂ (φ z)) * deriv φ u)) z =
        ∑ p ∈ Finset.range (j.1 + 1),
          jetChangeCoeffs φ j.1 p z *
            iteratedBivarPartial p q (reducedBergmanPolar D₂)
              (φ z, starRingEnd ℂ (φ z)) *
            starRingEnd ℂ (jetChangeCoeffs φ k.1 q z) := by
    intro q
    let g_q : ℂ → ℂ := fun w₁ ↦
      (bivarPartialRight)^[q] (reducedBergmanPolar D₂) (w₁, starRingEnd ℂ (φ z))
    have hg_q_an : AnalyticOnNhd ℂ g_q D₂ := fun w₁ hw₁ ↦
      (analyticAt_iterate_bivarPartialRight q
        (hP₂_an (w₁, starRingEnd ℂ (φ z)) ⟨hw₁, φ z, hbij.mapsTo hz, rfl⟩)).curry_left
    have hg_q_diff : DifferentiableOn ℂ g_q D₂ := hg_q_an.differentiableOn
    rw [iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_mul_deriv hD₁ hD₂ hφ hbij.mapsTo hg_q_diff j.1 hz,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h_eq : iteratedDeriv p g_q (φ z) =
        iteratedBivarPartial p q (reducedBergmanPolar D₂) (φ z, starRingEnd ℂ (φ z)) := by
      rw [iteratedBivarPartial_def, iterate_bivarPartialLeft_apply]
    rw [h_eq]
    ring
  have hiter_sum : ∀ s : Finset ℕ,
      (∀ q ∈ s, ContDiffAt ℂ j.1 (fun u ↦
        starRingEnd ℂ (jetChangeCoeffs φ k.1 q z) *
          ((bivarPartialRight)^[q] (reducedBergmanPolar D₂)
              (φ u, starRingEnd ℂ (φ z)) * deriv φ u)) z) →
      iteratedDeriv j.1 (fun u ↦ ∑ q ∈ s,
          starRingEnd ℂ (jetChangeCoeffs φ k.1 q z) *
            ((bivarPartialRight)^[q] (reducedBergmanPolar D₂)
                (φ u, starRingEnd ℂ (φ z)) * deriv φ u)) z =
        ∑ q ∈ s, iteratedDeriv j.1 (fun u ↦
          starRingEnd ℂ (jetChangeCoeffs φ k.1 q z) *
            ((bivarPartialRight)^[q] (reducedBergmanPolar D₂)
                (φ u, starRingEnd ℂ (φ z)) * deriv φ u)) z := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ihs =>
      have ha_cd := hs a (Finset.mem_insert_self a s)
      have hs_cd : ContDiffAt ℂ j.1 (fun u ↦ ∑ q ∈ s,
          starRingEnd ℂ (jetChangeCoeffs φ k.1 q z) *
            ((bivarPartialRight)^[q] (reducedBergmanPolar D₂)
                (φ u, starRingEnd ℂ (φ z)) * deriv φ u)) z :=
        ContDiffAt.sum fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
      simp only [Finset.sum_insert ha]
      exact (iteratedDeriv_add ha_cd hs_cd).trans
        (congrArg _ (ihs fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)))
  have hcd_all : ∀ q ∈ Finset.range (k.1 + 1), ContDiffAt ℂ j.1 (fun u ↦
      starRingEnd ℂ (jetChangeCoeffs φ k.1 q z) *
        ((bivarPartialRight)^[q] (reducedBergmanPolar D₂)
            (φ u, starRingEnd ℂ (φ z)) * deriv φ u)) z := by
    intro q _
    have hφ_an : AnalyticAt ℂ φ z := (hφ.analyticOnNhd hD₁) z hz
    have hdφ_an : AnalyticAt ℂ (deriv φ) z := ((hφ.deriv hD₁).analyticOnNhd hD₁) z hz
    have hg_an : AnalyticAt ℂ (fun w₁ ↦
        (bivarPartialRight)^[q] (reducedBergmanPolar D₂) (w₁, starRingEnd ℂ (φ z))) (φ z) :=
      (analyticAt_iterate_bivarPartialRight q
        (hP₂_an (φ z, starRingEnd ℂ (φ z))
          ⟨hbij.mapsTo hz, φ z, hbij.mapsTo hz, rfl⟩)).curry_left
    exact (analyticAt_const.mul ((hg_an.comp hφ_an).mul hdφ_an)).contDiffAt
  rw [hiter_sum _ hcd_all]
  simp_rw [hstep2, Finset.mul_sum]
  simp only [Matrix.mul_apply, spanJetChangeMatrix, Matrix.of_apply, spanJetMatrix_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Finset.sum_mul]
  have hrhs_q : (∑ q : Fin (n + 1), ∑ p : Fin (n + 1),
        jetChangeCoeffs φ j.1 p.1 z * spanJetEntry D₂ p.1 q.1 (φ z) *
          starRingEnd ℂ (jetChangeCoeffs φ k.1 q.1 z)) =
      ∑ q ∈ Finset.range (k.1 + 1), ∑ p ∈ Finset.range (j.1 + 1),
        (Real.pi : ℂ) * (jetChangeCoeffs φ j.1 p z *
          iteratedBivarPartial p q (reducedBergmanPolar D₂) (φ z, starRingEnd ℂ (φ z)) *
          starRingEnd ℂ (jetChangeCoeffs φ k.1 q z)) := by
    have hinner_p : ∀ q : ℕ,
        (∑ p : Fin (n + 1),
          jetChangeCoeffs φ j.1 p.1 z * spanJetEntry D₂ p.1 q (φ z) *
            starRingEnd ℂ (jetChangeCoeffs φ k.1 q z)) =
        ∑ p ∈ Finset.range (j.1 + 1),
          (Real.pi : ℂ) * (jetChangeCoeffs φ j.1 p z *
            iteratedBivarPartial p q (reducedBergmanPolar D₂) (φ z, starRingEnd ℂ (φ z)) *
            starRingEnd ℂ (jetChangeCoeffs φ k.1 q z)) := by
      intro q
      rw [Fin.sum_univ_eq_sum_range
        (fun p ↦ jetChangeCoeffs φ j.1 p z * spanJetEntry D₂ p q (φ z) *
          starRingEnd ℂ (jetChangeCoeffs φ k.1 q z)) (n + 1)]
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt j.2))]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [spanJetEntry_eq_pi_mul_iteratedBivarPartial hD₂ p q (hbij.mapsTo hz)]
        ring
      · intro p _ hp
        rw [Finset.mem_range] at hp
        rw [congrFun (jetChangeCoeffs_eq_zero_of_lt φ (by omega : j.1 < p)) z]
        simp
    simp_rw [hinner_p]
    rw [Fin.sum_univ_eq_sum_range
      (fun q ↦ ∑ p ∈ Finset.range (j.1 + 1),
        (Real.pi : ℂ) * (jetChangeCoeffs φ j.1 p z *
          iteratedBivarPartial p q (reducedBergmanPolar D₂) (φ z, starRingEnd ℂ (φ z)) *
          starRingEnd ℂ (jetChangeCoeffs φ k.1 q z))) (n + 1)]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt k.2))]
    intro q _ hq
    rw [Finset.mem_range] at hq
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [congrFun (jetChangeCoeffs_eq_zero_of_lt φ (by omega : k.1 < q)) z]
    simp
  exact hrhs_q.symm

private lemma sum_fin_succ_eq_choose (n : ℕ) :
    (∑ j : Fin (n + 1), (j.1 + 1)) = (n + 1) * (n + 2) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ m + 1) (n + 1)]
  have h2 : 2 * ∑ j ∈ Finset.range (n + 1), (j + 1) = (n + 1) * (n + 2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  omega

/-- Biholomorphic Jacobian scaling of the determinant of `spanJetMatrix n D z`:
$\det[s_{D_1, j\bar{k}}(z)] = |\varphi'(z)|^{(n+1)(n+2)} \det[s_{D_2, j\bar{k}}(\varphi(z))]$. -/
theorem det_spanJetMatrix_biholomorph {D₁ D₂ : Set ℂ} {φ : ℂ → ℂ} {z : ℂ} (n : ℕ)
    (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (hφ : DifferentiableOn ℂ φ D₁)
    (hbij : BijOn φ D₁ D₂) (hz : z ∈ D₁) :
    Matrix.det (spanJetMatrix n D₁ z) =
      ((‖deriv φ z‖ ^ ((n + 1) * (n + 2)) : ℝ) : ℂ) *
        Matrix.det (spanJetMatrix n D₂ (φ z)) := by
  let L := spanJetChangeMatrix n φ z
  have hL_tri : L.IsLowerTriangular := fun j p hjp ↦
    congrFun (jetChangeCoeffs_eq_zero_of_lt φ hjp) z
  have hL_det : L.det = (deriv φ z) ^ ((n + 1) * (n + 2) / 2) := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    have hdiag : (∏ j : Fin (n + 1), L j j) = ∏ j : Fin (n + 1), (deriv φ z) ^ (j.1 + 1) :=
      Finset.prod_congr rfl fun j _ ↦ jetChangeCoeffs_diag φ j.1 z
    rw [hdiag, Finset.prod_pow_eq_pow_sum, sum_fin_succ_eq_choose]
  have heven : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) := by
    obtain ⟨m, hm⟩ := Nat.even_mul_succ_self (n + 1)
    rw [hm]
    omega
  rw [spanJetMatrix_biholomorph_eq_conjTranspose_mul n hD₁ hD₂ hφ hbij hz,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  change L.det * (spanJetMatrix n D₂ (φ z)).det * starRingEnd ℂ L.det = _
  rw [hL_det, map_pow]
  have hprod : (deriv φ z) ^ ((n + 1) * (n + 2) / 2) *
      starRingEnd ℂ (deriv φ z) ^ ((n + 1) * (n + 2) / 2) =
      ((‖deriv φ z‖ ^ ((n + 1) * (n + 2)) : ℝ) : ℂ) := by
    rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← pow_mul,
      heven]
  calc (deriv φ z) ^ ((n + 1) * (n + 2) / 2) * (spanJetMatrix n D₂ (φ z)).det *
          starRingEnd ℂ (deriv φ z) ^ ((n + 1) * (n + 2) / 2)
      = ((deriv φ z) ^ ((n + 1) * (n + 2) / 2) *
          starRingEnd ℂ (deriv φ z) ^ ((n + 1) * (n + 2) / 2)) *
          (spanJetMatrix n D₂ (φ z)).det := by ring
    _ = ((‖deriv φ z‖ ^ ((n + 1) * (n + 2)) : ℝ) : ℂ) *
          (spanJetMatrix n D₂ (φ z)).det := by rw [hprod]

/-- **Conformal invariance of $n$-th order curvature**: for any biholomorphism $\varphi : D_1 \to
D_2$ between open planar sets and any $z \in D_1$,
$\kappa_n(z : s_{D_1}) = \kappa_n(\varphi(z) : s_{D_2})$. -/
theorem spanHigherCurvature_conformal_invariant {D₁ D₂ : Set ℂ} {φ : ℂ → ℂ} {z : ℂ} (n : ℕ)
    (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (hφ : DifferentiableOn ℂ φ D₁)
    (hbij : BijOn φ D₁ D₂) (hz : z ∈ D₁) :
    spanHigherCurvature n D₁ z = spanHigherCurvature n D₂ (φ z) := by
  let N : ℕ := (n + 1) * (n + 2) / 2
  have h2N : 2 * N = (n + 1) * (n + 2) := by
    obtain ⟨m, hm⟩ := Nat.even_mul_succ_self (n + 1)
    dsimp only [N]
    rw [hm]
    omega
  have hdφ_ne : deriv φ z ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hφ hD₁ hbij.injOn hz
  have hpow_ne : ‖deriv φ z‖ ^ ((n + 1) * (n + 2)) ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr hdφ_ne)
  have hdet_re : (Matrix.det (spanJetMatrix n D₁ z)).re =
      ‖deriv φ z‖ ^ ((n + 1) * (n + 2)) * (Matrix.det (spanJetMatrix n D₂ (φ z))).re := by
    rw [det_spanJetMatrix_biholomorph n hD₁ hD₂ hφ hbij hz, Complex.re_ofReal_mul]
  have hs_pow : (spanMetric D₁ z) ^ N =
      (spanMetric D₂ (φ z)) ^ N * ‖deriv φ z‖ ^ ((n + 1) * (n + 2)) := by
    rw [← spanMetric_pullback hD₁ hD₂ hφ hbij hz, mul_pow, ← pow_mul, h2N]
  rw [spanHigherCurvature_eq_div, spanHigherCurvature_eq_div, hdet_re]
  change -((n + 1).factorial : ℝ) *
        (‖deriv φ z‖ ^ ((n + 1) * (n + 2)) * (Matrix.det (spanJetMatrix n D₂ (φ z))).re) /
        (spanMetric D₁ z) ^ N =
      -((n + 1).factorial : ℝ) * (Matrix.det (spanJetMatrix n D₂ (φ z))).re /
        (spanMetric D₂ (φ z)) ^ N
  rw [hs_pow]
  have hnum_eq : -((n + 1).factorial : ℝ) *
      (‖deriv φ z‖ ^ ((n + 1) * (n + 2)) * (Matrix.det (spanJetMatrix n D₂ (φ z))).re) =
      (-((n + 1).factorial : ℝ) * (Matrix.det (spanJetMatrix n D₂ (φ z))).re) *
        ‖deriv φ z‖ ^ ((n + 1) * (n + 2)) := by ring
  rw [hnum_eq, mul_div_mul_right _ _ hpow_ne]

/-- Conformal invariance of `spanGaussianCurvature`. -/
theorem spanGaussianCurvature_conformal_invariant {D₁ D₂ : Set ℂ} {φ : ℂ → ℂ} {z : ℂ}
    (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (hφ : DifferentiableOn ℂ φ D₁)
    (hbij : BijOn φ D₁ D₂) (hz : z ∈ D₁) :
    spanGaussianCurvature D₁ z = spanGaussianCurvature D₂ (φ z) :=
  spanHigherCurvature_conformal_invariant 1 hD₁ hD₂ hφ hbij hz

/-! ### 4. Exact Constant Evaluations on Model and Simply Connected Domains -/

private lemma iteratedDeriv_inv_one_sub_mul_sq (u : ℂ) (k : ℕ) {v : ℂ} (huv : 1 - u * v ≠ 0) :
    iteratedDeriv k (fun w : ℂ ↦ ((1 - u * w) ^ 2)⁻¹) v =
      ((k + 1).factorial : ℂ) * u ^ k * ((1 - u * v) ^ (k + 2))⁻¹ := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {w : ℂ | 1 - u * w ≠ 0} :=
      isOpen_compl_singleton.preimage (continuous_const.sub (continuous_const.mul continuous_id))
    have hev : iteratedDeriv k (fun w : ℂ ↦ ((1 - u * w) ^ 2)⁻¹) =ᶠ[𝓝 v]
        fun w : ℂ ↦ ((k + 1).factorial : ℂ) * u ^ k * ((1 - u * w) ^ (k + 2))⁻¹ := by
      filter_upwards [hopen.mem_nhds huv] with w hw using ih hw
    rw [hev.deriv_eq]
    have hd_lin : HasDerivAt (fun w : ℂ ↦ 1 - u * w) (-u) v := by
      simpa using ((hasDerivAt_id v).const_mul u).const_sub (1 : ℂ)
    have hd_pow := hd_lin.pow (k + 2)
    have hd_inv := hd_pow.inv (pow_ne_zero (k + 2) huv)
    have hd_full : HasDerivAt (fun w : ℂ ↦ ((k + 1).factorial : ℂ) * u ^ k *
        ((1 - u * w) ^ (k + 2))⁻¹) _ v :=
      hd_inv.const_mul (((k + 1).factorial : ℂ) * u ^ k)
    rw [hd_full.deriv, Nat.factorial_succ (k + 1)]
    simp only [Pi.pow_apply]
    push_cast
    field_simp [huv]
    ring

private lemma iteratedDeriv_pow_zero (j k : ℕ) :
    iteratedDeriv j (fun u : ℂ ↦ u ^ k) 0 = if j = k then (k.factorial : ℂ) else 0 := by
  induction j generalizing k with
  | zero =>
    rcases k with _ | k <;> simp
  | succ j ih =>
    rcases k with _ | k
    · simp [iteratedDeriv_const]
    · rw [iteratedDeriv_succ']
      have hd : deriv (fun u : ℂ ↦ u ^ (k + 1)) = fun u : ℂ ↦ ((k + 1 : ℕ) : ℂ) * u ^ k := by
        ext u
        simp
      rw [hd, iteratedDeriv_const_mul_field, ih k]
      by_cases hjk : j = k
      · subst hjk
        simp [Nat.factorial_succ]
      · simp [hjk]

/-- Explicit Wirtinger jet entries of the unit disk `Metric.ball (0 : ℂ) 1` at the origin `0`. -/
theorem spanJetEntry_unitDisk_zero (j k : ℕ) :
    spanJetEntry (Metric.ball (0 : ℂ) 1) j k 0 =
      if j = k then (((k + 1).factorial * k.factorial : ℕ) : ℂ) else 0 := by
  rw [spanJetEntry_eq_pi_mul_iteratedBivarPartial isOpen_ball j k (mem_ball_self zero_lt_one),
    map_zero, ← iteratedBivarPartial_const_mul, iteratedBivarPartial_eq_iteratedDeriv]
  have hinner : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv k (fun w ↦ (Real.pi : ℂ) * reducedBergmanPolar (Metric.ball 0 1) (u, w)) 0 =
        ((k + 1).factorial : ℂ) * u ^ k := by
    intro u hu
    have hev_w : (fun w ↦ (Real.pi : ℂ) * reducedBergmanPolar (Metric.ball 0 1) (u, w)) =ᶠ[𝓝 0]
        fun w : ℂ ↦ ((1 - u * w) ^ 2)⁻¹ := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw
      have hw_conj : starRingEnd ℂ w ∈ Metric.ball (0 : ℂ) 1 := by
        simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hw
      rw [reducedBergmanPolar_apply, reducedBergmanKernel_unitDisk hu hw_conj, Complex.conj_conj]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi_ne]
    rw [hev_w.iteratedDeriv_eq, iteratedDeriv_inv_one_sub_mul_sq u k (by simp)]
    simp
  have hev_u : (fun u ↦ iteratedDeriv k
        (fun w ↦ (Real.pi : ℂ) * reducedBergmanPolar (Metric.ball 0 1) (u, w)) 0) =ᶠ[𝓝 0]
      fun u : ℂ ↦ ((k + 1).factorial : ℂ) * u ^ k := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with u hu using hinner u hu
  rw [hev_u.iteratedDeriv_eq, iteratedDeriv_const_mul_field, iteratedDeriv_pow_zero]
  by_cases hjk : j = k
  · subst hjk
    simp
  · simp [hjk]

/-- At the origin `0`, `spanJetMatrix n (Metric.ball 0 1) 0` is diagonal with $k$-th diagonal
entry $(k+1)!\, k!$. -/
theorem spanJetMatrix_unitDisk_zero (n : ℕ) :
    spanJetMatrix n (Metric.ball (0 : ℂ) 1) 0 =
      Matrix.diagonal (fun k : Fin (n + 1) ↦ (((k.1 + 1).factorial * k.1.factorial : ℕ) : ℂ)) := by
  ext j k
  rw [spanJetMatrix_apply, spanJetEntry_unitDisk_zero, Matrix.diagonal_apply]
  by_cases hjk : j = k
  · subst hjk
    simp
  · have hval : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
    simp [hjk, hval]

private lemma factorial_mul_prod_factorial_eq_sq (n : ℕ) :
    (n + 1).factorial * ∏ k ∈ Finset.range (n + 1), ((k + 1).factorial * k.factorial) =
      (∏ k ∈ Finset.Icc 1 (n + 1), k.factorial) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1 + 1)]
    calc (n + 2).factorial *
            ((∏ k ∈ Finset.range (n + 1), ((k + 1).factorial * k.factorial)) *
              ((n + 2).factorial * (n + 1).factorial))
        = ((n + 1).factorial *
            ∏ k ∈ Finset.range (n + 1), ((k + 1).factorial * k.factorial)) *
            (n + 2).factorial ^ 2 := by ring
      _ = (∏ k ∈ Finset.Icc 1 (n + 1), k.factorial) ^ 2 * (n + 2).factorial ^ 2 := by rw [ih]
      _ = ((∏ k ∈ Finset.Icc 1 (n + 1), k.factorial) * (n + 2).factorial) ^ 2 := by ring

private lemma spanHigherCurvature_unitDisk_zero (n : ℕ) :
    spanHigherCurvature n (Metric.ball (0 : ℂ) 1) 0 =
      -(∏ k ∈ Finset.Icc 1 (n + 1), (k.factorial : ℝ)) ^ 2 := by
  have hs0 : spanMetric (Metric.ball (0 : ℂ) 1) 0 = 1 := by
    rw [spanMetric_unitDisk (mem_ball_self zero_lt_one)]
    norm_num
  have hdet : (Matrix.det (spanJetMatrix n (Metric.ball (0 : ℂ) 1) 0)).re =
      ∏ k ∈ Finset.range (n + 1), (((k + 1).factorial * k.factorial : ℕ) : ℝ) := by
    rw [spanJetMatrix_unitDisk_zero, Matrix.det_diagonal,
      Fin.prod_univ_eq_prod_range (fun k ↦ (((k + 1).factorial * k.factorial : ℕ) : ℂ)) (n + 1)]
    norm_cast
  have hfact_real : ((n + 1).factorial : ℝ) *
      (∏ k ∈ Finset.range (n + 1), (((k + 1).factorial * k.factorial : ℕ) : ℝ)) =
      (∏ k ∈ Finset.Icc 1 (n + 1), (k.factorial : ℝ)) ^ 2 := by
    exact_mod_cast factorial_mul_prod_factorial_eq_sq n
  rw [spanHigherCurvature_eq_div, hs0, one_pow, div_one, hdet, neg_mul, hfact_real]

/-- **Exact $n$-th order curvature of any simply connected proper planar domain**: if `D ⊆ ℂ` is
open, simply connected, and proper (`D ≠ Set.univ`), then at every `z ∈ D`,
$\kappa_n(z : s_D) = -\bigl(\prod_{k=1}^{n+1} k!\bigr)^2$. -/
theorem spanHigherCurvature_of_isSimplyConnected {D : Set ℂ} (hDo : IsOpen D)
    (hDs : IsSimplyConnected D) (hD : D ≠ Set.univ) (n : ℕ) {z : ℂ} (hz : z ∈ D) :
    spanHigherCurvature n D z = -(∏ k ∈ Finset.Icc 1 (n + 1), (k.factorial : ℝ)) ^ 2 := by
  obtain ⟨f, hf⟩ := Complex.exists_hasConformalMap_of_isSimplyConnected hDo hDs hD hz
  have hinv := spanHigherCurvature_conformal_invariant n isOpen_ball hDo
    hf.differentiableOn hf.bijOn (mem_ball_self zero_lt_one)
  rw [hf.apply_zero, spanHigherCurvature_unitDisk_zero] at hinv
  exact hinv.symm

/-- Exact $n$-th order curvature of the open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem spanHigherCurvature_unitDisk {n : ℕ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    spanHigherCurvature n (Metric.ball (0 : ℂ) 1) z =
      -(∏ k ∈ Finset.Icc 1 (n + 1), (k.factorial : ℝ)) ^ 2 := by
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
    have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
    exact SimplyConnectedSpace.ofContractible _
  have hne : Metric.ball (0 : ℂ) 1 ≠ Set.univ := by
    intro huniv
    have h2 : (2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := huniv ▸ mem_univ 2
    rw [mem_ball_zero_iff] at h2
    norm_num at h2
  exact spanHigherCurvature_of_isSimplyConnected isOpen_ball hsc hne n hz

/-- Exact $n$-th order curvature of any open Euclidean disk `Metric.ball z₀ r₀` (`0 < r₀`). -/
theorem spanHigherCurvature_ball {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (n : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball z₀ r₀) :
    spanHigherCurvature n (Metric.ball z₀ r₀) z =
      -(∏ k ∈ Finset.Icc 1 (n + 1), (k.factorial : ℝ)) ^ 2 := by
  have hsc : IsSimplyConnected (Metric.ball z₀ r₀) := by
    have : ContractibleSpace (Metric.ball z₀ r₀) :=
      (convex_ball z₀ r₀).contractibleSpace ⟨z₀, mem_ball_self hr₀⟩
    exact SimplyConnectedSpace.ofContractible _
  have hne : Metric.ball z₀ r₀ ≠ Set.univ := by
    intro huniv
    have hpt : z₀ + ((r₀ + 1 : ℝ) : ℂ) ∈ Metric.ball z₀ r₀ := huniv ▸ mem_univ _
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)] at hpt
    linarith
  exact spanHigherCurvature_of_isSimplyConnected isOpen_ball hsc hne n hz

/-- Exact $n$-th order curvature of the upper half-plane `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem spanHigherCurvature_upperHalfPlane {n : ℕ} {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    spanHigherCurvature n UpperHalfPlane.upperHalfPlaneSet z =
      -(∏ k ∈ Finset.Icc 1 (n + 1), (k.factorial : ℝ)) ^ 2 := by
  have hopen : IsOpen UpperHalfPlane.upperHalfPlaneSet :=
    isOpen_lt continuous_const Complex.continuous_im
  have hconv : Convex ℝ UpperHalfPlane.upperHalfPlaneSet := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    change 0 < (a • z₁ + b • z₂).im
    have hz₁' : 0 < z₁.im := hz₁
    have hz₂' : 0 < z₂.im := hz₂
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      simpa using hz₂'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hz₁') (mul_nonneg hb hz₂'.le)
  have hsc : IsSimplyConnected UpperHalfPlane.upperHalfPlaneSet := by
    have hI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < Complex.I.im; simp
    have : ContractibleSpace UpperHalfPlane.upperHalfPlaneSet :=
      hconv.contractibleSpace ⟨Complex.I, hI⟩
    exact SimplyConnectedSpace.ofContractible _
  have hne : UpperHalfPlane.upperHalfPlaneSet ≠ Set.univ := by
    intro huniv
    have h0 : (0 : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := huniv ▸ mem_univ 0
    change 0 < (0 : ℂ).im at h0
    simp at h0
  exact spanHigherCurvature_of_isSimplyConnected hopen hsc hne n hz

/-- Exact $n$-th order curvature of the limiting open half-space `openHalfSpace ω` (`ω ≠ 0`). -/
theorem spanHigherCurvature_openHalfSpace {ω : ℂ} (hω : ω ≠ 0) (n : ℕ) {z : ℂ}
    (hz : z ∈ openHalfSpace ω) :
    spanHigherCurvature n (openHalfSpace ω) z =
      -(∏ k ∈ Finset.Icc 1 (n + 1), (k.factorial : ℝ)) ^ 2 :=
  spanHigherCurvature_of_isSimplyConnected (isOpen_openHalfSpace ω)
    (isSimplyConnected_openHalfSpace ω) (openHalfSpace_ne_univ hω) n hz

/-- Gaussian curvature $\kappa(z : s_D) = -4$ on any simply connected proper open domain `D ⊊ ℂ`. -/
theorem spanGaussianCurvature_of_isSimplyConnected {D : Set ℂ} (hDo : IsOpen D)
    (hDs : IsSimplyConnected D) (hD : D ≠ Set.univ) {z : ℂ} (hz : z ∈ D) :
    spanGaussianCurvature D z = -4 := by
  rw [spanGaussianCurvature_def, spanHigherCurvature_of_isSimplyConnected hDo hDs hD 1 hz,
    ← spanCurvatureLimitConst_def, spanCurvatureLimitConst_one]

/-- Gaussian curvature $\kappa(z : s_{\mathbb{D}}) = -4$ on the open unit disk. -/
theorem spanGaussianCurvature_unitDisk {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    spanGaussianCurvature (Metric.ball (0 : ℂ) 1) z = -4 := by
  rw [spanGaussianCurvature_def, spanHigherCurvature_unitDisk hz,
    ← spanCurvatureLimitConst_def, spanCurvatureLimitConst_one]

/-- Gaussian curvature $\kappa(z : s_{\mathbb{H}}) = -4$ on the upper half-plane. -/
theorem spanGaussianCurvature_upperHalfPlane {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    spanGaussianCurvature UpperHalfPlane.upperHalfPlaneSet z = -4 := by
  rw [spanGaussianCurvature_def, spanHigherCurvature_upperHalfPlane hz,
    ← spanCurvatureLimitConst_def, spanCurvatureLimitConst_one]

/-- Gaussian curvature $\kappa(z : s_{\mathcal{H}_\omega}) = -4$ on `openHalfSpace ω` (`ω ≠ 0`). -/
theorem spanGaussianCurvature_openHalfSpace {ω : ℂ} (hω : ω ≠ 0) {z : ℂ}
    (hz : z ∈ openHalfSpace ω) :
    spanGaussianCurvature (openHalfSpace ω) z = -4 := by
  rw [spanGaussianCurvature_def, spanHigherCurvature_openHalfSpace hω 1 hz,
    ← spanCurvatureLimitConst_def, spanCurvatureLimitConst_one]

/-- Continuity of `spanHigherCurvature` under pointwise convergence of Wirtinger jet entries at a
point where the limiting span metric is strictly positive. -/
theorem tendsto_spanHigherCurvature_of_tendsto_spanJetEntry {ι : Type*} {l : Filter ι}
    {S : ι → Set ℂ} {D : Set ℂ} {z : ℂ} (n : ℕ) (hs : 0 < spanMetric D z)
    (hjet : ∀ j ≤ n, ∀ k ≤ n,
      Tendsto (fun i ↦ spanJetEntry (S i) j k z) l (𝓝 (spanJetEntry D j k z))) :
    Tendsto (fun i ↦ spanHigherCurvature n (S i) z) l (𝓝 (spanHigherCurvature n D z)) := by
  have hs_tend : Tendsto (fun i ↦ spanMetric (S i) z) l (𝓝 (spanMetric D z)) := by
    have h00 := Complex.continuous_re.continuousAt.tendsto.comp
      (hjet 0 (Nat.zero_le n) 0 (Nat.zero_le n))
    simpa only [Function.comp_def, spanJetEntry_zero_zero, Complex.ofReal_re] using h00
  have hmat_tend : Tendsto (fun i ↦ spanJetMatrix n (S i) z) l (𝓝 (spanJetMatrix n D z)) :=
    tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun k ↦
      hjet j.1 (Nat.lt_succ_iff.mp j.2) k.1 (Nat.lt_succ_iff.mp k.2)
  have hdet_tend : Tendsto (fun i ↦ (Matrix.det (spanJetMatrix n (S i) z)).re) l
      (𝓝 (Matrix.det (spanJetMatrix n D z)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (continuous_id.matrix_det.continuousAt.tendsto.comp hmat_tend)
  simp_rw [spanHigherCurvature_eq_div]
  exact (tendsto_const_nhds.mul hdet_tend).div (hs_tend.pow _) (pow_ne_zero _ hs.ne')

end Papers.arxiv_2011_15022
