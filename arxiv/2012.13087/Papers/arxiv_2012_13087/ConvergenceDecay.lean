module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sarowar Morshed, Sabbir Ahmad, Md
   Noor-E-Alam, "Stochastic Steepest Descent Methods for Linear Systems: Greedy Sampling &
   Momentum", arXiv:2012.13087 (v1), https://arxiv.org/abs/2012.13087. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13087.Convergence
public import Papers.arxiv_2012_13087.Defs
public import Papers.arxiv_2012_13087.SpectralBounds
public import Papers.arxiv_2012_13087.Trajectory

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Analysis.Matrix.CovariancePseudoInverse
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Expected Squared Error Decay, Cesàro Sublinear Rates, and `G = B` Specialization for SSD

Formalizes Theorem 11 (`th:jm4`) and Remark 12 (`rem:ssd`) for Stochastic Steepest Descent (`SSD`)
from Morshed–Ahmad–Noor-E-Alam (`arXiv:2012.13087v1`), plus counterexamples for Theorem 11 errata:

1. **PSD `L^2` contraction (`th:jm4`, part 1)**: `SketchProblem.ssd_l2_one_step_psd`,
   `SketchProblem.ssd_l2_one_step_psd_rate`, `SketchProblem.ssd_l2_succ_le_psd`,
   `SketchProblem.ssd_l2_contraction_psd`, `SketchProblem.ssd_sum_expectedObj_le`,
   `SketchProblem.ssd_sum_expectedObj_succ_le`.
2. **Positive-definite sharp `L^2` contraction (`th:jm4`, part 2 & counterexample)**:
   `th_jm4_posDef_counterexample`, `SketchProblem.ssd_l2_one_step_posDef_sharp`,
   `SketchProblem.ssd_l2_succ_le_posDef_sharp`, `SketchProblem.ssd_l2_contraction_posDef_sharp`.
3. **Cesàro iterate `O(1/k)` convergence (`th:jm4`, part 3 & counterexample)**:
   `SketchProblem.ssd_cesaroAvg0_l2_le`, `SketchProblem.ssd_cesaroAvg1_l2_le`,
   `th_jm4_unnormalized_sum_counterexample`.
4. **Special case `G = B` (`rem:ssd`)**: `SketchProblem.globalMu2_eq_one_of_G_eq_B`,
   `SketchProblem.globalMu2_eq_one_of_G_eq_B_of_exactness`,
   `SketchProblem.ssd_l2_contraction_of_G_eq_B`.

## Source correspondence

- `sample.tex`:
  - Section 5, Theorem 11 (`th:jm4`) lines 611–622 & proof lines 1142–1184: `ssd_l2_*`,
    `ssd_sum_expectedObj_*`, `ssd_cesaroAvg*_l2_le`, `th_jm4_*_counterexample`
  - Section 5, Remark 12 (`rem:ssd`) lines 626–634:
    `globalMu2_eq_one_of_G_eq_B*`, `ssd_l2_contraction_of_G_eq_B`

## Formalization Notes

- Theorem 11 (`th:jm4`) claims factor `1 - (2ω - ω^2) E[4 σ_i / (1 + σ_i)^2]` when `T_i ≻ 0`
  (proof line 1171 also writes `4(2ω - ω^2) E[...]`), applying Lemma 21 to non-collinear
  `T_i^{1/2} r` and `T_i r`; on `T₀ = diag(1, 4)` at `x₀ = ![2, 1]`, `9 / 5 < 585 / 289`
  (`th_jm4_posDef_counterexample`). The sharp factor is `1 - (2ω - ω^2) E[σ_i/(1+σ_i-√σ_i)^2]`.
- Theorem 11 writes `\tilde{x}_k = ∑_{l=0}^{k-1} x_l` without `1 / k` normalization (unlike proof
  line 1180); `th_jm4_unnormalized_sum_counterexample` gives `1 > 1 / 2` at `k = 2`.
-/

public section

namespace Papers.arxiv_2012_13087

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder

section PrivateHelpers

private theorem sketchGradG_eq_invHalf_T {m n p q : ℕ} (P : SketchProblem m n p q) (i : Fin q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    P.sketchGradG i x = matrixInvHalf P.G *ᵥ (P.sketchT i *ᵥ P.errTransform x xStar) := by
  rw [P.sketchGradG_eq_Ginv_Z_mulVec i hxStar x, ← P.matrixHalf_mul_sketchT_mul_matrixHalf i,
    SketchProblem.errTransform_def, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
    ← matrixInvHalf_mul_self P.G_posDef]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (matrixInvHalf P.G) (matrixHalf P.G),
    matrixInvHalf_mul_matrixHalf P.G_posDef, Matrix.one_mul, ← mulVec_mulVec]

private theorem matNormSq_G_sketchGradG_eq {m n p q : ℕ} (P : SketchProblem m n p q) (i : Fin q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    matNormSq P.G (P.sketchGradG i x) =
      P.errTransform x xStar ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ P.errTransform x xStar) := by
  have hmid : matrixInvHalf P.G * P.G * matrixInvHalf P.G = 1 := by
    nth_rw 2 [← matrixHalf_mul_self P.G_posDef.posSemidef]
    rw [← Matrix.mul_assoc (matrixInvHalf P.G) (matrixHalf P.G),
      matrixInvHalf_mul_matrixHalf P.G_posDef, Matrix.one_mul,
      matrixHalf_mul_matrixInvHalf P.G_posDef]
  rw [sketchGradG_eq_invHalf_T P i hxStar x, matNormSq_def,
    matInner_congr_mul (isSymm_matrixInvHalf P.G_posDef), hmid,
    matInner_congr_mul (P.isSymm_sketchT i), Matrix.mul_one, sq]

private theorem matNormSq_Z_sketchGradG_eq {m n p q : ℕ} (P : SketchProblem m n p q) (i : Fin q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    matNormSq (P.sketchZ i) (P.sketchGradG i x) =
      P.errTransform x xStar ⬝ᵥ ((P.sketchT i ^ 3) *ᵥ P.errTransform x xStar) := by
  rw [sketchGradG_eq_invHalf_T P i hxStar x, matNormSq_def,
    matInner_congr_mul (isSymm_matrixInvHalf P.G_posDef), ← SketchProblem.sketchT_def P i,
    matInner_congr_mul (P.isSymm_sketchT i), pow_succ, pow_succ, pow_one]

private theorem matInner_sub_sol_sketchGradG {m n p q : ℕ} (P : SketchProblem m n p q) (i : Fin q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    matInner P.G (x - xStar) (P.sketchGradG i x) = 2 * P.sketchObj i x := by
  have hGdet : IsUnit P.G.det := (Matrix.isUnit_iff_isUnit_det _).mp P.G_posDef.isUnit
  rw [matInner_def, SketchProblem.sketchGradG_def, mulVec_mulVec,
    Matrix.mul_nonsing_inv P.G hGdet, one_mulVec, P.sketchGrad_eq_Z_mulVec i hxStar x,
    P.sketchObj_eq_normSq_Z i hxStar x, matNormSq_def]; ring

private theorem ssdStepsize_sq_mul_normSq_gradG_le {m n p q : ℕ} (P : SketchProblem m n p q)
    (i : Fin q) {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    (P.ssdStepsize i x) ^ 2 * matNormSq P.G (P.sketchGradG i x) ≤
      2 * P.ssdStepsize i x * P.sketchObj i x := by
  by_cases hx0 : P.sketchObj i x = 0
  · simp [hx0, (P.sketchObj_eq_zero_iff_sketchGradG_eq_zero i x).mp hx0]
  · set r := P.errTransform x xStar; set Ti := P.sketchT i
    have hden_ne : matNormSq (P.sketchZ i) (P.sketchGradG i x) ≠ 0 :=
      mt (P.matNormSq_sketchZ_sketchGradG_eq_zero_iff_sketchObj_eq_zero i x).mp hx0
    have hden_pos : 0 < r ⬝ᵥ ((Ti ^ 3) *ᵥ r) := by
      rw [← matNormSq_Z_sketchGradG_eq P i hxStar x]
      exact lt_of_le_of_ne (matNormSq_nonneg_of_posSemidef (P.posSemidef_sketchZ i) _) hden_ne.symm
    have hM2_nn : 0 ≤ r ⬝ᵥ ((Ti ^ 2) *ᵥ r) := matNormSq_G_sketchGradG_eq P i hxStar x ▸
      matNormSq_nonneg_of_posSemidef P.G_posDef.posSemidef _
    have hα : P.ssdStepsize i x = (r ⬝ᵥ ((Ti ^ 2) *ᵥ r)) / (r ⬝ᵥ ((Ti ^ 3) *ᵥ r)) := by
      have h := P.ssdStepsize_eq_ratio_T i hxStar x; dsimp only at h
      rw [h, ite_eq_right hden_pos.ne']
    rw [show 2 * P.ssdStepsize i x * P.sketchObj i x = P.ssdStepsize i x * (2 * P.sketchObj i x)
        by ring, hα, matNormSq_G_sketchGradG_eq P i hxStar x,
      show 2 * P.sketchObj i x = r ⬝ᵥ (Ti *ᵥ r) by
        rw [P.sketchObj_eq_normSq_T i hxStar x, matNormSq_def]; ring,
      div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_div_iff₀ (pow_pos hden_pos 2) hden_pos]
    nlinarith [mul_le_mul_of_nonneg_right (moment_ratio_psd P i r).1 hM2_nn]

private theorem ssdStep_normSq_le_sub_stepsize {m n p q : ℕ} (P : SketchProblem m n p q)
    (i : Fin q) {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (ω : ℝ) (x : Fin n → ℝ) :
    matNormSq P.G (P.ssdStep ω i x - xStar) ≤
      matNormSq P.G (x - xStar) - 2 * (2 * ω - ω ^ 2) * (P.ssdStepsize i x * P.sketchObj i x) := by
  rw [show P.ssdStep ω i x - xStar = (x - xStar) - (ω * P.ssdStepsize i x) • P.sketchGradG i x
      by rw [SketchProblem.ssdStep_def]; abel,
    matNormSq_sub P.G_posDef.isHermitian.isSymm, matNormSq_smul, matInner_def, Matrix.mulVec_smul,
    dotProduct_smul, smul_eq_mul, ← matInner_def, matInner_sub_sol_sketchGradG P i hxStar x]
  have hq := mul_le_mul_of_nonneg_left (ssdStepsize_sq_mul_normSq_gradG_le P i hxStar x)
    (sq_nonneg ω)
  linarith

private theorem ssdStep_normSq_le_sketchObj {m n p q : ℕ} (P : SketchProblem m n p q) (i : Fin q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2)
    (x : Fin n → ℝ) :
    matNormSq P.G (P.ssdStep ω i x - xStar) ≤
      matNormSq P.G (x - xStar) - (2 * ω * (2 - ω) / P.globalMu2) * P.sketchObj i x := by
  have hbase := ssdStep_normSq_le_sub_stepsize P i hxStar ω x
  have hlo_step : P.sketchObj i x / P.globalMu2 ≤ P.ssdStepsize i x * P.sketchObj i x := by
    by_cases hx0 : P.sketchObj i x = 0
    · simp [hx0]
    · have hden_ne : matNormSq (P.sketchZ i) (P.sketchGradG i x) ≠ 0 :=
        mt (P.matNormSq_sketchZ_sketchGradG_eq_zero_iff_sketchObj_eq_zero i x).mp hx0
      have hden_pos : 0 < P.errTransform x xStar ⬝ᵥ
          ((P.sketchT i ^ 3) *ᵥ P.errTransform x xStar) := by
        rw [← matNormSq_Z_sketchGradG_eq P i hxStar x]
        exact lt_of_le_of_ne (matNormSq_nonneg_of_posSemidef (P.posSemidef_sketchZ i) _)
          hden_ne.symm
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right ((ssdStepsize_bounds P i hxStar x hden_pos).2.2.1.trans
        (ssdStepsize_bounds P i hxStar x hden_pos).1) (P.sketchObj_nonneg i x)
  have hlo := mul_le_mul_of_nonneg_left hlo_step (show 0 ≤ 2 * (2 * ω - ω ^ 2) by nlinarith)
  have hrw : 2 * (2 * ω - ω ^ 2) * (P.sketchObj i x / P.globalMu2) =
      (2 * ω * (2 - ω) / P.globalMu2) * P.sketchObj i x := by ring
  linarith

private theorem measurable_matNormSq_sub_const {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (xStar : Fin n → ℝ) : Measurable fun x : Fin n → ℝ ↦ matNormSq G (x - xStar) :=
  (show Continuous fun x : Fin n → ℝ ↦ matNormSq G (x - xStar) by
    simp only [matNormSq_def, dotProduct, mulVec]; fun_prop).measurable

private theorem two_mul_expectedObj_le_globalMu2 {m n p q : ℕ} (P : SketchProblem m n p q)
    (w : Fin q → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin q, w i = 1)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    2 * P.expectedObj w x ≤ P.globalMu2 * matNormSq P.G (x - xStar) := by
  set r := P.errTransform x xStar
  have hr_nn : 0 ≤ r ⬝ᵥ r := by simpa only [star_trivial] using dotProduct_self_star_nonneg r
  calc 2 * P.expectedObj w x
      = ∑ i : Fin q, w i * (r ⬝ᵥ (P.sketchT i *ᵥ r)) := by
        rw [SketchProblem.expectedObj_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [P.sketchObj_eq_normSq_T i hxStar x, matNormSq_def]; ring
    _ ≤ ∑ i : Fin q, w i * (P.globalMu2 * (r ⬝ᵥ r)) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left ((SketchProblem.mu2Of_def P i ▸
          dotProduct_le_maxEigenvalueReal_mul (P.posSemidef_sketchT i).isHermitian r).trans
            (mul_le_mul_of_nonneg_right (P.mu2Of_le_globalMu2 i) hr_nn)) (hw_nn i)
    _ = P.globalMu2 * matNormSq P.G (x - xStar) := by
        rw [← Finset.sum_mul, hw_sum, one_mul,
          ← matNormSq_matrixHalf_eq P.G_posDef.posSemidef (x - xStar)]; rfl

private lemma eigenbasis_rayleigh {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.IsHermitian) (k : n) :
    let v := (hM.eigenvectorBasis k).ofLp
    v ⬝ᵥ v = 1 ∧ v ⬝ᵥ (M *ᵥ v) = hM.eigenvalues k := by
  have hv : (hM.eigenvectorBasis k).ofLp ⬝ᵥ (hM.eigenvectorBasis k).ofLp = 1 := by
    have hsq1 : ‖hM.eigenvectorBasis k‖ ^ 2 = 1 := by
      rw [hM.eigenvectorBasis.orthonormal.norm_eq_one k, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at hsq1; simpa [dotProduct, sq] using hsq1
  exact ⟨hv, by rw [hM.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, hv, mul_one]⟩

private lemma maxEigenvalueReal_le_of_dot_le {n : Type*} [Fintype n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {c : ℝ}
    (hquad : ∀ v : n → ℝ, v ⬝ᵥ (M *ᵥ v) ≤ c * (v ⬝ᵥ v)) : maxEigenvalueReal M ≤ c := by
  classical
  rw [maxEigenvalueReal_def, dite_eq_left hM, dite_eq_left ‹Nonempty n›]; dsimp only
  rcases hM.isGreatest_range_eigenvalues_maxEigenvalue.1 with ⟨k, hk⟩; rw [← hk]
  have ⟨hv, hq⟩ := eigenbasis_rayleigh hM k
  simpa only [hq, hv, mul_one] using hquad (hM.eigenvectorBasis k).ofLp

private lemma le_minEigenvalueReal_of_dot_le {n : Type*} [Fintype n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {c : ℝ}
    (hquad : ∀ v : n → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)) : c ≤ minEigenvalueReal M := by
  classical
  rw [minEigenvalueReal_def, dite_eq_left hM, dite_eq_left ‹Nonempty n›]; dsimp only
  rcases hM.isLeast_range_eigenvalues_minEigenvalue.1 with ⟨k, hk⟩; rw [← hk]
  have ⟨hv, hq⟩ := eigenbasis_rayleigh hM k
  simpa only [hq, hv, mul_one] using hquad (hM.eigenvectorBasis k).ofLp

private theorem idempotent_posSemidef_eigs {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hpsd : D.PosSemidef) (hsq : D * D = D) (hne : D ≠ 0) :
    minPosEigenvalue D = 1 ∧ maxEigenvalueReal D = 1 := by
  classical
  have hH := hpsd.isHermitian
  have hmin1 : minPosEigenvalue D = 1 := by
    rcases (isLeast_minPosEigenvalue hpsd hne).1 with ⟨⟨k, hk⟩, hpos⟩
    have ⟨hvv, _⟩ := eigenbasis_rayleigh hH k; have hDv := hH.mulVec_eigenvectorBasis k
    have hDDv : (D * D) *ᵥ (hH.eigenvectorBasis k).ofLp =
        (hH.eigenvalues k ^ 2) • (hH.eigenvectorBasis k).ofLp := by
      rw [← mulVec_mulVec, hDv, Matrix.mulVec_smul, hDv, smul_smul, sq]
    rw [hsq, hDv] at hDDv
    have hdot := congrArg (· ⬝ᵥ (hH.eigenvectorBasis k).ofLp) hDDv
    simp only [smul_dotProduct, smul_eq_mul, hvv, mul_one] at hdot
    rcases mul_eq_zero.mp (show hH.eigenvalues k * (hH.eigenvalues k - 1) = 0 by linarith) with
      h0 | h1 <;> linarith
  refine ⟨hmin1, ?_⟩
  have : Nonempty (Fin n) := by_contra fun hE ↦
    hne (Matrix.ext fun i _ ↦ ((not_nonempty_iff.mp hE).false i).elim)
  refine le_antisymm (maxEigenvalueReal_le_of_dot_le hH fun v ↦ ?_)
    (hmin1 ▸ minPosEigenvalue_le_maxEigenvalueReal hpsd)
  have hDD : (D *ᵥ v) ⬝ᵥ (D *ᵥ v) = v ⬝ᵥ (D *ᵥ v) := by
    simpa only [Matrix.mul_one, one_mulVec, hsq] using
      matInner_congr_mul (M := (1 : Matrix (Fin n) (Fin n) ℝ)) hH.isSymm v v
  have hnn : 0 ≤ (v - D *ᵥ v) ⬝ᵥ (v - D *ᵥ v) := by
    simpa only [star_trivial] using dotProduct_self_star_nonneg (v - D *ᵥ v)
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm (D *ᵥ v) v, hDD] at hnn; linarith

end PrivateHelpers

section ConvergenceDecayTheorems

namespace SketchProblem

variable {m n p q : ℕ} (P : SketchProblem m n p q)

/-- **One-step `G`-norm expected decrease (`th:jm4`, PSD case)**:
`E_{i ~ rule x}[‖ssdStep ω i x - x*‖_G^2] ≤ ‖x - x*‖_G^2 - (2(2ω - ω^2) / μ_2) f(x)`. -/
theorem ssd_l2_one_step_psd {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2)
    (rule : (Fin n → ℝ) → PMF (Fin q)) {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b)
    (x : Fin n → ℝ) :
    ∑ i : Fin q, (rule x i).toReal * matNormSq P.G (P.ssdStep ω i x - xStar) ≤
      matNormSq P.G (x - xStar) -
        (2 * (2 * ω - ω ^ 2) / P.globalMu2) * P.expectedObj (fun i ↦ (rule x i).toReal) x := by
  calc ∑ i : Fin q, (rule x i).toReal * matNormSq P.G (P.ssdStep ω i x - xStar)
      ≤ ∑ i : Fin q, (rule x i).toReal * (matNormSq P.G (x - xStar) -
          (2 * ω * (2 - ω) / P.globalMu2) * P.sketchObj i x) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (ssdStep_normSq_le_sketchObj P i hxStar hω0 hω2 x) ENNReal.toReal_nonneg
    _ = matNormSq P.G (x - xStar) -
          (2 * (2 * ω - ω ^ 2) / P.globalMu2) * P.expectedObj (fun i ↦ (rule x i).toReal) x := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          PMF.sum_toReal_eq_one (rule x), one_mul, expectedObj_def, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **One-step `G`-norm contraction factor (`th:jm4`, PSD case with `λ_1^+`)**:
When `lam1 * ‖x - x*‖_G^2 ≤ 2 f(x)` and `0 < μ_2`,
`E_{i ~ rule x}[‖ssdStep ω i x - x*‖_G^2] ≤ (1 - (2ω - ω^2) lam1 / μ_2) ‖x - x*‖_G^2`. -/
theorem ssd_l2_one_step_psd_rate {ω lam1 : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2)
    (hμ2 : 0 < P.globalMu2) (rule : (Fin n → ℝ) → PMF (Fin q))
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ)
    (hspec : lam1 * matNormSq P.G (x - xStar) ≤ 2 * P.expectedObj (fun i ↦ (rule x i).toReal) x) :
    ∑ i : Fin q, (rule x i).toReal * matNormSq P.G (P.ssdStep ω i x - xStar) ≤
      (1 - (2 * ω - ω ^ 2) * lam1 / P.globalMu2) * matNormSq P.G (x - xStar) := by
  have h1 := P.ssd_l2_one_step_psd hω0 hω2 rule hxStar x
  have h2 := mul_le_mul_of_nonneg_left hspec
    (div_nonneg (show 0 ≤ 2 * ω - ω ^ 2 by nlinarith) hμ2.le)
  linarith [show (2 * ω - ω ^ 2) / P.globalMu2 * (2 * P.expectedObj (fun i ↦ (rule x i).toReal) x) -
      (2 * ω - ω ^ 2) / P.globalMu2 * (lam1 * matNormSq P.G (x - xStar)) =
      (2 * (2 * ω - ω ^ 2) / P.globalMu2) * P.expectedObj (fun i ↦ (rule x i).toReal) x -
      ((2 * ω - ω ^ 2) * lam1 / P.globalMu2) * matNormSq P.G (x - xStar) by ring]

/-- **One-step trajectory `G`-norm contraction (`th:jm4`, PSD case)**:
`E[‖x_{k+1} - x*‖_G^2] ≤ (1 - (2ω - ω^2) lam1 / μ_2) E[‖x_k - x*‖_G^2]`. -/
theorem ssd_l2_succ_le_psd {ω lam1 : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (hμ2 : 0 < P.globalMu2)
    (x₀ : Fin n → ℝ) (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable fun x ↦ (rule x).toMeasure)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b)
    {Inv : (Fin n → ℝ) → Prop} (hInv₀ : Inv x₀)
    (hInv_step : ∀ (x : Fin n → ℝ) (i : Fin q), Inv x → Inv (P.ssdStep ω i x))
    (hspec : ∀ x : Fin n → ℝ, Inv x →
      lam1 * matNormSq P.G (x - xStar) ≤ 2 * P.expectedObj (fun i ↦ (rule x i).toReal) x)
    (k : ℕ) :
    let μ := P.ssdTrajLaw ω x₀ rule hrule
    ∫ x, matNormSq P.G (x (k + 1) - xStar) ∂μ ≤
      (1 - (2 * ω - ω ^ 2) * lam1 / P.globalMu2) * ∫ x, matNormSq P.G (x k - xStar) ∂μ := by
  dsimp only; rw [P.integral_eval_succ_ssdTrajLaw ω x₀ rule hrule k
    (measurable_matNormSq_sub_const P.G xStar), ← integral_const_mul]
  exact integral_mono_ae (P.integrable_eval_ssdTrajLaw ω x₀ rule hrule k
      (fun y ↦ ∑ i : Fin q, (rule y i).toReal * matNormSq P.G (P.ssdStep ω i y - xStar)))
    ((P.integrable_eval_ssdTrajLaw ω x₀ rule hrule k
      (fun y ↦ matNormSq P.G (y - xStar))).const_mul _)
    ((P.ae_invariant_ssdTrajLaw ω x₀ rule hrule hInv₀ hInv_step k).mono
      fun x hx ↦ P.ssd_l2_one_step_psd_rate hω0 hω2 hμ2 rule hxStar (x k) (hspec (x k) hx))

/-- **`k`-step `G`-norm contraction (`th:jm4`, PSD case)**:
`E[‖x_k - x*‖_G^2] ≤ (1 - (2ω - ω^2) lam1 / μ_2)^k * ‖x₀ - x*‖_G^2`. -/
theorem ssd_l2_contraction_psd {ω lam1 : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2)
    (hlam1_nn : 0 ≤ lam1) (hμ2 : 0 < P.globalMu2)
    (x₀ : Fin n → ℝ) (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable fun x ↦ (rule x).toMeasure)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b)
    {Inv : (Fin n → ℝ) → Prop} (hInv₀ : Inv x₀)
    (hInv_step : ∀ (x : Fin n → ℝ) (i : Fin q), Inv x → Inv (P.ssdStep ω i x))
    (hspec : ∀ x : Fin n → ℝ, Inv x →
      lam1 * matNormSq P.G (x - xStar) ≤ 2 * P.expectedObj (fun i ↦ (rule x i).toReal) x)
    (k : ℕ) :
    ∫ x, matNormSq P.G (x k - xStar) ∂(P.ssdTrajLaw ω x₀ rule hrule) ≤
      (1 - (2 * ω - ω ^ 2) * lam1 / P.globalMu2) ^ k * matNormSq P.G (x₀ - xStar) := by
  by_cases hxeq : x₀ = xStar
  · subst hxeq
    have hstep0 : ∀ (x : Fin n → ℝ) (i : Fin q), x = x₀ → P.ssdStep ω i x = x₀ := fun x i hx ↦ by
      simp [hx, ssdStep_def, (P.sketchObj_eq_zero_iff_sketchGradG_eq_zero i x₀).mp
        (by rw [P.sketchObj_def, hxStar, sub_self, matNormSq_zero_vec, mul_zero])]
    have hae := P.ae_invariant_ssdTrajLaw ω x₀ rule hrule (Inv := fun y ↦ y = x₀) rfl hstep0 k
    rw [integral_congr_ae (hae.mono fun x hx ↦ by rw [hx, sub_self, matNormSq_zero_vec]),
      integral_zero, sub_self, matNormSq_zero_vec, mul_zero]
  · have hpos0 := matNormSq_pos_of_posDef P.G_posDef (sub_ne_zero.mpr hxeq)
    have hupper0 := two_mul_expectedObj_le_globalMu2 P (fun i ↦ (rule x₀ i).toReal)
      (fun _ ↦ ENNReal.toReal_nonneg) (PMF.sum_toReal_eq_one (rule x₀)) hxStar x₀
    have hlam1_le : lam1 ≤ P.globalMu2 := by nlinarith [hspec x₀ hInv₀]
    have hρ_nn : 0 ≤ 1 - (2 * ω - ω ^ 2) * lam1 / P.globalMu2 := by
      rw [sub_nonneg, div_le_one hμ2]
      exact (mul_le_mul (by nlinarith [sq_nonneg (1 - ω)]) hlam1_le hlam1_nn zero_le_one).trans_eq
        (one_mul _)
    exact P.integral_le_pow_mul_ssdTrajLaw ω x₀ rule hrule hInv₀ hInv_step
      (fun x ↦ matNormSq P.G (x - xStar)) (measurable_matNormSq_sub_const P.G xStar)
      (fun x ↦ matNormSq_nonneg_of_posSemidef P.G_posDef.posSemidef (x - xStar)) _ hρ_nn
      (fun x hx ↦ P.ssd_l2_one_step_psd_rate hω0 hω2 hμ2 rule hxStar x (hspec x hx)) k

/-- **Telescoping expected-objective sum (`l = 0 .. k - 1`)**:
`(2(2ω - ω^2) / μ_2) * ∑_{l=0}^{k-1} E[f(x_l)] ≤ ‖x₀ - x*‖_G^2`. -/
theorem ssd_sum_expectedObj_le {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (hμ2 : 0 < P.globalMu2)
    (x₀ : Fin n → ℝ) (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable fun x ↦ (rule x).toMeasure)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (k : ℕ) :
    (2 * (2 * ω - ω ^ 2) / P.globalMu2) * ∑ l ∈ Finset.range k,
        ∫ x, P.expectedObj (fun i ↦ (rule (x l) i).toReal) (x l)
          ∂(P.ssdTrajLaw ω x₀ rule hrule) ≤ matNormSq P.G (x₀ - xStar) := by
  set μ := P.ssdTrajLaw ω x₀ rule hrule; set c := 2 * (2 * ω - ω ^ 2) / P.globalMu2
  have hstep : ∀ l : ℕ, c * ∫ x, P.expectedObj (fun i ↦ (rule (x l) i).toReal) (x l) ∂μ ≤
      (∫ x, matNormSq P.G (x l - xStar) ∂μ) - (∫ x, matNormSq P.G (x (l + 1) - xStar) ∂μ) :=
    fun l ↦ by
      have hiG := P.integrable_eval_ssdTrajLaw ω x₀ rule hrule l (fun y ↦ matNormSq P.G (y - xStar))
      have hiF := P.integrable_eval_ssdTrajLaw ω x₀ rule hrule l
        (fun y ↦ P.expectedObj (fun i ↦ (rule y i).toReal) y)
      have hmono := integral_mono (P.integrable_eval_ssdTrajLaw ω x₀ rule hrule l
          (fun y ↦ ∑ i : Fin q, (rule y i).toReal * matNormSq P.G (P.ssdStep ω i y - xStar)))
        (hiG.sub (hiF.const_mul c)) fun x ↦ P.ssd_l2_one_step_psd hω0 hω2 rule hxStar (x l)
      simp only [Pi.sub_apply] at hmono
      rw [← P.integral_eval_succ_ssdTrajLaw ω x₀ rule hrule l
        (measurable_matNormSq_sub_const P.G xStar), integral_sub hiG (hiF.const_mul c),
        integral_const_mul] at hmono
      linarith
  have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.range k) ↦ hstep l
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun l ↦ ∫ x, matNormSq P.G (x l - xStar) ∂μ) k,
    P.integral_zero_ssdTrajLaw ω x₀ rule hrule (fun y ↦ matNormSq P.G (y - xStar))] at hsum
  have _ := hμ2; have hnn : 0 ≤ ∫ x, matNormSq P.G (x k - xStar) ∂μ :=
    integral_nonneg fun x ↦ matNormSq_nonneg_of_posSemidef P.G_posDef.posSemidef (x k - xStar)
  linarith

/-- **Shifted telescoping expected-objective sum (`l = 1 .. k`)**:
`(2(2ω - ω^2) / μ_2) * ∑_{l=0}^{k-1} E[f(x_{l+1})] ≤ ‖x₀ - x*‖_G^2`. -/
theorem ssd_sum_expectedObj_succ_le {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (hμ2 : 0 < P.globalMu2)
    (x₀ : Fin n → ℝ) (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable fun x ↦ (rule x).toMeasure)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (k : ℕ) :
    (2 * (2 * ω - ω ^ 2) / P.globalMu2) * ∑ l ∈ Finset.range k,
        ∫ x, P.expectedObj (fun i ↦ (rule (x (l + 1)) i).toReal) (x (l + 1))
          ∂(P.ssdTrajLaw ω x₀ rule hrule) ≤ matNormSq P.G (x₀ - xStar) := by
  have h1 := P.ssd_sum_expectedObj_le hω0 hω2 hμ2 x₀ rule hrule hxStar (k + 1)
  have h0_nn : 0 ≤ (2 * (2 * ω - ω ^ 2) / P.globalMu2) *
      ∫ x, P.expectedObj (fun i ↦ (rule (x 0) i).toReal) (x 0)
        ∂(P.ssdTrajLaw ω x₀ rule hrule) :=
    mul_nonneg (div_nonneg (by nlinarith) hμ2.le) (integral_nonneg fun x ↦ by
      rw [SketchProblem.expectedObj_def]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (P.sketchObj_nonneg i _))
  rw [Finset.sum_range_succ', mul_add] at h1; linarith

end SketchProblem

private lemma diag_one_four_eigs :
    maxEigenvalueReal (diagonal ![1, 4] : Matrix (Fin 2) (Fin 2) ℝ) = 4 ∧
      minEigenvalueReal (diagonal ![1, 4] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
  have hM_herm := (show M.PosDef from
    Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num).isHermitian
  have hq : ∀ v : Fin 2 → ℝ, v ⬝ᵥ (M *ᵥ v) = v 0 ^ 2 + 4 * v 1 ^ 2 := fun v ↦ by
    simp [M, dotProduct, mulVec, Fin.sum_univ_two]; ring
  have hmin_ge := le_minEigenvalueReal_of_dot_le hM_herm (c := 1) fun v ↦ by
    rw [hq]; simp only [dotProduct, Fin.sum_univ_two]; nlinarith [sq_nonneg (v 1)]
  have hmax_le := maxEigenvalueReal_le_of_dot_le hM_herm (c := 4) fun v ↦ by
    rw [hq]; simp only [dotProduct, Fin.sum_univ_two]; nlinarith [sq_nonneg (v 0)]
  have h1 := minEigenvalueReal_mul_dotProduct_le hM_herm ![1, 0]
  have h2 := dotProduct_le_maxEigenvalueReal_mul hM_herm ![0, 1]
  rw [hq] at h1 h2; norm_num [dotProduct, Fin.sum_univ_two] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- **Counterexample to the literal `PosDef` factor `4 σ_i / (1 + σ_i)^2` in Theorem 11
(`th:jm4`)**: on `T₀ = diag(1, 4)` at `ω = 1`, `x₀ = ![2, 1]`, `9 / 5 < 585 / 289`. -/
theorem th_jm4_posDef_counterexample :
    ∃ (P : SketchProblem 2 2 2 1) (pDist : PMF (Fin 1)) (ω : ℝ) (x₀ xStar : Fin 2 → ℝ),
      (P.sketchT 0).PosDef ∧ P.sigmaOf 0 = 4 ∧ 0 < ω ∧ ω < 2 ∧ P.A *ᵥ xStar = P.b ∧
      let μ := P.ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const
      (1 - (2 * ω - ω ^ 2) * ∑ i : Fin 1, (pDist i).toReal *
          (4 * P.sigmaOf i / (1 + P.sigmaOf i) ^ 2)) *
        (∫ x, matNormSq P.G (x 0 - xStar) ∂μ) <
        ∫ x, matNormSq P.G (x 1 - xStar) ∂μ := by
  classical
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
  let P : SketchProblem 2 2 2 1 :=
    { A := A, b := 0, t := 0, G := 1, B := B, S := fun _ ↦ 1, G_posDef := Matrix.PosDef.one,
      B_posDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num,
      consistent := ⟨0, by simp⟩,
      no_zero_rows := fun r h ↦ by
        fin_cases r <;> [have := congrFun h 0; have := congrFun h 1] <;> simp [A] at this }
  have hBinv : B⁻¹ = diagonal ![1, 1 / 4] := Matrix.inv_eq_right_inv (by
    rw [show B = diagonal ![1, 4] from rfl, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hH : P.sketchProjH 0 = 1 := by
    rw [SketchProblem.sketchProjH_def]
    have hM : (P.S 0)ᵀ * P.A * P.B⁻¹ * P.Aᵀ * P.S 0 = 1 := by
      simp only [P]; rw [hBinv]; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [P] at hM ⊢; rw [hM, symmPinv_def, covariancePseudoInverse_of_posDef .one]; simp
  have hZ : P.sketchZ 0 = diagonal ![1, 4] := by
    rw [SketchProblem.sketchZ_def, hH]; simp only [P]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hT : P.sketchT 0 = diagonal ![1, 4] := by
    rw [SketchProblem.sketchT_def, hZ]; simp only [P, matrixInvHalf_def, CFC.sqrt_one, inv_one,
      Matrix.one_mul, Matrix.mul_one]
  have hT_pd : (P.sketchT 0).PosDef := by
    rw [hT]; exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have ⟨hmax, hmin⟩ := diag_one_four_eigs
  have hsig : P.sigmaOf 0 = 4 := by
    rw [SketchProblem.sigmaOf_def, SketchProblem.mu2Of_def, SketchProblem.mu1PosOf_def, hT,
      minPosEigenvalue_eq_minEigenvalue_of_posDef (by rw [← hT]; exact hT_pd), hmin, hmax]; norm_num
  let pDist : PMF (Fin 1) := PMF.pure 0
  refine ⟨P, pDist, 1, ![2, 1], 0, hT_pd, hsig, zero_lt_one, one_lt_two, by simp [P], ?_⟩
  dsimp only; set μ := P.ssdTrajLaw 1 ![2, 1] (fun _ ↦ pDist) measurable_const
  have h0 : ∫ x, matNormSq P.G (x 0 - 0) ∂μ = 5 := by
    rw [P.integral_zero_ssdTrajLaw 1 ![2, 1] (fun _ ↦ pDist) measurable_const
      (fun y ↦ matNormSq P.G (y - 0))]; simp [P, matNormSq_def, dotProduct]; norm_num
  have hstep : P.ssdStep 1 0 ![2, 1] = ![24 / 17, -3 / 17] := by
    have hgrad : P.sketchGradG 0 ![2, 1] = ![2, 4] := by
      rw [SketchProblem.sketchGradG_def, SketchProblem.sketchGrad_eq_Z_mulVec P 0
        (by simp [P] : P.A *ᵥ (0 : Fin 2 → ℝ) = P.b) ![2, 1], hZ]
      ext j; fin_cases j <;> simp [P, mulVec]
    have hα : P.ssdStepsize 0 ![2, 1] = 5 / 17 := by
      rw [SketchProblem.ssdStepsize_def, hgrad, hZ,
        show matNormSq P.G ![2, 4] = 20 by simp [P, matNormSq_def, dotProduct]; norm_num,
        show matNormSq (diagonal (![1, 4] : Fin 2 → ℝ)) ![2, 4] = 68 by
          simp [matNormSq_def, dotProduct, mulVec]; norm_num, ite_eq_right (by norm_num)]
      norm_num
    rw [SketchProblem.ssdStep_def, one_mul, hα, hgrad]; ext j; fin_cases j <;> simp <;> norm_num
  have h1 : ∫ x, matNormSq P.G (x 1 - 0) ∂μ = 585 / 289 := by
    rw [P.integral_eval_succ_ssdTrajLaw 1 ![2, 1] (fun _ ↦ pDist) measurable_const 0
        (measurable_matNormSq_sub_const P.G 0),
      P.integral_zero_ssdTrajLaw 1 ![2, 1] (fun _ ↦ pDist) measurable_const
        (fun y ↦ ∑ i : Fin 1, (pDist i).toReal * matNormSq P.G (P.ssdStep 1 i y - 0)),
      Fin.sum_univ_one, show (pDist 0).toReal = 1 by simp [pDist], one_mul, hstep]
    simp [P, matNormSq_def, dotProduct, Fin.sum_univ_two]; norm_num
  rw [h0, h1, Fin.sum_univ_one, show (pDist 0).toReal = 1 by simp [pDist], hsig]; norm_num

namespace SketchProblem

variable {m n p q : ℕ} (P : SketchProblem m n p q)

private lemma posDef_sigma_ge_one [NeZero n] (i : Fin q) (hT : (P.sketchT i).PosDef) :
    1 ≤ P.sigmaOf i ∧ 0 < P.sigmaOf i := by
  have hmu1p : P.mu1PosOf i = P.mu1Of i :=
    mu1PosOf_def P i ▸ mu1Of_def P i ▸ minPosEigenvalue_eq_minEigenvalue_of_posDef hT
  have hmu1_pos : 0 < P.mu1Of i := by
    rw [← hmu1p, mu1PosOf_def, minPosEigenvalue_pos_iff (P.posSemidef_sketchT i)]
    intro h0; have := hT.eigenvalues_pos (0 : Fin n)
    rw [hT.isHermitian.eigenvalues_eq_zero_iff.mpr h0] at this; simp at this
  have hsig : 1 ≤ P.sigmaOf i := by
    rw [sigmaOf_def, hmu1p]; exact (one_le_div hmu1_pos).mpr
      (by rw [mu1Of_def, mu2Of_def]; exact minEigenvalueReal_le_maxEigenvalueReal hT.isHermitian)
  exact ⟨hsig, lt_of_lt_of_le zero_lt_one hsig⟩

/-- **Sharp one-step `G`-norm contraction (`th:jm4`, `PosDef` case)**:
`E_{i ~ rule x}[‖ssdStep ω i x - x*‖_G^2] ≤
  (1 - (2ω - ω^2) E_{i ~ rule x}[σ_i / (1 + σ_i - √σ_i)^2]) ‖x - x*‖_G^2`. -/
theorem ssd_l2_one_step_posDef_sharp [NeZero n] (hT_pd : ∀ i : Fin q, (P.sketchT i).PosDef)
    {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (rule : (Fin n → ℝ) → PMF (Fin q))
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    ∑ i : Fin q, (rule x i).toReal * matNormSq P.G (P.ssdStep ω i x - xStar) ≤
      (1 - (2 * ω - ω ^ 2) * ∑ i : Fin q, (rule x i).toReal *
          (P.sigmaOf i / (1 + P.sigmaOf i - Real.sqrt (P.sigmaOf i)) ^ 2)) *
        matNormSq P.G (x - xStar) := by
  by_cases hxx : x = xStar
  · subst hxx
    have h0 : ∀ i : Fin q, P.ssdStep ω i x = x := fun i ↦ by
      simp [ssdStep_def, (P.sketchObj_eq_zero_iff_sketchGradG_eq_zero i x).mp
        (by rw [P.sketchObj_def, hxStar, sub_self, matNormSq_zero_vec, mul_zero])]
    simp [h0]
  · set r := P.errTransform x xStar
    have hM0_eq : matNormSq P.G (x - xStar) = r ⬝ᵥ r :=
      (matNormSq_matrixHalf_eq P.G_posDef.posSemidef (x - xStar)).symm
    have hr_ne : r ≠ 0 := fun h0 ↦ hxx (sub_eq_zero.mp
      ((matNormSq_eq_zero_iff_of_posDef P.G_posDef _).mp (by rw [hM0_eq, h0, dotProduct_zero])))
    have hterm : ∀ i : Fin q, matNormSq P.G (P.ssdStep ω i x - xStar) ≤ (1 - (2 * ω - ω ^ 2) *
        (P.sigmaOf i / (1 + P.sigmaOf i - Real.sqrt (P.sigmaOf i)) ^ 2)) *
          matNormSq P.G (x - xStar) := fun i ↦ by
      set Ti := P.sketchT i; set M0 := r ⬝ᵥ r; set M1 := r ⬝ᵥ (Ti *ᵥ r)
      set M2 := r ⬝ᵥ ((Ti ^ 2) *ᵥ r); set M3 := r ⬝ᵥ ((Ti ^ 3) *ᵥ r)
      have hTi_ne : Ti *ᵥ r ≠ 0 := fun h0 ↦ by
        have hpos := (hT_pd i).dotProduct_mulVec_pos hr_ne; simp [Ti, h0] at hpos
      have hM3_pos : 0 < M3 := by
        have h := matInner_congr_mul (M := Ti) (P.isSymm_sketchT i) r r
        rw [show Ti * Ti * Ti = Ti ^ 3 by rw [pow_succ, pow_succ, pow_one]] at h
        change 0 < r ⬝ᵥ ((Ti ^ 3) *ᵥ r); rw [← h]; exact (hT_pd i).dotProduct_mulVec_pos hTi_ne
      have hα : P.ssdStepsize i x = M2 / M3 := by
        have h := P.ssdStepsize_eq_ratio_T i hxStar x; dsimp only at h
        rw [h, ite_eq_right hM3_pos.ne']
      have h2obj : 2 * P.sketchObj i x = M1 := by
        rw [P.sketchObj_eq_normSq_T i hxStar x, matNormSq_def]; ring
      have ⟨hsig_ge, hsig_pos⟩ := P.posDef_sigma_ge_one i (hT_pd i)
      have hden_pos : 0 < (1 + P.sigmaOf i - Real.sqrt (P.sigmaOf i)) ^ 2 :=
        pow_pos (by linarith [show Real.sqrt (P.sigmaOf i) ≤ P.sigmaOf i from
          Real.sqrt_le_iff.mpr ⟨hsig_pos.le, by nlinarith⟩]) 2
      have hcross := moment_ratio_cross_sharp P i (hT_pd i) r
      have hratio_le : (P.sigmaOf i / (1 + P.sigmaOf i - Real.sqrt (P.sigmaOf i)) ^ 2) * M0 ≤
          P.ssdStepsize i x * M1 := by
        rw [hα, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hden_pos hM3_pos]
        rw [div_mul_eq_mul_div] at hcross; have := (le_div_iff₀ hsig_pos).mp hcross; linarith
      rw [hM0_eq]
      linarith [ssdStep_normSq_le_sub_stepsize P i hxStar ω x,
        mul_le_mul_of_nonneg_left hratio_le (show 0 ≤ 2 * ω - ω ^ 2 by nlinarith),
        show 2 * (2 * ω - ω ^ 2) * (P.ssdStepsize i x * P.sketchObj i x) =
          (2 * ω - ω ^ 2) * (P.ssdStepsize i x * M1) by rw [← h2obj]; ring]
    refine (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hterm i) ENNReal.toReal_nonneg).trans_eq ?_
    simp only [← mul_assoc, ← Finset.sum_mul]; congr 1
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, PMF.sum_toReal_eq_one (rule x)]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Sharp one-step trajectory `G`-norm contraction (`th:jm4`, `PosDef`, state-independent)**:
`E[‖x_{k+1} - x*‖_G^2] ≤ (1 - (2ω - ω^2) E[σ_i / (1 + σ_i - √σ_i)^2]) E[‖x_k - x*‖_G^2]`. -/
theorem ssd_l2_succ_le_posDef_sharp [NeZero n] (hT_pd : ∀ i : Fin q, (P.sketchT i).PosDef)
    {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (x₀ : Fin n → ℝ) (pDist : PMF (Fin q))
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (k : ℕ) :
    let μ := P.ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const
    ∫ x, matNormSq P.G (x (k + 1) - xStar) ∂μ ≤
      (1 - (2 * ω - ω ^ 2) * ∑ i : Fin q, (pDist i).toReal *
          (P.sigmaOf i / (1 + P.sigmaOf i - Real.sqrt (P.sigmaOf i)) ^ 2)) *
        ∫ x, matNormSq P.G (x k - xStar) ∂μ := by
  dsimp only; rw [P.integral_eval_succ_ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const k
      (measurable_matNormSq_sub_const P.G xStar), ← integral_const_mul]
  exact integral_mono (P.integrable_eval_ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const k
      (fun y ↦ ∑ i : Fin q, (pDist i).toReal * matNormSq P.G (P.ssdStep ω i y - xStar)))
    ((P.integrable_eval_ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const k
      (fun y ↦ matNormSq P.G (y - xStar))).const_mul _)
    fun x ↦ P.ssd_l2_one_step_posDef_sharp hT_pd hω0 hω2 (fun _ ↦ pDist) hxStar (x k)

/-- **Sharp `k`-step `G`-norm contraction (`th:jm4`, `PosDef` case, state-independent rule)**:
`E[‖x_k - x*‖_G^2] ≤ (1 - (2ω - ω^2) E[σ_i / (1 + σ_i - √σ_i)^2])^k * ‖x₀ - x*‖_G^2`. -/
theorem ssd_l2_contraction_posDef_sharp [NeZero n] (hT_pd : ∀ i : Fin q, (P.sketchT i).PosDef)
    {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (x₀ : Fin n → ℝ) (pDist : PMF (Fin q))
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (k : ℕ) :
    ∫ x, matNormSq P.G (x k - xStar) ∂(P.ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const) ≤
      (1 - (2 * ω - ω ^ 2) * ∑ i : Fin q, (pDist i).toReal *
          (P.sigmaOf i / (1 + P.sigmaOf i - Real.sqrt (P.sigmaOf i)) ^ 2)) ^ k *
        matNormSq P.G (x₀ - xStar) := by
  have hterm : ∀ i : Fin q, 0 ≤ P.sigmaOf i / (1 + P.sigmaOf i - Real.sqrt (P.sigmaOf i)) ^ 2 ∧
      P.sigmaOf i / (1 + P.sigmaOf i - Real.sqrt (P.sigmaOf i)) ^ 2 ≤ 1 := fun i ↦ by
    have ⟨hsig_ge, hsig_pos⟩ := P.posDef_sigma_ge_one i (hT_pd i)
    set t := Real.sqrt (P.sigmaOf i); have ht : 1 ≤ t := Real.one_le_sqrt.mpr hsig_ge
    have htsq : t ^ 2 = P.sigmaOf i := Real.sq_sqrt hsig_pos.le
    have hden : 0 < (1 + P.sigmaOf i - t) ^ 2 := pow_pos (by nlinarith [sq_nonneg (t - 1)]) 2
    exact ⟨div_nonneg hsig_pos.le hden.le,
      (div_le_one hden).mpr (by nlinarith [sq_nonneg (t - 1)])⟩
  have hsum_le : ∑ i : Fin q, (pDist i).toReal *
      (P.sigmaOf i / (1 + P.sigmaOf i - Real.sqrt (P.sigmaOf i)) ^ 2) ≤ 1 :=
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm i).2
      ENNReal.toReal_nonneg).trans_eq (by simp [PMF.sum_toReal_eq_one pDist])
  have hρ_nn : 0 ≤ 1 - (2 * ω - ω ^ 2) * ∑ i : Fin q, (pDist i).toReal *
      (P.sigmaOf i / (1 + P.sigmaOf i - Real.sqrt (P.sigmaOf i)) ^ 2) := by
    nlinarith [mul_le_mul (by nlinarith [sq_nonneg (1 - ω)] : 2 * ω - ω ^ 2 ≤ 1) hsum_le
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (hterm i).1) zero_le_one]
  exact P.integral_le_pow_mul_ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const
    (Inv := fun _ ↦ True) trivial (fun _ _ _ ↦ trivial)
    (fun x ↦ matNormSq P.G (x - xStar)) (measurable_matNormSq_sub_const P.G xStar)
    (fun x ↦ matNormSq_nonneg_of_posSemidef P.G_posDef.posSemidef (x - xStar)) _ hρ_nn
    (fun x _ ↦ P.ssd_l2_one_step_posDef_sharp hT_pd hω0 hω2 (fun _ ↦ pDist) hxStar x) k

private theorem ssd_cesaroAvg_shift_l2_le {ω lam1 : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2)
    (hlam1 : 0 < lam1) (hμ2 : 0 < P.globalMu2)
    (x₀ : Fin n → ℝ) (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable fun x ↦ (rule x).toMeasure) {xStar : Fin n → ℝ}
    {Inv : (Fin n → ℝ) → Prop} (hInv₀ : Inv x₀)
    (hInv_step : ∀ (x : Fin n → ℝ) (i : Fin q), Inv x → Inv (P.ssdStep ω i x))
    (hspec : ∀ x : Fin n → ℝ, Inv x →
      lam1 * matNormSq P.G (x - xStar) ≤ 2 * P.expectedObj (fun i ↦ (rule x i).toReal) x)
    {k : ℕ} (hk : 1 ≤ k) (shift : ℕ) (hsum_obj :
      (2 * (2 * ω - ω ^ 2) / P.globalMu2) * ∑ l ∈ Finset.range k,
        ∫ x, P.expectedObj (fun i ↦ (rule (x (l + shift)) i).toReal) (x (l + shift))
          ∂(P.ssdTrajLaw ω x₀ rule hrule) ≤ matNormSq P.G (x₀ - xStar))
    (hint_avg : Integrable (fun x ↦ matNormSq P.G
      (((k : ℝ)⁻¹ • ∑ l ∈ Finset.range k, x (l + shift)) - xStar))
      (P.ssdTrajLaw ω x₀ rule hrule))
    (havg_pt : ∀ x : ℕ → Fin n → ℝ,
      matNormSq P.G (((k : ℝ)⁻¹ • ∑ l ∈ Finset.range k, x (l + shift)) - xStar) ≤
        (k : ℝ)⁻¹ * ∑ l ∈ Finset.range k, matNormSq P.G (x (l + shift) - xStar)) :
    ∫ x, matNormSq P.G (((k : ℝ)⁻¹ • ∑ l ∈ Finset.range k, x (l + shift)) - xStar)
        ∂(P.ssdTrajLaw ω x₀ rule hrule) ≤
      P.globalMu2 * matNormSq P.G (x₀ - xStar) / (ω * (k : ℝ) * lam1 * (2 - ω)) := by
  set μ := P.ssdTrajLaw ω x₀ rule hrule
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hint_l : ∀ l : ℕ, Integrable (fun x ↦ matNormSq P.G (x (l + shift) - xStar)) μ := fun l ↦
    P.integrable_eval_ssdTrajLaw ω x₀ rule hrule (l + shift) (fun y ↦ matNormSq P.G (y - xStar))
  have havg_le := integral_mono hint_avg ((integrable_finsetSum (Finset.range k)
    fun l _ ↦ hint_l l).const_mul (k : ℝ)⁻¹) havg_pt
  rw [integral_const_mul, integral_finsetSum _ fun l _ ↦ hint_l l] at havg_le
  have hsum1 : lam1 * ∑ l ∈ Finset.range k, ∫ x, matNormSq P.G (x (l + shift) - xStar) ∂μ ≤
      2 * ∑ l ∈ Finset.range k,
        ∫ x, P.expectedObj (fun i ↦ (rule (x (l + shift)) i).toReal) (x (l + shift)) ∂μ := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
    simpa only [integral_const_mul] using integral_mono_ae ((hint_l l).const_mul lam1)
      ((P.integrable_eval_ssdTrajLaw ω x₀ rule hrule (l + shift)
        (fun y ↦ P.expectedObj (fun i ↦ (rule y i).toReal) y)).const_mul 2)
      ((P.ae_invariant_ssdTrajLaw ω x₀ rule hrule hInv₀ hInv_step (l + shift)).mono
        fun x hx ↦ hspec (x (l + shift)) hx)
  have hcomb : (ω * (k : ℝ) * lam1 * (2 - ω)) * ((k : ℝ)⁻¹ * ∑ l ∈ Finset.range k,
      ∫ x, matNormSq P.G (x (l + shift) - xStar) ∂μ) ≤
      P.globalMu2 * matNormSq P.G (x₀ - xStar) := by
    have hobj := mul_le_mul_of_nonneg_left hsum_obj hμ2.le
    rw [← mul_assoc, mul_div_cancel₀ _ hμ2.ne'] at hobj
    rw [show (ω * (k : ℝ) * lam1 * (2 - ω)) * ((k : ℝ)⁻¹ * ∑ l ∈ Finset.range k,
        ∫ x, matNormSq P.G (x (l + shift) - xStar) ∂μ) = (2 * ω - ω ^ 2) *
        (lam1 * ∑ l ∈ Finset.range k, ∫ x, matNormSq P.G (x (l + shift) - xStar) ∂μ)
      by field_simp [hk_pos.ne']]
    linarith [mul_le_mul_of_nonneg_left hsum1 (show 0 ≤ 2 * ω - ω ^ 2 by nlinarith)]
  exact havg_le.trans
    ((le_div_iff₀' (by positivity : 0 < ω * (k : ℝ) * lam1 * (2 - ω))).mpr hcomb)

/-- **Zero-indexed Cesàro iterate `O(1/k)` convergence (`th:jm4`, part 3)**:
`E[‖cesaroAvg0 x k - x*‖_G^2] ≤ μ_2 ‖x₀ - x*‖_G^2 / (ω k lam1 (2 - ω))`. -/
theorem ssd_cesaroAvg0_l2_le {ω lam1 : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2)
    (hlam1 : 0 < lam1) (hμ2 : 0 < P.globalMu2) (x₀ : Fin n → ℝ)
    (rule : (Fin n → ℝ) → PMF (Fin q)) (hrule : Measurable fun x ↦ (rule x).toMeasure)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) {Inv : (Fin n → ℝ) → Prop} (hInv₀ : Inv x₀)
    (hInv_step : ∀ (x : Fin n → ℝ) (i : Fin q), Inv x → Inv (P.ssdStep ω i x))
    (hspec : ∀ x : Fin n → ℝ, Inv x →
      lam1 * matNormSq P.G (x - xStar) ≤ 2 * P.expectedObj (fun i ↦ (rule x i).toReal) x)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ x, matNormSq P.G (cesaroAvg0 x k - xStar) ∂(P.ssdTrajLaw ω x₀ rule hrule) ≤
      P.globalMu2 * matNormSq P.G (x₀ - xStar) / (ω * (k : ℝ) * lam1 * (2 - ω)) := by
  simpa only [cesaroAvg0_def, add_zero] using P.ssd_cesaroAvg_shift_l2_le hω0 hω2 hlam1 hμ2 x₀ rule
    hrule hInv₀ hInv_step hspec hk 0
    (by simpa only [add_zero] using P.ssd_sum_expectedObj_le hω0 hω2 hμ2 x₀ rule hrule hxStar k)
    (by simpa only [cesaroAvg0_def, add_zero] using
      P.integrable_cesaroAvg0_ssdTrajLaw ω x₀ rule hrule k (fun y ↦ matNormSq P.G (y - xStar)))
    (fun x ↦ by simpa only [cesaroAvg0_def, add_zero] using
      matNormSq_cesaroAvg0_sub_le P.G_posDef.posSemidef x xStar hk)

/-- **One-indexed Cesàro iterate `O(1/k)` convergence (`th:jm4`, part 3)**:
`E[‖cesaroAvg1 x k - x*‖_G^2] ≤ μ_2 ‖x₀ - x*‖_G^2 / (ω k lam1 (2 - ω))`. -/
theorem ssd_cesaroAvg1_l2_le {ω lam1 : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2)
    (hlam1 : 0 < lam1) (hμ2 : 0 < P.globalMu2) (x₀ : Fin n → ℝ)
    (rule : (Fin n → ℝ) → PMF (Fin q)) (hrule : Measurable fun x ↦ (rule x).toMeasure)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) {Inv : (Fin n → ℝ) → Prop} (hInv₀ : Inv x₀)
    (hInv_step : ∀ (x : Fin n → ℝ) (i : Fin q), Inv x → Inv (P.ssdStep ω i x))
    (hspec : ∀ x : Fin n → ℝ, Inv x →
      lam1 * matNormSq P.G (x - xStar) ≤ 2 * P.expectedObj (fun i ↦ (rule x i).toReal) x)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ x, matNormSq P.G (cesaroAvg1 x k - xStar) ∂(P.ssdTrajLaw ω x₀ rule hrule) ≤
      P.globalMu2 * matNormSq P.G (x₀ - xStar) / (ω * (k : ℝ) * lam1 * (2 - ω)) := by
  simpa only [cesaroAvg1_def] using P.ssd_cesaroAvg_shift_l2_le hω0 hω2 hlam1 hμ2 x₀ rule hrule
    hInv₀ hInv_step hspec hk 1 (P.ssd_sum_expectedObj_succ_le hω0 hω2 hμ2 x₀ rule hrule hxStar k)
    (by simpa only [cesaroAvg1_def] using
      P.integrable_cesaroAvg1_ssdTrajLaw ω x₀ rule hrule k (fun y ↦ matNormSq P.G (y - xStar)))
    (fun x ↦ by simpa only [cesaroAvg1_def] using
      matNormSq_cesaroAvg1_sub_le P.G_posDef.posSemidef x xStar hk)

/-- **Remark 12 (`rem:ssd`), spectral specialization**: when `G = B` and `∃ i, T_i ≠ 0`,
`μ_2 = 1`. -/
theorem globalMu2_eq_one_of_G_eq_B (hGB : P.G = P.B) (hT_ne : ∃ i : Fin q, P.sketchT i ≠ 0) :
    P.globalMu2 = 1 := by
  rcases hT_ne with ⟨i0, hi0⟩
  have hle : ∀ i : Fin q, P.mu2Of i ≤ 1 := fun i ↦ by
    by_cases h0 : P.sketchT i = 0
    · rw [mu2Of_def, h0]
      by_cases hn : Nonempty (Fin n)
      · exact (maxEigenvalueReal_le_of_dot_le Matrix.isHermitian_zero fun _ ↦ by simp).trans
          zero_le_one
      · simp [maxEigenvalueReal_def, hn]
    · exact (idempotent_posSemidef_eigs (P.posSemidef_sketchT i)
        (P.sketchT_sq_of_G_eq_B hGB i) h0).2.le
  rw [globalMu2_def, dite_eq_left (Fin.pos i0)]
  exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ hle i)
    ((idempotent_posSemidef_eigs (P.posSemidef_sketchT i0)
      (P.sketchT_sq_of_G_eq_B hGB i0) hi0).2.ge.trans
      (Finset.le_sup' (fun j ↦ P.mu2Of j) (Finset.mem_univ i0)))

/-- **Remark 12 (`rem:ssd`), exactness specialization**: when `G = B` and `P.Exactness`,
`μ_2 = 1`. -/
theorem globalMu2_eq_one_of_G_eq_B_of_exactness [NeZero m] (hGB : P.G = P.B) (hEx : P.Exactness) :
    P.globalMu2 = 1 :=
  P.globalMu2_eq_one_of_G_eq_B hGB (by
    by_contra h; push Not at h; exact P.totalT_ne_zero_of_exactness hEx (by simp [totalT_def, h]))

/-- **Remark 12 (`rem:ssd`), `G = B` `L^2` contraction**:
`E[‖x_k - x*‖_G^2] ≤ (1 - (2ω - ω^2) lam1)^k * ‖x₀ - x*‖_G^2`. -/
theorem ssd_l2_contraction_of_G_eq_B (hGB : P.G = P.B) (hT_ne : ∃ i : Fin q, P.sketchT i ≠ 0)
    {ω lam1 : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (hlam1_nn : 0 ≤ lam1) (x₀ : Fin n → ℝ)
    (rule : (Fin n → ℝ) → PMF (Fin q)) (hrule : Measurable fun x ↦ (rule x).toMeasure)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) {Inv : (Fin n → ℝ) → Prop} (hInv₀ : Inv x₀)
    (hInv_step : ∀ (x : Fin n → ℝ) (i : Fin q), Inv x → Inv (P.ssdStep ω i x))
    (hspec : ∀ x : Fin n → ℝ, Inv x →
      lam1 * matNormSq P.G (x - xStar) ≤ 2 * P.expectedObj (fun i ↦ (rule x i).toReal) x)
    (k : ℕ) :
    ∫ x, matNormSq P.G (x k - xStar) ∂(P.ssdTrajLaw ω x₀ rule hrule) ≤
      (1 - (2 * ω - ω ^ 2) * lam1) ^ k * matNormSq P.G (x₀ - xStar) := by
  have hμ2 : P.globalMu2 = 1 := P.globalMu2_eq_one_of_G_eq_B hGB hT_ne
  simpa only [hμ2, div_one] using P.ssd_l2_contraction_psd hω0 hω2 hlam1_nn
    (by rw [hμ2]; exact zero_lt_one) x₀ rule hrule hxStar hInv₀ hInv_step hspec k

end SketchProblem

/-- **Counterexample for the unnormalized sum in Theorem 11 (`th:jm4`)**:
at `k = 2` on `A = G = B = S₀ = 1`, `ω = 1`, `x₀ = ![1]`, `1 > 1 / 2`. -/
theorem th_jm4_unnormalized_sum_counterexample :
    ∃ (P : SketchProblem 1 1 1 1) (pDist : PMF (Fin 1)) (ω lam1 : ℝ) (x₀ xStar : Fin 1 → ℝ),
      P.Exactness ∧ 0 < ω ∧ ω < 2 ∧ 0 < lam1 ∧ 0 < P.globalMu2 ∧ P.A *ᵥ xStar = P.b ∧
      (∀ x : Fin 1 → ℝ,
        lam1 * matNormSq P.G (x - xStar) ≤ 2 * P.expectedObj (fun i ↦ (pDist i).toReal) x) ∧
      let μ := P.ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const
      P.globalMu2 * matNormSq P.G (x₀ - xStar) / (ω * (2 : ℝ) * lam1 * (2 - ω)) <
        ∫ x, matNormSq P.G ((∑ l ∈ Finset.range 2, x l) - xStar) ∂μ := by
  classical
  let P : SketchProblem 1 1 1 1 :=
    { A := 1, b := 0, t := 0, G := 1, B := 1, S := fun _ ↦ 1, G_posDef := Matrix.PosDef.one,
      B_posDef := Matrix.PosDef.one, consistent := ⟨0, by simp⟩,
      no_zero_rows := fun r h ↦ by have := congrFun h r; simp [Matrix.row_apply] at this }
  have hH : P.sketchProjH 0 = 1 := by
    rw [SketchProblem.sketchProjH_def]
    simp [P, symmPinv_def, covariancePseudoInverse_of_posDef Matrix.PosDef.one]
  have hT : P.sketchT 0 = 1 := by
    rw [SketchProblem.sketchT_def, SketchProblem.sketchZ_def, hH]; simp [P, matrixInvHalf_def]
  have hμ2 : P.globalMu2 = 1 := P.globalMu2_eq_one_of_G_eq_B rfl ⟨0, by rw [hT]; exact one_ne_zero⟩
  let pDist : PMF (Fin 1) := PMF.pure 0
  refine ⟨P, pDist, 1, 1, ![1], 0,
    Or.inl (by rw [SketchProblem.sumH_def, Fin.sum_univ_one, hH]; exact Matrix.PosDef.one),
    zero_lt_one, one_lt_two, zero_lt_one, by rw [hμ2]; exact zero_lt_one, by simp [P], ?_, ?_⟩
  · intro x; rw [SketchProblem.expectedObj_def, Fin.sum_univ_one,
      show (pDist 0).toReal = 1 by simp [pDist], one_mul,
      P.sketchObj_eq_normSq_Z 0 (by simp [P] : P.A *ᵥ (0 : Fin 1 → ℝ) = P.b) x,
      show P.sketchZ 0 = 1 by rw [SketchProblem.sketchZ_def, hH]; simp [P]]; simp [P]
  · dsimp only; set μ := P.ssdTrajLaw 1 ![1] (fun _ ↦ pDist) measurable_const
    have hstep0 : P.ssdStep 1 0 ![1] = 0 := by
      rw [SketchProblem.ssdStep_def, ssdStepsize_eq_one_of_G_eq_B P rfl 0, mul_one, one_smul,
        show P.sketchGradG 0 ![1] = ![1] by
          rw [SketchProblem.sketchGradG_def, SketchProblem.sketchGrad_def, hH]
          ext j; fin_cases j; simp [P], sub_self]
    let φ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun y z ↦ matNormSq P.G ((y + z) - 0)
    have hφ_meas : Measurable φ.uncurry := (show Continuous fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        ∑ i : Fin 1, (q.1 i + q.2 i - 0) * (P.G *ᵥ (q.1 + q.2 - 0)) i by
      simp only [Fin.sum_univ_one, sub_zero, mulVec, dotProduct, Pi.add_apply]; fun_prop).measurable
    have hint_eq : ∫ x, matNormSq P.G ((∑ l ∈ Finset.range 2, x l) - 0) ∂μ = 1 := by
      rw [show (fun x : ℕ → Fin 1 → ℝ ↦ matNormSq P.G ((∑ l ∈ Finset.range 2, x l) - 0)) =
          fun x ↦ φ (x 0) (x 1) by ext x; simp [φ, Finset.sum_range_succ],
        P.integral_pair_succ_ssdTrajLaw 1 ![1] (fun _ ↦ pDist) measurable_const 0 hφ_meas,
        P.integral_zero_ssdTrajLaw 1 ![1] (fun _ ↦ pDist) measurable_const
          (fun y ↦ ∑ i : Fin 1, (pDist i).toReal * φ y (P.ssdStep 1 i y)),
        Fin.sum_univ_one, show (pDist 0).toReal = 1 by simp [pDist], one_mul, hstep0]
      simp [φ, P, matNormSq_def, dotProduct]
    rw [hint_eq, hμ2, show matNormSq P.G ((![1] : Fin 1 → ℝ) - 0) = 1 by
      simp [P, matNormSq_def, dotProduct]]; norm_num

end ConvergenceDecayTheorems

end Papers.arxiv_2012_13087
