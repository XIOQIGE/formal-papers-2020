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

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2012_13087.Convergence
public import Papers.arxiv_2012_13087.Defs
public import Papers.arxiv_2012_13087.RuleObjective
public import Papers.arxiv_2012_13087.Trajectory

import Mathlib.Data.Matrix.Basic
import Papers.arxiv_2012_13087.ConvergenceDecay
import Papers.arxiv_2012_13087.MomentumCesaro
import Papers.arxiv_2012_13087.ObjectiveDecay
import TauCeti.Analysis.Matrix.CovariancePseudoInverse

/-!
# Steepest Descent Corollaries and Conjugate Gradient Remark

Specializations of `arXiv:2012.13087v1` to Steepest Descent (Table 1 row 5, eq. `(12)`,
Section 6 Corollaries 18–19) and Hestenes–Stiefel Conjugate Gradient (Section 4.2, Remark 2):

- **Steepest Descent**: `sdProblem`, algebraic collapse (`H_0 = A⁻¹`, `Z_0 = T_0 = T = A`,
  `Exactness`, `ssdStep 1 0 = sdStep`), spectral constants, a.e. trajectory concentration onto
  `sdIter`, **Corollary 18 (`th:sd`)** (`th_sd_aNorm_one_step`, `th_sd_aNorm_traj`,
  `th_sd_euclidean_sharp_one_step`, `th_sd_cesaro_convergence`, `th_sd_cesaro_iter`,
  `th_sd_euclidean_kantorovich_counterexample`), and **Corollary 19 (`th:sd1`)**
  (`th_sd1_cesaro_convergence`, `th_sd1_literal_counterexample`).
- **Conjugate Gradient**: `CGIterate`, `cgAlpha`, `cgBeta`, `cgStep`, `cgSeq`, `cg_residual_eq`,
  `cg_orthogonality_conjugacy`, `cg_dir_ne_zero`, eqs. `(13)–(14)` (`cg_formula_identities`),
  `cg_heavy_ball_eq`, and `cg_stepsize_ne_ssdStepsize_counterexample` (`9 / 10 ≠ 5 / 6`).

## Source correspondence & errata (`sample.tex`)

- Table 1 row 5 (L231), eq. `(12)` (L377), Section 6 (`th:sd`, `th:sd1`, L747–775):
  `th:sd` claims `((σ - 1)/(σ + 1))^2` in Euclidean norm and omits `1 / k` in `\tilde{x}_k`;
  `th:sd1` inherits the unscaled stability bound/denominator and `‖x_k - x*‖_A^2` for
  `‖x₀ - x*‖_A^2`.
- Remark 2 (`conjugate`, L437–449): CG's `α_k` along `p_k` differs from `ssdStepsize` along
  `∇^G f_0(x_k)`.
-/

public section

namespace Papers.arxiv_2012_13087

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder

section PrivateHelpers

private lemma dotProduct_self_pos_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (by simpa only [star_trivial] using dotProduct_self_star_nonneg v)
    (fun h ↦ hv (dotProduct_self_eq_zero.mp h.symm))

private lemma eigs_of_rayleigh_bounds {n : Type*} [Fintype n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {a b : ℝ} (v₁ v₂ : n → ℝ)
    (hv1 : v₁ ⬝ᵥ v₁ = 1) (hq1 : v₁ ⬝ᵥ (M *ᵥ v₁) = a)
    (hv2 : v₂ ⬝ᵥ v₂ = 1) (hq2 : v₂ ⬝ᵥ (M *ᵥ v₂) = b)
    (hlo : ∀ v : n → ℝ, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v))
    (hhi : ∀ v : n → ℝ, v ⬝ᵥ (M *ᵥ v) ≤ b * (v ⬝ᵥ v)) :
    minEigenvalueReal M = a ∧ maxEigenvalueReal M = b := by
  classical
  have ray : ∀ k : n, let v := (hM.eigenvectorBasis k).ofLp
      v ⬝ᵥ v = 1 ∧ v ⬝ᵥ (M *ᵥ v) = hM.eigenvalues k := fun k ↦ by
    have hv : (hM.eigenvectorBasis k).ofLp ⬝ᵥ (hM.eigenvectorBasis k).ofLp = 1 := by
      have hsq : ‖hM.eigenvectorBasis k‖ ^ 2 = 1 := by
        rw [hM.eigenvectorBasis.orthonormal.norm_eq_one k, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq] at hsq; simpa [dotProduct, sq] using hsq
    exact ⟨hv, by rw [hM.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, hv, mul_one]⟩
  have hmin_ge : a ≤ minEigenvalueReal M := by
    rw [minEigenvalueReal_def, dite_eq_left hM, dite_eq_left ‹Nonempty n›]; dsimp only
    rcases hM.isLeast_range_eigenvalues_minEigenvalue.1 with ⟨k, hk⟩; rw [← hk]
    have ⟨hv, hq⟩ := ray k; simpa only [hq, hv, mul_one] using hlo (hM.eigenvectorBasis k).ofLp
  have hmax_le : maxEigenvalueReal M ≤ b := by
    rw [maxEigenvalueReal_def, dite_eq_left hM, dite_eq_left ‹Nonempty n›]; dsimp only
    rcases hM.isGreatest_range_eigenvalues_maxEigenvalue.1 with ⟨k, hk⟩; rw [← hk]
    have ⟨hv, hq⟩ := ray k; simpa only [hq, hv, mul_one] using hhi (hM.eigenvectorBasis k).ofLp
  have h1 := minEigenvalueReal_mul_dotProduct_le hM v₁
  have h2 := dotProduct_le_maxEigenvalueReal_mul hM v₂
  rw [hv1, hq1, mul_one] at h1; rw [hv2, hq2, mul_one] at h2
  exact ⟨le_antisymm h1 hmin_ge, le_antisymm hmax_le h2⟩

end PrivateHelpers

section SteepestDescent

/-- Canonical `SketchProblem` specialization for Steepest Descent on `A x = b` (`A ≻ 0`):
`m = n`, `p = n`, `q = 1`, `G = 1`, `B = A`, and `S 0 = A`. -/
noncomputable def sdProblem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t : Fin n → ℝ) : SketchProblem n n n 1 where
  A := A; b := b; t := t; G := 1; B := A; S := fun _ ↦ A
  G_posDef := Matrix.PosDef.one; B_posDef := hA
  consistent := ⟨A⁻¹ *ᵥ b, by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
      one_mulVec]⟩
  no_zero_rows := fun r hr ↦ by
    have hpos := hA.dotProduct_mulVec_pos
      (fun h0 ↦ by have := congrFun h0 r; simp at this : (Pi.single r (1 : ℝ) : Fin n → ℝ) ≠ 0)
    have hrr : (Pi.single r (1 : ℝ)) ⬝ᵥ (A *ᵥ Pi.single r (1 : ℝ)) = A r r := by
      simp [dotProduct, mulVec, Pi.single_apply]
    have hzero : A r r = 0 := by simpa [Matrix.row_apply] using congrFun hr r
    simp only [star_trivial] at hpos; linarith
/-- Definitional field characterization of `sdProblem`. -/
theorem sdProblem_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t : Fin n → ℝ) :
    (sdProblem hA b t).A = A ∧ (sdProblem hA b t).b = b ∧ (sdProblem hA b t).t = t ∧
      (sdProblem hA b t).G = 1 ∧ (sdProblem hA b t).B = A ∧
      (sdProblem hA b t).S = fun _ ↦ A := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- Matrix `A` field of `sdProblem`. -/
@[simp] theorem sdProblem_A {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t : Fin n → ℝ) : (sdProblem hA b t).A = A := by rfl
/-- Right-hand side `b` field of `sdProblem`. -/
@[simp] theorem sdProblem_b {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t : Fin n → ℝ) : (sdProblem hA b t).b = b := by rfl
/-- Target center `t` field of `sdProblem`. -/
@[simp] theorem sdProblem_t {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t : Fin n → ℝ) : (sdProblem hA b t).t = t := by rfl
/-- Metric matrix `G` field of `sdProblem` (`1`). -/
@[simp] theorem sdProblem_G {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t : Fin n → ℝ) : (sdProblem hA b t).G = 1 := by rfl
/-- Weight matrix `B` field of `sdProblem` (`A`). -/
@[simp] theorem sdProblem_B {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t : Fin n → ℝ) : (sdProblem hA b t).B = A := by rfl
/-- Sketch matrix `S i` field of `sdProblem` (`A`). -/
@[simp] theorem sdProblem_S {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t : Fin n → ℝ) (i : Fin 1) : (sdProblem hA b t).S i = A := by rfl

/-- For positive-definite `A`, `(sdProblem hA b t).optSol = A⁻¹ *ᵥ b`. -/
theorem sdProblem_optSol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t : Fin n → ℝ) : (sdProblem hA b t).optSol = A⁻¹ *ᵥ b := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAx : A *ᵥ (sdProblem hA b t).optSol = b := by
    simpa only [sdProblem_A, sdProblem_b] using (sdProblem hA b t).A_mulVec_optSol
  calc (sdProblem hA b t).optSol
      = (A⁻¹ * A) *ᵥ (sdProblem hA b t).optSol := by
        rw [Matrix.nonsing_inv_mul A hdet, one_mulVec]
    _ = A⁻¹ *ᵥ b := by rw [← mulVec_mulVec, hAx]

/-- For `sdProblem`, `sketchProjH 0 = A⁻¹`. -/
theorem sdProblem_sketchProjH {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t : Fin n → ℝ) : (sdProblem hA b t).sketchProjH 0 = A⁻¹ := by
  have hSymm := hA.isHermitian.isSymm; have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAAinv := Matrix.mul_nonsing_inv A hdet; have hAinvA := Matrix.nonsing_inv_mul A hdet
  have hM_eq : ((sdProblem hA b t).S 0)ᵀ * (sdProblem hA b t).A * (sdProblem hA b t).B⁻¹ *
      (sdProblem hA b t).Aᵀ * (sdProblem hA b t).S 0 = A * A * A := by
    simp only [sdProblem_S, sdProblem_A, sdProblem_B, hSymm.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A A⁻¹ _, hAAinv, Matrix.one_mul]
  have hM_pd : (A * A * A).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (by
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul]
      simp [conjTranspose_eq_transpose_of_trivial, hSymm.eq, Matrix.mul_assoc]) fun v hv ↦ ?_
    have hAv : A *ᵥ v ≠ 0 := fun h0 ↦ hv (by
      simpa [mulVec_mulVec, hAinvA] using congrArg (A⁻¹ *ᵥ ·) h0)
    rw [show star v ⬝ᵥ ((A * A * A) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (A *ᵥ (A *ᵥ v)) by
      simpa only [star_trivial] using (matInner_congr_mul hSymm v v).symm]
    exact hA.dotProduct_mulVec_pos hAv
  have hM_inv : (A * A * A)⁻¹ = A⁻¹ * A⁻¹ * A⁻¹ := Matrix.inv_eq_right_inv <| by
    calc (A * A * A) * (A⁻¹ * A⁻¹ * A⁻¹)
        = A * (A * (A * A⁻¹) * A⁻¹) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by simp only [hAAinv, Matrix.mul_one]
  rw [SketchProblem.sketchProjH_def, hM_eq, symmPinv_def, covariancePseudoInverse_of_posDef hM_pd,
    hM_inv]; simp only [sdProblem_S, hSymm.eq]
  calc A * (A⁻¹ * A⁻¹ * A⁻¹) * A = (A * A⁻¹) * A⁻¹ * (A⁻¹ * A) := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ := by rw [hAAinv, hAinvA, Matrix.one_mul, Matrix.mul_one]

/-- For `sdProblem`, `sketchZ 0 = A`. -/
theorem sdProblem_sketchZ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t : Fin n → ℝ) : (sdProblem hA b t).sketchZ 0 = A := by
  rw [SketchProblem.sketchZ_def, sdProblem_sketchProjH, sdProblem_A, hA.isHermitian.isSymm.eq,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mul]
/-- For `sdProblem`, `sketchT 0 = A`. -/
theorem sdProblem_sketchT {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t : Fin n → ℝ) : (sdProblem hA b t).sketchT 0 = A := by
  rw [SketchProblem.sketchT_def, sdProblem_G, sdProblem_sketchZ, matrixInvHalf_def, CFC.sqrt_one,
    inv_one, Matrix.one_mul, Matrix.mul_one]
/-- For `sdProblem`, `totalT = A`. -/
theorem sdProblem_totalT {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t : Fin n → ℝ) : (sdProblem hA b t).totalT = A := by
  rw [SketchProblem.totalT_def, Fin.sum_univ_one, sdProblem_sketchT]
/-- `sdProblem` satisfies stochastic reformulation `Exactness` since `sumH = A⁻¹ ≻ 0`. -/
theorem sdProblem_exactness {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t : Fin n → ℝ) : (sdProblem hA b t).Exactness :=
  Or.inl <| by rw [SketchProblem.sumH_def, Fin.sum_univ_one, sdProblem_sketchProjH]; exact hA.inv
/-- For `sdProblem`, `sketchObj 0 x = (1 / 2) * ‖x - x*‖_A^2`. -/
theorem sdProblem_sketchObj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t x : Fin n → ℝ) :
    (sdProblem hA b t).sketchObj 0 x =
      (1 / 2 : ℝ) * matNormSq A (x - (sdProblem hA b t).optSol) := by
  rw [(sdProblem hA b t).sketchObj_eq_normSq_Z 0 (sdProblem hA b t).A_mulVec_optSol x,
    sdProblem_sketchZ]
/-- For `sdProblem`, `sketchGradG 0 x = A *ᵥ x - b`. -/
theorem sdProblem_sketchGradG {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t x : Fin n → ℝ) : (sdProblem hA b t).sketchGradG 0 x = A *ᵥ x - b := by
  rw [(sdProblem hA b t).sketchGradG_eq_Ginv_Z_mulVec 0 (sdProblem hA b t).A_mulVec_optSol x,
    sdProblem_G, inv_one, one_mulVec, sdProblem_sketchZ, Matrix.mulVec_sub,
    show A *ᵥ (sdProblem hA b t).optSol = b from
      by simpa only [sdProblem_A, sdProblem_b] using (sdProblem hA b t).A_mulVec_optSol]
/-- For `sdProblem`, when `A *ᵥ x - b ≠ 0`, `ssdStepsize 0 x = ‖A x - b‖^2 / ‖A x - b‖_A^2`. -/
theorem sdProblem_ssdStepsize {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t : Fin n → ℝ) {x : Fin n → ℝ} (hr : A *ᵥ x - b ≠ 0) :
    (sdProblem hA b t).ssdStepsize 0 x =
      ((A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)) / matNormSq A (A *ᵥ x - b) := by
  rw [SketchProblem.ssdStepsize_def, sdProblem_sketchZ, sdProblem_sketchGradG, sdProblem_G,
    matNormSq_one, ite_eq_right (matNormSq_pos_of_posDef hA hr).ne']

/-- Deterministic Steepest Descent step `x - (‖A x - b‖^2 / ‖A x - b‖_A^2) (A x - b)`. -/
noncomputable def sdStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) :
    Fin n → ℝ := let r := A *ᵥ x - b; x - ((r ⬝ᵥ r) / matNormSq A r) • r
/-- Definitional unfolding of `sdStep`. -/
theorem sdStep_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) :
    sdStep A b x =
      x - (((A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)) / matNormSq A (A *ᵥ x - b)) • (A *ᵥ x - b) := by rfl
/-- At `ω = 1`, `(sdProblem hA b t).ssdStep 1 0 x` reduces to `sdStep A b x`. -/
theorem sdProblem_ssdStep_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t x : Fin n → ℝ) :
    (sdProblem hA b t).ssdStep 1 0 x =
      x - (((A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)) / matNormSq A (A *ᵥ x - b)) • (A *ᵥ x - b) := by
  rw [SketchProblem.ssdStep_def, one_mul, sdProblem_sketchGradG]
  by_cases hr : A *ᵥ x - b = 0
  · simp [hr]
  · rw [sdProblem_ssdStepsize hA b t hr]

/-- Spectral constants of `sdProblem`: `μ_1^+ = λ_min(A) > 0`, `μ_2 = λ_max(A)`,
`σ_0 = λ_max(A) / λ_min(A)`, and `λ_min^+(totalT) = λ_min(A)`. -/
theorem sdProblem_spectralConstants {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (b t : Fin n → ℝ) :
    (sdProblem hA b t).globalMu1Pos = minEigenvalueReal A ∧
      (sdProblem hA b t).globalMu2 = maxEigenvalueReal A ∧
      (sdProblem hA b t).sigmaOf 0 = maxEigenvalueReal A / minEigenvalueReal A ∧
      0 < minEigenvalueReal A ∧
      minPosEigenvalue (sdProblem hA b t).totalT = minEigenvalueReal A := by
  have hAne : A ≠ 0 := fun h0 ↦ (sdProblem hA b t).no_zero_rows 0 (by ext j; simp [h0])
  have hmin_eq := minPosEigenvalue_eq_minEigenvalue_of_posDef hA
  refine ⟨?_, ?_, ?_, by rwa [← hmin_eq, minPosEigenvalue_pos_iff hA.posSemidef],
      by rw [sdProblem_totalT, hmin_eq]⟩
  · rw [SketchProblem.globalMu1Pos_def, dite_eq_left Nat.zero_lt_one,
      le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
        (Finset.le_inf' _ _ fun i _ ↦ by rw [Fin.eq_zero i]),
      SketchProblem.mu1PosOf_def, sdProblem_sketchT, hmin_eq]
  · rw [SketchProblem.globalMu2_def, dite_eq_left Nat.zero_lt_one,
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by rw [Fin.eq_zero i])
        (Finset.le_sup' (fun i ↦ (sdProblem hA b t).mu2Of i) (Finset.mem_univ 0)),
      SketchProblem.mu2Of_def, sdProblem_sketchT]
  · rw [SketchProblem.sigmaOf_def, SketchProblem.mu2Of_def, SketchProblem.mu1PosOf_def,
      sdProblem_sketchT, hmin_eq]

/-- Deterministic Steepest Descent sequence `x_{k+1} = sdStep A b x_k` initialized at `x₀`. -/
noncomputable def sdIter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 => sdStep A b (sdIter A b x₀ k)
/-- Initial value of `sdIter` at `k = 0`. -/
@[simp] theorem sdIter_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ) :
    sdIter A b x₀ 0 = x₀ := by rfl
/-- Recursive step of `sdIter` at `k + 1`. -/
@[simp] theorem sdIter_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ) (k : ℕ) :
    sdIter A b x₀ (k + 1) = sdStep A b (sdIter A b x₀ k) := by rfl
/-- Equivalence between `sdIter` and `Nat.iterate` of `sdStep`. -/
theorem sdIter_eq_iterate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ) (k : ℕ) :
    sdIter A b x₀ k = (sdStep A b)^[k] x₀ := by
  induction k with | zero => rfl | succ k ih => rw [sdIter_succ, Function.iterate_succ_apply', ih]

/-- Under `rule = fun _ ↦ PMF.pure 0` and `ω = 1`, `ssdTrajLaw` concentrates a.e. on
`sdIter A b x₀`. -/
theorem sdProblem_ssdTrajLaw_ae_eq_sdIter {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (b t x₀ : Fin n → ℝ) :
    ∀ᵐ x ∂((sdProblem hA b t).ssdTrajLaw 1 x₀ (fun _ ↦ PMF.pure 0) measurable_const),
      x = sdIter A b x₀ := by
  set P := sdProblem hA b t
  have ae_of_int : ∀ (k : ℕ) (v : Fin n → ℝ),
      (∫ x : ℕ → Fin n → ℝ, matNormSq (1 : Matrix (Fin n) (Fin n) ℝ) (x k - v)
        ∂(P.ssdTrajLaw 1 x₀ (fun _ ↦ PMF.pure 0) measurable_const) = 0) →
      ∀ᵐ x ∂(P.ssdTrajLaw 1 x₀ (fun _ ↦ PMF.pure 0) measurable_const), x k = v := fun k v hint ↦
    ((integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x : ℕ → Fin n → ℝ ↦
        matNormSq_nonneg_of_posSemidef Matrix.PosDef.one.posSemidef (x k - v))
      (P.integrable_eval_ssdTrajLaw 1 x₀ (fun _ ↦ PMF.pure 0) measurable_const k
        (fun y ↦ matNormSq (1 : Matrix (Fin n) (Fin n) ℝ) (y - v)))).mp hint).mono
      fun _ hx ↦ sub_eq_zero.mp ((matNormSq_eq_zero_iff_of_posDef Matrix.PosDef.one _).mp hx)
  have hcoord : ∀ k : ℕ, ∀ᵐ x ∂(P.ssdTrajLaw 1 x₀ (fun _ ↦ PMF.pure 0) measurable_const),
      x k = sdIter A b x₀ k := fun k ↦ by
    induction k with
    | zero =>
      refine ae_of_int 0 x₀ ?_
      rw [P.integral_zero_ssdTrajLaw 1 x₀ (fun _ ↦ PMF.pure 0) measurable_const
        (fun y ↦ matNormSq (1 : Matrix (Fin n) (Fin n) ℝ) (y - x₀))]; simp
    | succ k ih =>
      let ψ : (Fin n → ℝ) → ℝ :=
        fun y ↦ matNormSq (1 : Matrix (Fin n) (Fin n) ℝ) (y - sdIter A b x₀ (k + 1))
      refine ae_of_int (k + 1) (sdIter A b x₀ (k + 1)) ?_
      rw [P.integral_eval_succ_ssdTrajLaw 1 x₀ (fun _ ↦ PMF.pure 0) measurable_const k
        (show Continuous ψ by simp only [ψ, matNormSq_one, dotProduct]; fun_prop).measurable]
      have hz : ∀ᵐ x ∂(P.ssdTrajLaw 1 x₀ (fun _ ↦ PMF.pure 0) measurable_const),
          ∑ i : Fin 1, ((PMF.pure (0 : Fin 1)) i).toReal * ψ (P.ssdStep 1 i (x k)) = 0 :=
        ih.mono fun x hx ↦ by
          rw [Fin.sum_univ_one, PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hx,
            show P.ssdStep 1 0 (sdIter A b x₀ k) = sdIter A b x₀ (k + 1) from
              (sdProblem_ssdStep_one hA b t _).trans (sdStep_def A b _).symm]; simp [ψ]
      rw [integral_congr_ae hz, integral_zero]
  exact (ae_all_iff.mpr hcoord).mono fun _ hx ↦ funext hx

private lemma sdProblem_ssdTrajLaw_integral_eval {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b t x₀ : Fin n → ℝ)
    (F : (ℕ → Fin n → ℝ) → ℝ) :
    ∫ x, F x ∂((sdProblem hA b t).ssdTrajLaw 1 x₀ (fun _ ↦ PMF.pure 0) measurable_const) =
      F (sdIter A b x₀) := by
  rw [integral_congr_ae ((sdProblem_ssdTrajLaw_ae_eq_sdIter hA b t x₀).mono
    fun x hx ↦ show F x = F (sdIter A b x₀) by rw [hx]), integral_const, Measure.real_def,
    measure_univ, ENNReal.toReal_one, one_smul]

/-- **Corollary 18 (`th:sd`), exact `A`-norm Kantorovich contraction (one-step)**:
`‖sdStep A b x - x*‖_A^2 ≤ ((σ - 1) / (σ + 1))^2 * ‖x - x*‖_A^2`. -/
theorem th_sd_aNorm_one_step {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t x : Fin n → ℝ) :
    let P := sdProblem hA b t; let σ := P.sigmaOf 0
    matNormSq A (sdStep A b x - P.optSol) ≤
      ((σ - 1) / (σ + 1)) ^ 2 * matNormSq A (x - P.optSol) := by
  dsimp only; set P := sdProblem hA b t; set σ := P.sigmaOf 0
  have ⟨_, _, hsig, hmin_pos, _⟩ := sdProblem_spectralConstants hA b t
  have hσ1_ne : σ + 1 ≠ 0 := by
    have : 1 ≤ σ := by
      dsimp only [σ]; rw [hsig]
      exact (one_le_div hmin_pos).mpr (minEigenvalueReal_le_maxEigenvalueReal hA.isHermitian)
    linarith
  by_cases hxx : x = P.optSol
  · subst hxx
    have hAx : A *ᵥ P.optSol = b := by
      dsimp only [P]
      simpa only [sdProblem_A, sdProblem_b] using (sdProblem hA b t).A_mulVec_optSol
    simp [sdStep_def, hAx]
  · have hdec := P.expected_sketchDecayRatio_le_posDef
      (fun i ↦ by rw [Fin.eq_zero i, sdProblem_sketchT]; exact hA) zero_lt_one one_lt_two
      (PMF.pure 0) x
    have hstep : P.ssdStep 1 0 x = sdStep A b x :=
      (sdProblem_ssdStep_one hA b t x).trans (sdStep_def A b x).symm
    have hfac : 1 - 4 * σ / (1 + σ) ^ 2 = ((σ - 1) / (σ + 1)) ^ 2 := by
      rw [add_comm 1 σ]; field_simp [hσ1_ne]; ring
    rw [Fin.sum_univ_one, Fin.sum_univ_one, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
      one_mul, show (2 * (1 : ℝ) - 1 ^ 2) = 1 by norm_num, one_mul,
      SketchProblem.sketchDecayRatio_def, hstep, sdProblem_sketchObj hA b t (sdStep A b x),
      sdProblem_sketchObj hA b t x, mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hdec
    change _ ≤ 1 - 4 * σ / (1 + σ) ^ 2 at hdec
    rw [hfac] at hdec
    exact (div_le_iff₀ (matNormSq_pos_of_posDef hA (sub_ne_zero.mpr hxx))).mp hdec

/-- **Corollary 18 (`th:sd`), exact `A`-norm Kantorovich contraction along `ssdTrajLaw`**:
`E[‖x_{k+1} - x*‖_A^2] ≤ ((σ - 1) / (σ + 1))^2 * E[‖x_k - x*‖_A^2]`. -/
theorem th_sd_aNorm_traj {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t x₀ : Fin n → ℝ) (k : ℕ) :
    let P := sdProblem hA b t; let σ := P.sigmaOf 0
    let μ := P.ssdTrajLaw 1 x₀ (fun _ ↦ PMF.pure 0) measurable_const
    ∫ x, matNormSq A (x (k + 1) - P.optSol) ∂μ ≤
      ((σ - 1) / (σ + 1)) ^ 2 * ∫ x, matNormSq A (x k - P.optSol) ∂μ := by
  dsimp only
  rw [sdProblem_ssdTrajLaw_integral_eval hA b t x₀, sdProblem_ssdTrajLaw_integral_eval hA b t x₀,
    sdIter_succ]; exact th_sd_aNorm_one_step hA b t (sdIter A b x₀ k)

/-- **Corollary 18 (`th:sd`), sharp one-step Euclidean contraction**:
`‖sdStep A b x - x*‖^2 ≤ (1 - σ / (1 + σ - √σ)^2) * ‖x - x*‖^2`. -/
theorem th_sd_euclidean_sharp_one_step {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (b t x : Fin n → ℝ) :
    let P := sdProblem hA b t; let σ := P.sigmaOf 0
    matNormSq 1 (sdStep A b x - P.optSol) ≤
      (1 - σ / (1 + σ - Real.sqrt σ) ^ 2) * matNormSq 1 (x - P.optSol) := by
  dsimp only; set P := sdProblem hA b t
  have h := P.ssd_l2_one_step_posDef_sharp
    (fun i ↦ by rw [Fin.eq_zero i, sdProblem_sketchT]; exact hA)
    zero_lt_one one_lt_two (fun _ ↦ PMF.pure 0) P.A_mulVec_optSol x
  have hstep : P.ssdStep 1 0 x = sdStep A b x :=
    (sdProblem_ssdStep_one hA b t x).trans (sdStep_def A b x).symm
  rw [Fin.sum_univ_one, Fin.sum_univ_one, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
    one_mul, sdProblem_G, hstep] at h
  simpa only [show (2 * (1 : ℝ) - 1 ^ 2) = 1 by norm_num, one_mul] using h

/-- **Corollary 18 (`th:sd`), normalized Cesàro `O(1/k)` convergence** for `cesaroAvg0` and
`cesaroAvg1` in Euclidean and `A`-norms. -/
theorem th_sd_cesaro_convergence {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (b t x₀ : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    let P := sdProblem hA b t; let σ := P.sigmaOf 0
    let μ := P.ssdTrajLaw 1 x₀ (fun _ ↦ PMF.pure 0) measurable_const
    ∫ x, matNormSq 1 (cesaroAvg0 x k - P.optSol) ∂μ ≤
        (σ / (k : ℝ)) * matNormSq 1 (x₀ - P.optSol) ∧
      ∫ x, matNormSq A (cesaroAvg0 x k - P.optSol) ∂μ ≤
        (maxEigenvalueReal A / (k : ℝ)) * matNormSq 1 (x₀ - P.optSol) ∧
      ∫ x, matNormSq 1 (cesaroAvg1 x k - P.optSol) ∂μ ≤
        (σ / (k : ℝ)) * matNormSq 1 (x₀ - P.optSol) ∧
      ∫ x, matNormSq A (cesaroAvg1 x k - P.optSol) ∂μ ≤
        (maxEigenvalueReal A / (k : ℝ)) * matNormSq 1 (x₀ - P.optSol) := by
  dsimp only; set P := sdProblem hA b t; set σ := P.sigmaOf 0
  have ⟨_, hmu2, hsig, hmin_pos, _⟩ := sdProblem_spectralConstants hA b t
  have hμ2_pos : 0 < P.globalMu2 :=
    hmu2 ▸ hmin_pos.trans_le (minEigenvalueReal_le_maxEigenvalueReal hA.isHermitian)
  have hobj : ∀ y : Fin n → ℝ,
      P.expectedObj (fun i ↦ (PMF.pure (0 : Fin 1) i).toReal) y =
        (1 / 2 : ℝ) * matNormSq A (y - P.optSol) := fun y ↦ by
    rw [SketchProblem.expectedObj_def, Fin.sum_univ_one, PMF.pure_apply_self,
      ENNReal.toReal_one, one_mul, sdProblem_sketchObj]
  have hspec : ∀ y : Fin n → ℝ, True → minEigenvalueReal A * matNormSq P.G (y - P.optSol) ≤
      2 * P.expectedObj (fun i ↦ (PMF.pure (0 : Fin 1) i).toReal) y := fun y _ ↦ by
    rw [hobj, sdProblem_G, matNormSq_one, show 2 * ((1 / 2 : ℝ) * matNormSq A (y - P.optSol)) =
      (y - P.optSol) ⬝ᵥ (A *ᵥ (y - P.optSol)) by rw [matNormSq_def]; ring]
    exact minEigenvalueReal_mul_dotProduct_le hA.isHermitian (y - P.optSol)
  have hconv : ConvexOn ℝ Set.univ (P.expectedObj fun i ↦ (PMF.pure (0 : Fin 1) i).toReal) :=
    P.convexOn_expectedObj_pmf fun _ ↦ ENNReal.toReal_nonneg
  have hl0 := P.ssd_cesaroAvg0_l2_le zero_lt_one one_lt_two hmin_pos hμ2_pos x₀
    (fun _ ↦ PMF.pure 0) measurable_const P.A_mulVec_optSol trivial (fun _ _ _ ↦ trivial) hspec hk
  have hl1 := P.ssd_cesaroAvg1_l2_le zero_lt_one one_lt_two hmin_pos hμ2_pos x₀
    (fun _ ↦ PMF.pure 0) measurable_const P.A_mulVec_optSol trivial (fun _ _ _ ↦ trivial) hspec hk
  have ho0 := P.ssd_cesaroAvg0_expectedObj_le zero_lt_one one_lt_two hμ2_pos x₀
    (fun _ ↦ PMF.pure 0) measurable_const P.A_mulVec_optSol hk hconv
  have ho1 := P.ssd_cesaroAvg1_expectedObj_le zero_lt_one one_lt_two hμ2_pos x₀
    (fun _ ↦ PMF.pure 0) measurable_const P.A_mulVec_optSol hk hconv
  simp_rw [hobj, integral_const_mul] at ho0 ho1
  rw [show P.globalMu2 * matNormSq P.G (x₀ - P.optSol) / (2 * 1 * (k : ℝ) * (2 - 1)) =
      (1 / 2 : ℝ) * ((maxEigenvalueReal A / (k : ℝ)) * matNormSq 1 (x₀ - P.optSol)) by
    rw [hmu2, sdProblem_G]; ring] at ho0 ho1
  rw [show P.globalMu2 * matNormSq P.G (x₀ - P.optSol) /
        (1 * (k : ℝ) * minEigenvalueReal A * (2 - 1)) =
      (σ / (k : ℝ)) * matNormSq 1 (x₀ - P.optSol) by
    dsimp only [σ]; rw [hmu2, sdProblem_G, hsig]; ring, sdProblem_G] at hl0 hl1
  exact ⟨hl0, by linarith, hl1, by linarith⟩

/-- **Corollary 18 (`th:sd`), deterministic `sdIter` Cesàro `O(1/k)` convergence**:
evaluates `th_sd_cesaro_convergence` directly on `sdIter A b x₀`. -/
theorem th_sd_cesaro_iter {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t x₀ : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    let P := sdProblem hA b t; let σ := P.sigmaOf 0
    matNormSq 1 (cesaroAvg0 (sdIter A b x₀) k - P.optSol) ≤
        (σ / (k : ℝ)) * matNormSq 1 (x₀ - P.optSol) ∧
      matNormSq A (cesaroAvg0 (sdIter A b x₀) k - P.optSol) ≤
        (maxEigenvalueReal A / (k : ℝ)) * matNormSq 1 (x₀ - P.optSol) ∧
      matNormSq 1 (cesaroAvg1 (sdIter A b x₀) k - P.optSol) ≤
        (σ / (k : ℝ)) * matNormSq 1 (x₀ - P.optSol) ∧
      matNormSq A (cesaroAvg1 (sdIter A b x₀) k - P.optSol) ≤
        (maxEigenvalueReal A / (k : ℝ)) * matNormSq 1 (x₀ - P.optSol) := by
  simpa only [sdProblem_ssdTrajLaw_integral_eval hA b t x₀] using
    th_sd_cesaro_convergence hA b t x₀ hk

/-- **Counterexample to the literal Euclidean Kantorovich factor `((σ - 1) / (σ + 1))^2` in
Corollary 18 (`th:sd`)**: for `A = diag(1, 4), b = 0, x₀ = ![2, 1]`, `σ = 4` and
`9 / 5 < 585 / 289`. -/
theorem th_sd_euclidean_kantorovich_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef) (b t x₀ : Fin 2 → ℝ),
      let P := sdProblem hA b t
      let μ := P.ssdTrajLaw 1 x₀ (fun _ ↦ PMF.pure 0) measurable_const
      P.sigmaOf 0 = 4 ∧
      ((P.sigmaOf 0 - 1) / (P.sigmaOf 0 + 1)) ^ 2 * matNormSq 1 (x₀ - P.optSol) <
        matNormSq 1 (sdStep A b x₀ - P.optSol) ∧
      ((P.sigmaOf 0 - 1) / (P.sigmaOf 0 + 1)) ^ 2 * (∫ x, matNormSq 1 (x 0 - P.optSol) ∂μ) <
        ∫ x, matNormSq 1 (x 1 - P.optSol) ∂μ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hquad : ∀ v : Fin 2 → ℝ, v ⬝ᵥ (A *ᵥ v) = v 0 ^ 2 + 4 * v 1 ^ 2 := fun v ↦ by
    simp [A, dotProduct, mulVec, Fin.sum_univ_two]; ring
  have ⟨hmin, hmax⟩ := eigs_of_rayleigh_bounds hA.isHermitian (a := 1) (b := 4) ![1, 0] ![0, 1]
    (by simp [dotProduct]) (by rw [hquad]; norm_num) (by simp [dotProduct])
    (by rw [hquad]; norm_num)
    (fun v ↦ by rw [hquad]; simp only [dotProduct, Fin.sum_univ_two]; nlinarith [sq_nonneg (v 1)])
    (fun v ↦ by rw [hquad]; simp only [dotProduct, Fin.sum_univ_two]; nlinarith [sq_nonneg (v 0)])
  refine ⟨A, hA, 0, 0, ![2, 1], ?_⟩; dsimp only; set P := sdProblem hA 0 0
  have hopt : P.optSol = 0 := by rw [sdProblem_optSol, mulVec_zero]
  have hsig : P.sigmaOf 0 = 4 := by
    rw [(sdProblem_spectralConstants hA 0 0).2.2.1, hmax, hmin]; norm_num
  have hstep : sdStep A 0 ![2, 1] = ![24 / 17, -3 / 17] := by
    have hAx : A *ᵥ ![2, 1] - 0 = ![2, 4] := by ext i; fin_cases i <;> simp [A, mulVec, dotProduct]
    rw [sdStep_def, hAx, show (![2, 4] : Fin 2 → ℝ) ⬝ᵥ ![2, 4] = 20 by simp [dotProduct]; norm_num,
      show matNormSq A ![2, 4] = 68 by rw [matNormSq_def, hquad]; norm_num]
    ext i; fin_cases i <;> simp <;> norm_num
  have hn0 : matNormSq 1 ((![2, 1] : Fin 2 → ℝ) - P.optSol) = 5 := by
    rw [hopt, sub_zero, matNormSq_one]; simp [dotProduct]; norm_num
  have hn1 : matNormSq 1 (sdStep A 0 ![2, 1] - P.optSol) = 585 / 289 := by
    rw [hopt, sub_zero, hstep, matNormSq_one]; simp [dotProduct]; norm_num
  refine ⟨hsig, by rw [hsig, hn0, hn1]; norm_num, ?_⟩
  rw [sdProblem_ssdTrajLaw_integral_eval hA 0 0 ![2, 1],
    sdProblem_ssdTrajLaw_integral_eval hA 0 0 ![2, 1], sdIter_zero, sdIter_succ, sdIter_zero,
    hsig, hn0, hn1]; norm_num

/-- **Corollary 19 (`th:sd1`), repaired scale-invariant momentum Cesàro bound**:
wired from `ssdm_cesaro_convergence_constRule` at `ω = 1, rule = fun _ ↦ PMF.pure 0`. -/
theorem th_sd1_cesaro_convergence {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (b t x₀ : Fin n → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hstab : 1 + γ * (1 + (sdProblem hA b t).sigmaOf 0) < 2) {k : ℕ} (hk : 1 ≤ k) :
    let P := sdProblem hA b t; let σ := P.sigmaOf 0
    let μ := P.ssdmTrajLaw 1 γ x₀ (fun _ ↦ PMF.pure 0) measurable_const
    ∫ z, matNormSq A (ssdmCesaroAvg z k - P.optSol) ∂μ ≤
      (σ * minEigenvalueReal A * (1 - γ) ^ 2 * matNormSq 1 (x₀ - P.optSol) +
          γ * σ * matNormSq A (x₀ - P.optSol)) / ((k : ℝ) * (1 - γ * (1 + σ))) := by
  dsimp only; set P := sdProblem hA b t; set σ := P.sigmaOf 0
  have ⟨hmu1, hmu2, hsig, hmin_pos, _⟩ := sdProblem_spectralConstants hA b t
  have hbase := ssdm_cesaro_convergence_constRule P P.A_mulVec_optSol (hmu1 ▸ hmin_pos)
    (PMF.pure 0) x₀ zero_lt_one hγ0 hγ1 (by rwa [hmu1, hmu2, ← hsig]) hk
  have hobj : ∀ y : Fin n → ℝ,
      P.ruleObj (fun _ ↦ PMF.pure 0) y = (1 / 2 : ℝ) * matNormSq A (y - P.optSol) := fun y ↦ by
    rw [SketchProblem.ruleObj_apply, SketchProblem.expectedObj_def, Fin.sum_univ_one,
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul, sdProblem_sketchObj]
  simp_rw [hobj, integral_const_mul] at hbase
  have hmax : maxEigenvalueReal A = σ * minEigenvalueReal A := by
    dsimp only [σ]; rw [hsig, div_mul_cancel₀ _ hmin_pos.ne']
  rw [show (P.globalMu1Pos * P.globalMu2 * (1 - γ) ^ 2 * matNormSq P.G (x₀ - P.optSol) +
        2 * γ * 1 * P.globalMu2 * ((1 / 2 : ℝ) * matNormSq A (x₀ - P.optSol))) /
      (2 * 1 * (k : ℝ) * (2 * P.globalMu1Pos - γ * P.globalMu1Pos - γ * P.globalMu2 -
        1 * P.globalMu1Pos)) =
      (1 / 2 : ℝ) * ((σ * minEigenvalueReal A * (1 - γ) ^ 2 * matNormSq 1 (x₀ - P.optSol) +
          γ * σ * matNormSq A (x₀ - P.optSol)) / ((k : ℝ) * (1 - γ * (1 + σ)))) by
    rw [hmu1, hmu2, sdProblem_G, hmax]; field_simp [hmin_pos.ne']; ring] at hbase
  linarith

/-- **Counterexample to the literal Corollary 19 (`th:sd1`) statement**:
on `A = 4 • 1, b = 0, t = 0, γ = 0, k = 1, x₀ = ![1]`, all literal hypotheses hold (`σ = 1`,
`γ < (2 λ_max - 1) / ((1 + σ) λ_max) = 7 / 8`), yet `4 / 7 < 4`. -/
theorem th_sd1_literal_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (hA : A.PosDef) (b t x₀ : Fin 1 → ℝ) (γ : ℝ) (k : ℕ),
      let P := sdProblem hA b t; let σ := P.sigmaOf 0
      let μ := P.ssdmTrajLaw 1 γ x₀ (fun _ ↦ PMF.pure 0) measurable_const
      0 ≤ γ ∧ γ < 1 ∧ γ < (2 * maxEigenvalueReal A - 1) / ((1 + σ) * maxEigenvalueReal A) ∧
      1 ≤ k ∧ σ = 1 ∧
      (σ * minEigenvalueReal A * (1 - γ) ^ 2 * matNormSq 1 (x₀ - P.optSol) +
          γ * σ * ∫ z, matNormSq A ((z k).1 - P.optSol) ∂μ) /
        ((k : ℝ) * (2 * minEigenvalueReal A * σ - γ * minEigenvalueReal A * σ -
          γ * minEigenvalueReal A * σ ^ 2 - 1)) <
        ∫ z, matNormSq A (ssdmCesaroAvg z k - P.optSol) ∂μ := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hA : A.PosDef := by
    rw [show A = diagonal ![4] by ext i j; fin_cases i; fin_cases j; simp [A]]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i; norm_num
  have hquad : ∀ v : Fin 1 → ℝ, v ⬝ᵥ (A *ᵥ v) = 4 * (v ⬝ᵥ v) := fun v ↦ by
    simp [A, dotProduct, mulVec]; ring
  have ⟨hmin, hmax⟩ := eigs_of_rayleigh_bounds hA.isHermitian (a := 4) (b := 4) ![1] ![1]
    (by simp [dotProduct]) (by rw [hquad]; simp [dotProduct]) (by simp [dotProduct])
    (by rw [hquad]; simp [dotProduct]) (fun v ↦ by rw [hquad]) (fun v ↦ by rw [hquad])
  refine ⟨A, hA, 0, 0, ![1], 0, 1, le_rfl, zero_lt_one, ?_, le_rfl, ?_, ?_⟩
  · rw [(sdProblem_spectralConstants hA 0 0).2.2.1, hmin, hmax]; norm_num
  · rw [(sdProblem_spectralConstants hA 0 0).2.2.1, hmin, hmax]; norm_num
  · set P := sdProblem hA 0 0
    have hopt : P.optSol = 0 := by rw [sdProblem_optSol, mulVec_zero]
    have hsig : P.sigmaOf 0 = 1 := by
      rw [(sdProblem_spectralConstants hA 0 0).2.2.1, hmin, hmax]; norm_num
    simp only [ssdmCesaroAvg_one, hsig, hmin, hopt, sub_zero]
    rw [P.integral_zero_ssdmTrajLaw (ψ := fun s ↦ matNormSq A s.1),
      show matNormSq 1 (![1] : Fin 1 → ℝ) = 1 by simp [matNormSq_one, dotProduct],
      show matNormSq A (![1] : Fin 1 → ℝ) = 4 by rw [matNormSq_def, hquad]; simp [dotProduct]]
    norm_num

end SteepestDescent

section ConjugateGradient

/-- State triple `(x, u, p)` of Hestenes–Stiefel Conjugate Gradient (`x`, `u = b - A x`, `p`). -/
@[ext] structure CGIterate (n : ℕ) where
  /-- Current iterate `x_k ∈ ℝ^n`. -/
  x : Fin n → ℝ
  /-- Current residual `u_k = b - A x_k`. -/
  u : Fin n → ℝ
  /-- Current `A`-conjugate search direction `p_k`. -/
  p : Fin n → ℝ

/-- Hestenes–Stiefel CG step size `α(s) = (u ⬝ᵥ u) / ‖p‖_A^2` (guarded to `0` at `u = 0`). -/
noncomputable def cgAlpha {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : CGIterate n) : ℝ :=
  if s.u = 0 then 0 else (s.u ⬝ᵥ s.u) / matNormSq A s.p
/-- Definitional unfolding of `cgAlpha`. -/
theorem cgAlpha_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : CGIterate n) :
    cgAlpha A s = if s.u = 0 then 0 else (s.u ⬝ᵥ s.u) / matNormSq A s.p := by rfl

/-- Hestenes–Stiefel CG momentum weight `β(s) = ‖u'‖^2 / ‖u‖^2` (`u' = u - α(s) A p`). -/
noncomputable def cgBeta {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : CGIterate n) : ℝ :=
  if s.u = 0 then 0 else
    let uNext := s.u - cgAlpha A s • (A *ᵥ s.p); (uNext ⬝ᵥ uNext) / (s.u ⬝ᵥ s.u)
/-- Definitional unfolding of `cgBeta`. -/
theorem cgBeta_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : CGIterate n) :
    cgBeta A s = if s.u = 0 then 0 else
      let uNext := s.u - cgAlpha A s • (A *ᵥ s.p); (uNext ⬝ᵥ uNext) / (s.u ⬝ᵥ s.u) := by rfl

/-- Single Hestenes–Stiefel Conjugate Gradient update. -/
noncomputable def cgStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : CGIterate n) :
    CGIterate n where
  x := s.x + cgAlpha A s • s.p; u := s.u - cgAlpha A s • (A *ᵥ s.p)
  p := (s.u - cgAlpha A s • (A *ᵥ s.p)) + cgBeta A s • s.p
/-- Definitional unfolding of `cgStep`. -/
theorem cgStep_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : CGIterate n) :
    cgStep A s = ⟨s.x + cgAlpha A s • s.p, s.u - cgAlpha A s • (A *ᵥ s.p),
      (s.u - cgAlpha A s • (A *ᵥ s.p)) + cgBeta A s • s.p⟩ := by rfl

/-- Conjugate Gradient iterate sequence `(x_k, u_k, p_k)` from `x₀`, `u₀ = p₀ = b - A x₀`. -/
noncomputable def cgSeq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ) :
    ℕ → CGIterate n
  | 0 => ⟨x₀, b - A *ᵥ x₀, b - A *ᵥ x₀⟩
  | k + 1 => cgStep A (cgSeq A b x₀ k)
/-- Initial state of `cgSeq` at `k = 0`. -/
@[simp] theorem cgSeq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ) :
    cgSeq A b x₀ 0 = ⟨x₀, b - A *ᵥ x₀, b - A *ᵥ x₀⟩ := by rfl
/-- Recursive step of `cgSeq` at `k + 1`. -/
@[simp] theorem cgSeq_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ) (k : ℕ) :
    cgSeq A b x₀ (k + 1) = cgStep A (cgSeq A b x₀ k) := by rfl

/-- Residual identity `u_k = b - A x_k` for all `k : ℕ`. -/
theorem cg_residual_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ) (k : ℕ) :
    (cgSeq A b x₀ k).u = b - A *ᵥ (cgSeq A b x₀ k).x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cgSeq_succ, cgStep_def]; dsimp only; rw [ih, mulVec_add, mulVec_smul]; abel

private theorem cg_u_eq_zero_of_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ) :
    ∀ {j k : ℕ}, j ≤ k → (cgSeq A b x₀ j).u = 0 → (cgSeq A b x₀ k).u = 0 := by
  intro j k hjk hj; induction hjk with
  | refl => exact hj
  | @step _ _ ih =>
      rw [cgSeq_succ, cgStep_def]; dsimp only; rw [ih, cgAlpha_def, ite_eq_left ih]; simp

private lemma cg_A_mulVec_p {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ) {j : ℕ}
    (hα : cgAlpha A (cgSeq A b x₀ j) ≠ 0) :
    A *ᵥ (cgSeq A b x₀ j).p =
      (cgAlpha A (cgSeq A b x₀ j))⁻¹ • ((cgSeq A b x₀ j).u - (cgSeq A b x₀ (j + 1)).u) := by
  have hdiff : (cgSeq A b x₀ j).u - (cgSeq A b x₀ (j + 1)).u =
      cgAlpha A (cgSeq A b x₀ j) • (A *ᵥ (cgSeq A b x₀ j).p) := by
    rw [cgSeq_succ, cgStep_def]; dsimp only; abel
  rw [hdiff, smul_smul, inv_mul_cancel₀ hα, one_smul]

/-- **CG orthogonality and `A`-conjugacy**: `(∀ j < k, u_j ⬝ᵥ u_k = 0 ∧ p_j ⬝ᵥ A p_k = 0)`,
`p_k ⬝ᵥ u_k = u_k ⬝ᵥ u_k`, and `(∀ j < k, p_j ⬝ᵥ u_k = 0)`. -/
theorem cg_orthogonality_conjugacy {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b x₀ : Fin n → ℝ) (k : ℕ) :
    (∀ j < k, (cgSeq A b x₀ j).u ⬝ᵥ (cgSeq A b x₀ k).u = 0 ∧
        (cgSeq A b x₀ j).p ⬝ᵥ (A *ᵥ (cgSeq A b x₀ k).p) = 0) ∧
      (cgSeq A b x₀ k).p ⬝ᵥ (cgSeq A b x₀ k).u = (cgSeq A b x₀ k).u ⬝ᵥ (cgSeq A b x₀ k).u ∧
      (∀ j < k, (cgSeq A b x₀ j).p ⬝ᵥ (cgSeq A b x₀ k).u = 0) := by
  let c := cgSeq A b x₀
  suffices hprefix : ∀ k m : ℕ, m ≤ k →
      (∀ j < m, (c j).u ⬝ᵥ (c m).u = 0 ∧ (c j).p ⬝ᵥ (A *ᵥ (c m).p) = 0) ∧
        (c m).p ⬝ᵥ (c m).u = (c m).u ⬝ᵥ (c m).u ∧ (∀ j < m, (c j).p ⬝ᵥ (c m).u = 0) from
    hprefix k k le_rfl
  intro k; induction k with
  | zero =>
    intro m hm; obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    exact ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _), rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro m hm; rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · exact ih m (Nat.lt_succ_iff.mp hlt)
    · by_cases hu0 : (c k).u = 0
      · have hu1 : (c (k + 1)).u = 0 := cg_u_eq_zero_of_le A b x₀ (Nat.le_succ k) hu0
        have hp1 : (c (k + 1)).p = 0 := by
          dsimp only [c]; rw [cgSeq_succ, cgStep_def]; dsimp only
          rw [cgAlpha_def, cgBeta_def, ite_eq_left hu0, ite_eq_left hu0, hu0]; simp
        exact ⟨fun _ _ ↦ ⟨by rw [hu1, dotProduct_zero], by rw [hp1, mulVec_zero, dotProduct_zero]⟩,
          by rw [hu1, hp1, dotProduct_zero], fun _ _ ↦ by rw [hu1, dotProduct_zero]⟩
      · have hpk : ∀ j ≤ k, (c j).u ≠ 0 ∧ (c j).p ≠ 0 ∧ 0 < matNormSq A (c j).p ∧
            0 < cgAlpha A (c j) := fun j hj ↦ by
          have huj : (c j).u ≠ 0 := fun h0 ↦ hu0 (cg_u_eq_zero_of_le A b x₀ hj h0)
          have hpj : (c j).p ≠ 0 := fun h0 ↦ by
            have hd := (ih j hj).2.1; rw [h0, zero_dotProduct] at hd
            linarith [dotProduct_self_pos_of_ne_zero huj]
          have hpA := matNormSq_pos_of_posDef hA hpj
          exact ⟨huj, hpj, hpA, by
            rw [cgAlpha_def, ite_eq_right huj]
            exact div_pos (dotProduct_self_pos_of_ne_zero huj) hpA⟩
        have hp_u_succ : ∀ j < k + 1, (c j).p ⬝ᵥ (c (k + 1)).u = 0 := fun j hj ↦ by
          rw [show (c (k + 1)).u = (c k).u - cgAlpha A (c k) • (A *ᵥ (c k).p) from rfl,
            dotProduct_sub, dotProduct_smul, smul_eq_mul]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | rfl
          · rw [(ih k le_rfl).2.2 j hjk, (ih k le_rfl).1 j hjk |>.2, mul_zero, sub_zero]
          · change (c j).p ⬝ᵥ (c j).u - cgAlpha A (c j) * matNormSq A (c j).p = 0
            rw [(ih j le_rfl).2.1, cgAlpha_def, ite_eq_right hu0,
              div_mul_cancel₀ _ (hpk j le_rfl).2.2.1.ne', sub_self]
        have hu_u_succ : ∀ j < k + 1, (c j).u ⬝ᵥ (c (k + 1)).u = 0 := fun j hj ↦ by
          cases j with
          | zero => exact hp_u_succ 0 hj
          | succ m =>
            have hd : (c (m + 1)).u = (c (m + 1)).p - cgBeta A (c m) • (c m).p := by
              dsimp only [c]; rw [cgSeq_succ, cgStep_def]; dsimp only; abel
            rw [hd, sub_dotProduct, smul_dotProduct, smul_eq_mul, hp_u_succ (m + 1) hj,
              hp_u_succ m (Nat.lt_trans (Nat.lt_succ_self m) hj), mul_zero, sub_zero]
        have hp_u_self : (c (k + 1)).p ⬝ᵥ (c (k + 1)).u = (c (k + 1)).u ⬝ᵥ (c (k + 1)).u := by
          rw [show (c (k + 1)).p = (c (k + 1)).u + cgBeta A (c k) • (c k).p from rfl,
            add_dotProduct, smul_dotProduct, smul_eq_mul, hp_u_succ k (Nat.lt_succ_self k),
            mul_zero, add_zero]
        have hp_Ap_succ : ∀ j < k + 1, (c j).p ⬝ᵥ (A *ᵥ (c (k + 1)).p) = 0 := fun j hj ↦ by
          have hj_le := Nat.lt_succ_iff.mp hj
          rw [show (c (k + 1)).p = (c (k + 1)).u + cgBeta A (c k) • (c k).p from rfl,
            Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
            symm_dotProduct_mulVec_comm hA.isHermitian.isSymm, dotProduct_comm,
            cg_A_mulVec_p A b x₀ (hpk j hj_le).2.2.2.ne', smul_dotProduct, sub_dotProduct,
            smul_eq_mul]
          rcases Nat.lt_or_eq_of_le hj_le with hjk | rfl
          · rw [hu_u_succ j hj, hu_u_succ (j + 1) (Nat.succ_lt_succ hjk), sub_zero, mul_zero,
              (ih k le_rfl).1 j hjk |>.2, mul_zero, add_zero]
          · have hα : cgAlpha A (c j) = ((c j).u ⬝ᵥ (c j).u) / matNormSq A (c j).p := by
              rw [cgAlpha_def, ite_eq_right hu0]
            have hβ : cgBeta A (c j) = ((c (j + 1)).u ⬝ᵥ (c (j + 1)).u) / ((c j).u ⬝ᵥ (c j).u) :=
              by rw [cgBeta_def, ite_eq_right hu0]; rfl
            rw [hu_u_succ j (Nat.lt_succ_self j), zero_sub, mul_neg, hα, inv_div, hβ]
            change -((matNormSq A (c j).p / ((c j).u ⬝ᵥ (c j).u)) * _) +
              (_ / ((c j).u ⬝ᵥ (c j).u)) * matNormSq A (c j).p = 0
            field_simp [(dotProduct_self_pos_of_ne_zero hu0).ne']; ring
        exact ⟨fun j hj ↦ ⟨hu_u_succ j hj, hp_Ap_succ j hj⟩, hp_u_self, hp_u_succ⟩

/-- Whenever `u_k ≠ 0`, `p_k ≠ 0`, `‖p_k‖_A^2 > 0`, and `α_k > 0`. -/
theorem cg_dir_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b x₀ : Fin n → ℝ) {k : ℕ} (hu : (cgSeq A b x₀ k).u ≠ 0) :
    (cgSeq A b x₀ k).p ≠ 0 ∧ 0 < matNormSq A (cgSeq A b x₀ k).p ∧
      0 < cgAlpha A (cgSeq A b x₀ k) := by
  have hp_ne : (cgSeq A b x₀ k).p ≠ 0 := fun h0 ↦ by
    have hdot := (cg_orthogonality_conjugacy hA b x₀ k).2.1
    rw [h0, zero_dotProduct] at hdot; linarith [dotProduct_self_pos_of_ne_zero hu]
  have hpA := matNormSq_pos_of_posDef hA hp_ne
  exact ⟨hp_ne, hpA, by
    rw [cgAlpha_def, ite_eq_right hu]; exact div_pos (dotProduct_self_pos_of_ne_zero hu) hpA⟩

/-- **CG formulas (`conjugate`, eqs. `(13)–(14)`)**:
when `u_k ≠ 0`, `α_k = (p_k ⬝ᵥ u_k) / ‖p_k‖_A^2 = ‖u_k‖^2 / ‖p_k‖_A^2` and
`β_k = -(p_k ⬝ᵥ A u_{k+1}) / ‖p_k‖_A^2 = ‖u_{k+1}‖^2 / ‖u_k‖^2`. -/
theorem cg_formula_identities {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b x₀ : Fin n → ℝ) {k : ℕ} (hu : (cgSeq A b x₀ k).u ≠ 0) :
    cgAlpha A (cgSeq A b x₀ k) =
        ((cgSeq A b x₀ k).p ⬝ᵥ (cgSeq A b x₀ k).u) / matNormSq A (cgSeq A b x₀ k).p ∧
      cgAlpha A (cgSeq A b x₀ k) =
        ((cgSeq A b x₀ k).u ⬝ᵥ (cgSeq A b x₀ k).u) / matNormSq A (cgSeq A b x₀ k).p ∧
      cgBeta A (cgSeq A b x₀ k) =
        -((cgSeq A b x₀ k).p ⬝ᵥ (A *ᵥ (cgSeq A b x₀ (k + 1)).u)) /
          matNormSq A (cgSeq A b x₀ k).p ∧
      cgBeta A (cgSeq A b x₀ k) =
        ((cgSeq A b x₀ (k + 1)).u ⬝ᵥ (cgSeq A b x₀ (k + 1)).u) /
          ((cgSeq A b x₀ k).u ⬝ᵥ (cgSeq A b x₀ k).u) := by
  let c := cgSeq A b x₀; have ⟨_, hpA_pos, hα_pos⟩ := cg_dir_ne_zero hA b x₀ hu
  have hα : cgAlpha A (c k) = ((c k).u ⬝ᵥ (c k).u) / matNormSq A (c k).p := by
    rw [cgAlpha_def, ite_eq_right hu]
  have hβ : cgBeta A (c k) = ((c (k + 1)).u ⬝ᵥ (c (k + 1)).u) / ((c k).u ⬝ᵥ (c k).u) := by
    rw [cgBeta_def, ite_eq_right hu]; rfl
  have hβ_alt : cgBeta A (c k) = -((c k).p ⬝ᵥ (A *ᵥ (c (k + 1)).u)) / matNormSq A (c k).p := by
    have hdot : (c k).p ⬝ᵥ (A *ᵥ (c (k + 1)).u) =
        (cgAlpha A (c k))⁻¹ * ((c k).u ⬝ᵥ (c (k + 1)).u - (c (k + 1)).u ⬝ᵥ (c (k + 1)).u) := by
      rw [symm_dotProduct_mulVec_comm hA.isHermitian.isSymm, dotProduct_comm,
        cg_A_mulVec_p A b x₀ hα_pos.ne', smul_dotProduct, sub_dotProduct, smul_eq_mul]
    rw [hdot, ((cg_orthogonality_conjugacy hA b x₀ (k + 1)).1 k (Nat.lt_succ_self k)).1,
      zero_sub, mul_neg, hα, inv_div, hβ]
    dsimp only [c]; field_simp [(dotProduct_self_pos_of_ne_zero hu).ne', hpA_pos.ne']
  exact ⟨by rw [hα, (cg_orthogonality_conjugacy hA b x₀ k).2.1], hα, hβ_alt, hβ⟩

/-- **Remark 2 heavy-ball momentum rewrite**: for `k ≥ 1`, when `u_{k-1} ≠ 0`,
`x_k - x_{k-1} = α_{k-1} p_{k-1}` and
`x_{k+1} = x_k - α_k ∇^G f_0(x_k) + (α_k β_{k-1} / α_{k-1})(x_k - x_{k-1})`. -/
theorem cg_heavy_ball_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b t x₀ : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) (huPrev : (cgSeq A b x₀ (k - 1)).u ≠ 0) :
    (cgSeq A b x₀ k).x - (cgSeq A b x₀ (k - 1)).x =
        cgAlpha A (cgSeq A b x₀ (k - 1)) • (cgSeq A b x₀ (k - 1)).p ∧
      (cgSeq A b x₀ (k + 1)).x =
        (cgSeq A b x₀ k).x - cgAlpha A (cgSeq A b x₀ k) •
            (sdProblem hA b t).sketchGradG 0 (cgSeq A b x₀ k).x +
          (cgAlpha A (cgSeq A b x₀ k) * cgBeta A (cgSeq A b x₀ (k - 1)) /
            cgAlpha A (cgSeq A b x₀ (k - 1))) •
            ((cgSeq A b x₀ k).x - (cgSeq A b x₀ (k - 1)).x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at huPrev ⊢
  have hα_pos := (cg_dir_ne_zero hA b x₀ huPrev).2.2
  have hdiff : (cgSeq A b x₀ (m + 1)).x - (cgSeq A b x₀ m).x =
      cgAlpha A (cgSeq A b x₀ m) • (cgSeq A b x₀ m).p := by
    rw [cgSeq_succ, cgStep_def]; dsimp only; abel
  have hgrad : (sdProblem hA b t).sketchGradG 0 (cgSeq A b x₀ (m + 1)).x =
      -(cgSeq A b x₀ (m + 1)).u := by rw [sdProblem_sketchGradG, cg_residual_eq]; abel
  refine ⟨hdiff, ?_⟩
  rw [cgSeq_succ, cgStep_def,
    show (cgSeq A b x₀ (m + 1)).p =
      (cgSeq A b x₀ (m + 1)).u + cgBeta A (cgSeq A b x₀ m) • (cgSeq A b x₀ m).p from rfl,
    hdiff, hgrad, smul_neg, sub_neg_eq_add, smul_add, smul_smul, smul_smul, add_assoc]
  field_simp [hα_pos.ne']

/-- **Step-size distinction counterexample for Remark 2**:
on `A = diag(1, 2)`, `b = 0`, `x₀ = ![1, 1]`, at `k = 1`, `α₁^{CG} = 9 / 10 ≠ 5 / 6 = α₀(x₁)`. -/
theorem cg_stepsize_ne_ssdStepsize_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef) (b t x₀ : Fin 2 → ℝ),
      let s1 := cgSeq A b x₀ 1
      cgAlpha A s1 = 9 / 10 ∧ (sdProblem hA b t).ssdStepsize 0 s1.x = 5 / 6 ∧
      cgAlpha A s1 ≠ (sdProblem hA b t).ssdStepsize 0 s1.x := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hquad : ∀ v : Fin 2 → ℝ, matNormSq A v = v 0 ^ 2 + 2 * v 1 ^ 2 := fun v ↦ by
    simp [A, matNormSq_def, dotProduct, mulVec, Fin.sum_univ_two]; ring
  have hAv : ∀ v : Fin 2 → ℝ, A *ᵥ v = ![v 0, 2 * v 1] := fun v ↦ by
    ext i; fin_cases i <;> simp [A, mulVec, dotProduct]
  refine ⟨A, hA, 0, 0, ![1, 1], ?_⟩; dsimp only; let c := cgSeq A 0 ![1, 1]
  have hu0 : (c 0).u = ![-1, -2] := by
    dsimp only [c]; rw [cgSeq_zero]; simp only; rw [hAv]; ext i; fin_cases i <;> simp
  have hu0_ne : (c 0).u ≠ 0 := fun h ↦ by have := congrFun (h ▸ hu0) 0; norm_num at this
  have hα0 : cgAlpha A (c 0) = 5 / 9 := by
    rw [cgAlpha_def, ite_eq_right hu0_ne, show (c 0).p = (c 0).u from rfl, hu0, hquad]
    simp [dotProduct]; norm_num
  have huN : (c 0).u - cgAlpha A (c 0) • (A *ᵥ (c 0).p) = ![-4 / 9, 2 / 9] := by
    rw [show (c 0).p = (c 0).u from rfl, hu0, hα0, hAv]; ext i; fin_cases i <;> simp <;> norm_num
  have hβ0 : cgBeta A (c 0) = 4 / 81 := by
    rw [cgBeta_def, ite_eq_right hu0_ne]; dsimp only; rw [huN, hu0]; simp [dotProduct]; norm_num
  have hs1 : c 1 = ⟨![4 / 9, -1 / 9], ![-4 / 9, 2 / 9], ![-40 / 81, 10 / 81]⟩ := by
    dsimp only [c]; rw [cgSeq_succ, cgStep_def]; ext i
    · dsimp only; rw [show (cgSeq A 0 ![1, 1] 0).x = ![1, 1] from rfl,
        show (cgSeq A 0 ![1, 1] 0).p = (c 0).u from rfl, hu0, hα0]
      fin_cases i <;> simp <;> norm_num
    · exact congrFun huN i
    · dsimp only; rw [huN, hβ0, show (c 0).p = (c 0).u from rfl, hu0]
      fin_cases i <;> simp <;> norm_num
  have hu1_ne : (c 1).u ≠ 0 :=
    fun h ↦ by have := congrFun (h ▸ congrArg CGIterate.u hs1) 0; norm_num at this
  have hα1 : cgAlpha A (c 1) = 9 / 10 := by
    rw [cgAlpha_def, ite_eq_right hu1_ne, hs1, hquad]; simp [dotProduct]; norm_num
  have hr1 : A *ᵥ (c 1).x - 0 = ![4 / 9, -2 / 9] := by
    rw [hs1, hAv]; ext i; fin_cases i <;> [simp; (simp; norm_num)]
  have hssd1 : (sdProblem hA 0 0).ssdStepsize 0 (c 1).x = 5 / 6 := by
    rw [sdProblem_ssdStepsize hA 0 0 (fun h ↦ by have := congrFun (h ▸ hr1) 0; norm_num at this),
      hr1, hquad]; simp [dotProduct]; norm_num
  exact ⟨hα1, hssd1, by rw [hα1, hssd1]; norm_num⟩

end ConjugateGradient

end Papers.arxiv_2012_13087
