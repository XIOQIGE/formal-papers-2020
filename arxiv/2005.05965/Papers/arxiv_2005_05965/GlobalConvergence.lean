module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Jia-hui Lv, Geng Sun,
   "Continuation Method with the Trusty Time-stepping Scheme for Linearly Constrained
   Optimization with Noisy Data", arXiv:2005.05965v3, https://arxiv.org/abs/2005.05965. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2005_05965.PtctrAlgorithm

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Global Convergence Analysis of the Ptctr Method (`arXiv:2005.05965v3`)

Formalization of Section 3 (Algorithm Analysis, Lemma 2 and Theorem 1) of
Xin-long Luo, Jia-hui Lv, and Geng Sun, *Continuation Method with the Trusty Time-stepping Scheme
for Linearly Constrained Optimization with Noisy Data*
(`ptctr_bold.tex`).

1. **Constrained sublevel set and compactness (Eq. (53), Eq. (58))**:
   `constrainedSublevelSet`, `isClosed_constrainedSublevelSet`, `isCompact_constrainedSublevelSet`,
   `projectReduced_eq_self_of_isFeasible`, `ptctrSeq_mem_constrainedSublevelSet`, and uniform
   bounds on `prob.f`, `∇ prob.f`, and `Optimization.gradHessian prob.f` over compact constrained
   sublevel sets (`exists_grad_gradHessian_obj_bounds_of_isCompact`).
2. **Positive-definiteness threshold and step norm (Eq. (59)–Eq. (67))**:
   `ptctrPDCond_of_lt_inv_two_mul`, `norm_ptctrSearchDir_le`, and `norm_proj_ptctrSearchDir_le`.
3. **Taylor model error and ratio accuracy (Eq. (62)–Eq. (68))**:
   `abs_actual_sub_predicted_le`, `abs_ptctrStepRatio_sub_one_le_eta1`, and
   `abs_ptctrStepRatio_sub_one_le_eta1_of_dt_le`.
4. **Uniform lower bound on time-stepping sizes (Lemma 2)**:
   `ptctr_dt_lower_bound`.
5. **Global first-order convergence (Theorem 1)**:
   `ptctr_liminf_norm_pg_le_eps` and `ptctr_liminf_norm_pg_eq_zero`.

## Main declarations

- `Papers.arxiv_2005_05965.constrainedSublevelSet`, `constrainedSublevelSet_def`,
  `mem_constrainedSublevelSet_iff`, `isClosed_constrainedSublevelSet`,
  `isCompact_constrainedSublevelSet`, `projectReduced_eq_self_of_isFeasible`,
  `ptctrSeq_mem_constrainedSublevelSet`.
- `Papers.arxiv_2005_05965.ptctrPDCond_of_lt_inv_two_mul`, `norm_ptctrSearchDir_le`,
  `norm_proj_ptctrSearchDir_le`, `abs_actual_sub_predicted_le`,
  `abs_ptctrStepRatio_sub_one_le_eta1`, `abs_ptctrStepRatio_sub_one_le_eta1_of_dt_le`.
- `Papers.arxiv_2005_05965.ptctr_dt_lower_bound` (Lemma 2).
- `Papers.arxiv_2005_05965.ptctr_liminf_norm_pg_le_eps`,
  `Papers.arxiv_2005_05965.ptctr_liminf_norm_pg_eq_zero` (Theorem 1).

## Source correspondence

- `ptctr_bold.tex` (`arXiv:2005.05965v3`, Section 3, lines 912–1184):
  - Eqs. (53), (58): `constrainedSublevelSet`,
    `isCompact_constrainedSublevelSet`, `ptctrSeq_mem_constrainedSublevelSet`,
    `exists_grad_gradHessian_obj_bounds_of_isCompact`.
  - Eqs. (59)–(67): `ptctrPDCond_of_lt_inv_two_mul`,
    `norm_ptctrSearchDir_le`, `norm_proj_ptctrSearchDir_le`.
  - Eqs. (62)–(68): `abs_actual_sub_predicted_le`,
    `abs_ptctrStepRatio_sub_one_le_eta1`, `abs_ptctrStepRatio_sub_one_le_eta1_of_dt_le`.
  - Lemma 2 (Eq. (57)): `ptctr_dt_lower_bound`.
  - Theorem 1 (Eqs. (69)–(79)): `ptctr_liminf_norm_pg_le_eps`,
    `ptctr_liminf_norm_pg_eq_zero`.
-/

@[expose] public section

open Filter Matrix Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2005_05965

/-! ### 1. Constrained Sublevel Set and Compactness Bounds (Eq. (53), Eq. (58)) -/

section SublevelSet

/-- Constrained sublevel set `S_f = {x ∈ ℝⁿ | f(x) ≤ f(x₀) ∧ A x = b}` (Eq. (53)). -/
def constrainedSublevelSet {m n : ℕ} (prob : LinearEqProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | prob.f x ≤ prob.f x₀ ∧ prob.IsFeasible x}

/-- Definitional unfolding of `constrainedSublevelSet`. -/
theorem constrainedSublevelSet_def {m n : ℕ} (prob : LinearEqProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    constrainedSublevelSet prob x₀ = {x | prob.f x ≤ prob.f x₀ ∧ prob.IsFeasible x} := rfl

/-- Membership characterization for `constrainedSublevelSet`. -/
@[simp, grind =]
theorem mem_constrainedSublevelSet_iff {m n : ℕ} (prob : LinearEqProblem m n)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    x ∈ constrainedSublevelSet prob x₀ ↔ prob.f x ≤ prob.f x₀ ∧ prob.IsFeasible x := Iff.rfl

/-- Every feasible point `x₀` belongs to `constrainedSublevelSet prob x₀`. -/
theorem self_mem_constrainedSublevelSet {m n : ℕ} {prob : LinearEqProblem m n}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx0 : prob.IsFeasible x₀) :
    x₀ ∈ constrainedSublevelSet prob x₀ :=
  ⟨le_rfl, hx0⟩

/-- When `prob.f` is continuous, `constrainedSublevelSet prob x₀` is closed. -/
theorem isClosed_constrainedSublevelSet {m n : ℕ} {prob : LinearEqProblem m n}
    (hf : Continuous prob.f) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsClosed (constrainedSublevelSet prob x₀) := by
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin n) | prob.f x ≤ prob.f x₀} :=
    isClosed_le hf continuous_const
  have h2 : IsClosed {x : EuclideanSpace ℝ (Fin n) | prob.IsFeasible x} := by
    simp only [LinearEqProblem.isFeasible_def]
    exact isClosed_eq prob.A.toEuclideanLin.toContinuousLinearMap.continuous continuous_const
  exact h1.inter h2

/-- When `prob.f` is continuous and `constrainedSublevelSet prob x₀` is bounded, it is compact. -/
theorem isCompact_constrainedSublevelSet {m n : ℕ} {prob : LinearEqProblem m n}
    (hf : Continuous prob.f) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hbdd : Bornology.IsBounded (constrainedSublevelSet prob x₀)) :
    IsCompact (constrainedSublevelSet prob x₀) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_constrainedSublevelSet hf x₀) hbdd

/-- Under `FullRowRank A`, projecting an already-feasible point `x₀` (`A x₀ = b`) via
`projectReduced A b x₀` returns `x₀` unchanged. -/
theorem projectReduced_eq_self_of_isFeasible {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hFull : FullRowRank A) {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx0 : A.toEuclideanLin x₀ = b) :
    projectReduced A b x₀ = x₀ := by
  rw [projectReduced_eq_projectToAffine ((fullRowRank_iff A).mp hFull), projectToAffine_def,
    hx0, sub_self, map_zero, add_zero]

/-- Under `params.Admissible`, `FullRowRank prob.A`, and feasible initial point `x₀`, every
iterate `(ptctrSeq params prob x₀ k).x` remains inside `constrainedSublevelSet prob x₀`. -/
theorem ptctrSeq_mem_constrainedSublevelSet {m n : ℕ} {params : PtctrParams}
    (hadm : params.Admissible) {prob : LinearEqProblem m n} (hFull : FullRowRank prob.A)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx0 : prob.IsFeasible x₀) (k : ℕ) :
    (ptctrSeq params prob x₀ k).x ∈ constrainedSublevelSet prob x₀ := by
  have hx0_eq : prob.A.toEuclideanLin x₀ = prob.b :=
    (LinearEqProblem.isFeasible_iff prob x₀).mp hx0
  have hred : projectReduced prob.A prob.b x₀ = x₀ :=
    projectReduced_eq_self_of_isFeasible hFull hx0_eq
  refine ⟨?_, ptctrSeq_isFeasible_of_consistent params prob x₀ ⟨x₀, hx0⟩ k⟩
  have hle := ptctrSeq_obj_le_init hadm prob x₀ k
  rwa [hred] at hle

/-- On any compact set `S`, a `C²` function `f : EuclideanSpace ℝ (Fin n) → ℝ` admits positive
upper bounds `Mg, MG > 0` on `‖∇ f x‖` and `‖Optimization.gradHessian f x‖`, as well as a finite
lower bound `fMin ≤ f x` (Eq. (58)). -/
theorem exists_grad_gradHessian_obj_bounds_of_isCompact {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) :
    ∃ (Mg MG fMin : ℝ), 0 < Mg ∧ 0 < MG ∧
      ∀ x ∈ S, ‖∇ f x‖ ≤ Mg ∧ ‖Optimization.gradHessian f x‖ ≤ MG ∧ fMin ≤ f x := by
  have hgrad_cont : Continuous (gradient f) := by
    have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
    have hdual : Continuous (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous
    exact hdual.comp hfd
  have hfd2_cont : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    ((contDiff_succ_iff_fderiv.mp hf).2.2).continuous_fderiv one_ne_zero
  obtain ⟨Mg₀, hMg₀⟩ := hS.exists_bound_of_continuousOn hgrad_cont.continuousOn
  obtain ⟨MG₀, hMG₀⟩ := hS.exists_bound_of_continuousOn hfd2_cont.continuousOn
  obtain ⟨Mf₀, hMf₀⟩ := hS.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨max Mg₀ 1, max MG₀ 1, -max Mf₀ 0, by positivity, by positivity, fun x hx ↦ ?_⟩
  have hGH : ‖Optimization.gradHessian f x‖ ≤ max MG₀ 1 := by
    rw [Optimization.norm_gradHessian_eq_norm_fderiv_fderiv]
    exact (hMG₀ x hx).trans (le_max_left _ _)
  refine ⟨(hMg₀ x hx).trans (le_max_left _ _), hGH, ?_⟩
  have hfx : |f x| ≤ max Mf₀ 0 := (hMf₀ x hx).trans (le_max_left _ _)
  linarith [neg_abs_le (f x)]

end SublevelSet

/-! ### 2. Positive-Definiteness Threshold and Step Norm (Eq. (59)–Eq. (67)) -/

section StepBound

private lemma posDef_of_isSymm_of_rayleigh_pos {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) {c : ℝ} (hc : 0 < c)
    (hray : ∀ u : EuclideanSpace ℝ (Fin n), c * ‖u‖ ^ 2 ≤ ⟪u, H.toEuclideanLin u⟫_ℝ) :
    H.PosDef := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hH,
      fun v hv ↦ False.elim (hv (Subsingleton.elim _ _))⟩
  · have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hHerm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
    have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
    set b := hT.eigenvectorBasis finrank_euclideanSpace
    let idx₀ : Fin (Fintype.card (Fin n)) :=
      ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hv_norm : ‖b idx₀‖ = 1 := b.orthonormal.1 idx₀
    have hHv : H.toEuclideanLin (b idx₀) = hHerm.eigenvalues₀ idx₀ • b idx₀ :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace idx₀
    have hquad : ⟪b idx₀, H.toEuclideanLin (b idx₀)⟫_ℝ = hHerm.eigenvalues₀ idx₀ := by
      rw [hHv, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    have hlow := hray (b idx₀)
    rw [hv_norm, one_pow, mul_one, hquad] at hlow
    exact hHerm.posDef_of_eigenvalues₀_last_pos (hc.trans_le hlow)

private lemma l2_opNorm_one_le {n : ℕ} :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp

/-- When `B` is symmetric with `‖B‖ ≤ MB`, `0 < MB`, `0 < dt`, and `dt < 1 / (2 * MB)`, both
`(1 / dt) I + B - Pᵀ B P` and `(1 / dt) I + B` are positive definite (`PtctrPDCond A dt B`,
Eq. (59)–Eq. (61)). -/
theorem ptctrPDCond_of_lt_inv_two_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) {MB dt : ℝ}
    (hMB : 0 < MB) (hB_norm : ‖B‖ ≤ MB) (hdt : 0 < dt) (hdt_lt : dt < 1 / (2 * MB)) :
    PtctrPDCond A dt B := by
  have hprod_lt : dt * (2 * MB) < 1 := (lt_div_iff₀ (by positivity)).mp hdt_lt
  have hτ_gt : 2 * MB < 1 / dt := (lt_div_iff₀' hdt).mpr hprod_lt
  have hP_symm : (projMatrix A).IsSymm := (isHermitian_projMatrix A).isSymm
  have hP_norm : ‖projMatrix A‖ ≤ 1 := l2_opNorm_projMatrix_le_one A
  have hH1_symm : (ptctrSubMatrix dt B).IsSymm := by
    rw [ptctrSubMatrix_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_one, hB.eq]
  have hH2_symm : (ptctrProjSubMatrix A dt B).IsSymm := by
    rw [ptctrProjSubMatrix_def, Matrix.IsSymm, Matrix.transpose_sub, hH1_symm.eq,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB.eq,
      ← Matrix.mul_assoc]
  have hB_quad : ∀ u : EuclideanSpace ℝ (Fin n),
      -(MB * ‖u‖ ^ 2) ≤ ⟪u, B.toEuclideanLin u⟫_ℝ := by
    intro u
    have hcs : |⟪u, B.toEuclideanLin u⟫_ℝ| ≤ ‖u‖ * ‖B.toEuclideanLin u‖ :=
      abs_real_inner_le_norm u _
    have hmul : ‖B.toEuclideanLin u‖ ≤ MB * ‖u‖ :=
      (Matrix.l2_opNorm_mulVec B u).trans (mul_le_mul_of_nonneg_right hB_norm (norm_nonneg u))
    have habs : |⟪u, B.toEuclideanLin u⟫_ℝ| ≤ MB * ‖u‖ ^ 2 := by
      calc |⟪u, B.toEuclideanLin u⟫_ℝ| ≤ ‖u‖ * (MB * ‖u‖) :=
            hcs.trans (mul_le_mul_of_nonneg_left hmul (norm_nonneg u))
        _ = MB * ‖u‖ ^ 2 := by ring
    linarith [neg_abs_le (⟪u, B.toEuclideanLin u⟫_ℝ)]
  have hH1_pd : (ptctrSubMatrix dt B).PosDef := by
    refine posDef_of_isSymm_of_rayleigh_pos hH1_symm (by linarith : 0 < 1 / dt - MB) fun u ↦ ?_
    have hsplit : ⟪u, (ptctrSubMatrix dt B).toEuclideanLin u⟫_ℝ =
        (1 / dt) * ‖u‖ ^ 2 + ⟪u, B.toEuclideanLin u⟫_ℝ := by
      rw [ptctrSubMatrix_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        Matrix.toLpLin_one, LinearMap.id_apply, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    have hbu := hB_quad u
    rw [hsplit]
    nlinarith [sq_nonneg ‖u‖]
  have hN_norm : ‖B - (projMatrix A)ᵀ * B * projMatrix A‖ ≤ 2 * MB := by
    calc ‖B - (projMatrix A)ᵀ * B * projMatrix A‖
        ≤ ‖B‖ + ‖(projMatrix A)ᵀ * B * projMatrix A‖ := norm_sub_le _ _
      _ ≤ ‖B‖ + ‖(projMatrix A)ᵀ * B‖ * ‖projMatrix A‖ :=
          add_le_add le_rfl (Matrix.l2_opNorm_mul _ _)
      _ ≤ ‖B‖ + (‖(projMatrix A)ᵀ‖ * ‖B‖) * ‖projMatrix A‖ :=
          add_le_add le_rfl
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ MB + (1 * MB) * 1 := by
          rw [hP_symm.eq]
          exact add_le_add hB_norm (mul_le_mul
            (mul_le_mul hP_norm hB_norm (norm_nonneg _) zero_le_one) hP_norm (norm_nonneg _)
            (mul_nonneg zero_le_one hMB.le))
      _ = 2 * MB := by ring
  have hH2_pd : (ptctrProjSubMatrix A dt B).PosDef := by
    refine posDef_of_isSymm_of_rayleigh_pos hH2_symm
        (by linarith : 0 < 1 / dt - 2 * MB) fun u ↦ ?_
    have hH2_eq : ptctrProjSubMatrix A dt B =
        (1 / dt) • (1 : Matrix (Fin n) (Fin n) ℝ) +
          (B - (projMatrix A)ᵀ * B * projMatrix A) := by
      simp only [ptctrProjSubMatrix_def, ptctrSubMatrix_def, add_sub_assoc]
    have hsplit : ⟪u, (ptctrProjSubMatrix A dt B).toEuclideanLin u⟫_ℝ =
        (1 / dt) * ‖u‖ ^ 2 + ⟪u, (B - (projMatrix A)ᵀ * B * projMatrix A).toEuclideanLin u⟫_ℝ := by
      rw [hH2_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        Matrix.toLpLin_one, LinearMap.id_apply, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    have hcs : |⟪u, (B - (projMatrix A)ᵀ * B * projMatrix A).toEuclideanLin u⟫_ℝ| ≤
        2 * MB * ‖u‖ ^ 2 := by
      calc |⟪u, (B - (projMatrix A)ᵀ * B * projMatrix A).toEuclideanLin u⟫_ℝ|
            ≤ ‖u‖ * ‖(B - (projMatrix A)ᵀ * B * projMatrix A).toEuclideanLin u‖ :=
              abs_real_inner_le_norm u _
        _ ≤ ‖u‖ * (2 * MB * ‖u‖) := mul_le_mul_of_nonneg_left
            ((Matrix.l2_opNorm_mulVec _ u).trans
              (mul_le_mul_of_nonneg_right hN_norm (norm_nonneg u))) (norm_nonneg u)
        _ = 2 * MB * ‖u‖ ^ 2 := by ring
    have hnu : -(2 * MB * ‖u‖ ^ 2) ≤
        ⟪u, (B - (projMatrix A)ᵀ * B * projMatrix A).toEuclideanLin u⟫_ℝ := by
      linarith [neg_abs_le (⟪u, (B - (projMatrix A)ᵀ * B * projMatrix A).toEuclideanLin u⟫_ℝ)]
    rw [hsplit]
    nlinarith [sq_nonneg ‖u‖]
  exact ⟨hH2_pd, hH1_pd⟩

/-- Norm bound on the predictor search direction `d = ptctrSearchDir dt B pg`: when
`‖B‖ ≤ MB < 1 / dt` and `(ptctrSubMatrix dt B).PosDef`,
`‖d‖ ≤ ‖pg‖ / (1 / dt - MB)` (Eq. (67)). -/
theorem norm_ptctrSearchDir_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {MB dt : ℝ} (hB_norm : ‖B‖ ≤ MB) (hMB_lt : MB < 1 / dt)
    (hpd : (ptctrSubMatrix dt B).PosDef) (pg : EuclideanSpace ℝ (Fin n)) :
    ‖ptctrSearchDir dt B pg‖ ≤ ‖pg‖ / (1 / dt - MB) := by
  have hsub_pos : 0 < 1 / dt - MB := sub_pos.mpr hMB_lt
  have heq : (ptctrSubMatrix dt B).toEuclideanLin (ptctrSearchDir dt B pg) = -pg :=
    ptctrSubMatrix_mul_searchDir hpd pg
  generalize ptctrSearchDir dt B pg = d at heq ⊢
  by_cases hd0 : d = 0
  · rw [hd0, norm_zero]
    exact div_nonneg (norm_nonneg pg) hsub_pos.le
  · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have hinner_eq : ⟪d, (ptctrSubMatrix dt B).toEuclideanLin d⟫_ℝ = -⟪d, pg⟫_ℝ := by
      rw [heq, inner_neg_right]
    have hsplit : ⟪d, (ptctrSubMatrix dt B).toEuclideanLin d⟫_ℝ =
        (1 / dt) * ‖d‖ ^ 2 + ⟪d, B.toEuclideanLin d⟫_ℝ := by
      rw [ptctrSubMatrix_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        Matrix.toLpLin_one, LinearMap.id_apply, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    have hB_le : |⟪d, B.toEuclideanLin d⟫_ℝ| ≤ MB * ‖d‖ ^ 2 := by
      calc |⟪d, B.toEuclideanLin d⟫_ℝ| ≤ ‖d‖ * ‖B.toEuclideanLin d‖ :=
            abs_real_inner_le_norm d _
        _ ≤ ‖d‖ * (MB * ‖d‖) := mul_le_mul_of_nonneg_left
            ((Matrix.l2_opNorm_mulVec B d).trans
              (mul_le_mul_of_nonneg_right hB_norm (norm_nonneg d))) (norm_nonneg d)
        _ = MB * ‖d‖ ^ 2 := by ring
    have hpg_le : -⟪d, pg⟫_ℝ ≤ ‖d‖ * ‖pg‖ := by
      have habs : |-⟪d, pg⟫_ℝ| ≤ ‖d‖ * ‖pg‖ := by
        rw [abs_neg]
        exact abs_real_inner_le_norm d pg
      exact (le_abs_self _).trans habs
    have hquad_ge : (1 / dt - MB) * ‖d‖ ^ 2 ≤ ‖d‖ * ‖pg‖ := by
      have hnegB : -(MB * ‖d‖ ^ 2) ≤ ⟪d, B.toEuclideanLin d⟫_ℝ := by
        linarith [neg_abs_le (⟪d, B.toEuclideanLin d⟫_ℝ)]
      nlinarith
    have hlin : (1 / dt - MB) * ‖d‖ ≤ ‖pg‖ := by
      have hmul : ‖d‖ * ((1 / dt - MB) * ‖d‖) ≤ ‖d‖ * ‖pg‖ := by linarith [hquad_ge]
      exact le_of_mul_le_mul_left hmul hd_pos
    exact (le_div_iff₀ hsub_pos).mpr (by linarith)

/-- Projected step norm bound `‖P d‖ ≤ Mg / (1 / dt - MB)` (Eq. (67)). -/
theorem norm_proj_ptctrSearchDir_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {B : Matrix (Fin n) (Fin n) ℝ} {MB Mg dt : ℝ}
    (hB_norm : ‖B‖ ≤ MB) (hMB_lt : MB < 1 / dt)
    (hpd : (ptctrSubMatrix dt B).PosDef) {g : EuclideanSpace ℝ (Fin n)} (hg_norm : ‖g‖ ≤ Mg) :
    ‖(projMatrix A).toEuclideanLin (ptctrSearchDir dt B ((projMatrix A).toEuclideanLin g))‖ ≤
      Mg / (1 / dt - MB) := by
  have hsub_pos : 0 < 1 / dt - MB := sub_pos.mpr hMB_lt
  have hP_le : ‖projMatrix A‖ ≤ 1 := l2_opNorm_projMatrix_le_one A
  set pg := (projMatrix A).toEuclideanLin g
  set d := ptctrSearchDir dt B pg
  have hpg_le : ‖pg‖ ≤ Mg := by
    have h0 : ‖pg‖ ≤ ‖projMatrix A‖ * ‖g‖ := Matrix.l2_opNorm_mulVec (projMatrix A) g
    have h1 : ‖projMatrix A‖ * ‖g‖ ≤ 1 * Mg :=
      mul_le_mul hP_le hg_norm (norm_nonneg g) zero_le_one
    rw [one_mul] at h1
    exact h0.trans h1
  have hstep1 : ‖(projMatrix A).toEuclideanLin d‖ ≤ ‖d‖ := by
    have h0 : ‖(projMatrix A).toEuclideanLin d‖ ≤ ‖projMatrix A‖ * ‖d‖ :=
      Matrix.l2_opNorm_mulVec (projMatrix A) d
    have h1 : ‖projMatrix A‖ * ‖d‖ ≤ 1 * ‖d‖ :=
      mul_le_mul_of_nonneg_right hP_le (norm_nonneg d)
    rw [one_mul] at h1
    exact h0.trans h1
  have hstep2 : ‖d‖ ≤ ‖pg‖ / (1 / dt - MB) :=
    norm_ptctrSearchDir_le hB_norm hMB_lt hpd pg
  exact hstep1.trans (hstep2.trans (div_le_div_of_nonneg_right hpg_le hsub_pos.le))

end StepBound

/-! ### 3. Taylor Model Error and Ratio Accuracy (Eq. (62)–Eq. (66)) -/

section RatioAccuracy

/-- Second-order Taylor discrepancy between actual objective decrease `f(x) - f(x + p)` and
predicted quadratic model decrease `q(x) - q(x + p)` (Eq. (62)–Eq. (64)):
when `f` is `C²`, `Optimization.gradHessian f` is `Lc`-Lipschitz (`0 ≤ Lc`),
`‖gradHessian f x‖ ≤ MG`, and `‖B‖ ≤ MB`,
`|(f x - f (x + p)) - (ptctrQuadApprox (f x) (∇ f x) B x x -
  ptctrQuadApprox (f x) (∇ f x) B x (x + p))| ≤ (1 / 2) * (MB + MG + Lc * ‖p‖) * ‖p‖ ^ 2`. -/
theorem abs_actual_sub_predicted_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) {Lc MG MB : ℝ} (hLc : 0 ≤ Lc)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖Optimization.gradHessian f x - Optimization.gradHessian f y‖ ≤ Lc * ‖x - y‖)
    {x p : EuclideanSpace ℝ (Fin n)} (hMG : ‖Optimization.gradHessian f x‖ ≤ MG)
    {B : Matrix (Fin n) (Fin n) ℝ} (hMB : ‖B‖ ≤ MB) :
    |(f x - f (x + p)) -
        (ptctrQuadApprox (f x) (∇ f x) B x x -
          ptctrQuadApprox (f x) (∇ f x) B x (x + p))| ≤
      (1 / 2 : ℝ) * (MB + MG + Lc * ‖p‖) * ‖p‖ ^ 2 := by
  have h2 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  have hH_cont : Continuous (Optimization.gradHessian f) := by
    rw [Metric.continuous_iff]
    intro z ε hε
    refine ⟨ε / (Lc + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have h1 := hLip y z
    have h2' : Lc * ‖y - z‖ ≤ Lc * (ε / (Lc + 1)) :=
      mul_le_mul_of_nonneg_left hy.le hLc
    have h3 : Lc * (ε / (Lc + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  have hdiff_f : ∀ z : EuclideanSpace ℝ (Fin n), DifferentiableAt ℝ f z :=
    fun z ↦ (hf.differentiable (by norm_num)).differentiableAt
  have hdiff_grad : ∀ z : EuclideanSpace ℝ (Fin n), DifferentiableAt ℝ (gradient f) z := by
    intro z
    rw [Optimization.differentiableAt_gradient_iff_differentiableAt_fderiv]
    exact (h2.differentiable one_ne_zero).differentiableAt
  have hosc : Optimization.segmentOscillation (Optimization.gradHessian f) x p ≤ Lc * ‖p‖ := by
    refine Optimization.segmentOscillation_le fun τ hτ ↦ ?_
    have h1 := hLip (x + τ • p) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg p) hτ.2) hLc)
  have htaylor := Optimization.abs_sub_quadraticModel_gradHessian_le_half_segmentOscillation
    convex_univ (mem_univ x) (mem_univ (x + p)) hH_cont.continuousOn
    (fun τ _ ↦ hdiff_f _) (fun τ _ ↦ hdiff_grad _)
  have htaylor' : |f (x + p) -
      Optimization.quadraticModel (f x) (∇ f x) (Optimization.gradHessian f x) x (x + p)| ≤
      (1 / 2 : ℝ) * (Lc * ‖p‖) * ‖p‖ ^ 2 := by
    exact htaylor.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hosc (by norm_num)) (sq_nonneg ‖p‖))
  have hquad_diff :
      Optimization.quadraticModel (f x) (∇ f x) (Optimization.gradHessian f x) x (x + p) -
        ptctrQuadApprox (f x) (∇ f x) B x (x + p) =
      (1 / 2 : ℝ) * (⟪p, Optimization.gradHessian f x p⟫_ℝ - ⟪p, B.toEuclideanLin p⟫_ℝ) := by
    rw [Optimization.quadraticModel_add, ptctrQuadApprox_add]
    ring
  have hquad_abs :
      |Optimization.quadraticModel (f x) (∇ f x) (Optimization.gradHessian f x) x (x + p) -
        ptctrQuadApprox (f x) (∇ f x) B x (x + p)| ≤
      (1 / 2 : ℝ) * (MB + MG) * ‖p‖ ^ 2 := by
    rw [hquad_diff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 : |⟪p, Optimization.gradHessian f x p⟫_ℝ| ≤ MG * ‖p‖ ^ 2 := by
      calc |⟪p, Optimization.gradHessian f x p⟫_ℝ| ≤ ‖p‖ * ‖Optimization.gradHessian f x p‖ :=
            abs_real_inner_le_norm p _
        _ ≤ ‖p‖ * (MG * ‖p‖) := mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm _ p).trans
              (mul_le_mul_of_nonneg_right hMG (norm_nonneg p))) (norm_nonneg p)
        _ = MG * ‖p‖ ^ 2 := by ring
    have h2' : |⟪p, B.toEuclideanLin p⟫_ℝ| ≤ MB * ‖p‖ ^ 2 := by
      calc |⟪p, B.toEuclideanLin p⟫_ℝ| ≤ ‖p‖ * ‖B.toEuclideanLin p‖ :=
            abs_real_inner_le_norm p _
        _ ≤ ‖p‖ * (MB * ‖p‖) := mul_le_mul_of_nonneg_left
            ((Matrix.l2_opNorm_mulVec B p).trans
              (mul_le_mul_of_nonneg_right hMB (norm_nonneg p))) (norm_nonneg p)
        _ = MB * ‖p‖ ^ 2 := by ring
    have htri : |⟪p, Optimization.gradHessian f x p⟫_ℝ - ⟪p, B.toEuclideanLin p⟫_ℝ| ≤
        |⟪p, Optimization.gradHessian f x p⟫_ℝ| + |⟪p, B.toEuclideanLin p⟫_ℝ| :=
      abs_sub _ _
    have hsum : (1 / 2 : ℝ) * |⟪p, Optimization.gradHessian f x p⟫_ℝ - ⟪p, B.toEuclideanLin p⟫_ℝ| ≤
        (1 / 2 : ℝ) * (MG * ‖p‖ ^ 2 + MB * ‖p‖ ^ 2) := by
      nlinarith
    linarith [show (1 / 2 : ℝ) * (MG * ‖p‖ ^ 2 + MB * ‖p‖ ^ 2) =
      (1 / 2 : ℝ) * (MB + MG) * ‖p‖ ^ 2 by ring]
  have hid : (f x - f (x + p)) -
      (ptctrQuadApprox (f x) (∇ f x) B x x - ptctrQuadApprox (f x) (∇ f x) B x (x + p)) =
      -(f (x + p) - ptctrQuadApprox (f x) (∇ f x) B x (x + p)) := by
    rw [ptctrQuadApprox_self]
    ring
  rw [hid, abs_neg]
  have htri2 : |f (x + p) - ptctrQuadApprox (f x) (∇ f x) B x (x + p)| ≤
      |f (x + p) - Optimization.quadraticModel (f x) (∇ f x)
        (Optimization.gradHessian f x) x (x + p)| +
      |Optimization.quadraticModel (f x) (∇ f x) (Optimization.gradHessian f x) x (x + p) -
        ptctrQuadApprox (f x) (∇ f x) B x (x + p)| :=
    abs_sub_le _ _ _
  linarith [show (1 / 2 : ℝ) * (Lc * ‖p‖) * ‖p‖ ^ 2 + (1 / 2 : ℝ) * (MB + MG) * ‖p‖ ^ 2 =
    (1 / 2 : ℝ) * (MB + MG + Lc * ‖p‖) * ‖p‖ ^ 2 by ring]

/-- Ratio accuracy estimate (Eq. (64)–Eq. (66)): when
`PtctrPDCond prob.A st.dt st.B` holds,
`‖P d‖ ≤ Md := min (eta1 * eps_pg / (MB + MG + Lc * (eps_pg / (3 * MB)))) (eps_pg / (3 * MB))`,
and `eps_pg ≤ ‖st.pg‖`, we have `|ptctrStepRatio prob st - 1| ≤ eta1`. -/
theorem abs_ptctrStepRatio_sub_one_le_eta1 {m n : ℕ} (prob : LinearEqProblem m n)
    (st : PtctrState n) (hf : ContDiff ℝ 2 prob.f)
    (hfVal : st.fVal = prob.f st.x) (hg : st.g = ∇ prob.f st.x)
    (hpg_eq : st.pg = (projMatrix prob.A).toEuclideanLin st.g)
    (hdt : 0 < st.dt) (hB_pd : st.B.PosDef) (hpd : PtctrPDCond prob.A st.dt st.B)
    {Lc MG MB eps_pg eta1 : ℝ} (hLc : 0 < Lc) (hMG_pos : 0 < MG) (hMB_pos : 0 < MB)
    (heps_pg : 0 < eps_pg) (heta1 : 0 < eta1)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖Optimization.gradHessian prob.f x - Optimization.gradHessian prob.f y‖ ≤ Lc * ‖x - y‖)
    (hMG : ‖Optimization.gradHessian prob.f st.x‖ ≤ MG) (hMB : ‖st.B‖ ≤ MB)
    (hpg_ge : eps_pg ≤ ‖st.pg‖)
    (hp_le : ‖(projMatrix prob.A).toEuclideanLin (ptctrSearchDir st.dt st.B st.pg)‖ ≤
      min (eta1 * eps_pg / (MB + MG + Lc * (eps_pg / (3 * MB)))) (eps_pg / (3 * MB))) :
    |ptctrStepRatio prob st - 1| ≤ eta1 := by
  set p := (projMatrix prob.A).toEuclideanLin (ptctrSearchDir st.dt st.B st.pg)
  have hpg_ne : st.pg ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hpg_ge
    linarith
  have hn_pos : 0 < n := by
    by_contra hn0
    have : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst this
    exact hpg_ne (Subsingleton.elim _ _)
  have hB_norm_pos : 0 < ‖st.B‖ := by
    have : NeZero n := ⟨hn_pos.ne'⟩
    rw [hB_pd.posSemidef.l2_opNorm_eq_maxEigenvalue]
    exact hB_pd.minEigenvalue_pos.trans_le hB_pd.isHermitian.minEigenvalue_le_maxEigenvalue
  have hdenom_pos : 0 < ptctrQuadApprox st.fVal st.g st.B st.x st.x -
      ptctrQuadApprox st.fVal st.g st.B st.x (ptctrTrialPoint prob.A st) :=
    ptctr_quadApprox_sub_pos_state prob.A st hpg_eq hpg_ne hpd
  set denom := ptctrQuadApprox st.fVal st.g st.B st.x st.x -
    ptctrQuadApprox st.fVal st.g st.B st.x (ptctrTrialPoint prob.A st)
  have hratio :
      ptctrStepRatio prob st = (st.fVal - prob.f (ptctrTrialPoint prob.A st)) / denom := by
    rw [ptctrStepRatio_of_pd prob st hpd, ptctrRatio_of_ne_zero _ _ _ _ _ _ hdenom_pos.ne']
  have hsub_one : |ptctrStepRatio prob st - 1| =
      |(st.fVal - prob.f (ptctrTrialPoint prob.A st)) - denom| / denom := by
    rw [hratio, div_sub_one hdenom_pos.ne', abs_div, abs_of_pos hdenom_pos]
  rw [hsub_one, div_le_iff₀ hdenom_pos]
  have hp_le_cap : ‖p‖ ≤ eps_pg / (3 * MB) := hp_le.trans (min_le_right _ _)
  have hp_le_eta : ‖p‖ ≤ eta1 * eps_pg / (MB + MG + Lc * (eps_pg / (3 * MB))) :=
    hp_le.trans (min_le_left _ _)
  have hnum_le : |(st.fVal - prob.f (ptctrTrialPoint prob.A st)) - denom| ≤
      (1 / 2 : ℝ) * (MB + MG + Lc * (eps_pg / (3 * MB))) * ‖p‖ ^ 2 := by
    have hbase := abs_actual_sub_predicted_le hf hLc.le hLip hMG hMB (p := p)
    have hmon : (1 / 2 : ℝ) * (MB + MG + Lc * ‖p‖) * ‖p‖ ^ 2 ≤
        (1 / 2 : ℝ) * (MB + MG + Lc * (eps_pg / (3 * MB))) * ‖p‖ ^ 2 := by
      have h1 : Lc * ‖p‖ ≤ Lc * (eps_pg / (3 * MB)) := mul_le_mul_of_nonneg_left hp_le_cap hLc.le
      nlinarith [sq_nonneg ‖p‖]
    have hrew : (prob.f st.x - prob.f (st.x + p)) -
        (ptctrQuadApprox (prob.f st.x) (∇ prob.f st.x) st.B st.x st.x -
          ptctrQuadApprox (prob.f st.x) (∇ prob.f st.x) st.B st.x (st.x + p)) =
        (st.fVal - prob.f (ptctrTrialPoint prob.A st)) - denom := by
      rw [← hfVal, ← hg]
      rfl
    rw [← hrew]
    exact hbase.trans hmon
  have hlem31 := ptctr_quadApprox_decrease_state prob.A st hpg_eq hdt hB_pd.isHermitian.isSymm hpd
  have h3MB_pos : 0 < 3 * MB := by positivity
  have h3B_pos : 0 < 3 * ‖st.B‖ := by linarith
  have hdiv_ge : eps_pg / (3 * MB) ≤ ‖st.pg‖ / (3 * ‖st.B‖) :=
    (div_le_div_iff₀ h3MB_pos h3B_pos).mpr (by nlinarith)
  have hmin_le : ‖p‖ ≤ min ‖p‖ (‖st.pg‖ / (3 * ‖st.B‖)) :=
    le_min le_rfl (hp_le_cap.trans hdiv_ge)
  have hdenom_ge : (1 / 2 : ℝ) * eps_pg * ‖p‖ ≤ denom := by
    calc (1 / 2 : ℝ) * eps_pg * ‖p‖
        ≤ (1 / 2 : ℝ) * ‖st.pg‖ * min ‖p‖ (‖st.pg‖ / (3 * ‖st.B‖)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpg_ge (by norm_num)) hmin_le
            (norm_nonneg p) (by positivity)
      _ ≤ denom := hlem31
  have hdenom_pos2 : 0 < MB + MG + Lc * (eps_pg / (3 * MB)) := by positivity
  have hquad_le : (1 / 2 : ℝ) * (MB + MG + Lc * (eps_pg / (3 * MB))) * ‖p‖ ^ 2 ≤
      eta1 * ((1 / 2 : ℝ) * eps_pg * ‖p‖) := by
    have hmul : (MB + MG + Lc * (eps_pg / (3 * MB))) * ‖p‖ ≤ eta1 * eps_pg :=
      (le_div_iff₀' hdenom_pos2).mp hp_le_eta
    have hrew1 : (1 / 2 : ℝ) * (MB + MG + Lc * (eps_pg / (3 * MB))) * ‖p‖ ^ 2 =
        ((1 / 2 : ℝ) * ‖p‖) * ((MB + MG + Lc * (eps_pg / (3 * MB))) * ‖p‖) := by ring
    have hrew2 : eta1 * ((1 / 2 : ℝ) * eps_pg * ‖p‖) =
        ((1 / 2 : ℝ) * ‖p‖) * (eta1 * eps_pg) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_left hmul (by positivity)
  have heta_denom : eta1 * ((1 / 2 : ℝ) * eps_pg * ‖p‖) ≤ eta1 * denom :=
    mul_le_mul_of_nonneg_left hdenom_ge heta1.le
  linarith

/-- Time-step threshold criterion (Eq. (68)): when `0 < st.dt` and
`st.dt ≤ min (Md / (Mg + Md * MB)) (1 / (3 * MB))`, we have `PtctrPDCond prob.A st.dt st.B` and
`|ptctrStepRatio prob st - 1| ≤ eta1`. -/
theorem abs_ptctrStepRatio_sub_one_le_eta1_of_dt_le {m n : ℕ} (prob : LinearEqProblem m n)
    (st : PtctrState n) (hf : ContDiff ℝ 2 prob.f)
    (hfVal : st.fVal = prob.f st.x) (hg : st.g = ∇ prob.f st.x)
    (hpg_eq : st.pg = (projMatrix prob.A).toEuclideanLin st.g)
    (hdt : 0 < st.dt) (hB_pd : st.B.PosDef)
    {Lc Mg MG MB eps_pg eta1 : ℝ} (hLc : 0 < Lc) (hMg_pos : 0 < Mg) (hMG_pos : 0 < MG)
    (hMB_pos : 0 < MB) (heps_pg : 0 < eps_pg) (heta1 : 0 < eta1)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖Optimization.gradHessian prob.f x - Optimization.gradHessian prob.f y‖ ≤ Lc * ‖x - y‖)
    (hg_norm : ‖st.g‖ ≤ Mg)
    (hMG : ‖Optimization.gradHessian prob.f st.x‖ ≤ MG) (hMB : ‖st.B‖ ≤ MB)
    (hpg_ge : eps_pg ≤ ‖st.pg‖)
    (hdt_le : st.dt ≤ min
      (min (eta1 * eps_pg / (MB + MG + Lc * (eps_pg / (3 * MB)))) (eps_pg / (3 * MB)) /
        (Mg + min (eta1 * eps_pg / (MB + MG + Lc * (eps_pg / (3 * MB)))) (eps_pg / (3 * MB)) * MB))
      (1 / (3 * MB))) :
    |ptctrStepRatio prob st - 1| ≤ eta1 := by
  set Md := min (eta1 * eps_pg / (MB + MG + Lc * (eps_pg / (3 * MB)))) (eps_pg / (3 * MB))
  have hMd_pos : 0 < Md :=
    lt_min (div_pos (mul_pos heta1 heps_pg) (by positivity)) (div_pos heps_pg (by positivity))
  have hdt_lt : st.dt < 1 / (2 * MB) := by
    have h1 : st.dt ≤ 1 / (3 * MB) := hdt_le.trans (min_le_right _ _)
    have h2 : 1 / (3 * MB) < 1 / (2 * MB) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact h1.trans_lt h2
  have hpd : PtctrPDCond prob.A st.dt st.B :=
    ptctrPDCond_of_lt_inv_two_mul prob.A hB_pd.isHermitian.isSymm hMB_pos hMB hdt hdt_lt
  have hMB_lt : MB < 1 / st.dt := by
    have hprod_lt : st.dt * (2 * MB) < 1 := (lt_div_iff₀ (by positivity)).mp hdt_lt
    have h1 : 2 * MB < 1 / st.dt := (lt_div_iff₀' hdt).mpr hprod_lt
    linarith
  have hp_le : ‖(projMatrix prob.A).toEuclideanLin (ptctrSearchDir st.dt st.B st.pg)‖ ≤ Md := by
    have h1 := norm_proj_ptctrSearchDir_le prob.A hMB hMB_lt hpd.2 hg_norm
    rw [← hpg_eq] at h1
    have hdt_step : st.dt ≤ Md / (Mg + Md * MB) := hdt_le.trans (min_le_left _ _)
    have hdenom_pos : 0 < Mg + Md * MB := by positivity
    have hprod : st.dt * (Mg + Md * MB) ≤ Md := (le_div_iff₀ hdenom_pos).mp hdt_step
    have hsub_pos : 0 < 1 / st.dt - MB := sub_pos.mpr hMB_lt
    have hinv_le : Mg / (1 / st.dt - MB) ≤ Md := by
      rw [div_le_iff₀ hsub_pos]
      have hrew : Md * (1 / st.dt - MB) = (Md - st.dt * MB * Md) / st.dt := by
        field_simp [hdt.ne']
      rw [hrew, le_div_iff₀ hdt]
      nlinarith
    exact h1.trans hinv_le
  exact abs_ptctrStepRatio_sub_one_le_eta1 prob st hf hfVal hg hpg_eq hdt hB_pd hpd
    hLc hMG_pos hMB_pos heps_pg heta1 hLip hMG hMB hpg_ge hp_le

end RatioAccuracy

/-! ### 4. Uniform Lower Bound on Time-Stepping Sizes (Lemma 2) -/

section TimeStepLowerBound

/-- **Lemma 2 (Eq. (57))**: suppose `params.Admissible`,
`FullRowRank prob.A`, `x₀` is feasible (`prob.IsFeasible x₀`), `prob.f` is `C²` with `Lc`-Lipschitz
Hessian (`0 < Lc`), the constrained sublevel set `constrainedSublevelSet prob x₀` is bounded,
`‖B_k‖ ≤ MB` (`0 < MB`) for all `k`, and `params.eps < eps_pg ≤ ‖p_{g_k}‖` (`0 < eps_pg`) for all
`k`. Then there exists `delta_dt > 0` such that
`params.gamma2 * delta_dt ≤ (ptctrSeq params prob x₀ k).dt` for every `k : ℕ`. -/
theorem ptctr_dt_lower_bound {m n : ℕ} {params : PtctrParams} (hadm : params.Admissible)
    {prob : LinearEqProblem m n} (hFull : FullRowRank prob.A)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx0 : prob.IsFeasible x₀)
    (hf : ContDiff ℝ 2 prob.f)
    (hSf_bdd : Bornology.IsBounded (constrainedSublevelSet prob x₀))
    {Lc MB eps_pg : ℝ} (hLc : 0 < Lc) (hMB_pos : 0 < MB) (heps_pg : 0 < eps_pg)
    (heps_lt : params.eps < eps_pg)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖Optimization.gradHessian prob.f x - Optimization.gradHessian prob.f y‖ ≤ Lc * ‖x - y‖)
    (hB_bdd : ∀ k : ℕ, ‖(ptctrSeq params prob x₀ k).B‖ ≤ MB)
    (hpg_ge : ∀ k : ℕ, eps_pg ≤ ‖(ptctrSeq params prob x₀ k).pg‖) :
    ∃ delta_dt : ℝ, 0 < delta_dt ∧
      ∀ k : ℕ, params.gamma2 * delta_dt ≤ (ptctrSeq params prob x₀ k).dt := by
  have hSf_comp : IsCompact (constrainedSublevelSet prob x₀) :=
    isCompact_constrainedSublevelSet hf.continuous hSf_bdd
  obtain ⟨Mg, MG, _, hMg_pos, hMG_pos, hbounds⟩ :=
    exists_grad_gradHessian_obj_bounds_of_isCompact hf hSf_comp
  set Md := min (params.eta1 * eps_pg / (MB + MG + Lc * (eps_pg / (3 * MB))))
    (eps_pg / (3 * MB))
  have heta1 : 0 < params.eta1 := hadm.2.2.1
  have hMd_pos : 0 < Md :=
    lt_min (div_pos (mul_pos heta1 heps_pg) (by positivity)) (div_pos heps_pg (by positivity))
  set delta_raw := min (Md / (Mg + Md * MB)) (1 / (3 * MB))
  have hdelta_raw_pos : 0 < delta_raw :=
    lt_min (div_pos hMd_pos (by positivity)) (one_div_pos.mpr (by positivity))
  set delta_dt := min (ptctrInitDt (ptctrSeq params prob x₀ 0).pg) delta_raw
  have hdelta_pos : 0 < delta_dt := lt_min (ptctrInitDt_pos _) hdelta_raw_pos
  refine ⟨delta_dt, hdelta_pos, fun k ↦ ?_⟩
  induction k with
  | zero =>
    rw [ptctrSeq_zero, ptctrInit_dt]
    have h1 : params.gamma2 * delta_dt ≤ 1 * ptctrInitDt (ptctrInit prob x₀).pg :=
      mul_le_mul hadm.2.2.2.2.2.2.2.1.le (min_le_left _ _) hdelta_pos.le zero_le_one
    linarith
  | succ k ih =>
    set st := ptctrSeq params prob x₀ k
    have hrun : params.eps < ‖st.pg‖ := heps_lt.trans_le (hpg_ge k)
    have hdt_k : 0 < st.dt := ptctrSeq_dt_pos hadm prob x₀ k
    by_cases hsmall : st.dt ≤ delta_dt
    · have hmem : st.x ∈ constrainedSublevelSet prob x₀ :=
        ptctrSeq_mem_constrainedSublevelSet hadm hFull hx0 k
      obtain ⟨hg_x, hMG_x, _⟩ := hbounds st.x hmem
      have hg_norm : ‖st.g‖ ≤ Mg := by
        rw [ptctrSeq_g_eq params prob x₀ k]
        exact hg_x
      have habs := abs_ptctrStepRatio_sub_one_le_eta1_of_dt_le prob st hf
        (ptctrSeq_fVal_eq params prob x₀ k) (ptctrSeq_g_eq params prob x₀ k)
        (ptctrSeq_pg_eq params prob x₀ k) hdt_k (ptctrSeq_B_posDef params prob x₀ k)
        hLc hMg_pos hMG_pos hMB_pos heps_pg heta1 hLip hg_norm hMG_x (hB_bdd k) (hpg_ge k)
        (hsmall.trans (min_le_right _ _))
      have habs' : |1 - ptctrStepRatio prob st| ≤ params.eta1 := by rwa [abs_sub_comm]
      have hacc : params.etaA < ptctrStepRatio prob st :=
        hadm.etaA_lt_of_abs_one_sub_le_eta1 habs'
      have hdt_succ : (ptctrSeq params prob x₀ (k + 1)).dt = params.gamma1 * st.dt := by
        rw [ptctrSeq_succ, ptctrStep_of_accept params prob st hrun hacc,
          ptctrAdjustDt_of_abs_le params st.dt _ habs']
      rw [hdt_succ]
      have h1 : 1 * (params.gamma2 * delta_dt) ≤ params.gamma1 * st.dt :=
        mul_le_mul hadm.2.2.2.2.2.1.le ih (mul_nonneg hadm.2.2.2.2.2.2.1.le hdelta_pos.le)
          (by linarith [hadm.2.2.2.2.2.1])
      linarith
    · push Not at hsmall
      have hdt_succ : (ptctrSeq params prob x₀ (k + 1)).dt =
          ptctrAdjustDt params st.dt (ptctrStepRatio prob st) := by
        rw [ptctrSeq_succ]
        by_cases hrej : ptctrStepRatio prob st ≤ params.etaA
        · rw [ptctrStep_of_reject params prob st hrun hrej]
        · rw [ptctrStep_of_accept params prob st hrun (not_le.mp hrej)]
      rw [hdt_succ]
      have hge := ptctrAdjustDt_ge_gamma2_mul hadm hdt_k (ptctrStepRatio prob st)
      have hmul : params.gamma2 * delta_dt ≤ params.gamma2 * st.dt :=
        mul_le_mul_of_nonneg_left hsmall.le hadm.2.2.2.2.2.2.1.le
      exact hmul.trans hge

end TimeStepLowerBound

/-! ### 5. Global First-Order Convergence (Theorem 1) -/

section GlobalConvergenceTheorem

private lemma exists_finset_subset_infinite {S : Set ℕ} (hS : S.Infinite) (N : ℕ) :
    ∃ T : Finset ℕ, T.card = N ∧ ∀ k ∈ T, k ∈ S := by
  induction N with
  | zero => exact ⟨∅, rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | succ m ihm =>
    obtain ⟨T, hT_card, hT_sub⟩ := ihm
    have hdiff : (S \ (T : Set ℕ)).Infinite := hS.sdiff T.finite_toSet
    obtain ⟨x, hx_mem⟩ := hdiff.nonempty
    rw [Set.mem_sdiff, Finset.mem_coe] at hx_mem
    refine ⟨insert x T, ?_, fun k hk ↦ ?_⟩
    · rw [Finset.card_insert_of_notMem hx_mem.2, hT_card]
    · rcases Finset.mem_insert.mp hk with rfl | hkT
      · exact hx_mem.1
      · exact hT_sub k hkT

/-- Finite partial-sum pigeonhole bound: if `u : ℕ → ℝ` is nonnegative and every finite prefix sum
`∑ k ∈ Finset.range M, u k` is bounded above by `C`, then for every `ε > 0` and every infinite
set `S : Set ℕ`, there exists `k ∈ S` with `u k < ε`. -/
private lemma exists_mem_infinite_lt_of_sum_range_le {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    {C : ℝ} (hsum : ∀ M : ℕ, ∑ k ∈ Finset.range M, u k ≤ C)
    {S : Set ℕ} (hS : S.Infinite) {ε : ℝ} (hε : 0 < ε) :
    ∃ k ∈ S, u k < ε := by
  by_contra hnot
  push Not at hnot
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max C 0 / ε)
  have hN_mul : C < (N : ℝ) * ε :=
    (le_max_left C 0).trans_lt ((div_lt_iff₀ hε).mp hN_gt)
  obtain ⟨T, hT_card, hT_sub⟩ := exists_finset_subset_infinite hS N
  set M := T.sup id + 1
  have hT_range : T ⊆ Finset.range M := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hle_sum : ∑ k ∈ T, u k ≤ ∑ k ∈ Finset.range M, u k :=
    Finset.sum_le_sum_of_subset_of_nonneg hT_range fun k _ _ ↦ hu k
  have hge_N : (N : ℝ) * ε ≤ ∑ k ∈ T, u k := by
    calc (N : ℝ) * ε = ∑ _ ∈ T, ε := by
          rw [Finset.sum_const, hT_card, nsmul_eq_mul]
      _ ≤ ∑ k ∈ T, u k := Finset.sum_le_sum fun k hk ↦ hnot k (hT_sub k hk)
  linarith [hsum M]

private lemma ptctr_accept_set_infinite {m n : ℕ} {params : PtctrParams} (hadm : params.Admissible)
    (prob : LinearEqProblem m n) (x₀ : EuclideanSpace ℝ (Fin n))
    (h_all_gt_eps : ∀ k : ℕ, params.eps < ‖(ptctrSeq params prob x₀ k).pg‖)
    {delta_dt : ℝ} (hdelta_pos : 0 < delta_dt)
    (hdt_ge : ∀ k : ℕ, params.gamma2 * delta_dt ≤ (ptctrSeq params prob x₀ k).dt) :
    {k : ℕ | params.etaA < ptctrStepRatio prob (ptctrSeq params prob x₀ k)}.Infinite := by
  intro hS_fin
  obtain ⟨K₀, hK₀⟩ := Set.Finite.bddAbove hS_fin
  have hrej_after : ∀ k : ℕ, K₀ + 1 ≤ k →
      ptctrStepRatio prob (ptctrSeq params prob x₀ k) ≤ params.etaA := by
    intro k hk
    by_contra hacc
    push Not at hacc
    have hle := hK₀ hacc
    omega
  have hrej_from : ∀ r : ℕ, (ptctrSeq params prob x₀ (K₀ + 1 + r)).dt =
      params.gamma2 ^ r * (ptctrSeq params prob x₀ (K₀ + 1)).dt := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
      have hnot_acc := hrej_after (K₀ + 1 + r) (Nat.le_add_right _ r)
      rw [← Nat.add_assoc, ptctrSeq_succ,
        ptctrStep_of_reject params prob _ (h_all_gt_eps (K₀ + 1 + r)) hnot_acc,
        ptctrAdjustDt_eq_gamma2_mul_of_le_etaA hadm _ hnot_acc, ihr, pow_succ']
      ring
  have hdt_K0 : 0 < (ptctrSeq params prob x₀ (K₀ + 1)).dt :=
    ptctrSeq_dt_pos hadm prob x₀ (K₀ + 1)
  have htend : Filter.Tendsto
      (fun r : ℕ ↦ params.gamma2 ^ r * (ptctrSeq params prob x₀ (K₀ + 1)).dt)
      Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hadm.2.2.2.2.2.2.1.le
      hadm.2.2.2.2.2.2.2.1).mul_const (ptctrSeq params prob x₀ (K₀ + 1)).dt
  have hlb : 0 < params.gamma2 * delta_dt := mul_pos hadm.2.2.2.2.2.2.1 hdelta_pos
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp htend) (params.gamma2 * delta_dt) hlb)
  have h1 := hM₀ M₀ le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
    (pow_nonneg hadm.2.2.2.2.2.2.1.le M₀) hdt_K0.le), ← hrej_from M₀] at h1
  linarith [hdt_ge (K₀ + 1 + M₀)]

/-- **General tolerance form of Theorem 1**: under `params.Admissible`, `FullRowRank prob.A`,
feasible `x₀`, `C²` objective `prob.f` with `Lc`-Lipschitz Hessian (`0 < Lc`), bounded constrained
sublevel set `constrainedSublevelSet prob x₀`, and bounded quasi-Newton matrices `‖B_k‖ ≤ MB`
(`0 < MB`), the projected gradient norm satisfies `liminf_{k → ∞} ‖p_{g_k}‖ ≤ params.eps`. -/
theorem ptctr_liminf_norm_pg_le_eps {m n : ℕ} {params : PtctrParams} (hadm : params.Admissible)
    {prob : LinearEqProblem m n} (hFull : FullRowRank prob.A)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx0 : prob.IsFeasible x₀)
    (hf : ContDiff ℝ 2 prob.f)
    (hSf_bdd : Bornology.IsBounded (constrainedSublevelSet prob x₀))
    {Lc MB : ℝ} (hLc : 0 < Lc) (hMB_pos : 0 < MB)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖Optimization.gradHessian prob.f x - Optimization.gradHessian prob.f y‖ ≤ Lc * ‖x - y‖)
    (hB_bdd : ∀ k : ℕ, ‖(ptctrSeq params prob x₀ k).B‖ ≤ MB) :
    Filter.liminf (fun k : ℕ ↦ ‖(ptctrSeq params prob x₀ k).pg‖) Filter.atTop ≤ params.eps := by
  have hSf_comp : IsCompact (constrainedSublevelSet prob x₀) :=
    isCompact_constrainedSublevelSet hf.continuous hSf_bdd
  obtain ⟨Mg, MG, fMin, hMg_pos, _, hbounds⟩ :=
    exists_grad_gradHessian_obj_bounds_of_isCompact hf hSf_comp
  have hpg_bdd_above : ∀ k : ℕ, ‖(ptctrSeq params prob x₀ k).pg‖ ≤ Mg := by
    intro k
    have hmem := ptctrSeq_mem_constrainedSublevelSet hadm hFull hx0 k
    obtain ⟨hg_x, _, _⟩ := hbounds _ hmem
    rw [ptctrSeq_pg_eq params prob x₀ k, ptctrSeq_g_eq params prob x₀ k]
    set gk := ∇ prob.f (ptctrSeq params prob x₀ k).x
    have h0 : ‖(projMatrix prob.A).toEuclideanLin gk‖ ≤ ‖projMatrix prob.A‖ * ‖gk‖ :=
      Matrix.l2_opNorm_mulVec (projMatrix prob.A) gk
    have h1 : ‖projMatrix prob.A‖ * ‖gk‖ ≤ 1 * Mg :=
      mul_le_mul (l2_opNorm_projMatrix_le_one prob.A) hg_x (norm_nonneg gk) zero_le_one
    rw [one_mul] at h1
    exact h0.trans h1
  have h_liminf_le : Filter.liminf (fun k : ℕ ↦ ‖(ptctrSeq params prob x₀ k).pg‖) Filter.atTop ≤
      params.eps := by
    let u : ℕ → ℝ := fun k ↦ ‖(ptctrSeq params prob x₀ k).pg‖
    change Filter.liminf u Filter.atTop ≤ params.eps
    have h_bdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
      ⟨0, Filter.eventually_atTop.mpr ⟨0, fun k _ ↦ norm_nonneg _⟩⟩
    by_contra hnot
    push Not at hnot
    let c := (params.eps + Filter.liminf u Filter.atTop) / 2
    have hc_gt : params.eps < c := by dsimp [c]; linarith
    have hc_lt : c < Filter.liminf u Filter.atTop := by dsimp [c]; linarith
    have hc_ev : ∀ᶠ k in Filter.atTop, c < u k :=
      Filter.eventually_lt_of_lt_liminf hc_lt h_bdd_below
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hc_ev
    have h_all_gt_eps : ∀ k : ℕ, params.eps < ‖(ptctrSeq params prob x₀ k).pg‖ := by
      intro k
      by_cases hkN : N ≤ k
      · exact hc_gt.trans (hN k hkN)
      · by_contra hle
        push Not at hle
        have hconst := ptctrSeq_const_of_norm_le params prob x₀ hle N (Nat.le_of_not_ge hkN)
        have hN_gt : params.eps < ‖(ptctrSeq params prob x₀ N).pg‖ := hc_gt.trans (hN N le_rfl)
        rw [hconst] at hN_gt
        exact not_lt_of_ge hle hN_gt
    let I0 := Finset.range (N + 1)
    have hI0_ne : I0.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    set min_init := I0.inf' hI0_ne (fun k ↦ ‖(ptctrSeq params prob x₀ k).pg‖)
    set eps_pg := min c min_init
    have hmin_init_gt : params.eps < min_init :=
      (Finset.lt_inf'_iff hI0_ne).mpr fun k _ ↦ h_all_gt_eps k
    have heps_lt : params.eps < eps_pg := lt_min hc_gt hmin_init_gt
    have heps_pg : 0 < eps_pg := lt_of_le_of_lt hadm.2.2.2.2.2.2.2.2 heps_lt
    have hpg_ge : ∀ k : ℕ, eps_pg ≤ ‖(ptctrSeq params prob x₀ k).pg‖ := by
      intro k
      by_cases hkN : N ≤ k
      · exact (min_le_left _ _).trans (hN k hkN).le
      · have hk_mem : k ∈ I0 := Finset.mem_range.mpr (by omega)
        exact (min_le_right _ _).trans (Finset.inf'_le _ hk_mem)
    obtain ⟨delta_dt, hdelta_pos, hdt_ge⟩ :=
      ptctr_dt_lower_bound hadm hFull hx0 hf hSf_bdd hLc hMB_pos heps_pg heps_lt hLip hB_bdd hpg_ge
    have hS_inf := ptctr_accept_set_infinite hadm prob x₀ h_all_gt_eps hdelta_pos hdt_ge
    set CH := 1 / (params.gamma2 * delta_dt) + MB
    have hdt_lb_pos : 0 < params.gamma2 * delta_dt := mul_pos hadm.2.2.2.2.2.2.1 hdelta_pos
    have hCH_pos : 0 < CH := by positivity
    set cd := (CH⁻¹ * eps_pg ^ 2) / Mg
    have hcd_pos : 0 < cd := div_pos (mul_pos (inv_pos.mpr hCH_pos) (sq_pos_of_pos heps_pg)) hMg_pos
    set delta_f := params.etaA * ((1 / 2 : ℝ) * eps_pg * min cd (eps_pg / (3 * MB)))
    have hdelta_f_pos : 0 < delta_f :=
      mul_pos hadm.1 (mul_pos (mul_pos (by norm_num) heps_pg)
        (lt_min hcd_pos (div_pos heps_pg (by positivity))))
    have hsum_bound : ∀ M : ℕ,
        ∑ k ∈ Finset.range M,
          ((ptctrSeq params prob x₀ k).fVal - (ptctrSeq params prob x₀ (k + 1)).fVal) ≤
        prob.f x₀ - fMin := by
      intro M
      have htel : ∑ k ∈ Finset.range M,
          ((ptctrSeq params prob x₀ k).fVal - (ptctrSeq params prob x₀ (k + 1)).fVal) =
          (ptctrSeq params prob x₀ 0).fVal - (ptctrSeq params prob x₀ M).fVal :=
        Finset.sum_range_sub' (fun k ↦ (ptctrSeq params prob x₀ k).fVal) M
      rw [htel]
      have hx0_eq : prob.A.toEuclideanLin x₀ = prob.b :=
        (LinearEqProblem.isFeasible_iff prob x₀).mp hx0
      have hf0 : (ptctrSeq params prob x₀ 0).fVal = prob.f x₀ := by
        rw [ptctrSeq_fVal_eq, ptctrSeq_zero, ptctrInit_x,
          projectReduced_eq_self_of_isFeasible hFull hx0_eq]
      have hfM : fMin ≤ (ptctrSeq params prob x₀ M).fVal := by
        rw [ptctrSeq_fVal_eq]
        exact (hbounds _ (ptctrSeq_mem_constrainedSublevelSet hadm hFull hx0 M)).2.2
      exact sub_le_sub hf0.le hfM
    obtain ⟨k, hk_acc, hk_lt⟩ := exists_mem_infinite_lt_of_sum_range_le
      (fun k ↦ sub_nonneg.mpr (ptctrSeq_fVal_succ_le hadm prob x₀ k))
      hsum_bound hS_inf hdelta_f_pos
    set st := ptctrSeq params prob x₀ k
    have hn_pos : 0 < n := by
      by_contra hn0
      have : n = 0 := Nat.eq_zero_of_not_pos hn0
      subst this
      have : st.pg = 0 := Subsingleton.elim _ _
      have h0 : ‖st.pg‖ = 0 := by rw [this, norm_zero]
      exact not_lt_of_ge (hpg_ge k) (h0 ▸ heps_pg)
    have hne : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    have hpd : PtctrPDCond prob.A st.dt st.B :=
      ptctrPDCond_of_etaA_lt_stepRatio prob st hadm.1.le hk_acc
    have hdt_k : 0 < st.dt := ptctrSeq_dt_pos hadm prob x₀ k
    have hH1_norm : ‖ptctrSubMatrix st.dt st.B‖ ≤ CH := by
      calc ‖ptctrSubMatrix st.dt st.B‖
          ≤ ‖(1 / st.dt) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ + ‖st.B‖ := norm_add_le _ _
        _ ≤ (1 / st.dt) * 1 + MB := by
            rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hdt_k.le)]
            exact add_le_add (mul_le_mul_of_nonneg_left l2_opNorm_one_le
              (one_div_nonneg.mpr hdt_k.le)) (hB_bdd k)
        _ ≤ 1 / (params.gamma2 * delta_dt) + MB := by
            linarith [one_div_le_one_div_of_le hdt_lb_pos (hdt_ge k)]
    have hH1_pos : 0 < ‖ptctrSubMatrix st.dt st.B‖ := by
      rw [hpd.2.posSemidef.l2_opNorm_eq_maxEigenvalue]
      exact hpd.2.minEigenvalue_pos.trans_le hpd.2.isHermitian.minEigenvalue_le_maxEigenvalue
    set d := ptctrSearchDir st.dt st.B st.pg
    set Pd := (projMatrix prob.A).toEuclideanLin d
    have hP_sym : ((projMatrix prob.A).toEuclideanLin : _ →ₗ[ℝ] _).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_projMatrix prob.A)
    have hPpg : (projMatrix prob.A).toEuclideanLin st.pg = st.pg := by
      rw [ptctrSeq_pg_eq params prob x₀ k, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        projMatrix_mul_self]
    have hinner_Pd :
        ⟪st.pg, Pd⟫_ℝ = -⟪st.pg, (ptctrSubMatrix st.dt st.B)⁻¹.toEuclideanLin st.pg⟫_ℝ := by
      have hadj : ⟪st.pg, Pd⟫_ℝ = ⟪(projMatrix prob.A).toEuclideanLin st.pg, d⟫_ℝ :=
        (hP_sym _ _).symm
      rw [hadj, hPpg]
      have hdet : IsUnit (ptctrSubMatrix st.dt st.B).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hpd.2.isUnit
      have hd_eq : (ptctrSubMatrix st.dt st.B).toEuclideanLin d = -st.pg :=
        ptctrSubMatrix_mul_searchDir hpd.2 st.pg
      have hinv_pg : (ptctrSubMatrix st.dt st.B)⁻¹.toEuclideanLin st.pg = -d := by
        have h1 := congrArg (ptctrSubMatrix st.dt st.B)⁻¹.toEuclideanLin hd_eq
        rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
          Matrix.nonsing_inv_mul _ hdet, Matrix.toLpLin_one, LinearMap.id_apply, map_neg] at h1
        exact neg_eq_iff_eq_neg.mp h1.symm
      rw [hinv_pg, inner_neg_right, neg_neg]
    have hquad_low : CH⁻¹ * eps_pg ^ 2 ≤
        ⟪st.pg, (ptctrSubMatrix st.dt st.B)⁻¹.toEuclideanLin st.pg⟫_ℝ := by
      have h1 : ‖ptctrSubMatrix st.dt st.B‖⁻¹ * ‖st.pg‖ ^ 2 ≤
          ⟪st.pg, (ptctrSubMatrix st.dt st.B)⁻¹.toEuclideanLin st.pg⟫_ℝ := by
        simpa only [RCLike.re_to_real] using (hpd.2.inv_quadratic_bounds st.pg).1
      have h2 : CH⁻¹ * eps_pg ^ 2 ≤ ‖ptctrSubMatrix st.dt st.B‖⁻¹ * ‖st.pg‖ ^ 2 :=
        mul_le_mul (inv_anti₀ hH1_pos hH1_norm)
          (pow_le_pow_left₀ heps_pg.le (hpg_ge k) 2) (sq_nonneg _) (inv_nonneg.mpr hH1_pos.le)
      exact h2.trans h1
    have hcs_Pd : CH⁻¹ * eps_pg ^ 2 ≤ Mg * ‖Pd‖ := by
      have h1 : CH⁻¹ * eps_pg ^ 2 ≤ |⟪st.pg, Pd⟫_ℝ| := by
        rw [hinner_Pd, abs_neg]
        exact hquad_low.trans (le_abs_self _)
      have h2 : |⟪st.pg, Pd⟫_ℝ| ≤ Mg * ‖Pd‖ :=
        (abs_real_inner_le_norm st.pg Pd).trans
          (mul_le_mul_of_nonneg_right (hpg_bdd_above k) (norm_nonneg Pd))
      exact h1.trans h2
    have hPd_ge : cd ≤ ‖Pd‖ := (div_le_iff₀' hMg_pos).mpr hcs_Pd
    obtain ⟨_, hdec⟩ := ptctrSeq_accept_decrease hadm prob x₀ (h_all_gt_eps k) hk_acc
    have hlem31 := ptctr_quadApprox_decrease_state prob.A st
      (ptctrSeq_pg_eq params prob x₀ k) hdt_k (ptctrSeq_B_isSymm params prob x₀ k) hpd
    have hB_pd := ptctrSeq_B_posDef params prob x₀ k
    have hB_norm_pos : 0 < ‖st.B‖ := by
      rw [hB_pd.posSemidef.l2_opNorm_eq_maxEigenvalue]
      exact hB_pd.minEigenvalue_pos.trans_le hB_pd.isHermitian.minEigenvalue_le_maxEigenvalue
    have h3MB_pos : 0 < 3 * MB := by positivity
    have h3B_pos : 0 < 3 * ‖st.B‖ := mul_pos (by norm_num) hB_norm_pos
    have hB_k : ‖st.B‖ ≤ MB := hB_bdd k
    have hpg_k : eps_pg ≤ ‖st.pg‖ := hpg_ge k
    have hdiv_ge : eps_pg / (3 * MB) ≤ ‖st.pg‖ / (3 * ‖st.B‖) :=
      (div_le_div_iff₀ h3MB_pos h3B_pos).mpr (by nlinarith)
    have hmin_ge : min cd (eps_pg / (3 * MB)) ≤ min ‖Pd‖ (‖st.pg‖ / (3 * ‖st.B‖)) :=
      min_le_min hPd_ge hdiv_ge
    have hmodel_ge : (1 / 2 : ℝ) * eps_pg * min cd (eps_pg / (3 * MB)) ≤
        ptctrQuadApprox st.fVal st.g st.B st.x st.x -
          ptctrQuadApprox st.fVal st.g st.B st.x (ptctrTrialPoint prob.A st) := by
      calc (1 / 2 : ℝ) * eps_pg * min cd (eps_pg / (3 * MB))
          ≤ (1 / 2 : ℝ) * ‖st.pg‖ * min ‖Pd‖ (‖st.pg‖ / (3 * ‖st.B‖)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hpg_ge k) (by norm_num)) hmin_ge
              (le_min hcd_pos.le (div_nonneg heps_pg.le h3MB_pos.le)) (by positivity)
        _ ≤ ptctrQuadApprox st.fVal st.g st.B st.x st.x -
              ptctrQuadApprox st.fVal st.g st.B st.x (ptctrTrialPoint prob.A st) := hlem31
    have hstep_ge : delta_f ≤ st.fVal - (ptctrSeq params prob x₀ (k + 1)).fVal :=
      (mul_le_mul_of_nonneg_left hmodel_ge hadm.1.le).trans hdec
    have hcontra : st.fVal - (ptctrSeq params prob x₀ (k + 1)).fVal < delta_f := hk_lt
    exact not_lt_of_ge hstep_ge hcontra
  exact h_liminf_le

/-- **Theorem 1 (Global first-order convergence of Ptctr)**: in the non-terminating ideal
regime `params.eps = 0` under `params.Admissible`, `FullRowRank prob.A`, feasible `x₀`, `C²`
objective `prob.f` with `Lc`-Lipschitz Hessian (`0 < Lc`), bounded constrained sublevel set
`constrainedSublevelSet prob x₀`, and bounded quasi-Newton matrices `‖B_k‖ ≤ MB` (`0 < MB`),
`liminf_{k → ∞} ‖p_{g_k}‖ = 0`. -/
theorem ptctr_liminf_norm_pg_eq_zero {m n : ℕ} {params : PtctrParams} (hadm : params.Admissible)
    (heps : params.eps = 0) {prob : LinearEqProblem m n} (hFull : FullRowRank prob.A)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx0 : prob.IsFeasible x₀)
    (hf : ContDiff ℝ 2 prob.f)
    (hSf_bdd : Bornology.IsBounded (constrainedSublevelSet prob x₀))
    {Lc MB : ℝ} (hLc : 0 < Lc) (hMB_pos : 0 < MB)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖Optimization.gradHessian prob.f x - Optimization.gradHessian prob.f y‖ ≤ Lc * ‖x - y‖)
    (hB_bdd : ∀ k : ℕ, ‖(ptctrSeq params prob x₀ k).B‖ ≤ MB) :
    Filter.liminf (fun k : ℕ ↦ ‖(ptctrSeq params prob x₀ k).pg‖) Filter.atTop = 0 := by
  let u : ℕ → ℝ := fun k ↦ ‖(ptctrSeq params prob x₀ k).pg‖
  change Filter.liminf u Filter.atTop = 0
  have hle : Filter.liminf u Filter.atTop ≤ 0 := by
    rw [← heps]
    exact ptctr_liminf_norm_pg_le_eps hadm hFull hx0 hf hSf_bdd hLc hMB_pos hLip hB_bdd
  have hSf_comp : IsCompact (constrainedSublevelSet prob x₀) :=
    isCompact_constrainedSublevelSet hf.continuous hSf_bdd
  obtain ⟨Mg, _, _, _, _, hbounds⟩ :=
    exists_grad_gradHessian_obj_bounds_of_isCompact hf hSf_comp
  have h_cobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u :=
    ⟨Mg, fun a ha ↦ by
      obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp ha
      have hmem := ptctrSeq_mem_constrainedSublevelSet hadm hFull hx0 k
      obtain ⟨hg_x, _, _⟩ := hbounds _ hmem
      have hpg_le : u k ≤ Mg := by
        dsimp [u]
        rw [ptctrSeq_pg_eq params prob x₀ k, ptctrSeq_g_eq params prob x₀ k]
        set gk := ∇ prob.f (ptctrSeq params prob x₀ k).x
        have h0 : ‖(projMatrix prob.A).toEuclideanLin gk‖ ≤ ‖projMatrix prob.A‖ * ‖gk‖ :=
          Matrix.l2_opNorm_mulVec (projMatrix prob.A) gk
        have h1 : ‖projMatrix prob.A‖ * ‖gk‖ ≤ 1 * Mg :=
          mul_le_mul (l2_opNorm_projMatrix_le_one prob.A) hg_x (norm_nonneg gk) zero_le_one
        rw [one_mul] at h1
        exact h0.trans h1
      exact (hk k le_rfl).trans hpg_le⟩
  have hge : 0 ≤ Filter.liminf u Filter.atTop := by
    by_contra hlt
    push Not at hlt
    obtain ⟨N, _, hN⟩ := (Filter.frequently_atTop.mp
      (Filter.frequently_lt_of_liminf_lt h_cobdd hlt)) 0
    exact not_lt_of_ge (norm_nonneg (ptctrSeq params prob x₀ N).pg) hN
  exact le_antisymm hle hge

end GlobalConvergenceTheorem

end Papers.arxiv_2005_05965
