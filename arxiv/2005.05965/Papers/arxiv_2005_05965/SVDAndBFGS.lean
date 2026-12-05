module

/- Source paper attribution (adapted work):
Title: Continuation Method with the Trusty Time-stepping Scheme for Linearly Constrained
  Optimization with Noisy Data
Authors: Xin-long Luo, Jia-hui Lv, Geng Sun
Source: arXiv:2005.05965v3, https://arxiv.org/abs/2005.05965
License / Dedication: CC0 1.0 Universal (Public Domain Dedication),
  https://creativecommons.org/publicdomain/zero/1.0/
Legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 4(b) of CC0 1.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Constraint-Plane Projection, Reduced SVD Preprocessing, and BFGS Updates

Formalization of Sections 2.2, 2.3 (feasibility preservation), 2.4, and 2.5 of
Luo–Lv–Sun (`arXiv:2005.05965v3`), covering affine constraint-plane projection,
rank-revealing SVD preprocessing of noisy or rank-deficient linear constraints,
infeasible-initial-point projection, and BFGS hereditary positive definiteness.

## Main declarations

* **Section 2.2 (Constraint-plane projection)**:
  `Papers.arxiv_2005_05965.projectToAffine`,
  `Papers.arxiv_2005_05965.toEuclideanLin_projectToAffine`,
  `Papers.arxiv_2005_05965.norm_sub_sq_eq_projectToAffine`,
  `Papers.arxiv_2005_05965.projectToAffine_isMin_iff`,
  `Papers.arxiv_2005_05965.projectToAffine_isUniqueMin`,
  `Papers.arxiv_2005_05965.projectToAffine_add_eq`,
  `Papers.arxiv_2005_05965.kerProjector_grad_eq`.
* **Section 2.4 (Reduced SVD preprocessing & infeasible initial point)**:
  `Papers.arxiv_2005_05965.rank_le_min`,
  `Papers.arxiv_2005_05965.reducedU`, `Papers.arxiv_2005_05965.reducedV`,
  `Papers.arxiv_2005_05965.reducedSigma`, `Papers.arxiv_2005_05965.reducedRhs`,
  `Papers.arxiv_2005_05965.reducedSigma_pos`, `Papers.arxiv_2005_05965.reducedSigma_antitone`,
  `Papers.arxiv_2005_05965.reducedU_transpose_mul_self`,
  `Papers.arxiv_2005_05965.reducedV_transpose_mul_self`,
  `Papers.arxiv_2005_05965.eq_reducedU_mul_diagonal_mul_reducedV_transpose`,
  `Papers.arxiv_2005_05965.injective_reducedV_mulVec`,
  `Papers.arxiv_2005_05965.ker_toEuclideanLin_eq_ker_reducedV_transpose`,
  `Papers.arxiv_2005_05965.kerProjector_eq_kerProjector_reducedV_transpose`,
  `Papers.arxiv_2005_05965.kerProjector_eq_one_sub_reducedV_mul_transpose`,
  `Papers.arxiv_2005_05965.isLeastSquaresSol_iff_reducedV_transpose_eq`,
  `Papers.arxiv_2005_05965.toEuclideanLin_eq_iff_reducedV_transpose_eq_of_consistent`,
  `Papers.arxiv_2005_05965.projectReduced`,
  `Papers.arxiv_2005_05965.projectReduced_eq_projectToAffine_reducedV_transpose`,
  `Papers.arxiv_2005_05965.reducedV_transpose_toEuclideanLin_projectReduced`,
  `Papers.arxiv_2005_05965.isLeastSquaresSol_projectReduced`,
  `Papers.arxiv_2005_05965.projectReduced_isUniqueMin`,
  `Papers.arxiv_2005_05965.toEuclideanLin_projectReduced_of_consistent`,
  `Papers.arxiv_2005_05965.projectReduced_eq_projectToAffine`.
* **Section 2.5 (BFGS updating and Cholesky proof analysis)**:
  `Papers.arxiv_2005_05965.bfgsUpdate_eq_sub_mul_vecMulVec_mul_of_isSymm`,
  `Papers.arxiv_2005_05965.bfgsUpdate_isSymm_posDef_secant`,
  `Papers.arxiv_2005_05965.dotProduct_bfgsUpdate_mulVec_via_cholesky`,
  `Papers.arxiv_2005_05965.dotProduct_bfgsUpdate_mulVec_nonneg_of_cholesky`,
  `Papers.arxiv_2005_05965.erratum2_cholesky_cs_equality_counterexample`,
  `Papers.arxiv_2005_05965.bfgs_cs_equality_repaired`.

## Source correspondence

Anchored to `ptctr_bold.tex` (lines 400–675, `arXiv:2005.05965v3`):

* Section 2.2 & Section 2.3 feasibility (Eqs. (23)–(25), Eq. (27)): `projectToAffine`,
  `toEuclideanLin_projectToAffine`, `projectToAffine_isUniqueMin`, `projectToAffine_add_eq`,
  `kerProjector_grad_eq`.
* Section 2.4 (Eqs. (31)–(32), Eqs. (34)–(38)):
  `reducedU`, `reducedV`, `reducedSigma`, `reducedRhs`, `reducedSigma_pos`,
  `reducedU_transpose_mul_self`, `reducedV_transpose_mul_self`,
  `eq_reducedU_mul_diagonal_mul_reducedV_transpose`, `injective_reducedV_mulVec`,
  `ker_toEuclideanLin_eq_ker_reducedV_transpose`,
  `kerProjector_eq_kerProjector_reducedV_transpose`,
  `kerProjector_eq_one_sub_reducedV_mul_transpose`,
  `isLeastSquaresSol_iff_reducedV_transpose_eq`,
  `toEuclideanLin_eq_iff_reducedV_transpose_eq_of_consistent`,
  `projectReduced`, `reducedV_transpose_toEuclideanLin_projectReduced`,
  `projectReduced_isUniqueMin`, `toEuclideanLin_projectReduced_of_consistent`,
  `projectReduced_eq_projectToAffine`.
* Section 2.5 (Eqs. (39)–(40)):
  `Optimization.bfgsUpdate`, `Optimization.isSymm_bfgsUpdate`, `Optimization.bfgsUpdate_mulVec`,
  `Optimization.posDef_bfgsUpdate`, `bfgsUpdate_eq_sub_mul_vecMulVec_mul_of_isSymm`,
  `bfgsUpdate_isSymm_posDef_secant`, `dotProduct_bfgsUpdate_mulVec_via_cholesky`,
  `dotProduct_bfgsUpdate_mulVec_nonneg_of_cholesky`,
  `erratum2_cholesky_cs_equality_counterexample`, `bfgs_cs_equality_repaired`. In the
  Cauchy–Schwarz equality case `Lᵀ z = t Lᵀ s` after Eq. (40) (`ptctr_bold.tex` lines 665–668),
  invertibility yields `z = t s` and `(zᵀ y)² / (yᵀ s) = t² (yᵀ s)` (see
  `Papers/arxiv_2005_05965/README.md`, `## Formalization Notes`).
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2005_05965

/-! ### 1. Section 2.2: Constraint Plane Projection and Null-Space Projector -/

section ConstraintProjection

/-- Orthogonal projection of `xp` onto the affine constraint plane `{x | A x = b}` via the
full-row-rank right-inverse formula `xp + Aᵀ (A Aᵀ)⁻¹ (b - A xp)`. -/
noncomputable def projectToAffine {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xp : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  xp + (Aᵀ * (A * Aᵀ)⁻¹).toEuclideanLin (b - A.toEuclideanLin xp)

/-- Definitional unfolding of `Papers.arxiv_2005_05965.projectToAffine`. -/
theorem projectToAffine_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xp : EuclideanSpace ℝ (Fin n)) :
    projectToAffine A b xp =
      xp + (Aᵀ * (A * Aᵀ)⁻¹).toEuclideanLin (b - A.toEuclideanLin xp) := rfl

@[simp, grind =]
theorem projectToAffine_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xp : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    projectToAffine A b xp i =
      xp i + ((Aᵀ * (A * Aᵀ)⁻¹) *ᵥ (b.ofLp - A *ᵥ xp.ofLp)) i := rfl

private lemma toEuclideanLin_mul_apply {p q r : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (N : Matrix (Fin q) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- When `Aᵀ.mulVec` is injective, `projectToAffine A b xp` satisfies `A x = b`. -/
theorem toEuclideanLin_projectToAffine {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective Aᵀ.mulVec) (b : EuclideanSpace ℝ (Fin m))
    (xp : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin (projectToAffine A b xp) = b := by
  rw [projectToAffine_def, map_add, ← toEuclideanLin_mul_apply,
    Optimization.mul_rightInverse_eq_one hA]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

/-- Pythagorean decomposition `‖y - xp‖ ^ 2 = ‖y - p‖ ^ 2 + ‖p - xp‖ ^ 2` for
`p = projectToAffine A b xp` and any feasible point `y` satisfying `A y = b` when `Aᵀ.mulVec` is
injective. -/
theorem norm_sub_sq_eq_projectToAffine {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective Aᵀ.mulVec) (b : EuclideanSpace ℝ (Fin m))
    (xp : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)}
    (hy : A.toEuclideanLin y = b) :
    ‖y - xp‖ ^ 2 = ‖y - projectToAffine A b xp‖ ^ 2 + ‖projectToAffine A b xp - xp‖ ^ 2 := by
  let p : EuclideanSpace ℝ (Fin n) := projectToAffine A b xp
  let u : EuclideanSpace ℝ (Fin m) := (A * Aᵀ)⁻¹.toEuclideanLin (b - A.toEuclideanLin xp)
  have hp_sub : p - xp = Aᵀ.toEuclideanLin u := by
    dsimp [p, u]
    rw [projectToAffine_def, add_sub_cancel_left, toEuclideanLin_mul_apply]
  have hAy : A.toEuclideanLin (y - p) = 0 := by
    rw [map_sub, hy, toEuclideanLin_projectToAffine hA b xp, sub_self]
  have horth : ⟪y - p, p - xp⟫_ℝ = 0 := by
    rw [hp_sub, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, hAy,
      inner_zero_left]
  have hsplit : y - xp = (y - p) + (p - xp) := (sub_add_sub_cancel y p xp).symm
  rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ horth,
    ← sq, ← sq]

/-- Characterization of minimizers of `x ↦ ‖x - xp‖ ^ 2` over `{x | A x = b}` when `Aᵀ.mulVec`
is injective. -/
theorem projectToAffine_isMin_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective Aᵀ.mulVec) (b : EuclideanSpace ℝ (Fin m))
    (xp x : EuclideanSpace ℝ (Fin n)) :
    (A.toEuclideanLin x = b ∧
      ∀ y : EuclideanSpace ℝ (Fin n),
        A.toEuclideanLin y = b → ‖x - xp‖ ^ 2 ≤ ‖y - xp‖ ^ 2) ↔
      x = projectToAffine A b xp := by
  constructor
  · rintro ⟨hx, hmin⟩
    have hle := hmin (projectToAffine A b xp) (toEuclideanLin_projectToAffine hA b xp)
    have hpyth := norm_sub_sq_eq_projectToAffine hA b xp hx
    have hzero : ‖x - projectToAffine A b xp‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · rintro rfl
    refine ⟨toEuclideanLin_projectToAffine hA b xp, fun y hy ↦ ?_⟩
    rw [norm_sub_sq_eq_projectToAffine hA b xp hy]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- When `Aᵀ.mulVec` is injective, `projectToAffine A b xp` is the unique minimizer of
`x ↦ ‖x - xp‖ ^ 2` subject to `A x = b`. -/
theorem projectToAffine_isUniqueMin {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective Aᵀ.mulVec) (b : EuclideanSpace ℝ (Fin m))
    (xp : EuclideanSpace ℝ (Fin n)) :
    (∃! x : EuclideanSpace ℝ (Fin n),
      A.toEuclideanLin x = b ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          A.toEuclideanLin y = b → ‖x - xp‖ ^ 2 ≤ ‖y - xp‖ ^ 2) ∧
      (A.toEuclideanLin (projectToAffine A b xp) = b ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          A.toEuclideanLin y = b → ‖projectToAffine A b xp - xp‖ ^ 2 ≤ ‖y - xp‖ ^ 2) := by
  have hmin :
      A.toEuclideanLin (projectToAffine A b xp) = b ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          A.toEuclideanLin y = b → ‖projectToAffine A b xp - xp‖ ^ 2 ≤ ‖y - xp‖ ^ 2 :=
    (projectToAffine_isMin_iff hA b xp (projectToAffine A b xp)).mpr rfl
  refine ⟨⟨projectToAffine A b xp, hmin, fun x hx ↦ ?_⟩, hmin⟩
  exact (projectToAffine_isMin_iff hA b xp x).mp hx

/-- Projecting a shifted iterate `xk + d` from a feasible point `xk` (`A xk = b`) produces
`xk + (kerProjector A) d` whenever `Aᵀ.mulVec` is injective. -/
theorem projectToAffine_add_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective Aᵀ.mulVec) {b : EuclideanSpace ℝ (Fin m)}
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : A.toEuclideanLin xk = b)
    (d : EuclideanSpace ℝ (Fin n)) :
    projectToAffine A b (xk + d) = xk + (Optimization.kerProjector A).toEuclideanLin d := by
  rw [projectToAffine_def, map_add, hxk, sub_add_cancel_left, map_neg,
    ← toEuclideanLin_mul_apply, Optimization.kerProjector_eq_one_sub_transpose_mul_inv_mul hA,
    map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
    sub_eq_add_neg]
  abel

/-- Under `Function.Injective Aᵀ.mulVec`, adding the multiplier update
`Aᵀ (-((A * Aᵀ)⁻¹ * A) g)` to `g` yields `(kerProjector A) g`. -/
theorem kerProjector_grad_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective Aᵀ.mulVec) (g : EuclideanSpace ℝ (Fin n)) :
    g + Aᵀ.toEuclideanLin (-((A * Aᵀ)⁻¹ * A).toEuclideanLin g) =
      (Optimization.kerProjector A).toEuclideanLin g := by
  rw [map_neg, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
    Optimization.kerProjector_eq_one_sub_transpose_mul_inv_mul hA, map_sub, LinearMap.sub_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, sub_eq_add_neg]

end ConstraintProjection

/-! ### 2. Section 2.4: Reduced SVD Preprocessing and Infeasible Initial Point -/

section ReducedSVD

/-- The rank of an `m × n` real matrix is at most `min m n`. -/
theorem rank_le_min {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : A.rank ≤ min m n :=
  le_min (by simpa only [Fintype.card_fin] using A.rank_le_card_height)
    (by simpa only [Fintype.card_fin] using A.rank_le_card_width)

/-- Reduced `m × r` left singular-vector matrix `U_r` (`r = A.rank`) from
`Matrix.canonicalThinSVD A`. -/
noncomputable def reducedU {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin A.rank) ℝ :=
  (Matrix.canonicalThinSVD A).U.submatrix id (Fin.castLE (rank_le_min A))

/-- Definitional unfolding of `Papers.arxiv_2005_05965.reducedU`. -/
theorem reducedU_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    reducedU A = (Matrix.canonicalThinSVD A).U.submatrix id (Fin.castLE (rank_le_min A)) := rfl

@[simp, grind =]
theorem reducedU_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (k : Fin A.rank) :
    reducedU A i k = (Matrix.canonicalThinSVD A).U i (Fin.castLE (rank_le_min A) k) := rfl

/-- Reduced `n × r` right singular-vector matrix `V_r` (`r = A.rank`) from
`Matrix.canonicalThinSVD A`. -/
noncomputable def reducedV {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin A.rank) ℝ :=
  (Matrix.canonicalThinSVD A).V.submatrix id (Fin.castLE (rank_le_min A))

/-- Definitional unfolding of `Papers.arxiv_2005_05965.reducedV`. -/
theorem reducedV_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    reducedV A = (Matrix.canonicalThinSVD A).V.submatrix id (Fin.castLE (rank_le_min A)) := rfl

@[simp, grind =]
theorem reducedV_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) (k : Fin A.rank) :
    reducedV A j k = (Matrix.canonicalThinSVD A).V j (Fin.castLE (rank_le_min A) k) := rfl

/-- Vector of the `r = A.rank` positive singular values extracted from
`Matrix.canonicalThinSVD A`. -/
noncomputable def reducedSigma {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Fin A.rank → ℝ :=
  fun k ↦ (Matrix.canonicalThinSVD A).s (Fin.castLE (rank_le_min A) k)

/-- Definitional unfolding of `Papers.arxiv_2005_05965.reducedSigma`. -/
theorem reducedSigma_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    reducedSigma A = fun k ↦ (Matrix.canonicalThinSVD A).s (Fin.castLE (rank_le_min A) k) := rfl

@[simp, grind =]
theorem reducedSigma_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin A.rank) :
    reducedSigma A k = (Matrix.canonicalThinSVD A).s (Fin.castLE (rank_le_min A) k) := rfl

/-- Reduced right-hand side `b_r = (U_rᵀ b) ./ σ_r` of the reduced constraint system
`V_rᵀ x = b_r`. -/
noncomputable def reducedRhs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin A.rank) :=
  WithLp.toLp 2 fun k : Fin A.rank ↦ ((reducedU A)ᵀ.toEuclideanLin b) k / reducedSigma A k

/-- Definitional unfolding of `Papers.arxiv_2005_05965.reducedRhs`. -/
theorem reducedRhs_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    reducedRhs A b =
      WithLp.toLp 2 fun k : Fin A.rank ↦ ((reducedU A)ᵀ.toEuclideanLin b) k / reducedSigma A k :=
  rfl

@[simp, grind =]
theorem reducedRhs_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (k : Fin A.rank) :
    reducedRhs A b k = ((reducedU A)ᵀ *ᵥ b.ofLp) k / reducedSigma A k := rfl

/-- All `A.rank` singular values retained in `reducedSigma A` are strictly positive. -/
theorem reducedSigma_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin A.rank) :
    0 < reducedSigma A k :=
  ((Matrix.isOrderedThinSVD_canonicalThinSVD A).singularValues_pos_iff_lt_rank
    (Fin.castLE (rank_le_min A) k)).mpr k.isLt

/-- The singular values in `reducedSigma A` are ordered nonincreasingly. -/
theorem reducedSigma_antitone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (reducedSigma A) :=
  fun _ _ h ↦ (Matrix.isOrderedThinSVD_canonicalThinSVD A).2 h

private lemma submatrix_transpose_mul_self_eq_one {p q r : ℕ} (hrq : r ≤ q)
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Qᵀ * Q = 1) :
    (Q.submatrix id (Fin.castLE hrq))ᵀ * Q.submatrix id (Fin.castLE hrq) = 1 := by
  ext a b
  have hab := congrFun (congrFun hQ (Fin.castLE hrq a)) (Fin.castLE hrq b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hrq).eq_iff] using hab

/-- The reduced left singular-vector matrix `reducedU A` has orthonormal columns:
`U_rᵀ * U_r = 1`. -/
theorem reducedU_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (reducedU A)ᵀ * reducedU A = 1 :=
  submatrix_transpose_mul_self_eq_one (rank_le_min A)
    (Matrix.isOrthonormalCols_iff.mp (Matrix.isOrderedThinSVD_canonicalThinSVD A).1.1)

/-- The reduced right singular-vector matrix `reducedV A` has orthonormal columns:
`V_rᵀ * V_r = 1`. -/
theorem reducedV_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (reducedV A)ᵀ * reducedV A = 1 :=
  submatrix_transpose_mul_self_eq_one (rank_le_min A)
    (Matrix.isOrthonormalCols_iff.mp (Matrix.isOrderedThinSVD_canonicalThinSVD A).1.2.1)

/-- Reduced SVD reconstruction: `A = reducedU A * diagonal (reducedSigma A) * (reducedV A)ᵀ`. -/
theorem eq_reducedU_mul_diagonal_mul_reducedV_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A = reducedU A * Matrix.diagonal (reducedSigma A) * (reducedV A)ᵀ := by
  let D := Matrix.canonicalThinSVD A
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD A
  have hA : A = D.eval := hD.1.2.2.2
  ext i j
  conv_lhs => rw [hA]
  rw [Matrix.CompactSVD.eval_apply, Matrix.mul_apply]
  have hrhs :
      ∑ k : Fin A.rank, (reducedU A * Matrix.diagonal (reducedSigma A)) i k * (reducedV A)ᵀ k j =
        ∑ k : Fin A.rank, D.U i (Fin.castLE (rank_le_min A) k) *
          D.s (Fin.castLE (rank_le_min A) k) * D.V j (Fin.castLE (rank_le_min A) k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, reducedU_apply, reducedSigma_apply,
      reducedV_apply]
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun k : Fin (min m n) ↦ (k : ℕ) < A.rank)
    (Finset.subset_univ _)]
  · symm
    rw [hrhs]
    refine Finset.sum_bij (fun k _ ↦ Fin.castLE (rank_le_min A) k)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective (rank_le_min A) h)
      (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  · intro k _ hk
    have hnot : ¬ (k : ℕ) < A.rank := by simpa using hk
    have hs0 : D.s k = 0 :=
      le_antisymm (not_lt.mp (fun hpos ↦ hnot ((hD.singularValues_pos_iff_lt_rank k).mp hpos)))
        (hD.1.2.2.1 k)
    simp [hs0]

private lemma transpose_eq_reducedV_mul_diagonal_mul_reducedU_transpose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Aᵀ = reducedV A * Matrix.diagonal (reducedSigma A) * (reducedU A)ᵀ := by
  conv_lhs => rw [eq_reducedU_mul_diagonal_mul_reducedV_transpose A]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

private lemma reducedU_transpose_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (reducedU A)ᵀ * A = Matrix.diagonal (reducedSigma A) * (reducedV A)ᵀ := by
  conv_lhs => enter [2]; rw [eq_reducedU_mul_diagonal_mul_reducedV_transpose A]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, reducedU_transpose_mul_self A, Matrix.one_mul]

private lemma transpose_mul_self_eq_reducedV {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Aᵀ * A = reducedV A * Matrix.diagonal (fun k ↦ reducedSigma A k ^ 2) * (reducedV A)ᵀ := by
  calc
    Aᵀ * A
        = (reducedV A * Matrix.diagonal (reducedSigma A) * (reducedU A)ᵀ) *
            (reducedU A * Matrix.diagonal (reducedSigma A) * (reducedV A)ᵀ) := by
          conv_lhs =>
            enter [1]; rw [transpose_eq_reducedV_mul_diagonal_mul_reducedU_transpose A]
          conv_lhs =>
            enter [2]; rw [eq_reducedU_mul_diagonal_mul_reducedV_transpose A]
    _ = reducedV A * Matrix.diagonal (reducedSigma A) * ((reducedU A)ᵀ * reducedU A) *
            Matrix.diagonal (reducedSigma A) * (reducedV A)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = reducedV A * (Matrix.diagonal (reducedSigma A) * Matrix.diagonal (reducedSigma A)) *
          (reducedV A)ᵀ := by
          rw [reducedU_transpose_mul_self A, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = reducedV A * Matrix.diagonal (fun k ↦ reducedSigma A k ^ 2) * (reducedV A)ᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3
          funext k
          exact (sq (reducedSigma A k)).symm

private lemma reducedRhs_eq_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    reducedRhs A b =
      (Matrix.diagonal (fun k ↦ (reducedSigma A k)⁻¹) * (reducedU A)ᵀ).toEuclideanLin b := by
  ext k
  rw [reducedRhs_apply, toEuclideanLin_mul_apply]
  change ((reducedU A)ᵀ *ᵥ b.ofLp) k / reducedSigma A k =
    (Matrix.diagonal (fun k ↦ (reducedSigma A k)⁻¹) *ᵥ
      ((reducedU A)ᵀ.toEuclideanLin b).ofLp) k
  rw [Matrix.mulVec_diagonal, div_eq_inv_mul]
  rfl

/-- The reduced right singular-vector matrix `reducedV A` has injective `mulVec`. -/
theorem injective_reducedV_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Function.Injective (reducedV A).mulVec :=
  (Matrix.isOrthonormalCols_iff.mpr (reducedV_transpose_mul_self A)).mulVec_injective

/-- The Euclidean null space of `A` coincides with the null space of `(reducedV A)ᵀ`. -/
theorem ker_toEuclideanLin_eq_ker_reducedV_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.ker A.toEuclideanLin = LinearMap.ker (reducedV A)ᵀ.toEuclideanLin := by
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    have hmul : (Matrix.diagonal (reducedSigma A) * (reducedV A)ᵀ).toEuclideanLin x = 0 := by
      rw [← reducedU_transpose_mul A, toEuclideanLin_mul_apply, hx, map_zero]
    ext k
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin A.rank) ↦ v k) hmul
    rw [toEuclideanLin_mul_apply] at hk
    change (Matrix.diagonal (reducedSigma A) *ᵥ ((reducedV A)ᵀ.toEuclideanLin x).ofLp) k = 0 at hk
    rw [Matrix.mulVec_diagonal] at hk
    exact (mul_eq_zero.mp hk).resolve_left (reducedSigma_pos A k).ne'
  · intro hx
    conv_lhs => rw [eq_reducedU_mul_diagonal_mul_reducedV_transpose A]
    rw [toEuclideanLin_mul_apply, hx, map_zero]

/-- The orthogonal kernel projector of `A` coincides with that of `(reducedV A)ᵀ`. -/
theorem kerProjector_eq_kerProjector_reducedV_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Optimization.kerProjector A = Optimization.kerProjector (reducedV A)ᵀ := by
  apply Matrix.toEuclideanLin.injective
  rw [Optimization.toEuclideanLin_kerProjector, Optimization.toEuclideanLin_kerProjector,
    ker_toEuclideanLin_eq_ker_reducedV_transpose A]

/-- Simplified formula for the orthogonal kernel projector via the reduced right singular matrix:
`kerProjector A = 1 - reducedV A * (reducedV A)ᵀ`. -/
theorem kerProjector_eq_one_sub_reducedV_mul_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Optimization.kerProjector A = 1 - reducedV A * (reducedV A)ᵀ := by
  rw [kerProjector_eq_kerProjector_reducedV_transpose A,
    Optimization.kerProjector_eq_one_sub_transpose_mul_inv_mul
      (by simpa only [Matrix.transpose_transpose] using injective_reducedV_mulVec A),
    Matrix.transpose_transpose, reducedV_transpose_mul_self A, inv_one, Matrix.mul_one]

/-- Equivalence between the linear least-squares problem `min_x ‖A x - b‖²` and the SVD-reduced
constraint system `(reducedV A)ᵀ x = reducedRhs A b`. -/
theorem isLeastSquaresSol_iff_reducedV_transpose_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    A.IsLeastSquaresSol b x ↔ (reducedV A)ᵀ.toEuclideanLin x = reducedRhs A b := by
  rw [Matrix.isLeastSquaresSol_iff_normal_eq, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hdiag_mul :
      Matrix.diagonal (fun k ↦ (reducedSigma A k ^ 2)⁻¹) *
          Matrix.diagonal (fun k ↦ reducedSigma A k ^ 2) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun k ↦ ?_)
    exact inv_mul_cancel₀ (pow_ne_zero 2 (reducedSigma_pos A k).ne')
  have hdiag_rhs :
      Matrix.diagonal (fun k ↦ (reducedSigma A k ^ 2)⁻¹) * Matrix.diagonal (reducedSigma A) =
        Matrix.diagonal (fun k ↦ (reducedSigma A k)⁻¹) := by
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun k ↦ ?_)
    have hpos := (reducedSigma_pos A k).ne'
    field_simp [hpos]
  have hdiag_back :
      Matrix.diagonal (fun k ↦ reducedSigma A k ^ 2) *
          Matrix.diagonal (fun k ↦ (reducedSigma A k)⁻¹) =
        Matrix.diagonal (reducedSigma A) := by
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun k ↦ ?_)
    have hpos := (reducedSigma_pos A k).ne'
    field_simp [hpos]
  constructor
  · intro hnorm
    have hleft := congrArg
      (Matrix.diagonal (fun k ↦ (reducedSigma A k ^ 2)⁻¹) * (reducedV A)ᵀ).toEuclideanLin hnorm
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, transpose_mul_self_eq_reducedV A,
      transpose_eq_reducedV_mul_diagonal_mul_reducedU_transpose A] at hleft
    have hmat_lhs :
        Matrix.diagonal (fun k ↦ (reducedSigma A k ^ 2)⁻¹) * (reducedV A)ᵀ *
            (reducedV A * Matrix.diagonal (fun k ↦ reducedSigma A k ^ 2) * (reducedV A)ᵀ) =
          (reducedV A)ᵀ := by
      calc
        Matrix.diagonal (fun k ↦ (reducedSigma A k ^ 2)⁻¹) * (reducedV A)ᵀ *
              (reducedV A * Matrix.diagonal (fun k ↦ reducedSigma A k ^ 2) * (reducedV A)ᵀ)
            = Matrix.diagonal (fun k ↦ (reducedSigma A k ^ 2)⁻¹) *
                ((reducedV A)ᵀ * reducedV A) *
                Matrix.diagonal (fun k ↦ reducedSigma A k ^ 2) * (reducedV A)ᵀ := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun k ↦ (reducedSigma A k ^ 2)⁻¹) *
                Matrix.diagonal (fun k ↦ reducedSigma A k ^ 2)) * (reducedV A)ᵀ := by
              rw [reducedV_transpose_mul_self A, Matrix.mul_one]
        _ = (reducedV A)ᵀ := by rw [hdiag_mul, Matrix.one_mul]
    have hmat_rhs :
        Matrix.diagonal (fun k ↦ (reducedSigma A k ^ 2)⁻¹) * (reducedV A)ᵀ *
            (reducedV A * Matrix.diagonal (reducedSigma A) * (reducedU A)ᵀ) =
          Matrix.diagonal (fun k ↦ (reducedSigma A k)⁻¹) * (reducedU A)ᵀ := by
      calc
        Matrix.diagonal (fun k ↦ (reducedSigma A k ^ 2)⁻¹) * (reducedV A)ᵀ *
              (reducedV A * Matrix.diagonal (reducedSigma A) * (reducedU A)ᵀ)
            = Matrix.diagonal (fun k ↦ (reducedSigma A k ^ 2)⁻¹) *
                ((reducedV A)ᵀ * reducedV A) *
                Matrix.diagonal (reducedSigma A) * (reducedU A)ᵀ := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun k ↦ (reducedSigma A k ^ 2)⁻¹) *
                Matrix.diagonal (reducedSigma A)) * (reducedU A)ᵀ := by
              rw [reducedV_transpose_mul_self A, Matrix.mul_one]
        _ = Matrix.diagonal (fun k ↦ (reducedSigma A k)⁻¹) * (reducedU A)ᵀ := by
              rw [hdiag_rhs]
    rw [hmat_lhs, hmat_rhs, ← reducedRhs_eq_toEuclideanLin] at hleft
    exact hleft
  · intro hred
    rw [transpose_mul_self_eq_reducedV A, toEuclideanLin_mul_apply, hred,
      reducedRhs_eq_toEuclideanLin, ← toEuclideanLin_mul_apply,
      transpose_eq_reducedV_mul_diagonal_mul_reducedU_transpose A]
    have hmat :
        reducedV A * Matrix.diagonal (fun k ↦ reducedSigma A k ^ 2) *
            (Matrix.diagonal (fun k ↦ (reducedSigma A k)⁻¹) * (reducedU A)ᵀ) =
          reducedV A * Matrix.diagonal (reducedSigma A) * (reducedU A)ᵀ := by
      calc
        reducedV A * Matrix.diagonal (fun k ↦ reducedSigma A k ^ 2) *
              (Matrix.diagonal (fun k ↦ (reducedSigma A k)⁻¹) * (reducedU A)ᵀ)
            = reducedV A *
                (Matrix.diagonal (fun k ↦ reducedSigma A k ^ 2) *
                  Matrix.diagonal (fun k ↦ (reducedSigma A k)⁻¹)) *
                (reducedU A)ᵀ := by
              simp only [Matrix.mul_assoc]
        _ = reducedV A * Matrix.diagonal (reducedSigma A) * (reducedU A)ᵀ := by
              rw [hdiag_back]
    rw [hmat]

/-- When the original constraint system `A x = b` is consistent, `A x = b` is equivalent to the
reduced constraint system `(reducedV A)ᵀ x = reducedRhs A b`. -/
theorem toEuclideanLin_eq_iff_reducedV_transpose_eq_of_consistent {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcons : ∃ y : EuclideanSpace ℝ (Fin n), A.toEuclideanLin y = b)
    (x : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin x = b ↔ (reducedV A)ᵀ.toEuclideanLin x = reducedRhs A b := by
  obtain ⟨y, hy⟩ := hcons
  constructor
  · intro hx
    exact (isLeastSquaresSol_iff_reducedV_transpose_eq A b x).mp
      (Matrix.isLeastSquaresSol_of_toEuclideanLin_eq hx)
  · intro hred
    have hyred : (reducedV A)ᵀ.toEuclideanLin y = reducedRhs A b :=
      (isLeastSquaresSol_iff_reducedV_transpose_eq A b y).mp
        (Matrix.isLeastSquaresSol_of_toEuclideanLin_eq hy)
    have hker : x - y ∈ LinearMap.ker (reducedV A)ᵀ.toEuclideanLin := by
      rw [LinearMap.mem_ker, map_sub, hred, hyred, sub_self]
    rw [← ker_toEuclideanLin_eq_ker_reducedV_transpose A, LinearMap.mem_ker, map_sub,
      sub_eq_zero] at hker
    exact hker.trans hy

/-- Projection of an initial point `x₀` onto the reduced constraint plane `{x | V_rᵀ x = b_r}`:
`x₀ + V_r (b_r - V_rᵀ x₀)`. -/
noncomputable def projectReduced {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x₀ + (reducedV A).toEuclideanLin (reducedRhs A b - (reducedV A)ᵀ.toEuclideanLin x₀)

/-- Definitional unfolding of `Papers.arxiv_2005_05965.projectReduced`. -/
theorem projectReduced_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    projectReduced A b x₀ =
      x₀ + (reducedV A).toEuclideanLin (reducedRhs A b - (reducedV A)ᵀ.toEuclideanLin x₀) := rfl

@[simp, grind =]
theorem projectReduced_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    projectReduced A b x₀ i =
      x₀ i + (reducedV A *ᵥ ((reducedRhs A b).ofLp - (reducedV A)ᵀ *ᵥ x₀.ofLp)) i := rfl

/-- Identification of `projectReduced` as the affine constraint projection `projectToAffine` for
the reduced orthonormal-row matrix `(reducedV A)ᵀ` and right-hand side `reducedRhs A b`. -/
theorem projectReduced_eq_projectToAffine_reducedV_transpose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    projectReduced A b x₀ = projectToAffine (reducedV A)ᵀ (reducedRhs A b) x₀ := by
  rw [projectReduced_def, projectToAffine_def, Matrix.transpose_transpose,
    reducedV_transpose_mul_self A, inv_one, Matrix.mul_one]

/-- `projectReduced A b x₀` satisfies the reduced constraint system
`(reducedV A)ᵀ x = reducedRhs A b`. -/
theorem reducedV_transpose_toEuclideanLin_projectReduced {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (reducedV A)ᵀ.toEuclideanLin (projectReduced A b x₀) = reducedRhs A b := by
  rw [projectReduced_eq_projectToAffine_reducedV_transpose]
  exact toEuclideanLin_projectToAffine
    (by simpa only [Matrix.transpose_transpose] using injective_reducedV_mulVec A)
    (reducedRhs A b) x₀

/-- For every `A`, `b`, and `x₀`, `projectReduced A b x₀` is a Euclidean least-squares solution
for `(A, b)`. -/
theorem isLeastSquaresSol_projectReduced {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    A.IsLeastSquaresSol b (projectReduced A b x₀) :=
  (isLeastSquaresSol_iff_reducedV_transpose_eq A b (projectReduced A b x₀)).mpr
    (reducedV_transpose_toEuclideanLin_projectReduced A b x₀)

/-- `projectReduced A b x₀` is the unique minimizer of `x ↦ ‖x - x₀‖ ^ 2` subject to the
reduced constraint `(reducedV A)ᵀ x = reducedRhs A b`. -/
theorem projectReduced_isUniqueMin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (∃! x : EuclideanSpace ℝ (Fin n),
      (reducedV A)ᵀ.toEuclideanLin x = reducedRhs A b ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          (reducedV A)ᵀ.toEuclideanLin y = reducedRhs A b → ‖x - x₀‖ ^ 2 ≤ ‖y - x₀‖ ^ 2) ∧
      ((reducedV A)ᵀ.toEuclideanLin (projectReduced A b x₀) = reducedRhs A b ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          (reducedV A)ᵀ.toEuclideanLin y = reducedRhs A b →
            ‖projectReduced A b x₀ - x₀‖ ^ 2 ≤ ‖y - x₀‖ ^ 2) := by
  rw [projectReduced_eq_projectToAffine_reducedV_transpose]
  exact projectToAffine_isUniqueMin
    (by simpa only [Matrix.transpose_transpose] using injective_reducedV_mulVec A)
    (reducedRhs A b) x₀

/-- When the original constraint system `A x = b` is consistent, `projectReduced A b x₀` is
feasible for `A x = b`. -/
theorem toEuclideanLin_projectReduced_of_consistent {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)}
    (hcons : ∃ y : EuclideanSpace ℝ (Fin n), A.toEuclideanLin y = b)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin (projectReduced A b x₀) = b :=
  (toEuclideanLin_eq_iff_reducedV_transpose_eq_of_consistent hcons
    (projectReduced A b x₀)).mpr (reducedV_transpose_toEuclideanLin_projectReduced A b x₀)

/-- When `Aᵀ.mulVec` is injective (full row rank), `projectReduced A b x₀` agrees identically with
`projectToAffine A b x₀`. -/
theorem projectReduced_eq_projectToAffine {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective Aᵀ.mulVec) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    projectReduced A b x₀ = projectToAffine A b x₀ := by
  have hsurj : Function.Surjective A.mulVec :=
    (Optimization.injective_transpose_mulVec_iff_surjective_mulVec A).mp hA
  obtain ⟨y, hy⟩ := hsurj b.ofLp
  have hcons : ∃ z : EuclideanSpace ℝ (Fin n), A.toEuclideanLin z = b :=
    ⟨WithLp.toLp 2 y, WithLp.ofLp_injective 2 hy⟩
  have hfeq : ∀ z : EuclideanSpace ℝ (Fin n),
      A.toEuclideanLin z = b ↔ (reducedV A)ᵀ.toEuclideanLin z = reducedRhs A b :=
    toEuclideanLin_eq_iff_reducedV_transpose_eq_of_consistent hcons
  refine (projectToAffine_isMin_iff hA b x₀ (projectReduced A b x₀)).mp ?_
  have hmin := (projectReduced_isUniqueMin A b x₀).2
  refine ⟨(hfeq _).mpr hmin.1, fun z hz ↦ hmin.2 z ((hfeq z).mp hz)⟩

end ReducedSVD

/-! ### 3. Section 2.5: BFGS Quasi-Newton Update and Cholesky Proof -/

section BFGSAndCholesky

/-- When `B` is symmetric, `Optimization.bfgsUpdate B s y` matches the matrix form
`B - (1 / (s ⬝ᵥ (B *ᵥ s))) • (B * (s ⊗ s) * B) + (1 / (y ⬝ᵥ s)) • (y ⊗ y)`. -/
theorem bfgsUpdate_eq_sub_mul_vecMulVec_mul_of_isSymm {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (s y : Fin n → ℝ) :
    Optimization.bfgsUpdate B s y =
      B - (1 / (s ⬝ᵥ (B *ᵥ s))) • (B * Matrix.vecMulVec s s * B) +
        (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y y := by
  rw [Optimization.bfgsUpdate_def]
  have houter : B * Matrix.vecMulVec s s * B = Matrix.vecMulVec (B *ᵥ s) (B *ᵥ s) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      show s ᵥ* B = B *ᵥ s by rw [← Matrix.mulVec_transpose, hB.eq]]
  rw [houter]

/-- For positive definite `B`, `s ≠ 0`, and `0 < y ⬝ᵥ s`, the BFGS update
`Optimization.bfgsUpdate B s y` is symmetric, satisfies the secant equation `(B⁺) *ᵥ s = y`, and
is positive definite. -/
theorem bfgsUpdate_isSymm_posDef_secant {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {s y : Fin n → ℝ} (hB : B.PosDef) (hs : s ≠ 0) (hys : 0 < y ⬝ᵥ s) :
    (Optimization.bfgsUpdate B s y).IsSymm ∧
      Optimization.bfgsUpdate B s y *ᵥ s = y ∧
      (Optimization.bfgsUpdate B s y).PosDef := by
  have hsBs : s ⬝ᵥ (B *ᵥ s) ≠ 0 := by
    have hpos := hB.dotProduct_mulVec_pos hs
    rw [star_trivial] at hpos
    exact hpos.ne'
  exact ⟨Optimization.isSymm_bfgsUpdate hB.isHermitian.isSymm s y,
    Optimization.bfgsUpdate_mulVec hsBs hys.ne',
    Optimization.posDef_bfgsUpdate hB hs hys⟩

private lemma dotProduct_mulVec_mul_transpose {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) :
    u ⬝ᵥ ((L * Lᵀ) *ᵥ v) = (Lᵀ *ᵥ u) ⬝ᵥ (Lᵀ *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Cholesky quadratic-form decomposition for `B = L * Lᵀ`: setting `α = Lᵀ *ᵥ s` and
`β = Lᵀ *ᵥ z`,
`z ⬝ᵥ (bfgsUpdate B s y *ᵥ z) = β ⬝ᵥ β - (α ⬝ᵥ β) ^ 2 / (α ⬝ᵥ α) + (z ⬝ᵥ y) ^ 2 / (y ⬝ᵥ s)`. -/
theorem dotProduct_bfgsUpdate_mulVec_via_cholesky {n : ℕ} {B L : Matrix (Fin n) (Fin n) ℝ}
    (hBL : B = L * Lᵀ) (s y z : Fin n → ℝ) :
    let α := Lᵀ *ᵥ s
    let β := Lᵀ *ᵥ z
    z ⬝ᵥ (Optimization.bfgsUpdate B s y *ᵥ z) =
      β ⬝ᵥ β - (α ⬝ᵥ β) ^ 2 / (α ⬝ᵥ α) + (z ⬝ᵥ y) ^ 2 / (y ⬝ᵥ s) := by
  intro α β
  rw [Optimization.dotProduct_bfgsUpdate_mulVec_self, hBL,
    dotProduct_mulVec_mul_transpose L z z, dotProduct_mulVec_mul_transpose L s s,
    dotProduct_mulVec_mul_transpose L z s, dotProduct_comm β α, dotProduct_comm y z]

/-- Nonnegativity of `z ⬝ᵥ (bfgsUpdate B s y *ᵥ z)` via Cholesky factorization `B = L * Lᵀ` and
Cauchy–Schwarz when `0 < y ⬝ᵥ s`. -/
theorem dotProduct_bfgsUpdate_mulVec_nonneg_of_cholesky {n : ℕ} {B L : Matrix (Fin n) (Fin n) ℝ}
    (hBL : B = L * Lᵀ) {s y : Fin n → ℝ} (hys : 0 < y ⬝ᵥ s) (z : Fin n → ℝ) :
    0 ≤ z ⬝ᵥ (Optimization.bfgsUpdate B s y *ᵥ z) := by
  rw [dotProduct_bfgsUpdate_mulVec_via_cholesky hBL s y z]
  let α := Lᵀ *ᵥ s
  let β := Lᵀ *ᵥ z
  have hcs : (α ⬝ᵥ β) ^ 2 ≤ (α ⬝ᵥ α) * (β ⬝ᵥ β) := by
    have hpd := Optimization.sq_dotProduct_mulVec_le_of_posDef
      (Matrix.PosDef.one (n := Fin n) (R := ℝ)) β α
    rw [Matrix.one_mulVec, Matrix.one_mulVec, dotProduct_comm β α, mul_comm (β ⬝ᵥ β)] at hpd
    exact hpd
  have hterm1 : 0 ≤ β ⬝ᵥ β - (α ⬝ᵥ β) ^ 2 / (α ⬝ᵥ α) := by
    by_cases hα : α ⬝ᵥ α = 0
    · rw [hα, div_zero, sub_zero]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (β i)
    · have hα_pos : 0 < α ⬝ᵥ α := lt_of_le_of_ne
        (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (α i)) (Ne.symm hα)
      rw [sub_nonneg, div_le_iff₀ hα_pos, mul_comm]
      exact hcs
  have hterm2 : 0 ≤ (z ⬝ᵥ y) ^ 2 / (y ⬝ᵥ s) := div_nonneg (sq_nonneg _) hys.le
  exact add_nonneg hterm1 hterm2

/-- **Counterexample for the Cholesky Cauchy–Schwarz equality step** (`ptctr_bold.tex` lines
665–668, `arXiv:2005.05965v3`, following Eq. (40)): for `n = 2`, `B = L = I₂`, `s = ![1, 0]`,
`y = ![2, 0]`, `z = ![2, 0]`, and `t = 2`, all hypotheses `B.PosDef`, `B = L * Lᵀ`, `0 < y ⬝ᵥ s`,
`Lᵀ *ᵥ z = t • (Lᵀ *ᵥ s)`, and `z ≠ 0` hold, yet `s ≠ t • z` and
`(z ⬝ᵥ y) ^ 2 / (y ⬝ᵥ s) = 8 ≠ 4 = t ^ 2`. -/
theorem erratum2_cholesky_cs_equality_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let s : Fin 2 → ℝ := ![1, 0]
    let y : Fin 2 → ℝ := ![2, 0]
    let z : Fin 2 → ℝ := ![2, 0]
    let t : ℝ := 2
    B.PosDef ∧ B = L * Lᵀ ∧ 0 < y ⬝ᵥ s ∧ Lᵀ *ᵥ z = t • (Lᵀ *ᵥ s) ∧ z ≠ 0 ∧
      s ≠ t • z ∧ (z ⬝ᵥ y) ^ 2 / (y ⬝ᵥ s) = 8 ∧ t ^ 2 = 4 ∧
        (z ⬝ᵥ y) ^ 2 / (y ⬝ᵥ s) ≠ t ^ 2 := by
  intro B L s y z t
  have hpos : B.PosDef := Matrix.PosDef.one
  have hBL : B = L * Lᵀ := by simp [B, L]
  have hys : 0 < y ⬝ᵥ s := by norm_num [y, s, dotProduct, Fin.sum_univ_two]
  have hcol : Lᵀ *ᵥ z = t • (Lᵀ *ᵥ s) := by
    ext i
    fin_cases i <;> norm_num [L, z, s, t]
  have hz : z ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 0
    norm_num [z] at h00
  have hne_vec : s ≠ t • z := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [s, t, z] at h0
  have hratio : (z ⬝ᵥ y) ^ 2 / (y ⬝ᵥ s) = 8 := by
    norm_num [z, y, s, dotProduct, Fin.sum_univ_two]
  have htsq : t ^ 2 = 4 := by norm_num [t]
  have hne_ratio : (z ⬝ᵥ y) ^ 2 / (y ⬝ᵥ s) ≠ t ^ 2 := fun h ↦ by
    rw [hratio, htsq] at h
    norm_num at h
  exact ⟨hpos, hBL, hys, hcol, hz, hne_vec, hratio, htsq, hne_ratio⟩

/-- **Repaired Cauchy–Schwarz equality case in the BFGS Cholesky proof**: for any `B = L * Lᵀ`
positive definite, `0 < y ⬝ᵥ s`, `z ≠ 0`, and `Lᵀ *ᵥ z = t • (Lᵀ *ᵥ s)`, we have `t ≠ 0`,
`z = t • s`, and `(z ⬝ᵥ y) ^ 2 / (y ⬝ᵥ s) = t ^ 2 * (y ⬝ᵥ s) > 0`, giving
`0 < z ⬝ᵥ (Optimization.bfgsUpdate B s y *ᵥ z)`. -/
theorem bfgs_cs_equality_repaired {n : ℕ} {B L : Matrix (Fin n) (Fin n) ℝ}
    {s y z : Fin n → ℝ} {t : ℝ} (hBL : B = L * Lᵀ) (hB : B.PosDef)
    (hys : 0 < y ⬝ᵥ s) (hz : z ≠ 0) (hcol : Lᵀ *ᵥ z = t • (Lᵀ *ᵥ s)) :
    t ≠ 0 ∧ z = t • s ∧ (z ⬝ᵥ y) ^ 2 / (y ⬝ᵥ s) = t ^ 2 * (y ⬝ᵥ s) ∧
      0 < t ^ 2 * (y ⬝ᵥ s) ∧ 0 < z ⬝ᵥ (Optimization.bfgsUpdate B s y *ᵥ z) := by
  have hLt_inj : Function.Injective Lᵀ.mulVec := by
    intro u v huv
    have hdiff : Lᵀ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hquad : (u - v) ⬝ᵥ (B *ᵥ (u - v)) = 0 := by
      rw [hBL, dotProduct_mulVec_mul_transpose L (u - v) (u - v), hdiff, dotProduct_zero]
    by_contra hne
    have hpos := hB.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [star_trivial, hquad] at hpos
    exact lt_irrefl 0 hpos
  have hzs : z = t • s := by
    apply hLt_inj
    rw [hcol, Matrix.mulVec_smul]
  have ht : t ≠ 0 := fun ht0 ↦ hz (by simp [hzs, ht0])
  have hs : s ≠ 0 := fun hs0 ↦ by
    rw [hs0, dotProduct_zero] at hys
    exact lt_irrefl 0 hys
  have hratio : (z ⬝ᵥ y) ^ 2 / (y ⬝ᵥ s) = t ^ 2 * (y ⬝ᵥ s) := by
    rw [hzs, smul_dotProduct, smul_eq_mul, dotProduct_comm s y]
    field_simp [hys.ne']
  have hpos_ratio : 0 < t ^ 2 * (y ⬝ᵥ s) := mul_pos (sq_pos_of_ne_zero ht) hys
  have hpos_bfgs : 0 < z ⬝ᵥ (Optimization.bfgsUpdate B s y *ᵥ z) := by
    have hupd := (Optimization.posDef_bfgsUpdate hB hs hys).dotProduct_mulVec_pos hz
    rwa [star_trivial] at hupd
  exact ⟨ht, hzs, hratio, hpos_ratio, hpos_bfgs⟩

end BFGSAndCholesky

end Papers.arxiv_2005_05965
