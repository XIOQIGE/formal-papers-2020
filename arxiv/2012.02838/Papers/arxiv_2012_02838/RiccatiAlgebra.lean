module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad M. Baharloo, Jalal Arabneydi, Amir
   G. Aghdam, "MinMax Mean-Field Team Approach for a Leader-Follower Network: A Saddle-Point
   Strategy", arXiv:2012.02838, https://arxiv.org/abs/2012.02838. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02838.Defs
public import Mathlib.Analysis.Matrix.Order

import TauCeti.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.Order.Star.Real

/-!
# Game Riccati Matrix Algebra and Single-Stage Completion of Squares

Matrix identities, Woodbury decompositions, positive-semidefiniteness propagation, and
single-stage saddle-point completion of squares for the discrete-time soft-constrained MinMax
linear-quadratic game of Baharloo, Arabneydi, and Aghdam (`arXiv:2012.02838`, Appendix A):

- **Inner closed-loop Riccati matrix (`riccatiClosedLoopMat`)**:
  $\tilde{M} = M - M B (R + B^\top M B)^{-1} B^\top M$, symmetry, Loewner sandwich
  $0 \preceq \tilde{M} \preceq M$, strict concavity preservation
  $\gamma^2 I - \tilde{M} \succ 0$, and left/right Woodbury identities
  $(I + M B R^{-1} B^\top)\tilde{M} = \tilde{M}(I + B R^{-1} B^\top M) = M$.
- **Game sensitivity matrix (`gameDeltaMat`) and gain formulas**:
  $\Delta = I + B R^{-1} B^\top M - \gamma^{-2} M$, invertibility of $\Delta$, equivalence of the
  two-step inner-min/outer-max Riccati recursion with $Q + A^\top M \Delta^{-1} A$, and
  equivalence of the saddle-point control and disturbance gains.
- **Single-stage completion of squares**:
  exact saddle-point quadratic identity (`game_stage_completion_of_squares`), specialization at
  the saddle-point control (`game_stage_completion_of_squares_at_optimal_control`), and the
  perturbed upper bound (`game_stage_perturbed_upper_bound`).
- **Recursion positive semidefiniteness**:
  backward propagation of positive semidefiniteness for `LeaderFollowerParams.devRiccati` and
  `LeaderFollowerParams.augRiccati` under `AssumpConvexity` and stage concavity.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Compiled source `final_conf.tex` (`arXiv:2012.02838`):
- Section III: Assumption 1, Equation (5), Equations (6)–(7).
- Appendix A: Equations (12)–(13), Equations (14)–(15), and Riccati recursion derivation
  (lines 568–649).
-/

public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2012_02838

open Matrix

/-! ### Private matrix quadratic-form and invertibility helpers -/

section PrivateHelpers

private lemma mul_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA)

private lemma inv_mul_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp hA)

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) (v : n → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posSemidef_of_isSymm_of_quad_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ (S *ᵥ v)) : S.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun v ↦ by
    simpa using h v

private lemma posSemidef_conj_transpose {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma woodbury_mul_inv_eq_one {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] (B : Matrix m k ℝ) {R : Matrix k k ℝ}
    {M : Matrix m m ℝ} (hR : R.PosDef) (hM : M.PosSemidef) :
    (1 + B * R⁻¹ * Bᵀ * M) * (1 - B * (lqrControlHessian B R M)⁻¹ * Bᵀ * M) = 1 := by
  let S := lqrControlHessian B R M
  have h1 : B * S⁻¹ * Bᵀ * M = B * R⁻¹ * R * S⁻¹ * Bᵀ * M := by
    rw [Matrix.mul_assoc B R⁻¹ R, inv_mul_of_isUnit hR.isUnit, Matrix.mul_one]
  have h2 : B * R⁻¹ * Bᵀ * M = B * R⁻¹ * S * S⁻¹ * Bᵀ * M := by
    rw [Matrix.mul_assoc (B * R⁻¹) S S⁻¹,
      mul_inv_of_isUnit (isUnit_lqrControlHessian B hR hM), Matrix.mul_one]
  calc (1 + B * R⁻¹ * Bᵀ * M) * (1 - B * S⁻¹ * Bᵀ * M)
      = 1 - B * S⁻¹ * Bᵀ * M + B * R⁻¹ * Bᵀ * M -
          B * R⁻¹ * (Bᵀ * M * B) * S⁻¹ * Bᵀ * M := by
        simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_assoc]
        abel
    _ = 1 + B * R⁻¹ * (-R + S - Bᵀ * M * B) * S⁻¹ * Bᵀ * M := by
        rw [h1, h2]
        simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
          Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        abel
    _ = 1 := by
        have hz : -R + S - Bᵀ * M * B = 0 := by dsimp only [S]; rw [lqrControlHessian_def]; abel
        simp [hz]

private lemma woodbury_inv_mul_eq_one {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] (B : Matrix m k ℝ) {R : Matrix k k ℝ}
    {M : Matrix m m ℝ} (hR : R.PosDef) (hM : M.PosSemidef) :
    (1 - B * (lqrControlHessian B R M)⁻¹ * Bᵀ * M) * (1 + B * R⁻¹ * Bᵀ * M) = 1 := by
  let S := lqrControlHessian B R M
  have h1 : B * R⁻¹ * Bᵀ * M = B * S⁻¹ * S * R⁻¹ * Bᵀ * M := by
    rw [Matrix.mul_assoc B S⁻¹ S,
      inv_mul_of_isUnit (isUnit_lqrControlHessian B hR hM), Matrix.mul_one]
  have h2 : B * S⁻¹ * Bᵀ * M = B * S⁻¹ * R * R⁻¹ * Bᵀ * M := by
    rw [Matrix.mul_assoc (B * S⁻¹) R R⁻¹, mul_inv_of_isUnit hR.isUnit, Matrix.mul_one]
  calc (1 - B * S⁻¹ * Bᵀ * M) * (1 + B * R⁻¹ * Bᵀ * M)
      = 1 + B * R⁻¹ * Bᵀ * M - B * S⁻¹ * Bᵀ * M -
          B * S⁻¹ * (Bᵀ * M * B) * R⁻¹ * Bᵀ * M := by
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul,
          Matrix.mul_assoc]
        abel
    _ = 1 + B * S⁻¹ * (S - R - Bᵀ * M * B) * R⁻¹ * Bᵀ * M := by
        rw [h1, h2]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        abel
    _ = 1 := by
        have hz : S - R - Bᵀ * M * B = 0 := by dsimp only [S]; rw [lqrControlHessian_def]; abel
        simp [hz]

end PrivateHelpers

/-! ### Section 1: Inner closed-loop Riccati matrix and Woodbury identities -/

section ClosedLoopRiccati

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]

/-- Inner closed-loop Riccati matrix
$\tilde{M} = M - M B (R + B^\top M B)^{-1} B^\top M$ after minimizing over the control action. -/
noncomputable def riccatiClosedLoopMat (B : Matrix m k ℝ) (R : Matrix k k ℝ)
    (M : Matrix m m ℝ) : Matrix m m ℝ :=
  M - M * B * (lqrControlHessian B R M)⁻¹ * Bᵀ * M

/-- Definitional formula for `riccatiClosedLoopMat`. -/
theorem riccatiClosedLoopMat_def (B : Matrix m k ℝ) (R : Matrix k k ℝ) (M : Matrix m m ℝ) :
    riccatiClosedLoopMat B R M =
      M - M * B * (lqrControlHessian B R M)⁻¹ * Bᵀ * M := by
  unfold riccatiClosedLoopMat; rfl

/-- Entrywise evaluation of `riccatiClosedLoopMat`. -/
@[simp, grind =]
lemma riccatiClosedLoopMat_apply (B : Matrix m k ℝ) (R : Matrix k k ℝ) (M : Matrix m m ℝ)
    (i j : m) :
    riccatiClosedLoopMat B R M i j =
      (M - M * B * (lqrControlHessian B R M)⁻¹ * Bᵀ * M) i j := by
  rw [riccatiClosedLoopMat_def]

/-- Symmetry of `riccatiClosedLoopMat B R M` when `R` and `M` are symmetric. -/
theorem isSymm_riccatiClosedLoopMat (B : Matrix m k ℝ) {R : Matrix k k ℝ} {M : Matrix m m ℝ}
    (hR : R.IsSymm) (hM : M.IsSymm) : (riccatiClosedLoopMat B R M).IsSymm := by
  rw [riccatiClosedLoopMat_def]
  have hS : (lqrControlHessian B R M).IsSymm := isSymm_lqrControlHessian B hR hM
  have hSinv : (lqrControlHessian B R M)⁻¹.IsSymm := by
    rw [IsSymm, transpose_nonsing_inv, hS.eq]
  refine hM.sub ?_
  rw [IsSymm, transpose_mul, transpose_mul, transpose_mul, transpose_mul, transpose_transpose,
    hM.eq, hSinv.eq]
  simp only [Matrix.mul_assoc]

private lemma quad_riccatiClosedLoopMat_eq (B : Matrix m k ℝ) {R : Matrix k k ℝ}
    {M : Matrix m m ℝ} (hR : R.PosDef) (hM : M.PosSemidef) (x : m → ℝ) :
    let uOpt := -((lqrControlHessian B R M)⁻¹ * (Bᵀ * M)) *ᵥ x
    x ⬝ᵥ (M *ᵥ x) =
      x ⬝ᵥ (riccatiClosedLoopMat B R M *ᵥ x) +
        uOpt ⬝ᵥ (lqrControlHessian B R M *ᵥ uOpt) := by
  intro uOpt
  let S := lqrControlHessian B R M
  have hMsymm : M.IsSymm := hM.isHermitian.isSymm
  have hS := isUnit_lqrControlHessian B hR hM
  have hSu : S *ᵥ uOpt = -((Bᵀ * M) *ᵥ x) := by
    dsimp only [uOpt, S]
    rw [neg_mulVec, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, mul_inv_of_isUnit hS,
      Matrix.one_mul]
  have hquad : uOpt ⬝ᵥ (S *ᵥ uOpt) = x ⬝ᵥ ((M * B * S⁻¹ * Bᵀ * M) *ᵥ x) := by
    rw [hSu, dotProduct_neg, ← mulVec_mulVec,
      dotProduct_mulVec (v := uOpt) (A := Bᵀ) (w := M *ᵥ x), vecMul_transpose,
      hMsymm.dotProduct_mulVec_comm (x := B *ᵥ uOpt) (y := x)]
    dsimp only [uOpt, S]
    rw [neg_mulVec, mulVec_neg, mulVec_neg, dotProduct_neg, neg_neg, mulVec_mulVec, mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  rw [riccatiClosedLoopMat_def, sub_mulVec, dotProduct_sub, hquad]
  ring

/-- Positive semidefiniteness $0 \preceq \tilde{M}$ when $R \succ 0$ and $M \succeq 0$. -/
theorem posSemidef_riccatiClosedLoopMat (B : Matrix m k ℝ) {R : Matrix k k ℝ} {M : Matrix m m ℝ}
    (hR : R.PosDef) (hM : M.PosSemidef) : (riccatiClosedLoopMat B R M).PosSemidef := by
  have hsymm : (riccatiClosedLoopMat B R M).IsSymm :=
    isSymm_riccatiClosedLoopMat B hR.isHermitian.isSymm hM.isHermitian.isSymm
  refine posSemidef_of_isSymm_of_quad_nonneg hsymm fun x ↦ ?_
  let S := lqrControlHessian B R M
  let uOpt := -(S⁻¹ * (Bᵀ * M)) *ᵥ x
  have hMsymm : M.IsSymm := hM.isHermitian.isSymm
  have hS := isUnit_lqrControlHessian B hR hM
  have hSu : S *ᵥ uOpt = -((Bᵀ * M) *ᵥ x) := by
    dsimp only [uOpt, S]
    rw [neg_mulVec, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, mul_inv_of_isUnit hS,
      Matrix.one_mul]
  have hident : x ⬝ᵥ (riccatiClosedLoopMat B R M *ᵥ x) =
      uOpt ⬝ᵥ (R *ᵥ uOpt) + (x + B *ᵥ uOpt) ⬝ᵥ (M *ᵥ (x + B *ᵥ uOpt)) := by
    have hq := quad_riccatiClosedLoopMat_eq B hR hM x
    dsimp only at hq
    have hS_exp : uOpt ⬝ᵥ (S *ᵥ uOpt) =
        uOpt ⬝ᵥ (R *ᵥ uOpt) + (B *ᵥ uOpt) ⬝ᵥ (M *ᵥ (B *ᵥ uOpt)) := by
      dsimp only [S]; rw [lqrControlHessian_def, add_mulVec, dotProduct_add,
        dotProduct_transpose_mul_mul_mulVec]
    have hcross : (B *ᵥ uOpt) ⬝ᵥ (M *ᵥ x) = -(uOpt ⬝ᵥ (S *ᵥ uOpt)) := by
      rw [hSu, dotProduct_neg, ← mulVec_mulVec,
        dotProduct_mulVec (v := uOpt) (A := Bᵀ) (w := M *ᵥ x), vecMul_transpose, neg_neg]
    rw [hMsymm.add_dotProduct_mulVec_add, hMsymm.dotProduct_mulVec_comm (x := x) (y := B *ᵥ uOpt)]
    linarith [hq, hS_exp, hcross]
  rw [hident]
  exact add_nonneg (posSemidef_quad_nonneg hR.posSemidef uOpt)
    (posSemidef_quad_nonneg hM (x + B *ᵥ uOpt))

/-- Loewner upper bound $\tilde{M} \preceq M$ ($0 \preceq M - \tilde{M}$) when $R \succ 0$ and
$M \succeq 0$. -/
theorem posSemidef_sub_riccatiClosedLoopMat (B : Matrix m k ℝ) {R : Matrix k k ℝ}
    {M : Matrix m m ℝ} (hR : R.PosDef) (hM : M.PosSemidef) :
    (M - riccatiClosedLoopMat B R M).PosSemidef := by
  have hsymm : (M - riccatiClosedLoopMat B R M).IsSymm :=
    hM.isHermitian.isSymm.sub
      (isSymm_riccatiClosedLoopMat B hR.isHermitian.isSymm hM.isHermitian.isSymm)
  refine posSemidef_of_isSymm_of_quad_nonneg hsymm fun x ↦ ?_
  have hq := quad_riccatiClosedLoopMat_eq B hR hM x
  dsimp only at hq
  rw [sub_mulVec, dotProduct_sub, hq, add_sub_cancel_left]
  exact posSemidef_quad_nonneg (posDef_lqrControlHessian B hR hM).posSemidef _

/-- Strict disturbance concavity $\gamma^2 I - \tilde{M} \succ 0$ follows from
$\gamma^2 I - M \succ 0$ when $R \succ 0$ and $M \succeq 0$. -/
theorem posDef_gammaSqSub_riccatiClosedLoopMat [DecidableEq m] (B : Matrix m k ℝ)
    {R : Matrix k k ℝ} {M : Matrix m m ℝ} {γ : ℝ} (hR : R.PosDef) (hM : M.PosSemidef)
    (hγM : ((γ ^ 2) • (1 : Matrix m m ℝ) - M).PosDef) :
    ((γ ^ 2) • (1 : Matrix m m ℝ) - riccatiClosedLoopMat B R M).PosDef :=
  sub_add_sub_cancel ((γ ^ 2) • (1 : Matrix m m ℝ)) M (riccatiClosedLoopMat B R M) ▸
    hγM.add_posSemidef (posSemidef_sub_riccatiClosedLoopMat B hR hM)

/-- Left and right Woodbury identities
$(I + M B R^{-1} B^\top) \tilde{M} = M$ and $\tilde{M} (I + B R^{-1} B^\top M) = M$
for $R \succ 0$ and $M \succeq 0$. -/
theorem woodbury_riccatiClosedLoopMat [DecidableEq m] (B : Matrix m k ℝ) {R : Matrix k k ℝ}
    {M : Matrix m m ℝ} (hR : R.PosDef) (hM : M.PosSemidef) :
    (1 + M * B * R⁻¹ * Bᵀ) * riccatiClosedLoopMat B R M = M ∧
      riccatiClosedLoopMat B R M * (1 + B * R⁻¹ * Bᵀ * M) = M := by
  let S := lqrControlHessian B R M
  have hfactor : riccatiClosedLoopMat B R M = M * (1 - B * S⁻¹ * Bᵀ * M) := by
    dsimp only [S]
    rw [riccatiClosedLoopMat_def, Matrix.mul_sub, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · have hcomm : (1 + M * B * R⁻¹ * Bᵀ) * M = M * (1 + B * R⁻¹ * Bᵀ * M) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [hfactor, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, woodbury_mul_inv_eq_one B hR hM,
      Matrix.mul_one]
  · rw [hfactor, Matrix.mul_assoc, woodbury_inv_mul_eq_one B hR hM, Matrix.mul_one]

/-- Invertibility of $I + B R^{-1} B^\top M$ when $R \succ 0$ and $M \succeq 0$, with explicit
Woodbury inverse $I - B (R + B^\top M B)^{-1} B^\top M$. -/
theorem isUnit_one_add_mul_inv_mul [DecidableEq m] (B : Matrix m k ℝ) {R : Matrix k k ℝ}
    {M : Matrix m m ℝ} (hR : R.PosDef) (hM : M.PosSemidef) :
    IsUnit (1 + B * R⁻¹ * Bᵀ * M) :=
  ⟨⟨1 + B * R⁻¹ * Bᵀ * M, 1 - B * (lqrControlHessian B R M)⁻¹ * Bᵀ * M,
    woodbury_mul_inv_eq_one B hR hM, woodbury_inv_mul_eq_one B hR hM⟩, rfl⟩

end ClosedLoopRiccati

/-! ### Section 2: Game sensitivity matrix, gain equivalences, and Riccati step -/

section GameRiccati

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

/-- Inverse-sensitivity matrix $\Delta = I + B R^{-1} B^\top M - \gamma^{-2} M$ of Equation (5). -/
noncomputable def gameDeltaMat (B : Matrix m k ℝ) (R : Matrix k k ℝ)
    (M : Matrix m m ℝ) (γ : ℝ) : Matrix m m ℝ :=
  1 + B * R⁻¹ * Bᵀ * M - (γ ^ 2)⁻¹ • M

/-- Definitional formula for `gameDeltaMat`. -/
theorem gameDeltaMat_def (B : Matrix m k ℝ) (R : Matrix k k ℝ) (M : Matrix m m ℝ)
    (γ : ℝ) :
    gameDeltaMat B R M γ = (1 : Matrix m m ℝ) + B * R⁻¹ * Bᵀ * M - (γ ^ 2)⁻¹ • M := by
  unfold gameDeltaMat; rfl

/-- Entrywise evaluation of `gameDeltaMat`. -/
@[simp, grind =]
lemma gameDeltaMat_apply (B : Matrix m k ℝ) (R : Matrix k k ℝ) (M : Matrix m m ℝ)
    (γ : ℝ) (i j : m) :
    gameDeltaMat B R M γ i j =
      ((1 : Matrix m m ℝ) + B * R⁻¹ * Bᵀ * M - (γ ^ 2)⁻¹ • M) i j := by
  rw [gameDeltaMat_def]

/-- Factorization $(\gamma^2 I - \tilde{M})(I + B R^{-1} B^\top M) = \gamma^2 \Delta$ for
$\gamma \ne 0$, $R \succ 0$, and $M \succeq 0$. -/
theorem gammaSq_mul_gameDeltaMat_eq (B : Matrix m k ℝ) {R : Matrix k k ℝ}
    {M : Matrix m m ℝ} {γ : ℝ} (hR : R.PosDef) (hM : M.PosSemidef) (hγ : γ ≠ 0) :
    ((γ ^ 2) • (1 : Matrix m m ℝ) - riccatiClosedLoopMat B R M) *
        (1 + B * R⁻¹ * Bᵀ * M) =
      (γ ^ 2) • gameDeltaMat B R M γ := by
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  have hwood := (woodbury_riccatiClosedLoopMat B hR hM).2
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hwood, gameDeltaMat_def, smul_sub,
    smul_smul, mul_inv_cancel₀ hγ2, one_smul]

/-- Invertibility of $\Delta = I + B R^{-1} B^\top M - \gamma^{-2} M$ under $R \succ 0$,
$M \succeq 0$, $\gamma \ne 0$, and $\gamma^2 I - M \succ 0$. -/
theorem isUnit_gameDeltaMat (B : Matrix m k ℝ) {R : Matrix k k ℝ}
    {M : Matrix m m ℝ} {γ : ℝ} (hR : R.PosDef) (hM : M.PosSemidef) (hγ : γ ≠ 0)
    (hγM : ((γ ^ 2) • (1 : Matrix m m ℝ) - M).PosDef) :
    IsUnit (gameDeltaMat B R M γ) := by
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  have hprod : IsUnit ((γ ^ 2) • gameDeltaMat B R M γ) := by
    rw [← gammaSq_mul_gameDeltaMat_eq B hR hM hγ]
    exact (posDef_gammaSqSub_riccatiClosedLoopMat B hR hM hγM).isUnit.mul
      (isUnit_one_add_mul_inv_mul B hR hM)
  have hsmul : IsUnit ((γ ^ 2)⁻¹ • ((γ ^ 2) • gameDeltaMat B R M γ)) := by
    rw [Algebra.smul_def]
    exact ((inv_ne_zero hγ2).isUnit.map (algebraMap ℝ (Matrix m m ℝ))).mul hprod
  rwa [smul_smul, inv_mul_cancel₀ hγ2, one_smul] at hsmul

/-- Positive definiteness of $(\gamma^2 I - \tilde{M})^{-1}$ when $R \succ 0$, $M \succeq 0$, and
$\gamma^2 I - M \succ 0$. -/
theorem posDef_inv_gammaSqSub_riccatiClosedLoopMat (B : Matrix m k ℝ)
    {R : Matrix k k ℝ} {M : Matrix m m ℝ} {γ : ℝ} (hR : R.PosDef) (hM : M.PosSemidef)
    (hγM : ((γ ^ 2) • (1 : Matrix m m ℝ) - M).PosDef) :
    ((γ ^ 2) • (1 : Matrix m m ℝ) - riccatiClosedLoopMat B R M)⁻¹.PosDef :=
  (posDef_gammaSqSub_riccatiClosedLoopMat B hR hM hγM).inv

/-- Equivalence between the minimax disturbance gain $(\gamma^2 I - \tilde{M})^{-1} \tilde{M} A$
and the explicit formula $\gamma^{-2} M \Delta^{-1} A$. -/
theorem gameDistGain_formula (A : Matrix m m ℝ) (B : Matrix m k ℝ)
    {R : Matrix k k ℝ} {M : Matrix m m ℝ} {γ : ℝ} (hR : R.PosDef) (hM : M.PosSemidef)
    (hγ : γ ≠ 0) (hγM : ((γ ^ 2) • (1 : Matrix m m ℝ) - M).PosDef) :
    ((γ ^ 2) • (1 : Matrix m m ℝ) - riccatiClosedLoopMat B R M)⁻¹ *
        (riccatiClosedLoopMat B R M * A) =
      (γ ^ 2)⁻¹ • (M * (gameDeltaMat B R M γ)⁻¹ * A) := by
  let Mtilde := riccatiClosedLoopMat B R M
  let G := (γ ^ 2) • (1 : Matrix m m ℝ) - Mtilde
  let Δ := gameDeltaMat B R M γ
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  have hGunit : IsUnit G := (posDef_gammaSqSub_riccatiClosedLoopMat B hR hM hγM).isUnit
  have hΔunit : IsUnit Δ := isUnit_gameDeltaMat B hR hM hγ hγM
  have hwood : Mtilde * (1 + B * R⁻¹ * Bᵀ * M) = M :=
    (woodbury_riccatiClosedLoopMat B hR hM).2
  have hrel : ((γ ^ 2)⁻¹ • G) * M = Mtilde * Δ := by
    have hL : ((γ ^ 2)⁻¹ • G) * M = M - (γ ^ 2)⁻¹ • (Mtilde * M) := by
      dsimp only [G]
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hγ2, one_smul, Matrix.sub_mul, Matrix.one_mul,
        Matrix.smul_mul]
    have hR' : Mtilde * Δ = M - (γ ^ 2)⁻¹ • (Mtilde * M) := by
      dsimp only [Δ]; rw [gameDeltaMat_def, Matrix.mul_sub, hwood, Matrix.mul_smul]
    rw [hL, hR']
  have hMΔ : M * Δ⁻¹ = (γ ^ 2) • (G⁻¹ * Mtilde) := by
    calc M * Δ⁻¹
        = (((γ ^ 2) • G⁻¹) * ((γ ^ 2)⁻¹ • G)) * M * Δ⁻¹ := by
          rw [smul_mul_smul_comm, mul_inv_cancel₀ hγ2, one_smul, inv_mul_of_isUnit hGunit,
            Matrix.one_mul]
      _ = ((γ ^ 2) • G⁻¹) * (((γ ^ 2)⁻¹ • G) * M) * Δ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = ((γ ^ 2) • G⁻¹) * (Mtilde * Δ) * Δ⁻¹ := by rw [hrel]
      _ = (γ ^ 2) • (G⁻¹ * Mtilde) := by
          simp only [Matrix.mul_assoc]
          rw [mul_inv_of_isUnit hΔunit, Matrix.mul_one, Matrix.smul_mul]
  calc G⁻¹ * (Mtilde * A)
      = (γ ^ 2)⁻¹ • (((γ ^ 2) • (G⁻¹ * Mtilde)) * A) := by
        rw [Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hγ2, one_smul, Matrix.mul_assoc]
    _ = (γ ^ 2)⁻¹ • (M * Δ⁻¹ * A) := by rw [← hMΔ]

private lemma one_add_mul_inv_mul_delta_inv (A : Matrix m m ℝ)
    (B : Matrix m k ℝ) {R : Matrix k k ℝ} {M : Matrix m m ℝ} {γ : ℝ} (hR : R.PosDef)
    (hM : M.PosSemidef) (hγ : γ ≠ 0) (hγM : ((γ ^ 2) • (1 : Matrix m m ℝ) - M).PosDef) :
    A + (γ ^ 2)⁻¹ • (M * (gameDeltaMat B R M γ)⁻¹ * A) =
      (1 + B * R⁻¹ * Bᵀ * M) * ((gameDeltaMat B R M γ)⁻¹ * A) := by
  let Δ := gameDeltaMat B R M γ
  have hΔinv : Δ * Δ⁻¹ = 1 := mul_inv_of_isUnit (isUnit_gameDeltaMat B hR hM hγ hγM)
  calc A + (γ ^ 2)⁻¹ • (M * Δ⁻¹ * A)
      = (Δ * Δ⁻¹) * A + (γ ^ 2)⁻¹ • (M * (Δ⁻¹ * A)) := by
        rw [hΔinv, Matrix.one_mul, Matrix.mul_assoc M Δ⁻¹ A]
    _ = (Δ + (γ ^ 2)⁻¹ • M) * (Δ⁻¹ * A) := by
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc Δ Δ⁻¹ A]
    _ = (1 + B * R⁻¹ * Bᵀ * M) * (Δ⁻¹ * A) := by
        have hsum : Δ + (γ ^ 2)⁻¹ • M = 1 + B * R⁻¹ * Bᵀ * M := by
          dsimp only [Δ]; rw [gameDeltaMat_def]; abel
        rw [hsum]

/-- Equivalence between the nested control gain
$-(R + B^\top M B)^{-1} B^\top M (A + \gamma^{-2} M \Delta^{-1} A)$ and
$-R^{-1} B^\top M \Delta^{-1} A$ of Theorem 1(2) (line 257). -/
theorem gameControlGain_formula (A : Matrix m m ℝ) (B : Matrix m k ℝ)
    {R : Matrix k k ℝ} {M : Matrix m m ℝ} {γ : ℝ} (hR : R.PosDef) (hM : M.PosSemidef)
    (hγ : γ ≠ 0) (hγM : ((γ ^ 2) • (1 : Matrix m m ℝ) - M).PosDef) :
    -((lqrControlHessian B R M)⁻¹ * Bᵀ * M *
        (A + (γ ^ 2)⁻¹ • (M * (gameDeltaMat B R M γ)⁻¹ * A))) =
      -(R⁻¹ * Bᵀ * M * (gameDeltaMat B R M γ)⁻¹ * A) := by
  let S := lqrControlHessian B R M
  let Δ := gameDeltaMat B R M γ
  have hRinv : R * R⁻¹ = 1 := mul_inv_of_isUnit hR.isUnit
  have hSinv : S⁻¹ * S = 1 := inv_mul_of_isUnit (isUnit_lqrControlHessian B hR hM)
  have hfactor : Bᵀ * M * (1 + B * R⁻¹ * Bᵀ * M) = S * R⁻¹ * Bᵀ * M := by
    calc Bᵀ * M * (1 + B * R⁻¹ * Bᵀ * M)
        = (R * R⁻¹) * Bᵀ * M + (Bᵀ * M * B) * R⁻¹ * Bᵀ * M := by
          rw [hRinv, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (R + Bᵀ * M * B) * R⁻¹ * Bᵀ * M := by simp only [Matrix.add_mul]
      _ = S * R⁻¹ * Bᵀ * M := by rw [← lqrControlHessian_def]
  congr 1
  rw [one_add_mul_inv_mul_delta_inv A B hR hM hγ hγM]
  calc S⁻¹ * Bᵀ * M * ((1 + B * R⁻¹ * Bᵀ * M) * (Δ⁻¹ * A))
      = S⁻¹ * (Bᵀ * M * (1 + B * R⁻¹ * Bᵀ * M)) * (Δ⁻¹ * A) := by simp only [Matrix.mul_assoc]
    _ = (S⁻¹ * S) * R⁻¹ * Bᵀ * M * (Δ⁻¹ * A) := by rw [hfactor]; simp only [Matrix.mul_assoc]
    _ = R⁻¹ * Bᵀ * M * Δ⁻¹ * A := by rw [hSinv, Matrix.one_mul]; simp only [Matrix.mul_assoc]

/-- Equivalence of the two-step minimax Riccati operator
$Q + A^\top \tilde{M} A + A^\top \tilde{M} (\gamma^2 I - \tilde{M})^{-1} \tilde{M} A$ with the
explicit recursion $Q + A^\top M \Delta^{-1} A$ of Equation (5). -/
theorem gameRiccatiStep_formula (A : Matrix m m ℝ) (B : Matrix m k ℝ)
    (Q : Matrix m m ℝ) {R : Matrix k k ℝ} {M : Matrix m m ℝ} {γ : ℝ}
    (hR : R.PosDef) (hM : M.PosSemidef) (hγ : γ ≠ 0)
    (hγM : ((γ ^ 2) • (1 : Matrix m m ℝ) - M).PosDef) :
    Q + Aᵀ * riccatiClosedLoopMat B R M * A +
        Aᵀ * riccatiClosedLoopMat B R M *
          ((γ ^ 2) • (1 : Matrix m m ℝ) - riccatiClosedLoopMat B R M)⁻¹ *
          (riccatiClosedLoopMat B R M * A) =
      Q + Aᵀ * M * (gameDeltaMat B R M γ)⁻¹ * A := by
  let Mtilde := riccatiClosedLoopMat B R M
  let Δ := gameDeltaMat B R M γ
  have hwood : Mtilde * (1 + B * R⁻¹ * Bᵀ * M) = M :=
    (woodbury_riccatiClosedLoopMat B hR hM).2
  calc Q + Aᵀ * Mtilde * A +
          Aᵀ * Mtilde * ((γ ^ 2) • (1 : Matrix m m ℝ) - Mtilde)⁻¹ * (Mtilde * A)
      = Q + ((Aᵀ * Mtilde) * A +
          (Aᵀ * Mtilde) * (((γ ^ 2) • (1 : Matrix m m ℝ) - Mtilde)⁻¹ * (Mtilde * A))) := by
        rw [add_assoc]; simp only [Matrix.mul_assoc]
    _ = Q + (Aᵀ * Mtilde) * (A + (γ ^ 2)⁻¹ • (M * Δ⁻¹ * A)) := by
        rw [gameDistGain_formula A B hR hM hγ hγM, ← Matrix.mul_add]
    _ = Q + Aᵀ * (Mtilde * (1 + B * R⁻¹ * Bᵀ * M)) * (Δ⁻¹ * A) := by
        rw [one_add_mul_inv_mul_delta_inv A B hR hM hγ hγM]; simp only [Matrix.mul_assoc]; rfl
    _ = Q + Aᵀ * M * Δ⁻¹ * A := by rw [hwood]; simp only [Matrix.mul_assoc]

/-- Symmetry of $Q + A^\top M \Delta^{-1} A$ under symmetry of $Q$, $R \succ 0$, $M \succeq 0$,
$\gamma \ne 0$, and $\gamma^2 I - M \succ 0$. -/
theorem isSymm_gameRiccatiStep (A : Matrix m m ℝ) (B : Matrix m k ℝ)
    {Q : Matrix m m ℝ} {R : Matrix k k ℝ} {M : Matrix m m ℝ} {γ : ℝ}
    (hQ : Q.IsSymm) (hR : R.PosDef) (hM : M.PosSemidef) (hγ : γ ≠ 0)
    (hγM : ((γ ^ 2) • (1 : Matrix m m ℝ) - M).PosDef) :
    (Q + Aᵀ * M * (gameDeltaMat B R M γ)⁻¹ * A).IsSymm := by
  rw [← gameRiccatiStep_formula A B Q hR hM hγ hγM]
  let Mtilde := riccatiClosedLoopMat B R M
  let G := (γ ^ 2) • (1 : Matrix m m ℝ) - Mtilde
  have hMtilde : Mtilde.IsSymm :=
    isSymm_riccatiClosedLoopMat B hR.isHermitian.isSymm hM.isHermitian.isSymm
  have hG : G.IsSymm := (isSymm_one.smul (γ ^ 2)).sub hMtilde
  have hGinv : G⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hG.eq]
  have hquad1 : (Aᵀ * Mtilde * A).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hMtilde.eq, Matrix.mul_assoc]
  have hquad2 : (Aᵀ * Mtilde * G⁻¹ * (Mtilde * A)).IsSymm := by
    have heq : Aᵀ * Mtilde * G⁻¹ * (Mtilde * A) = (Mtilde * A)ᵀ * G⁻¹ * (Mtilde * A) := by
      rw [transpose_mul, hMtilde.eq]
    rw [heq, IsSymm, transpose_mul, transpose_mul, transpose_mul, transpose_mul,
      transpose_transpose, transpose_transpose, hMtilde.eq, hGinv.eq]
    simp only [Matrix.mul_assoc]
  exact (hQ.add hquad1).add hquad2

/-- Positive semidefiniteness of $Q + A^\top M \Delta^{-1} A$ under $Q \succeq 0$, $R \succ 0$,
$M \succeq 0$, $\gamma \ne 0$, and $\gamma^2 I - M \succ 0$. -/
theorem posSemidef_gameRiccatiStep (A : Matrix m m ℝ) (B : Matrix m k ℝ)
    {Q : Matrix m m ℝ} {R : Matrix k k ℝ} {M : Matrix m m ℝ} {γ : ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hM : M.PosSemidef) (hγ : γ ≠ 0)
    (hγM : ((γ ^ 2) • (1 : Matrix m m ℝ) - M).PosDef) :
    (Q + Aᵀ * M * (gameDeltaMat B R M γ)⁻¹ * A).PosSemidef := by
  rw [← gameRiccatiStep_formula A B Q hR hM hγ hγM]
  let Mtilde := riccatiClosedLoopMat B R M
  let G := (γ ^ 2) • (1 : Matrix m m ℝ) - Mtilde
  have hMtilde_psd : Mtilde.PosSemidef := posSemidef_riccatiClosedLoopMat B hR hM
  have hGinv_psd : G⁻¹.PosSemidef :=
    (posDef_inv_gammaSqSub_riccatiClosedLoopMat B hR hM hγM).posSemidef
  have heq : Aᵀ * Mtilde * G⁻¹ * (Mtilde * A) = (Mtilde * A)ᵀ * G⁻¹ * (Mtilde * A) := by
    rw [transpose_mul, hMtilde_psd.isHermitian.isSymm.eq]
  rw [heq]
  exact (hQ.add (posSemidef_conj_transpose A hMtilde_psd)).add
    (posSemidef_conj_transpose (Mtilde * A) hGinv_psd)

/-! ### Section 3: Single-stage saddle-point completion of squares -/

/-- **Exact single-stage game completion of squares**: decomposes the one-step quadratic Bellman
cost in terms of the saddle-point value matrix $Q + A^\top M \Delta^{-1} A$, the control deviation
$u - u_{\mathrm{br}}(x, d)$, and the disturbance deviation $d - d^\ast(x)$. -/
theorem game_stage_completion_of_squares (A : Matrix m m ℝ) (B : Matrix m k ℝ)
    (Q : Matrix m m ℝ) {R : Matrix k k ℝ} {M : Matrix m m ℝ} {γ : ℝ}
    (hR : R.PosDef) (hM : M.PosSemidef) (hγ : γ ≠ 0)
    (hγM : ((γ ^ 2) • (1 : Matrix m m ℝ) - M).PosDef) (x : m → ℝ) (u : k → ℝ) (d : m → ℝ) :
    let uBr := -((lqrControlHessian B R M)⁻¹ * Bᵀ * M) *ᵥ (A *ᵥ x + d)
    let dStar := ((γ ^ 2)⁻¹ • (M * (gameDeltaMat B R M γ)⁻¹ * A)) *ᵥ x
    x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) - γ ^ 2 * (d ⬝ᵥ d) +
        (A *ᵥ x + B *ᵥ u + d) ⬝ᵥ (M *ᵥ (A *ᵥ x + B *ᵥ u + d)) =
      x ⬝ᵥ ((Q + Aᵀ * M * (gameDeltaMat B R M γ)⁻¹ * A) *ᵥ x) +
        (u - uBr) ⬝ᵥ (lqrControlHessian B R M *ᵥ (u - uBr)) -
        (d - dStar) ⬝ᵥ (((γ ^ 2) • (1 : Matrix m m ℝ) - riccatiClosedLoopMat B R M) *ᵥ
          (d - dStar)) := by
  intro uBr dStar
  let S := lqrControlHessian B R M
  let Mtilde := riccatiClosedLoopMat B R M
  let G := (γ ^ 2) • (1 : Matrix m m ℝ) - Mtilde
  have hMtilde_symm : Mtilde.IsSymm :=
    isSymm_riccatiClosedLoopMat B hR.isHermitian.isSymm hM.isHermitian.isSymm
  have hGsymm : G.IsSymm := (isSymm_one.smul (γ ^ 2)).sub hMtilde_symm
  have hGinv : G * G⁻¹ = 1 :=
    mul_inv_of_isUnit (posDef_gammaSqSub_riccatiClosedLoopMat B hR hM hγM).isUnit
  have hu_step : u ⬝ᵥ (R *ᵥ u) + (A *ᵥ x + B *ᵥ u + d) ⬝ᵥ (M *ᵥ (A *ᵥ x + B *ᵥ u + d)) =
      (A *ᵥ x + d) ⬝ᵥ (Mtilde *ᵥ (A *ᵥ x + d)) + (u - uBr) ⬝ᵥ (S *ᵥ (u - uBr)) := by
    have hq := quad_riccatiClosedLoopMat_eq B hR hM (A *ᵥ x + d)
    dsimp only at hq
    have hMsymm : M.IsSymm := hM.isHermitian.isSymm
    have hSsymm : S.IsSymm := isSymm_lqrControlHessian B hR.isHermitian.isSymm hMsymm
    have hS := isUnit_lqrControlHessian B hR hM
    have hSuBr : S *ᵥ uBr = -((Bᵀ * M) *ᵥ (A *ᵥ x + d)) := by
      dsimp only [uBr, S]; rw [neg_mulVec, mulVec_neg, mulVec_mulVec]; congr 2
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_inv_of_isUnit hS, Matrix.one_mul]
    have hSu : u ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ (R *ᵥ u) + (B *ᵥ u) ⬝ᵥ (M *ᵥ (B *ᵥ u)) := by
      dsimp only [S]; rw [lqrControlHessian_def, add_mulVec, dotProduct_add,
        dotProduct_transpose_mul_mul_mulVec]
    have hcross : (A *ᵥ x + d) ⬝ᵥ (M *ᵥ (B *ᵥ u)) = -(u ⬝ᵥ (S *ᵥ uBr)) := by
      rw [hSuBr, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec u Bᵀ _, vecMul_transpose,
        hMsymm.dotProduct_mulVec_comm, neg_neg]
    have hdyn : A *ᵥ x + B *ᵥ u + d = (A *ᵥ x + d) + B *ᵥ u := by abel
    have huBr_id : -((lqrControlHessian B R M)⁻¹ * (Bᵀ * M)) *ᵥ (A *ᵥ x + d) = uBr := by
      dsimp only [uBr]; simp only [Matrix.mul_assoc]
    rw [huBr_id] at hq
    rw [hdyn, hMsymm.add_dotProduct_mulVec_add, hSsymm.sub_dotProduct_mulVec_sub, hSu, hcross]
    linarith [hq]
  have hdStar_eq : dStar = G⁻¹ *ᵥ ((Mtilde * A) *ᵥ x) := by
    dsimp only [dStar, G, Mtilde]; rw [← gameDistGain_formula A B hR hM hγ hγM, ← mulVec_mulVec]
  have hGdStar : G *ᵥ dStar = (Mtilde * A) *ᵥ x := by
    rw [hdStar_eq, mulVec_mulVec, hGinv, one_mulVec]
  have hd_expand : (A *ᵥ x + d) ⬝ᵥ (Mtilde *ᵥ (A *ᵥ x + d)) - γ ^ 2 * (d ⬝ᵥ d) =
      x ⬝ᵥ ((Aᵀ * Mtilde * A) *ᵥ x) + x ⬝ᵥ ((Aᵀ * Mtilde * G⁻¹ * (Mtilde * A)) *ᵥ x) -
        (d - dStar) ⬝ᵥ (G *ᵥ (d - dStar)) := by
    have hG_quad : (d - dStar) ⬝ᵥ (G *ᵥ (d - dStar)) =
        γ ^ 2 * (d ⬝ᵥ d) - d ⬝ᵥ (Mtilde *ᵥ d) - 2 * (d ⬝ᵥ ((Mtilde * A) *ᵥ x)) +
          x ⬝ᵥ ((Aᵀ * Mtilde * G⁻¹ * (Mtilde * A)) *ᵥ x) := by
      rw [hGsymm.sub_dotProduct_mulVec_sub, hGdStar]
      have hd_term : d ⬝ᵥ (G *ᵥ d) = γ ^ 2 * (d ⬝ᵥ d) - d ⬝ᵥ (Mtilde *ᵥ d) := by
        dsimp only [G]
        rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hds_term : dStar ⬝ᵥ ((Mtilde * A) *ᵥ x) =
          x ⬝ᵥ ((Aᵀ * Mtilde * G⁻¹ * (Mtilde * A)) *ᵥ x) := by
        rw [hdStar_eq, dotProduct_comm]
        have heq : Aᵀ * Mtilde * G⁻¹ * (Mtilde * A) = (Mtilde * A)ᵀ * G⁻¹ * (Mtilde * A) := by
          rw [transpose_mul, hMtilde_symm.eq]
        rw [heq, dotProduct_transpose_mul_mul_mulVec]
      rw [hd_term, hds_term]; ring
    have hcross_d : (A *ᵥ x) ⬝ᵥ (Mtilde *ᵥ d) = d ⬝ᵥ ((Mtilde * A) *ᵥ x) := by
      rw [← hMtilde_symm.dotProduct_mulVec_comm (x := d) (y := A *ᵥ x), mulVec_mulVec]
    rw [hMtilde_symm.add_dotProduct_mulVec_add, hG_quad,
      ← dotProduct_transpose_mul_mul_mulVec A Mtilde x, hcross_d]
    ring
  rw [← gameRiccatiStep_formula A B Q hR hM hγ hγM, add_assoc Q, add_mulVec, add_mulVec,
    dotProduct_add, dotProduct_add]
  change _ = x ⬝ᵥ (Q *ᵥ x) +
      (x ⬝ᵥ ((Aᵀ * Mtilde * A) *ᵥ x) + x ⬝ᵥ ((Aᵀ * Mtilde * G⁻¹ * (Mtilde * A)) *ᵥ x)) +
      (u - uBr) ⬝ᵥ (S *ᵥ (u - uBr)) - (d - dStar) ⬝ᵥ (G *ᵥ (d - dStar))
  linarith [hu_step, hd_expand]

/-- **Single-stage saddle-point specialization at $u = u^\ast(x)$**: evaluating at the saddle-point
control cancels the control-deviation quadratic and sharpens the disturbance concavity matrix from
$\gamma^2 I - \tilde{M}$ to $\gamma^2 I - M$. -/
theorem game_stage_completion_of_squares_at_optimal_control (A : Matrix m m ℝ)
    (B : Matrix m k ℝ) (Q : Matrix m m ℝ) {R : Matrix k k ℝ} {M : Matrix m m ℝ} {γ : ℝ}
    (hR : R.PosDef) (hM : M.PosSemidef) (hγ : γ ≠ 0)
    (hγM : ((γ ^ 2) • (1 : Matrix m m ℝ) - M).PosDef) (x : m → ℝ) (d : m → ℝ) :
    let uStar := -(R⁻¹ * Bᵀ * M * (gameDeltaMat B R M γ)⁻¹ * A) *ᵥ x
    let dStar := ((γ ^ 2)⁻¹ • (M * (gameDeltaMat B R M γ)⁻¹ * A)) *ᵥ x
    x ⬝ᵥ (Q *ᵥ x) + uStar ⬝ᵥ (R *ᵥ uStar) - γ ^ 2 * (d ⬝ᵥ d) +
        (A *ᵥ x + B *ᵥ uStar + d) ⬝ᵥ (M *ᵥ (A *ᵥ x + B *ᵥ uStar + d)) =
      x ⬝ᵥ ((Q + Aᵀ * M * (gameDeltaMat B R M γ)⁻¹ * A) *ᵥ x) -
        (d - dStar) ⬝ᵥ (((γ ^ 2) • (1 : Matrix m m ℝ) - M) *ᵥ (d - dStar)) := by
  intro uStar dStar
  let S := lqrControlHessian B R M
  let K := S⁻¹ * Bᵀ * M
  have hS := isUnit_lqrControlHessian B hR hM
  have hSsymm : S.IsSymm :=
    isSymm_lqrControlHessian B hR.isHermitian.isSymm hM.isHermitian.isSymm
  have hMsymm : M.IsSymm := hM.isHermitian.isSymm
  have hKTSK : Kᵀ * S * K = M * B * S⁻¹ * Bᵀ * M := by
    have hKT : Kᵀ = M * B * S⁻¹ := by
      dsimp only [K]
      rw [transpose_mul, transpose_mul, transpose_transpose, hMsymm.eq, transpose_nonsing_inv,
        hSsymm.eq, Matrix.mul_assoc]
    calc Kᵀ * S * K
        = (M * B * S⁻¹) * S * (S⁻¹ * Bᵀ * M) := by rw [hKT]
      _ = M * B * (S⁻¹ * S) * S⁻¹ * Bᵀ * M := by simp only [Matrix.mul_assoc]
      _ = M * B * S⁻¹ * Bᵀ * M := by rw [inv_mul_of_isUnit hS, Matrix.mul_one, Matrix.mul_assoc]
  have huStar_eq : uStar = -(K *ᵥ (A *ᵥ x + dStar)) := by
    dsimp only [uStar, dStar, K, S]
    rw [← gameControlGain_formula A B hR hM hγ hγM, neg_mulVec]
    congr 1
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, Matrix.mul_add, add_mulVec]
  have hdiff : uStar - (-(K *ᵥ (A *ᵥ x + d))) = K *ᵥ (d - dStar) := by
    rw [huStar_eq, sub_neg_eq_add, neg_add_eq_sub, ← mulVec_sub]; congr 1; abel
  have hquad : (K *ᵥ (d - dStar)) ⬝ᵥ (S *ᵥ (K *ᵥ (d - dStar))) -
      (d - dStar) ⬝ᵥ (((γ ^ 2) • (1 : Matrix m m ℝ) - riccatiClosedLoopMat B R M) *ᵥ
        (d - dStar)) =
      -((d - dStar) ⬝ᵥ (((γ ^ 2) • (1 : Matrix m m ℝ) - M) *ᵥ (d - dStar))) := by
    rw [← dotProduct_transpose_mul_mul_mulVec K S (d - dStar), hKTSK]
    have hmat : ((γ ^ 2) • (1 : Matrix m m ℝ) - riccatiClosedLoopMat B R M) =
        ((γ ^ 2) • (1 : Matrix m m ℝ) - M) + M * B * S⁻¹ * Bᵀ * M := by
      rw [riccatiClosedLoopMat_def]; abel
    rw [hmat, add_mulVec, dotProduct_add]; ring
  have hbase := game_stage_completion_of_squares A B Q hR hM hγ hγM x uStar d
  dsimp only at hbase
  rw [hbase, show -((lqrControlHessian B R M)⁻¹ * Bᵀ * M) *ᵥ (A *ᵥ x + d) =
    -(K *ᵥ (A *ᵥ x + d)) from by rw [neg_mulVec], hdiff]
  linarith [hquad]

/-- **Perturbed single-stage quadratic identity**: for $u = u^\ast(x) + \delta u$, separates the
control perturbation $\delta u$ from the shifted disturbance residual. -/
theorem game_stage_completion_of_squares_perturbed (A : Matrix m m ℝ)
    (B : Matrix m k ℝ) (Q : Matrix m m ℝ) {R : Matrix k k ℝ} {M : Matrix m m ℝ} {γ : ℝ}
    (hR : R.PosDef) (hM : M.PosSemidef) (hγ : γ ≠ 0)
    (hγM : ((γ ^ 2) • (1 : Matrix m m ℝ) - M).PosDef) (x : m → ℝ) (δu : k → ℝ) (d : m → ℝ) :
    let u := -(R⁻¹ * Bᵀ * M * (gameDeltaMat B R M γ)⁻¹ * A) *ᵥ x + δu
    let dStar := ((γ ^ 2)⁻¹ • (M * (gameDeltaMat B R M γ)⁻¹ * A)) *ᵥ x
    let Hγ := (γ ^ 2) • (1 : Matrix m m ℝ) - M
    x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) - γ ^ 2 * (d ⬝ᵥ d) +
        (A *ᵥ x + B *ᵥ u + d) ⬝ᵥ (M *ᵥ (A *ᵥ x + B *ᵥ u + d)) =
      x ⬝ᵥ ((Q + Aᵀ * M * (gameDeltaMat B R M γ)⁻¹ * A) *ᵥ x) +
        δu ⬝ᵥ ((lqrControlHessian B R M + Bᵀ * M * Hγ⁻¹ * M * B) *ᵥ δu) -
        ((d - dStar) - (Hγ⁻¹ * (M * B)) *ᵥ δu) ⬝ᵥ
          (Hγ *ᵥ ((d - dStar) - (Hγ⁻¹ * (M * B)) *ᵥ δu)) := by
  intro u dStar Hγ
  let uStar := -(R⁻¹ * Bᵀ * M * (gameDeltaMat B R M γ)⁻¹ * A) *ᵥ x
  let S := lqrControlHessian B R M
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hMsymm : M.IsSymm := hM.isHermitian.isSymm
  have hHγsymm : Hγ.IsSymm := hγM.isHermitian.isSymm
  have hHγinv : Hγ * Hγ⁻¹ = 1 := mul_inv_of_isUnit hγM.isUnit
  have hS := isUnit_lqrControlHessian B hR hM
  have huStar_eq : uStar = -(S⁻¹ * Bᵀ * M) *ᵥ (A *ᵥ x + dStar) := by
    dsimp only [uStar, dStar, S]
    rw [← gameControlGain_formula A B hR hM hγ hγM, neg_mulVec]
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, Matrix.mul_add, add_mulVec, neg_add,
      ← neg_mulVec, ← neg_mulVec]
    simp only [Matrix.neg_mul]
  have hstat : R *ᵥ uStar + (Bᵀ * M) *ᵥ (A *ᵥ x + B *ᵥ uStar + dStar) = 0 := by
    have hSu : S *ᵥ uStar = -((Bᵀ * M) *ᵥ (A *ᵥ x + dStar)) := by
      rw [huStar_eq, neg_mulVec, mulVec_neg, mulVec_mulVec]; congr 2
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_inv_of_isUnit hS, Matrix.one_mul]
    have hexpand : R *ᵥ uStar + (Bᵀ * M) *ᵥ (A *ᵥ x + B *ᵥ uStar + dStar) =
        S *ᵥ uStar + (Bᵀ * M) *ᵥ (A *ᵥ x + dStar) := by
      dsimp only [S]
      rw [lqrControlHessian_def, add_mulVec, mulVec_add, mulVec_add (Bᵀ * M) (A *ᵥ x) dStar,
        mulVec_add (Bᵀ * M) (A *ᵥ x) (B *ᵥ uStar), mulVec_mulVec uStar (Bᵀ * M) B]
      abel
    rw [hexpand, hSu, neg_add_cancel]
  have hcross_u : δu ⬝ᵥ (R *ᵥ uStar) +
      (B *ᵥ δu) ⬝ᵥ (M *ᵥ (A *ᵥ x + B *ᵥ uStar + d)) =
      ((M * B) *ᵥ δu) ⬝ᵥ (d - dStar) := by
    have hB : (B *ᵥ δu) ⬝ᵥ (M *ᵥ (A *ᵥ x + B *ᵥ uStar + d)) =
        δu ⬝ᵥ ((Bᵀ * M) *ᵥ (A *ᵥ x + B *ᵥ uStar + d)) := by
      rw [← mulVec_mulVec, dotProduct_mulVec δu Bᵀ _, vecMul_transpose]
    have hsplit : A *ᵥ x + B *ᵥ uStar + d = (A *ᵥ x + B *ᵥ uStar + dStar) + (d - dStar) := by
      abel
    rw [hB, hsplit, mulVec_add, dotProduct_add, ← add_assoc, ← dotProduct_add, hstat,
      dotProduct_zero, zero_add, ← mulVec_mulVec, dotProduct_mulVec δu Bᵀ _, vecMul_transpose,
      hMsymm.dotProduct_mulVec_comm (x := B *ᵥ δu) (y := d - dStar), mulVec_mulVec,
      dotProduct_comm]
  have hpert_u : x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) - γ ^ 2 * (d ⬝ᵥ d) +
      (A *ᵥ x + B *ᵥ u + d) ⬝ᵥ (M *ᵥ (A *ᵥ x + B *ᵥ u + d)) =
      x ⬝ᵥ (Q *ᵥ x) + uStar ⬝ᵥ (R *ᵥ uStar) - γ ^ 2 * (d ⬝ᵥ d) +
        (A *ᵥ x + B *ᵥ uStar + d) ⬝ᵥ (M *ᵥ (A *ᵥ x + B *ᵥ uStar + d)) +
        δu ⬝ᵥ (S *ᵥ δu) + 2 * (((M * B) *ᵥ δu) ⬝ᵥ (d - dStar)) := by
    have hu_def : u = uStar + δu := rfl
    have hdyn : A *ᵥ x + B *ᵥ u + d = (A *ᵥ x + B *ᵥ uStar + d) + B *ᵥ δu := by
      rw [hu_def, mulVec_add]; abel
    have hS_δu : δu ⬝ᵥ (S *ᵥ δu) =
        δu ⬝ᵥ (R *ᵥ δu) + (B *ᵥ δu) ⬝ᵥ (M *ᵥ (B *ᵥ δu)) := by
      dsimp only [S]; rw [lqrControlHessian_def, add_mulVec, dotProduct_add,
        dotProduct_transpose_mul_mul_mulVec]
    rw [hu_def, hdyn, hRsymm.add_dotProduct_mulVec_add, hMsymm.add_dotProduct_mulVec_add,
      hRsymm.dotProduct_mulVec_comm (x := uStar) (y := δu),
      hMsymm.dotProduct_mulVec_comm (x := A *ᵥ x + B *ᵥ uStar + d) (y := B *ᵥ δu), hS_δu]
    linarith [hcross_u]
  set e := d - dStar
  set w := (Hγ⁻¹ * (M * B)) *ᵥ δu
  have hHγw : Hγ *ᵥ w = (M * B) *ᵥ δu := by
    dsimp only [w]; rw [mulVec_mulVec, ← Matrix.mul_assoc Hγ Hγ⁻¹ (M * B), hHγinv, Matrix.one_mul]
  have hw_quad : w ⬝ᵥ (Hγ *ᵥ w) = δu ⬝ᵥ ((Bᵀ * M * Hγ⁻¹ * M * B) *ᵥ δu) := by
    rw [hHγw]; dsimp only [w]
    have heq : Bᵀ * M * Hγ⁻¹ * M * B = (M * B)ᵀ * Hγ⁻¹ * (M * B) := by
      rw [transpose_mul, hMsymm.eq]; simp only [Matrix.mul_assoc]
    rw [heq, dotProduct_transpose_mul_mul_mulVec, mulVec_mulVec, dotProduct_comm]
  have hd_shift : (e - w) ⬝ᵥ (Hγ *ᵥ (e - w)) =
      e ⬝ᵥ (Hγ *ᵥ e) - 2 * (((M * B) *ᵥ δu) ⬝ᵥ e) +
        δu ⬝ᵥ ((Bᵀ * M * Hγ⁻¹ * M * B) *ᵥ δu) := by
    rw [hHγsymm.sub_dotProduct_mulVec_sub, hw_quad, hHγw,
      dotProduct_comm e ((M * B) *ᵥ δu)]; ring
  have hopt := game_stage_completion_of_squares_at_optimal_control A B Q hR hM hγ hγM x d
  dsimp only at hopt
  change x ⬝ᵥ (Q *ᵥ x) + uStar ⬝ᵥ (R *ᵥ uStar) - γ ^ 2 * (d ⬝ᵥ d) +
      (A *ᵥ x + B *ᵥ uStar + d) ⬝ᵥ (M *ᵥ (A *ᵥ x + B *ᵥ uStar + d)) =
    x ⬝ᵥ ((Q + Aᵀ * M * (gameDeltaMat B R M γ)⁻¹ * A) *ᵥ x) - e ⬝ᵥ (Hγ *ᵥ e) at hopt
  change _ = _ + δu ⬝ᵥ ((S + Bᵀ * M * Hγ⁻¹ * M * B) *ᵥ δu) - _
  rw [hpert_u, hopt, add_mulVec S, dotProduct_add]
  linarith [hd_shift]

/-- **Perturbed single-stage quadratic upper bound**: under $\gamma^2 I - M \succ 0$, any
control perturbation $u = u^\ast(x) + \delta u$ incurs at most a quadratic penalty in $\delta u$
uniformly over all disturbances $d$. -/
theorem game_stage_perturbed_upper_bound (A : Matrix m m ℝ) (B : Matrix m k ℝ)
    (Q : Matrix m m ℝ) {R : Matrix k k ℝ} {M : Matrix m m ℝ} {γ : ℝ}
    (hR : R.PosDef) (hM : M.PosSemidef) (hγ : γ ≠ 0)
    (hγM : ((γ ^ 2) • (1 : Matrix m m ℝ) - M).PosDef) (x : m → ℝ) (δu : k → ℝ) (d : m → ℝ) :
    let u := -(R⁻¹ * Bᵀ * M * (gameDeltaMat B R M γ)⁻¹ * A) *ᵥ x + δu
    let Hγ := (γ ^ 2) • (1 : Matrix m m ℝ) - M
    x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) - γ ^ 2 * (d ⬝ᵥ d) +
        (A *ᵥ x + B *ᵥ u + d) ⬝ᵥ (M *ᵥ (A *ᵥ x + B *ᵥ u + d)) ≤
      x ⬝ᵥ ((Q + Aᵀ * M * (gameDeltaMat B R M γ)⁻¹ * A) *ᵥ x) +
        δu ⬝ᵥ ((lqrControlHessian B R M + Bᵀ * M * Hγ⁻¹ * M * B) *ᵥ δu) := by
  have hid := game_stage_completion_of_squares_perturbed A B Q hR hM hγ hγM x δu d
  dsimp only at hid ⊢
  rw [hid]
  exact sub_le_self _ (posSemidef_quad_nonneg hγM.posSemidef _)

end GameRiccati

/-! ### Section 4: Positive semidefiniteness of `devRiccati` and `augRiccati` -/

section LeaderFollowerRiccatiPositivity

namespace LeaderFollowerParams

variable {ℓx ℓu T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T)

/-- Positive semidefiniteness $\breve{M}_k \succeq 0$ for every $k \in \{0, \dots, T\}$ under
Assumption 1 (`AssumpConvexity`) and stage disturbance concavity
$\gamma^2 I - \breve{M}_{t+1} \succ 0$. -/
theorem posSemidef_devRiccati {γ : ℝ} (hγ : γ ≠ 0) (hconv : AssumpConvexity sys)
    (hconc : ∀ t : Fin T,
      ((γ ^ 2) • (1 : Matrix (Fin ℓx) (Fin ℓx) ℝ) - sys.devRiccati γ t.succ).PosDef)
    (k : Fin (T + 1)) :
    (sys.devRiccati γ k).PosSemidef := by
  induction k using Fin.reverseInduction with
  | last => rw [sys.devRiccati_last]; exact PosSemidef.zero
  | cast t ih =>
    rw [sys.devRiccati_castSucc, sys.devRiccatiStep_def]
    have hΔ : sys.devDelta γ t (sys.devRiccati γ t.succ) =
        gameDeltaMat (sys.B t) (sys.R t) (sys.devRiccati γ t.succ) γ := rfl
    rw [hΔ]
    obtain ⟨hQ, _, hR, _⟩ := hconv t
    exact posSemidef_gameRiccatiStep (sys.A t) (sys.B t) hQ hR ih hγ (hconc t)

/-- Positive semidefiniteness $\bar{M}_k \succeq 0$ for every $k \in \{0, \dots, T\}$ under
Assumption 1 (`AssumpConvexity`) and stage disturbance concavity
$\gamma^2 I - \bar{M}_{t+1} \succ 0$. -/
theorem posSemidef_augRiccati {γ : ℝ} (hγ : γ ≠ 0) (hconv : AssumpConvexity sys)
    (hconc : ∀ t : Fin T,
      ((γ ^ 2) • (1 : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) -
        sys.augRiccati γ t.succ).PosDef)
    (k : Fin (T + 1)) :
    (sys.augRiccati γ k).PosSemidef := by
  induction k using Fin.reverseInduction with
  | last => rw [sys.augRiccati_last]; exact PosSemidef.zero
  | cast t ih =>
    rw [sys.augRiccati_castSucc, sys.augRiccatiStep_def]
    have hΔ : sys.augDelta γ t (sys.augRiccati γ t.succ) =
        gameDeltaMat (sys.augB t) (sys.augR t) (sys.augRiccati γ t.succ) γ := rfl
    rw [hΔ]
    obtain ⟨_, haugQ, _, haugR⟩ := hconv t
    exact posSemidef_gameRiccatiStep (sys.augA t) (sys.augB t) haugQ haugR ih hγ (hconc t)

end LeaderFollowerParams

end LeaderFollowerRiccatiPositivity

end Papers.arxiv_2012_02838
