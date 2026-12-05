module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anushri Dixit, Mohamadreza Ahmadi, Joel W.
   Burdick, "Risk-Sensitive Motion Planning using Entropic Value-at-Risk", arXiv:2011.11211
   (v1), https://arxiv.org/abs/2011.11211. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2011_11211.RiskPreliminaries

/-!
# Section III Problem Statement: LTI Dynamics, Moving Polytopic Obstacles, and EVaR MPC

This module formalizes Section III of Anushri Dixit, Mohamadreza Ahmadi, and Joel W. Burdick,
*Risk-Sensitive Motion Planning using Entropic Value-at-Risk*, European Control Conference
(ECC) 2021 (`arXiv:2011.11211v1`), under standard Lean axioms:

1. **Discrete-time linear system (Eq. (5))**:
   - `Papers.arxiv_2011_11211.LinearOutputSystem` models `x(t + 1) = A x(t) + B u(t)` and
     `y(t) = C x(t) + D u(t)` via `Matrix.controlTrajectory`.
2. **Randomly moving polytopic obstacles and Euclidean safe-set distance (Eqs. (6)–(9))**:
   - `Papers.arxiv_2011_11211.rigidMove` and `Papers.arxiv_2011_11211.rigidMoveInv` model
     orthogonal rotations and translations around obstacle centers `a_l`, proving isometric
     invariance of `Metric.infDist`.
   - `Papers.arxiv_2011_11211.PolytopicObstacle`, `movedObstacle`, `openSafeSet`, `safeSet`,
     `movedSafeSet`, `rotatedUnitNormal`, and `safeSetDist` establish equivalence of the forward
     and pullback obstacle equations in Eq. (7) and equality of distances to the open and closed
     safe sets (Eq. (8)).
3. **Finite obstacle distributions (Assumption 1) and Problem 1 (Eq. (11))**:
   - `Papers.arxiv_2011_11211.ObstacleScenarioDist` and `Papers.arxiv_2011_11211.MPCProblem1`
     formalize Assumption 1, the EVaR safety constraint (Eq. (10)), and the receding-horizon MPC
     optimization (Eq. (11)).

## Main declarations

* `Papers.arxiv_2011_11211.LinearOutputSystem`
* `Papers.arxiv_2011_11211.rigidMove`, `Papers.arxiv_2011_11211.rigidMoveInv`,
  `Papers.arxiv_2011_11211.isometry_rigidMove`
* `Papers.arxiv_2011_11211.PolytopicObstacle`,
  `Papers.arxiv_2011_11211.PolytopicObstacle.rotatedUnitNormal`,
  `Papers.arxiv_2011_11211.safeSetDist`,
  `Papers.arxiv_2011_11211.PolytopicObstacle.safeSetDist_movedObstacle_compl_eq`
* `Papers.arxiv_2011_11211.ObstacleScenarioDist`, `Papers.arxiv_2011_11211.MPCProblem1`

## Formalization Notes

* `root.tex` (`arXiv:2011.11211v1`), Section III (lines 200–343): Eqs. (5)–(10), Assumption 1,
  and Problem 1 (Eq. (11)).
* `\mathcal{O}_l` in Eq. (6) is typed in output space `EuclideanSpace ℝ (Fin ny)` consistent with
  Eqs. (8)–(9) (see `README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2011_11211

open Metric Matrix ProbabilityTheory Set
open scoped BigOperators

/-! ### Discrete-time linear control system -/

/-- Discrete-time linear time-invariant control system (Eq. (5)):
`x(t + 1) = A x(t) + B u(t)`, `y(t) = C x(t) + D u(t)`. -/
@[ext]
structure LinearOutputSystem (nx nu ny : ℕ) where
  /-- State transition matrix `A ∈ ℝ^{nx × nx}`. -/
  A : Matrix (Fin nx) (Fin nx) ℝ
  /-- Control input matrix `B ∈ ℝ^{nx × nu}`. -/
  B : Matrix (Fin nx) (Fin nu) ℝ
  /-- State-to-output matrix `C ∈ ℝ^{ny × nx}`. -/
  C : Matrix (Fin ny) (Fin nx) ℝ
  /-- Feedthrough control-to-output matrix `D ∈ ℝ^{ny × nu}`. -/
  D : Matrix (Fin ny) (Fin nu) ℝ

/-- State trajectory `k ↦ x_k` rolled out from initial state `x₀` under control sequence `u` via
`Matrix.controlTrajectory` (Eqs. (11b), (11g)). -/
def LinearOutputSystem.stateTraj {nx nu ny : ℕ} (sys : LinearOutputSystem nx nu ny)
    (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) : ℕ → Fin nx → ℝ :=
  Matrix.controlTrajectory sys.A sys.B x₀ u

/-- Definitional unfolding of `LinearOutputSystem.stateTraj`. -/
theorem LinearOutputSystem.stateTraj_def {nx nu ny : ℕ} (sys : LinearOutputSystem nx nu ny)
    (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    sys.stateTraj x₀ u = Matrix.controlTrajectory sys.A sys.B x₀ u := by
  rfl

@[simp, grind =]
lemma LinearOutputSystem.stateTraj_zero {nx nu ny : ℕ} (sys : LinearOutputSystem nx nu ny)
    (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    sys.stateTraj x₀ u 0 = x₀ :=
  Matrix.controlTrajectory_zero sys.A sys.B x₀ u

@[simp, grind =]
lemma LinearOutputSystem.stateTraj_succ {nx nu ny : ℕ} (sys : LinearOutputSystem nx nu ny)
    (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (k : ℕ) :
    sys.stateTraj x₀ u (k + 1) = sys.A *ᵥ sys.stateTraj x₀ u k + sys.B *ᵥ u k :=
  Matrix.controlTrajectory_succ sys.A sys.B x₀ u k

/-- Output vector `y = C x + D u` in `EuclideanSpace ℝ (Fin ny)` (Eq. (11c)). -/
noncomputable def LinearOutputSystem.outputVec {nx nu ny : ℕ} (sys : LinearOutputSystem nx nu ny)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) : EuclideanSpace ℝ (Fin ny) :=
  WithLp.toLp 2 (sys.C *ᵥ x + sys.D *ᵥ u)

/-- Definitional unfolding of `LinearOutputSystem.outputVec`. -/
theorem LinearOutputSystem.outputVec_def {nx nu ny : ℕ} (sys : LinearOutputSystem nx nu ny)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    sys.outputVec x u = WithLp.toLp 2 (sys.C *ᵥ x + sys.D *ᵥ u) := by
  rfl

@[simp, grind =]
lemma LinearOutputSystem.outputVec_apply {nx nu ny : ℕ} (sys : LinearOutputSystem nx nu ny)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (i : Fin ny) :
    sys.outputVec x u i = (sys.C *ᵥ x + sys.D *ᵥ u) i := by
  rfl

/-- Output trajectory `y_k = C x_k + D u_k` in `EuclideanSpace ℝ (Fin ny)`. -/
noncomputable def LinearOutputSystem.outputTraj {nx nu ny : ℕ} (sys : LinearOutputSystem nx nu ny)
    (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin ny) :=
  sys.outputVec (sys.stateTraj x₀ u k) (u k)

/-- Definitional unfolding of `LinearOutputSystem.outputTraj`. -/
theorem LinearOutputSystem.outputTraj_def {nx nu ny : ℕ} (sys : LinearOutputSystem nx nu ny)
    (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    sys.outputTraj x₀ u = fun k ↦ sys.outputVec (sys.stateTraj x₀ u k) (u k) := by
  rfl

@[simp, grind =]
lemma LinearOutputSystem.outputTraj_apply {nx nu ny : ℕ} (sys : LinearOutputSystem nx nu ny)
    (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (k : ℕ) :
    sys.outputTraj x₀ u k = sys.outputVec (sys.stateTraj x₀ u k) (u k) := by
  rfl

/-! ### Orthogonal rigid motions, polytopic obstacles, and Euclidean safe-set distance -/

/-- Euclidean rigid motion `y ↦ R (y - a) + a + w` rotating around center `a` by `R ∈ O(ny)` and
translating by `w` (Eq. (7), `root.tex:221`). -/
noncomputable def rigidMove {ny : ℕ} (R : Matrix.orthogonalGroup (Fin ny) ℝ)
    (a w y : EuclideanSpace ℝ (Fin ny)) : EuclideanSpace ℝ (Fin ny) :=
  Matrix.toEuclideanLin R.1 (y - a) + a + w

/-- Definitional unfolding of `rigidMove`. -/
theorem rigidMove_def {ny : ℕ} (R : Matrix.orthogonalGroup (Fin ny) ℝ)
    (a w : EuclideanSpace ℝ (Fin ny)) :
    rigidMove R a w = fun y ↦ Matrix.toEuclideanLin R.1 (y - a) + a + w := by
  rfl

@[grind =]
lemma rigidMove_apply {ny : ℕ} (R : Matrix.orthogonalGroup (Fin ny) ℝ)
    (a w y : EuclideanSpace ℝ (Fin ny)) :
    rigidMove R a w y = Matrix.toEuclideanLin R.1 (y - a) + a + w := by
  rfl

/-- Inverse Euclidean rigid motion `y ↦ Rᵀ (y - a - w) + a` (Eq. (7), `root.tex:222`). -/
noncomputable def rigidMoveInv {ny : ℕ} (R : Matrix.orthogonalGroup (Fin ny) ℝ)
    (a w y : EuclideanSpace ℝ (Fin ny)) : EuclideanSpace ℝ (Fin ny) :=
  Matrix.toEuclideanLin R.1ᵀ (y - a - w) + a

/-- Definitional unfolding of `rigidMoveInv`. -/
theorem rigidMoveInv_def {ny : ℕ} (R : Matrix.orthogonalGroup (Fin ny) ℝ)
    (a w : EuclideanSpace ℝ (Fin ny)) :
    rigidMoveInv R a w = fun y ↦ Matrix.toEuclideanLin R.1ᵀ (y - a - w) + a := by
  rfl

@[grind =]
lemma rigidMoveInv_apply {ny : ℕ} (R : Matrix.orthogonalGroup (Fin ny) ℝ)
    (a w y : EuclideanSpace ℝ (Fin ny)) :
    rigidMoveInv R a w y = Matrix.toEuclideanLin R.1ᵀ (y - a - w) + a := by
  rfl

/-- Adjoint identity `⟪R u, v⟫ = ⟪u, Rᵀ v⟫` on `EuclideanSpace ℝ (Fin ny)`. -/
theorem inner_toEuclideanLin_left_eq_transpose {ny : ℕ} (M : Matrix (Fin ny) (Fin ny) ℝ)
    (u v : EuclideanSpace ℝ (Fin ny)) :
    inner ℝ (Matrix.toEuclideanLin M u) v = inner ℝ u (Matrix.toEuclideanLin Mᵀ v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  change v.ofLp ⬝ᵥ (M *ᵥ u.ofLp) = (Mᵀ *ᵥ v.ofLp) ⬝ᵥ u.ofLp
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

/-- Orthogonal matrices preserve Euclidean inner products on `EuclideanSpace ℝ (Fin ny)`. -/
theorem inner_toEuclideanLin_orthogonal {ny : ℕ} (R : Matrix.orthogonalGroup (Fin ny) ℝ)
    (u v : EuclideanSpace ℝ (Fin ny)) :
    inner ℝ (Matrix.toEuclideanLin R.1 u) (Matrix.toEuclideanLin R.1 v) = inner ℝ u v := by
  have horth : R.1ᵀ * R.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp R.2
  rw [inner_toEuclideanLin_left_eq_transpose]
  congr 1
  ext i
  change (R.1ᵀ *ᵥ (R.1 *ᵥ v.ofLp)) i = v i
  rw [Matrix.mulVec_mulVec, horth, Matrix.one_mulVec]

/-- Norm preservation `‖R v‖ = ‖v‖` for `R ∈ Matrix.orthogonalGroup (Fin ny) ℝ`. -/
@[simp]
theorem norm_toEuclideanLin_orthogonal {ny : ℕ} (R : Matrix.orthogonalGroup (Fin ny) ℝ)
    (v : EuclideanSpace ℝ (Fin ny)) :
    ‖Matrix.toEuclideanLin R.1 v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_toEuclideanLin_orthogonal]

@[simp]
theorem toEuclideanLin_transpose_mul_self_orthogonal {ny : ℕ}
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (v : EuclideanSpace ℝ (Fin ny)) :
    Matrix.toEuclideanLin R.1ᵀ (Matrix.toEuclideanLin R.1 v) = v := by
  have horth : R.1ᵀ * R.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp R.2
  ext i
  change (R.1ᵀ *ᵥ (R.1 *ᵥ v.ofLp)) i = v i
  rw [Matrix.mulVec_mulVec, horth, Matrix.one_mulVec]

@[simp]
theorem toEuclideanLin_self_mul_transpose_orthogonal {ny : ℕ}
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (v : EuclideanSpace ℝ (Fin ny)) :
    Matrix.toEuclideanLin R.1 (Matrix.toEuclideanLin R.1ᵀ v) = v := by
  have horth : R.1 * R.1ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp R.2
  ext i
  change (R.1 *ᵥ (R.1ᵀ *ᵥ v.ofLp)) i = v i
  rw [Matrix.mulVec_mulVec, horth, Matrix.one_mulVec]

@[simp]
lemma rigidMoveInv_rigidMove {ny : ℕ} (R : Matrix.orthogonalGroup (Fin ny) ℝ)
    (a w y : EuclideanSpace ℝ (Fin ny)) :
    rigidMoveInv R a w (rigidMove R a w y) = y := by
  rw [rigidMoveInv_apply, rigidMove_apply]
  have hsub : Matrix.toEuclideanLin R.1 (y - a) + a + w - a - w =
      Matrix.toEuclideanLin R.1 (y - a) := by abel
  rw [hsub, toEuclideanLin_transpose_mul_self_orthogonal, sub_add_cancel]

@[simp]
lemma rigidMove_rigidMoveInv {ny : ℕ} (R : Matrix.orthogonalGroup (Fin ny) ℝ)
    (a w y : EuclideanSpace ℝ (Fin ny)) :
    rigidMove R a w (rigidMoveInv R a w y) = y := by
  rw [rigidMove_apply, rigidMoveInv_apply, add_sub_cancel_right,
    toEuclideanLin_self_mul_transpose_orthogonal]
  abel

/-- Every rigid motion `rigidMove R a w` is an Euclidean isometry. -/
theorem isometry_rigidMove {ny : ℕ} (R : Matrix.orthogonalGroup (Fin ny) ℝ)
    (a w : EuclideanSpace ℝ (Fin ny)) :
    Isometry (rigidMove R a w) := by
  refine Isometry.of_dist_eq fun y₁ y₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, rigidMove_apply, rigidMove_apply]
  have hsub : (Matrix.toEuclideanLin R.1 (y₁ - a) + a + w) -
      (Matrix.toEuclideanLin R.1 (y₂ - a) + a + w) =
      Matrix.toEuclideanLin R.1 (y₁ - y₂) := by
    have h1 : (Matrix.toEuclideanLin R.1 (y₁ - a) + a + w) -
        (Matrix.toEuclideanLin R.1 (y₂ - a) + a + w) =
        Matrix.toEuclideanLin R.1 (y₁ - a) - Matrix.toEuclideanLin R.1 (y₂ - a) := by abel
    rw [h1, ← map_sub]
    congr 1
    abel
  rw [hsub, norm_toEuclideanLin_orthogonal]

/-- Polytopic obstacle in output space `EuclideanSpace ℝ (Fin ny)` defined by `m` half-spaces
`{y | ∀ i, ⟪c_i, y⟫ ≤ d_i}` centered at `a` (Eq. (6), `root.tex:211, 217`). -/
@[ext]
structure PolytopicObstacle (m ny : ℕ) where
  /-- Obstacle rotation center `a_l ∈ ℝ^{ny}`. -/
  center : EuclideanSpace ℝ (Fin ny)
  /-- Half-space outward normal vectors `c_{i, l} ∈ ℝ^{ny}`. -/
  normal : Fin m → EuclideanSpace ℝ (Fin ny)
  /-- Half-space scalar thresholds `d_{i, l} ∈ ℝ`. -/
  offset : Fin m → ℝ

/-- Rotated unit outward normal `R (c_{i,l} / ‖c_{i,l}‖)` of face `i` under orthogonal rotation
`R ∈ O(ny)`. -/
noncomputable def PolytopicObstacle.rotatedUnitNormal {m ny : ℕ} (O : PolytopicObstacle m ny)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (i : Fin m) : EuclideanSpace ℝ (Fin ny) :=
  ‖O.normal i‖⁻¹ • Matrix.toEuclideanLin R.1 (O.normal i)

/-- Definitional unfolding of `PolytopicObstacle.rotatedUnitNormal`. -/
theorem PolytopicObstacle.rotatedUnitNormal_def {m ny : ℕ} (O : PolytopicObstacle m ny)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) :
    O.rotatedUnitNormal R =
      fun i ↦ ‖O.normal i‖⁻¹ • Matrix.toEuclideanLin R.1 (O.normal i) := by
  rfl

@[simp, grind =]
lemma PolytopicObstacle.rotatedUnitNormal_apply {m ny : ℕ} (O : PolytopicObstacle m ny)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (i : Fin m) :
    O.rotatedUnitNormal R i = ‖O.normal i‖⁻¹ • Matrix.toEuclideanLin R.1 (O.normal i) := by
  rfl

/-- Unit Euclidean norm of `O.rotatedUnitNormal R i` when `O.normal i ≠ 0`. -/
theorem PolytopicObstacle.norm_rotatedUnitNormal {m ny : ℕ} (O : PolytopicObstacle m ny)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) {i : Fin m} (hc : O.normal i ≠ 0) :
    ‖O.rotatedUnitNormal R i‖ = 1 := by
  have hnorm : 0 < ‖O.normal i‖ := norm_pos_iff.mpr hc
  rw [rotatedUnitNormal_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
    norm_toEuclideanLin_orthogonal, inv_mul_cancel₀ hnorm.ne']

/-- Reference polytopic obstacle set `\mathcal{O}_l = {y | ∀ i, ⟪c_{i,l}, y⟫ ≤ d_{i,l}}`
(Eq. (6)). -/
def PolytopicObstacle.obstacleSet {m ny : ℕ} (O : PolytopicObstacle m ny) :
    Set (EuclideanSpace ℝ (Fin ny)) :=
  {y | ∀ i : Fin m, inner ℝ (O.normal i) y ≤ O.offset i}

/-- Definitional unfolding of `PolytopicObstacle.obstacleSet`. -/
theorem PolytopicObstacle.obstacleSet_def {m ny : ℕ} (O : PolytopicObstacle m ny) :
    O.obstacleSet = {y | ∀ i : Fin m, inner ℝ (O.normal i) y ≤ O.offset i} := by
  rfl

@[simp, grind =]
lemma PolytopicObstacle.mem_obstacleSet_iff {m ny : ℕ} {O : PolytopicObstacle m ny}
    {y : EuclideanSpace ℝ (Fin ny)} :
    y ∈ O.obstacleSet ↔ ∀ i : Fin m, inner ℝ (O.normal i) y ≤ O.offset i := by
  rfl

/-- Rotated and translated obstacle `\mathcal{O}_l(t+k)` (Eq. (7), `root.tex:220-221`). -/
noncomputable def PolytopicObstacle.movedObstacle {m ny : ℕ} (O : PolytopicObstacle m ny)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (w : EuclideanSpace ℝ (Fin ny)) :
    Set (EuclideanSpace ℝ (Fin ny)) :=
  rigidMove R O.center w '' O.obstacleSet

/-- Definitional unfolding of `PolytopicObstacle.movedObstacle`. -/
theorem PolytopicObstacle.movedObstacle_def {m ny : ℕ} (O : PolytopicObstacle m ny)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (w : EuclideanSpace ℝ (Fin ny)) :
    O.movedObstacle R w = rigidMove R O.center w '' O.obstacleSet := by
  rfl

/-- Equivalence between the forward-image and inverse-map half-space descriptions of `\mathcal{O}_l`
in Eq. (7) (`root.tex:221-223`). -/
@[simp, grind =]
theorem PolytopicObstacle.mem_movedObstacle_iff {m ny : ℕ} (O : PolytopicObstacle m ny)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (w y : EuclideanSpace ℝ (Fin ny)) :
    y ∈ O.movedObstacle R w ↔
      ∀ i : Fin m, inner ℝ (O.normal i) (rigidMoveInv R O.center w y) ≤ O.offset i := by
  rw [movedObstacle_def, Set.mem_image]
  exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ by simpa using hz,
    fun hy ↦ ⟨rigidMoveInv R O.center w y, hy, rigidMove_rigidMoveInv R O.center w y⟩⟩

/-- Strict complement safe set `\mathbb{R}^{ny} \setminus \mathcal{O}_l` (Eq. (8),
`root.tex:234`). -/
def PolytopicObstacle.openSafeSet {m ny : ℕ} (O : PolytopicObstacle m ny) :
    Set (EuclideanSpace ℝ (Fin ny)) :=
  O.obstacleSetᶜ

/-- Definitional unfolding of `PolytopicObstacle.openSafeSet`. -/
theorem PolytopicObstacle.openSafeSet_def {m ny : ℕ} (O : PolytopicObstacle m ny) :
    O.openSafeSet = O.obstacleSetᶜ := by
  rfl

/-- Closed disjunctive safe set `{y | ∃ i, ⟪c_{i,l}, y⟫ ≥ d_{i,l}}` (Eq. (8), `root.tex:235`). -/
def PolytopicObstacle.safeSet {m ny : ℕ} (O : PolytopicObstacle m ny) :
    Set (EuclideanSpace ℝ (Fin ny)) :=
  {y | ∃ i : Fin m, O.offset i ≤ inner ℝ (O.normal i) y}

/-- Definitional unfolding of `PolytopicObstacle.safeSet`. -/
theorem PolytopicObstacle.safeSet_def {m ny : ℕ} (O : PolytopicObstacle m ny) :
    O.safeSet = {y | ∃ i : Fin m, O.offset i ≤ inner ℝ (O.normal i) y} := by
  rfl

@[simp, grind =]
lemma PolytopicObstacle.mem_safeSet_iff {m ny : ℕ} {O : PolytopicObstacle m ny}
    {y : EuclideanSpace ℝ (Fin ny)} :
    y ∈ O.safeSet ↔ ∃ i : Fin m, O.offset i ≤ inner ℝ (O.normal i) y := by
  rfl

/-- Moved closed safe set `\mathcal{S}_l^j(t+k)` (`root.tex:589`). -/
noncomputable def PolytopicObstacle.movedSafeSet {m ny : ℕ} (O : PolytopicObstacle m ny)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (w : EuclideanSpace ℝ (Fin ny)) :
    Set (EuclideanSpace ℝ (Fin ny)) :=
  rigidMove R O.center w '' O.safeSet

/-- Definitional unfolding of `PolytopicObstacle.movedSafeSet`. -/
theorem PolytopicObstacle.movedSafeSet_def {m ny : ℕ} (O : PolytopicObstacle m ny)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (w : EuclideanSpace ℝ (Fin ny)) :
    O.movedSafeSet R w = rigidMove R O.center w '' O.safeSet := by
  rfl

@[simp, grind =]
theorem PolytopicObstacle.mem_movedSafeSet_iff {m ny : ℕ} (O : PolytopicObstacle m ny)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (w y : EuclideanSpace ℝ (Fin ny)) :
    y ∈ O.movedSafeSet R w ↔
      ∃ i : Fin m, O.offset i ≤ inner ℝ (O.normal i) (rigidMoveInv R O.center w y) := by
  rw [movedSafeSet_def, Set.mem_image]
  exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ by simpa using hz,
    fun hy ↦ ⟨rigidMoveInv R O.center w y, hy, rigidMove_rigidMoveInv R O.center w y⟩⟩

/-- Euclidean distance `\zeta(\mathcal{S}) = \mathrm{dist}(y, \mathcal{S})` (Eq. (9),
`root.tex:241`). -/
noncomputable def safeSetDist {ny : ℕ} (y : EuclideanSpace ℝ (Fin ny))
    (S : Set (EuclideanSpace ℝ (Fin ny))) : ℝ :=
  Metric.infDist y S

/-- Definitional unfolding of `safeSetDist`. -/
theorem safeSetDist_def {ny : ℕ} (y : EuclideanSpace ℝ (Fin ny))
    (S : Set (EuclideanSpace ℝ (Fin ny))) :
    safeSetDist y S = Metric.infDist y S := by
  rfl

@[simp, grind =]
lemma safeSetDist_apply {ny : ℕ} (y : EuclideanSpace ℝ (Fin ny))
    (S : Set (EuclideanSpace ℝ (Fin ny))) :
    safeSetDist y S = Metric.infDist y S := by
  rfl

/-- Isometric invariance of `safeSetDist` under `rigidMove R a w`. -/
theorem safeSetDist_rigidMove_image {ny : ℕ} (R : Matrix.orthogonalGroup (Fin ny) ℝ)
    (a w y : EuclideanSpace ℝ (Fin ny)) (S : Set (EuclideanSpace ℝ (Fin ny))) :
    safeSetDist y (rigidMove R a w '' S) = safeSetDist (rigidMoveInv R a w y) S := by
  have hy : y = rigidMove R a w (rigidMoveInv R a w y) := (rigidMove_rigidMoveInv R a w y).symm
  conv_lhs => rw [hy]
  simp only [safeSetDist_apply, Metric.infDist, Metric.infEDist_image (isometry_rigidMove R a w)]

/-- When every face normal `c_{i,l}` is nonzero, `closure O.openSafeSet = O.safeSet`, so the
Euclidean distance to `\mathbb{R}^{ny} \setminus \mathcal{O}_l` equals the distance to `O.safeSet`
(Eq. (8)). -/
theorem PolytopicObstacle.closure_openSafeSet_eq_safeSet {m ny : ℕ} (O : PolytopicObstacle m ny)
    (hc : ∀ i : Fin m, O.normal i ≠ 0) :
    closure O.openSafeSet = O.safeSet := by
  have hopen_eq : O.openSafeSet = ⋃ i : Fin m, {y | O.offset i < inner ℝ (O.normal i) y} := by
    ext y; simp [openSafeSet_def, obstacleSet_def]
  have hclosed_eq : O.safeSet = ⋃ i : Fin m, {y | O.offset i ≤ inner ℝ (O.normal i) y} := by
    ext y; simp [safeSet_def]
  rw [hopen_eq, hclosed_eq, closure_iUnion_of_finite]
  refine iUnion_congr fun i ↦ subset_antisymm ?_ ?_
  · exact IsClosed.closure_subset_iff (isClosed_le continuous_const
      (continuous_const.inner continuous_id)) |>.mpr fun y hy ↦ le_of_lt hy
  · intro y hy
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hnorm : 0 < ‖O.normal i‖ := norm_pos_iff.mpr (hc i)
    let t : ℝ := ε / (2 * ‖O.normal i‖)
    have ht : 0 < t := div_pos hε (by positivity)
    refine ⟨y + t • O.normal i, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hpos : 0 < t * ‖O.normal i‖ ^ 2 := by positivity
      linarith [Set.mem_ofPred_eq.mp hy]
    · rw [dist_eq_norm, show y - (y + t • O.normal i) = -(t • O.normal i) by abel, norm_neg,
        norm_smul, Real.norm_of_nonneg ht.le]
      have hmul : t * ‖O.normal i‖ = ε / 2 := by
        dsimp [t]; field_simp [hnorm.ne']
      linarith

/-- Equality of Euclidean distance to the open complement `(O.movedObstacle R w)ᶜ` and the closed
safe set `O.movedSafeSet R w`. -/
theorem PolytopicObstacle.safeSetDist_movedObstacle_compl_eq {m ny : ℕ}
    (O : PolytopicObstacle m ny) (hc : ∀ i : Fin m, O.normal i ≠ 0)
    (R : Matrix.orthogonalGroup (Fin ny) ℝ) (w y : EuclideanSpace ℝ (Fin ny)) :
    safeSetDist y (O.movedObstacle R w)ᶜ = safeSetDist y (O.movedSafeSet R w) := by
  have hcompl : (O.movedObstacle R w)ᶜ = rigidMove R O.center w '' O.openSafeSet := by
    ext z
    rw [Set.mem_compl_iff, mem_movedObstacle_iff, Set.mem_image]
    simp only [openSafeSet_def, Set.mem_compl_iff, mem_obstacleSet_iff, not_forall, not_le]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨rigidMoveInv R O.center w z, ⟨i, hi⟩,
      rigidMove_rigidMoveInv R O.center w z⟩,
      fun ⟨x, ⟨i, hi⟩, hxz⟩ ↦ ⟨i, hxz ▸ by simpa using hi⟩⟩
  rw [hcompl, movedSafeSet_def, safeSetDist_rigidMove_image, safeSetDist_rigidMove_image,
    safeSetDist_apply, safeSetDist_apply, ← Metric.infDist_closure,
    O.closure_openSafeSet_eq_safeSet hc]

/-! ### Assumption 1 and Problem 1 (Eq. (11)) -/

/-- Joint discrete probability distribution over `J` obstacle rotation-translation scenarios
`(R_l^j, w_l^j)` with PMF `p_l` (Assumption 1, `root.tex:226-228`). -/
structure ObstacleScenarioDist (J : Type*) [Fintype J] (ny : ℕ) where
  /-- Scenario orthogonal rotation `R_l^j ∈ O(ny)`. -/
  rot : J → Matrix.orthogonalGroup (Fin ny) ℝ
  /-- Scenario translation `w_l^j ∈ ℝ^{ny}`. -/
  trans : J → EuclideanSpace ℝ (Fin ny)
  /-- Scenario probability mass function `p_l : J → ℝ`. -/
  pmf : J → ℝ
  /-- Validity of `pmf` as a discrete probability distribution on `J`. -/
  isProbDist_pmf : IsProbDist pmf

/-- Problem 1 (Eq. (11), `root.tex:307-336`): receding-horizon EVaR-constrained motion
planning setup over horizon `K`. -/
structure MPCProblem1 (nx nu ny : ℕ) (L J : Type*) [Fintype L] [Fintype J] (m : L → ℕ) where
  /-- Discrete-time LTI system `(A, B, C, D)`. -/
  sys : LinearOutputSystem nx nu ny
  /-- Reference polytopic obstacles `\mathcal{O}_l` for `l ∈ L`. -/
  obstacle : ∀ l : L, PolytopicObstacle (m l) ny
  /-- Time-indexed rotation-translation distributions `(R_l^j(t), w_l^j(t), p_l)` for `l ∈ L`. -/
  scen : L → ℕ → ObstacleScenarioDist J ny
  /-- Admissible state set `\mathcal{X} ⊆ ℝ^{nx}`. -/
  stateSet : Set (Fin nx → ℝ)
  /-- Admissible control set `\mathcal{U} ⊆ ℝ^{nu}`. -/
  controlSet : Set (Fin nu → ℝ)
  /-- Terminal goal set `\mathcal{X}_F ⊆ ℝ^{nx}`. -/
  terminalSet : Set (Fin nx → ℝ)
  /-- Stage cost `r : ℝ^{nx} × ℝ^{nu} → ℝ`. -/
  stageCost : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ
  /-- Prediction horizon `K ∈ ℕ`. -/
  horizon : ℕ
  /-- EVaR confidence parameter `\alpha ∈ (0, 1)`. -/
  alpha : ℝ
  /-- Per-obstacle EVaR risk tolerance `\epsilon_l`. -/
  eps : L → ℝ

/-- Scenario safe-set distance random variable `j ↦ \zeta(\mathcal{S}_l^j(τ))` at output `y` and
absolute time `τ`. -/
noncomputable def MPCProblem1.scenarioSafeDist {nx nu ny : ℕ} {L J : Type*} [Fintype L]
    [Fintype J] {m : L → ℕ} (prob : MPCProblem1 nx nu ny L J m) (l : L) (τ : ℕ)
    (y : EuclideanSpace ℝ (Fin ny)) (j : J) : ℝ :=
  safeSetDist y ((prob.obstacle l).movedSafeSet ((prob.scen l τ).rot j) ((prob.scen l τ).trans j))

/-- Definitional unfolding of `MPCProblem1.scenarioSafeDist`. -/
theorem MPCProblem1.scenarioSafeDist_def {nx nu ny : ℕ} {L J : Type*} [Fintype L] [Fintype J]
    {m : L → ℕ} (prob : MPCProblem1 nx nu ny L J m) (l : L) (τ : ℕ)
    (y : EuclideanSpace ℝ (Fin ny)) :
    prob.scenarioSafeDist l τ y = fun j ↦
      safeSetDist y
        ((prob.obstacle l).movedSafeSet ((prob.scen l τ).rot j) ((prob.scen l τ).trans j)) := by
  rfl

@[simp, grind =]
lemma MPCProblem1.scenarioSafeDist_apply {nx nu ny : ℕ} {L J : Type*} [Fintype L] [Fintype J]
    {m : L → ℕ} (prob : MPCProblem1 nx nu ny L J m) (l : L) (τ : ℕ)
    (y : EuclideanSpace ℝ (Fin ny)) (j : J) :
    prob.scenarioSafeDist l τ y j = safeSetDist y
      ((prob.obstacle l).movedSafeSet ((prob.scen l τ).rot j) ((prob.scen l τ).trans j)) := by
  rfl

/-- Feasibility predicate for Problem 1 (Eq. (11), `root.tex:314-332`) at time `t` from
initial state `x_t`. -/
def MPCProblem1.Feasible {nx nu ny : ℕ} {L J : Type*} [Fintype L] [Fintype J] {m : L → ℕ}
    (prob : MPCProblem1 nx nu ny L J m) (t : ℕ) (x_t : Fin nx → ℝ)
    (u : ℕ → Fin nu → ℝ) : Prop :=
  (∀ k < prob.horizon,
    prob.sys.stateTraj x_t u k ∈ prob.stateSet ∧
    u k ∈ prob.controlSet ∧
    ∀ l : L, finEVaR (prob.scen l (t + k)).pmf prob.alpha
      (prob.scenarioSafeDist l (t + k) (prob.sys.outputTraj x_t u k)) ≤ prob.eps l) ∧
  prob.sys.stateTraj x_t u prob.horizon ∈ prob.terminalSet

/-- Definitional unfolding of `MPCProblem1.Feasible`. -/
theorem MPCProblem1.feasible_def {nx nu ny : ℕ} {L J : Type*} [Fintype L] [Fintype J] {m : L → ℕ}
    (prob : MPCProblem1 nx nu ny L J m) (t : ℕ) (x_t : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    prob.Feasible t x_t u =
      ((∀ k < prob.horizon,
        prob.sys.stateTraj x_t u k ∈ prob.stateSet ∧
        u k ∈ prob.controlSet ∧
        ∀ l : L, finEVaR (prob.scen l (t + k)).pmf prob.alpha
          (prob.scenarioSafeDist l (t + k) (prob.sys.outputTraj x_t u k)) ≤ prob.eps l) ∧
      prob.sys.stateTraj x_t u prob.horizon ∈ prob.terminalSet) := by
  rfl

@[simp, grind =]
lemma MPCProblem1.feasible_iff {nx nu ny : ℕ} {L J : Type*} [Fintype L] [Fintype J] {m : L → ℕ}
    (prob : MPCProblem1 nx nu ny L J m) (t : ℕ) (x_t : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    prob.Feasible t x_t u ↔
      (∀ k < prob.horizon,
        prob.sys.stateTraj x_t u k ∈ prob.stateSet ∧
        u k ∈ prob.controlSet ∧
        ∀ l : L, finEVaR (prob.scen l (t + k)).pmf prob.alpha
          (prob.scenarioSafeDist l (t + k) (prob.sys.outputTraj x_t u k)) ≤ prob.eps l) ∧
      prob.sys.stateTraj x_t u prob.horizon ∈ prob.terminalSet := by
  rfl

/-- Horizon objective `J(x(t), u) = ∑_{k=0}^{K-1} r(x_k, u_k)` of Problem 1 (Eq. (11a)). -/
def MPCProblem1.cost {nx nu ny : ℕ} {L J : Type*} [Fintype L] [Fintype J] {m : L → ℕ}
    (prob : MPCProblem1 nx nu ny L J m) (x_t : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) : ℝ :=
  ∑ k ∈ Finset.range prob.horizon, prob.stageCost (prob.sys.stateTraj x_t u k) (u k)

/-- Definitional unfolding of `MPCProblem1.cost`. -/
theorem MPCProblem1.cost_def {nx nu ny : ℕ} {L J : Type*} [Fintype L] [Fintype J] {m : L → ℕ}
    (prob : MPCProblem1 nx nu ny L J m) (x_t : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    prob.cost x_t u =
      ∑ k ∈ Finset.range prob.horizon, prob.stageCost (prob.sys.stateTraj x_t u k) (u k) := by
  rfl

@[simp, grind =]
lemma MPCProblem1.cost_apply {nx nu ny : ℕ} {L J : Type*} [Fintype L] [Fintype J] {m : L → ℕ}
    (prob : MPCProblem1 nx nu ny L J m) (x_t : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    prob.cost x_t u =
      ∑ k ∈ Finset.range prob.horizon, prob.stageCost (prob.sys.stateTraj x_t u k) (u k) := by
  rfl

end Papers.arxiv_2011_11211
