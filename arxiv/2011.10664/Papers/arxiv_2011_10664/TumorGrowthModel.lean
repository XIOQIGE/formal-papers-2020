module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander N. Pchelintsev, "An Accurate Numerical Method and Algorithm for Constructing Solutions
of Chaotic Systems", arXiv:2011.10664 (v1), https://arxiv.org/abs/2011.10664 (DOI:
10.5890/JAND.2020.06.004; Journal of Applied Nonlinear Dynamics 9(2) (2020) 207-221). Original
paper copyright (c) 2020 Alexander N. Pchelintsev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2011_10664.QuadraticPowerSeries

/-!
# 3D Tumor-Growth Chaotic ODE and FGBFI Power-Series Method

This module formalizes Section 2 of Pchelintsev's paper (`arXiv:2011.10664v1`) on the
3-dimensional tumor-growth chaotic system (Mansilla's avascular--vascular--metastasis model) and
the parameter instantiation of the FGBFI power-series method, together with the experimental
parameter regimes of Section 4:

1. The direct 3D tumor-growth vector field `tumorRHS` (Eq. (1)), origin equilibrium, and
   coordinate-hyperplane invariance/non-invariance properties.
2. The vector-quadratic decomposition `tumorODE` with linear matrix `tumorLinMatrix` and quadratic
   matrices `tumorQuad1`, `tumorQuad2`, `tumorQuad3` (Eq. (2)), and exact equivalence
   `tumorODE_rhs_eq_tumorRHS`.
3. The explicit Cauchy-product auxiliary sums `tumorR1`--`tumorR5`, the explicit power-series
   recurrence `tumorRecCoeff` (Eq. (4)), and exact equivalence
   `tumorODE_powerCoeff_eq_tumorRecCoeff`.
4. Exact induced $\ell^1$ matrix norms of `tumorLinMatrix` and `tumorQuad1`--`tumorQuad3`,
   $\mu = 3H$, the explicit step-length parameter $h_2$ and guaranteed step length $\Delta t$
   (Eq. (5)), local power-series convergence, exact ODE satisfaction, Grönwall uniqueness, geometric
   truncation bounds, and flow invariance of the avascular-free plane $\{x \mid x_0 = 0\}$.
5. Experimental parameter benchmarks from Section 4 (`exp1Init`, `exp2Init`).

## Main declarations

- `Papers.«arxiv-2011.10664».tumorRHS`, `Papers.«arxiv-2011.10664».tumorRHS_zero`,
  `Papers.«arxiv-2011.10664».tumorRHS_apply_zero_of_eq_zero`,
  `Papers.«arxiv-2011.10664».tumorRHS_apply_one_ne_zero_of_axis`: direct 3D tumor-growth vector
  field and
  hyperplane invariance/non-invariance properties.
- `Papers.«arxiv-2011.10664».tumorLinMatrix`, `Papers.«arxiv-2011.10664».tumorQuad1`,
  `Papers.«arxiv-2011.10664».tumorQuad2`,
  `Papers.«arxiv-2011.10664».tumorQuad3`, `Papers.«arxiv-2011.10664».tumorODE`,
  `Papers.«arxiv-2011.10664».tumorODE_rhs_eq_tumorRHS`: vector-quadratic representation and exact
  equivalence
  with `tumorRHS`.
- `Papers.«arxiv-2011.10664».tumorR1`, `Papers.«arxiv-2011.10664».tumorR2`,
  `Papers.«arxiv-2011.10664».tumorR3`,
  `Papers.«arxiv-2011.10664».tumorR4`, `Papers.«arxiv-2011.10664».tumorR5`,
  `Papers.«arxiv-2011.10664».tumorRecCoeff`,
  `Papers.«arxiv-2011.10664».tumorODE_powerCoeff_eq_tumorRecCoeff`: explicit Cauchy-product sums and
  recurrence relations matching `QuadraticODE.powerCoeff`.
- `Papers.«arxiv-2011.10664».l1MatrixNorm_tumorLinMatrix`,
  `Papers.«arxiv-2011.10664».l1MatrixNorm_tumorQuad1`,
  `Papers.«arxiv-2011.10664».l1MatrixNorm_tumorQuad2`,
  `Papers.«arxiv-2011.10664».l1MatrixNorm_tumorQuad3`,
  `Papers.«arxiv-2011.10664».tumorODE_mu_eq`, `Papers.«arxiv-2011.10664».tumorODE_h2_eq`,
  `Papers.«arxiv-2011.10664».tumorODE_stepLength_eq`,
  `Papers.«arxiv-2011.10664».tumor_step_params_eq`: exact
  $\ell^1$ norms, $\mu = 3H$, and the FGBFI step-length formula.
- `Papers.«arxiv-2011.10664».tumor_powerSeries_summable_abs`,
  `Papers.«arxiv-2011.10664».tumor_powerSeries_hasDerivAt`,
  `Papers.«arxiv-2011.10664».tumor_powerSeries_unique`,
  `Papers.«arxiv-2011.10664».tumor_powerSeries_unique_of_hasDerivAt`,
  `Papers.«arxiv-2011.10664».tumor_powerSeries_truncation_bound`,
  `Papers.«arxiv-2011.10664».tumor_powerSeries_zero_of_init_zero`,
  `Papers.«arxiv-2011.10664».tumor_solution_zero_of_init_zero`: Section 2 local convergence, exact
  solution, Grönwall uniqueness, and flow invariance of $\{x \mid x_0 = 0\}$.
- `Papers.«arxiv-2011.10664».exp1Init`, `Papers.«arxiv-2011.10664».exp2Init`,
  `Papers.«arxiv-2011.10664».tumorODE_exp1_mu`, `Papers.«arxiv-2011.10664».tumorODE_exp2_mu`,
  `Papers.«arxiv-2011.10664».l1MatrixNorm_tumorLinMatrix_exp1`,
  `Papers.«arxiv-2011.10664».l1MatrixNorm_tumorLinMatrix_exp2`,
  `Papers.«arxiv-2011.10664».tumorODE_exp1_h2`, `Papers.«arxiv-2011.10664».tumorODE_exp2_h2`,
  `Papers.«arxiv-2011.10664».one_lt_l1VecNorm_exp1Init`,
  `Papers.«arxiv-2011.10664».one_lt_l1VecNorm_exp2Init`,
  `Papers.«arxiv-2011.10664».tumorRHS_exp1Init_ne_zero`,
  `Papers.«arxiv-2011.10664».tumorRHS_exp2Init_ne_zero`:
  Section 4 experimental initial-value and parameter checks.

## Source correspondence

- `Pchelintsev_article_2020.tex` (`arXiv:2011.10664v1`,
  Sections 2 and 4):
  - Eq. (1) (lines 237--250): `tumorRHS`.
  - Eq. (2) (lines 257--296): `tumorLinMatrix`, `tumorQuad1`--`tumorQuad3`,
    `tumorODE`, `tumorODE_rhs_eq_tumorRHS`.
  - Eqs. (3) & (4) (lines 298--334): `tumorR1`--`tumorR5`,
    `tumorRecCoeff`, `tumorODE_powerCoeff_eq_tumorRecCoeff`.
  - Eq. (5) (lines 349--378): `l1MatrixNorm_tumorLinMatrix`,
    `l1MatrixNorm_tumorQuad1`--`l1MatrixNorm_tumorQuad3`, `tumorODE_mu_eq`, `tumorODE_h2_eq`,
    `tumorODE_stepLength_eq`, `tumor_powerSeries_hasDerivAt`, `tumor_powerSeries_unique`.
  - Section 4, Figs. 3--4 (lines 491--582): `exp1Init`, `exp2Init`
    and benchmark lemmas.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2011_10664

section TumorVectorField

/-- Right-hand side of the 3D tumor-growth ODE system (Eq. (1)):
$\dot{x}_1 = 2Nx_1 - x_1^2 - H x_1 x_3$,
$\dot{x}_2 = (4 - I)x_2 + 0.5x_1^2 - 0.14x_2^2 - 0.5Hx_2 x_3 + 0.001x_3^2$,
$\dot{x}_3 = -Ix_3 + 0.07x_2^2 + 0.5Hx_2 x_3 - 0.002x_3^2$. -/
def tumorRHS (N H I : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * N * x 0 - (x 0) ^ 2 - H * x 0 * x 2,
    (4 - I) * x 1 + 0.5 * (x 0) ^ 2 - 0.14 * (x 1) ^ 2 - 0.5 * H * x 1 * x 2 + 0.001 * (x 2) ^ 2,
    -I * x 2 + 0.07 * (x 1) ^ 2 + 0.5 * H * x 1 * x 2 - 0.002 * (x 2) ^ 2]

/-- Unfolding lemma for `tumorRHS`. -/
theorem tumorRHS_def (N H I : ℝ) (x : Fin 3 → ℝ) :
    tumorRHS N H I x =
      ![2 * N * x 0 - (x 0) ^ 2 - H * x 0 * x 2,
        (4 - I) * x 1 + 0.5 * (x 0) ^ 2 - 0.14 * (x 1) ^ 2 - 0.5 * H * x 1 * x 2 +
          0.001 * (x 2) ^ 2,
        -I * x 2 + 0.07 * (x 1) ^ 2 + 0.5 * H * x 1 * x 2 - 0.002 * (x 2) ^ 2] :=
  rfl

@[simp, grind =]
theorem tumorRHS_apply_zero (N H I : ℝ) (x : Fin 3 → ℝ) :
    tumorRHS N H I x 0 = 2 * N * x 0 - (x 0) ^ 2 - H * x 0 * x 2 :=
  rfl

@[simp, grind =]
theorem tumorRHS_apply_one (N H I : ℝ) (x : Fin 3 → ℝ) :
    tumorRHS N H I x 1 =
      (4 - I) * x 1 + 0.5 * (x 0) ^ 2 - 0.14 * (x 1) ^ 2 - 0.5 * H * x 1 * x 2 +
        0.001 * (x 2) ^ 2 :=
  rfl

@[simp, grind =]
theorem tumorRHS_apply_two (N H I : ℝ) (x : Fin 3 → ℝ) :
    tumorRHS N H I x 2 =
      -I * x 2 + 0.07 * (x 1) ^ 2 + 0.5 * H * x 1 * x 2 - 0.002 * (x 2) ^ 2 :=
  rfl

/-- The origin `0` is an equilibrium of `tumorRHS N H I` for all parameters `N H I`. -/
@[simp]
theorem tumorRHS_zero (N H I : ℝ) : tumorRHS N H I 0 = 0 := by
  ext p
  fin_cases p <;> simp

/-- Tangency of the avascular-free hyperplane `{x | x 0 = 0}` to `tumorRHS`. -/
theorem tumorRHS_apply_zero_of_eq_zero {N H I : ℝ} {x : Fin 3 → ℝ} (hx0 : x 0 = 0) :
    tumorRHS N H I x 0 = 0 := by
  simp [hx0]

/-- Explicit restriction of `tumorRHS` to the avascular axis `{x | x 1 = 0 ∧ x 2 = 0}`. -/
theorem tumorRHS_of_one_two_eq_zero {N H I : ℝ} {x : Fin 3 → ℝ} (hx1 : x 1 = 0)
    (hx2 : x 2 = 0) :
    tumorRHS N H I x = ![2 * N * x 0 - (x 0) ^ 2, 0.5 * (x 0) ^ 2, 0] := by
  ext p
  fin_cases p <;> simp [hx1, hx2]

/-- On the avascular axis `{x | x 1 = 0 ∧ x 2 = 0}` away from the origin (`x 0 ≠ 0`), the
second coordinate of `tumorRHS` is `0.5 * (x 0) ^ 2 ≠ 0`, so this axis is not flow-invariant. -/
theorem tumorRHS_apply_one_ne_zero_of_axis {N H I : ℝ} {x : Fin 3 → ℝ} (hx0 : x 0 ≠ 0)
    (hx1 : x 1 = 0) (hx2 : x 2 = 0) :
    tumorRHS N H I x 1 ≠ 0 := by
  simp only [tumorRHS_apply_one, hx1, hx2, mul_zero, sub_zero, add_zero, ne_eq, zero_pow
    (by norm_num : 2 ≠ 0)]
  positivity

/-- On `{x | x 0 = 0 ∧ x 1 = 0}`, the second coordinate of `tumorRHS` equals `0.001 * (x 2) ^ 2`,
so the metastasis axis is not flow-invariant when `x 2 ≠ 0`. -/
theorem tumorRHS_apply_one_of_zero_one_eq_zero {N H I : ℝ} {x : Fin 3 → ℝ} (hx0 : x 0 = 0)
    (hx1 : x 1 = 0) :
    tumorRHS N H I x 1 = 0.001 * (x 2) ^ 2 := by
  simp [hx0, hx1]

/-- On `{x | x 2 = 0}`, the third coordinate of `tumorRHS` equals `0.07 * (x 1) ^ 2`, so the
metastasis-free plane is not flow-invariant when `x 1 ≠ 0`. -/
theorem tumorRHS_apply_two_of_two_eq_zero {N H I : ℝ} {x : Fin 3 → ℝ} (hx2 : x 2 = 0) :
    tumorRHS N H I x 2 = 0.07 * (x 1) ^ 2 := by
  simp [hx2]

end TumorVectorField

section QuadraticForm

/-- Linear coefficient matrix $A = \mathrm{diag}(2N, 4 - I, -I)$ in Eq. (2). -/
def tumorLinMatrix (N I : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![2 * N, 4 - I, -I]

/-- Unfolding lemma for `tumorLinMatrix`. -/
theorem tumorLinMatrix_def (N I : ℝ) :
    tumorLinMatrix N I = Matrix.diagonal ![2 * N, 4 - I, -I] :=
  rfl

@[simp, grind =]
theorem tumorLinMatrix_zero_zero (N I : ℝ) : tumorLinMatrix N I 0 0 = 2 * N := rfl

@[simp, grind =]
theorem tumorLinMatrix_one_one (N I : ℝ) : tumorLinMatrix N I 1 1 = 4 - I := rfl

@[simp, grind =]
theorem tumorLinMatrix_two_two (N I : ℝ) : tumorLinMatrix N I 2 2 = -I := rfl

@[simp]
theorem tumorLinMatrix_apply_ne {N I : ℝ} {i j : Fin 3} (hij : i ≠ j) :
    tumorLinMatrix N I i j = 0 :=
  Matrix.diagonal_apply_ne _ hij

private lemma tumorLinMatrix_mulVec_zero (N I : ℝ) (x : Fin 3 → ℝ) :
    ((tumorLinMatrix N I).mulVec x) 0 = 2 * N * x 0 := by
  rw [tumorLinMatrix_def, Matrix.mulVec_diagonal]; rfl

private lemma tumorLinMatrix_mulVec_one (N I : ℝ) (x : Fin 3 → ℝ) :
    ((tumorLinMatrix N I).mulVec x) 1 = (4 - I) * x 1 := by
  rw [tumorLinMatrix_def, Matrix.mulVec_diagonal]; rfl

private lemma tumorLinMatrix_mulVec_two (N I : ℝ) (x : Fin 3 → ℝ) :
    ((tumorLinMatrix N I).mulVec x) 2 = -I * x 2 := by
  rw [tumorLinMatrix_def, Matrix.mulVec_diagonal]; rfl

private lemma forall_fin3 (P : Fin 3 → Prop) :
    (∀ p : Fin 3, P p) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ p ↦ by
    fin_cases p
    · exact h0
    · exact h1
    · exact h2⟩

/-- Quadratic form matrix $Q_1$ for the first coordinate in Eq. (2). -/
def tumorQuad1 (H : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1
    | 0, 2 => -H
    | _, _ => 0

/-- Unfolding lemma for `tumorQuad1`. -/
theorem tumorQuad1_def (H : ℝ) :
    tumorQuad1 H = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -1
      | 0, 2 => -H
      | _, _ => 0 :=
  rfl

@[simp, grind =]
theorem tumorQuad1_zero_zero (H : ℝ) : tumorQuad1 H 0 0 = -1 := rfl

@[simp, grind =]
theorem tumorQuad1_zero_two (H : ℝ) : tumorQuad1 H 0 2 = -H := rfl

/-- Entrywise evaluation of `tumorQuad1 H`. -/
theorem tumorQuad1_apply (H : ℝ) (i j : Fin 3) :
    tumorQuad1 H i j = match i, j with
      | 0, 0 => -1
      | 0, 2 => -H
      | _, _ => 0 :=
  rfl

/-- Quadratic form matrix $Q_2$ for the second coordinate in Eq. (2). -/
def tumorQuad2 (H : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0.5
    | 1, 1 => -0.14
    | 1, 2 => -0.5 * H
    | 2, 2 => 0.001
    | _, _ => 0

/-- Unfolding lemma for `tumorQuad2`. -/
theorem tumorQuad2_def (H : ℝ) :
    tumorQuad2 H = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0.5
      | 1, 1 => -0.14
      | 1, 2 => -0.5 * H
      | 2, 2 => 0.001
      | _, _ => 0 :=
  rfl

@[simp, grind =]
theorem tumorQuad2_zero_zero (H : ℝ) : tumorQuad2 H 0 0 = 0.5 := rfl

@[simp, grind =]
theorem tumorQuad2_one_one (H : ℝ) : tumorQuad2 H 1 1 = -0.14 := rfl

@[simp, grind =]
theorem tumorQuad2_one_two (H : ℝ) : tumorQuad2 H 1 2 = -0.5 * H := rfl

@[simp, grind =]
theorem tumorQuad2_two_two (H : ℝ) : tumorQuad2 H 2 2 = 0.001 := rfl

/-- Entrywise evaluation of `tumorQuad2 H`. -/
theorem tumorQuad2_apply (H : ℝ) (i j : Fin 3) :
    tumorQuad2 H i j = match i, j with
      | 0, 0 => 0.5
      | 1, 1 => -0.14
      | 1, 2 => -0.5 * H
      | 2, 2 => 0.001
      | _, _ => 0 :=
  rfl

/-- Quadratic form matrix $Q_3$ for the third coordinate in Eq. (2). -/
def tumorQuad3 (H : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 1, 1 => 0.07
    | 1, 2 => 0.5 * H
    | 2, 2 => -0.002
    | _, _ => 0

/-- Unfolding lemma for `tumorQuad3`. -/
theorem tumorQuad3_def (H : ℝ) :
    tumorQuad3 H = Matrix.of fun i j ↦ match i, j with
      | 1, 1 => 0.07
      | 1, 2 => 0.5 * H
      | 2, 2 => -0.002
      | _, _ => 0 :=
  rfl

@[simp, grind =]
theorem tumorQuad3_one_one (H : ℝ) : tumorQuad3 H 1 1 = 0.07 := rfl

@[simp, grind =]
theorem tumorQuad3_one_two (H : ℝ) : tumorQuad3 H 1 2 = 0.5 * H := rfl

@[simp, grind =]
theorem tumorQuad3_two_two (H : ℝ) : tumorQuad3 H 2 2 = -0.002 := rfl

/-- Entrywise evaluation of `tumorQuad3 H`. -/
theorem tumorQuad3_apply (H : ℝ) (i j : Fin 3) :
    tumorQuad3 H i j = match i, j with
      | 1, 1 => 0.07
      | 1, 2 => 0.5 * H
      | 2, 2 => -0.002
      | _, _ => 0 :=
  rfl

/-- Explicit bilinear evaluation of $\langle Q_1 u, v \rangle$. -/
theorem dotProduct_tumorQuad1_mulVec (H : ℝ) (u v : Fin 3 → ℝ) :
    dotProduct ((tumorQuad1 H).mulVec u) v = -(u 0 * v 0) - H * (u 2 * v 0) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, tumorQuad1_apply]
  ring

/-- Explicit bilinear evaluation of $\langle Q_2 u, v \rangle$. -/
theorem dotProduct_tumorQuad2_mulVec (H : ℝ) (u v : Fin 3 → ℝ) :
    dotProduct ((tumorQuad2 H).mulVec u) v =
      0.5 * (u 0 * v 0) - 0.14 * (u 1 * v 1) - 0.5 * H * (u 2 * v 1) + 0.001 * (u 2 * v 2) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, tumorQuad2_apply]
  ring

/-- Explicit bilinear evaluation of $\langle Q_3 u, v \rangle$. -/
theorem dotProduct_tumorQuad3_mulVec (H : ℝ) (u v : Fin 3 → ℝ) :
    dotProduct ((tumorQuad3 H).mulVec u) v =
      0.07 * (u 1 * v 1) + 0.5 * H * (u 2 * v 1) - 0.002 * (u 2 * v 2) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, tumorQuad3_apply]
  ring

/-- Canonical `QuadraticODE 3` representation of the 3D tumor-growth system (Eq. (2)). -/
def tumorODE (N H I : ℝ) : QuadraticODE 3 where
  lin := tumorLinMatrix N I
  quad := ![tumorQuad1 H, tumorQuad2 H, tumorQuad3 H]

/-- Unfolding lemma for `tumorODE`. -/
theorem tumorODE_def (N H I : ℝ) :
    tumorODE N H I = ⟨tumorLinMatrix N I, ![tumorQuad1 H, tumorQuad2 H, tumorQuad3 H]⟩ :=
  rfl

@[simp, grind =]
theorem tumorODE_lin (N H I : ℝ) : (tumorODE N H I).lin = tumorLinMatrix N I := rfl

@[simp, grind =]
theorem tumorODE_quad_zero (N H I : ℝ) : (tumorODE N H I).quad 0 = tumorQuad1 H := rfl

@[simp, grind =]
theorem tumorODE_quad_one (N H I : ℝ) : (tumorODE N H I).quad 1 = tumorQuad2 H := rfl

@[simp, grind =]
theorem tumorODE_quad_two (N H I : ℝ) : (tumorODE N H I).quad 2 = tumorQuad3 H := rfl

/-- Exact equivalence between the vector-quadratic ODE right-hand side `(tumorODE N H I).rhs x`
(Eq. (2)) and the direct scalar-coordinate vector field `tumorRHS N H I x` (Eq. (1)). -/
theorem tumorODE_rhs_eq_tumorRHS (N H I : ℝ) (x : Fin 3 → ℝ) :
    (tumorODE N H I).rhs x = tumorRHS N H I x := by
  rw [funext_iff, forall_fin3]
  refine ⟨?_, ?_, ?_⟩
  · rw [QuadraticODE.rhs_apply, QuadraticODE.quadMap_apply, tumorODE_lin, tumorODE_quad_zero,
      tumorLinMatrix_mulVec_zero, dotProduct_tumorQuad1_mulVec, tumorRHS_apply_zero]
    ring
  · rw [QuadraticODE.rhs_apply, QuadraticODE.quadMap_apply, tumorODE_lin, tumorODE_quad_one,
      tumorLinMatrix_mulVec_one, dotProduct_tumorQuad2_mulVec, tumorRHS_apply_one]
    ring
  · rw [QuadraticODE.rhs_apply, QuadraticODE.quadMap_apply, tumorODE_lin, tumorODE_quad_two,
      tumorLinMatrix_mulVec_two, dotProduct_tumorQuad3_mulVec, tumorRHS_apply_two]
    ring

/-- Function-level equality `(tumorODE N H I).rhs = tumorRHS N H I`. -/
theorem tumorODE_rhs_eq_tumorRHS_fun (N H I : ℝ) :
    (tumorODE N H I).rhs = tumorRHS N H I :=
  funext (tumorODE_rhs_eq_tumorRHS N H I)

end QuadraticForm

section RecurrenceRelations

/-- Cauchy-product auxiliary sum $r_{1,i} = \sum_{j=0}^i \alpha_{1,j}\alpha_{1,i-j}$. -/
def tumorR1 (α : ℕ → (Fin 3 → ℝ)) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), α j 0 * α (i - j) 0

/-- Unfolding lemma for `tumorR1`. -/
theorem tumorR1_def (α : ℕ → (Fin 3 → ℝ)) (i : ℕ) :
    tumorR1 α i = ∑ j ∈ Finset.range (i + 1), α j 0 * α (i - j) 0 :=
  rfl

/-- Cauchy-product auxiliary sum $r_{2,i} = \sum_{j=0}^i \alpha_{2,j}\alpha_{2,i-j}$. -/
def tumorR2 (α : ℕ → (Fin 3 → ℝ)) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), α j 1 * α (i - j) 1

/-- Unfolding lemma for `tumorR2`. -/
theorem tumorR2_def (α : ℕ → (Fin 3 → ℝ)) (i : ℕ) :
    tumorR2 α i = ∑ j ∈ Finset.range (i + 1), α j 1 * α (i - j) 1 :=
  rfl

/-- Cauchy-product auxiliary sum $r_{3,i} = \sum_{j=0}^i \alpha_{3,j}\alpha_{3,i-j}$. -/
def tumorR3 (α : ℕ → (Fin 3 → ℝ)) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), α j 2 * α (i - j) 2

/-- Unfolding lemma for `tumorR3`. -/
theorem tumorR3_def (α : ℕ → (Fin 3 → ℝ)) (i : ℕ) :
    tumorR3 α i = ∑ j ∈ Finset.range (i + 1), α j 2 * α (i - j) 2 :=
  rfl

/-- Cauchy-product auxiliary sum $r_{4,i} = \sum_{j=0}^i \alpha_{1,j}\alpha_{3,i-j}$. -/
def tumorR4 (α : ℕ → (Fin 3 → ℝ)) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), α j 0 * α (i - j) 2

/-- Unfolding lemma for `tumorR4`. -/
theorem tumorR4_def (α : ℕ → (Fin 3 → ℝ)) (i : ℕ) :
    tumorR4 α i = ∑ j ∈ Finset.range (i + 1), α j 0 * α (i - j) 2 :=
  rfl

/-- Cauchy-product auxiliary sum $r_{5,i} = \sum_{j=0}^i \alpha_{2,j}\alpha_{3,i-j}$. -/
def tumorR5 (α : ℕ → (Fin 3 → ℝ)) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), α j 1 * α (i - j) 2

/-- Unfolding lemma for `tumorR5`. -/
theorem tumorR5_def (α : ℕ → (Fin 3 → ℝ)) (i : ℕ) :
    tumorR5 α i = ∑ j ∈ Finset.range (i + 1), α j 1 * α (i - j) 2 :=
  rfl

private lemma sum_range_mul_swap (f g : ℕ → ℝ) (i : ℕ) :
    (∑ j ∈ Finset.range (i + 1), f j * g (i - j)) =
      ∑ j ∈ Finset.range (i + 1), g j * f (i - j) := by
  rw [← Finset.sum_range_reflect (fun j ↦ g j * f (i - j)) (i + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : i + 1 - 1 - j = i - j := by omega
  rw [hsub, Nat.sub_sub_self hji, mul_comm]

/-- Reindexing identity $\sum_{j=0}^i \alpha_{3,j} \alpha_{1,i-j} = r_{4,i}$. -/
theorem sum_range_two_zero_eq_tumorR4 (α : ℕ → (Fin 3 → ℝ)) (i : ℕ) :
    (∑ j ∈ Finset.range (i + 1), α j 2 * α (i - j) 0) = tumorR4 α i :=
  sum_range_mul_swap (fun k ↦ α k 2) (fun k ↦ α k 0) i

/-- Reindexing identity $\sum_{j=0}^i \alpha_{3,j} \alpha_{2,i-j} = r_{5,i}$. -/
theorem sum_range_two_one_eq_tumorR5 (α : ℕ → (Fin 3 → ℝ)) (i : ℕ) :
    (∑ j ∈ Finset.range (i + 1), α j 2 * α (i - j) 1) = tumorR5 α i :=
  sum_range_mul_swap (fun k ↦ α k 2) (fun k ↦ α k 1) i

/-- Explicit recursive power-series coefficient sequence $\alpha_i \in \mathbb{R}^3$ for the
tumor-growth IVP defined directly by Eq. (4). -/
def tumorRecCoeff (N H I : ℝ) (x₀ : Fin 3 → ℝ) : ℕ → (Fin 3 → ℝ)
  | 0 => x₀
  | i + 1 =>
    let r₁ := ∑ j ∈ (Finset.range (i + 1)).attach,
      tumorRecCoeff N H I x₀ j.1 0 * tumorRecCoeff N H I x₀ (i - j.1) 0
    let r₂ := ∑ j ∈ (Finset.range (i + 1)).attach,
      tumorRecCoeff N H I x₀ j.1 1 * tumorRecCoeff N H I x₀ (i - j.1) 1
    let r₃ := ∑ j ∈ (Finset.range (i + 1)).attach,
      tumorRecCoeff N H I x₀ j.1 2 * tumorRecCoeff N H I x₀ (i - j.1) 2
    let r₄ := ∑ j ∈ (Finset.range (i + 1)).attach,
      tumorRecCoeff N H I x₀ j.1 0 * tumorRecCoeff N H I x₀ (i - j.1) 2
    let r₅ := ∑ j ∈ (Finset.range (i + 1)).attach,
      tumorRecCoeff N H I x₀ j.1 1 * tumorRecCoeff N H I x₀ (i - j.1) 2
    ![(2 * N * tumorRecCoeff N H I x₀ i 0 - r₁ - H * r₄) / ((i : ℝ) + 1),
      ((4 - I) * tumorRecCoeff N H I x₀ i 1 + 0.5 * r₁ - 0.14 * r₂ - 0.5 * H * r₅ +
        0.001 * r₃) / ((i : ℝ) + 1),
      (-I * tumorRecCoeff N H I x₀ i 2 + 0.07 * r₂ + 0.5 * H * r₅ - 0.002 * r₃) /
        ((i : ℝ) + 1)]
termination_by n => n
decreasing_by
  all_goals
    first
    | exact Nat.lt_succ_self i
    | (have hj := Finset.mem_range.mp j.2; omega)

@[simp, grind =]
theorem tumorRecCoeff_zero (N H I : ℝ) (x₀ : Fin 3 → ℝ) :
    tumorRecCoeff N H I x₀ 0 = x₀ := by
  simp [tumorRecCoeff]

/-- Step recurrence for `tumorRecCoeff` at index `i + 1` in terms of `tumorR1`--`tumorR5`
(Eq. (4)). -/
theorem tumorRecCoeff_succ (N H I : ℝ) (x₀ : Fin 3 → ℝ) (i : ℕ) :
    tumorRecCoeff N H I x₀ (i + 1) =
      let α := tumorRecCoeff N H I x₀
      let r₁ := tumorR1 α i
      let r₂ := tumorR2 α i
      let r₃ := tumorR3 α i
      let r₄ := tumorR4 α i
      let r₅ := tumorR5 α i
      ![(2 * N * α i 0 - r₁ - H * r₄) / ((i : ℝ) + 1),
        ((4 - I) * α i 1 + 0.5 * r₁ - 0.14 * r₂ - 0.5 * H * r₅ + 0.001 * r₃) /
          ((i : ℝ) + 1),
        (-I * α i 2 + 0.07 * r₂ + 0.5 * H * r₅ - 0.002 * r₃) / ((i : ℝ) + 1)] := by
  rw [tumorRecCoeff]
  have h1 : (∑ j ∈ (Finset.range (i + 1)).attach,
      tumorRecCoeff N H I x₀ j.1 0 * tumorRecCoeff N H I x₀ (i - j.1) 0) =
      tumorR1 (tumorRecCoeff N H I x₀) i :=
    Finset.sum_attach (Finset.range (i + 1)) fun j ↦
      tumorRecCoeff N H I x₀ j 0 * tumorRecCoeff N H I x₀ (i - j) 0
  have h2 : (∑ j ∈ (Finset.range (i + 1)).attach,
      tumorRecCoeff N H I x₀ j.1 1 * tumorRecCoeff N H I x₀ (i - j.1) 1) =
      tumorR2 (tumorRecCoeff N H I x₀) i :=
    Finset.sum_attach (Finset.range (i + 1)) fun j ↦
      tumorRecCoeff N H I x₀ j 1 * tumorRecCoeff N H I x₀ (i - j) 1
  have h3 : (∑ j ∈ (Finset.range (i + 1)).attach,
      tumorRecCoeff N H I x₀ j.1 2 * tumorRecCoeff N H I x₀ (i - j.1) 2) =
      tumorR3 (tumorRecCoeff N H I x₀) i :=
    Finset.sum_attach (Finset.range (i + 1)) fun j ↦
      tumorRecCoeff N H I x₀ j 2 * tumorRecCoeff N H I x₀ (i - j) 2
  have h4 : (∑ j ∈ (Finset.range (i + 1)).attach,
      tumorRecCoeff N H I x₀ j.1 0 * tumorRecCoeff N H I x₀ (i - j.1) 2) =
      tumorR4 (tumorRecCoeff N H I x₀) i :=
    Finset.sum_attach (Finset.range (i + 1)) fun j ↦
      tumorRecCoeff N H I x₀ j 0 * tumorRecCoeff N H I x₀ (i - j) 2
  have h5 : (∑ j ∈ (Finset.range (i + 1)).attach,
      tumorRecCoeff N H I x₀ j.1 1 * tumorRecCoeff N H I x₀ (i - j.1) 2) =
      tumorR5 (tumorRecCoeff N H I x₀) i :=
    Finset.sum_attach (Finset.range (i + 1)) fun j ↦
      tumorRecCoeff N H I x₀ j 1 * tumorRecCoeff N H I x₀ (i - j) 2
  rw [h1, h2, h3, h4, h5]

/-- Unfolding lemma for `tumorRecCoeff`. -/
theorem tumorRecCoeff_def (N H I : ℝ) (x₀ : Fin 3 → ℝ) (n : ℕ) :
    tumorRecCoeff N H I x₀ n = match n with
      | 0 => x₀
      | i + 1 =>
        let α := tumorRecCoeff N H I x₀
        let r₁ := tumorR1 α i
        let r₂ := tumorR2 α i
        let r₃ := tumorR3 α i
        let r₄ := tumorR4 α i
        let r₅ := tumorR5 α i
        ![(2 * N * α i 0 - r₁ - H * r₄) / ((i : ℝ) + 1),
          ((4 - I) * α i 1 + 0.5 * r₁ - 0.14 * r₂ - 0.5 * H * r₅ + 0.001 * r₃) /
            ((i : ℝ) + 1),
          (-I * α i 2 + 0.07 * r₂ + 0.5 * H * r₅ - 0.002 * r₃) / ((i : ℝ) + 1)] := by
  cases n with
  | zero => exact tumorRecCoeff_zero N H I x₀
  | succ i => exact tumorRecCoeff_succ N H I x₀ i

/-- First coordinate recurrence of `tumorRecCoeff`. -/
theorem tumorRecCoeff_succ_zero (N H I : ℝ) (x₀ : Fin 3 → ℝ) (i : ℕ) :
    tumorRecCoeff N H I x₀ (i + 1) 0 =
      (2 * N * tumorRecCoeff N H I x₀ i 0 - tumorR1 (tumorRecCoeff N H I x₀) i -
        H * tumorR4 (tumorRecCoeff N H I x₀) i) / ((i : ℝ) + 1) := by
  rw [tumorRecCoeff_succ]
  rfl

/-- Second coordinate recurrence of `tumorRecCoeff`. -/
theorem tumorRecCoeff_succ_one (N H I : ℝ) (x₀ : Fin 3 → ℝ) (i : ℕ) :
    tumorRecCoeff N H I x₀ (i + 1) 1 =
      ((4 - I) * tumorRecCoeff N H I x₀ i 1 + 0.5 * tumorR1 (tumorRecCoeff N H I x₀) i -
        0.14 * tumorR2 (tumorRecCoeff N H I x₀) i -
        0.5 * H * tumorR5 (tumorRecCoeff N H I x₀) i +
        0.001 * tumorR3 (tumorRecCoeff N H I x₀) i) / ((i : ℝ) + 1) := by
  rw [tumorRecCoeff_succ]
  rfl

/-- Third coordinate recurrence of `tumorRecCoeff`. -/
theorem tumorRecCoeff_succ_two (N H I : ℝ) (x₀ : Fin 3 → ℝ) (i : ℕ) :
    tumorRecCoeff N H I x₀ (i + 1) 2 =
      (-I * tumorRecCoeff N H I x₀ i 2 + 0.07 * tumorR2 (tumorRecCoeff N H I x₀) i +
        0.5 * H * tumorR5 (tumorRecCoeff N H I x₀) i -
        0.002 * tumorR3 (tumorRecCoeff N H I x₀) i) / ((i : ℝ) + 1) := by
  rw [tumorRecCoeff_succ]
  rfl

private lemma sum_dotProduct_tumorQuad1 (H : ℝ) (α : ℕ → Fin 3 → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), dotProduct ((tumorQuad1 H).mulVec (α j)) (α (k - j))) =
      -tumorR1 α k - H * tumorR4 α k := by
  simp_rw [dotProduct_tumorQuad1_mulVec, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, tumorR1_def, sum_range_two_zero_eq_tumorR4]

private lemma sum_dotProduct_tumorQuad2 (H : ℝ) (α : ℕ → Fin 3 → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), dotProduct ((tumorQuad2 H).mulVec (α j)) (α (k - j))) =
      0.5 * tumorR1 α k - 0.14 * tumorR2 α k - 0.5 * H * tumorR5 α k + 0.001 * tumorR3 α k := by
  simp_rw [dotProduct_tumorQuad2_mulVec, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, tumorR1_def, tumorR2_def, tumorR3_def, sum_range_two_one_eq_tumorR5]

private lemma sum_dotProduct_tumorQuad3 (H : ℝ) (α : ℕ → Fin 3 → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), dotProduct ((tumorQuad3 H).mulVec (α j)) (α (k - j))) =
      0.07 * tumorR2 α k + 0.5 * H * tumorR5 α k - 0.002 * tumorR3 α k := by
  simp only [dotProduct_tumorQuad3_mulVec, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, tumorR2_def, tumorR3_def, sum_range_two_one_eq_tumorR5]

/-- First coordinate recurrence Eq. (4) directly on `(tumorODE N H I).powerCoeff x₀`. -/
theorem tumorODE_powerCoeff_succ_zero (N H I : ℝ) (x₀ : Fin 3 → ℝ) (i : ℕ) :
    (tumorODE N H I).powerCoeff x₀ (i + 1) 0 =
      (2 * N * (tumorODE N H I).powerCoeff x₀ i 0 -
        tumorR1 ((tumorODE N H I).powerCoeff x₀) i -
        H * tumorR4 ((tumorODE N H I).powerCoeff x₀) i) / ((i : ℝ) + 1) := by
  rw [(tumorODE N H I).powerCoeff_succ_apply x₀ i 0, tumorODE_lin, tumorODE_quad_zero,
    tumorLinMatrix_mulVec_zero, sum_dotProduct_tumorQuad1, inv_mul_eq_div]
  ring

/-- Second coordinate recurrence Eq. (4) directly on `(tumorODE N H I).powerCoeff x₀`. -/
theorem tumorODE_powerCoeff_succ_one (N H I : ℝ) (x₀ : Fin 3 → ℝ) (i : ℕ) :
    (tumorODE N H I).powerCoeff x₀ (i + 1) 1 =
      ((4 - I) * (tumorODE N H I).powerCoeff x₀ i 1 +
        0.5 * tumorR1 ((tumorODE N H I).powerCoeff x₀) i -
        0.14 * tumorR2 ((tumorODE N H I).powerCoeff x₀) i -
        0.5 * H * tumorR5 ((tumorODE N H I).powerCoeff x₀) i +
        0.001 * tumorR3 ((tumorODE N H I).powerCoeff x₀) i) / ((i : ℝ) + 1) := by
  rw [(tumorODE N H I).powerCoeff_succ_apply x₀ i 1, tumorODE_lin, tumorODE_quad_one,
    tumorLinMatrix_mulVec_one, sum_dotProduct_tumorQuad2, inv_mul_eq_div]
  ring

/-- Third coordinate recurrence Eq. (4) directly on `(tumorODE N H I).powerCoeff x₀`. -/
theorem tumorODE_powerCoeff_succ_two (N H I : ℝ) (x₀ : Fin 3 → ℝ) (i : ℕ) :
    (tumorODE N H I).powerCoeff x₀ (i + 1) 2 =
      (-I * (tumorODE N H I).powerCoeff x₀ i 2 +
        0.07 * tumorR2 ((tumorODE N H I).powerCoeff x₀) i +
        0.5 * H * tumorR5 ((tumorODE N H I).powerCoeff x₀) i -
        0.002 * tumorR3 ((tumorODE N H I).powerCoeff x₀) i) / ((i : ℝ) + 1) := by
  rw [(tumorODE N H I).powerCoeff_succ_apply x₀ i 2, tumorODE_lin, tumorODE_quad_two,
    tumorLinMatrix_mulVec_two, sum_dotProduct_tumorQuad3, inv_mul_eq_div]
  ring

private lemma tumorR_congr {α β : ℕ → (Fin 3 → ℝ)} {k : ℕ}
    (h : ∀ j < k + 1, α j = β j) :
    tumorR1 α k = tumorR1 β k ∧ tumorR2 α k = tumorR2 β k ∧ tumorR3 α k = tumorR3 β k ∧
      tumorR4 α k = tumorR4 β k ∧ tumorR5 α k = tumorR5 β k := by
  have hc : ∀ (a b : Fin 3),
      (∑ j ∈ Finset.range (k + 1), α j a * α (k - j) b) =
        ∑ j ∈ Finset.range (k + 1), β j a * β (k - j) b := by
    intro a b
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < k + 1 := Finset.mem_range.mp hj
    have hsub : k - j < k + 1 := Nat.lt_succ_of_le (Nat.sub_le k j)
    rw [h j hjlt, h (k - j) hsub]
  exact ⟨hc 0 0, hc 1 1, hc 2 2, hc 0 2, hc 1 2⟩

/-- Exact equality between the generic quadratic ODE power-series coefficients
`(tumorODE N H I).powerCoeff x₀ i` and the explicit tumor-growth recurrence
`tumorRecCoeff N H I x₀ i` (Eq. (4)). -/
theorem tumorODE_powerCoeff_eq_tumorRecCoeff (N H I : ℝ) (x₀ : Fin 3 → ℝ) (i : ℕ) :
    (tumorODE N H I).powerCoeff x₀ i = tumorRecCoeff N H I x₀ i := by
  induction i using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [QuadraticODE.powerCoeff_zero, tumorRecCoeff_zero]
    | succ k =>
      obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := tumorR_congr ih
      have hk : (tumorODE N H I).powerCoeff x₀ k = tumorRecCoeff N H I x₀ k :=
        ih k (Nat.lt_succ_self k)
      rw [funext_iff, forall_fin3]
      refine ⟨?_, ?_, ?_⟩
      · rw [tumorODE_powerCoeff_succ_zero, tumorRecCoeff_succ_zero, hk, hr1, hr4]
      · rw [tumorODE_powerCoeff_succ_one, tumorRecCoeff_succ_one, hk, hr1, hr2, hr3, hr5]
      · rw [tumorODE_powerCoeff_succ_two, tumorRecCoeff_succ_two, hk, hr2, hr3, hr5]

end RecurrenceRelations

section NormsAndStepLength

/-- Exact induced $\ell^1$ matrix norm $\|A\|_1 = \max\{2N, |4 - I|, I\}$ for $N \ge 0$ and
$I \ge 0$ (Eq. (5)). -/
theorem l1MatrixNorm_tumorLinMatrix {N I : ℝ} (hN : 0 ≤ N) (hI : 0 ≤ I) :
    l1MatrixNorm (tumorLinMatrix N I) = max (2 * N) (max |4 - I| I) := by
  let c : ℝ := max (2 * N) (max |4 - I| I)
  have hc : 0 ≤ c :=
    le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hle : ∀ j : Fin 3, |![2 * N, 4 - I, -I] j| ≤ c := by
    rw [forall_fin3]
    refine ⟨?_, ?_, ?_⟩
    · change |2 * N| ≤ c
      rw [abs_of_nonneg (mul_nonneg zero_le_two hN)]
      exact le_max_left _ _
    · change |4 - I| ≤ c
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    · change |-I| ≤ c
      rw [abs_neg, abs_of_nonneg hI]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hex : ∃ j : Fin 3, |![2 * N, 4 - I, -I] j| = c := by
    rcases le_total (2 * N) (max |4 - I| I) with h1 | h1
    · rcases le_total |4 - I| I with h2 | h2
      · refine ⟨2, ?_⟩
        change |-I| = c
        rw [abs_neg, abs_of_nonneg hI]
        simp only [c, max_eq_right h1, max_eq_right h2]
      · refine ⟨1, ?_⟩
        change |4 - I| = c
        simp only [c, max_eq_right h1, max_eq_left h2]
    · refine ⟨0, ?_⟩
      change |2 * N| = c
      rw [abs_of_nonneg (mul_nonneg zero_le_two hN)]
      simp only [c, max_eq_left h1]
  exact l1MatrixNorm_diagonal_eq_of_bounds hc hle hex

/-- Exact induced $\ell^1$ matrix norm $\|Q_1\|_1 = H$ for $H \ge 1$ (Eq. (5)). -/
theorem l1MatrixNorm_tumorQuad1 {H : ℝ} (hH : 1 ≤ H) :
    l1MatrixNorm (tumorQuad1 H) = H := by
  have hH0 : 0 ≤ H := by linarith
  refine l1MatrixNorm_eq_of_col_bounds hH0 (fun j ↦ ?_) ⟨2, ?_⟩
  · fin_cases j <;>
      simp [Fin.sum_univ_three, tumorQuad1_apply, abs_of_nonneg hH0] <;> linarith
  · simp [Fin.sum_univ_three, tumorQuad1_apply, abs_of_nonneg hH0]

/-- Exact induced $\ell^1$ matrix norm $\|Q_2\|_1 = 0.5 H + 0.001$ for $H \ge 0.998$ (hence for
all $H > 1$, Eq. (5)). -/
theorem l1MatrixNorm_tumorQuad2 {H : ℝ} (hH : 0.998 ≤ H) :
    l1MatrixNorm (tumorQuad2 H) = 0.5 * H + 0.001 := by
  have hH0 : 0 ≤ H := by linarith
  have hc : 0 ≤ 0.5 * H + 0.001 := by linarith
  refine l1MatrixNorm_eq_of_col_bounds hc (fun j ↦ ?_) ⟨2, ?_⟩
  · fin_cases j <;>
      simp [Fin.sum_univ_three, tumorQuad2_apply, abs_mul, abs_of_nonneg hH0] <;>
      norm_num <;> linarith
  · simp [Fin.sum_univ_three, tumorQuad2_apply, abs_mul, abs_of_nonneg hH0]
    norm_num

/-- Exact induced $\ell^1$ matrix norm $\|Q_3\|_1 = 0.5 H + 0.002$ for $H \ge 0.136$ (hence for
all $H > 1$, Eq. (5)). -/
theorem l1MatrixNorm_tumorQuad3 {H : ℝ} (hH : 0.136 ≤ H) :
    l1MatrixNorm (tumorQuad3 H) = 0.5 * H + 0.002 := by
  have hH0 : 0 ≤ H := by linarith
  have hc : 0 ≤ 0.5 * H + 0.002 := by linarith
  refine l1MatrixNorm_eq_of_col_bounds hc (fun j ↦ ?_) ⟨2, ?_⟩
  · fin_cases j <;>
      simp [Fin.sum_univ_three, tumorQuad3_apply, abs_mul, abs_of_nonneg hH0] <;>
      norm_num <;> linarith
  · simp [Fin.sum_univ_three, tumorQuad3_apply, abs_mul, abs_of_nonneg hH0]
    norm_num

/-- Exact quadratic nonlinearity constant $\mu = 3 H$ for `tumorODE N H I` whenever $H \ge 1$
(Eq. (5)). -/
theorem tumorODE_mu_eq (N : ℝ) {H : ℝ} (I : ℝ) (hH : 1 ≤ H) :
    (tumorODE N H I).mu = 3 * H := by
  have hH0 : 0 ≤ H := by linarith
  have h1 : l1MatrixNorm (tumorQuad1 H) = H := l1MatrixNorm_tumorQuad1 hH
  have h2 : l1MatrixNorm (tumorQuad2 H) = 0.5 * H + 0.001 :=
    l1MatrixNorm_tumorQuad2 (by linarith)
  have h3 : l1MatrixNorm (tumorQuad3 H) = 0.5 * H + 0.002 :=
    l1MatrixNorm_tumorQuad3 (by linarith)
  have hle : ∀ p : Fin 3, l1MatrixNorm ((tumorODE N H I).quad p) ≤ H := by
    rw [forall_fin3]
    refine ⟨?_, ?_, ?_⟩
    · rw [tumorODE_quad_zero, h1]
    · rw [tumorODE_quad_one, h2]; linarith
    · rw [tumorODE_quad_two, h3]; linarith
  have hex : ∃ p : Fin 3, l1MatrixNorm ((tumorODE N H I).quad p) = H :=
    ⟨0, by rw [tumorODE_quad_zero, h1]⟩
  simpa only [Nat.cast_ofNat] using (tumorODE N H I).mu_eq_of_quad_bounds hH0 hle hex

/-- Explicit formula for `(tumorODE N H I).h2 x₀` when $h_1(x_0) > 1$ under $N \ge 0$, $H \ge 1$,
$I \ge 0$ (Eq. (5)). -/
theorem tumorODE_h2_of_gt_one {N H I : ℝ} (hN : 0 ≤ N) (hH : 1 ≤ H) (hI : 0 ≤ I)
    {x₀ : Fin 3 → ℝ} (hx : 1 < h1 x₀) :
    (tumorODE N H I).h2 x₀ =
      3 * H * (h1 x₀) ^ 2 + (max (2 * N) (max |4 - I| I) + 6 * H) * h1 x₀ := by
  have hx' : 1 < l1VecNorm x₀ := by simpa only [h1_def] using hx
  rw [(tumorODE N H I).h2_of_gt_one hx', tumorODE_lin, l1MatrixNorm_tumorLinMatrix hN hI,
    tumorODE_mu_eq N I hH, h1_def]
  ring

/-- Explicit formula for `(tumorODE N H I).h2 x₀` when $h_1(x_0) \le 1$ under $N \ge 0$, $H \ge 1$,
$I \ge 0$ (Eq. (5)). -/
theorem tumorODE_h2_of_le_one {N H I : ℝ} (hN : 0 ≤ N) (hH : 1 ≤ H) (hI : 0 ≤ I)
    {x₀ : Fin 3 → ℝ} (hx : h1 x₀ ≤ 1) :
    (tumorODE N H I).h2 x₀ = max (2 * N) (max |4 - I| I) + 3 * H := by
  have hx' : l1VecNorm x₀ ≤ 1 := by simpa only [h1_def] using hx
  rw [(tumorODE N H I).h2_of_le_one hx', tumorODE_lin, l1MatrixNorm_tumorLinMatrix hN hI,
    tumorODE_mu_eq N I hH]

/-- Unified explicit formula for `(tumorODE N H I).h2 x₀` under $N \ge 0$, $H \ge 1$, $I \ge 0$
(Eq. (5)). -/
theorem tumorODE_h2_eq {N H I : ℝ} (hN : 0 ≤ N) (hH : 1 ≤ H) (hI : 0 ≤ I)
    (x₀ : Fin 3 → ℝ) :
    (tumorODE N H I).h2 x₀ =
      if 1 < h1 x₀ then
        3 * H * (h1 x₀) ^ 2 + (max (2 * N) (max |4 - I| I) + 6 * H) * h1 x₀
      else
        max (2 * N) (max |4 - I| I) + 3 * H := by
  by_cases hx : 1 < h1 x₀
  · simp [hx, tumorODE_h2_of_gt_one hN hH hI hx]
  · simp [hx, tumorODE_h2_of_le_one hN hH hI (not_lt.mp hx)]

/-- Explicit integration step-length formula when $h_1(x_0) > 1$ (Eq. (5)). -/
theorem tumorODE_stepLength_of_gt_one {N H I : ℝ} (hN : 0 ≤ N) (hH : 1 ≤ H) (hI : 0 ≤ I)
    (δ : ℝ) {x₀ : Fin 3 → ℝ} (hx : 1 < h1 x₀) :
    (tumorODE N H I).stepLength δ x₀ =
      (3 * H * (h1 x₀) ^ 2 + (max (2 * N) (max |4 - I| I) + 6 * H) * h1 x₀ + δ)⁻¹ := by
  rw [(tumorODE N H I).stepLength_def, tumorODE_h2_of_gt_one hN hH hI hx]

/-- Explicit integration step-length formula when $h_1(x_0) \le 1$ (Eq. (5)). -/
theorem tumorODE_stepLength_of_le_one {N H I : ℝ} (hN : 0 ≤ N) (hH : 1 ≤ H) (hI : 0 ≤ I)
    (δ : ℝ) {x₀ : Fin 3 → ℝ} (hx : h1 x₀ ≤ 1) :
    (tumorODE N H I).stepLength δ x₀ = (max (2 * N) (max |4 - I| I) + 3 * H + δ)⁻¹ := by
  rw [(tumorODE N H I).stepLength_def, tumorODE_h2_of_le_one hN hH hI hx]

/-- Explicit integration step-length formula `(tumorODE N H I).stepLength δ x₀` (Eq. (5)). -/
theorem tumorODE_stepLength_eq {N H I : ℝ} (hN : 0 ≤ N) (hH : 1 ≤ H) (hI : 0 ≤ I)
    (δ : ℝ) (x₀ : Fin 3 → ℝ) :
    (tumorODE N H I).stepLength δ x₀ =
      ((if 1 < h1 x₀ then
          3 * H * (h1 x₀) ^ 2 + (max (2 * N) (max |4 - I| I) + 6 * H) * h1 x₀
        else
          max (2 * N) (max |4 - I| I) + 3 * H) + δ)⁻¹ := by
  rw [(tumorODE N H I).stepLength_def, tumorODE_h2_eq hN hH hI]

/-- Combined Section 2 norm, $\mu = 3H$, $h_2$, and $\Delta t$ theorem under the exact paper
hypotheses $I \ge 0$, $H > 1$, $N > 0$ (lines 352--378). -/
theorem tumor_step_params_eq {N H I : ℝ} (hI : 0 ≤ I) (hH : 1 < H) (hN : 0 < N)
    (δ : ℝ) (x₀ : Fin 3 → ℝ) :
    l1MatrixNorm (tumorLinMatrix N I) = max (2 * N) (max |4 - I| I) ∧
      l1MatrixNorm (tumorQuad1 H) = H ∧
      l1MatrixNorm (tumorQuad2 H) = 0.5 * H + 0.001 ∧
      l1MatrixNorm (tumorQuad3 H) = 0.5 * H + 0.002 ∧
      (tumorODE N H I).mu = 3 * H ∧
      (tumorODE N H I).h2 x₀ =
        (if 1 < h1 x₀ then
          3 * H * (h1 x₀) ^ 2 + (max (2 * N) (max |4 - I| I) + 6 * H) * h1 x₀
        else
          max (2 * N) (max |4 - I| I) + 3 * H) ∧
      (tumorODE N H I).stepLength δ x₀ =
        ((if 1 < h1 x₀ then
            3 * H * (h1 x₀) ^ 2 + (max (2 * N) (max |4 - I| I) + 6 * H) * h1 x₀
          else
            max (2 * N) (max |4 - I| I) + 3 * H) + δ)⁻¹ :=
  ⟨l1MatrixNorm_tumorLinMatrix hN.le hI,
   l1MatrixNorm_tumorQuad1 hH.le,
   l1MatrixNorm_tumorQuad2 (by linarith),
   l1MatrixNorm_tumorQuad3 (by linarith),
   tumorODE_mu_eq N I hH.le,
   tumorODE_h2_eq hN.le hH.le hI x₀,
   tumorODE_stepLength_eq hN.le hH.le hI δ x₀⟩

/-- Identification of the explicit `tumorRecCoeff` power series with
`(tumorODE N H I).seriesSum x₀ t`. -/
theorem tumor_powerSeries_eq_seriesSum (N H I : ℝ) (x₀ : Fin 3 → ℝ) (t : ℝ) :
    (fun p : Fin 3 ↦ ∑' i : ℕ, tumorRecCoeff N H I x₀ i p * t ^ i) =
      (tumorODE N H I).seriesSum x₀ t := by
  ext p
  rw [QuadraticODE.seriesSum_apply]
  simp_rw [tumorODE_powerCoeff_eq_tumorRecCoeff]

/-- Absolute summability of the explicit tumor-growth power series Eq. (3) on $|t| \le \Delta t$. -/
theorem tumor_powerSeries_summable_abs (N H I : ℝ) (x₀ : Fin 3 → ℝ) {δ t : ℝ} (hδ : 0 < δ)
    (ht : |t| ≤ (tumorODE N H I).stepLength δ x₀) (p : Fin 3) :
    Summable fun i : ℕ ↦ |tumorRecCoeff N H I x₀ i p * t ^ i| := by
  have hlt : (tumorODE N H I).h2 x₀ * |t| < 1 :=
    (mul_le_mul_of_nonneg_left ht ((tumorODE N H I).h2_nonneg x₀)).trans_lt
      ((tumorODE N H I).h2_mul_stepLength_lt_one hδ x₀)
  simpa only [tumorODE_powerCoeff_eq_tumorRecCoeff] using
    (tumorODE N H I).summable_abs_powerCoeff_mul_pow x₀ hlt p

/-- Evaluation at $t = 0$ of the explicit tumor-growth power series returns `x₀`. -/
theorem tumor_powerSeries_at_zero (N H I : ℝ) (x₀ : Fin 3 → ℝ) :
    (fun p : Fin 3 ↦ ∑' i : ℕ, tumorRecCoeff N H I x₀ i p * (0 : ℝ) ^ i) = x₀ := by
  rw [tumor_powerSeries_eq_seriesSum, QuadraticODE.seriesSum_zero]

/-- Exact ODE solution theorem for Section 2: for any $\delta > 0$ and $|t| \le \Delta t$, the
explicit power series constructed from `tumorRecCoeff` is differentiable at $t$ with derivative
equal to `tumorRHS N H I` evaluated at the series sum. -/
theorem tumor_powerSeries_hasDerivAt (N H I : ℝ) (x₀ : Fin 3 → ℝ) {δ t : ℝ} (hδ : 0 < δ)
    (ht : |t| ≤ (tumorODE N H I).stepLength δ x₀) :
    HasDerivAt (fun s p ↦ ∑' i : ℕ, tumorRecCoeff N H I x₀ i p * s ^ i)
      (tumorRHS N H I (fun p ↦ ∑' i : ℕ, tumorRecCoeff N H I x₀ i p * t ^ i)) t := by
  have hfun : (fun s p ↦ ∑' i : ℕ, tumorRecCoeff N H I x₀ i p * s ^ i) =
      (tumorODE N H I).seriesSum x₀ :=
    funext (tumor_powerSeries_eq_seriesSum N H I x₀)
  rw [hfun, tumor_powerSeries_eq_seriesSum, ← tumorODE_rhs_eq_tumorRHS]
  exact (tumorODE N H I).hasDerivAt_seriesSum_of_le_stepLength x₀ hδ ht

/-- Grönwall uniqueness theorem for the tumor-growth IVP Eq. (1): any solution `y` of
$\dot{y} = \mathrm{tumorRHS}(N, H, I, y)$ on `Set.uIcc 0 t` with $y(0) = x_0$ and
$|t| \le \Delta t$ coincides with the explicit `tumorRecCoeff` power series throughout
`Set.uIcc 0 t`. -/
theorem tumor_powerSeries_unique (N H I : ℝ) (x₀ : Fin 3 → ℝ) {δ t : ℝ} (hδ : 0 < δ)
    (ht : |t| ≤ (tumorODE N H I).stepLength δ x₀) {y : ℝ → (Fin 3 → ℝ)} (hy0 : y 0 = x₀)
    (hy : ∀ s ∈ Set.uIcc 0 t, HasDerivWithinAt y (tumorRHS N H I (y s)) (Set.uIcc 0 t) s) :
    ∀ s ∈ Set.uIcc 0 t,
      y s = fun p ↦ ∑' i : ℕ, tumorRecCoeff N H I x₀ i p * s ^ i := by
  have hlt : (tumorODE N H I).h2 x₀ * |t| < 1 :=
    (mul_le_mul_of_nonneg_left ht ((tumorODE N H I).h2_nonneg x₀)).trans_lt
      ((tumorODE N H I).h2_mul_stepLength_lt_one hδ x₀)
  rw [← tumorODE_rhs_eq_tumorRHS_fun] at hy
  intro s hs
  rw [tumor_powerSeries_eq_seriesSum]
  exact (tumorODE N H I).eq_seriesSum_of_hasDerivWithinAt x₀ hlt hy0 hy s hs

/-- Grönwall uniqueness for the tumor-growth IVP Eq. (1) when `y` has full `HasDerivAt`
along `Set.uIcc 0 t`. -/
theorem tumor_powerSeries_unique_of_hasDerivAt (N H I : ℝ) (x₀ : Fin 3 → ℝ) {δ t : ℝ}
    (hδ : 0 < δ) (ht : |t| ≤ (tumorODE N H I).stepLength δ x₀) {y : ℝ → (Fin 3 → ℝ)}
    (hy0 : y 0 = x₀)
    (hy : ∀ s ∈ Set.uIcc 0 t, HasDerivAt y (tumorRHS N H I (y s)) s) :
    ∀ s ∈ Set.uIcc 0 t,
      y s = fun p ↦ ∑' i : ℕ, tumorRecCoeff N H I x₀ i p * s ^ i :=
  tumor_powerSeries_unique N H I x₀ hδ ht hy0 fun s hs ↦ (hy s hs).hasDerivWithinAt

/-- Geometric polynomial truncation error bound in $\ell^1$ for the explicit tumor-growth
power series on $|t| \le \Delta t$. -/
theorem tumor_powerSeries_truncation_bound (N H I : ℝ) (x₀ : Fin 3 → ℝ) {δ t : ℝ}
    (hδ : 0 < δ) (ht : |t| ≤ (tumorODE N H I).stepLength δ x₀) (K : ℕ) :
    l1VecNorm ((fun p ↦ ∑' i : ℕ, tumorRecCoeff N H I x₀ i p * t ^ i) -
        ∑ i ∈ Finset.range K, (t ^ i) • tumorRecCoeff N H I x₀ i) ≤
      max 1 (l1VecNorm x₀) * ((tumorODE N H I).h2 x₀ * |t|) ^ K /
        (1 - (tumorODE N H I).h2 x₀ * |t|) := by
  have hpart : (∑ i ∈ Finset.range K, (t ^ i) • tumorRecCoeff N H I x₀ i) =
      (tumorODE N H I).partialSum x₀ K t := by
    rw [QuadraticODE.partialSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tumorODE_powerCoeff_eq_tumorRecCoeff]
  rw [tumor_powerSeries_eq_seriesSum, hpart]
  exact (tumorODE N H I).l1VecNorm_seriesSum_sub_partialSum_le x₀ hδ ht K

/-- Invariance of `{x | x 0 = 0}` at the level of power-series coefficients: if `x₀ 0 = 0`,
then `tumorRecCoeff N H I x₀ i 0 = 0` for all `i : ℕ`. -/
theorem tumorRecCoeff_zero_of_init_zero (N H I : ℝ) {x₀ : Fin 3 → ℝ} (hx0 : x₀ 0 = 0)
    (i : ℕ) :
    tumorRecCoeff N H I x₀ i 0 = 0 := by
  induction i using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa using hx0
    | succ k =>
      have hr1 : tumorR1 (tumorRecCoeff N H I x₀) k = 0 := by
        rw [tumorR1_def]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [ih j (Finset.mem_range.mp hj), zero_mul]
      have hr4 : tumorR4 (tumorRecCoeff N H I x₀) k = 0 := by
        rw [tumorR4_def]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [ih j (Finset.mem_range.mp hj), zero_mul]
      rw [tumorRecCoeff_succ_zero, ih k (Nat.lt_succ_self k), hr1, hr4]
      simp

/-- Flow invariance of the avascular-free plane `{x | x 0 = 0}` along the power-series
solution. -/
theorem tumor_powerSeries_zero_of_init_zero (N H I : ℝ) {x₀ : Fin 3 → ℝ} (hx0 : x₀ 0 = 0)
    (t : ℝ) :
    (∑' i : ℕ, tumorRecCoeff N H I x₀ i 0 * t ^ i) = 0 := by
  simp [tumorRecCoeff_zero_of_init_zero N H I hx0]

/-- Flow invariance of `{x | x 0 = 0}` for any local solution `y` of
$\dot{y} = \mathrm{tumorRHS}(N, H, I, y)$ on `Set.uIcc 0 t` starting in `{x | x 0 = 0}`. -/
theorem tumor_solution_zero_of_init_zero (N H I : ℝ) {x₀ : Fin 3 → ℝ} (hx0 : x₀ 0 = 0)
    {δ t : ℝ} (hδ : 0 < δ) (ht : |t| ≤ (tumorODE N H I).stepLength δ x₀)
    {y : ℝ → (Fin 3 → ℝ)} (hy0 : y 0 = x₀)
    (hy : ∀ s ∈ Set.uIcc 0 t, HasDerivWithinAt y (tumorRHS N H I (y s)) (Set.uIcc 0 t) s) :
    ∀ s ∈ Set.uIcc 0 t, y s 0 = 0 := by
  intro s hs
  have hys := tumor_powerSeries_unique N H I x₀ hδ ht hy0 hy s hs
  rw [hys]
  exact tumor_powerSeries_zero_of_init_zero N H I hx0 s

end NormsAndStepLength

section ExperimentalBenchmarks

/-- Initial state for the first Section 4 numerical experiment ($N = 5$, $H = 3$, $I = 0.7$,
Fig. 3, lines 491--495). -/
def exp1Init : Fin 3 → ℝ := ![0.1450756817, 0.8395885828, 9.954786333]

/-- Unfolding lemma for `exp1Init`. -/
theorem exp1Init_def : exp1Init = ![0.1450756817, 0.8395885828, 9.954786333] := rfl

/-- Initial state for the second Section 4 numerical experiment ($N = 5$, $H = 3$, $I = 0.4$,
Fig. 4, lines 525--526 & 566--567). -/
def exp2Init : Fin 3 → ℝ := ![1.292927957, 0.5183621413, 1.168939477]

/-- Unfolding lemma for `exp2Init`. -/
theorem exp2Init_def : exp2Init = ![1.292927957, 0.5183621413, 1.168939477] := rfl

/-- Exact $\mu = 9$ for the first experimental regime ($N = 5$, $H = 3$, $I = 0.7$). -/
theorem tumorODE_exp1_mu : (tumorODE 5 3 0.7).mu = 9 := by
  rw [tumorODE_mu_eq 5 0.7 (by norm_num)]
  norm_num

/-- Exact $\mu = 9$ for the second experimental regime ($N = 5$, $H = 3$, $I = 0.4$). -/
theorem tumorODE_exp2_mu : (tumorODE 5 3 0.4).mu = 9 := by
  rw [tumorODE_mu_eq 5 0.4 (by norm_num)]
  norm_num

/-- Exact linear $\ell^1$ matrix norm $\|A\|_1 = 10$ for the first experimental regime ($N = 5$,
$I = 0.7$). -/
theorem l1MatrixNorm_tumorLinMatrix_exp1 :
    l1MatrixNorm (tumorLinMatrix 5 0.7) = 10 := by
  rw [l1MatrixNorm_tumorLinMatrix (by norm_num) (by norm_num)]
  norm_num

/-- Exact linear $\ell^1$ matrix norm $\|A\|_1 = 10$ for the second experimental regime ($N = 5$,
$I = 0.4$). -/
theorem l1MatrixNorm_tumorLinMatrix_exp2 :
    l1MatrixNorm (tumorLinMatrix 5 0.4) = 10 := by
  rw [l1MatrixNorm_tumorLinMatrix (by norm_num) (by norm_num)]
  norm_num

/-- Exact $\ell^1$ norm check $1 < \|x_0\|_1$ for `exp1Init`. -/
theorem one_lt_l1VecNorm_exp1Init : 1 < l1VecNorm exp1Init := by
  rw [l1VecNorm_def, Fin.sum_univ_three, exp1Init_def]
  norm_num

/-- Exact $\ell^1$ norm check $1 < \|x_0\|_1$ for `exp2Init`. -/
theorem one_lt_l1VecNorm_exp2Init : 1 < l1VecNorm exp2Init := by
  rw [l1VecNorm_def, Fin.sum_univ_three, exp2Init_def]
  norm_num

/-- Exact `h2` expression for the first experimental regime (`N = 5`, `H = 3`, `I = 0.7`,
`exp1Init`). -/
theorem tumorODE_exp1_h2 :
    (tumorODE 5 3 0.7).h2 exp1Init =
      9 * (l1VecNorm exp1Init) ^ 2 + 28 * l1VecNorm exp1Init := by
  have hx : 1 < h1 exp1Init := by simpa only [h1_def] using one_lt_l1VecNorm_exp1Init
  rw [tumorODE_h2_of_gt_one (by norm_num) (by norm_num) (by norm_num) hx, h1_def]
  norm_num

/-- Exact `h2` expression for the second experimental regime (`N = 5`, `H = 3`, `I = 0.4`,
`exp2Init`). -/
theorem tumorODE_exp2_h2 :
    (tumorODE 5 3 0.4).h2 exp2Init =
      9 * (l1VecNorm exp2Init) ^ 2 + 28 * l1VecNorm exp2Init := by
  have hx : 1 < h1 exp2Init := by simpa only [h1_def] using one_lt_l1VecNorm_exp2Init
  rw [tumorODE_h2_of_gt_one (by norm_num) (by norm_num) (by norm_num) hx, h1_def]
  norm_num

/-- `exp1Init` is not an equilibrium of `tumorRHS 5 3 0.7`. -/
theorem tumorRHS_exp1Init_ne_zero : tumorRHS 5 3 0.7 exp1Init ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  rw [tumorRHS_apply_zero, Pi.zero_apply] at h0
  change 2 * 5 * 0.1450756817 - 0.1450756817 ^ 2 - 3 * 0.1450756817 * 9.954786333 = 0 at h0
  norm_num at h0

/-- `exp2Init` is not an equilibrium of `tumorRHS 5 3 0.4`. -/
theorem tumorRHS_exp2Init_ne_zero : tumorRHS 5 3 0.4 exp2Init ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  rw [tumorRHS_apply_zero, Pi.zero_apply] at h0
  change 2 * 5 * 1.292927957 - 1.292927957 ^ 2 - 3 * 1.292927957 * 1.168939477 = 0 at h0
  norm_num at h0

end ExperimentalBenchmarks

end Papers.arxiv_2011_10664
