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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Vector-Quadratic Autonomous ODEs and $\ell^1$ Operator Norms

This module defines the induced $\ell^1$ vector and matrix operator norms, the canonical
$d$-dimensional vector-quadratic autonomous ODE carrier `QuadraticODE` ($\dot{X} = A X + \Phi(X)$
with $\varphi_p(X) = \langle Q_p X, X \rangle$), local Lipschitz estimates, the recursive
power-series coefficients `QuadraticODE.powerCoeff`, the Lozi--Pogonin--Pchelintsev step-length
parameter $\Delta t = (h_2 + \delta)^{-1}$, and power-series partial and infinite sums.

## Main declarations

- `l1VecNorm`, `l1MatrixNorm`, `l1VecNorm_mulVec_le`, `abs_dotProduct_mulVec_le`,
  `l1MatrixNorm_eq_of_col_bounds`, `euclidean_norm_le_l1VecNorm`,
  `l1VecNorm_le_sqrt_mul_euclidean_norm`: induced $\ell^1$ vector/matrix norms and comparisons.
- `QuadraticODE`, `QuadraticODE.quadMap`, `QuadraticODE.rhs`,
  `QuadraticODE.lipschitzOnWith_rhs_l1Ball`,
  `QuadraticODE.lipschitzOnWith_rhs_closedBall`: $d$-dimensional quadratic ODE carrier and local
  Lipschitz estimates.
- `QuadraticODE.mu`, `QuadraticODE.powerCoeff`, `h1`, `QuadraticODE.h2`,
  `QuadraticODE.stepLength`, `QuadraticODE.partialSum`, `QuadraticODE.seriesSum`: recurrence
  coefficients, step-length formula, and Taylor power series.

## Source correspondence

- `Pchelintsev_article_2020.tex` (`arXiv:2011.10664v1`,
  Sections 2 and 5): Eqs. (2) (lines 257--267), (3) (lines 298--334), and (5) (lines 349--378).
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace Papers.arxiv_2011_10664

section L1Norms

/-- The $\ell^1$ norm $\|v\|_1 = \sum_{p=0}^{d-1} |v_p|$ on $\mathbb{R}^d$. -/
def l1VecNorm {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ p : Fin d, |v p|

/-- Unfolding lemma for `l1VecNorm`. -/
theorem l1VecNorm_def {d : ℕ} (v : Fin d → ℝ) :
    l1VecNorm v = ∑ p : Fin d, |v p| := rfl

@[simp, grind =]
theorem l1VecNorm_zero {d : ℕ} : l1VecNorm (0 : Fin d → ℝ) = 0 := by
  simp [l1VecNorm_def]

/-- Nonnegativity of the $\ell^1$ vector norm. -/
theorem l1VecNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ l1VecNorm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The $\ell^1$ vector norm vanishes if and only if the vector is zero. -/
theorem l1VecNorm_eq_zero_iff {d : ℕ} {v : Fin d → ℝ} :
    l1VecNorm v = 0 ↔ v = 0 := by
  rw [l1VecNorm_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [funext_iff]

@[simp]
theorem l1VecNorm_neg {d : ℕ} (v : Fin d → ℝ) : l1VecNorm (-v) = l1VecNorm v := by
  simp [l1VecNorm_def]

@[simp]
theorem l1VecNorm_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) :
    l1VecNorm (c • v) = |c| * l1VecNorm v := by
  simp [l1VecNorm_def, abs_mul, Finset.mul_sum]

/-- Triangle inequality for the $\ell^1$ vector norm. -/
theorem l1VecNorm_add_le {d : ℕ} (u v : Fin d → ℝ) :
    l1VecNorm (u + v) ≤ l1VecNorm u + l1VecNorm v := by
  simp only [l1VecNorm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ ↦ abs_add_le (u p) (v p)

/-- Subtraction triangle inequality for the $\ell^1$ vector norm. -/
theorem l1VecNorm_sub_le {d : ℕ} (u v : Fin d → ℝ) :
    l1VecNorm (u - v) ≤ l1VecNorm u + l1VecNorm v := by
  simpa only [sub_eq_add_neg, l1VecNorm_neg] using l1VecNorm_add_le u (-v)

/-- Each coordinate magnitude is bounded by the $\ell^1$ vector norm. -/
theorem abs_apply_le_l1VecNorm {d : ℕ} (v : Fin d → ℝ) (p : Fin d) :
    |v p| ≤ l1VecNorm v :=
  Finset.single_le_sum (fun q _ ↦ abs_nonneg (v q)) (Finset.mem_univ p)

/-- The $\ell^\infty$ sup norm on `Fin d → ℝ` is bounded by the $\ell^1$ norm. -/
theorem norm_le_l1VecNorm {d : ℕ} (v : Fin d → ℝ) : ‖v‖ ≤ l1VecNorm v := by
  rw [pi_norm_le_iff_of_nonneg (l1VecNorm_nonneg v)]
  intro p
  simpa only [Real.norm_eq_abs] using abs_apply_le_l1VecNorm v p

/-- The $\ell^1$ norm is at most $d$ times the $\ell^\infty$ sup norm on `Fin d → ℝ`. -/
theorem l1VecNorm_le_card_mul_norm {d : ℕ} (v : Fin d → ℝ) :
    l1VecNorm v ≤ (d : ℝ) * ‖v‖ := by
  calc
    l1VecNorm v = ∑ p : Fin d, |v p| := rfl
    _ ≤ ∑ _p : Fin d, ‖v‖ := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm v p
    _ = (d : ℝ) * ‖v‖ := by simp

/-- The Euclidean $\ell^2$ norm is bounded above by the $\ell^1$ norm. -/
theorem euclidean_norm_le_l1VecNorm {d : ℕ} (v : Fin d → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ l1VecNorm v := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (l1VecNorm_nonneg v)]
  calc
    ∑ p : Fin d, ‖(WithLp.toLp 2 v) p‖ ^ 2 = ∑ p : Fin d, |v p| ^ 2 := by
      simp [Real.norm_eq_abs]
    _ ≤ (∑ p : Fin d, |v p|) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun p _ ↦ abs_nonneg (v p)
    _ = (l1VecNorm v) ^ 2 := rfl

/-- By Cauchy--Schwarz, the $\ell^1$ norm is at most $\sqrt{d}$ times the Euclidean norm. -/
theorem l1VecNorm_le_sqrt_mul_euclidean_norm {d : ℕ} (v : Fin d → ℝ) :
    l1VecNorm v ≤ √(d : ℝ) * ‖WithLp.toLp 2 v‖ := by
  have hcs : (l1VecNorm v) ^ 2 ≤ (d : ℝ) * ‖WithLp.toLp 2 v‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun _ ↦ (1 : ℝ)) (fun p ↦ |v p|)
    simpa [l1VecNorm_def, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs] using h
  have hsq : (l1VecNorm v) ^ 2 ≤ (√(d : ℝ) * ‖WithLp.toLp 2 v‖) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact le_of_sq_le_sq hsq (by positivity)

/-- The induced $\ell^1$ matrix norm $\|M\|_1 = \max_{j} \sum_{i} |M_{ij}|$, implemented via
`NNReal` supremum so that $d = 0$ evaluates cleanly to $0$. -/
def l1MatrixNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin d)).sup fun j ↦ (∑ i : Fin d, ‖M i j‖₊ : NNReal) : NNReal)

/-- Unfolding lemma for `l1MatrixNorm`. -/
theorem l1MatrixNorm_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    l1MatrixNorm M =
      ((Finset.univ : Finset (Fin d)).sup fun j ↦ (∑ i : Fin d, ‖M i j‖₊ : NNReal) : NNReal) :=
  rfl

/-- Nonnegativity of the induced $\ell^1$ matrix norm. -/
theorem l1MatrixNorm_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ l1MatrixNorm M :=
  NNReal.coe_nonneg _

@[simp, grind =]
theorem l1MatrixNorm_zero {d : ℕ} : l1MatrixNorm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [l1MatrixNorm_def]

/-- Every column $\ell^1$ sum is bounded by `l1MatrixNorm`. -/
theorem col_sum_le_l1MatrixNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    (∑ i : Fin d, |M i j|) ≤ l1MatrixNorm M := by
  have h : (∑ i : Fin d, ‖M i j‖₊) ≤
      (Finset.univ : Finset (Fin d)).sup (fun k ↦ ∑ i : Fin d, ‖M i k‖₊) :=
    Finset.le_sup (f := fun k ↦ ∑ i : Fin d, ‖M i k‖₊) (Finset.mem_univ j)
  have hcoe : ((∑ i : Fin d, ‖M i j‖₊ : NNReal) : ℝ) ≤ l1MatrixNorm M := h
  simpa [NNReal.coe_sum, Real.norm_eq_abs] using hcoe

/-- Characterization of upper bounds on `l1MatrixNorm` by uniform column-sum bounds. -/
theorem l1MatrixNorm_le_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : 0 ≤ c) :
    l1MatrixNorm M ≤ c ↔ ∀ j : Fin d, (∑ i : Fin d, |M i j|) ≤ c := by
  rw [← NNReal.coe_mk c hc, l1MatrixNorm_def, NNReal.coe_le_coe, Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_true_left, ← NNReal.coe_le_coe, NNReal.coe_sum,
    coe_nnNorm, Real.norm_eq_abs, NNReal.coe_mk]

/-- Exact evaluation of `l1MatrixNorm` when all column sums are at most $c$ and one attains $c$. -/
theorem l1MatrixNorm_eq_of_col_bounds {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hle : ∀ j : Fin d, (∑ i : Fin d, |M i j|) ≤ c)
    (hex : ∃ j : Fin d, (∑ i : Fin d, |M i j|) = c) :
    l1MatrixNorm M = c := by
  obtain ⟨j, hj⟩ := hex
  exact le_antisymm ((l1MatrixNorm_le_iff hc).mpr hle) (hj ▸ col_sum_le_l1MatrixNorm M j)

/-- Upper-bound characterization of `l1MatrixNorm` for diagonal matrices. -/
theorem l1MatrixNorm_diagonal_le_iff {d : ℕ} {v : Fin d → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    l1MatrixNorm (Matrix.diagonal v) ≤ c ↔ ∀ j : Fin d, |v j| ≤ c := by
  rw [l1MatrixNorm_le_iff hc]
  refine forall_congr' fun j ↦ ?_
  have hsum : (∑ i : Fin d, |(Matrix.diagonal v) i j|) = |v j| := by
    refine (Finset.sum_eq_single j ?_ ?_).trans (by simp)
    · intro i _ hij
      simp [Matrix.diagonal_apply_ne _ hij]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  rw [hsum]

/-- Every diagonal entry magnitude is bounded by `l1MatrixNorm (Matrix.diagonal v)`. -/
theorem abs_le_l1MatrixNorm_diagonal {d : ℕ} (v : Fin d → ℝ) (j : Fin d) :
    |v j| ≤ l1MatrixNorm (Matrix.diagonal v) :=
  (l1MatrixNorm_diagonal_le_iff (l1MatrixNorm_nonneg _)).mp le_rfl j

/-- Exact evaluation of `l1MatrixNorm` for diagonal matrices from entry bounds. -/
theorem l1MatrixNorm_diagonal_eq_of_bounds {d : ℕ} {v : Fin d → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ j : Fin d, |v j| ≤ c) (hex : ∃ j : Fin d, |v j| = c) :
    l1MatrixNorm (Matrix.diagonal v) = c := by
  obtain ⟨j, hj⟩ := hex
  exact le_antisymm ((l1MatrixNorm_diagonal_le_iff hc).mpr hle)
    (hj ▸ abs_le_l1MatrixNorm_diagonal v j)

/-- Every matrix entry magnitude is bounded by `l1MatrixNorm`. -/
theorem abs_apply_le_l1MatrixNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    |M i j| ≤ l1MatrixNorm M := by
  have hi : |M i j| ≤ ∑ k : Fin d, |M k j| :=
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (M k j)) (Finset.mem_univ i)
  exact hi.trans (col_sum_le_l1MatrixNorm M j)

/-- Induced operator-norm inequality $\|M v\|_1 \le \|M\|_1 \|v\|_1$. -/
theorem l1VecNorm_mulVec_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    l1VecNorm (M.mulVec v) ≤ l1MatrixNorm M * l1VecNorm v := by
  calc
    l1VecNorm (M.mulVec v) = ∑ i : Fin d, |∑ j : Fin d, M i j * v j| := by
      simp [l1VecNorm_def, Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |M i j| * |v j| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j ↦ M i j * v j) Finset.univ
    _ = ∑ j : Fin d, (∑ i : Fin d, |M i j|) * |v j| := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
    _ ≤ ∑ j : Fin d, l1MatrixNorm M * |v j| := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (col_sum_le_l1MatrixNorm M j) (abs_nonneg (v j))
    _ = l1MatrixNorm M * l1VecNorm v := by
      rw [← Finset.mul_sum, l1VecNorm_def]

/-- Bilinear $\ell^1$ bound $|\langle Q u, v \rangle| \le \|Q\|_1 \|u\|_1 \|v\|_1$. -/
theorem abs_dotProduct_mulVec_le {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    |dotProduct (Q.mulVec u) v| ≤ l1MatrixNorm Q * l1VecNorm u * l1VecNorm v := by
  calc
    |dotProduct (Q.mulVec u) v| = |∑ i : Fin d, (Q.mulVec u) i * v i| := by
      simp [dotProduct]
    _ ≤ ∑ i : Fin d, |(Q.mulVec u) i| * |v i| := by
      simpa only [abs_mul] using
        Finset.abs_sum_le_sum_abs (fun i ↦ (Q.mulVec u) i * v i) Finset.univ
    _ ≤ ∑ i : Fin d, l1VecNorm (Q.mulVec u) * |v i| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (abs_apply_le_l1VecNorm (Q.mulVec u) i) (abs_nonneg (v i))
    _ = l1VecNorm (Q.mulVec u) * l1VecNorm v := by
      rw [← Finset.mul_sum]; rfl
    _ ≤ (l1MatrixNorm Q * l1VecNorm u) * l1VecNorm v :=
      mul_le_mul_of_nonneg_right (l1VecNorm_mulVec_le Q u) (l1VecNorm_nonneg v)

end L1Norms

section QuadraticODEDefs

/-- An autonomous $d$-dimensional ODE $\dot{X} = A X + \Phi(X)$ with quadratic nonlinearity
$\varphi_p(X) = \langle Q_p X, X \rangle$. -/
@[ext]
structure QuadraticODE (d : ℕ) where
  /-- Linear coefficient matrix $A$ in $\dot{X} = A X + \Phi(X)$. -/
  lin : Matrix (Fin d) (Fin d) ℝ
  /-- Coordinate quadratic form matrices $Q_p$ defining
  $\varphi_p(X) = \langle Q_p X, X \rangle$. -/
  quad : Fin d → Matrix (Fin d) (Fin d) ℝ

namespace QuadraticODE

/-- The quadratic nonlinearity $\Phi(X) = (\langle Q_p X, X \rangle)_{p=0}^{d-1}$. -/
def quadMap {d : ℕ} (ode : QuadraticODE d) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun p ↦ dotProduct ((ode.quad p).mulVec x) x

/-- Unfolding lemma for `QuadraticODE.quadMap`. -/
theorem quadMap_def {d : ℕ} (ode : QuadraticODE d) (x : Fin d → ℝ) :
    ode.quadMap x = fun p ↦ dotProduct ((ode.quad p).mulVec x) x := rfl

@[simp, grind =]
theorem quadMap_apply {d : ℕ} (ode : QuadraticODE d) (x : Fin d → ℝ) (p : Fin d) :
    ode.quadMap x p = dotProduct ((ode.quad p).mulVec x) x := rfl

@[simp]
theorem quadMap_zero {d : ℕ} (ode : QuadraticODE d) : ode.quadMap 0 = 0 := by
  ext p
  simp [quadMap_apply]

/-- The right-hand side vector field $A X + \Phi(X)$ of a quadratic ODE. -/
def rhs {d : ℕ} (ode : QuadraticODE d) (x : Fin d → ℝ) : Fin d → ℝ :=
  ode.lin.mulVec x + ode.quadMap x

/-- Unfolding lemma for `QuadraticODE.rhs`. -/
theorem rhs_def {d : ℕ} (ode : QuadraticODE d) (x : Fin d → ℝ) :
    ode.rhs x = ode.lin.mulVec x + ode.quadMap x := rfl

@[simp, grind =]
theorem rhs_apply {d : ℕ} (ode : QuadraticODE d) (x : Fin d → ℝ) (p : Fin d) :
    ode.rhs x p = (ode.lin.mulVec x) p + ode.quadMap x p := rfl

@[simp]
theorem rhs_zero {d : ℕ} (ode : QuadraticODE d) : ode.rhs 0 = 0 := by
  ext p
  simp [rhs_apply]

/-- The quadratic-nonlinearity bound constant $\mu = d \max_p \|Q_p\|_1$, implemented via
`NNReal` supremum so that $d = 0$ gives $0$. -/
def mu {d : ℕ} (ode : QuadraticODE d) : ℝ :=
  (d : ℝ) *
    ((Finset.univ : Finset (Fin d)).sup fun p ↦ Real.toNNReal (l1MatrixNorm (ode.quad p)) :
      NNReal)

/-- Unfolding lemma for `QuadraticODE.mu`. -/
theorem mu_def {d : ℕ} (ode : QuadraticODE d) :
    ode.mu =
      (d : ℝ) *
        ((Finset.univ : Finset (Fin d)).sup fun p ↦ Real.toNNReal (l1MatrixNorm (ode.quad p)) :
          NNReal) :=
  rfl

/-- Nonnegativity of `QuadraticODE.mu`. -/
theorem mu_nonneg {d : ℕ} (ode : QuadraticODE d) : 0 ≤ ode.mu :=
  mul_nonneg (Nat.cast_nonneg d) (NNReal.coe_nonneg _)

private lemma l1MatrixNorm_quad_le_sup {d : ℕ} (ode : QuadraticODE d) (p : Fin d) :
    l1MatrixNorm (ode.quad p) ≤
      ((Finset.univ : Finset (Fin d)).sup fun q ↦ Real.toNNReal (l1MatrixNorm (ode.quad q)) :
        NNReal) := by
  have hsup : Real.toNNReal (l1MatrixNorm (ode.quad p)) ≤
      (Finset.univ : Finset (Fin d)).sup (fun q ↦ Real.toNNReal (l1MatrixNorm (ode.quad q))) :=
    Finset.le_sup (f := fun q ↦ Real.toNNReal (l1MatrixNorm (ode.quad q))) (Finset.mem_univ p)
  simpa only [Real.coe_toNNReal (l1MatrixNorm (ode.quad p)) (l1MatrixNorm_nonneg _)] using
    (NNReal.coe_le_coe.mpr hsup)

/-- Each scaled quadratic-matrix norm $d \|Q_p\|_1$ is bounded by `ode.mu`. -/
theorem mul_l1MatrixNorm_quad_le_mu {d : ℕ} (ode : QuadraticODE d) (p : Fin d) :
    (d : ℝ) * l1MatrixNorm (ode.quad p) ≤ ode.mu :=
  mul_le_mul_of_nonneg_left (ode.l1MatrixNorm_quad_le_sup p) (Nat.cast_nonneg d)

/-- The sum of the quadratic matrix norms $\sum_p \|Q_p\|_1$ is bounded by `ode.mu`. -/
theorem sum_l1MatrixNorm_quad_le_mu {d : ℕ} (ode : QuadraticODE d) :
    (∑ p : Fin d, l1MatrixNorm (ode.quad p)) ≤ ode.mu := by
  let s : ℝ :=
    ((Finset.univ : Finset (Fin d)).sup fun q ↦ Real.toNNReal (l1MatrixNorm (ode.quad q)) :
      NNReal)
  have hsum : (∑ p : Fin d, l1MatrixNorm (ode.quad p)) ≤ ∑ _p : Fin d, s :=
    Finset.sum_le_sum fun p _ ↦ ode.l1MatrixNorm_quad_le_sup p
  simpa [mu_def, s] using hsum

/-- Exact computation of `ode.mu` from a uniform upper bound $c$ attained by some $Q_p$. -/
theorem mu_eq_of_quad_bounds {d : ℕ} (ode : QuadraticODE d) {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ p : Fin d, l1MatrixNorm (ode.quad p) ≤ c)
    (hex : ∃ p : Fin d, l1MatrixNorm (ode.quad p) = c) :
    ode.mu = (d : ℝ) * c := by
  have hsup :
      ((Finset.univ : Finset (Fin d)).sup fun p ↦ Real.toNNReal (l1MatrixNorm (ode.quad p)) :
        NNReal) = c := by
    apply le_antisymm
    · rw [← Real.coe_toNNReal c hc, NNReal.coe_le_coe, Finset.sup_le_iff]
      intro p _
      exact Real.toNNReal_le_toNNReal (hle p)
    · obtain ⟨p, hp⟩ := hex
      simpa only [hp] using ode.l1MatrixNorm_quad_le_sup p
  rw [mu_def, hsup]

/-- $\ell^1$ quadratic bound $\|\Phi(x)\|_1 \le \mu \|x\|_1^2$. -/
theorem l1VecNorm_quadMap_le {d : ℕ} (ode : QuadraticODE d) (x : Fin d → ℝ) :
    l1VecNorm (ode.quadMap x) ≤ ode.mu * (l1VecNorm x) ^ 2 := by
  calc
    l1VecNorm (ode.quadMap x) = ∑ p : Fin d, |dotProduct ((ode.quad p).mulVec x) x| := rfl
    _ ≤ ∑ p : Fin d, l1MatrixNorm (ode.quad p) * l1VecNorm x * l1VecNorm x :=
      Finset.sum_le_sum fun p _ ↦ abs_dotProduct_mulVec_le (ode.quad p) x x
    _ = (∑ p : Fin d, l1MatrixNorm (ode.quad p)) * (l1VecNorm x) ^ 2 := by
      simp_rw [mul_assoc, ← sq, ← Finset.sum_mul]
    _ ≤ ode.mu * (l1VecNorm x) ^ 2 :=
      mul_le_mul_of_nonneg_right ode.sum_l1MatrixNorm_quad_le_mu (sq_nonneg _)

/-- $\ell^1$ Lipschitz difference bound for `quadMap`. -/
theorem l1VecNorm_quadMap_sub_le {d : ℕ} (ode : QuadraticODE d) (x y : Fin d → ℝ) :
    l1VecNorm (ode.quadMap x - ode.quadMap y) ≤
      ode.mu * (l1VecNorm x + l1VecNorm y) * l1VecNorm (x - y) := by
  have hterm : ∀ p : Fin d, |ode.quadMap x p - ode.quadMap y p| ≤
      l1MatrixNorm (ode.quad p) * (l1VecNorm x + l1VecNorm y) * l1VecNorm (x - y) := by
    intro p
    have hsplit : ode.quadMap x p - ode.quadMap y p =
        dotProduct ((ode.quad p).mulVec (x - y)) x +
          dotProduct ((ode.quad p).mulVec y) (x - y) := by
      simp only [quadMap_apply, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
      ring
    rw [hsplit]
    have h1 := abs_dotProduct_mulVec_le (ode.quad p) (x - y) x
    have h2 := abs_dotProduct_mulVec_le (ode.quad p) y (x - y)
    calc
      |dotProduct ((ode.quad p).mulVec (x - y)) x + dotProduct ((ode.quad p).mulVec y) (x - y)|
          ≤ |dotProduct ((ode.quad p).mulVec (x - y)) x| +
            |dotProduct ((ode.quad p).mulVec y) (x - y)| := abs_add_le _ _
      _ ≤ l1MatrixNorm (ode.quad p) * l1VecNorm (x - y) * l1VecNorm x +
          l1MatrixNorm (ode.quad p) * l1VecNorm y * l1VecNorm (x - y) := add_le_add h1 h2
      _ = l1MatrixNorm (ode.quad p) * (l1VecNorm x + l1VecNorm y) * l1VecNorm (x - y) := by
        ring
  calc
    l1VecNorm (ode.quadMap x - ode.quadMap y)
        = ∑ p : Fin d, |ode.quadMap x p - ode.quadMap y p| := rfl
    _ ≤ ∑ p : Fin d,
          l1MatrixNorm (ode.quad p) * (l1VecNorm x + l1VecNorm y) * l1VecNorm (x - y) :=
      Finset.sum_le_sum fun p _ ↦ hterm p
    _ = (∑ p : Fin d, l1MatrixNorm (ode.quad p)) *
          ((l1VecNorm x + l1VecNorm y) * l1VecNorm (x - y)) := by
      simp_rw [mul_assoc, ← Finset.sum_mul]
    _ ≤ ode.mu * ((l1VecNorm x + l1VecNorm y) * l1VecNorm (x - y)) :=
      mul_le_mul_of_nonneg_right ode.sum_l1MatrixNorm_quad_le_mu
        (mul_nonneg (add_nonneg (l1VecNorm_nonneg x) (l1VecNorm_nonneg y)) (l1VecNorm_nonneg _))
    _ = ode.mu * (l1VecNorm x + l1VecNorm y) * l1VecNorm (x - y) := by ring

/-- $\ell^1$ growth bound for the ODE right-hand side. -/
theorem l1VecNorm_rhs_le {d : ℕ} (ode : QuadraticODE d) (x : Fin d → ℝ) :
    l1VecNorm (ode.rhs x) ≤ l1MatrixNorm ode.lin * l1VecNorm x + ode.mu * (l1VecNorm x) ^ 2 := by
  calc
    l1VecNorm (ode.rhs x) = l1VecNorm (ode.lin.mulVec x + ode.quadMap x) := rfl
    _ ≤ l1VecNorm (ode.lin.mulVec x) + l1VecNorm (ode.quadMap x) := l1VecNorm_add_le _ _
    _ ≤ l1MatrixNorm ode.lin * l1VecNorm x + ode.mu * (l1VecNorm x) ^ 2 :=
      add_le_add (l1VecNorm_mulVec_le ode.lin x) (ode.l1VecNorm_quadMap_le x)

/-- $\ell^1$ Lipschitz difference bound for the ODE right-hand side. -/
theorem l1VecNorm_rhs_sub_le {d : ℕ} (ode : QuadraticODE d) (x y : Fin d → ℝ) :
    l1VecNorm (ode.rhs x - ode.rhs y) ≤
      (l1MatrixNorm ode.lin + ode.mu * (l1VecNorm x + l1VecNorm y)) * l1VecNorm (x - y) := by
  have hsplit : ode.rhs x - ode.rhs y =
      ode.lin.mulVec (x - y) + (ode.quadMap x - ode.quadMap y) := by
    simp only [rhs_def, Matrix.mulVec_sub]
    abel
  rw [hsplit]
  calc
    l1VecNorm (ode.lin.mulVec (x - y) + (ode.quadMap x - ode.quadMap y))
        ≤ l1VecNorm (ode.lin.mulVec (x - y)) + l1VecNorm (ode.quadMap x - ode.quadMap y) :=
      l1VecNorm_add_le _ _
    _ ≤ l1MatrixNorm ode.lin * l1VecNorm (x - y) +
          ode.mu * (l1VecNorm x + l1VecNorm y) * l1VecNorm (x - y) :=
      add_le_add (l1VecNorm_mulVec_le ode.lin (x - y)) (ode.l1VecNorm_quadMap_sub_le x y)
    _ = (l1MatrixNorm ode.lin + ode.mu * (l1VecNorm x + l1VecNorm y)) * l1VecNorm (x - y) := by
      ring

/-- Local Lipschitz continuity of `ode.rhs` on the $\ell^1$ ball `{x | l1VecNorm x ≤ R}`. -/
theorem lipschitzOnWith_rhs_l1Ball {d : ℕ} (ode : QuadraticODE d) (R : ℝ) :
    LipschitzOnWith (Real.toNNReal ((d : ℝ) * (l1MatrixNorm ode.lin + 2 * ode.mu * R)))
      ode.rhs {x : Fin d → ℝ | l1VecNorm x ≤ R} := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  change l1VecNorm x ≤ R at hx
  change l1VecNorm y ≤ R at hy
  have hxy : l1VecNorm x + l1VecNorm y ≤ 2 * R := by linarith
  have hR : 0 ≤ R := (l1VecNorm_nonneg x).trans hx
  have hmu : 0 ≤ ode.mu := ode.mu_nonneg
  have hA : 0 ≤ l1MatrixNorm ode.lin := l1MatrixNorm_nonneg _
  have hnonneg : 0 ≤ l1MatrixNorm ode.lin + 2 * ode.mu * R := by positivity
  have hdist : dist (ode.rhs x) (ode.rhs y) ≤
      (d : ℝ) * (l1MatrixNorm ode.lin + 2 * ode.mu * R) * dist x y := by
    calc
      dist (ode.rhs x) (ode.rhs y) = ‖ode.rhs x - ode.rhs y‖ := dist_eq_norm _ _
      _ ≤ l1VecNorm (ode.rhs x - ode.rhs y) := norm_le_l1VecNorm _
      _ ≤ (l1MatrixNorm ode.lin + ode.mu * (l1VecNorm x + l1VecNorm y)) * l1VecNorm (x - y) :=
        ode.l1VecNorm_rhs_sub_le x y
      _ ≤ (l1MatrixNorm ode.lin + 2 * ode.mu * R) * l1VecNorm (x - y) :=
        mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hxy hmu])
          (l1VecNorm_nonneg _)
      _ ≤ (l1MatrixNorm ode.lin + 2 * ode.mu * R) * ((d : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (l1VecNorm_le_card_mul_norm (x - y)) hnonneg
      _ = (d : ℝ) * (l1MatrixNorm ode.lin + 2 * ode.mu * R) * dist x y := by
        rw [dist_eq_norm]; ring
  exact hdist.trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)

/-- Local Lipschitz continuity of `ode.rhs` on any closed sup-norm ball
`Metric.closedBall (0 : Fin d → ℝ) R`. -/
theorem lipschitzOnWith_rhs_closedBall {d : ℕ} (ode : QuadraticODE d) (R : ℝ) :
    LipschitzOnWith
      (Real.toNNReal ((d : ℝ) * (l1MatrixNorm ode.lin + 2 * (d : ℝ) * ode.mu * R)))
      ode.rhs (Metric.closedBall (0 : Fin d → ℝ) R) := by
  have hsub :
      Metric.closedBall (0 : Fin d → ℝ) R ⊆ {x : Fin d → ℝ | l1VecNorm x ≤ (d : ℝ) * R} := by
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right] at hx
    exact (l1VecNorm_le_card_mul_norm x).trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg d))
  have hlip := (ode.lipschitzOnWith_rhs_l1Ball ((d : ℝ) * R)).mono hsub
  have heq : (d : ℝ) * (l1MatrixNorm ode.lin + 2 * ode.mu * ((d : ℝ) * R)) =
      (d : ℝ) * (l1MatrixNorm ode.lin + 2 * (d : ℝ) * ode.mu * R) := by ring
  simpa only [heq] using hlip

/-- The recursive power-series coefficients $\alpha_i \in \mathbb{R}^d$ for the IVP
$\dot{X} = A X + \Phi(X)$, $X(0) = x_0$. -/
def powerCoeff {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) : ℕ → (Fin d → ℝ)
  | 0 => x₀
  | i + 1 =>
    ((i : ℝ) + 1)⁻¹ •
      (ode.lin.mulVec (powerCoeff ode x₀ i) +
        fun p ↦ ∑ j ∈ (Finset.range (i + 1)).attach,
          dotProduct ((ode.quad p).mulVec (powerCoeff ode x₀ j.1))
            (powerCoeff ode x₀ (i - j.1)))
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_self i
  · have hj := Finset.mem_range.mp j.2
    omega
  · omega

@[simp, grind =]
theorem powerCoeff_zero {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) :
    ode.powerCoeff x₀ 0 = x₀ := by
  simp [powerCoeff]

/-- Step recurrence for `QuadraticODE.powerCoeff` at index `i + 1`. -/
theorem powerCoeff_succ {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) (i : ℕ) :
    ode.powerCoeff x₀ (i + 1) =
      ((i : ℝ) + 1)⁻¹ •
        (ode.lin.mulVec (ode.powerCoeff x₀ i) +
          fun p ↦ ∑ j ∈ Finset.range (i + 1),
            dotProduct ((ode.quad p).mulVec (ode.powerCoeff x₀ j))
              (ode.powerCoeff x₀ (i - j))) := by
  rw [powerCoeff]
  congr 2
  ext p
  exact Finset.sum_attach (Finset.range (i + 1)) fun j ↦
    dotProduct ((ode.quad p).mulVec (ode.powerCoeff x₀ j)) (ode.powerCoeff x₀ (i - j))

/-- Unfolding lemma for `QuadraticODE.powerCoeff`. -/
theorem powerCoeff_def {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) (n : ℕ) :
    ode.powerCoeff x₀ n = match n with
      | 0 => x₀
      | i + 1 =>
        ((i : ℝ) + 1)⁻¹ •
          (ode.lin.mulVec (ode.powerCoeff x₀ i) +
            fun p ↦ ∑ j ∈ Finset.range (i + 1),
              dotProduct ((ode.quad p).mulVec (ode.powerCoeff x₀ j))
                (ode.powerCoeff x₀ (i - j))) := by
  cases n with
  | zero => exact ode.powerCoeff_zero x₀
  | succ i => exact ode.powerCoeff_succ x₀ i

/-- Coordinatewise recurrence for `QuadraticODE.powerCoeff` at index `i + 1`. -/
theorem powerCoeff_succ_apply {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) (i : ℕ)
    (p : Fin d) :
    ode.powerCoeff x₀ (i + 1) p =
      ((i : ℝ) + 1)⁻¹ *
        ((ode.lin.mulVec (ode.powerCoeff x₀ i)) p +
          ∑ j ∈ Finset.range (i + 1),
            dotProduct ((ode.quad p).mulVec (ode.powerCoeff x₀ j))
              (ode.powerCoeff x₀ (i - j))) := by
  rw [ode.powerCoeff_succ]
  rfl

/-- Cleared-denominator recurrence `(i + 1) • α_{i+1} = A α_i + ∑_{j=0}^i (⟨Q_p α_j, α_{i-j}⟩)`. -/
theorem mul_succ_powerCoeff_succ {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) (i : ℕ) :
    ((i : ℝ) + 1) • ode.powerCoeff x₀ (i + 1) =
      ode.lin.mulVec (ode.powerCoeff x₀ i) +
        fun p ↦ ∑ j ∈ Finset.range (i + 1),
          dotProduct ((ode.quad p).mulVec (ode.powerCoeff x₀ j))
            (ode.powerCoeff x₀ (i - j)) := by
  have hpos : (i : ℝ) + 1 ≠ 0 := by positivity
  rw [ode.powerCoeff_succ, smul_smul, mul_inv_cancel₀ hpos, one_smul]

end QuadraticODE

/-- The initial $\ell^1$ norm parameter $h_1(x_0) = \|x_0\|_1$. -/
def h1 {d : ℕ} (x₀ : Fin d → ℝ) : ℝ := l1VecNorm x₀

/-- Unfolding lemma for `h1`. -/
theorem h1_def {d : ℕ} (x₀ : Fin d → ℝ) : h1 x₀ = l1VecNorm x₀ := rfl

/-- Nonnegativity of `h1`. -/
theorem h1_nonneg {d : ℕ} (x₀ : Fin d → ℝ) : 0 ≤ h1 x₀ := l1VecNorm_nonneg x₀

namespace QuadraticODE

/-- The Lozi--Pogonin--Pchelintsev convergence-rate parameter $h_2(x_0)$:
$\mu h_1^2 + (\|A\|_1 + 2\mu) h_1$ when $h_1 > 1$, and $\|A\|_1 + \mu$ otherwise. -/
def h2 {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) : ℝ :=
  if 1 < l1VecNorm x₀ then
    ode.mu * (l1VecNorm x₀) ^ 2 + (l1MatrixNorm ode.lin + 2 * ode.mu) * l1VecNorm x₀
  else
    l1MatrixNorm ode.lin + ode.mu

/-- Unfolding lemma for `QuadraticODE.h2`. -/
theorem h2_def {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) :
    ode.h2 x₀ =
      if 1 < l1VecNorm x₀ then
        ode.mu * (l1VecNorm x₀) ^ 2 + (l1MatrixNorm ode.lin + 2 * ode.mu) * l1VecNorm x₀
      else
        l1MatrixNorm ode.lin + ode.mu :=
  rfl

/-- Explicit branch of `ode.h2` when $1 < \|x_0\|_1$. -/
theorem h2_of_gt_one {d : ℕ} (ode : QuadraticODE d) {x₀ : Fin d → ℝ}
    (hx : 1 < l1VecNorm x₀) :
    ode.h2 x₀ =
      ode.mu * (l1VecNorm x₀) ^ 2 + (l1MatrixNorm ode.lin + 2 * ode.mu) * l1VecNorm x₀ := by
  simp [h2_def, hx]

/-- Explicit branch of `ode.h2` when $\|x_0\|_1 \le 1$. -/
theorem h2_of_le_one {d : ℕ} (ode : QuadraticODE d) {x₀ : Fin d → ℝ}
    (hx : l1VecNorm x₀ ≤ 1) :
    ode.h2 x₀ = l1MatrixNorm ode.lin + ode.mu := by
  simp [h2_def, not_lt.mpr hx]

/-- Nonnegativity of `ode.h2`. -/
theorem h2_nonneg {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) : 0 ≤ ode.h2 x₀ := by
  have hA := l1MatrixNorm_nonneg ode.lin
  have hmu := ode.mu_nonneg
  have hx := l1VecNorm_nonneg x₀
  by_cases h : 1 < l1VecNorm x₀
  · rw [ode.h2_of_gt_one h]; positivity
  · rw [ode.h2_of_le_one (not_lt.mp h)]; positivity

/-- Lower bound $\|A\|_1 + \mu \le h_2(x_0)$ for every initial state $x_0$. -/
theorem l1MatrixNorm_lin_add_mu_le_h2 {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) :
    l1MatrixNorm ode.lin + ode.mu ≤ ode.h2 x₀ := by
  by_cases h : 1 < l1VecNorm x₀
  · rw [ode.h2_of_gt_one h]
    have hA : l1MatrixNorm ode.lin ≤ l1MatrixNorm ode.lin * l1VecNorm x₀ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h.le (l1MatrixNorm_nonneg ode.lin)
    have hmu1 : 0 ≤ ode.mu * (l1VecNorm x₀) ^ 2 := mul_nonneg ode.mu_nonneg (sq_nonneg _)
    have hmu2 : ode.mu ≤ 2 * ode.mu * l1VecNorm x₀ := by
      nlinarith [ode.mu_nonneg, h]
    linarith
  · rw [ode.h2_of_le_one (not_lt.mp h)]

/-- Monotone upper bound on `ode.h2` over the $\ell^1$ ball $\{x_0 \mid \|x_0\|_1 \le R\}$. -/
theorem h2_le_of_l1VecNorm_le {d : ℕ} (ode : QuadraticODE d) {x₀ : Fin d → ℝ} {R : ℝ}
    (hx : l1VecNorm x₀ ≤ R) (hR : 0 ≤ R) :
    ode.h2 x₀ ≤
      max (l1MatrixNorm ode.lin + ode.mu)
        (ode.mu * R ^ 2 + (l1MatrixNorm ode.lin + 2 * ode.mu) * R) := by
  by_cases h : 1 < l1VecNorm x₀
  · rw [ode.h2_of_gt_one h]
    refine le_trans ?_ (le_max_right _ _)
    have hsq : (l1VecNorm x₀) ^ 2 ≤ R ^ 2 := by
      simpa only [sq] using mul_le_mul hx hx (l1VecNorm_nonneg x₀) hR
    have hlin_mu : 0 ≤ l1MatrixNorm ode.lin + 2 * ode.mu :=
      add_nonneg (l1MatrixNorm_nonneg ode.lin) (by linarith [ode.mu_nonneg])
    exact add_le_add (mul_le_mul_of_nonneg_left hsq ode.mu_nonneg)
      (mul_le_mul_of_nonneg_left hx hlin_mu)
  · rw [ode.h2_of_le_one (not_lt.mp h)]
    exact le_max_left _ _

/-- The guaranteed integration step length $\Delta t = (h_2(x_0) + \delta)^{-1}$. -/
def stepLength {d : ℕ} (ode : QuadraticODE d) (δ : ℝ) (x₀ : Fin d → ℝ) : ℝ :=
  (ode.h2 x₀ + δ)⁻¹

/-- Unfolding lemma for `QuadraticODE.stepLength`. -/
theorem stepLength_def {d : ℕ} (ode : QuadraticODE d) (δ : ℝ) (x₀ : Fin d → ℝ) :
    ode.stepLength δ x₀ = (ode.h2 x₀ + δ)⁻¹ := rfl

/-- Positivity of `ode.stepLength δ x₀` for any $\delta > 0$. -/
theorem stepLength_pos {d : ℕ} (ode : QuadraticODE d) {δ : ℝ} (hδ : 0 < δ) (x₀ : Fin d → ℝ) :
    0 < ode.stepLength δ x₀ :=
  inv_pos.mpr (add_pos_of_nonneg_of_pos (ode.h2_nonneg x₀) hδ)

/-- On $\Delta t = (h_2(x_0) + \delta)^{-1}$ with $\delta > 0$, we have $h_2(x_0)\Delta t < 1$. -/
theorem h2_mul_stepLength_lt_one {d : ℕ} (ode : QuadraticODE d) {δ : ℝ} (hδ : 0 < δ)
    (x₀ : Fin d → ℝ) :
    ode.h2 x₀ * ode.stepLength δ x₀ < 1 := by
  have hden : 0 < ode.h2 x₀ + δ := add_pos_of_nonneg_of_pos (ode.h2_nonneg x₀) hδ
  rw [stepLength_def, ← div_eq_mul_inv, div_lt_one hden]
  linarith

/-- Uniform positive lower bound on `ode.stepLength δ x₀` over $\{x_0 \mid \|x_0\|_1 \le R\}$. -/
theorem stepLength_ge_of_l1VecNorm_le {d : ℕ} (ode : QuadraticODE d) {δ R : ℝ} (hδ : 0 < δ)
    {x₀ : Fin d → ℝ} (hx : l1VecNorm x₀ ≤ R) :
    (max (l1MatrixNorm ode.lin + ode.mu)
      (ode.mu * R ^ 2 + (l1MatrixNorm ode.lin + 2 * ode.mu) * R) + δ)⁻¹ ≤
      ode.stepLength δ x₀ := by
  have hR : 0 ≤ R := (l1VecNorm_nonneg x₀).trans hx
  have hden : 0 < ode.h2 x₀ + δ := add_pos_of_nonneg_of_pos (ode.h2_nonneg x₀) hδ
  rw [stepLength_def, inv_le_inv₀]
  · exact add_le_add_left (ode.h2_le_of_l1VecNorm_le hx hR) δ
  · have hA : 0 ≤ l1MatrixNorm ode.lin + ode.mu :=
      add_nonneg (l1MatrixNorm_nonneg _) ode.mu_nonneg
    exact add_pos_of_nonneg_of_pos (le_max_of_le_left hA) hδ
  · exact hden

/-- The degree-$(N-1)$ power-series partial sum $\sum_{i=0}^{N-1} t^i \alpha_i$. -/
def partialSum {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) (N : ℕ) (t : ℝ) : Fin d → ℝ :=
  ∑ i ∈ Finset.range N, (t ^ i) • ode.powerCoeff x₀ i

/-- Unfolding lemma for `QuadraticODE.partialSum`. -/
theorem partialSum_def {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) (N : ℕ) (t : ℝ) :
    ode.partialSum x₀ N t = ∑ i ∈ Finset.range N, (t ^ i) • ode.powerCoeff x₀ i := rfl

@[simp]
theorem partialSum_zero {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) (t : ℝ) :
    ode.partialSum x₀ 0 t = 0 := by
  simp [partialSum_def]

/-- Inductive step for `QuadraticODE.partialSum`. -/
theorem partialSum_succ {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) (N : ℕ) (t : ℝ) :
    ode.partialSum x₀ (N + 1) t =
      ode.partialSum x₀ N t + (t ^ N) • ode.powerCoeff x₀ N := by
  simp [partialSum_def, Finset.sum_range_succ]

/-- Coordinate evaluation of `QuadraticODE.partialSum`. -/
theorem partialSum_apply {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) (N : ℕ) (t : ℝ)
    (p : Fin d) :
    ode.partialSum x₀ N t p = ∑ i ∈ Finset.range N, ode.powerCoeff x₀ i p * t ^ i := by
  simp [partialSum_def, Finset.sum_apply, smul_eq_mul, mul_comm]

/-- Evaluation of any nonempty `partialSum` at $t = 0$ returns the initial condition $x_0$. -/
theorem partialSum_at_zero {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) {N : ℕ}
    (hN : 0 < N) :
    ode.partialSum x₀ N 0 = x₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [partialSum_def, Finset.sum_range_succ']
  simp

@[simp]
theorem partialSum_succ_at_zero {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) (N : ℕ) :
    ode.partialSum x₀ (N + 1) 0 = x₀ :=
  ode.partialSum_at_zero x₀ (Nat.succ_pos N)

/-- The infinite power-series sum $X(t) = \bigl(\sum_{i=0}^\infty \alpha_{i,p} t^i\bigr)_p$. -/
def seriesSum {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  fun p ↦ ∑' i : ℕ, ode.powerCoeff x₀ i p * t ^ i

/-- Unfolding lemma for `QuadraticODE.seriesSum`. -/
theorem seriesSum_def {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) (t : ℝ) :
    ode.seriesSum x₀ t = fun p ↦ ∑' i : ℕ, ode.powerCoeff x₀ i p * t ^ i := rfl

/-- Coordinate evaluation of `QuadraticODE.seriesSum`. -/
theorem seriesSum_apply {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) (t : ℝ) (p : Fin d) :
    ode.seriesSum x₀ t p = ∑' i : ℕ, ode.powerCoeff x₀ i p * t ^ i := rfl

@[simp, grind =]
theorem seriesSum_zero {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ) :
    ode.seriesSum x₀ 0 = x₀ := by
  ext p
  rw [seriesSum_apply]
  have hzero : (fun i : ℕ ↦ ode.powerCoeff x₀ i p * (0 : ℝ) ^ i) =
      fun i : ℕ ↦ if i = 0 then x₀ p else 0 := by
    ext i
    cases i <;> simp
  rw [hzero, tsum_ite_eq]

end QuadraticODE

end QuadraticODEDefs

end Papers.arxiv_2011_10664
