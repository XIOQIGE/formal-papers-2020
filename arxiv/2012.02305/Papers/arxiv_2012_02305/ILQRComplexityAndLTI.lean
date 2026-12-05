module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhe Huang, Boris Kramer, "Balanced
   Reduced-Order Models for Iterative Nonlinear Control of Large-Scale Systems",
   arXiv:2012.02305 (v1), https://arxiv.org/abs/2012.02305, DOI:
   https://doi.org/10.1109/LCSYS.2020.3042835. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02305.NonlinearControl
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Computational Complexity of iLQR and One-Iteration Convergence on DT-LTI Systems

Formalizes Section II.C of Huang and Kramer (`arXiv:2012.02305v1`), establishing:

1. **Per-iteration complexity (Proposition 1)**: Exact operation counts for the three portions of
   one iLQR iteration (linearization, backward Riccati/costate pass, and forward rollout/cost pass)
   parameterized by matrix-multiplication and matrix-inversion cost models, together with explicit
   polynomial and Landau $\mathcal{O}(N(n^\omega + m^\omega))$ bounds for any exponent
   $\omega \ge 2$, specialized to $\omega = 2.4$ (Coppersmith–Winograd) and $\omega = 3$
   (classical arithmetic).
2. **One-iteration convergence on DT-LTI systems (Proposition 2)**: For any discrete-time LTI
   system $x_{k+1} = A x_k + B u_k$ with $Q, Q_f \succeq 0$ and $R \succ 0$, one iLQR iteration
   from an arbitrary nominal control yields the exact finite-horizon optimal LQT/LQR control, all
   subsequent iterates remain stationary with $\delta u_k = 0$, the resulting cost globally
   minimizes `ilqrCost`, and Algorithm 1's relative-cost stopping criterion holds at $l = 2$ for
   every $\mathrm{tol} \ge 0$.

All proofs use standard Lean axioms only.

## Main declarations

- `Papers.arxiv_2012_02305.ilqrAnalyticJacCalls`,
  `Papers.arxiv_2012_02305.ilqrFiniteDiffJacCalls`,
  `Papers.arxiv_2012_02305.ilqrFiniteDiffTotalDynCalls`: linearization call counts.
- `Papers.arxiv_2012_02305.ilqrBackwardStageCost`,
  `Papers.arxiv_2012_02305.ilqrBackwardPassCost`,
  `Papers.arxiv_2012_02305.ilqrForwardStageCost`,
  `Papers.arxiv_2012_02305.ilqrForwardPassCost`,
  `Papers.arxiv_2012_02305.ilqrBackForwardCost`,
  `Papers.arxiv_2012_02305.ilqrIterationCost`: exact per-iteration operation cost models.
- `Papers.arxiv_2012_02305.ilqrBackForwardCost_le`,
  `Papers.arxiv_2012_02305.ilqrBackForwardCost_le_coppersmithWinograd`,
  `Papers.arxiv_2012_02305.ilqrIterationCost_le`,
  `Papers.arxiv_2012_02305.ilqrIterationCost_le_coppersmithWinograd`,
  `Papers.arxiv_2012_02305.ilqrBackForwardCost_isBigO`,
  `Papers.arxiv_2012_02305.ilqrIterationCost_isBigO_coppersmithWinograd`: Proposition 1 bounds.
- `Papers.arxiv_2012_02305.ilqrIter_linear_one_eq_lqtOptimalControl`,
  `Papers.arxiv_2012_02305.ilqrIter_linear_one_zero_eq_lqrOptimalControl`,
  `Papers.arxiv_2012_02305.ilqrIter_linear_succ_eq_one`,
  `Papers.arxiv_2012_02305.ilqrDeltaU_linear_iter_one_eq_zero`,
  `Papers.arxiv_2012_02305.ilqrCost_linear_iter_one_le`,
  `Papers.arxiv_2012_02305.ilqrWhileConvergesAt_linear_two`: Proposition 2 theorems.
- `Papers.arxiv_2012_02305.dtLtiFinTwoNonvacuityWitness`: non-vacuity witness on a controllable
  `Fin 2` discrete-time double integrator with strictly positive optimal cost.

## Source correspondence

Corresponds to `Yuang-Kramer-balanced-model-reduction-iterative-linear-quadratic-regulator-2020.tex`
(`arXiv:2012.02305v1`):
- Section II.C: linearization analysis, Proposition 1, and Proposition 2 (DT-LTI one-iteration
  convergence).
-/

public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2012_02305

/-! ### 1. Per-Iteration Computational Complexity (Section II.C, Proposition 1) -/

section Complexity

section OperationCounts

/-- Number of analytic Jacobian evaluations `(A_k, B_k)` per iLQR iteration over horizon $N$. -/
def ilqrAnalyticJacCalls (N : ℕ) : ℕ := N

/-- Definitional expansion of `ilqrAnalyticJacCalls`. -/
theorem ilqrAnalyticJacCalls_def (N : ℕ) : ilqrAnalyticJacCalls N = N := by rfl

/-- Number of evaluations of $f(x_k, u_k)$ required to approximate the Jacobians $(A_k, B_k)$
by finite differences across $N$ stages for state dimension $n$ and control dimension $m$. -/
def ilqrFiniteDiffJacCalls (N n m : ℕ) : ℕ := N * (n + m)

/-- Definitional expansion of `ilqrFiniteDiffJacCalls`. -/
theorem ilqrFiniteDiffJacCalls_def (N n m : ℕ) :
    ilqrFiniteDiffJacCalls N n m = N * (n + m) := by rfl

/-- Total evaluations of $f(x_k, u_k)$ per iteration when Jacobians are approximated by finite
differences ($N(n + m)$ perturbation calls plus $N$ forward rollout calls). -/
def ilqrFiniteDiffTotalDynCalls (N n m : ℕ) : ℕ := ilqrFiniteDiffJacCalls N n m + N

/-- Definitional expansion of `ilqrFiniteDiffTotalDynCalls`. -/
theorem ilqrFiniteDiffTotalDynCalls_def (N n m : ℕ) :
    ilqrFiniteDiffTotalDynCalls N n m = ilqrFiniteDiffJacCalls N n m + N := by rfl

/-- Closed form $N(n + m + 1)$ for total dynamics evaluations under finite-difference
linearization. -/
theorem ilqrFiniteDiffTotalDynCalls_eq (N n m : ℕ) :
    ilqrFiniteDiffTotalDynCalls N n m = N * (n + m + 1) := by
  rw [ilqrFiniteDiffTotalDynCalls_def, ilqrFiniteDiffJacCalls_def]
  ring

/-- Scalar FLOP count for entrywise addition or subtraction of two $a \times b$ matrices. -/
def matAddFlops (a b : ℕ) : ℝ := (a : ℝ) * (b : ℝ)

/-- Definitional expansion of `matAddFlops`. -/
theorem matAddFlops_def (a b : ℕ) : matAddFlops a b = (a : ℝ) * (b : ℝ) := by rfl

/-- Scalar FLOP count for multiplying an $a \times b$ matrix by a vector of length $b$. -/
def matVecFlops (a b : ℕ) : ℝ := 2 * (a : ℝ) * (b : ℝ)

/-- Definitional expansion of `matVecFlops`. -/
theorem matVecFlops_def (a b : ℕ) : matVecFlops a b = 2 * (a : ℝ) * (b : ℝ) := by rfl

/-- Scalar FLOP count for vector addition, subtraction, or negation of length $a$. -/
def vecOpFlops (a : ℕ) : ℝ := (a : ℝ)

/-- Definitional expansion of `vecOpFlops`. -/
theorem vecOpFlops_def (a : ℕ) : vecOpFlops a = (a : ℝ) := by rfl

/-- Scalar FLOP count for the inner product of two vectors of length $a$. -/
def dotFlops (a : ℕ) : ℝ := 2 * (a : ℝ)

/-- Definitional expansion of `dotFlops`. -/
theorem dotFlops_def (a : ℕ) : dotFlops a = 2 * (a : ℝ) := by rfl

/-- Classical schoolbook FLOP count $2abc$ for multiplying an $a \times b$ matrix by a
$b \times c$ matrix. -/
def classicalMulCost (a b c : ℕ) : ℝ := 2 * (a : ℝ) * (b : ℝ) * (c : ℝ)

/-- Definitional expansion of `classicalMulCost`. -/
theorem classicalMulCost_def (a b c : ℕ) :
    classicalMulCost a b c = 2 * (a : ℝ) * (b : ℝ) * (c : ℝ) := by rfl

/-- Operation cost of initializing the terminal costate $v_N = Q_f (x_N - x^*)$. -/
def ilqrBackwardTerminalCost (n : ℕ) : ℝ :=
  vecOpFlops n + matVecFlops n n

/-- Definitional expansion of `ilqrBackwardTerminalCost`. -/
theorem ilqrBackwardTerminalCost_def (n : ℕ) :
    ilqrBackwardTerminalCost n = vecOpFlops n + matVecFlops n n := by rfl

/-- Operation cost of one stage of the iLQR backward pass (computing $K_k$, $K_k^v$, $K_k^u$,
$S_k$, and $v_k$ for state dimension $n$ and control dimension $m$). -/
def ilqrBackwardStageCost (mulCost : ℕ → ℕ → ℕ → ℝ) (invCost : ℕ → ℝ) (n m : ℕ) : ℝ :=
  -- Hessian H_k = B_k^T S_{k+1} B_k + R and its m x m inverse
  mulCost m n n + mulCost m n m + matAddFlops m m + invCost m +
  -- State feedback gain K_k = H_k^{-1} (B_k^T S_{k+1}) A_k
  mulCost m n n + mulCost m m n +
  -- Costate and nominal control gains K_k^v = H_k^{-1} B_k^T, K_k^u = H_k^{-1} R
  mulCost m m n + mulCost m m m +
  -- Riccati update S_k = A_k^T S_{k+1} (A_k - B_k K_k) + Q
  mulCost n m n + matAddFlops n n + mulCost n n n + mulCost n n n + matAddFlops n n +
  -- Costate update v_k = (A_k - B_k K_k)^T v_{k+1} - K_k^T (R u_k) + Q x_k
  matVecFlops n n + matVecFlops m m + matVecFlops n m + matVecFlops n n + 2 * vecOpFlops n

/-- Definitional expansion of `ilqrBackwardStageCost`. -/
theorem ilqrBackwardStageCost_def (mulCost : ℕ → ℕ → ℕ → ℝ) (invCost : ℕ → ℝ) (n m : ℕ) :
    ilqrBackwardStageCost mulCost invCost n m =
      mulCost m n n + mulCost m n m + matAddFlops m m + invCost m +
      mulCost m n n + mulCost m m n +
      mulCost m m n + mulCost m m m +
      mulCost n m n + matAddFlops n n + mulCost n n n + mulCost n n n + matAddFlops n n +
      matVecFlops n n + matVecFlops m m + matVecFlops n m + matVecFlops n n +
      2 * vecOpFlops n := by rfl

/-- Total operation cost of the iLQR backward pass over $N$ stages plus terminal costate. -/
def ilqrBackwardPassCost (mulCost : ℕ → ℕ → ℕ → ℝ) (invCost : ℕ → ℝ) (N n m : ℕ) : ℝ :=
  ilqrBackwardTerminalCost n + (N : ℝ) * ilqrBackwardStageCost mulCost invCost n m

/-- Definitional expansion of `ilqrBackwardPassCost`. -/
theorem ilqrBackwardPassCost_def (mulCost : ℕ → ℕ → ℕ → ℝ) (invCost : ℕ → ℝ) (N n m : ℕ) :
    ilqrBackwardPassCost mulCost invCost N n m =
      ilqrBackwardTerminalCost n + (N : ℝ) * ilqrBackwardStageCost mulCost invCost n m := by rfl

/-- Operation cost of one stage of the iLQR forward pass (computing $\delta u_k$,
$u_k + \delta u_k$, $\delta x_{k+1}$, and stage quadratic cost $x_k^\top Q x_k + u_k^\top R u_k$,
excluding the dynamics call $f(x_k, u_k)$). -/
def ilqrForwardStageCost (n m : ℕ) : ℝ :=
  -- Control increment δu_k = -K_k δx_k - K_k^v v_{k+1} - K_k^u u_k
  2 * matVecFlops m n + matVecFlops m m + 3 * vecOpFlops m +
  -- Control update u_k + δu_k and state deviation δx_{k+1}
  vecOpFlops m + vecOpFlops n +
  -- Stage cost x_k^T Q x_k + u_k^T R u_k and accumulation
  matVecFlops n n + dotFlops n + matVecFlops m m + dotFlops m + 2

/-- Definitional expansion of `ilqrForwardStageCost`. -/
theorem ilqrForwardStageCost_def (n m : ℕ) :
    ilqrForwardStageCost n m =
      2 * matVecFlops m n + matVecFlops m m + 3 * vecOpFlops m +
      vecOpFlops m + vecOpFlops n +
      matVecFlops n n + dotFlops n + matVecFlops m m + dotFlops m + 2 := by rfl

/-- Operation cost of the terminal quadratic cost $(x_N - x^*)^\top Q_f (x_N - x^*)$. -/
def ilqrForwardTerminalCost (n : ℕ) : ℝ :=
  vecOpFlops n + matVecFlops n n + dotFlops n + 1

/-- Definitional expansion of `ilqrForwardTerminalCost`. -/
theorem ilqrForwardTerminalCost_def (n : ℕ) :
    ilqrForwardTerminalCost n = vecOpFlops n + matVecFlops n n + dotFlops n + 1 := by rfl

/-- Total operation cost of the iLQR forward pass over $N$ stages plus terminal cost,
excluding dynamics evaluations. -/
def ilqrForwardPassCost (N n m : ℕ) : ℝ :=
  (N : ℝ) * ilqrForwardStageCost n m + ilqrForwardTerminalCost n

/-- Definitional expansion of `ilqrForwardPassCost`. -/
theorem ilqrForwardPassCost_def (N n m : ℕ) :
    ilqrForwardPassCost N n m =
      (N : ℝ) * ilqrForwardStageCost n m + ilqrForwardTerminalCost n := by rfl

/-- Combined operation cost of the backward and forward passes of one iLQR iteration. -/
def ilqrBackForwardCost (mulCost : ℕ → ℕ → ℕ → ℝ) (invCost : ℕ → ℝ) (N n m : ℕ) : ℝ :=
  ilqrBackwardPassCost mulCost invCost N n m + ilqrForwardPassCost N n m

/-- Definitional expansion of `ilqrBackForwardCost`. -/
theorem ilqrBackForwardCost_def (mulCost : ℕ → ℕ → ℕ → ℝ) (invCost : ℕ → ℝ) (N n m : ℕ) :
    ilqrBackForwardCost mulCost invCost N n m =
      ilqrBackwardPassCost mulCost invCost N n m + ilqrForwardPassCost N n m := by rfl

/-- Total operation cost of all three portions of one iLQR iteration given per-step Jacobian
evaluation cost `jacCost` and dynamics rollout cost `dynCost`. -/
def ilqrIterationCost (jacCost dynCost : ℕ → ℕ → ℝ) (mulCost : ℕ → ℕ → ℕ → ℝ)
    (invCost : ℕ → ℝ) (N n m : ℕ) : ℝ :=
  (N : ℝ) * jacCost n m + (N : ℝ) * dynCost n m + ilqrBackForwardCost mulCost invCost N n m

/-- Definitional expansion of `ilqrIterationCost`. -/
theorem ilqrIterationCost_def (jacCost dynCost : ℕ → ℕ → ℝ) (mulCost : ℕ → ℕ → ℕ → ℝ)
    (invCost : ℕ → ℝ) (N n m : ℕ) :
    ilqrIterationCost jacCost dynCost mulCost invCost N n m =
      (N : ℝ) * jacCost n m + (N : ℝ) * dynCost n m +
        ilqrBackForwardCost mulCost invCost N n m := by rfl

/-- Filter of positive problem dimensions $(N, n, m)$ with $N, n, m \ge 1$. -/
def ilqrDimFilter : Filter (ℕ × ℕ × ℕ) :=
  Filter.principal {p : ℕ × ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2}

/-- Definitional expansion of `ilqrDimFilter`. -/
theorem ilqrDimFilter_def :
    ilqrDimFilter =
      Filter.principal {p : ℕ × ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2} := by rfl

end OperationCounts

section ComplexityBounds

private lemma nat_cast_sq_le_rpow {k : ℕ} {ω : ℝ} (hk : 1 ≤ k) (hω : 2 ≤ ω) :
    ((k : ℝ) ^ 2) ≤ (k : ℝ) ^ ω := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  calc
    (k : ℝ) ^ 2 = (k : ℝ) ^ (2 : ℝ) := by norm_cast
    _ ≤ (k : ℝ) ^ ω := Real.rpow_le_rpow_of_exponent_le hk1 hω

private lemma max_rpow_le_add_rpow {a b : ℕ} {ω : ℝ} :
    ((max a b : ℕ) : ℝ) ^ ω ≤ (a : ℝ) ^ ω + (b : ℝ) ^ ω := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]
    linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) a) ω]
  · rw [max_eq_left hba]
    linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) b) ω]

private lemma mulCost_bound_of_mem {mulCost : ℕ → ℕ → ℕ → ℝ} {C_mul ω : ℝ}
    (hC : 0 ≤ C_mul) (hω : 0 ≤ ω)
    (hmul : ∀ a b c, mulCost a b c ≤ C_mul * ((max a (max b c) : ℕ) : ℝ) ^ ω)
    {n m a b c : ℕ} (ha : a ≤ max n m) (hb : b ≤ max n m) (hc : c ≤ max n m) :
    mulCost a b c ≤ C_mul * ((n : ℝ) ^ ω + (m : ℝ) ^ ω) := by
  have hmax_le : max a (max b c) ≤ max n m := max_le ha (max_le hb hc)
  have hpow : ((max a (max b c) : ℕ) : ℝ) ^ ω ≤ ((max n m : ℕ) : ℝ) ^ ω :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmax_le) hω
  calc
    mulCost a b c ≤ C_mul * ((max a (max b c) : ℕ) : ℝ) ^ ω := hmul a b c
    _ ≤ C_mul * ((max n m : ℕ) : ℝ) ^ ω := mul_le_mul_of_nonneg_left hpow hC
    _ ≤ C_mul * ((n : ℝ) ^ ω + (m : ℝ) ^ ω) :=
      mul_le_mul_of_nonneg_left max_rpow_le_add_rpow hC

/-- Classical matrix multiplication satisfies the cubic complexity hypothesis with $C = 2$ and
$\omega = 3$. -/
theorem classicalMulCost_le (a b c : ℕ) :
    classicalMulCost a b c ≤ 2 * ((max a (max b c) : ℕ) : ℝ) ^ (3 : ℝ) := by
  rw [classicalMulCost_def]
  have hM0 : (0 : ℝ) ≤ (max a (max b c) : ℕ) := Nat.cast_nonneg _
  have ha : (a : ℝ) ≤ (max a (max b c) : ℕ) := by exact_mod_cast le_max_left a (max b c)
  have hb : (b : ℝ) ≤ (max a (max b c) : ℕ) := by
    exact_mod_cast le_trans (le_max_left b c) (le_max_right a (max b c))
  have hc : (c : ℝ) ≤ (max a (max b c) : ℕ) := by
    exact_mod_cast le_trans (le_max_right b c) (le_max_right a (max b c))
  have hpow : ((max a (max b c) : ℕ) : ℝ) ^ (3 : ℝ) = ((max a (max b c) : ℕ) : ℝ) ^ 3 := by
    norm_cast
  rw [hpow]
  have hab : (a : ℝ) * (b : ℝ) ≤ ((max a (max b c) : ℕ) : ℝ) * ((max a (max b c) : ℕ) : ℝ) :=
    mul_le_mul ha hb (Nat.cast_nonneg b) hM0
  have habc : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ ((max a (max b c) : ℕ) : ℝ) ^ 3 := by
    calc
      (a : ℝ) * (b : ℝ) * (c : ℝ)
        ≤ (((max a (max b c) : ℕ) : ℝ) * ((max a (max b c) : ℕ) : ℝ)) *
            ((max a (max b c) : ℕ) : ℝ) :=
          mul_le_mul hab hc (Nat.cast_nonneg c) (mul_nonneg hM0 hM0)
      _ = ((max a (max b c) : ℕ) : ℝ) ^ 3 := by ring
  linarith

/-- Nonnegativity of `ilqrBackForwardCost` whenever matrix multiplication and inversion costs are
nonnegative. -/
theorem ilqrBackForwardCost_nonneg {mulCost : ℕ → ℕ → ℕ → ℝ} {invCost : ℕ → ℝ}
    (hmul : ∀ a b c, 0 ≤ mulCost a b c) (hinv : ∀ d, 0 ≤ invCost d) (N n m : ℕ) :
    0 ≤ ilqrBackForwardCost mulCost invCost N n m := by
  rw [ilqrBackForwardCost_def, ilqrBackwardPassCost_def, ilqrBackwardTerminalCost_def,
    ilqrBackwardStageCost_def, ilqrForwardPassCost_def, ilqrForwardStageCost_def,
    ilqrForwardTerminalCost_def]
  simp only [matAddFlops_def, matVecFlops_def, vecOpFlops_def, dotFlops_def]
  have h1 := hmul m n n
  have h2 := hmul m n m
  have h3 := hmul m m n
  have h4 := hmul m m m
  have h5 := hmul n m n
  have h6 := hmul n n n
  have h7 := hinv m
  positivity

/-- Nonnegativity of `ilqrIterationCost` under nonnegative component cost models. -/
theorem ilqrIterationCost_nonneg {jacCost dynCost : ℕ → ℕ → ℝ} {mulCost : ℕ → ℕ → ℕ → ℝ}
    {invCost : ℕ → ℝ} (hjac : ∀ n m, 0 ≤ jacCost n m) (hdyn : ∀ n m, 0 ≤ dynCost n m)
    (hmul : ∀ a b c, 0 ≤ mulCost a b c) (hinv : ∀ d, 0 ≤ invCost d) (N n m : ℕ) :
    0 ≤ ilqrIterationCost jacCost dynCost mulCost invCost N n m := by
  rw [ilqrIterationCost_def]
  have hbf := ilqrBackForwardCost_nonneg hmul hinv N n m
  have hj := hjac n m
  have hd := hdyn n m
  positivity

/-- General explicit polynomial complexity bound for the backward and forward passes of one iLQR
iteration under any matrix multiplication and inversion exponent $\omega \ge 2$. -/
theorem ilqrBackForwardCost_le {mulCost : ℕ → ℕ → ℕ → ℝ} {invCost : ℕ → ℝ}
    {C_mul C_inv ω : ℝ} (hCmul : 0 ≤ C_mul) (hCinv : 0 ≤ C_inv) (hω : 2 ≤ ω)
    (hmul : ∀ a b c, mulCost a b c ≤ C_mul * ((max a (max b c) : ℕ) : ℝ) ^ ω)
    (hinv : ∀ d, invCost d ≤ C_inv * (d : ℝ) ^ ω)
    {N n m : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ilqrBackForwardCost mulCost invCost N n m ≤
      (9 * C_mul + C_inv + 26) * (N : ℝ) * ((n : ℝ) ^ ω + (m : ℝ) ^ ω) := by
  have hω0 : 0 ≤ ω := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by linarith
  set P : ℝ := (n : ℝ) ^ ω + (m : ℝ) ^ ω
  have hn_sq : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ ω := nat_cast_sq_le_rpow hn hω
  have hm_sq : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ ω := nat_cast_sq_le_rpow hm hω
  have hP_nonneg : 0 ≤ P := add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) ω)
    (Real.rpow_nonneg (Nat.cast_nonneg m) ω)
  have hle_n : n ≤ max n m := le_max_left n m
  have hle_m : m ≤ max n m := le_max_right n m
  have hm_mnn : mulCost m n n ≤ C_mul * P :=
    mulCost_bound_of_mem hCmul hω0 hmul hle_m hle_n hle_n
  have hm_mnm : mulCost m n m ≤ C_mul * P :=
    mulCost_bound_of_mem hCmul hω0 hmul hle_m hle_n hle_m
  have hm_mmn : mulCost m m n ≤ C_mul * P :=
    mulCost_bound_of_mem hCmul hω0 hmul hle_m hle_m hle_n
  have hm_mmm : mulCost m m m ≤ C_mul * P :=
    mulCost_bound_of_mem hCmul hω0 hmul hle_m hle_m hle_m
  have hm_nmn : mulCost n m n ≤ C_mul * P :=
    mulCost_bound_of_mem hCmul hω0 hmul hle_n hle_m hle_n
  have hm_nnn : mulCost n n n ≤ C_mul * P :=
    mulCost_bound_of_mem hCmul hω0 hmul hle_n hle_n hle_n
  have hinv_m : invCost m ≤ C_inv * P := by
    calc
      invCost m ≤ C_inv * (m : ℝ) ^ ω := hinv m
      _ ≤ C_inv * P := by
        refine mul_le_mul_of_nonneg_left ?_ hCinv
        linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) ω]
  have hstage : ilqrBackwardStageCost mulCost invCost n m + ilqrForwardStageCost n m ≤
      (9 * C_mul + C_inv + 17) * P := by
    rw [ilqrBackwardStageCost_def, ilqrForwardStageCost_def]
    simp only [matAddFlops_def, matVecFlops_def, vecOpFlops_def, dotFlops_def]
    have hquad :
        (m : ℝ) * (m : ℝ) + (n : ℝ) * (n : ℝ) + (n : ℝ) * (n : ℝ) +
          2 * (n : ℝ) * (n : ℝ) + 2 * (m : ℝ) * (m : ℝ) + 2 * (n : ℝ) * (m : ℝ) +
          2 * (n : ℝ) * (n : ℝ) + 2 * (n : ℝ) +
          (2 * (2 * (m : ℝ) * (n : ℝ)) + 2 * (m : ℝ) * (m : ℝ) + 3 * (m : ℝ) +
            (m : ℝ) + (n : ℝ) + 2 * (n : ℝ) * (n : ℝ) + 2 * (n : ℝ) +
            2 * (m : ℝ) * (m : ℝ) + 2 * (m : ℝ) + 2) ≤
          17 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) := by
      nlinarith [sq_nonneg ((n : ℝ) - (m : ℝ)), sq_nonneg ((n : ℝ) - 1),
        sq_nonneg ((m : ℝ) - 1)]
    have hquadP : 17 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) ≤ 17 * P := by
      dsimp only [P]
      linarith
    linarith
  have hterm : ilqrBackwardTerminalCost n + ilqrForwardTerminalCost n ≤ 9 * P := by
    rw [ilqrBackwardTerminalCost_def, ilqrForwardTerminalCost_def]
    simp only [matVecFlops_def, vecOpFlops_def, dotFlops_def]
    have htn : (n : ℝ) + 2 * (n : ℝ) * (n : ℝ) + ((n : ℝ) + 2 * (n : ℝ) * (n : ℝ) +
        2 * (n : ℝ) + 1) ≤ 9 * (n : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) ^ ω := Real.rpow_nonneg (Nat.cast_nonneg m) ω
    dsimp only [P]
    linarith
  have htermN : ilqrBackwardTerminalCost n + ilqrForwardTerminalCost n ≤ 9 * (N : ℝ) * P := by
    calc
      ilqrBackwardTerminalCost n + ilqrForwardTerminalCost n ≤ 9 * P := hterm
      _ = 9 * 1 * P := by ring
      _ ≤ 9 * (N : ℝ) * P := by
        nlinarith
  rw [ilqrBackForwardCost_def, ilqrBackwardPassCost_def, ilqrForwardPassCost_def]
  have hstageN :
      (N : ℝ) * (ilqrBackwardStageCost mulCost invCost n m + ilqrForwardStageCost n m) ≤
        (N : ℝ) * ((9 * C_mul + C_inv + 17) * P) :=
    mul_le_mul_of_nonneg_left hstage hN0
  linarith

/-- Specialization of `ilqrBackForwardCost_le` to $\omega = 2.4$
(Coppersmith–Winograd exponent $< 2.376 \le 2.4$). -/
theorem ilqrBackForwardCost_le_coppersmithWinograd {mulCost : ℕ → ℕ → ℕ → ℝ} {invCost : ℕ → ℝ}
    {C_mul C_inv : ℝ} (hCmul : 0 ≤ C_mul) (hCinv : 0 ≤ C_inv)
    (hmul : ∀ a b c, mulCost a b c ≤ C_mul * ((max a (max b c) : ℕ) : ℝ) ^ (2.4 : ℝ))
    (hinv : ∀ d, invCost d ≤ C_inv * (d : ℝ) ^ (2.4 : ℝ))
    {N n m : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ilqrBackForwardCost mulCost invCost N n m ≤
      (9 * C_mul + C_inv + 26) * (N : ℝ) * ((n : ℝ) ^ (2.4 : ℝ) + (m : ℝ) ^ (2.4 : ℝ)) :=
  ilqrBackForwardCost_le hCmul hCinv (by norm_num : (2 : ℝ) ≤ (2.4 : ℝ)) hmul hinv hN hn hm

/-- Classical cubic-arithmetic specialization ($\omega = 3$) of `ilqrBackForwardCost_le` using
`classicalMulCost`. -/
theorem ilqrBackForwardCost_le_classical {invCost : ℕ → ℝ} {C_inv : ℝ} (hCinv : 0 ≤ C_inv)
    (hinv : ∀ d, invCost d ≤ C_inv * (d : ℝ) ^ (3 : ℝ))
    {N n m : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ilqrBackForwardCost classicalMulCost invCost N n m ≤
      (C_inv + 44) * (N : ℝ) * ((n : ℝ) ^ (3 : ℝ) + (m : ℝ) ^ (3 : ℝ)) := by
  have h := ilqrBackForwardCost_le (by norm_num : (0 : ℝ) ≤ 2) hCinv
    (by norm_num : (2 : ℝ) ≤ 3) classicalMulCost_le hinv hN hn hm
  linarith

/-- Full per-iteration complexity bound when analytic Jacobian and dynamics evaluation costs per
stage satisfy $\mathcal{O}(n^\omega + m^\omega)$ with $\omega \ge 2$. -/
theorem ilqrIterationCost_le {jacCost dynCost : ℕ → ℕ → ℝ} {mulCost : ℕ → ℕ → ℕ → ℝ}
    {invCost : ℕ → ℝ} {C_jac C_dyn C_mul C_inv ω : ℝ}
    (hCmul : 0 ≤ C_mul) (hCinv : 0 ≤ C_inv) (hω : 2 ≤ ω)
    (hjac : ∀ n m, 1 ≤ n → 1 ≤ m → jacCost n m ≤ C_jac * ((n : ℝ) ^ ω + (m : ℝ) ^ ω))
    (hdyn : ∀ n m, 1 ≤ n → 1 ≤ m → dynCost n m ≤ C_dyn * ((n : ℝ) ^ ω + (m : ℝ) ^ ω))
    (hmul : ∀ a b c, mulCost a b c ≤ C_mul * ((max a (max b c) : ℕ) : ℝ) ^ ω)
    (hinv : ∀ d, invCost d ≤ C_inv * (d : ℝ) ^ ω)
    {N n m : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ilqrIterationCost jacCost dynCost mulCost invCost N n m ≤
      (C_jac + C_dyn + 9 * C_mul + C_inv + 26) * (N : ℝ) * ((n : ℝ) ^ ω + (m : ℝ) ^ ω) := by
  rw [ilqrIterationCost_def]
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hbf := ilqrBackForwardCost_le hCmul hCinv hω hmul hinv hN hn hm
  have hj := mul_le_mul_of_nonneg_left (hjac n m hn hm) hN0
  have hd := mul_le_mul_of_nonneg_left (hdyn n m hn hm) hN0
  linarith

/-- Full per-iteration complexity bound at the Coppersmith–Winograd exponent $\omega = 2.4$. -/
theorem ilqrIterationCost_le_coppersmithWinograd {jacCost dynCost : ℕ → ℕ → ℝ}
    {mulCost : ℕ → ℕ → ℕ → ℝ} {invCost : ℕ → ℝ} {C_jac C_dyn C_mul C_inv : ℝ}
    (hCmul : 0 ≤ C_mul) (hCinv : 0 ≤ C_inv)
    (hjac : ∀ n m, 1 ≤ n → 1 ≤ m →
      jacCost n m ≤ C_jac * ((n : ℝ) ^ (2.4 : ℝ) + (m : ℝ) ^ (2.4 : ℝ)))
    (hdyn : ∀ n m, 1 ≤ n → 1 ≤ m →
      dynCost n m ≤ C_dyn * ((n : ℝ) ^ (2.4 : ℝ) + (m : ℝ) ^ (2.4 : ℝ)))
    (hmul : ∀ a b c, mulCost a b c ≤ C_mul * ((max a (max b c) : ℕ) : ℝ) ^ (2.4 : ℝ))
    (hinv : ∀ d, invCost d ≤ C_inv * (d : ℝ) ^ (2.4 : ℝ))
    {N n m : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ilqrIterationCost jacCost dynCost mulCost invCost N n m ≤
      (C_jac + C_dyn + 9 * C_mul + C_inv + 26) * (N : ℝ) *
        ((n : ℝ) ^ (2.4 : ℝ) + (m : ℝ) ^ (2.4 : ℝ)) :=
  ilqrIterationCost_le hCmul hCinv (by norm_num : (2 : ℝ) ≤ (2.4 : ℝ))
    hjac hdyn hmul hinv hN hn hm

/-- Asymptotic $\mathcal{O}(N(n^\omega + m^\omega))$ formulation of the backward/forward pass cost
over all positive problem dimensions `ilqrDimFilter`. -/
theorem ilqrBackForwardCost_isBigO {mulCost : ℕ → ℕ → ℕ → ℝ} {invCost : ℕ → ℝ}
    {C_mul C_inv ω : ℝ} (hCmul : 0 ≤ C_mul) (hCinv : 0 ≤ C_inv) (hω : 2 ≤ ω)
    (hmul0 : ∀ a b c, 0 ≤ mulCost a b c) (hinv0 : ∀ d, 0 ≤ invCost d)
    (hmul : ∀ a b c, mulCost a b c ≤ C_mul * ((max a (max b c) : ℕ) : ℝ) ^ ω)
    (hinv : ∀ d, invCost d ≤ C_inv * (d : ℝ) ^ ω) :
    (fun p : ℕ × ℕ × ℕ ↦ ilqrBackForwardCost mulCost invCost p.1 p.2.1 p.2.2) =O[ilqrDimFilter]
      fun p : ℕ × ℕ × ℕ ↦ (p.1 : ℝ) * ((p.2.1 : ℝ) ^ ω + (p.2.2 : ℝ) ^ ω) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨9 * C_mul + C_inv + 26, ?_⟩
  rw [ilqrDimFilter_def, Filter.eventually_principal]
  intro p hp
  have hnonneg : 0 ≤ ilqrBackForwardCost mulCost invCost p.1 p.2.1 p.2.2 :=
    ilqrBackForwardCost_nonneg hmul0 hinv0 p.1 p.2.1 p.2.2
  have hrhs : 0 ≤ (p.1 : ℝ) * ((p.2.1 : ℝ) ^ ω + (p.2.2 : ℝ) ^ ω) := by
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    exact add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hrhs, ← mul_assoc]
  exact ilqrBackForwardCost_le hCmul hCinv hω hmul hinv hp.1 hp.2.1 hp.2.2

/-- Landau-notation bound: one iLQR iteration has complexity
$\mathcal{O}(N(n^{2.4} + m^{2.4}))$ uniformly over all positive dimensions `ilqrDimFilter`. -/
theorem ilqrIterationCost_isBigO_coppersmithWinograd {jacCost dynCost : ℕ → ℕ → ℝ}
    {mulCost : ℕ → ℕ → ℕ → ℝ} {invCost : ℕ → ℝ} {C_jac C_dyn C_mul C_inv : ℝ}
    (hCmul : 0 ≤ C_mul) (hCinv : 0 ≤ C_inv)
    (hjac0 : ∀ n m, 0 ≤ jacCost n m) (hdyn0 : ∀ n m, 0 ≤ dynCost n m)
    (hmul0 : ∀ a b c, 0 ≤ mulCost a b c) (hinv0 : ∀ d, 0 ≤ invCost d)
    (hjac : ∀ n m, 1 ≤ n → 1 ≤ m →
      jacCost n m ≤ C_jac * ((n : ℝ) ^ (2.4 : ℝ) + (m : ℝ) ^ (2.4 : ℝ)))
    (hdyn : ∀ n m, 1 ≤ n → 1 ≤ m →
      dynCost n m ≤ C_dyn * ((n : ℝ) ^ (2.4 : ℝ) + (m : ℝ) ^ (2.4 : ℝ)))
    (hmul : ∀ a b c, mulCost a b c ≤ C_mul * ((max a (max b c) : ℕ) : ℝ) ^ (2.4 : ℝ))
    (hinv : ∀ d, invCost d ≤ C_inv * (d : ℝ) ^ (2.4 : ℝ)) :
    (fun p : ℕ × ℕ × ℕ ↦ ilqrIterationCost jacCost dynCost mulCost invCost p.1 p.2.1 p.2.2)
      =O[ilqrDimFilter]
      fun p : ℕ × ℕ × ℕ ↦ (p.1 : ℝ) * ((p.2.1 : ℝ) ^ (2.4 : ℝ) + (p.2.2 : ℝ) ^ (2.4 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_jac + C_dyn + 9 * C_mul + C_inv + 26, ?_⟩
  rw [ilqrDimFilter_def, Filter.eventually_principal]
  intro p hp
  have hnonneg : 0 ≤ ilqrIterationCost jacCost dynCost mulCost invCost p.1 p.2.1 p.2.2 :=
    ilqrIterationCost_nonneg hjac0 hdyn0 hmul0 hinv0 p.1 p.2.1 p.2.2
  have hrhs : 0 ≤ (p.1 : ℝ) * ((p.2.1 : ℝ) ^ (2.4 : ℝ) + (p.2.2 : ℝ) ^ (2.4 : ℝ)) := by
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    exact add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hrhs, ← mul_assoc]
  exact ilqrIterationCost_le_coppersmithWinograd hCmul hCinv hjac hdyn hmul hinv
    hp.1 hp.2.1 hp.2.2

/-- Landau-notation bound $\mathcal{O}(N(n^{2.4} + m^{2.4}))$ along `Filter.atTop` on
`ℕ × ℕ × ℕ`. -/
theorem ilqrIterationCost_isBigO_atTop_coppersmithWinograd {jacCost dynCost : ℕ → ℕ → ℝ}
    {mulCost : ℕ → ℕ → ℕ → ℝ} {invCost : ℕ → ℝ} {C_jac C_dyn C_mul C_inv : ℝ}
    (hCmul : 0 ≤ C_mul) (hCinv : 0 ≤ C_inv)
    (hjac0 : ∀ n m, 0 ≤ jacCost n m) (hdyn0 : ∀ n m, 0 ≤ dynCost n m)
    (hmul0 : ∀ a b c, 0 ≤ mulCost a b c) (hinv0 : ∀ d, 0 ≤ invCost d)
    (hjac : ∀ n m, 1 ≤ n → 1 ≤ m →
      jacCost n m ≤ C_jac * ((n : ℝ) ^ (2.4 : ℝ) + (m : ℝ) ^ (2.4 : ℝ)))
    (hdyn : ∀ n m, 1 ≤ n → 1 ≤ m →
      dynCost n m ≤ C_dyn * ((n : ℝ) ^ (2.4 : ℝ) + (m : ℝ) ^ (2.4 : ℝ)))
    (hmul : ∀ a b c, mulCost a b c ≤ C_mul * ((max a (max b c) : ℕ) : ℝ) ^ (2.4 : ℝ))
    (hinv : ∀ d, invCost d ≤ C_inv * (d : ℝ) ^ (2.4 : ℝ)) :
    (fun p : ℕ × ℕ × ℕ ↦ ilqrIterationCost jacCost dynCost mulCost invCost p.1 p.2.1 p.2.2)
      =O[Filter.atTop]
      fun p : ℕ × ℕ × ℕ ↦ (p.1 : ℝ) * ((p.2.1 : ℝ) ^ (2.4 : ℝ) + (p.2.2 : ℝ) ^ (2.4 : ℝ)) := by
  have hle : (Filter.atTop : Filter (ℕ × ℕ × ℕ)) ≤ ilqrDimFilter := by
    rw [ilqrDimFilter_def, Filter.le_principal_iff]
    exact Filter.mem_atTop_sets.mpr ⟨(1, 1, 1), fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2⟩⟩
  exact (ilqrIterationCost_isBigO_coppersmithWinograd hCmul hCinv hjac0 hdyn0 hmul0 hinv0
    hjac hdyn hmul hinv).mono hle

end ComplexityBounds

end Complexity

/-! ### 2. One-Iteration Convergence on DT-LTI Systems (Section II.C, Proposition 2) -/

section LinearOneIterationConvergence

private lemma lqtWeightQ_posSemidef_of_posSemidef {n : Type*} {Q Qf : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (N : ℕ) :
    ∀ j ≤ N, (lqtWeightQ Q Qf N j).PosSemidef := fun j _ ↦ by
  by_cases hj : j = N
  · subst hj; simpa using hQf
  · rw [lqtWeightQ_of_lt Q Qf (Nat.lt_of_le_of_ne ‹j ≤ N› hj)]
    exact hQ

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- On a DT-LTI system $x_{k+1} = A x_k + B u_k$ with $Q, Q_f \succeq 0$ and $R \succ 0$, one
iLQR iteration from any nominal control $u^{(0)}$ yields the exact finite-horizon LQT optimal
control. -/
theorem ilqrIter_linear_one_eq_lqtOptimalControl (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef)
    (hR : R.PosDef) (xStar : n → ℝ) (N : ℕ) (x₀ : n → ℝ) (u₀ : ℕ → m → ℝ) :
    ilqrIter (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀ u₀ 1 =
      Matrix.lqtOptimalControl (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R)
        (lqtTargetRef xStar N) N x₀ := by
  funext k
  rw [ilqrIter_succ, ilqrIter_zero]
  exact ilqrStep_eq_lqtOptimalControl_of_linear A B hQ hQf hR xStar N x₀ u₀ k

/-- On a DT-LTI system with target $x^* = 0$, $Q, Q_f \succeq 0$, and $R \succ 0$, one iLQR
iteration from any nominal control $u^{(0)}$ yields the exact finite-horizon DT-LQR optimal
control. -/
theorem ilqrIter_linear_one_zero_eq_lqrOptimalControl (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef)
    (hR : R.PosDef) (N : ℕ) (x₀ : n → ℝ) (u₀ : ℕ → m → ℝ) :
    ilqrIter (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R 0 N x₀ u₀ 1 =
      Matrix.lqrOptimalControl A B Q R Qf N x₀ := by
  funext k
  rw [ilqrIter_succ, ilqrIter_zero]
  exact ilqrStep_linear_zero_eq_lqrOptimalControl A B hQ hQf hR N x₀ u₀ k

/-- Stationarity of iLQR iterates on a DT-LTI system: all iterates $l \ge 1$ coincide with the
first iterate $u^{(1)}$. -/
theorem ilqrIter_linear_succ_eq_one (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef)
    (hR : R.PosDef) (xStar : n → ℝ) (N : ℕ) (x₀ : n → ℝ) (u₀ : ℕ → m → ℝ)
    {l : ℕ} (hl : 1 ≤ l) :
    ilqrIter (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀ u₀ l =
      ilqrIter (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀ u₀ 1 := by
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  funext k
  rw [ilqrIter_succ, ilqrStep_eq_lqtOptimalControl_of_linear A B hQ hQf hR xStar N x₀ _ k,
    ilqrIter_linear_one_eq_lqtOptimalControl A B hQ hQf hR xStar N x₀ u₀]

/-- Starting from the first iLQR iterate on a DT-LTI system, the control increment $\delta u_k$
vanishes identically for every $k < N$. -/
theorem ilqrDeltaU_linear_iter_one_eq_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef)
    (hR : R.PosDef) (xStar : n → ℝ) (N : ℕ) (x₀ : n → ℝ) (u₀ : ℕ → m → ℝ)
    {k : ℕ} (hk : k < N) :
    ilqrDeltaU (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀
      (ilqrIter (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀ u₀ 1) k = 0 := by
  set f : (n → ℝ) → (m → ℝ) → (n → ℝ) := fun x v ↦ A *ᵥ x + B *ᵥ v
  set u₁ := ilqrIter f Q Qf R xStar N x₀ u₀ 1
  have hstep : ilqrStep f Q Qf R xStar N x₀ u₁ k = u₁ k := by
    rw [ilqrStep_eq_lqtOptimalControl_of_linear A B hQ hQf hR xStar N x₀ u₁ k]
    exact (congr_fun
      (ilqrIter_linear_one_eq_lqtOptimalControl A B hQ hQf hR xStar N x₀ u₀) k).symm
  rw [ilqrStep_of_lt f Q Qf R xStar N x₀ u₁ hk] at hstep
  simpa using hstep

/-- Global cost optimality on a DT-LTI system: the control obtained after one iLQR iteration
globally minimizes `ilqrCost` over all admissible control sequences. -/
theorem ilqrCost_linear_iter_one_le (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef)
    (hR : R.PosDef) (xStar : n → ℝ) (N : ℕ) (x₀ : n → ℝ) (u₀ u : ℕ → m → ℝ) :
    ilqrCost (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀
        (ilqrIter (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀ u₀ 1) ≤
      ilqrCost (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀ u := by
  rw [ilqrCost_linear_eq_lqtFiniteCost, ilqrCost_linear_eq_lqtFiniteCost,
    ilqrIter_linear_one_eq_lqtOptimalControl A B hQ hQf hR xStar N x₀ u₀]
  exact Matrix.lqtFiniteCost_lqtOptimalControl_le (fun _ ↦ A) (fun _ ↦ B) (lqtTargetRef xStar N)
    (lqtWeightQ_posSemidef_of_posSemidef hQ hQf N) (fun _ _ ↦ hR) x₀ u

/-- Zero-target specialization of `ilqrCost_linear_iter_one_le`: after one iLQR iteration, the
cost equals the exact DT-LQR optimal cost. -/
theorem ilqrCost_linear_zero_iter_one_eq_lqrOptimal (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef)
    (hR : R.PosDef) (N : ℕ) (x₀ : n → ℝ) (u₀ : ℕ → m → ℝ) :
    ilqrCost (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R 0 N x₀
        (ilqrIter (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R 0 N x₀ u₀ 1) =
      Matrix.lqrFiniteCost A B Q R Qf N x₀ (Matrix.lqrOptimalControl A B Q R Qf N x₀) := by
  rw [ilqrCost_linear_zero_eq_lqrFiniteCost,
    ilqrIter_linear_one_zero_eq_lqrOptimalControl A B hQ hQf hR N x₀ u₀]

/-- For any tolerance $\mathrm{tol} \ge 0$, the relative-cost stopping condition
$|J_{\mathrm{old}} - J| / J_{\mathrm{old}} \le \mathrm{tol}$ holds at $l = 2$ (where
$J_{\mathrm{old}} = J_1$ and $J = J_2 = J_1$, since the control already reached the exact optimum
at $l = 1$ while iteration $l = 1$ compares against the dummy initialization
$J_{\mathrm{old}} = 1 + 2\,\mathrm{tol}$). -/
theorem ilqrWhileConvergesAt_linear_two (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef)
    (hR : R.PosDef) (xStar : n → ℝ) (N : ℕ) (x₀ : n → ℝ) (u₀ : ℕ → m → ℝ)
    {tol : ℝ} (htol : 0 ≤ tol) :
    ilqrWhileConvergesAt (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀ u₀ tol 2 := by
  rw [ilqrWhileConvergesAt_def]
  change |ilqrCost (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀
      (ilqrIter (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀ u₀ 1) -
    ilqrCost (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀
      (ilqrIter (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀ u₀ 2)| /
    ilqrCost (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀
      (ilqrIter (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀ u₀ 1) ≤ tol
  rw [ilqrIter_linear_succ_eq_one A B hQ hQf hR xStar N x₀ u₀ (by decide : 1 ≤ 2),
    sub_self, abs_zero, zero_div]
  exact htol

/-- While-loop termination holds at every iteration $l \ge 2$ on a DT-LTI system. -/
theorem ilqrWhileConvergesAt_linear_of_ge_two (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef)
    (hR : R.PosDef) (xStar : n → ℝ) (N : ℕ) (x₀ : n → ℝ) (u₀ : ℕ → m → ℝ)
    {tol : ℝ} (htol : 0 ≤ tol) {l : ℕ} (hl : 2 ≤ l) :
    ilqrWhileConvergesAt (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀ u₀ tol l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [ilqrWhileConvergesAt_def, show 2 + k = k + 2 by omega]
  change |ilqrCost (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀
      (ilqrIter (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀ u₀ (k + 1)) -
    ilqrCost (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀
      (ilqrIter (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀ u₀ (k + 2))| /
    ilqrCost (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀
      (ilqrIter (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀ u₀ (k + 1)) ≤ tol
  rw [ilqrIter_linear_succ_eq_one A B hQ hQf hR xStar N x₀ u₀ (by omega : 1 ≤ k + 1),
    ilqrIter_linear_succ_eq_one A B hQ hQf hR xStar N x₀ u₀ (by omega : 1 ≤ k + 2),
    sub_self, abs_zero, zero_div]
  exact htol

end LinearOneIterationConvergence

/-! ### 3. Non-Vacuity Witness on a Controllable `Fin 2` DT-LTI System -/

section NonVacuityWitness

/-- Non-vacuity witness for DT-LTI one-iteration convergence on the 2-state, 1-input discrete-time
double integrator with horizon $N = 2$, $Q = Q_f = I_2$, $R = I_1$, $x_0 = (1, 0)^\top \neq 0$,
$x^* = 0$, and nonzero nominal control $u^{(0)} \equiv 3$: the first iterate equals the exact
DT-LQR optimal control, achieves strictly positive optimal cost $J_1 \ge 1 > 0$ (so the
stopping-test denominator is non-degenerate), has vanishing second-iteration increment, and
satisfies the stopping test at $l = 2$ for every $\mathrm{tol} \ge 0$. -/
theorem dtLtiFinTwoNonvacuityWitness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Qf : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun x v ↦ A *ᵥ x + B *ᵥ v
    let x₀ : Fin 2 → ℝ := ![1, 0]
    let u₀ : ℕ → Fin 1 → ℝ := fun _ _ ↦ 3
    x₀ ≠ 0 ∧
      ilqrIter f Q Qf R 0 2 x₀ u₀ 1 = Matrix.lqrOptimalControl A B Q R Qf 2 x₀ ∧
      ilqrIter f Q Qf R 0 2 x₀ u₀ 2 = ilqrIter f Q Qf R 0 2 x₀ u₀ 1 ∧
      (∀ k < 2, ilqrDeltaU f Q Qf R 0 2 x₀ (ilqrIter f Q Qf R 0 2 x₀ u₀ 1) k = 0) ∧
      (∀ u, ilqrCost f Q Qf R 0 2 x₀ (ilqrIter f Q Qf R 0 2 x₀ u₀ 1) ≤
        ilqrCost f Q Qf R 0 2 x₀ u) ∧
      0 < ilqrCost f Q Qf R 0 2 x₀ (ilqrIter f Q Qf R 0 2 x₀ u₀ 1) ∧
      (∀ tol : ℝ, 0 ≤ tol → ilqrWhileConvergesAt f Q Qf R 0 2 x₀ u₀ tol 2) := by
  intro A B Q Qf R f x₀ u₀
  have hQ : Q.PosSemidef := Matrix.PosSemidef.one
  have hQf : Qf.PosSemidef := Matrix.PosSemidef.one
  have hR : R.PosDef := Matrix.PosDef.one
  have hx0 : x₀ ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    simp [x₀] at h0
  have hcost_pos : 0 < ilqrCost f Q Qf R 0 2 x₀ (ilqrIter f Q Qf R 0 2 x₀ u₀ 1) := by
    rw [ilqrCost_def]
    set u₁ := ilqrIter f Q Qf R 0 2 x₀ u₀ 1
    have hterm : 0 ≤ (nlTrajectory f x₀ u₁ 2 - 0) ⬝ᵥ (Qf *ᵥ (nlTrajectory f x₀ u₁ 2 - 0)) := by
      simpa only [star_trivial] using hQf.dotProduct_mulVec_nonneg _
    have hstage0_u : 0 ≤ u₁ 0 ⬝ᵥ (R *ᵥ u₁ 0) := by
      simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg _
    have hstage1_x :
        0 ≤ nlTrajectory f x₀ u₁ 1 ⬝ᵥ (Q *ᵥ nlTrajectory f x₀ u₁ 1) := by
      simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg _
    have hstage1_u : 0 ≤ u₁ 1 ⬝ᵥ (R *ᵥ u₁ 1) := by
      simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg _
    have hstage0_x : nlTrajectory f x₀ u₁ 0 ⬝ᵥ (Q *ᵥ nlTrajectory f x₀ u₁ 0) = 1 := by
      simp [Q, x₀, dotProduct, Fin.sum_univ_two]
    rw [Finset.sum_range_succ, Finset.sum_range_one, hstage0_x]
    linarith
  exact ⟨hx0,
    ilqrIter_linear_one_zero_eq_lqrOptimalControl A B hQ hQf hR 2 x₀ u₀,
    ilqrIter_linear_succ_eq_one A B hQ hQf hR 0 2 x₀ u₀ (by decide : 1 ≤ 2),
    fun k hk ↦ ilqrDeltaU_linear_iter_one_eq_zero A B hQ hQf hR 0 2 x₀ u₀ hk,
    fun u ↦ ilqrCost_linear_iter_one_le A B hQ hQf hR 0 2 x₀ u₀ u,
    hcost_pos,
    fun tol htol ↦ ilqrWhileConvergesAt_linear_two A B hQ hQf hR 0 2 x₀ u₀ htol⟩

end NonVacuityWitness

end Papers.arxiv_2012_02305
