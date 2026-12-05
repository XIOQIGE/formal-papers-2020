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
public import PaperLib.LinearAlgebra.Matrix.MonomialPower
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Quadratic-in-State iLQR Dynamics and Refutation of the Section II.D Convergence Lower Bound

Formalizes the quadratic-in-state discrete-time dynamical system $x_{k+1} = G(x_k \otimes x_k) +
B u_k$ and its exact Fréchet Jacobians from Section II.D of Huang and Kramer (`arXiv:2012.02305v1`),
and provides a complete standard-Lean-axioms refutation of the Section II.D proposition asserting
that iLQR takes at least $N$ iterations to converge when $Q = 0$, $x_0 = 0$, and $u^{(0)} = 0$.

## Mathematical Summary

For $x_{k+1} = G(x_k \otimes x_k) + B u_k$, the exact state and control Jacobians are
$D_x f(x, u) = G(x \otimes I_n + I_n \otimes x)$ and $D_u f(x, u) = B$. When $Q = 0$,
$Q_f \succeq 0$, $R \succ 0$, $x_0 = 0$, and $u^{(0)} = 0$ on horizon $N \ge 1$:

1. In iteration 1, $x^{(0)}_k = 0$ and $A_k = 0$ for all $k < N$, yielding $S_k = 0$ and $v_k = 0$
   for all $k < N$, $u^{(1)}_k = 0$ for all $k < N - 1$, and
   $u^{(1)}_{N-1} = (B^\top Q_f B + R)^{-1} B^\top Q_f x^*$.
2. Because $x_0 = 0$ and $u^{(1)}_k = 0$ for every $k < N - 1$, the resulting rollout still
   satisfies $x^{(1)}_k = 0$ for ALL $k < N$ (including $k = N - 1$); only the terminal state
   $x^{(1)}_N = B u^{(1)}_{N-1}$ can become nonzero.
3. Consequently, every linearization matrix
   $A_k = G(x^{(1)}_k \otimes I_n + I_n \otimes x^{(1)}_k)$ at $k = 0, \dots, N - 1$ remains
   identically zero in iteration 2 and all subsequent iterations, so the iLQR iterates are
   stationary: $u^{(l+1)} = u^{(1)}$ for all $l \in \mathbb{N}$. In particular, neither $u_{N-2}$
   nor $u_0$ is ever updated, and the relative-cost stopping criterion holds at iteration
   $l = 2 < N$ for every $N \ge 3$ and $\mathrm{tol} \ge 0$.

## Main declarations

- `Papers.arxiv_2012_02305.quadDynamics`: quadratic-in-state dynamics $G(x \otimes x) + B u$.
- `Papers.arxiv_2012_02305.kronLeftId`, `Papers.arxiv_2012_02305.kronRightId`: Kronecker
  Jacobian factors $x \otimes I_n$ and $I_n \otimes x$.
- `Papers.arxiv_2012_02305.jacX_quadDynamics`, `Papers.arxiv_2012_02305.jacU_quadDynamics`:
  exact Fréchet Jacobians of `quadDynamics`.
- `Papers.arxiv_2012_02305.ilqrIter_quad_zero_stationary`: stationarity $u^{(l+1)} = u^{(1)}$
  for all $l \in \mathbb{N}$ under $Q = 0$, $x_0 = 0$, $u^{(0)} = 0$.
- `Papers.arxiv_2012_02305.prop3_quad_ilqr_universal_refutation`: universal refutation of the
  Section II.D proposition for all $N \ge 3$ and $\mathrm{tol} \ge 0$.
- `Papers.arxiv_2012_02305.prop3_quad_ilqr_nonvacuous_witness`: explicit non-degenerate witness
  on $\mathbb{R}^2$ with $N = 3$, $G \ne 0$, $B = I_2$, $Q_f = R = I_2$, $x^* = (1, 0)^\top$,
  $\mathrm{tol} = 1/10$.

## Source correspondence

Corresponds to `Yuang-Kramer-balanced-model-reduction-iterative-linear-quadratic-regulator-2020.tex`
(`arXiv:2012.02305v1`), Section II.D (`\label{sec:ILQR_quadraticSystems}`, `\eqref{eq:quadraticEq}`,
lines 202–220).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2012_02305

/-! ### 1. Quadratic-in-State Dynamics and Kronecker Jacobian -/

section QuadraticDynamics

/-- Quadratic-in-state discrete-time map $f(x, u) = G(x \otimes x) + B u$. -/
def quadDynamics {n m : ℕ} (G : Matrix (Fin n) (Fin (n * n)) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  G *ᵥ Matrix.vecKron x x + B *ᵥ u

/-- Definitional expansion of `quadDynamics`. -/
theorem quadDynamics_def {n m : ℕ} (G : Matrix (Fin n) (Fin (n * n)) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    quadDynamics G B x u = G *ᵥ Matrix.vecKron x x + B *ᵥ u := by
  rfl

/-- Evaluating `quadDynamics` at state $x = 0$ leaves only the linear control term $B u$. -/
@[simp, grind =]
lemma quadDynamics_zero_left {n m : ℕ} (G : Matrix (Fin n) (Fin (n * n)) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (u : Fin m → ℝ) :
    quadDynamics G B 0 u = B *ᵥ u := by
  have hkron : Matrix.vecKron (0 : Fin n → ℝ) (0 : Fin n → ℝ) = 0 := by
    funext p
    simp [Matrix.vecKron_apply]
  rw [quadDynamics_def, hkron, Matrix.mulVec_zero, zero_add]

/-- Left Kronecker factor $x \otimes I_n \in \mathbb{R}^{n^2 \times n}$ satisfying
$(x \otimes I_n) h = x \otimes h$. -/
def kronLeftId (n : ℕ) (x : Fin n → ℝ) : Matrix (Fin (n * n)) (Fin n) ℝ :=
  Matrix.of fun p j ↦
    if (finProdFinEquiv.symm p).2 = j then x (finProdFinEquiv.symm p).1 else 0

/-- Definitional expansion of `kronLeftId`. -/
theorem kronLeftId_def (n : ℕ) (x : Fin n → ℝ) :
    kronLeftId n x =
      Matrix.of fun p j ↦
        if (finProdFinEquiv.symm p).2 = j then x (finProdFinEquiv.symm p).1 else 0 := by
  rfl

/-- Entrywise formula for `kronLeftId`. -/
@[simp, grind =]
lemma kronLeftId_apply (n : ℕ) (x : Fin n → ℝ) (p : Fin (n * n)) (j : Fin n) :
    kronLeftId n x p j =
      if (finProdFinEquiv.symm p).2 = j then x (finProdFinEquiv.symm p).1 else 0 := by
  rfl

/-- Right Kronecker factor $I_n \otimes x \in \mathbb{R}^{n^2 \times n}$ satisfying
$(I_n \otimes x) h = h \otimes x$. -/
def kronRightId (n : ℕ) (x : Fin n → ℝ) : Matrix (Fin (n * n)) (Fin n) ℝ :=
  Matrix.of fun p j ↦
    if (finProdFinEquiv.symm p).1 = j then x (finProdFinEquiv.symm p).2 else 0

/-- Definitional expansion of `kronRightId`. -/
theorem kronRightId_def (n : ℕ) (x : Fin n → ℝ) :
    kronRightId n x =
      Matrix.of fun p j ↦
        if (finProdFinEquiv.symm p).1 = j then x (finProdFinEquiv.symm p).2 else 0 := by
  rfl

/-- Entrywise formula for `kronRightId`. -/
@[simp, grind =]
lemma kronRightId_apply (n : ℕ) (x : Fin n → ℝ) (p : Fin (n * n)) (j : Fin n) :
    kronRightId n x p j =
      if (finProdFinEquiv.symm p).1 = j then x (finProdFinEquiv.symm p).2 else 0 := by
  rfl

/-- `kronLeftId` vanishes at $x = 0$. -/
@[simp, grind =]
lemma kronLeftId_zero (n : ℕ) : kronLeftId n 0 = 0 := by
  ext p j
  simp

/-- `kronRightId` vanishes at $x = 0$. -/
@[simp, grind =]
lemma kronRightId_zero (n : ℕ) : kronRightId n 0 = 0 := by
  ext p j
  simp

/-- Action of $x \otimes I_n$ on a vector $h$ equals $x \otimes h$. -/
theorem kronLeftId_mulVec {n : ℕ} (x h : Fin n → ℝ) :
    kronLeftId n x *ᵥ h = Matrix.vecKron x h := by
  funext p
  simp [Matrix.mulVec, dotProduct, Matrix.vecKron_apply]

/-- Action of $I_n \otimes x$ on a vector $h$ equals $h \otimes x$. -/
theorem kronRightId_mulVec {n : ℕ} (x h : Fin n → ℝ) :
    kronRightId n x *ᵥ h = Matrix.vecKron h x := by
  funext p
  simp [Matrix.mulVec, dotProduct, Matrix.vecKron_apply, mul_comm]

/-- Quadratic expansion of $(x + h) \otimes (x + h)$ around $x$. -/
theorem vecKron_add {n : ℕ} (x h : Fin n → ℝ) :
    Matrix.vecKron (x + h) (x + h) =
      Matrix.vecKron x x + (kronLeftId n x + kronRightId n x) *ᵥ h + Matrix.vecKron h h := by
  rw [Matrix.add_mulVec, kronLeftId_mulVec, kronRightId_mulVec]
  funext p
  simp [Matrix.vecKron_apply]
  ring

private lemma norm_vecKron_self_le {n : ℕ} (h : Fin n → ℝ) :
    ‖Matrix.vecKron h h‖ ≤ ‖h‖ * ‖h‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg h) (norm_nonneg h))).mpr fun p ↦ ?_
  rw [Matrix.vecKron_apply, norm_mul]
  exact mul_le_mul (norm_le_pi_norm h _) (norm_le_pi_norm h _) (norm_nonneg _) (norm_nonneg _)

/-- Exact Fréchet derivative of $y \mapsto G(y \otimes y) + B u$ at $x$. -/
theorem hasFDerivAt_quadDynamics_x {n m : ℕ} (G : Matrix (Fin n) (Fin (n * n)) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    HasFDerivAt (fun y ↦ quadDynamics G B y u)
      (G * (kronLeftId n x + kronRightId n x)).mulVecLin.toContinuousLinearMap x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ h : Fin n → ℝ,
      quadDynamics G B (x + h) u - quadDynamics G B x u -
        (G * (kronLeftId n x + kronRightId n x)).mulVecLin.toContinuousLinearMap h =
        G *ᵥ Matrix.vecKron h h := by
    intro h
    change (G *ᵥ Matrix.vecKron (x + h) (x + h) + B *ᵥ u) -
        (G *ᵥ Matrix.vecKron x x + B *ᵥ u) -
        (G * (kronLeftId n x + kronRightId n x)) *ᵥ h = G *ᵥ Matrix.vecKron h h
    rw [vecKron_add, Matrix.mulVec_add, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
    abel
  simp_rw [hrem]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set L : (Fin (n * n) → ℝ) →L[ℝ] (Fin n → ℝ) := G.mulVecLin.toContinuousLinearMap
  have hCpos : 0 < ‖L‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg L) zero_lt_one
  refine Metric.eventually_nhds_iff.mpr ⟨c / (‖L‖ + 1), div_pos hc hCpos, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hLh : ‖G *ᵥ Matrix.vecKron h h‖ ≤ ‖L‖ * (‖h‖ * ‖h‖) := by
    calc
      ‖G *ᵥ Matrix.vecKron h h‖ = ‖L (Matrix.vecKron h h)‖ := rfl
      _ ≤ ‖L‖ * ‖Matrix.vecKron h h‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (‖h‖ * ‖h‖) := mul_le_mul_of_nonneg_left (norm_vecKron_self_le h) (norm_nonneg L)
  have hmul : (‖L‖ + 1) * ‖h‖ ≤ c := by
    have hlt : (‖L‖ + 1) * ‖h‖ < (‖L‖ + 1) * (c / (‖L‖ + 1)) :=
      mul_lt_mul_of_pos_left hh hCpos
    rw [mul_div_cancel₀ c (ne_of_gt hCpos)] at hlt
    exact hlt.le
  calc
    ‖G *ᵥ Matrix.vecKron h h‖ ≤ ‖L‖ * (‖h‖ * ‖h‖) := hLh
    _ ≤ (‖L‖ + 1) * (‖h‖ * ‖h‖) := by
      nlinarith [norm_nonneg h, mul_nonneg (norm_nonneg h) (norm_nonneg h)]
    _ = ((‖L‖ + 1) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg h)

/-- Exact Fréchet derivative of $v \mapsto G(x \otimes x) + B v$ at $u$. -/
theorem hasFDerivAt_quadDynamics_u {n m : ℕ} (G : Matrix (Fin n) (Fin (n * n)) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    HasFDerivAt (fun v ↦ quadDynamics G B x v) B.mulVecLin.toContinuousLinearMap u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ h : Fin m → ℝ,
      quadDynamics G B x (u + h) - quadDynamics G B x u -
        B.mulVecLin.toContinuousLinearMap h = 0 := by
    intro h
    change (G *ᵥ Matrix.vecKron x x + B *ᵥ (u + h)) -
      (G *ᵥ Matrix.vecKron x x + B *ᵥ u) - B *ᵥ h = 0
    rw [Matrix.mulVec_add]
    abel
  simp_rw [hrem]
  exact Asymptotics.isLittleO_zero _ _

/-- State Jacobian of `quadDynamics` equals $G(x \otimes I_n + I_n \otimes x)$. -/
theorem jacX_quadDynamics {n m : ℕ} (G : Matrix (Fin n) (Fin (n * n)) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    jacX (quadDynamics G B) x u = G * (kronLeftId n x + kronRightId n x) := by
  ext i j
  have hmul : jacX (quadDynamics G B) x u *ᵥ Pi.single j 1 =
      (G * (kronLeftId n x + kronRightId n x)) *ᵥ Pi.single j 1 := by
    rw [jacX_mulVec_eq_fderiv, (hasFDerivAt_quadDynamics_x G B x u).fderiv]
    rfl
  simpa [Matrix.mulVec_single] using congr_fun hmul i

/-- State Jacobian of `quadDynamics` vanishes identically at $x = 0$. -/
@[simp, grind =]
theorem jacX_quadDynamics_zero {n m : ℕ} (G : Matrix (Fin n) (Fin (n * n)) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (u : Fin m → ℝ) :
    jacX (quadDynamics G B) 0 u = 0 := by
  rw [jacX_quadDynamics, kronLeftId_zero, kronRightId_zero, add_zero, Matrix.mul_zero]

/-- Control Jacobian of `quadDynamics` equals $B$ everywhere. -/
@[simp, grind =]
theorem jacU_quadDynamics {n m : ℕ} (G : Matrix (Fin n) (Fin (n * n)) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    jacU (quadDynamics G B) x u = B := by
  ext i j
  have hmul : jacU (quadDynamics G B) x u *ᵥ Pi.single j 1 = B *ᵥ Pi.single j 1 := by
    rw [jacU_mulVec_eq_fderiv, (hasFDerivAt_quadDynamics_u G B x u).fderiv]
    rfl
  simpa [Matrix.mulVec_single] using congr_fun hmul i

end QuadraticDynamics

/-! ### 2. Exact iLQR Analysis for Quadratic Systems with $Q = 0$, $x_0 = 0$, $u^{(0)} = 0$ -/

section StationaryAnalysis

variable {n m : ℕ}

private lemma nlTrajectory_quad_zero_of_prefix_zero (G : Matrix (Fin n) (Fin (n * n)) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {N : ℕ} {u : ℕ → Fin m → ℝ}
    (hu : ∀ k < N - 1, u k = 0) :
    ∀ k < N, nlTrajectory (quadDynamics G B) 0 u k = 0 := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hklt : k < N - 1 := by omega
    rw [nlTrajectory_succ, ih (by omega), hu k hklt, quadDynamics_zero_left, Matrix.mulVec_zero]

private lemma nlTrajectory_quad_zero_terminal_of_prefix_zero (G : Matrix (Fin n) (Fin (n * n)) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {N : ℕ} (hN : 1 ≤ N) {u : ℕ → Fin m → ℝ}
    (hu : ∀ k < N - 1, u k = 0) :
    nlTrajectory (quadDynamics G B) 0 u N = B *ᵥ u (N - 1) := by
  have hNsucc : N = (N - 1) + 1 := by omega
  conv_lhs => rw [hNsucc]
  rw [nlTrajectory_succ,
    nlTrajectory_quad_zero_of_prefix_zero G B hu (N - 1) (by omega), quadDynamics_zero_left]

private lemma ilqrStep_quad_zero_of_prefix_zero (G : Matrix (Fin n) (Fin (n * n)) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQf : Qf.PosSemidef) (hR : R.PosDef) (xStar : Fin n → ℝ) {N : ℕ} (hN : 1 ≤ N)
    {u : ℕ → Fin m → ℝ} (hu : ∀ k < N - 1, u k = 0) :
    ilqrStep (quadDynamics G B) 0 Qf R xStar N 0 u =
      fun k ↦ if k = N - 1 then (Bᵀ * Qf * B + R)⁻¹ *ᵥ (Bᵀ *ᵥ (Qf *ᵥ xStar)) else 0 := by
  set f := quadDynamics G B
  set A := ilqrLinA f 0 u
  set Bseq := ilqrLinB f 0 u
  set xNom := nlTrajectory f 0 u
  have hxNom : ∀ k < N, xNom k = 0 := nlTrajectory_quad_zero_of_prefix_zero G B hu
  have hxNomN : xNom N = B *ᵥ u (N - 1) :=
    nlTrajectory_quad_zero_terminal_of_prefix_zero G B hN hu
  have hA : ∀ k < N, A k = 0 := fun k hk ↦ by
    dsimp only [A]
    rw [ilqrLinA_def]
    change jacX f (xNom k) (u k) = 0
    rw [hxNom k hk, jacX_quadDynamics_zero]
  have hB : ∀ k, Bseq k = B := fun k ↦ by
    dsimp only [Bseq]
    rw [ilqrLinB_def, jacU_quadDynamics]
  have hK : ∀ k < N, ilqrGain A Bseq 0 Qf R N k = 0 := fun k hk ↦ by
    rw [ilqrGain_def, hA k hk, Matrix.mul_zero]
  have hV : ∀ k < N, ilqrBackwardV A Bseq 0 Qf R xStar N xNom u k = 0 := fun k hk ↦ by
    rw [ilqrBackwardV_of_lt A Bseq 0 Qf R xStar xNom u hk, hA k hk, hK k hk]
    simp
  have hSctrl_unit : IsUnit (Bᵀ * Qf * B + R) := by
    have h := Matrix.isUnit_lqrControlHessian B hR hQf
    rwa [Matrix.lqrControlHessian_def, add_comm] at h
  funext k
  by_cases hklt : k < N - 1
  · have hkN : k < N := by omega
    have hk1N : k + 1 < N := by omega
    have hkne : k ≠ N - 1 := ne_of_lt hklt
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkne),
      ilqrStep_of_lt _ _ _ _ _ _ _ _ hkN, ilqrDeltaU_def]
    change u k + (-(ilqrGain A Bseq 0 Qf R N k *ᵥ _) -
      ilqrGainV A Bseq 0 Qf R N k *ᵥ ilqrBackwardV A Bseq 0 Qf R xStar N xNom u (k + 1) -
      ilqrGainU A Bseq 0 Qf R N k *ᵥ u k) = 0
    rw [hu k hklt, hK k hkN, hV (k + 1) hk1N]
    simp
  · by_cases hkeq : k = N - 1
    · subst hkeq
      have hkN : N - 1 < N := by omega
      have hsucc : (N - 1) + 1 = N := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ilqrStep_of_lt _ _ _ _ _ _ _ _ hkN, ilqrDeltaU_def]
      change u (N - 1) + (-(ilqrGain A Bseq 0 Qf R N (N - 1) *ᵥ _) -
        ilqrGainV A Bseq 0 Qf R N (N - 1) *ᵥ
          ilqrBackwardV A Bseq 0 Qf R xStar N xNom u ((N - 1) + 1) -
        ilqrGainU A Bseq 0 Qf R N (N - 1) *ᵥ u (N - 1)) =
        (Bᵀ * Qf * B + R)⁻¹ *ᵥ (Bᵀ *ᵥ (Qf *ᵥ xStar))
      rw [hK (N - 1) hkN, Matrix.zero_mulVec, neg_zero, zero_sub,
        ilqrGainV_def, ilqrGainU_def, hsucc, ilqrBackwardS_self, ilqrBackwardV_self,
        hB (N - 1), hxNomN]
      set Sctrl : Matrix (Fin m) (Fin m) ℝ := Bᵀ * Qf * B + R
      have hSinv : Sctrl⁻¹ *ᵥ (Bᵀ *ᵥ (Qf *ᵥ (B *ᵥ u (N - 1))) + R *ᵥ u (N - 1)) = u (N - 1) := by
        have hsum : Bᵀ *ᵥ (Qf *ᵥ (B *ᵥ u (N - 1))) + R *ᵥ u (N - 1) = Sctrl *ᵥ u (N - 1) := by
          dsimp only [Sctrl]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
        rw [hsum, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hSctrl_unit),
          Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec _ Sctrl⁻¹ Bᵀ, ← Matrix.mulVec_mulVec _ Sctrl⁻¹ R,
        Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sub]
      have hsum_split :
          Sctrl⁻¹ *ᵥ (Bᵀ *ᵥ (Qf *ᵥ (B *ᵥ u (N - 1)))) + Sctrl⁻¹ *ᵥ (R *ᵥ u (N - 1)) = u (N - 1) :=
        by rw [← Matrix.mulVec_add, hSinv]
      rw [← sub_eq_zero]
      calc
        u (N - 1) + (-(Sctrl⁻¹ *ᵥ (Bᵀ *ᵥ (Qf *ᵥ (B *ᵥ u (N - 1)))) -
              Sctrl⁻¹ *ᵥ (Bᵀ *ᵥ (Qf *ᵥ xStar))) - Sctrl⁻¹ *ᵥ (R *ᵥ u (N - 1))) -
            Sctrl⁻¹ *ᵥ (Bᵀ *ᵥ (Qf *ᵥ xStar))
          = u (N - 1) -
              (Sctrl⁻¹ *ᵥ (Bᵀ *ᵥ (Qf *ᵥ (B *ᵥ u (N - 1)))) + Sctrl⁻¹ *ᵥ (R *ᵥ u (N - 1))) := by
              abel
        _ = u (N - 1) - u (N - 1) := by rw [hsum_split]
        _ = 0 := sub_self _
    · have hkge : N ≤ k := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkeq), ilqrStep_of_le _ _ _ _ _ _ _ _ hkge]

/-- Explicit closed form of the first iLQR iterate $u^{(1)}$ on a quadratic-in-state system with
$Q = 0$, $x_0 = 0$, and $u^{(0)} = 0$. -/
theorem ilqrIter_quad_zero_iter_one (G : Matrix (Fin n) (Fin (n * n)) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQf : Qf.PosSemidef) (hR : R.PosDef) (xStar : Fin n → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ilqrIter (quadDynamics G B) 0 Qf R xStar N 0 0 1 =
      fun k ↦ if k = N - 1 then (Bᵀ * Qf * B + R)⁻¹ *ᵥ (Bᵀ *ᵥ (Qf *ᵥ xStar)) else 0 := by
  rw [ilqrIter_succ, ilqrIter_zero]
  exact ilqrStep_quad_zero_of_prefix_zero G B hQf hR xStar hN (fun _ _ ↦ rfl)

/-- In the first iLQR iteration, all controls at stages $k < N - 1$ remain zero. -/
theorem ilqrIter_quad_zero_iter_one_of_lt (G : Matrix (Fin n) (Fin (n * n)) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQf : Qf.PosSemidef) (hR : R.PosDef) (xStar : Fin n → ℝ) {N k : ℕ} (hN : 1 ≤ N)
    (hk : k < N - 1) :
    ilqrIter (quadDynamics G B) 0 Qf R xStar N 0 0 1 k = 0 := by
  rw [ilqrIter_quad_zero_iter_one G B hQf hR xStar hN]
  simp [ne_of_lt hk]

/-- In the first iLQR iteration, the final-stage control equals
$u^{(1)}_{N-1} = (B^\top Q_f B + R)^{-1} B^\top Q_f x^*$. -/
theorem ilqrIter_quad_zero_iter_one_last (G : Matrix (Fin n) (Fin (n * n)) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQf : Qf.PosSemidef) (hR : R.PosDef) (xStar : Fin n → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ilqrIter (quadDynamics G B) 0 Qf R xStar N 0 0 1 (N - 1) =
      (Bᵀ * Qf * B + R)⁻¹ *ᵥ (Bᵀ *ᵥ (Qf *ᵥ xStar)) := by
  rw [ilqrIter_quad_zero_iter_one G B hQf hR xStar hN]
  simp

/-- Stationarity of iLQR on a quadratic-in-state system with $Q = 0$, $x_0 = 0$, and $u^{(0)} = 0$:
every iterate $l \ge 1$ equals the first iterate $u^{(1)}$ identically. -/
theorem ilqrIter_quad_zero_stationary (G : Matrix (Fin n) (Fin (n * n)) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQf : Qf.PosSemidef) (hR : R.PosDef) (xStar : Fin n → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∀ l : ℕ,
      ilqrIter (quadDynamics G B) 0 Qf R xStar N 0 0 (l + 1) =
        ilqrIter (quadDynamics G B) 0 Qf R xStar N 0 0 1 := by
  intro l
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [ilqrIter_succ, ih]
    have hu1 : ∀ k < N - 1, ilqrIter (quadDynamics G B) 0 Qf R xStar N 0 0 1 k = 0 :=
      fun k hk ↦ ilqrIter_quad_zero_iter_one_of_lt G B hQf hR xStar hN hk
    rw [ilqrStep_quad_zero_of_prefix_zero G B hQf hR xStar hN hu1,
      ilqrIter_quad_zero_iter_one G B hQf hR xStar hN]

/-- Across all iLQR iterations $l \in \mathbb{N}$, every control at stage $k < N - 1$ remains
identically zero. -/
theorem ilqrIter_quad_zero_eq_zero_of_lt (G : Matrix (Fin n) (Fin (n * n)) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQf : Qf.PosSemidef) (hR : R.PosDef) (xStar : Fin n → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (l : ℕ) {k : ℕ} (hk : k < N - 1) :
    ilqrIter (quadDynamics G B) 0 Qf R xStar N 0 0 l k = 0 := by
  cases l with
  | zero => rfl
  | succ l =>
    rw [ilqrIter_quad_zero_stationary G B hQf hR xStar hN l]
    exact ilqrIter_quad_zero_iter_one_of_lt G B hQf hR xStar hN hk

/-- Across all iLQR iterations $l \in \mathbb{N}$, every state at stage $k < N$ (including
$k = N - 1$) remains identically zero. -/
theorem nlTrajectory_ilqrIter_quad_zero_eq_zero (G : Matrix (Fin n) (Fin (n * n)) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQf : Qf.PosSemidef) (hR : R.PosDef) (xStar : Fin n → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (l : ℕ) {k : ℕ} (hk : k < N) :
    nlTrajectory (quadDynamics G B) 0 (ilqrIter (quadDynamics G B) 0 Qf R xStar N 0 0 l) k = 0 :=
  nlTrajectory_quad_zero_of_prefix_zero G B
    (fun _ hj ↦ ilqrIter_quad_zero_eq_zero_of_lt G B hQf hR xStar hN l hj) k hk

/-- Across all iLQR iterations $l \in \mathbb{N}$, every linearized state matrix $A_k$ for $k < N$
remains identically zero. -/
theorem ilqrLinA_ilqrIter_quad_zero_eq_zero (G : Matrix (Fin n) (Fin (n * n)) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQf : Qf.PosSemidef) (hR : R.PosDef) (xStar : Fin n → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (l : ℕ) {k : ℕ} (hk : k < N) :
    ilqrLinA (quadDynamics G B) 0 (ilqrIter (quadDynamics G B) 0 Qf R xStar N 0 0 l) k = 0 := by
  rw [ilqrLinA_def, nlTrajectory_ilqrIter_quad_zero_eq_zero G B hQf hR xStar hN l hk,
    jacX_quadDynamics_zero]

/-- Universal refutation of the lower bound asserting that iLQR on a quadratic-in-state system
with $Q = 0$, $x_0 = 0$, and $u^{(0)} = 0$ takes at least $N$ iterations to converge: for every
horizon $N \ge 3$ and every tolerance $\mathrm{tol} \ge 0$, (1) neither $u_0$ nor $u_{N-2}$ is
ever updated at any iteration $l \in \mathbb{N}$, (2) the cost is identical at iterations $1$ and
$2$, and (3) the relative-cost stopping condition holds at iteration $l = 2 < N$. -/
theorem prop3_quad_ilqr_universal_refutation (G : Matrix (Fin n) (Fin (n * n)) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQf : Qf.PosSemidef) (hR : R.PosDef) (xStar : Fin n → ℝ) {N : ℕ} (hN : 3 ≤ N)
    {tol : ℝ} (htol : 0 ≤ tol) :
    (∀ l : ℕ, ilqrIter (quadDynamics G B) 0 Qf R xStar N 0 0 l 0 = 0 ∧
        ilqrIter (quadDynamics G B) 0 Qf R xStar N 0 0 l (N - 2) = 0) ∧
      ilqrCost (quadDynamics G B) 0 Qf R xStar N 0
          (ilqrIter (quadDynamics G B) 0 Qf R xStar N 0 0 2) =
        ilqrCost (quadDynamics G B) 0 Qf R xStar N 0
          (ilqrIter (quadDynamics G B) 0 Qf R xStar N 0 0 1) ∧
      ilqrWhileConvergesAt (quadDynamics G B) 0 Qf R xStar N 0 0 tol 2 ∧
      ¬ ∀ l < N, ¬ ilqrWhileConvergesAt (quadDynamics G B) 0 Qf R xStar N 0 0 tol l := by
  have hN1 : 1 ≤ N := by omega
  have hstat : ilqrIter (quadDynamics G B) 0 Qf R xStar N 0 0 2 =
      ilqrIter (quadDynamics G B) 0 Qf R xStar N 0 0 1 :=
    ilqrIter_quad_zero_stationary G B hQf hR xStar hN1 1
  have hconv2 : ilqrWhileConvergesAt (quadDynamics G B) 0 Qf R xStar N 0 0 tol 2 := by
    rw [ilqrWhileConvergesAt_def]
    change |ilqrCost (quadDynamics G B) 0 Qf R xStar N 0
        (ilqrIter (quadDynamics G B) 0 Qf R xStar N 0 0 1) -
      ilqrCost (quadDynamics G B) 0 Qf R xStar N 0
        (ilqrIter (quadDynamics G B) 0 Qf R xStar N 0 0 2)| /
      ilqrCost (quadDynamics G B) 0 Qf R xStar N 0
        (ilqrIter (quadDynamics G B) 0 Qf R xStar N 0 0 1) ≤ tol
    rw [hstat, sub_self, abs_zero, zero_div]
    exact htol
  exact ⟨fun l ↦ ⟨ilqrIter_quad_zero_eq_zero_of_lt G B hQf hR xStar hN1 l (by omega),
      ilqrIter_quad_zero_eq_zero_of_lt G B hQf hR xStar hN1 l (by omega)⟩,
    congrArg (ilqrCost (quadDynamics G B) 0 Qf R xStar N 0) hstat, hconv2,
    fun h ↦ h 2 (by omega) hconv2⟩

end StationaryAnalysis

/-! ### 3. Concrete Non-Vacuous Witness on $\mathbb{R}^2$ with Horizon $N = 3$ -/

section NonVacuousWitness

/-- Nonzero quadratic-coupling matrix on $\mathbb{R}^2$ with $G(x \otimes x) = (x_0^2, 0)^\top$. -/
def witnessQuadG : Matrix (Fin 2) (Fin (2 * 2)) ℝ :=
  Matrix.of fun i p ↦ if i = 0 ∧ p = 0 then 1 else 0

/-- Definitional expansion of `witnessQuadG`. -/
theorem witnessQuadG_def :
    witnessQuadG = Matrix.of fun i p ↦ if i = 0 ∧ p = 0 then 1 else 0 := by
  rfl

/-- Entrywise formula for `witnessQuadG`. -/
@[simp, grind =]
lemma witnessQuadG_apply (i : Fin 2) (p : Fin (2 * 2)) :
    witnessQuadG i p = if i = 0 ∧ p = 0 then 1 else 0 := by
  rfl

/-- Non-vacuous witness inhabiting all hypotheses of the quadratic-in-state iLQR refutation on
$\mathbb{R}^2$ with $N = 3$, $G \ne 0$, $B = I_2 \ne 0$, $Q = 0$, $Q_f = I_2 \succeq 0$,
$R = I_2 \succ 0$, $x^* = (1, 0)^\top$, and $\mathrm{tol} = 1/10$:
the first iteration produces a nonzero terminal control $u^{(1)}_2 = (1/2, 0)^\top$, nonzero
terminal state $x^{(1)}_3 = (1/2, 0)^\top$, and strictly positive cost $J_1 = 1/2 > 0$;
the while-loop does not stop at iterations $0$ or $1$, terminates at iteration $2 < 3 = N$,
and leaves $u^{(l)}_0 = u^{(l)}_1 = 0$ for every $l \in \mathbb{N}$. -/
theorem prop3_quad_ilqr_nonvacuous_witness :
    let G : Matrix (Fin 2) (Fin (2 * 2)) ℝ := witnessQuadG
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Qf : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let xStar : Fin 2 → ℝ := ![1, 0]
    let tol : ℝ := 1 / 10
    let uSeq := ilqrIter (quadDynamics G B) 0 Qf R xStar 3 0 0
    G ≠ 0 ∧ B ≠ 0 ∧ Qf.PosSemidef ∧ R.PosDef ∧
      uSeq 1 2 ≠ 0 ∧
      nlTrajectory (quadDynamics G B) 0 (uSeq 1) 3 ≠ 0 ∧
      0 < ilqrCost (quadDynamics G B) 0 Qf R xStar 3 0 (uSeq 1) ∧
      ¬ ilqrWhileConvergesAt (quadDynamics G B) 0 Qf R xStar 3 0 0 tol 0 ∧
      ¬ ilqrWhileConvergesAt (quadDynamics G B) 0 Qf R xStar 3 0 0 tol 1 ∧
      ilqrWhileConvergesAt (quadDynamics G B) 0 Qf R xStar 3 0 0 tol 2 ∧
      ∀ l : ℕ, uSeq l 0 = 0 ∧ uSeq l 1 = 0 := by
  intro G B Qf R xStar tol uSeq
  have hGne : G ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_fun h 0) 0
    simp [G] at h0
  have hBne : B ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_fun h 0) 0
    simp [B] at h0
  have hQf : Qf.PosSemidef := Matrix.PosSemidef.one
  have hR : R.PosDef := Matrix.PosDef.one
  have hSctrl : Bᵀ * Qf * B + R = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simp only [B, Qf, R, Matrix.transpose_one, Matrix.one_mul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  have hSinv : (Bᵀ * Qf * B + R)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hSctrl]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    norm_num
  have hu1_2 : uSeq 1 2 = ![(1 / 2 : ℝ), 0] := by
    have hlast := ilqrIter_quad_zero_iter_one_last G B hQf hR xStar (N := 3) (by decide : 1 ≤ 3)
    dsimp only [uSeq]
    rw [hlast, hSinv]
    funext i
    fin_cases i <;> simp [B, Qf, xStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hu1_2_ne : uSeq 1 2 ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    rw [hu1_2] at h0
    norm_num at h0
  have hx1_3 : nlTrajectory (quadDynamics G B) 0 (uSeq 1) 3 = ![(1 / 2 : ℝ), 0] := by
    have hu_pref : ∀ k < 3 - 1, uSeq 1 k = 0 := fun k hk ↦
      ilqrIter_quad_zero_iter_one_of_lt G B hQf hR xStar (by decide : 1 ≤ 3) hk
    rw [nlTrajectory_quad_zero_terminal_of_prefix_zero G B (by decide : 1 ≤ 3) hu_pref,
      show 3 - 1 = 2 by rfl, hu1_2, Matrix.one_mulVec]
  have hx1_3_ne : nlTrajectory (quadDynamics G B) 0 (uSeq 1) 3 ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    rw [hx1_3] at h0
    norm_num at h0
  have hJ1 : ilqrCost (quadDynamics G B) 0 Qf R xStar 3 0 (uSeq 1) = 1 / 2 := by
    have hu1_0 : uSeq 1 0 = 0 :=
      ilqrIter_quad_zero_iter_one_of_lt G B hQf hR xStar (by decide : 1 ≤ 3) (by decide)
    have hu1_1 : uSeq 1 1 = 0 :=
      ilqrIter_quad_zero_iter_one_of_lt G B hQf hR xStar (by decide : 1 ≤ 3) (by decide)
    rw [ilqrCost_def, hx1_3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Qf, R, xStar, hu1_0, hu1_1, hu1_2, dotProduct, Fin.sum_univ_two]
    norm_num
  have hJ1_pos : 0 < ilqrCost (quadDynamics G B) 0 Qf R xStar 3 0 (uSeq 1) := by
    rw [hJ1]
    norm_num
  have hnot0 : ¬ ilqrWhileConvergesAt (quadDynamics G B) 0 Qf R xStar 3 0 0 tol 0 := by
    rw [ilqrWhileConvergesAt_def]
    change ¬ (|(1 : ℝ) - (1 + 2 * tol)| / 1 ≤ tol)
    dsimp only [tol]
    norm_num
  have hnot1 : ¬ ilqrWhileConvergesAt (quadDynamics G B) 0 Qf R xStar 3 0 0 tol 1 := by
    rw [ilqrWhileConvergesAt_def]
    change ¬ (|(1 + 2 * tol) - ilqrCost (quadDynamics G B) 0 Qf R xStar 3 0 (uSeq 1)| /
      (1 + 2 * tol) ≤ tol)
    rw [hJ1]
    dsimp only [tol]
    norm_num
  have href := prop3_quad_ilqr_universal_refutation G B hQf hR xStar (N := 3) (by decide)
    (tol := tol) (by dsimp only [tol]; norm_num)
  exact ⟨hGne, hBne, hQf, hR, hu1_2_ne, hx1_3_ne, hJ1_pos, hnot0, hnot1, href.2.2.1, href.1⟩

end NonVacuousWitness

end Papers.arxiv_2012_02305
