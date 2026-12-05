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

public import PaperLib.Optimization.Control.Riccati.FiniteHorizon
public import PaperLib.Optimization.Control.LinearQuadraticTracking.DynamicProgramming
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Discrete-Time Nonlinear Control and the Iterative LQR Algorithm

Formalizes the finite-horizon discrete-time nonlinear optimal control problem, quadratic
target-state cost functional, local Fréchet Jacobian linearizations, backward Riccati and costate
recursions, and forward trajectory update of the Iterative Linear Quadratic Regulator (iLQR) from
Section II.A–B of Huang and Kramer (`arXiv:2012.02305v1`).

## Main declarations

- `Papers.arxiv_2012_02305.nlTrajectory`: discrete-time nonlinear rollout $x_{k+1} = f(x_k, u_k)$.
- `Papers.arxiv_2012_02305.ilqrCost`: quadratic target-state and control cost functional.
- `Papers.arxiv_2012_02305.jacX`, `Papers.arxiv_2012_02305.jacU`: state and control Jacobian
  matrices $D_x f(x, u)$ and $D_u f(x, u)$ via `fderiv ℝ`.
- `Papers.arxiv_2012_02305.ilqrBackwardS`, `Papers.arxiv_2012_02305.ilqrBackwardV`,
  `Papers.arxiv_2012_02305.ilqrGain`, `Papers.arxiv_2012_02305.ilqrGainV`,
  `Papers.arxiv_2012_02305.ilqrGainU`: iLQR backward-pass recursions and gains.
- `Papers.arxiv_2012_02305.ilqrForwardTrajectory`, `Papers.arxiv_2012_02305.ilqrDeltaU`,
  `Papers.arxiv_2012_02305.ilqrStep`, `Papers.arxiv_2012_02305.ilqrIter`,
  `Papers.arxiv_2012_02305.ilqrWhileConvergesAt`: forward rollout and relative-cost termination.
- `Papers.arxiv_2012_02305.ilqrStep_eq_lqtDdpControl_of_linear`,
  `Papers.arxiv_2012_02305.alg1Literal_index_shift_counterexample`: bridges to canonical
  `PaperLib` LQR/DDP carriers and counterexample to the literal Algorithm 1 index typo.

## Source correspondence

Corresponds to `Yuang-Kramer-balanced-model-reduction-iterative-linear-quadratic-regulator-2020.tex`
(`arXiv:2012.02305v1`):
- Section II.A (`\label{sec:nonlinear_control_problem}`, `\eqref{eq:NonlProb}`, `\eqref{eq:cost}`).
- Section II.B (`\label{sec:ILQR_alg}`, `\eqref{eq:state}`, `\eqref{eq:computedeltau}`,
  Algorithm 1 `\label{alg:ILQR}`).

## Formalization Notes

Algorithm 1 (`\label{alg:ILQR}`, lines 171–177) prints an index-shifted forward update
$u_{k+1} = u_k + \delta u_k$ (along with sign-reversed $\delta x_{k+1}$, shifted cost sum, and
omitted target $x^*$), which contradicts the preceding Section II.B equations and Proposition 2
(`alg1Literal_index_shift_counterexample`). The canonical iLQR forward update
$u_k^{\mathrm{new}} = u_k + \delta u_k$ matches Section II.B and Li–Todorov (2004).
-/

public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2012_02305

section PrivateHelpers

private lemma posSemidef_quad_nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (v : ι → ℝ) : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v

private lemma linearMap_toMatrix_mulVec {ι κ : Type*} [Finite ι]
    [Fintype κ] [DecidableEq κ] (L : (κ → ℝ) →L[ℝ] (ι → ℝ)) (v : κ → ℝ) :
    LinearMap.toMatrix (Pi.basisFun ℝ κ) (Pi.basisFun ℝ ι) L.toLinearMap *ᵥ v = L v := by
  have hrepr : ((Pi.basisFun ℝ κ).repr v : κ → ℝ) = v := funext (Pi.basisFun_repr ℝ κ v)
  have h := LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ κ) (Pi.basisFun ℝ ι) L.toLinearMap v
  rw [hrepr] at h
  exact funext fun i ↦ (congr_fun h i).trans (Pi.basisFun_repr ℝ ι (L v) i)

end PrivateHelpers

/-! ### 1. Nonlinear Discrete-Time Dynamics and Quadratic Target Cost -/

section NonlinearTrajectoryAndCost

variable {n m : Type*}

/-- Discrete-time nonlinear trajectory $x_{k+1} = f(x_k, u_k)$ starting at $x_0$. -/
@[expose] def nlTrajectory (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ℕ → n → ℝ
  | 0 => x₀
  | k + 1 => f (nlTrajectory f x₀ u k) (u k)

/-- Recursion characterization of `nlTrajectory`. -/
theorem nlTrajectory_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    nlTrajectory f x₀ u = Nat.rec x₀ (fun k xk ↦ f xk (u k)) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [nlTrajectory, ih]

/-- Initial state $x_0$ of `nlTrajectory`. -/
@[simp, grind =]
lemma nlTrajectory_zero (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    nlTrajectory f x₀ u 0 = x₀ := rfl

/-- One-step update $x_{k+1} = f(x_k, u_k)$ of `nlTrajectory`. -/
@[simp, grind =]
lemma nlTrajectory_succ (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x₀ : n → ℝ) (u : ℕ → m → ℝ)
    (k : ℕ) :
    nlTrajectory f x₀ u (k + 1) = f (nlTrajectory f x₀ u k) (u k) := rfl

/-- Causality of `nlTrajectory`: state at step $N$ depends only on controls
$u_0, \dots, u_{N-1}$. -/
theorem nlTrajectory_congr {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {x₀ : n → ℝ}
    {u v : ℕ → m → ℝ} {N : ℕ} (huv : ∀ k < N, u k = v k) :
    nlTrajectory f x₀ u N = nlTrajectory f x₀ v N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [nlTrajectory_succ, nlTrajectory_succ,
      ih (fun k hk ↦ huv k (Nat.lt_succ_of_lt hk)), huv N (Nat.lt_succ_self N)]

/-- Specialization of `nlTrajectory` to an LTI system recovers `Matrix.controlTrajectory`. -/
theorem nlTrajectory_linear_eq_controlTrajectory [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    nlTrajectory (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u k =
      Matrix.controlTrajectory A B x₀ u k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nlTrajectory_succ, Matrix.controlTrajectory_succ, ih]

/-- Specialization of `nlTrajectory` to an LTI system recovers `Matrix.tvControlTrajectory`. -/
theorem nlTrajectory_linear_eq_tvControlTrajectory [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    nlTrajectory (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u k =
      Matrix.tvControlTrajectory (fun _ ↦ A) (fun _ ↦ B) x₀ u k := by
  rw [nlTrajectory_linear_eq_controlTrajectory,
    Matrix.tvControlTrajectory_const_eq_controlTrajectory]

/-- Stage-wise state weight sequence embedding `(Q, Qf)` into `Matrix.lqtFiniteCost`. -/
@[expose] def lqtWeightQ (Q Qf : Matrix n n ℝ) (N k : ℕ) : Matrix n n ℝ :=
  if k = N then Qf else Q

/-- Stage-wise reference state embedding target `xStar` at step $N$ into `Matrix.lqtFiniteCost`. -/
@[expose] def lqtTargetRef (xStar : n → ℝ) (N k : ℕ) : n → ℝ :=
  if k = N then xStar else 0

/-- At terminal step $N$, `lqtWeightQ` returns $Q_f$. -/
@[simp, grind =]
lemma lqtWeightQ_self (Q Qf : Matrix n n ℝ) (N : ℕ) : lqtWeightQ Q Qf N N = Qf := by
  simp [lqtWeightQ]

/-- For steps $k < N$, `lqtWeightQ` returns $Q$. -/
@[simp, grind =]
lemma lqtWeightQ_of_lt (Q Qf : Matrix n n ℝ) {N k : ℕ} (hk : k < N) :
    lqtWeightQ Q Qf N k = Q := by
  simp [lqtWeightQ, hk.ne]

/-- At terminal step $N$, `lqtTargetRef` returns `xStar`. -/
@[simp, grind =]
lemma lqtTargetRef_self (xStar : n → ℝ) (N : ℕ) : lqtTargetRef xStar N N = xStar := by
  simp [lqtTargetRef]

/-- For steps $k < N$, `lqtTargetRef` returns $0$. -/
@[simp, grind =]
lemma lqtTargetRef_of_lt (xStar : n → ℝ) {N k : ℕ} (hk : k < N) :
    lqtTargetRef xStar N k = 0 := by
  simp [lqtTargetRef, hk.ne]

section Cost

variable [Fintype n] [Fintype m]

/-- Quadratic finite-horizon cost functional from equation `(2)` of the paper:
$J(x_{0:N}, u_{0:N-1}) = (x_N - x^*)^\top Q_f (x_N - x^*) +
\sum_{k=0}^{N-1} (x_k^\top Q x_k + u_k^\top R u_k)$. -/
@[expose] def ilqrCost (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (Q Qf : Matrix n n ℝ)
    (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  let x := nlTrajectory f x₀ u
  (x N - xStar) ⬝ᵥ (Qf *ᵥ (x N - xStar)) +
    ∑ k ∈ Finset.range N, (x k ⬝ᵥ (Q *ᵥ x k) + u k ⬝ᵥ (R *ᵥ u k))

/-- Definitional expansion of `ilqrCost`. -/
theorem ilqrCost_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (Q Qf : Matrix n n ℝ)
    (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ilqrCost f Q Qf R xStar N x₀ u =
      (nlTrajectory f x₀ u N - xStar) ⬝ᵥ (Qf *ᵥ (nlTrajectory f x₀ u N - xStar)) +
        ∑ k ∈ Finset.range N,
          (nlTrajectory f x₀ u k ⬝ᵥ (Q *ᵥ nlTrajectory f x₀ u k) + u k ⬝ᵥ (R *ᵥ u k)) := rfl

/-- At horizon $0$, `ilqrCost` equals the terminal quadratic penalty. -/
@[simp, grind =]
lemma ilqrCost_zero (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (Q Qf : Matrix n n ℝ)
    (R : Matrix m m ℝ) (xStar : n → ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ilqrCost f Q Qf R xStar 0 x₀ u = (x₀ - xStar) ⬝ᵥ (Qf *ᵥ (x₀ - xStar)) := by
  simp [ilqrCost_def]

/-- Nonnegativity of `ilqrCost` when $Q, Q_f, R$ are positive semidefinite. -/
theorem ilqrCost_nonneg (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) {Q Qf : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosSemidef)
    (xStar : n → ℝ) (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    0 ≤ ilqrCost f Q Qf R xStar N x₀ u := by
  rw [ilqrCost_def]
  refine add_nonneg (posSemidef_quad_nonneg hQf _) (Finset.sum_nonneg fun k _ ↦ ?_)
  exact add_nonneg (posSemidef_quad_nonneg hQ _) (posSemidef_quad_nonneg hR _)

/-- For a DT-LTI system with target $x^* = 0$, `ilqrCost` coincides with `Matrix.lqrFiniteCost`. -/
theorem ilqrCost_linear_zero_eq_lqrFiniteCost (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ilqrCost (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R 0 N x₀ u =
      Matrix.lqrFiniteCost A B Q R Qf N x₀ u := by
  rw [ilqrCost_def, Matrix.lqrFiniteCost_def]
  simp_rw [nlTrajectory_linear_eq_controlTrajectory, sub_zero]
  rw [add_comm]

/-- For any DT-LTI system and target state $x^*$, `ilqrCost` coincides with
`Matrix.lqtFiniteCost` for `lqtWeightQ` and `lqtTargetRef`. -/
theorem ilqrCost_linear_eq_lqtFiniteCost (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) :
    ilqrCost (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀ u =
      Matrix.lqtFiniteCost (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R)
        (lqtTargetRef xStar N) N x₀ u := by
  rw [ilqrCost_def, Matrix.lqtFiniteCost_def]
  simp_rw [nlTrajectory_linear_eq_tvControlTrajectory, lqtTargetRef_self, lqtWeightQ_self]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlt : k < N := Finset.mem_range.mp hk
  simp [hlt]

end Cost

end NonlinearTrajectoryAndCost

/-! ### 2. Fréchet Jacobian Matrices and iLQR Backward/Forward Recursions -/

section ILQRAlgorithm

section Jacobians

section StateJacobian

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- State Jacobian matrix $D_x f(x, u) \in \mathbb{R}^{n \times n}$ via Fréchet differentiation. -/
@[expose] noncomputable def jacX (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x : n → ℝ) (u : m → ℝ) :
    Matrix n n ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ n) (Pi.basisFun ℝ n)
    (fderiv ℝ (fun y ↦ f y u) x).toLinearMap

/-- Definitional expansion of `jacX`. -/
theorem jacX_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x : n → ℝ) (u : m → ℝ) :
    jacX f x u =
      LinearMap.toMatrix (Pi.basisFun ℝ n) (Pi.basisFun ℝ n)
        (fderiv ℝ (fun y ↦ f y u) x).toLinearMap := rfl

/-- Action of `jacX f x u` on a vector equals the Fréchet derivative
`fderiv ℝ (fun y ↦ f y u) x`. -/
theorem jacX_mulVec_eq_fderiv (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x : n → ℝ) (u : m → ℝ)
    (h : n → ℝ) :
    jacX f x u *ᵥ h = fderiv ℝ (fun y ↦ f y u) x h :=
  linearMap_toMatrix_mulVec _ h

/-- State Jacobian of an affine-in-state-and-control system $f(x, u) = A x + B u$ equals $A$. -/
theorem jacX_linear [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ) (u : m → ℝ) :
    jacX (fun y v ↦ A *ᵥ y + B *ᵥ v) x u = A := by
  ext i j
  have hlin : fderiv ℝ (fun y ↦ A *ᵥ y + B *ᵥ u) x = A.mulVecLin.toContinuousLinearMap := by
    rw [fderiv_add_const (c := B *ᵥ u)]
    exact A.mulVecLin.toContinuousLinearMap.hasFDerivAt.fderiv
  have hmul : jacX (fun y v ↦ A *ᵥ y + B *ᵥ v) x u *ᵥ Pi.single j 1 = A *ᵥ Pi.single j 1 := by
    rw [jacX_mulVec_eq_fderiv, hlin]
    rfl
  simpa [Matrix.mulVec_single] using congr_fun hmul i

/-- Linearized state matrices $A_k = D_x f(x_k, u_k)$ along a nominal control $u$. -/
@[expose] noncomputable def ilqrLinA (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (k : ℕ) : Matrix n n ℝ :=
  jacX f (nlTrajectory f x₀ u k) (u k)

/-- Definitional expansion of `ilqrLinA`. -/
theorem ilqrLinA_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (k : ℕ) :
    ilqrLinA f x₀ u k = jacX f (nlTrajectory f x₀ u k) (u k) := rfl

end StateJacobian

section ControlJacobian

variable {n m : Type*} [Finite n] [Fintype m] [DecidableEq m]

/-- Control Jacobian matrix $D_u f(x, u) \in \mathbb{R}^{n \times m}$ via Fréchet
differentiation. -/
@[expose] noncomputable def jacU
    (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x : n → ℝ) (u : m → ℝ) : Matrix n m ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ m) (Pi.basisFun ℝ n)
    (fderiv ℝ (fun v ↦ f x v) u).toLinearMap

/-- Definitional expansion of `jacU`. -/
theorem jacU_def
    (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x : n → ℝ) (u : m → ℝ) :
    jacU f x u =
      LinearMap.toMatrix (Pi.basisFun ℝ m) (Pi.basisFun ℝ n)
        (fderiv ℝ (fun v ↦ f x v) u).toLinearMap := rfl

/-- Action of `jacU f x u` on a vector equals the Fréchet derivative
`fderiv ℝ (fun v ↦ f x v) u`. -/
theorem jacU_mulVec_eq_fderiv
    (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x : n → ℝ) (u : m → ℝ) (h : m → ℝ) :
    jacU f x u *ᵥ h = fderiv ℝ (fun v ↦ f x v) u h :=
  linearMap_toMatrix_mulVec _ h

/-- Linearized control matrices $B_k = D_u f(x_k, u_k)$ along a nominal control $u$. -/
@[expose] noncomputable def ilqrLinB
    (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) : Matrix n m ℝ :=
  jacU f (nlTrajectory f x₀ u k) (u k)

/-- Definitional expansion of `ilqrLinB`. -/
theorem ilqrLinB_def
    (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    ilqrLinB f x₀ u k = jacU f (nlTrajectory f x₀ u k) (u k) := rfl

end ControlJacobian

/-- Control Jacobian of an affine-in-state-and-control system $f(x, u) = A x + B u$ equals $B$. -/
theorem jacU_linear {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ) (u : m → ℝ) :
    jacU (fun y v ↦ A *ᵥ y + B *ᵥ v) x u = B := by
  ext i j
  have hlin : fderiv ℝ (fun v ↦ A *ᵥ x + B *ᵥ v) u = B.mulVecLin.toContinuousLinearMap := by
    rw [fderiv_const_add]
    exact B.mulVecLin.toContinuousLinearMap.hasFDerivAt.fderiv
  have hmul : jacU (fun y v ↦ A *ᵥ y + B *ᵥ v) x u *ᵥ Pi.single j 1 = B *ᵥ Pi.single j 1 := by
    rw [jacU_mulVec_eq_fderiv, hlin]
    rfl
  simpa [Matrix.mulVec_single] using congr_fun hmul i

end Jacobians

section BackwardPass

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Backward Riccati-like matrix recursion $S_k$ indexed by remaining steps $r = N - k$. -/
@[expose] noncomputable def ilqrBackwardSRec (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N : ℕ) : ℕ → Matrix n n ℝ
  | 0 => Qf
  | r + 1 =>
      let k := N - 1 - r
      let Snext := ilqrBackwardSRec A B Q Qf R N r
      let Kk := ((B k)ᵀ * Snext * B k + R)⁻¹ * (B k)ᵀ * Snext * A k
      (A k)ᵀ * Snext * (A k - B k * Kk) + Q

/-- Forward-time-indexed backward-pass matrix $S_k$ on horizon $N$. -/
@[expose] noncomputable def ilqrBackwardS (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N k : ℕ) : Matrix n n ℝ :=
  ilqrBackwardSRec A B Q Qf R N (N - k)

/-- Definitional unfolding of `ilqrBackwardS`. -/
theorem ilqrBackwardS_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N k : ℕ) :
    ilqrBackwardS A B Q Qf R N k = ilqrBackwardSRec A B Q Qf R N (N - k) := rfl

/-- Terminal matrix $S_N = Q_f$. -/
@[simp, grind =]
lemma ilqrBackwardS_self (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N : ℕ) :
    ilqrBackwardS A B Q Qf R N N = Qf := by
  simp [ilqrBackwardS, ilqrBackwardSRec]

/-- State feedback gain $K_k = (B_k^\top S_{k+1} B_k + R)^{-1} B_k^\top S_{k+1} A_k$. -/
@[expose] noncomputable def ilqrGain (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N k : ℕ) : Matrix m n ℝ :=
  let Snext := ilqrBackwardS A B Q Qf R N (k + 1)
  ((B k)ᵀ * Snext * B k + R)⁻¹ * (B k)ᵀ * Snext * A k

/-- Definitional expansion of `ilqrGain`. -/
theorem ilqrGain_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N k : ℕ) :
    ilqrGain A B Q Qf R N k =
      ((B k)ᵀ * ilqrBackwardS A B Q Qf R N (k + 1) * B k + R)⁻¹ *
        (B k)ᵀ * ilqrBackwardS A B Q Qf R N (k + 1) * A k := rfl

/-- Costate feedback gain $K_k^v = (B_k^\top S_{k+1} B_k + R)^{-1} B_k^\top$. -/
@[expose] noncomputable def ilqrGainV (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N k : ℕ) : Matrix m n ℝ :=
  let Snext := ilqrBackwardS A B Q Qf R N (k + 1)
  ((B k)ᵀ * Snext * B k + R)⁻¹ * (B k)ᵀ

/-- Definitional expansion of `ilqrGainV`. -/
theorem ilqrGainV_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N k : ℕ) :
    ilqrGainV A B Q Qf R N k =
      ((B k)ᵀ * ilqrBackwardS A B Q Qf R N (k + 1) * B k + R)⁻¹ * (B k)ᵀ := rfl

/-- Nominal control gain $K_k^u = (B_k^\top S_{k+1} B_k + R)^{-1} R$. -/
@[expose] noncomputable def ilqrGainU (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N k : ℕ) : Matrix m m ℝ :=
  let Snext := ilqrBackwardS A B Q Qf R N (k + 1)
  ((B k)ᵀ * Snext * B k + R)⁻¹ * R

/-- Definitional expansion of `ilqrGainU`. -/
theorem ilqrGainU_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N k : ℕ) :
    ilqrGainU A B Q Qf R N k =
      ((B k)ᵀ * ilqrBackwardS A B Q Qf R N (k + 1) * B k + R)⁻¹ * R := rfl

/-- One backward step for `ilqrBackwardS` at $k < N$:
$S_k = A_k^\top S_{k+1} (A_k - B_k K_k) + Q$. -/
theorem ilqrBackwardS_of_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) {N k : ℕ} (hk : k < N) :
    ilqrBackwardS A B Q Qf R N k =
      (A k)ᵀ * ilqrBackwardS A B Q Qf R N (k + 1) *
          (A k - B k * ilqrGain A B Q Qf R N k) + Q := by
  rw [ilqrBackwardS_def, show N - k = (N - (k + 1)) + 1 by omega]
  dsimp only [ilqrBackwardSRec]
  rw [show N - 1 - (N - (k + 1)) = k by omega]
  rfl

/-- Backward costate vector recursion $v_k$ indexed by remaining steps $r = N - k$. -/
@[expose] noncomputable def ilqrBackwardVRec (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) : ℕ → n → ℝ
  | 0 => Qf *ᵥ (x N - xStar)
  | r + 1 =>
      let k := N - 1 - r
      let vnext := ilqrBackwardVRec A B Q Qf R xStar N x u r
      let Kk := ilqrGain A B Q Qf R N k
      (A k - B k * Kk)ᵀ *ᵥ vnext - Kkᵀ *ᵥ (R *ᵥ u k) + Q *ᵥ x k

/-- Forward-time-indexed backward costate vector $v_k$ on horizon $N$. -/
@[expose] noncomputable def ilqrBackwardV (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) : n → ℝ :=
  ilqrBackwardVRec A B Q Qf R xStar N x u (N - k)

/-- Definitional expansion of `ilqrBackwardV`. -/
theorem ilqrBackwardV_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    ilqrBackwardV A B Q Qf R xStar N x u k =
      ilqrBackwardVRec A B Q Qf R xStar N x u (N - k) := rfl

/-- Terminal costate vector $v_N = Q_f (x_N - x^*)$. -/
@[simp, grind =]
lemma ilqrBackwardV_self (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) :
    ilqrBackwardV A B Q Qf R xStar N x u N = Qf *ᵥ (x N - xStar) := by
  simp [ilqrBackwardV, ilqrBackwardVRec]

/-- One backward step for `ilqrBackwardV` at $k < N$:
$v_k = (A_k - B_k K_k)^\top v_{k+1} - K_k^\top R u_k + Q x_k$. -/
theorem ilqrBackwardV_of_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) {N : ℕ}
    (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) {k : ℕ} (hk : k < N) :
    ilqrBackwardV A B Q Qf R xStar N x u k =
      (A k - B k * ilqrGain A B Q Qf R N k)ᵀ *ᵥ
          ilqrBackwardV A B Q Qf R xStar N x u (k + 1) -
        (ilqrGain A B Q Qf R N k)ᵀ *ᵥ (R *ᵥ u k) + Q *ᵥ x k := by
  rw [ilqrBackwardV, show N - k = (N - (k + 1)) + 1 by omega]
  dsimp only [ilqrBackwardVRec]
  rw [show N - 1 - (N - (k + 1)) = k by omega]
  rfl

end BackwardPass

section ForwardPass

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Canonical forward-pass state rollout of one iLQR iteration from nominal `(x₀, u)`. -/
@[expose] noncomputable def ilqrForwardTrajectory (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 =>
      let A := ilqrLinA f x₀ u
      let B := ilqrLinB f x₀ u
      let xNom := nlTrajectory f x₀ u
      let xNew := ilqrForwardTrajectory f Q Qf R xStar N x₀ u k
      let du := -(ilqrGain A B Q Qf R N k *ᵥ (xNew - xNom k)) -
        ilqrGainV A B Q Qf R N k *ᵥ ilqrBackwardV A B Q Qf R xStar N xNom u (k + 1) -
        ilqrGainU A B Q Qf R N k *ᵥ u k
      f xNew (u k + du)

/-- Initial state of `ilqrForwardTrajectory`. -/
@[simp, grind =]
lemma ilqrForwardTrajectory_zero (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ilqrForwardTrajectory f Q Qf R xStar N x₀ u 0 = x₀ := rfl

/-- Control increment $\delta u_k = -K_k \delta x_k - K_k^v v_{k+1} - K_k^u u_k$ from equation `(4)`
of the paper. -/
@[expose] noncomputable def ilqrDeltaU (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) : m → ℝ :=
  let A := ilqrLinA f x₀ u
  let B := ilqrLinB f x₀ u
  let xNom := nlTrajectory f x₀ u
  let δx := ilqrForwardTrajectory f Q Qf R xStar N x₀ u k - xNom k;
  -(ilqrGain A B Q Qf R N k *ᵥ δx) -
    ilqrGainV A B Q Qf R N k *ᵥ ilqrBackwardV A B Q Qf R xStar N xNom u (k + 1) -
    ilqrGainU A B Q Qf R N k *ᵥ u k

/-- Definitional expansion of `ilqrDeltaU`. -/
theorem ilqrDeltaU_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    ilqrDeltaU f Q Qf R xStar N x₀ u k =
      -(ilqrGain (ilqrLinA f x₀ u) (ilqrLinB f x₀ u) Q Qf R N k *ᵥ
          (ilqrForwardTrajectory f Q Qf R xStar N x₀ u k - nlTrajectory f x₀ u k)) -
        ilqrGainV (ilqrLinA f x₀ u) (ilqrLinB f x₀ u) Q Qf R N k *ᵥ
          ilqrBackwardV (ilqrLinA f x₀ u) (ilqrLinB f x₀ u) Q Qf R xStar N
            (nlTrajectory f x₀ u) u (k + 1) -
        ilqrGainU (ilqrLinA f x₀ u) (ilqrLinB f x₀ u) Q Qf R N k *ᵥ u k := rfl

/-- One-step recursion for `ilqrForwardTrajectory`. -/
@[simp, grind =]
lemma ilqrForwardTrajectory_succ (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    ilqrForwardTrajectory f Q Qf R xStar N x₀ u (k + 1) =
      f (ilqrForwardTrajectory f Q Qf R xStar N x₀ u k)
        (u k + ilqrDeltaU f Q Qf R xStar N x₀ u k) := rfl

/-- One canonical iLQR control update $u_k^{\mathrm{new}} = u_k + \delta u_k$ for $k < N$,
leaving controls at $k \ge N$ at `0`. -/
@[expose] noncomputable def ilqrStep (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) : m → ℝ :=
  if k < N then u k + ilqrDeltaU f Q Qf R xStar N x₀ u k else 0

/-- Definitional expansion of `ilqrStep`. -/
theorem ilqrStep_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    ilqrStep f Q Qf R xStar N x₀ u k =
      if k < N then u k + ilqrDeltaU f Q Qf R xStar N x₀ u k else 0 := rfl

/-- One canonical iLQR step at stage $k < N$ equals $u_k + \delta u_k$. -/
@[simp, grind =]
lemma ilqrStep_of_lt (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) {k : ℕ} (hk : k < N) :
    ilqrStep f Q Qf R xStar N x₀ u k = u k + ilqrDeltaU f Q Qf R xStar N x₀ u k := by
  simp [ilqrStep, hk]

/-- One canonical iLQR step vanishes for stages $k \ge N$. -/
@[simp, grind =]
lemma ilqrStep_of_le (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) {k : ℕ} (hk : N ≤ k) :
    ilqrStep f Q Qf R xStar N x₀ u k = 0 := by
  simp [ilqrStep, not_lt_of_ge hk]

/-- Rollout under `ilqrStep` matches `ilqrForwardTrajectory` for all $k \le N$. -/
theorem nlTrajectory_ilqrStep (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ∀ k ≤ N, nlTrajectory f x₀ (ilqrStep f Q Qf R xStar N x₀ u) k =
      ilqrForwardTrajectory f Q Qf R xStar N x₀ u k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < N := Nat.lt_of_succ_le hk
    rw [nlTrajectory_succ, ilqrForwardTrajectory_succ, ih hlt.le,
      ilqrStep_of_lt _ _ _ _ _ _ _ _ hlt]

/-- Iterated iLQR control sequence after `l` iterations starting from `u₀`. -/
@[expose] noncomputable def ilqrIter (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (u₀ : ℕ → m → ℝ) : ℕ → ℕ → m → ℝ
  | 0 => u₀
  | l + 1 => ilqrStep f Q Qf R xStar N x₀ (ilqrIter f Q Qf R xStar N x₀ u₀ l)

/-- Zero-th iterate of `ilqrIter` equals the initial control `u₀`. -/
@[simp, grind =]
lemma ilqrIter_zero (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (u₀ : ℕ → m → ℝ) :
    ilqrIter f Q Qf R xStar N x₀ u₀ 0 = u₀ := rfl

/-- $(l+1)$-th iterate of `ilqrIter` applies `ilqrStep` to the $l$-th iterate. -/
@[simp, grind =]
lemma ilqrIter_succ (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (u₀ : ℕ → m → ℝ) (l : ℕ) :
    ilqrIter f Q Qf R xStar N x₀ u₀ (l + 1) =
      ilqrStep f Q Qf R xStar N x₀ (ilqrIter f Q Qf R xStar N x₀ u₀ l) := rfl

/-- Relative-difference stopping predicate after `l` iterations of Algorithm 1:
$|J_{\mathrm{old}} - J| / J_{\mathrm{old}} \le \texttt{tol}$, where iteration 0 uses the Algorithm 1
initialization $(J_{\mathrm{old}}, J) = (1, 1 + 2\texttt{tol})$ and iteration $l \ge 1$ compares
$J_{\mathrm{old}}$ against $J_l = J(x^{(l)}, u^{(l)})$. -/
@[expose] noncomputable def ilqrWhilePrevCost (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (u₀ : ℕ → m → ℝ) (tol : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1 + 2 * tol
  | l + 2 => ilqrCost f Q Qf R xStar N x₀ (ilqrIter f Q Qf R xStar N x₀ u₀ (l + 1))

/-- Current cost $J$ at iteration $l$ in the Algorithm 1 while-loop. -/
@[expose] noncomputable def ilqrWhileCurrCost (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (u₀ : ℕ → m → ℝ) (tol : ℝ) : ℕ → ℝ
  | 0 => 1 + 2 * tol
  | l + 1 => ilqrCost f Q Qf R xStar N x₀ (ilqrIter f Q Qf R xStar N x₀ u₀ (l + 1))

/-- Termination condition $|J_{\mathrm{old}} - J| / J_{\mathrm{old}} \le \texttt{tol}$ at step $l$
of Algorithm 1. -/
@[expose] def ilqrWhileConvergesAt (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (u₀ : ℕ → m → ℝ) (tol : ℝ) (l : ℕ) : Prop :=
  |ilqrWhilePrevCost f Q Qf R xStar N x₀ u₀ tol l -
      ilqrWhileCurrCost f Q Qf R xStar N x₀ u₀ tol l| /
    ilqrWhilePrevCost f Q Qf R xStar N x₀ u₀ tol l ≤ tol

/-- Definitional expansion of `ilqrWhileConvergesAt`. -/
theorem ilqrWhileConvergesAt_def (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (u₀ : ℕ → m → ℝ) (tol : ℝ) (l : ℕ) :
    ilqrWhileConvergesAt f Q Qf R xStar N x₀ u₀ tol l =
      (|ilqrWhilePrevCost f Q Qf R xStar N x₀ u₀ tol l -
          ilqrWhileCurrCost f Q Qf R xStar N x₀ u₀ tol l| /
        ilqrWhilePrevCost f Q Qf R xStar N x₀ u₀ tol l ≤ tol) := rfl

end ForwardPass

end ILQRAlgorithm

/-! ### 3. Bridges to `PaperLib` LQR/DDP Carriers and Algorithm 1 Index Erratum -/

section CanonicalBridges

private lemma lqtWeightQ_isSymm {n : Type*} {Q Qf : Matrix n n ℝ} (hQ : Q.IsSymm)
    (hQf : Qf.IsSymm) (N : ℕ) : ∀ j ≤ N, (lqtWeightQ Q Qf N j).IsSymm := fun j _ ↦ by
  by_cases hj : j = N <;> simp [lqtWeightQ, hj, hQ, hQf]

private lemma lqtWeightQ_posSemidef {n : Type*} {Q Qf : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (N : ℕ) :
    ∀ j ≤ N, (lqtWeightQ Q Qf N j).PosSemidef := fun j _ ↦ by
  by_cases hj : j = N <;> simp [lqtWeightQ, hj, hQ, hQf]

section LqtLqrBridges

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- `ilqrBackwardS` agrees with `Matrix.lqtStageP` on time-invariant $(A, B)$ and weights
`(lqtWeightQ Q Qf N, R)`. -/
theorem ilqrBackwardS_eq_lqtStageP (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N k : ℕ) :
    ilqrBackwardS (fun _ ↦ A) (fun _ ↦ B) Q Qf R N k =
      Matrix.lqtStageP (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R) N k := by
  rw [Matrix.lqtStageP_def, ilqrBackwardS_def]
  have hrec : ∀ r ≤ N,
      ilqrBackwardSRec (fun _ ↦ A) (fun _ ↦ B) Q Qf R N r =
        Matrix.lqtBackwardMat (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R) N r := by
    intro r hr
    induction r with
    | zero => simp [ilqrBackwardSRec, Matrix.lqtBackwardMat_zero]
    | succ r ih =>
      have hrle : r ≤ N := Nat.le_of_succ_le hr
      have hklt : N - 1 - r < N := by omega
      dsimp only [ilqrBackwardSRec]
      rw [Matrix.lqtBackwardMat_succ, ih hrle, lqtWeightQ_of_lt Q Qf hklt,
        Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
      set Snext :=
        Matrix.lqtBackwardMat (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R) N r
      have hcomm : Bᵀ * Snext * B + R = R + Bᵀ * Snext * B := add_comm _ _
      rw [hcomm]
      simp only [Matrix.mul_sub, Matrix.mul_assoc]
      abel
  exact hrec (N - k) (Nat.sub_le N k)

/-- `ilqrBackwardS` agrees with `Matrix.lqtDdpStageP` on time-invariant $(A, B)$ and weights
`(lqtWeightQ Q Qf N, R)`. -/
theorem ilqrBackwardS_eq_lqtDdpStageP (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.IsSymm) (hQf : Qf.IsSymm)
    (hR : R.IsSymm) (N k : ℕ) :
    ilqrBackwardS (fun _ ↦ A) (fun _ ↦ B) Q Qf R N k =
      Matrix.lqtDdpStageP (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R) N k := by
  rw [ilqrBackwardS_eq_lqtStageP A B Q Qf R N k,
    Matrix.lqtDdpStageP_eq_lqtStageP (fun _ ↦ A) (fun _ ↦ B)
      (lqtWeightQ_isSymm hQ hQf N) (fun _ _ ↦ hR) k]

/-- `ilqrGain` agrees with `Matrix.lqtFeedbackGain` on time-invariant $(A, B)$ and weights
`(lqtWeightQ Q Qf N, R)`. -/
theorem ilqrGain_eq_lqtFeedbackGain (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N k : ℕ) :
    ilqrGain (fun _ ↦ A) (fun _ ↦ B) Q Qf R N k =
      Matrix.lqtFeedbackGain (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R) N k := by
  rw [ilqrGain_def, ilqrBackwardS_eq_lqtStageP A B Q Qf R N (k + 1),
    Matrix.lqtFeedbackGain_def, Matrix.lqrGain_def, Matrix.lqrControlHessian_def,
    add_comm R (Bᵀ * _ * B)]
  simp only [Matrix.mul_assoc]

/-- `ilqrGain` agrees with `Matrix.lqtDdpGain` on time-invariant $(A, B)$ and weights
`(lqtWeightQ Q Qf N, R)`. -/
theorem ilqrGain_eq_lqtDdpGain (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.IsSymm) (hQf : Qf.IsSymm)
    (hR : R.IsSymm) (N k : ℕ) :
    ilqrGain (fun _ ↦ A) (fun _ ↦ B) Q Qf R N k =
      Matrix.lqtDdpGain (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R) N k := by
  rw [ilqrGain_eq_lqtFeedbackGain A B Q Qf R N k,
    Matrix.lqtDdpGain_eq_lqtFeedbackGain (fun _ ↦ A) (fun _ ↦ B)
      (lqtWeightQ_isSymm hQ hQf N) (fun _ _ ↦ hR) k]

/-- On a DT-LTI system with PSD state costs $Q, Q_f$ and PD control cost $R$, the backward
costate vector $v_k$ satisfies $v_k = P_k x_k^{\mathrm{nom}} - q_k$ for all $k \le N$. -/
theorem ilqrBackwardV_eq_lqtStageP_sub_lqtStageQ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef)
    (hR : R.PosDef) (xStar : n → ℝ) {N : ℕ} (x₀ : n → ℝ) (u : ℕ → m → ℝ) {k : ℕ}
    (hk : k ≤ N) :
    ilqrBackwardV (fun _ ↦ A) (fun _ ↦ B) Q Qf R xStar N
        (nlTrajectory (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u) u k =
      Matrix.lqtStageP (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R) N k *ᵥ
          nlTrajectory (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u k -
        Matrix.lqtStageQ (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R)
          (lqtTargetRef xStar N) N k := by
  have hQ' := lqtWeightQ_posSemidef hQ hQf N
  have hR' : ∀ j < N, (R : Matrix m m ℝ).PosDef := fun _ _ ↦ hR
  have hQsymm : Q.IsSymm := hQ.isHermitian.isSymm
  have hQfsymm : Qf.IsSymm := hQf.isHermitian.isSymm
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hQsymm' := lqtWeightQ_isSymm hQsymm hQfsymm N
  have hRsymm' : ∀ j < N, (R : Matrix m m ℝ).IsSymm := fun _ _ ↦ hRsymm
  have hrec : ∀ r ≤ N,
      ilqrBackwardV (fun _ ↦ A) (fun _ ↦ B) Q Qf R xStar N
          (nlTrajectory (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u) u (N - r) =
        Matrix.lqtStageP (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R) N (N - r) *ᵥ
            nlTrajectory (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u (N - r) -
          Matrix.lqtStageQ (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R)
            (lqtTargetRef xStar N) N (N - r) := by
    intro r hr
    induction r with
    | zero =>
      simp [Matrix.mulVec_sub]
    | succ r ih =>
      have hklt : N - (r + 1) < N := by omega
      let j := N - (r + 1)
      have hj1 : j + 1 = N - r := by omega
      have ih_j1 := ih (Nat.le_of_succ_le hr)
      rw [← hj1] at ih_j1
      let Pnext :=
        Matrix.lqtStageP (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R) N (j + 1)
      let qnext :=
        Matrix.lqtStageQ (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R)
          (lqtTargetRef xStar N) N (j + 1)
      let K :=
        Matrix.lqtFeedbackGain (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R) N j
      let S := Matrix.lqrControlHessian B R Pnext
      have hSunit : IsUnit S := by
        dsimp only [S, Pnext, j]
        exact Matrix.isUnit_lqtControlHessian_stage (fun _ ↦ A) (fun _ ↦ B) hQ' hR' hklt
      have hPsymm : Pnext.IsSymm := by
        dsimp only [Pnext]
        exact Matrix.isSymm_lqtStageP (fun _ ↦ A) (fun _ ↦ B) hQsymm' hRsymm' (j + 1)
      have hSK : S * K = Bᵀ * Pnext * A := by
        dsimp only [S, K, Pnext] at hSunit ⊢
        exact Matrix.lqrControlHessian_mul_lqtFeedbackGain
          (A := fun _ ↦ A) (B := fun _ ↦ B) (Q := lqtWeightQ Q Qf N) (R := fun _ ↦ R)
          (N := N) (k := j) hSunit
      have hKS : Kᵀ * S = Aᵀ * Pnext * B := by
        dsimp only [S, K, Pnext] at hSunit hPsymm ⊢
        exact Matrix.transpose_lqtFeedbackGain_mul_lqrControlHessian
          (A := fun _ ↦ A) (B := fun _ ↦ B) (Q := lqtWeightQ Q Qf N) (R := fun _ ↦ R)
          (N := N) (k := j) hRsymm hPsymm hSunit
      have hKeq : ilqrGain (fun _ ↦ A) (fun _ ↦ B) Q Qf R N j = K :=
        ilqrGain_eq_lqtFeedbackGain A B Q Qf R N j
      have hPj :
          Matrix.lqtStageP (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R) N j =
            Q + Aᵀ * Pnext * A - Kᵀ * Bᵀ * Pnext * A := by
        rw [Matrix.lqtStageP_of_lt _ _ _ _ hklt, lqtWeightQ_of_lt Q Qf hklt,
          Matrix.riccatiStep_def, ← hSK, Matrix.mul_assoc (Aᵀ * Pnext * B) S⁻¹ (S * K),
          ← Matrix.mul_assoc S⁻¹ S K,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hSunit),
          Matrix.one_mul, ← hKS, Matrix.mul_assoc Kᵀ S K, hSK]
        dsimp only [Pnext, j]
        simp only [Matrix.mul_assoc]
      have hqj :
          Matrix.lqtStageQ (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R)
              (lqtTargetRef xStar N) N j =
            (A - B * K)ᵀ *ᵥ qnext := by
        rw [Matrix.lqtStageQ_of_lt _ _ _ _ _ hklt, lqtWeightQ_of_lt Q Qf hklt,
          lqtTargetRef_of_lt xStar hklt, Matrix.mulVec_zero, add_zero]
      have hUcoeff : ((A - B * K)ᵀ * Pnext * B - Kᵀ * R) *ᵥ u j = 0 := by
        have hmat : (A - B * K)ᵀ * Pnext * B - Kᵀ * R = 0 := by
          rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.transpose_mul]
          have hSdef : S = R + Bᵀ * Pnext * B := Matrix.lqrControlHessian_def B R Pnext
          have hKB : Kᵀ * (Bᵀ * (Pnext * B)) + Kᵀ * R = Aᵀ * (Pnext * B) := by
            calc
              Kᵀ * (Bᵀ * (Pnext * B)) + Kᵀ * R
                = Kᵀ * (Bᵀ * Pnext * B + R) := by
                    rw [← Matrix.mul_add]; simp only [Matrix.mul_assoc]
              _ = Kᵀ * S := by rw [hSdef, add_comm]
              _ = Aᵀ * (Pnext * B) := by simpa only [Matrix.mul_assoc] using hKS
          simp only [Matrix.mul_assoc]
          rw [sub_sub, hKB, sub_self]
        rw [hmat, Matrix.zero_mulVec]
      rw [ilqrBackwardV_of_lt _ _ _ _ _ _ _ _ hklt]
      dsimp only [j] at ih_j1 hKeq hPj hqj hUcoeff
      rw [ih_j1, hKeq, nlTrajectory_succ, hPj, hqj]
      dsimp only [Pnext, qnext, j]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.add_mulVec]
      have h1 :
          (A - B * K)ᵀ *ᵥ (Pnext *ᵥ (A *ᵥ nlTrajectory (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u j)) =
            ((A - B * K)ᵀ * Pnext * A) *ᵥ nlTrajectory (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u j := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have h2 : (A - B * K)ᵀ *ᵥ (Pnext *ᵥ (B *ᵥ u j)) =
          ((A - B * K)ᵀ * Pnext * B) *ᵥ u j := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have h3 : Kᵀ *ᵥ (R *ᵥ u j) = (Kᵀ * R) *ᵥ u j := Matrix.mulVec_mulVec (u j) Kᵀ R
      have hA_expand : (A - B * K)ᵀ * Pnext * A = Aᵀ * Pnext * A - Kᵀ * Bᵀ * Pnext * A := by
        rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.transpose_mul]
      dsimp only [Pnext, qnext, j] at h1 h2 hUcoeff
      rw [h1, h2, h3, hA_expand, Matrix.sub_mulVec]
      have hsub_u : ((A - B * K)ᵀ * Pnext * B) *ᵥ u j - (Kᵀ * R) *ᵥ u j = 0 := by
        rw [← Matrix.sub_mulVec, hUcoeff]
      rw [← sub_eq_zero]
      calc
        ((Aᵀ * Pnext * A) *ᵥ nlTrajectory (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u j -
            (Kᵀ * Bᵀ * Pnext * A) *ᵥ nlTrajectory (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u j +
          ((A - B * K)ᵀ * Pnext * B) *ᵥ u j - (A - B * K)ᵀ *ᵥ qnext - (Kᵀ * R) *ᵥ u j +
          Q *ᵥ nlTrajectory (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u j) -
          (Q *ᵥ nlTrajectory (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u j +
            (Aᵀ * Pnext * A) *ᵥ nlTrajectory (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u j -
            (Kᵀ * Bᵀ * Pnext * A) *ᵥ nlTrajectory (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u j -
            (A - B * K)ᵀ *ᵥ qnext)
          = ((A - B * K)ᵀ * Pnext * B) *ᵥ u j - (Kᵀ * R) *ᵥ u j := by abel
        _ = 0 := hsub_u
  simpa [Nat.sub_sub_self hk] using hrec (N - k) (Nat.sub_le N k)

/-- `ilqrBackwardV` agrees with `Matrix.lqtDdpStageV` on a DT-LTI system for $k \le N$. -/
theorem ilqrBackwardV_eq_lqtDdpStageV (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef)
    (hR : R.PosDef) (xStar : n → ℝ) {N : ℕ} (x₀ : n → ℝ) (u : ℕ → m → ℝ) {k : ℕ}
    (hk : k ≤ N) :
    ilqrBackwardV (fun _ ↦ A) (fun _ ↦ B) Q Qf R xStar N
        (nlTrajectory (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u) u k =
      Matrix.lqtDdpStageV (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R)
        (lqtTargetRef xStar N) N x₀ u k := by
  rw [ilqrBackwardV_eq_lqtStageP_sub_lqtStageQ A B hQ hQf hR xStar x₀ u hk,
    Matrix.lqtDdpStageV_eq (fun _ ↦ A) (fun _ ↦ B) (lqtTargetRef xStar N)
      (lqtWeightQ_posSemidef hQ hQf N) (fun _ _ ↦ hR) x₀ u hk,
    nlTrajectory_linear_eq_tvControlTrajectory]

/-- For zero target $x^* = 0$, `Matrix.lqtStageP` with `lqtWeightQ Q Qf N` coincides with
`Matrix.riccatiIter A B Q R Qf (N - k)`. -/
theorem lqtStageP_lqtWeightQ_eq_riccatiIter (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N k : ℕ) :
    Matrix.lqtStageP (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R) N k =
      Matrix.riccatiIter A B Q R Qf (N - k) := by
  rw [Matrix.lqtStageP_def]
  have hrec : ∀ r ≤ N,
      Matrix.lqtBackwardMat (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R) N r =
        Matrix.riccatiIter A B Q R Qf r := by
    intro r hr
    induction r with
    | zero => simp [Matrix.lqtBackwardMat_zero, Matrix.riccatiIter_zero]
    | succ r ih =>
      have hrle : r ≤ N := Nat.le_of_succ_le hr
      have hklt : N - 1 - r < N := by omega
      rw [Matrix.lqtBackwardMat_succ, lqtWeightQ_of_lt Q Qf hklt, ih hrle, Matrix.riccatiIter_succ]
  exact hrec (N - k) (Nat.sub_le N k)

/-- For zero target $x^* = 0$, `Matrix.lqtOptimalTrajectory` with `lqtWeightQ Q Qf N` coincides
with `Matrix.lqrOptimalTrajectory A B Q R Qf N x₀`. -/
theorem lqtOptimalTrajectory_zero_eq_lqrOptimalTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N : ℕ) (x₀ : n → ℝ) (k : ℕ) :
    Matrix.lqtOptimalTrajectory (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R)
        (lqtTargetRef 0 N) N x₀ k =
      Matrix.lqrOptimalTrajectory A B Q R Qf N x₀ k := by
  have href : lqtTargetRef (0 : n → ℝ) N = 0 := by
    funext j
    by_cases hj : j = N <;> simp [lqtTargetRef, hj]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Matrix.lqtOptimalTrajectory_succ, Matrix.lqrOptimalTrajectory_succ, ih]
    by_cases hk : k < N
    · simp only [hk, ↓reduceIte, href, Matrix.lqtFeedforward_zero_eq_zero, add_zero,
        Matrix.lqtFeedbackGain_def, lqtStageP_lqtWeightQ_eq_riccatiIter,
        show N - (k + 1) = N - 1 - k by omega]
    · simp only [hk, ↓reduceIte]

/-- For zero target $x^* = 0$, `Matrix.lqtOptimalControl` with `lqtWeightQ Q Qf N` coincides with
`Matrix.lqrOptimalControl A B Q R Qf N x₀`. -/
theorem lqtOptimalControl_zero_eq_lqrOptimalControl (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (N : ℕ) (x₀ : n → ℝ) (k : ℕ) :
    Matrix.lqtOptimalControl (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R)
        (lqtTargetRef 0 N) N x₀ k =
      Matrix.lqrOptimalControl A B Q R Qf N x₀ k := by
  have href : lqtTargetRef (0 : n → ℝ) N = 0 := by
    funext j
    by_cases hj : j = N <;> simp [lqtTargetRef, hj]
  by_cases hk : k < N
  · rw [Matrix.lqtOptimalControl_of_lt _ _ _ _ _ _ _ hk,
      Matrix.lqrOptimalControl_of_lt _ _ _ _ _ _ _ hk, href, Matrix.lqtFeedforward_zero_eq_zero,
      add_zero, Matrix.lqtFeedbackGain_def, lqtStageP_lqtWeightQ_eq_riccatiIter,
      ← href, lqtOptimalTrajectory_zero_eq_lqrOptimalTrajectory,
      show N - (k + 1) = N - 1 - k by omega]
  · have hle : N ≤ k := Nat.le_of_not_lt hk
    rw [Matrix.lqtOptimalControl_of_le _ _ _ _ _ _ _ hle,
      Matrix.lqrOptimalControl_of_le _ _ _ _ _ _ _ hle]

end LqtLqrBridges

section ForwardStepBridges

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private lemma ilqr_linear_stage_update (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef)
    (hR : R.PosDef) (xStar : n → ℝ) {N : ℕ} (x₀ : n → ℝ) (u : ℕ → m → ℝ) {k : ℕ} (hk : k < N)
    (xNew : n → ℝ) :
    let Alin := ilqrLinA (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u
    let Blin := ilqrLinB (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u
    let xNom := nlTrajectory (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u
    u k + (-(ilqrGain Alin Blin Q Qf R N k *ᵥ (xNew - xNom k)) -
        ilqrGainV Alin Blin Q Qf R N k *ᵥ
          ilqrBackwardV Alin Blin Q Qf R xStar N xNom u (k + 1) -
        ilqrGainU Alin Blin Q Qf R N k *ᵥ u k) =
      -(Matrix.lqtFeedbackGain (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R) N k *ᵥ
          xNew) +
        Matrix.lqtFeedforward (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R)
          (lqtTargetRef xStar N) N k := by
  have hQsymm : Q.IsSymm := hQ.isHermitian.isSymm
  have hQfsymm : Qf.IsSymm := hQf.isHermitian.isSymm
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hAlin : ilqrLinA (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u = (fun _ ↦ A) := by
    funext j; rw [ilqrLinA_def, jacX_linear]
  have hBlin : ilqrLinB (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u = (fun _ ↦ B) := by
    funext j; rw [ilqrLinB_def, jacU_linear]
  dsimp only
  rw [hAlin, hBlin]
  let xNom := nlTrajectory (fun x v ↦ A *ᵥ x + B *ᵥ v) x₀ u
  let Pnext :=
    Matrix.lqtStageP (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R) N (k + 1)
  let qnext :=
    Matrix.lqtStageQ (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R)
      (lqtTargetRef xStar N) N (k + 1)
  let S := Matrix.lqrControlHessian B R Pnext
  let K :=
    Matrix.lqtFeedbackGain (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R) N k
  let kff :=
    Matrix.lqtFeedforward (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R)
      (lqtTargetRef xStar N) N k
  have hSunit : IsUnit S := by
    dsimp only [S, Pnext]
    exact Matrix.isUnit_lqtControlHessian_stage (fun _ ↦ A) (fun _ ↦ B)
      (lqtWeightQ_posSemidef hQ hQf N) (fun _ _ ↦ hR) hk
  have hSdef : Bᵀ * Pnext * B + R = S := by
    dsimp only [S]
    rw [Matrix.lqrControlHessian_def, add_comm]
  have hkff_eq : S⁻¹ *ᵥ (Bᵀ *ᵥ qnext) = kff := by
    dsimp only [kff, S, Pnext, qnext]
    rw [Matrix.lqtFeedforward_def]
  have hSK : S⁻¹ *ᵥ (Bᵀ *ᵥ (Pnext *ᵥ (A *ᵥ xNom k))) = K *ᵥ xNom k := by
    dsimp only [K, S, Pnext]
    rw [Matrix.lqtFeedbackGain_def, Matrix.lqrGain_def]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hSB : S⁻¹ *ᵥ (Bᵀ *ᵥ (Pnext *ᵥ (B *ᵥ u k)) + R *ᵥ u k) = u k := by
    have hsum : Bᵀ *ᵥ (Pnext *ᵥ (B *ᵥ u k)) + R *ᵥ u k = S *ᵥ u k := by
      dsimp only [S]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, add_comm,
        ← Matrix.lqrControlHessian_def]
    rw [hsum, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hSunit), Matrix.one_mulVec]
  rw [ilqrGain_eq_lqtFeedbackGain A B Q Qf R N k,
    ilqrBackwardV_eq_lqtStageP_sub_lqtStageQ A B hQ hQf hR xStar x₀ u hk,
    ilqrGainV_def, ilqrGainU_def, ilqrBackwardS_eq_lqtStageP A B Q Qf R N (k + 1)]
  change u k + (-(K *ᵥ (xNew - xNom k)) -
    ((Bᵀ * Pnext * B + R)⁻¹ * Bᵀ) *ᵥ (Pnext *ᵥ xNom (k + 1) - qnext) -
    ((Bᵀ * Pnext * B + R)⁻¹ * R) *ᵥ u k) = -(K *ᵥ xNew) + kff
  rw [hSdef, show xNom (k + 1) = A *ᵥ xNom k + B *ᵥ u k from nlTrajectory_succ _ x₀ u k,
    ← Matrix.mulVec_mulVec _ S⁻¹ Bᵀ, ← Matrix.mulVec_mulVec _ S⁻¹ R]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_add]
  rw [hkff_eq, hSK]
  have hSB' : S⁻¹ *ᵥ (Bᵀ *ᵥ (Pnext *ᵥ (B *ᵥ u k))) + S⁻¹ *ᵥ (R *ᵥ u k) = u k := by
    rw [← Matrix.mulVec_add, hSB]
  rw [← sub_eq_zero]
  calc
    (u k + (-(K *ᵥ xNew - K *ᵥ xNom k) -
        (K *ᵥ xNom k + S⁻¹ *ᵥ (Bᵀ *ᵥ (Pnext *ᵥ (B *ᵥ u k))) - kff) -
        S⁻¹ *ᵥ (R *ᵥ u k)) - (-(K *ᵥ xNew) + kff))
      = u k - (S⁻¹ *ᵥ (Bᵀ *ᵥ (Pnext *ᵥ (B *ᵥ u k))) + S⁻¹ *ᵥ (R *ᵥ u k)) := by abel
    _ = u k - u k := by rw [hSB']
    _ = 0 := sub_self (u k)

/-- Forward rollout of one iLQR step on a DT-LTI system equals `Matrix.lqtOptimalTrajectory`. -/
theorem ilqrForwardTrajectory_eq_lqtOptimalTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef)
    (hR : R.PosDef) (xStar : n → ℝ) (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) {k : ℕ}
    (hk : k ≤ N) :
    ilqrForwardTrajectory (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀ u k =
      Matrix.lqtOptimalTrajectory (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R)
        (lqtTargetRef xStar N) N x₀ k := by
  induction k with
  | zero => simp
  | succ j ih =>
    have hjlt : j < N := Nat.lt_of_succ_le hk
    rw [ilqrForwardTrajectory_succ, Matrix.lqtOptimalTrajectory_succ]
    simp only [hjlt, ↓reduceIte]
    rw [ilqrDeltaU_def, ilqr_linear_stage_update A B hQ hQf hR xStar x₀ u hjlt, ih hjlt.le]

/-- One iLQR step on a DT-LTI system with PSD state costs and PD control cost equals
`Matrix.lqtOptimalControl` for `lqtWeightQ` and `lqtTargetRef`. -/
theorem ilqrStep_eq_lqtOptimalControl_of_linear (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef)
    (hR : R.PosDef) (xStar : n → ℝ) (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    ilqrStep (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀ u k =
      Matrix.lqtOptimalControl (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R)
        (lqtTargetRef xStar N) N x₀ k := by
  by_cases hk : k < N
  · rw [ilqrStep_of_lt _ _ _ _ _ _ _ _ hk,
      Matrix.lqtOptimalControl_of_lt _ _ _ _ _ _ _ hk, ilqrDeltaU_def,
      ilqrForwardTrajectory_eq_lqtOptimalTrajectory A B hQ hQf hR xStar N x₀ u hk.le,
      ilqr_linear_stage_update A B hQ hQf hR xStar x₀ u hk]
  · have hle : N ≤ k := Nat.le_of_not_lt hk
    rw [ilqrStep_of_le _ _ _ _ _ _ _ _ hle, Matrix.lqtOptimalControl_of_le _ _ _ _ _ _ _ hle]

/-- One iLQR step on a DT-LTI system with PSD state costs and PD control cost equals
`Matrix.lqtDdpControl` for `lqtWeightQ` and `lqtTargetRef`. -/
theorem ilqrStep_eq_lqtDdpControl_of_linear (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef)
    (hR : R.PosDef) (xStar : n → ℝ) (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    ilqrStep (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R xStar N x₀ u k =
      Matrix.lqtDdpControl (fun _ ↦ A) (fun _ ↦ B) (lqtWeightQ Q Qf N) (fun _ ↦ R)
        (lqtTargetRef xStar N) N x₀ u k := by
  rw [ilqrStep_eq_lqtOptimalControl_of_linear A B hQ hQf hR xStar N x₀ u k,
    Matrix.lqtDdpControl_eq_lqtOptimalControl _ _ _
      (lqtWeightQ_posSemidef hQ hQf N) (fun _ _ ↦ hR) x₀ u k]

/-- One iLQR step on a DT-LTI system with zero target $x^* = 0$, PSD state costs $Q, Q_f$, and
PD control cost $R$ recovers the exact finite-horizon DT-LQR optimal control. -/
theorem ilqrStep_linear_zero_eq_lqrOptimalControl (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef)
    (hR : R.PosDef) (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    ilqrStep (fun x v ↦ A *ᵥ x + B *ᵥ v) Q Qf R 0 N x₀ u k =
      Matrix.lqrOptimalControl A B Q R Qf N x₀ k := by
  rw [ilqrStep_eq_lqtOptimalControl_of_linear A B hQ hQf hR 0 N x₀ u k,
    lqtOptimalControl_zero_eq_lqrOptimalControl]

/-- Literal Algorithm 1 forward update from line 172 (`u_{k+1} = u_k + δu_k`), preserving `u_0`
unchanged and overwriting `u_{k+1}` instead of `u_k`. -/
@[expose] noncomputable def alg1LiteralStep (f : (n → ℝ) → (m → ℝ) → (n → ℝ))
    (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ) (xStar : n → ℝ) (N : ℕ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) : ℕ → m → ℝ
  | 0 => u 0
  | k + 1 =>
      if k < N then u k + ilqrDeltaU f Q Qf R xStar N x₀ u k else u (k + 1)

/-- Counterexample to the literal Algorithm 1 line 172 index-shift typo: on the 1D LTI system
$x_{k+1} = x_k + u_k$ with $N = 1$, $Q = Q_f = R = 1$, $x_0 = 1$, $x^* = 0$, $u^{(0)} = 0$,
literal `alg1LiteralStep` leaves $u_0 = 0$ (failing to match DT-LQR optimal $u^*_0 = -1/2$), whereas
`ilqrStep` recovers the exact DT-LQR optimal control $-1/2$. -/
theorem alg1Literal_index_shift_counterexample :
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x u ↦ 1 *ᵥ x + 1 *ᵥ u
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Qf : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x₀ : Fin 1 → ℝ := fun _ ↦ 1
    let u₀ : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
    alg1LiteralStep f Q Qf R 0 1 x₀ u₀ 0 0 = 0 ∧
      ilqrStep f Q Qf R 0 1 x₀ u₀ 0 0 = -1 / 2 ∧
      Matrix.lqrOptimalControl 1 1 Q R Qf 1 x₀ 0 0 = -1 / 2 := by
  intro f Q Qf R x₀ u₀
  have hHess : Matrix.lqrControlHessian (1 : Matrix (Fin 1) (Fin 1) ℝ) R Qf = (2 : ℝ) • 1 := by
    ext i j
    rw [Matrix.lqrControlHessian_def, Fin.eq_zero i, Fin.eq_zero j]
    simp [R, Qf]
    norm_num
  have hinv : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (1 / 2 : ℝ) • 1 := by
    apply Matrix.inv_eq_right_inv
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp
  have hlqr_val : Matrix.lqrOptimalControl 1 1 Q R Qf 1 x₀ 0 0 = -1 / 2 := by
    rw [Matrix.lqrOptimalControl_of_lt _ _ _ _ _ _ _ (by decide : 0 < 1)]
    simp [Matrix.lqrGain_def, Matrix.riccatiIter_zero, hHess, hinv, x₀, Matrix.mulVec, dotProduct]
    norm_num
  have hstep : ilqrStep f Q Qf R 0 1 x₀ u₀ 0 0 =
      Matrix.lqrOptimalControl 1 1 Q R Qf 1 x₀ 0 0 := by
    simpa [f] using congr_fun (ilqrStep_linear_zero_eq_lqrOptimalControl
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      Matrix.PosSemidef.one Matrix.PosSemidef.one Matrix.PosDef.one 1 x₀ u₀ 0) 0
  exact ⟨rfl, by rw [hstep, hlqr_val], hlqr_val⟩

end ForwardStepBridges

end CanonicalBridges

end Papers.arxiv_2012_02305
