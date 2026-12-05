module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad and Gionata Cimini,
   "Reduction of the Number of Variables in Parametric Constrained Least-Squares Problems",
   arXiv:2012.10423 (v1), https://arxiv.org/abs/2012.10423v1. Original paper copyright (c) 2020
   Alberto Bemporad and Gionata Cimini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2012_10423.EqualityElimination
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# MPC Dynamics, Least-Squares Cost, Standard Condensing, and Conditioning

Lean 4 formalization of the Model Predictive Control (MPC) state-space rollout, band-matrix
equality constraints, block-diagonal least-squares objective, standard condensing `(F, f)`,
`EqualityElimination` bridge, and L842 conditioning analysis from Section 5 of Alberto Bemporad
and Gionata Cimini, *Reduction of the Number of Variables in Parametric Constrained Least-Squares
Problems* (`arXiv:2012.10423v1`).

## Main declarations

- **Rollout & constraints**: `ltvRollout`, `ltvRollout_eq_stateRollout`,
  `ltvRollout_const_eq_controlTrajectory`, `mpcVarEquiv`, `mpcEqRowEquiv`, `mpcInputEquiv`,
  `uPart`, `xPart`, `stackMPC`, `mpcEqualityMatrix`, `mpcEqualityRhs`,
  `mpcEqualityMatrix_mulVec_eq_rhs_iff`, `mpcEqualityMatrix_vecMul_injective`,
  `posDef_mpcEqualityMatrix_mul_transpose`, `rank_mpcEqualityMatrix`.
- **Cost & condensing**: `mpcCostMatrix`, `mpcCostRhs`, `mpcOutputCostRhs`,
  `mpcLeastSquaresCost`, `mpcLeastSquaresCost_eq_sum`, `mpcLeastSquaresCost_output_eq_sum`,
  `mpcLeastSquaresCost_eq_pclsCost_reindex`, `mpcLeastSquaresCost_eq_pclsCost`, `transitionProd`,
  `ltvRollout_eq_transitionProd_add_sum`, `condenseF`, `condensef`,
  `mpcEqualityMatrix_mul_condenseF`, `mpcEqualityMatrix_mulVec_condensef`,
  `mpcEqualityMatrix_mulVec_eq_rhs_iff_exists_condense`.
- **`EqualityElimination` bridge & L842**: `mpcEqualityMatrixFin`, `rank_mpcEqualityMatrixFin`,
  `mpcEqualityMatrixFin_dim_le`, `exists_qr_eq_elim_mpc`, `isPCLSOpt_mpc_zOfS_iff`,
  `exists_counterexample_condense_kappa_sq_ne`, `exists_counterexample_qr_kappa_sq_lt`.

## Source correspondence

In `input_parameterization_arxiv.tex` (`arXiv:2012.10423v1`),
Section 5 (`\label{eq:dynamics}`, `\label{eq:model-constraints}`, `\label{eq:linear-cost}`,
`\label{eq:linear-response}`, `\label{eq:stdcond_Zz}`, `\label{eq:pCLS-generic}`, Example
`ex:QR-LTI-unstable`, L842) maps to `ltvRollout`, `mpcEqualityMatrix`, `mpcEqualityRhs`,
`mpcCostMatrix`, `mpcLeastSquaresCost_eq_pclsCost`, `transitionProd`, `condenseF`, `condensef`,
`mpcEqualityMatrixFin`, `exists_qr_eq_elim_mpc`, `isPCLSOpt_mpc_zOfS_iff`,
`exists_counterexample_condense_kappa_sq_ne`, and `exists_counterexample_qr_kappa_sq_lt`.

## Formalization Notes

1. **Missing minus sign in `\label{eq:model-constraints}` (`arXiv:2012.10423v1`, Sec. 5, p. 5,
   L747)**: row `0` prints `B_0 u_0 - I x_1 = A_0 x_0` instead of `-A_0 x_0`. `mpcEqualityRhs`
   uses `-A_0 x_0`, and `mpcEqualityMatrix_not_eq_unnegated_rhs` refutes the unnegated formula.
2. **Condensed Hessian conditioning claim `\kappa(A_r' A_r) = \kappa^2(A)` (`arXiv:2012.10423v1`,
   Sec. 5, Example `ex:QR-LTI-unstable`, p. 7, L842)**: while `\kappa(A_r^\top A_r) = \kappa(A_r)^2`
   holds for full-column-rank `A_r` (`genCond_transpose_mul_self`), `\kappa(A_r^\top A_r)` need not
   equal `\kappa(A)^2`. Standard condensing (`A_0 = 2 I_1, B_0 = I_1, T = 2`, `A = I_4`) gives
   `\kappa(A_r^\top A_r) \ge 5 > 1 = \kappa(A)^2` (`exists_counterexample_condense_kappa_sq_ne`);
   QR elimination (`A = \mathrm{diag}(2, 1, 1)`, `C = [1\ 0\ 0]`) gives
   `\kappa((A Q_2)^\top (A Q_2)) = 1 < 4 = \kappa(A)^2` (`exists_counterexample_qr_kappa_sq_lt`).
-/

@[expose] public section

namespace Papers.arxiv_2012_10423

open scoped Matrix

/-! ### 1. Linear State-Space Rollout and Band-Matrix MPC Equality Constraints -/

section DynamicsAndEqualityConstraints

/-- Linear time-varying state trajectory $x_{k+1} = \mathcal{A}_k x_k + \mathcal{B}_k u_k$. -/
def ltvRollout {nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    ℕ → Fin nx → ℝ
  | 0 => x₀
  | k + 1 => A k *ᵥ ltvRollout A B x₀ u k + B k *ᵥ u k

/-- Structural `Nat.rec` characterization of `ltvRollout`. -/
theorem ltvRollout_def {nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    ltvRollout A B x₀ u = Nat.rec x₀ (fun k xk ↦ A k *ᵥ xk + B k *ᵥ u k) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [ltvRollout, ih]

@[simp, grind =] lemma ltvRollout_zero {nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    ltvRollout A B x₀ u 0 = x₀ := rfl

@[simp, grind =] lemma ltvRollout_succ {nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (k : ℕ) :
    ltvRollout A B x₀ u (k + 1) = A k *ᵥ ltvRollout A B x₀ u k + B k *ᵥ u k := rfl

/-- Equivalence of `ltvRollout` with `Dynamics.stateRollout`. -/
theorem ltvRollout_eq_stateRollout {nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    ltvRollout A B x₀ u = Dynamics.stateRollout (fun k x uk ↦ A k *ᵥ x + B k *ᵥ uk) x₀ u := by
  funext k; induction k with
  | zero => rfl | succ k ih => rw [ltvRollout_succ, Dynamics.stateRollout_succ, ih]

/-- For constant `(A₀, B₀)`, `ltvRollout` agrees with `Matrix.controlTrajectory A₀ B₀ x₀ u`. -/
theorem ltvRollout_const_eq_controlTrajectory {nx nu : ℕ}
    (A₀ : Matrix (Fin nx) (Fin nx) ℝ) (B₀ : Matrix (Fin nx) (Fin nu) ℝ)
    (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    ltvRollout (fun _ ↦ A₀) (fun _ ↦ B₀) x₀ u = Matrix.controlTrajectory A₀ B₀ x₀ u := by
  rw [ltvRollout_eq_stateRollout, Dynamics.stateRollout_linear_eq_controlTrajectory]

/-- Strict causality of `ltvRollout`: step `k` depends only on controls `u t` for `t < k`. -/
theorem ltvRollout_congr_control {nx nu : ℕ} {A : ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {B : ℕ → Matrix (Fin nx) (Fin nu) ℝ} {x₀ : Fin nx → ℝ} {u₁ u₂ : ℕ → Fin nu → ℝ} {k : ℕ}
    (hu : ∀ t < k, u₁ t = u₂ t) :
    ltvRollout A B x₀ u₁ k = ltvRollout A B x₀ u₂ k := by
  rw [ltvRollout_eq_stateRollout, ltvRollout_eq_stateRollout]
  exact Dynamics.stateRollout_congr_control hu

/-- Joint additivity of `ltvRollout` in `(x₀, u)`. -/
theorem ltvRollout_add {nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (x₀ y₀ : Fin nx → ℝ) (u v : ℕ → Fin nu → ℝ) (k : ℕ) :
    ltvRollout A B (x₀ + y₀) (u + v) k = ltvRollout A B x₀ u k + ltvRollout A B y₀ v k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [ltvRollout_succ, ih, Pi.add_apply, Matrix.mulVec_add]; abel

/-- Index equivalence `Fin T × (Fin nu ⊕ Fin nx) ≃ Fin (T * (nu + nx))` for stacked MPC vectors. -/
def mpcVarEquiv (T nu nx : ℕ) : (Fin T × (Fin nu ⊕ Fin nx)) ≃ Fin (T * (nu + nx)) :=
  (Equiv.prodCongr (Equiv.refl (Fin T)) finSumFinEquiv).trans finProdFinEquiv

/-- Index equivalence for MPC equality-constraint rows `Fin T × Fin nx ≃ Fin (T * nx)`. -/
def mpcEqRowEquiv (T nx : ℕ) : (Fin T × Fin nx) ≃ Fin (T * nx) := finProdFinEquiv

/-- Index equivalence for condensed input variables `Fin T × Fin nu ≃ Fin (T * nu)`. -/
def mpcInputEquiv (T nu : ℕ) : (Fin T × Fin nu) ≃ Fin (T * nu) := finProdFinEquiv

/-- Stage-`k` control subvector $u_k \in \mathbb{R}^{n_u}$ of a stacked MPC vector `z`. -/
def uPart {T nu nx : ℕ} (z : Fin T × (Fin nu ⊕ Fin nx) → ℝ) (k : Fin T) (i : Fin nu) : ℝ :=
  z (k, Sum.inl i)

@[simp, grind =] lemma uPart_apply {T nu nx : ℕ} (z : Fin T × (Fin nu ⊕ Fin nx) → ℝ)
    (k : Fin T) (i : Fin nu) : uPart z k i = z (k, Sum.inl i) := rfl

/-- Stage-`(k + 1)` state subvector $x_{k+1} \in \mathbb{R}^{n_x}$ of a stacked MPC vector `z`. -/
def xPart {T nu nx : ℕ} (z : Fin T × (Fin nu ⊕ Fin nx) → ℝ) (k : Fin T) (j : Fin nx) : ℝ :=
  z (k, Sum.inr j)

@[simp, grind =] lemma xPart_apply {T nu nx : ℕ} (z : Fin T × (Fin nu ⊕ Fin nx) → ℝ)
    (k : Fin T) (j : Fin nx) : xPart z k j = z (k, Sum.inr j) := rfl

/-- Assemble $z = [u_0^\top, x_1^\top, \dots, u_{T-1}^\top, x_T^\top]^\top$ from `u` and `x`. -/
def stackMPC {T nu nx : ℕ} (u : Fin T → Fin nu → ℝ) (x : Fin T → Fin nx → ℝ) :
    Fin T × (Fin nu ⊕ Fin nx) → ℝ
  | (k, Sum.inl i) => u k i
  | (k, Sum.inr j) => x k j

@[simp, grind =] lemma uPart_stackMPC {T nu nx : ℕ} (u : Fin T → Fin nu → ℝ)
    (x : Fin T → Fin nx → ℝ) (k : Fin T) : uPart (stackMPC u x) k = u k := rfl

@[simp, grind =] lemma xPart_stackMPC {T nu nx : ℕ} (u : Fin T → Fin nu → ℝ)
    (x : Fin T → Fin nx → ℝ) (k : Fin T) : xPart (stackMPC u x) k = x k := rfl

@[simp, grind =] lemma stackMPC_uPart_xPart {T nu nx : ℕ} (z : Fin T × (Fin nu ⊕ Fin nx) → ℝ) :
    stackMPC (uPart z) (xPart z) = z := by funext ⟨_, s⟩; cases s <;> rfl

private lemma mpcVec_ext {T nu nx : ℕ} {z₁ z₂ : Fin T × (Fin nu ⊕ Fin nx) → ℝ}
    (hu : ∀ k, uPart z₁ k = uPart z₂ k) (hx : ∀ k, xPart z₁ k = xPart z₂ k) : z₁ = z₂ := by
  funext ⟨k, s⟩; cases s with | inl i => exact congrFun (hu k) i | inr j => exact congrFun (hx k) j

/-- Banded equality-constraint matrix $C \in \mathbb{R}^{(T n_x) \times (T(n_u + n_x))}$. -/
def mpcEqualityMatrix {T nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    Matrix (Fin T × Fin nx) (Fin T × (Fin nu ⊕ Fin nx)) ℝ :=
  Matrix.of fun (k, i) col ↦ match col with
    | (m, Sum.inl j) => if m = k then B k.1 i j else 0
    | (m, Sum.inr j) =>
        if m = k then -(1 : Matrix (Fin nx) (Fin nx) ℝ) i j
        else if m.1 + 1 = k.1 then A k.1 i j else 0

@[simp, grind =] lemma mpcEqualityMatrix_apply_inl {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (k m : Fin T) (i : Fin nx) (j : Fin nu) :
    mpcEqualityMatrix A B (k, i) (m, Sum.inl j) = if m = k then B k.1 i j else 0 := rfl

@[simp, grind =] lemma mpcEqualityMatrix_apply_inr {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (k m : Fin T) (i j : Fin nx) :
    mpcEqualityMatrix A B (k, i) (m, Sum.inr j) =
      if m = k then -(1 : Matrix (Fin nx) (Fin nx) ℝ) i j
      else if m.1 + 1 = k.1 then A k.1 i j else 0 := rfl

/-- Repaired equality-constraint right-hand side
$e = [(-\mathcal{A}_0 x_0)^\top, 0, \dots, 0]^\top \in \mathbb{R}^{T n_x}$. -/
def mpcEqualityRhs {T nx : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (x₀ : Fin nx → ℝ) :
    Fin T × Fin nx → ℝ
  | (k, i) => if k.1 = 0 then -(A 0 *ᵥ x₀) i else 0

@[simp, grind =] lemma mpcEqualityRhs_apply {T nx : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (x₀ : Fin nx → ℝ) (k : Fin T) (i : Fin nx) :
    mpcEqualityRhs A x₀ (k, i) = if k.1 = 0 then -(A 0 *ᵥ x₀) i else 0 := rfl

@[simp, grind =] lemma mpcEqualityRhs_zero_state {T nx : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) :
    mpcEqualityRhs (T := T) A 0 = 0 := by funext ⟨_, _⟩; simp

/-- Block-row evaluation of `mpcEqualityMatrix A B *ᵥ z`. -/
theorem mpcEqualityMatrix_mulVec_row {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (z : Fin T × (Fin nu ⊕ Fin nx) → ℝ) (k : Fin T) :
    (fun i ↦ (mpcEqualityMatrix A B *ᵥ z) (k, i)) =
      if hk : k.1 = 0 then B 0 *ᵥ uPart z k - xPart z k
      else
        A k.1 *ᵥ xPart z ⟨k.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos).trans k.2⟩ +
          B k.1 *ᵥ uPart z k - xPart z k := by
  funext i; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type, mpcEqualityMatrix_apply_inl, mpcEqualityMatrix_apply_inr,
    Finset.sum_add_distrib]
  have hinl (m : Fin T) : (∑ j : Fin nu, (if m = k then B k.1 i j else 0) * z (m, Sum.inl j)) =
      if m = k then (B k.1 *ᵥ uPart z k) i else 0 := by
    rcases eq_or_ne m k with rfl | hmk <;> simp [*, Matrix.mulVec, dotProduct]
  have hinr0 (m : Fin T) : (∑ j : Fin nx, (if m = k then -(1 : Matrix (Fin nx) (Fin nx) ℝ) i j
      else if m.1 + 1 = k.1 then A k.1 i j else 0) * z (m, Sum.inr j)) =
      (if m = k then -xPart z k i else 0) +
        if m.1 + 1 = k.1 then (A k.1 *ᵥ xPart z m) i else 0 := by
    rcases eq_or_ne m k with rfl | hmk
    · simp [Matrix.one_apply]
    · by_cases hm1 : m.1 + 1 = k.1 <;> simp [hmk, hm1, Matrix.mulVec, dotProduct, xPart_apply]
  simp_rw [hinl, hinr0, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hk : k.1 = 0
  · simp [hk, sub_eq_add_neg]
  · let prev : Fin T := ⟨k.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos).trans k.2⟩
    rw [Finset.sum_eq_single_of_mem prev (Finset.mem_univ _) fun m _ hmp ↦ by
      simp [show m.1 + 1 ≠ k.1 from fun h ↦ hmp (by ext; dsimp [prev]; omega)]]
    simp [hk, show prev.1 + 1 = k.1 by dsimp [prev]; omega]; ring

/-- **MPC equality constraint characterization**: `mpcEqualityMatrix A B *ᵥ z = mpcEqualityRhs A x₀`
holds iff every state block `xPart z k` equals the rollout state at step `k + 1`. -/
theorem mpcEqualityMatrix_mulVec_eq_rhs_iff {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (x₀ : Fin nx → ℝ) (z : Fin T × (Fin nu ⊕ Fin nx) → ℝ) :
    mpcEqualityMatrix A B *ᵥ z = mpcEqualityRhs A x₀ ↔
      ∀ k : Fin T,
        xPart z k =
          ltvRollout A B x₀ (fun j ↦ if h : j < T then uPart z ⟨j, h⟩ else 0) (k.1 + 1) := by
  refine ⟨fun heq ⟨kval, hkT⟩ ↦ ?_, fun hx ↦ ?_⟩
  · induction kval with
    | zero =>
      funext i
      have hrow := (congrFun heq (⟨0, hkT⟩, i)).symm.trans
        (congrFun (mpcEqualityMatrix_mulVec_row A B z ⟨0, hkT⟩) i)
      simp only [↓reduceDIte, mpcEqualityRhs_apply, ↓reduceIte, Pi.sub_apply] at hrow
      simp only [ltvRollout_succ, ltvRollout_zero, hkT, ↓reduceDIte, Pi.add_apply]; linarith
    | succ m ih =>
      funext i
      have hrow := (congrFun heq (⟨m + 1, hkT⟩, i)).symm.trans
        (congrFun (mpcEqualityMatrix_mulVec_row A B z ⟨m + 1, hkT⟩) i)
      simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, mpcEqualityRhs_apply,
        ↓reduceIte, Pi.sub_apply, Pi.add_apply] at hrow
      rw [ltvRollout_succ, ← ih (Nat.lt_of_succ_lt hkT)]
      simp only [hkT, ↓reduceDIte, Pi.add_apply]; linarith
  · funext ⟨k, i⟩; rw [congrFun (mpcEqualityMatrix_mulVec_row A B z k) i]
    by_cases hk : k.1 = 0
    · have h0T : 0 < T := hk ▸ k.2; have hk0 : k = ⟨0, h0T⟩ := Fin.ext hk; subst hk0
      have hxi := congrFun (hx ⟨0, h0T⟩) i
      simp only [ltvRollout_succ, ltvRollout_zero, h0T, ↓reduceDIte, Pi.add_apply] at hxi
      simp only [↓reduceDIte, mpcEqualityRhs_apply, ↓reduceIte, Pi.sub_apply]; linarith
    · let prev : Fin T := ⟨k.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos).trans k.2⟩
      have hxk := hx k; have hxp := hx prev
      rw [show prev.1 + 1 = k.1 by dsimp [prev]; omega] at hxp
      rw [ltvRollout_succ, ← hxp] at hxk; have hxi := congrFun hxk i
      simp only [k.2, ↓reduceDIte, Pi.add_apply] at hxi
      simp only [hk, ↓reduceDIte, mpcEqualityRhs_apply, ↓reduceIte, Pi.sub_apply, Pi.add_apply]
      linarith

/-- **Counterexample to the unnegated initial-state right-hand side** in
`\label{eq:model-constraints}` (`arXiv:2012.10423v1`, line 747). -/
theorem mpcEqualityMatrix_not_eq_unnegated_rhs :
    let A : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let B : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let x₀ : Fin 1 → ℝ := fun _ ↦ 1
    let z := stackMPC (fun _ _ : Fin 1 ↦ (0 : ℝ))
      (fun k ↦ ltvRollout A B x₀ (fun _ _ ↦ 0) (k.1 + 1))
    mpcEqualityMatrix A B *ᵥ z = mpcEqualityRhs A x₀ ∧
      mpcEqualityMatrix A B *ᵥ z ≠ fun (k, i) ↦ if k.1 = 0 then (A 0 *ᵥ x₀) i else 0 := by
  intro A B x₀ z
  have heq : mpcEqualityMatrix A B *ᵥ z = mpcEqualityRhs A x₀ := by
    rw [mpcEqualityMatrix_mulVec_eq_rhs_iff]; intro k; dsimp only [z]; rw [xPart_stackMPC]
    exact ltvRollout_congr_control fun t _ ↦ by
      funext _; by_cases ht : t < 1 <;> simp [ht, stackMPC]
  refine ⟨heq, fun hbad ↦ ?_⟩
  have h0 := congrFun (heq.symm.trans hbad) (0, 0); simp [A, x₀] at h0; norm_num at h0

/-- **Unconditional left-kernel triviality of `mpcEqualityMatrix`**:
`(mpcEqualityMatrix A B).vecMul` is injective for all `T, nx, nu` and all `A, B`. -/
theorem mpcEqualityMatrix_vecMul_injective {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    Function.Injective (mpcEqualityMatrix (T := T) A B).vecMul := by
  intro w₁ w₂ hw
  have hdiff : (w₁ - w₂) ᵥ* mpcEqualityMatrix A B = 0 := by
    rw [Matrix.sub_vecMul]; exact sub_eq_zero.mpr hw
  suffices hzero : ∀ d : ℕ, ∀ m : Fin T, T - 1 - m.1 = d → ∀ j : Fin nx, (w₁ - w₂) (m, j) = 0 from
    funext fun ⟨m, j⟩ ↦ sub_eq_zero.mp (hzero (T - 1 - m.1) m rfl j)
  intro d; induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro m hm j; have hcol := congrFun hdiff (m, Sum.inr j)
    rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type] at hcol
    have hterm (k : Fin T) : (∑ i : Fin nx, (w₁ - w₂) (k, i) *
        mpcEqualityMatrix A B (k, i) (m, Sum.inr j)) =
          if m = k then -(w₁ - w₂) (m, j) else 0 := by
      rcases eq_or_ne m k with rfl | hmk
      · simp [Matrix.one_apply]
      · by_cases hm1 : m.1 + 1 = k.1
        · simp [hmk, hm1, ih (T - 1 - k.1) (by omega) k rfl]
        · simp [hmk, hm1]
    simp_rw [hterm, Finset.sum_ite_eq] at hcol
    simp only [Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hcol; linarith

/-- **Unconditional surjectivity of `(mpcEqualityMatrix A B).mulVec`**. -/
theorem mpcEqualityMatrix_mulVec_surjective {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    Function.Surjective (mpcEqualityMatrix (T := T) A B).mulVec := by
  intro e
  let xSeq : ℕ → Fin nx → ℝ := Nat.rec 0 fun k xk ↦
    if hk : k < T then (if k = 0 then 0 else A k *ᵥ xk) - fun i ↦ e (⟨k, hk⟩, i) else 0
  refine ⟨stackMPC 0 (fun k ↦ xSeq (k.1 + 1)), ?_⟩; funext ⟨k, i⟩
  rw [congrFun (mpcEqualityMatrix_mulVec_row A B (stackMPC 0 (fun k ↦ xSeq (k.1 + 1))) k) i]
  have hstep (k : Fin T) : xSeq (k.1 + 1) =
      (if k.1 = 0 then 0 else A k.1 *ᵥ xSeq k.1) - fun j ↦ e (k, j) := by
    dsimp only [xSeq]; change (if hkT : k.1 < T then _ else 0) = _; simp [k.2]
  by_cases hk : k.1 = 0
  · simp only [hk, ↓reduceDIte, uPart_stackMPC, Pi.zero_apply, Matrix.mulVec_zero, zero_sub,
      xPart_stackMPC, Pi.neg_apply]
    have h1 := hstep k; simp only [hk, ↓reduceIte, zero_sub] at h1; rw [h1]; simp
  · simp only [hk, ↓reduceDIte, uPart_stackMPC, Pi.zero_apply, Matrix.mulVec_zero, add_zero,
      xPart_stackMPC, Pi.sub_apply]
    rw [show (⟨k.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos).trans k.2⟩ :
        Fin T).1 + 1 = k.1 from Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk), hstep k]
    simp [hk]

/-- **Positive definiteness of `C * Cᵀ`**. -/
theorem posDef_mpcEqualityMatrix_mul_transpose {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    (mpcEqualityMatrix (T := T) A B * (mpcEqualityMatrix (T := T) A B)ᵀ).PosDef := by
  let C := mpcEqualityMatrix (T := T) A B
  have hsymm : (C * Cᵀ).IsHermitian := by
    simp [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun w hw ↦ ?_
  have hvec : w ᵥ* C = Cᵀ *ᵥ w := by simpa using Matrix.vecMul_transpose Cᵀ w
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
  obtain ⟨col, hcol⟩ := Function.ne_iff.mp (fun h0 ↦ hw <| mpcEqualityMatrix_vecMul_injective A B <|
    by change w ᵥ* C = 0 ᵥ* C; rw [hvec, show Cᵀ *ᵥ w = 0 from h0, Matrix.zero_vecMul])
  exact Fintype.sum_pos (Pi.lt_def.mpr ⟨fun p ↦ mul_self_nonneg (Cᵀ *ᵥ w <| p),
    col, mul_self_pos.mpr hcol⟩)

/-- **Unconditional full row rank of `mpcEqualityMatrix`**: `(mpcEqualityMatrix A B).rank = T * nx`
for every `T, nx, nu` and any matrices `A, B`. -/
theorem rank_mpcEqualityMatrix {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    (mpcEqualityMatrix (T := T) A B).rank = T * nx := by
  rw [Matrix.rank, LinearMap.range_eq_top.mpr (mpcEqualityMatrix_mulVec_surjective A B),
    finrank_top, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

end DynamicsAndEqualityConstraints

/-! ### 2. MPC Block-Diagonal Least-Squares Cost -/

section LeastSquaresCost

/-- Block-diagonal MPC least-squares weight matrix
$\mathrm{blkdiag}(R_{u_0}, R_{x_1}, \dots, R_{u_{T-1}}, R_{x_T})$. -/
def mpcCostMatrix {T nu nx nru nrx : ℕ}
    (Ru : Fin T → Matrix (Fin nru) (Fin nu) ℝ) (Rx : Fin T → Matrix (Fin nrx) (Fin nx) ℝ) :
    Matrix (Fin T × (Fin nru ⊕ Fin nrx)) (Fin T × (Fin nu ⊕ Fin nx)) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | (k, Sum.inl i), (m, Sum.inl j) => if m = k then Ru k i j else 0
    | (k, Sum.inr i), (m, Sum.inr j) => if m = k then Rx k i j else 0
    | _, _ => 0

@[simp, grind =] lemma mpcCostMatrix_mulVec_inl {T nu nx nru nrx : ℕ}
    (Ru : Fin T → Matrix (Fin nru) (Fin nu) ℝ) (Rx : Fin T → Matrix (Fin nrx) (Fin nx) ℝ)
    (z : Fin T × (Fin nu ⊕ Fin nx) → ℝ) (k : Fin T) (i : Fin nru) :
    (mpcCostMatrix Ru Rx *ᵥ z) (k, Sum.inl i) = (Ru k *ᵥ uPart z k) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem k
    (Finset.mem_univ _) fun m _ hmk ↦ by simp [Fintype.sum_sum_type, mpcCostMatrix, hmk]]
  simp [Fintype.sum_sum_type, mpcCostMatrix, Matrix.mulVec, dotProduct, uPart_apply]

@[simp, grind =] lemma mpcCostMatrix_mulVec_inr {T nu nx nru nrx : ℕ}
    (Ru : Fin T → Matrix (Fin nru) (Fin nu) ℝ) (Rx : Fin T → Matrix (Fin nrx) (Fin nx) ℝ)
    (z : Fin T × (Fin nu ⊕ Fin nx) → ℝ) (k : Fin T) (i : Fin nrx) :
    (mpcCostMatrix Ru Rx *ᵥ z) (k, Sum.inr i) = (Rx k *ᵥ xPart z k) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem k
    (Finset.mem_univ _) fun m _ hmk ↦ by simp [Fintype.sum_sum_type, mpcCostMatrix, hmk]]
  simp [Fintype.sum_sum_type, mpcCostMatrix, Matrix.mulVec, dotProduct, xPart_apply]

/-- Stacked MPC reference vector $b$ (`\label{eq:linear-cost}`). -/
def mpcCostRhs {T nu nx nru nrx : ℕ}
    (Ru : Fin T → Matrix (Fin nru) (Fin nu) ℝ) (Rx : Fin T → Matrix (Fin nrx) (Fin nx) ℝ)
    (ur : Fin T → Fin nu → ℝ) (xr : Fin T → Fin nx → ℝ) : Fin T × (Fin nru ⊕ Fin nrx) → ℝ
  | (k, Sum.inl i) => (Ru k *ᵥ ur k) i
  | (k, Sum.inr j) => (Rx k *ᵥ xr k) j

@[simp, grind =] lemma mpcCostRhs_inl {T nu nx nru nrx : ℕ}
    (Ru : Fin T → Matrix (Fin nru) (Fin nu) ℝ) (Rx : Fin T → Matrix (Fin nrx) (Fin nx) ℝ)
    (ur : Fin T → Fin nu → ℝ) (xr : Fin T → Fin nx → ℝ) (k : Fin T) (i : Fin nru) :
    mpcCostRhs Ru Rx ur xr (k, Sum.inl i) = (Ru k *ᵥ ur k) i := rfl

@[simp, grind =] lemma mpcCostRhs_inr {T nu nx nru nrx : ℕ}
    (Ru : Fin T → Matrix (Fin nru) (Fin nu) ℝ) (Rx : Fin T → Matrix (Fin nrx) (Fin nx) ℝ)
    (ur : Fin T → Fin nu → ℝ) (xr : Fin T → Fin nx → ℝ) (k : Fin T) (j : Fin nrx) :
    mpcCostRhs Ru Rx ur xr (k, Sum.inr j) = (Rx k *ᵥ xr k) j := rfl

/-- Output-tracking MPC reference vector replacing $R_{x_k} \bar x_k$ by $R_{y_k} \bar y_k$. -/
def mpcOutputCostRhs {T nu ny nru nry : ℕ}
    (Ru : Fin T → Matrix (Fin nru) (Fin nu) ℝ) (Ry : Fin T → Matrix (Fin nry) (Fin ny) ℝ)
    (ur : Fin T → Fin nu → ℝ) (yr : Fin T → Fin ny → ℝ) : Fin T × (Fin nru ⊕ Fin nry) → ℝ
  | (k, Sum.inl i) => (Ru k *ᵥ ur k) i
  | (k, Sum.inr j) => (Ry k *ᵥ yr k) j

@[simp, grind =] lemma mpcOutputCostRhs_inl {T nu ny nru nry : ℕ}
    (Ru : Fin T → Matrix (Fin nru) (Fin nu) ℝ) (Ry : Fin T → Matrix (Fin nry) (Fin ny) ℝ)
    (ur : Fin T → Fin nu → ℝ) (yr : Fin T → Fin ny → ℝ) (k : Fin T) (i : Fin nru) :
    mpcOutputCostRhs Ru Ry ur yr (k, Sum.inl i) = (Ru k *ᵥ ur k) i := rfl

@[simp, grind =] lemma mpcOutputCostRhs_inr {T nu ny nru nry : ℕ}
    (Ru : Fin T → Matrix (Fin nru) (Fin nu) ℝ) (Ry : Fin T → Matrix (Fin nry) (Fin ny) ℝ)
    (ur : Fin T → Fin nu → ℝ) (yr : Fin T → Fin ny → ℝ) (k : Fin T) (j : Fin nry) :
    mpcOutputCostRhs Ru Ry ur yr (k, Sum.inr j) = (Ry k *ᵥ yr k) j := rfl

/-- MPC Euclidean least-squares objective $\frac{1}{2} \|A z - b\|_2^2$. -/
noncomputable def mpcLeastSquaresCost {ι : Type*} [Fintype ι] {T nu nx : ℕ}
    (M : Matrix ι (Fin T × (Fin nu ⊕ Fin nx)) ℝ) (b : ι → ℝ)
    (z : Fin T × (Fin nu ⊕ Fin nx) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (M *ᵥ z - b)‖ ^ 2

/-- Definitional formula for `mpcLeastSquaresCost`. -/
theorem mpcLeastSquaresCost_def {ι : Type*} [Fintype ι] {T nu nx : ℕ}
    (M : Matrix ι (Fin T × (Fin nu ⊕ Fin nx)) ℝ) (b : ι → ℝ) (z : Fin T × (Fin nu ⊕ Fin nx) → ℝ) :
    mpcLeastSquaresCost M b z = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (M *ᵥ z - b)‖ ^ 2 := rfl

/-- **Exact stagewise decomposition of the MPC least-squares objective**. -/
theorem mpcLeastSquaresCost_eq_sum {T nu nx nru nrx : ℕ}
    (Ru : Fin T → Matrix (Fin nru) (Fin nu) ℝ) (Rx : Fin T → Matrix (Fin nrx) (Fin nx) ℝ)
    (ur : Fin T → Fin nu → ℝ) (xr : Fin T → Fin nx → ℝ)
    (z : Fin T × (Fin nu ⊕ Fin nx) → ℝ) :
    mpcLeastSquaresCost (mpcCostMatrix Ru Rx) (mpcCostRhs Ru Rx ur xr) z =
      (1 / 2 : ℝ) * ∑ k : Fin T,
        (‖WithLp.toLp 2 (Ru k *ᵥ (ur k - uPart z k))‖ ^ 2 +
         ‖WithLp.toLp 2 (Rx k *ᵥ (xr k - xPart z k))‖ ^ 2) := by
  rw [mpcLeastSquaresCost_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; congr 1 <;>
    refine Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Pi.sub_apply, mpcCostMatrix_mulVec_inl, mpcCostMatrix_mulVec_inr,
        mpcCostRhs_inl, mpcCostRhs_inr, Matrix.mulVec_sub, Real.norm_eq_abs, sq_abs]; ring

/-- **Output-tracking specialization** ($y_{k+1} = \mathcal{C}_{k+1} x_{k+1}$,
$R_{x_{k+1}} = R_{y_{k+1}} \mathcal{C}_{k+1}$). -/
theorem mpcLeastSquaresCost_output_eq_sum {T nu nx ny nru nry : ℕ}
    (Ru : Fin T → Matrix (Fin nru) (Fin nu) ℝ) (Ry : Fin T → Matrix (Fin nry) (Fin ny) ℝ)
    (C : Fin T → Matrix (Fin ny) (Fin nx) ℝ) (ur : Fin T → Fin nu → ℝ) (yr : Fin T → Fin ny → ℝ)
    (z : Fin T × (Fin nu ⊕ Fin nx) → ℝ) :
    mpcLeastSquaresCost (mpcCostMatrix Ru (fun k ↦ Ry k * C k))
        (mpcOutputCostRhs Ru Ry ur yr) z =
      (1 / 2 : ℝ) * ∑ k : Fin T,
        (‖WithLp.toLp 2 (Ru k *ᵥ (ur k - uPart z k))‖ ^ 2 +
         ‖WithLp.toLp 2 (Ry k *ᵥ (yr k - C k *ᵥ xPart z k))‖ ^ 2) := by
  rw [mpcLeastSquaresCost_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; congr 1 <;>
    refine Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Pi.sub_apply, mpcCostMatrix_mulVec_inl, mpcCostMatrix_mulVec_inr,
        mpcOutputCostRhs_inl, mpcOutputCostRhs_inr, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        Real.norm_eq_abs, sq_abs]; ring

private lemma reindex_mulVec {α β γ δ : Type*} [Fintype β] [Fintype δ]
    (e₁ : α ≃ γ) (e₂ : β ≃ δ) (M : Matrix α β ℝ) (w : δ → ℝ) :
    Matrix.reindex e₁ e₂ M *ᵥ w = (M *ᵥ (w ∘ e₂)) ∘ e₁.symm := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  rw [← e₂.sum_comp fun j ↦ M (e₁.symm i) (e₂.symm j) * w j]; simp

private lemma norm_sq_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (v : α → ℝ) :
    ‖WithLp.toLp 2 (v ∘ e.symm)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Function.comp_apply, Real.norm_eq_abs, sq_abs]
  exact e.symm.sum_comp fun k ↦ v k ^ 2

/-- General `Matrix.reindex` bridge identifying `mpcLeastSquaresCost M b z` with
`EqualityElimination.pclsCost` under any row equivalence `eRow : ι ≃ Fin n_c`. -/
theorem mpcLeastSquaresCost_eq_pclsCost_reindex {ι : Type*} [Fintype ι] {T nu nx n_c : ℕ}
    (eRow : ι ≃ Fin n_c) (M : Matrix ι (Fin T × (Fin nu ⊕ Fin nx)) ℝ) (b : ι → ℝ)
    (z : Fin T × (Fin nu ⊕ Fin nx) → ℝ) :
    mpcLeastSquaresCost M b z =
      pclsCost (Matrix.reindex eRow (mpcVarEquiv T nu nx) M) (b ∘ eRow.symm)
        (z ∘ (mpcVarEquiv T nu nx).symm) := by
  rw [mpcLeastSquaresCost_def, pclsCost_def, reindex_mulVec, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id]
  exact congrArg ((1 / 2 : ℝ) * ·) (norm_sq_comp_equiv eRow (M *ᵥ z - b)).symm

/-- Block-diagonal MPC cost `mpcLeastSquaresCost (mpcCostMatrix Ru Rx)` equals
`EqualityElimination.pclsCost` on the `Matrix.reindex`ed matrix and reference vector. -/
theorem mpcLeastSquaresCost_eq_pclsCost {T nu nx nru nrx : ℕ}
    (Ru : Fin T → Matrix (Fin nru) (Fin nu) ℝ) (Rx : Fin T → Matrix (Fin nrx) (Fin nx) ℝ)
    (ur : Fin T → Fin nu → ℝ) (xr : Fin T → Fin nx → ℝ)
    (z : Fin T × (Fin nu ⊕ Fin nx) → ℝ) :
    mpcLeastSquaresCost (mpcCostMatrix Ru Rx) (mpcCostRhs Ru Rx ur xr) z =
      pclsCost
        (Matrix.reindex (mpcVarEquiv T nru nrx) (mpcVarEquiv T nu nx) (mpcCostMatrix Ru Rx))
        (mpcCostRhs Ru Rx ur xr ∘ (mpcVarEquiv T nru nrx).symm)
        (z ∘ (mpcVarEquiv T nu nx).symm) :=
  mpcLeastSquaresCost_eq_pclsCost_reindex (mpcVarEquiv T nru nrx) _ _ z

end LeastSquaresCost

/-! ### 3. Standard Condensing `(F, f)` -/

section StandardCondensing

/-- Time-varying state transition product $\Phi(k, i) = \mathcal{A}_{k-1} \cdots \mathcal{A}_i$
over `[i, k)`, equal to `1` when `k ≤ i`. -/
def transitionProd {nx : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (i : ℕ) :
    ℕ → Matrix (Fin nx) (Fin nx) ℝ
  | 0 => 1
  | k + 1 => if i ≤ k then A k * transitionProd A i k else 1

@[simp, grind =] lemma transitionProd_of_le {nx : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    {i k : ℕ} (h : k ≤ i) : transitionProd A i k = 1 := by
  cases k with | zero => rfl | succ m => simp [transitionProd, show ¬ i ≤ m by omega]

lemma transitionProd_succ_of_le {nx : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) {i k : ℕ}
    (h : i ≤ k) : transitionProd A i (k + 1) = A k * transitionProd A i k := by
  simp [transitionProd, h]

/-- For constant `A₀`, `transitionProd (fun _ ↦ A₀) i k = A₀ ^ (k - i)`. -/
theorem transitionProd_const {nx : ℕ} (A₀ : Matrix (Fin nx) (Fin nx) ℝ) (i k : ℕ) :
    transitionProd (fun _ ↦ A₀) i k = A₀ ^ (k - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hik : i ≤ k
    · rw [transitionProd_succ_of_le _ hik, ih, ← pow_succ', show k + 1 - i = k - i + 1 by omega]
    · rw [transitionProd_of_le _ (by omega), Nat.sub_eq_zero_of_le (by omega), pow_zero]

/-- **Closed-form LTV state response (`\label{eq:linear-response}`)**:
$x_k = \Phi(k, 0) x_0 + \sum_{i=0}^{k-1} \Phi(k, i + 1) \mathcal{B}_i u_i$. -/
theorem ltvRollout_eq_transitionProd_add_sum {nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (k : ℕ) :
    ltvRollout A B x₀ u k =
      transitionProd A 0 k *ᵥ x₀ +
        ∑ i ∈ Finset.range k, (transitionProd A (i + 1) k * B i) *ᵥ u i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ltvRollout_succ, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← transitionProd_succ_of_le A (Nat.zero_le k), Finset.sum_range_succ,
      transitionProd_of_le A le_rfl, Matrix.one_mul, add_assoc,
      show A k *ᵥ ∑ i ∈ Finset.range k, (transitionProd A (i + 1) k * B i) *ᵥ u i =
        ∑ i ∈ Finset.range k, A k *ᵥ ((transitionProd A (i + 1) k * B i) *ᵥ u i)
        from map_sum (A k).mulVecLin _ _]
    congr 2; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      ← transitionProd_succ_of_le A (Finset.mem_range.mp hi)]

/-- Standard condensing matrix $F \in \mathbb{R}^{(T(n_u + n_x)) \times (T n_u)}$
(`\label{eq:stdcond_Zz}`). -/
def condenseF {T nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    Matrix (Fin T × (Fin nu ⊕ Fin nx)) (Fin T × Fin nu) ℝ :=
  Matrix.of fun row (m, j) ↦ match row with
    | (k, Sum.inl i) => if m = k ∧ i = j then 1 else 0
    | (k, Sum.inr i) =>
        if m ≤ k then (transitionProd A (m.1 + 1) (k.1 + 1) * B m.1) i j else 0

/-- Standard condensing offset vector $f \in \mathbb{R}^{T(n_u + n_x)}$
(`\label{eq:stdcond_Zz}`). -/
def condensef {T nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (x₀ : Fin nx → ℝ) :
    Fin T × (Fin nu ⊕ Fin nx) → ℝ
  | (_, Sum.inl _) => 0
  | (k, Sum.inr i) => (transitionProd A 0 (k.1 + 1) *ᵥ x₀) i

/-- LTI specialization of `condenseF` (`\label{eq:stdcond_Zz}`): block `(k, m)` for `m ≤ k` equals
$A_0^{k - m} B_0$. -/
theorem condenseF_const_inr_of_le {T nx nu : ℕ}
    (A₀ : Matrix (Fin nx) (Fin nx) ℝ) (B₀ : Matrix (Fin nx) (Fin nu) ℝ)
    {k m : Fin T} (hmk : m ≤ k) (i : Fin nx) (j : Fin nu) :
    condenseF (fun _ ↦ A₀) (fun _ ↦ B₀) (k, Sum.inr i) (m, j) = (A₀ ^ (k.1 - m.1) * B₀) i j := by
  simp only [condenseF, Matrix.of_apply, hmk, ↓reduceIte, transitionProd_const,
    Nat.succ_sub_succ_eq_sub]

/-- LTI specialization of `condensef` (`\label{eq:stdcond_Zz}`): state block `k` is
$A_0^{k+1} x_0$. -/
theorem condensef_const_inr {T nx nu : ℕ} (A₀ : Matrix (Fin nx) (Fin nx) ℝ)
    (x₀ : Fin nx → ℝ) (k : Fin T) (i : Fin nx) :
    condensef (nu := nu) (fun _ ↦ A₀) x₀ (k, Sum.inr i) = ((A₀ ^ (k.1 + 1)) *ᵥ x₀) i := by
  simp [condensef, transitionProd_const]

@[simp, grind =] lemma uPart_condenseF_mulVec {T nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (s : Fin T × Fin nu → ℝ) (k : Fin T) :
    uPart (condenseF A B *ᵥ s) k = fun i ↦ s (k, i) := by
  funext i; rw [uPart_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) fun m _ hmk ↦ by simp [condenseF, hmk]]
  simp [condenseF]

@[simp, grind =] lemma xPart_condenseF_mulVec {T nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (s : Fin T × Fin nu → ℝ) (k : Fin T) :
    xPart (condenseF A B *ᵥ s) k =
      ltvRollout A B 0 (fun j ↦ if h : j < T then fun r ↦ s (⟨j, h⟩, r) else 0) (k.1 + 1) := by
  let uExt : ℕ → Fin nu → ℝ := fun j ↦ if h : j < T then fun r ↦ s (⟨j, h⟩, r) else 0
  rw [ltvRollout_eq_transitionProd_add_sum, Matrix.mulVec_zero, zero_add]
  funext i; rw [xPart_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]
  have hterm (m : Fin T) : (∑ j : Fin nu, condenseF A B (k, Sum.inr i) (m, j) * s (m, j)) =
      if m.1 ≤ k.1 then ((transitionProd A (m.1 + 1) (k.1 + 1) * B m.1) *ᵥ uExt m.1) i else 0 :=
    by rw [show uExt m.1 = fun r ↦ s (m, r) by simp [uExt]]
       by_cases hmk : m.1 ≤ k.1 <;>
         simp [condenseF, show m ≤ k ↔ m.1 ≤ k.1 from Iff.rfl, hmk, Matrix.mulVec, dotProduct]
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun j ↦ if j ≤ k.1 then
    ((transitionProd A (j + 1) (k.1 + 1) * B j) *ᵥ uExt j) i else 0), ← Finset.sum_filter]
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨lt_of_le_of_lt h k.2, h⟩⟩

@[simp, grind =] lemma uPart_condensef {T nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (x₀ : Fin nx → ℝ) (k : Fin T) : uPart (condensef (T := T) (nu := nu) A x₀) k = 0 := rfl

@[simp, grind =] lemma xPart_condensef {T nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (x₀ : Fin nx → ℝ) (k : Fin T) :
    xPart (condensef (T := T) (nu := nu) A x₀) k = transitionProd A 0 (k.1 + 1) *ᵥ x₀ := rfl

/-- **Null-space property of `condenseF`**: `mpcEqualityMatrix A B * condenseF A B = 0`. -/
theorem mpcEqualityMatrix_mul_condenseF {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    mpcEqualityMatrix (T := T) A B * condenseF (T := T) A B = 0 := by
  have hzero : ∀ s : Fin T × Fin nu → ℝ,
      (mpcEqualityMatrix (T := T) A B * condenseF (T := T) A B) *ᵥ s = 0 := fun s ↦ by
    rw [← Matrix.mulVec_mulVec, ← mpcEqualityRhs_zero_state (T := T) A,
      mpcEqualityMatrix_mulVec_eq_rhs_iff]
    intro k; rw [xPart_condenseF_mulVec]
    exact ltvRollout_congr_control fun t _ ↦ by by_cases ht : t < T <;> simp [ht]
  ext row col; simpa [Matrix.mulVec_single_one] using congrFun (hzero (Pi.single col 1)) row

/-- **Particular-solution property of `condensef`**:
`mpcEqualityMatrix A B *ᵥ condensef A x₀ = mpcEqualityRhs A x₀`. -/
theorem mpcEqualityMatrix_mulVec_condensef {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (x₀ : Fin nx → ℝ) :
    mpcEqualityMatrix (T := T) A B *ᵥ condensef (T := T) (nu := nu) A x₀ =
      mpcEqualityRhs A x₀ := by
  rw [mpcEqualityMatrix_mulVec_eq_rhs_iff]; intro k; rw [xPart_condensef]
  have hroll := ltvRollout_eq_transitionProd_add_sum A B x₀ (0 : ℕ → Fin nu → ℝ) (k.1 + 1)
  simp only [Pi.zero_apply, Matrix.mulVec_zero, Finset.sum_const_zero, add_zero] at hroll
  rw [← hroll]; exact ltvRollout_congr_control fun t _ ↦ by by_cases ht : t < T <;> simp [ht]

/-- `condenseF A B` has trivial kernel (`Function.Injective (condenseF A B).mulVec`). -/
theorem condenseF_mulVec_injective {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    Function.Injective (condenseF (T := T) A B).mulVec := by
  intro s₁ s₂ hs; funext ⟨k, i⟩
  simpa only [uPart_condenseF_mulVec] using congrFun (congrArg (fun z ↦ uPart z k) hs) i

/-- Full column rank of `condenseF`: `(condenseF A B).rank = T * nu`. -/
theorem rank_condenseF {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    (condenseF (T := T) A B).rank = T * nu := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (condenseF_mulVec_injective A B),
    Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- **Exact standard-condensing affine parameterization (`\label{eq:stdcond_Zz}`)**:
`mpcEqualityMatrix A B *ᵥ z = mpcEqualityRhs A x₀` iff `∃ s, z = F *ᵥ s + f`. -/
theorem mpcEqualityMatrix_mulVec_eq_rhs_iff_exists_condense {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (x₀ : Fin nx → ℝ) (z : Fin T × (Fin nu ⊕ Fin nx) → ℝ) :
    mpcEqualityMatrix A B *ᵥ z = mpcEqualityRhs A x₀ ↔
      ∃ s : Fin T × Fin nu → ℝ, z = condenseF A B *ᵥ s + condensef A x₀ := by
  refine ⟨fun hz ↦ ⟨fun (k, i) ↦ uPart z k i, ?_⟩, fun ⟨s, hs⟩ ↦ ?_⟩
  · have hroll := (mpcEqualityMatrix_mulVec_eq_rhs_iff A B x₀ z).mp hz
    refine mpcVec_ext (fun k ↦ ?_) (fun k ↦ ?_)
    · change uPart z k = uPart (condenseF A B *ᵥ _) k + uPart (condensef A x₀) k; simp; rfl
    · change xPart z k = xPart (condenseF A B *ᵥ _) k + xPart (condensef A x₀) k
      rw [hroll k, xPart_condenseF_mulVec, xPart_condensef, ltvRollout_eq_transitionProd_add_sum,
        ltvRollout_eq_transitionProd_add_sum, Matrix.mulVec_zero, zero_add, add_comm]
  · rw [hs, Matrix.mulVec_add, Matrix.mulVec_mulVec, mpcEqualityMatrix_mul_condenseF,
      Matrix.zero_mulVec, zero_add, mpcEqualityMatrix_mulVec_condensef]

/-- Uniqueness of the condensed input coordinate `s` in
`z = condenseF A B *ᵥ s + condensef A x₀`. -/
theorem existsUnique_condense_of_mpcEqualityMatrix_mulVec_eq_rhs {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (x₀ : Fin nx → ℝ) {z : Fin T × (Fin nu ⊕ Fin nx) → ℝ}
    (hz : mpcEqualityMatrix A B *ᵥ z = mpcEqualityRhs A x₀) :
    ∃! s : Fin T × Fin nu → ℝ, z = condenseF A B *ᵥ s + condensef A x₀ := by
  obtain ⟨s, hs⟩ := (mpcEqualityMatrix_mulVec_eq_rhs_iff_exists_condense A B x₀ z).mp hz
  exact ⟨s, hs, fun s' hs' ↦ condenseF_mulVec_injective A B (add_right_cancel (hs'.symm.trans hs))⟩

end StandardCondensing

/-! ### Bridge to `EqualityElimination` and L842 Conditioning Erratum -/

section EqualityEliminationBridge

/-- Reindexed MPC equality-constraint matrix
$C_{\mathrm{re}} \in \mathbb{R}^{(T n_x) \times (T(n_u + n_x))}$ bridging to
`EqualityElimination`. -/
def mpcEqualityMatrixFin {T nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) : Matrix (Fin (T * nx)) (Fin (T * (nu + nx))) ℝ :=
  Matrix.reindex (mpcEqRowEquiv T nx) (mpcVarEquiv T nu nx) (mpcEqualityMatrix A B)

/-- Definitional formula for `mpcEqualityMatrixFin`. -/
theorem mpcEqualityMatrixFin_def {T nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) : mpcEqualityMatrixFin (T := T) A B =
    Matrix.reindex (mpcEqRowEquiv T nx) (mpcVarEquiv T nu nx) (mpcEqualityMatrix A B) := rfl

@[simp, grind =] lemma mpcEqualityMatrixFin_mulVec {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (z : Fin (T * (nu + nx)) → ℝ) : mpcEqualityMatrixFin (T := T) A B *ᵥ z =
    (mpcEqualityMatrix (T := T) A B *ᵥ (z ∘ mpcVarEquiv T nu nx)) ∘
      (mpcEqRowEquiv T nx).symm := reindex_mulVec _ _ _ z

/-- Full row rank of the reindexed equality matrix: `(mpcEqualityMatrixFin A B).rank = T * nx`. -/
theorem rank_mpcEqualityMatrixFin {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    (mpcEqualityMatrixFin (T := T) A B).rank = T * nx := by
  have hsurj : Function.Surjective (mpcEqualityMatrixFin (T := T) A B).mulVec := fun y ↦ by
    obtain ⟨z, hz⟩ := mpcEqualityMatrix_mulVec_surjective (T := T) A B (y ∘ mpcEqRowEquiv T nx)
    refine ⟨z ∘ (mpcVarEquiv T nu nx).symm, ?_⟩
    rw [mpcEqualityMatrixFin_mulVec, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id, hz, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi,
    Fintype.card_fin]

/-- Dimension bound $T n_x \le T (n_u + n_x)$ for QR elimination on `mpcEqualityMatrixFin`. -/
theorem mpcEqualityMatrixFin_dim_le (T nu nx : ℕ) : T * nx ≤ T * (nu + nx) :=
  Nat.mul_le_mul_left T (Nat.le_add_left nx nu)

/-- **QR equality-elimination factorization for the MPC constraints**: applies
`EqualityElimination.exists_qr_eq_elim` to `mpcEqualityMatrixFin A B`. -/
theorem exists_qr_eq_elim_mpc (T nu nx : ℕ)
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) :
    have hne : T * nx ≤ T * (nu + nx) := mpcEqualityMatrixFin_dim_le T nu nx
    let C_re := mpcEqualityMatrixFin (T := T) A B
    ∃ Q ∈ Matrix.unitaryGroup (Fin (T * (nu + nx))) ℝ,
      ∃ R₁ : Matrix (Fin (T * nx)) (Fin (T * nx)) ℝ,
        let Q₁ : Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ :=
          Q.submatrix id (Fin.castLE hne)
        let Q₂ : Matrix (Fin (T * (nu + nx))) (Fin (T * (nu + nx) - T * nx)) ℝ :=
          Q.submatrix id (fun t : Fin (T * (nu + nx) - T * nx) ↦ ⟨T * nx + t.1, by omega⟩)
        R₁.IsUpperTriangular ∧ (∀ j : Fin (T * nx), 0 < R₁ j j) ∧
        IsUnit R₁ ∧ IsUnit R₁ᵀ ∧ C_reᵀ = Q₁ * R₁ ∧
        Q₁.IsUnitaryCols ∧ Q₂.IsUnitaryCols ∧ Q₁ᵀ * Q₂ = 0 ∧
        Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1 ∧ C_re * Q₂ = 0 ∧ C_re * Q₁ = R₁ᵀ :=
  exists_qr_eq_elim (mpcEqualityMatrixFin_dim_le T nu nx) (rank_mpcEqualityMatrixFin A B)

/-- **MPC optimality equivalence under QR equality elimination**: under a QR decomposition
`(mpcEqualityMatrixFin A B)ᵀ = Q₁ * R₁`, `IsPCLSOpt` of `zOfS Q₁ Q₂ R₁ e_re s` on the reindexed
MPC problem `(A_re, b_re, C_re, e_re, G_re, g)` is equivalent to `IsReducedCLSOpt` in `s`. -/
theorem isPCLSOpt_mpc_zOfS_iff {T nu nx nru nrx n_i n_r : ℕ}
    {A : ℕ → Matrix (Fin nx) (Fin nx) ℝ} {B : ℕ → Matrix (Fin nx) (Fin nu) ℝ}
    {Q₁ : Matrix (Fin (T * (nu + nx))) (Fin (T * nx)) ℝ}
    {Q₂ : Matrix (Fin (T * (nu + nx))) (Fin n_r) ℝ}
    {R₁ : Matrix (Fin (T * nx)) (Fin (T * nx)) ℝ}
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₁₂ : Q₁ᵀ * Q₂ = 0) (hproj : Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1)
    (hR₁ : IsUnit R₁) (hCT : (mpcEqualityMatrixFin (T := T) A B)ᵀ = Q₁ * R₁)
    (Ru : Fin T → Matrix (Fin nru) (Fin nu) ℝ) (Rx : Fin T → Matrix (Fin nrx) (Fin nx) ℝ)
    (ur : Fin T → Fin nu → ℝ) (xr : Fin T → Fin nx → ℝ) (x₀ : Fin nx → ℝ)
    (G : Matrix (Fin n_i) (Fin T × (Fin nu ⊕ Fin nx)) ℝ) (g : Fin n_i → ℝ) (s : Fin n_r → ℝ) :
    let A_re := Matrix.reindex (mpcVarEquiv T nru nrx) (mpcVarEquiv T nu nx) (mpcCostMatrix Ru Rx)
    let b_re := mpcCostRhs Ru Rx ur xr ∘ (mpcVarEquiv T nru nrx).symm
    let C_re := mpcEqualityMatrixFin (T := T) A B
    let e_re := mpcEqualityRhs (T := T) A x₀ ∘ (mpcEqRowEquiv T nx).symm
    let G_re := Matrix.reindex (Equiv.refl (Fin n_i)) (mpcVarEquiv T nu nx) G
    IsPCLSOpt A_re b_re C_re e_re G_re g (zOfS Q₁ Q₂ R₁ e_re s) ↔
      IsReducedCLSOpt (A_re * Q₂) (b_re - A_re *ᵥ zBar Q₁ R₁ e_re)
        (G_re * Q₂) (g - G_re *ᵥ zBar Q₁ R₁ e_re) s :=
  isPCLSOpt_zOfS_iff hQ₁ hQ₁₂ hproj hR₁ hCT _ _ _ _ _ s

private lemma genCond_one {n : ℕ} [NeZero n] : genCond (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  open scoped Matrix.Norms.L2Operator in
  have hnorm : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num) (by simp)
  rw [genCond_def, Matrix.IsUnit.pinv_eq_inv isUnit_one, inv_one, hnorm, mul_one]

private lemma l2_opNorm_sq_ge_two (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hv : ‖WithLp.toLp 2 v‖ ^ 2 = 1) {c : ℝ}
    (hcv : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (M *ᵥ (WithLp.toLp 2 v).ofLp)‖ ^ 2 = c) :
    c ≤ (open scoped Matrix.Norms.L2Operator in ‖M‖) ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  have hv1 : ‖WithLp.toLp 2 v‖ = 1 := by nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  exact hcv ▸ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (by simpa [hv1] using M.l2_opNorm_mulVec (WithLp.toLp 2 v))

/-- **Counterexample to the L842 condensed-Hessian conditioning claim**
(`arXiv:2012.10423v1`, Example `ex:QR-LTI-unstable`, p. 7, L842): for `T = 2, nx = 1, nu = 1`,
`A₀ = 2 • 1, B₀ = 1`, and `A_full = 1` (`genCond A_full = 1`), `A_r = A_full * F_re` has
invertible `A_rᵀ * A_r` with `5 ≤ genCond (A_rᵀ * A_r) ≠ (genCond A_full) ^ 2`. -/
theorem exists_counterexample_condense_kappa_sq_ne :
    let A₀ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let B₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A_full : Matrix (Fin 4) (Fin 4) ℝ := 1
    let F_re := Matrix.reindex (mpcVarEquiv 2 1 1) (mpcInputEquiv 2 1)
      (condenseF (fun _ ↦ A₀) (fun _ ↦ B₀))
    let A_r : Matrix (Fin 4) (Fin 2) ℝ := A_full * F_re
    IsUnit (A_rᵀ * A_r) ∧ genCond A_full = 1 ∧ (5 : ℝ) ≤ genCond (A_rᵀ * A_r) ∧
      genCond (A_rᵀ * A_r) ≠ (genCond A_full) ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  intro A₀ B₀ A_full F_re A_r
  have hVar : (mpcVarEquiv 2 1 1).symm 0 = (0, Sum.inl 0) ∧
      (mpcVarEquiv 2 1 1).symm 1 = (0, Sum.inr 0) ∧ (mpcVarEquiv 2 1 1).symm 2 = (1, Sum.inl 0) ∧
      (mpcVarEquiv 2 1 1).symm 3 = (1, Sum.inr 0) ∧ (mpcInputEquiv 2 1).symm 0 = (0, 0) ∧
      (mpcInputEquiv 2 1).symm 1 = (1, 0) := by decide
  have hF_re : F_re = Matrix.of ![![(1 : ℝ), 0], ![1, 0], ![0, 1], ![2, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [F_re, hVar, condenseF, transitionProd_const, A₀, B₀]
  let H : Matrix (Fin 2) (Fin 2) ℝ := A_rᵀ * A_r
  let Hinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 4 : ℝ), -1 / 4], ![-1 / 4, 3 / 4]]
  have hH : H = Matrix.of ![![(6 : ℝ), 2], ![2, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, A_r, A_full, hF_re, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hHHinv : H * Hinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hH, Hinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hH_unit : IsUnit H := ⟨⟨H, Hinv, hHHinv, mul_eq_one_comm.mp hHHinv⟩, rfl⟩
  have hnormH_sq : (40 : ℝ) ≤ ‖H‖ ^ 2 := l2_opNorm_sq_ge_two H ![1, 0]
    (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num)
    (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [hH]; norm_num)
  have hnormHinv_sq : (40 / 64 : ℝ) ≤ ‖H⁻¹‖ ^ 2 := l2_opNorm_sq_ge_two H⁻¹ ![0, 1]
    (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num)
    (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.inv_eq_right_inv hHHinv]
        simp [Hinv]; norm_num)
  have h5 : (5 : ℝ) ≤ genCond H := by
    rw [genCond_def, Matrix.IsUnit.pinv_eq_inv hH_unit]
    exact (sq_le_sq₀ (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp (by
      rw [mul_pow]; nlinarith [mul_le_mul hnormH_sq hnormHinv_sq (by norm_num) (sq_nonneg ‖H‖)])
  exact ⟨hH_unit, genCond_one, h5, by rw [genCond_one]; linarith⟩

/-- **QR strict conditioning contraction witness (L842 erratum)**: `A = diagonal ![2, 1, 1]`
(`genCond A = 2`) with `C = [1, 0, 0]` yields `genCond ((A * Q₂)ᵀ * (A * Q₂)) = 1 < 4`. -/
theorem exists_counterexample_qr_kappa_sq_lt :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 1]
    let C : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 0, 0]]
    let Q₁ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
    let Q₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0], ![0, 1]]
    let R₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    Cᵀ = Q₁ * R₁ ∧ Q₁.IsUnitaryCols ∧ Q₂.IsUnitaryCols ∧ Q₁ᵀ * Q₂ = 0 ∧
      Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1 ∧ C * Q₂ = 0 ∧ IsUnit R₁ ∧
      genCond A = 2 ∧ genCond ((A * Q₂)ᵀ * (A * Q₂)) = 1 ∧
      genCond ((A * Q₂)ᵀ * (A * Q₂)) < (genCond A) ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  intro A C Q₁ Q₂ R₁
  let Ainv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1 / 2, 1, 1]
  have hAAinv : A * Ainv = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, Ainv]
  have hA_unit : IsUnit A := ⟨⟨A, Ainv, hAAinv, mul_eq_one_comm.mp hAAinv⟩, rfl⟩
  have hnormA : ‖A‖ = 2 := by
    rw [show A = Matrix.diagonal ![2, 1, 1] from rfl, Matrix.l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      fin_cases i <;> norm_num) (by simpa using norm_le_pi_norm ![(2 : ℝ), 1, 1] 0)
  have hnormAinv : ‖A⁻¹‖ = 1 := by
    rw [Matrix.inv_eq_right_inv hAAinv, show Ainv = Matrix.diagonal ![1 / 2, 1, 1] from rfl,
      Matrix.l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i <;> norm_num) (by simpa using norm_le_pi_norm ![(1 / 2 : ℝ), 1, 1] 1)
  have hgenA : genCond A = 2 := by
    rw [genCond_def, Matrix.IsUnit.pinv_eq_inv hA_unit, hnormA, hnormAinv, mul_one]
  have hgenRed : genCond ((A * Q₂)ᵀ * (A * Q₂)) = 1 := by
    rw [show (A * Q₂)ᵀ * (A * Q₂) = 1 from by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Q₂, Matrix.mul_apply, Fin.sum_univ_three],
      genCond_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, isUnit_one, hgenA, hgenRed, by rw [hgenRed, hgenA]; norm_num⟩
  · ext i j; fin_cases i <;> (fin_cases j; simp [C, Q₁, R₁, Matrix.mul_apply])
  · rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i; fin_cases j; simp [Q₁, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q₂, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i; fin_cases j <;> simp [Q₁, Q₂, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [Q₁, Q₂]
  · ext i j; fin_cases i; fin_cases j <;> simp [C, Q₂, Matrix.mul_apply, Fin.sum_univ_three]

end EqualityEliminationBridge

end Papers.arxiv_2012_10423
