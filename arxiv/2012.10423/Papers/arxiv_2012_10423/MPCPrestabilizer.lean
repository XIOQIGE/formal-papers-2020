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

public import Papers.arxiv_2012_10423.MPCCondensing
public import PaperLib.Optimization.Control.Riccati.FiniteHorizon

import Mathlib.Algebra.Order.Star.Real

/-!
# Riccati Prestabilizer, Move Blocking, and CSTR MPC Benchmark

Lean 4 formalization of the finite-horizon Riccati prestabilizer, move-blocking and
basis-function input parameterizations, and the continuous stirred tank reactor (CSTR) MPC
benchmark from Sections 5, 5.2, and 6 of Alberto Bemporad and Gionata Cimini, *Reduction of the
Number of Variables in Parametric Constrained Least-Squares Problems* (`arXiv:2012.10423v1`).

## Main declarations

- **Riccati prestabilizer**: `ltvRiccatiP`, `ltvRiccatiK`, `ltvRiccatiP_const`, `ltvRiccatiK_const`,
  `prestabilizeControl`, `unprestabilizeControl`, `prestabilizerEquiv`, `ltvFiniteCost`,
  `ltvFiniteCost_eq_completion_of_squares`, `ltvFiniteCost_prestabilizeControl`.
- **Move blocking and basis functions**: `basisInputSeq`, `moveBlockingInputSeq`,
  `moveBlockingInputSeq_eq_basisInputSeq`, `moveBlockingInputSeq_eq_on_block`,
  `moveBlockingInputSeq_injective`, `moveBlockingMatrix`, `rank_moveBlockingMatrix`,
  `controlHorizonSteps`, `rank_moveBlockingMatrix_controlHorizon`,
  `moveBlockingInputSeq_controlHorizon_frozen`.
- **CSTR benchmark, witness, and control-horizon bridge**: `cstrHorizon`, `cstrControlHorizon`,
  `cstrExtendedA`, `cstrExtendedB`, `ltvRollout_cstrExtended`, `IsCSTRInputAdmissible`,
  `cstrClosedLoopIndex`, `ltiBenchmarkWitness`, `cstrControlHorizon_moveBlocking_bridge`,
  `cstrExtended_uAbs_eq_moveBlocking`.

## Source correspondence

In `input_parameterization_arxiv.tex` (`arXiv:2012.10423v1`):
- Section 5 (`\label{eq:prestabilizer}`, `\label{eq:DP}`): `ltvRiccatiP`, `ltvRiccatiK`,
  `prestabilizerEquiv`, `ltvFiniteCost_prestabilizeControl`.
- Subsection 5.2 & Section 6 (`\label{eq:blocking-moves-phi}`, `\label{eq:blocking-moves}`,
  `\label{eq:cost_J}`): `basisInputSeq`, `moveBlockingInputSeq`, `rank_moveBlockingMatrix`,
  `cstrExtendedA`, `IsCSTRInputAdmissible`, `cstrClosedLoopIndex`,
  `cstrControlHorizon_moveBlocking_bridge`.

## Formalization Notes

1. **Stage index `\mathcal{P}_k` for `\mathcal{P}_{k+1}` in `\label{eq:DP}` (`arXiv:2012.10423v1`,
   Section 5, p. 6, line 812)**: the feedback gain uses `\mathcal{P}_k` instead of
   `\mathcal{P}_{k+1}`. `ltvRiccatiK` uses `\mathcal{P}_{k+1}`, and `ltvRiccatiK_ne_unshifted_gain`
   gives a 1-step counterexample.
2. **Extended-state column index in CSTR weight `R_x` (`arXiv:2012.10423v1`, Section 6, p. 9,
   line 1179)**: on $[x_k^\top, u_{k-1}]^\top = [T_{r,k}, C_{A,k}, T_{c,k-1}]^\top$, entry `(1, 2)`
   selects $T_{c,k-1}$ instead of $C_{A,k}$ (`cstrPrintedStateWeight_mulVec`); `cstrStateWeight`
   places `1` at `(1, 1)` matching `\label{eq:cost_J}`.
-/

@[expose] public section

namespace Papers.arxiv_2012_10423

open scoped Matrix

/-! ### 1. Riccati Prestabilizer and Objective Decoupling -/

section RiccatiPrestabilizer

/-- Backward time-varying Riccati recursion $\mathcal{P}_k$ over horizon `T` initialized at
$\mathcal{P}_T = P_f$ (`\label{eq:DP}`). -/
noncomputable def ltvRiccatiP {nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (R : ℕ → Matrix (Fin nu) (Fin nu) ℝ)
    (Pf : Matrix (Fin nx) (Fin nx) ℝ) (T k : ℕ) : Matrix (Fin nx) (Fin nx) ℝ :=
  Nat.rec Pf
    (fun d Pd ↦ Matrix.riccatiStep (A (T - (d + 1))) (B (T - (d + 1)))
      (Q (T - (d + 1))) (R (T - (d + 1))) Pd)
    (T - k)

@[simp, grind =] lemma ltvRiccatiP_of_le {nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (R : ℕ → Matrix (Fin nu) (Fin nu) ℝ)
    (Pf : Matrix (Fin nx) (Fin nx) ℝ) {T k : ℕ} (hk : T ≤ k) :
    ltvRiccatiP A B Q R Pf T k = Pf := by
  rw [ltvRiccatiP, Nat.sub_eq_zero_of_le hk]; rfl

/-- Backward Riccati one-step equation for `k < T` (`\label{eq:DP}`). -/
theorem ltvRiccatiP_of_lt {nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (R : ℕ → Matrix (Fin nu) (Fin nu) ℝ)
    (Pf : Matrix (Fin nx) (Fin nx) ℝ) {T k : ℕ} (hk : k < T) :
    ltvRiccatiP A B Q R Pf T k =
      Matrix.riccatiStep (A k) (B k) (Q k) (R k) (ltvRiccatiP A B Q R Pf T (k + 1)) := by
  rw [ltvRiccatiP, ltvRiccatiP, show T - k = (T - (k + 1)) + 1 by omega]
  dsimp only; rw [show T - (T - (k + 1) + 1) = k by omega]

/-- Positive semidefiniteness of `ltvRiccatiP` when `Q k ≥ 0`, `R k > 0`, and `Pf ≥ 0`. -/
theorem posSemidef_ltvRiccatiP {nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    {Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ} {R : ℕ → Matrix (Fin nu) (Fin nu) ℝ}
    {Pf : Matrix (Fin nx) (Fin nx) ℝ} {T : ℕ}
    (hQ : ∀ k < T, (Q k).PosSemidef) (hR : ∀ k < T, (R k).PosDef) (hPf : Pf.PosSemidef)
    (k : ℕ) : (ltvRiccatiP A B Q R Pf T k).PosSemidef := by
  rw [ltvRiccatiP]
  let recF : ℕ → Matrix (Fin nx) (Fin nx) ℝ :=
    Nat.rec Pf fun d Pd ↦
      Matrix.riccatiStep (A (T - (d + 1))) (B (T - (d + 1))) (Q (T - (d + 1))) (R (T - (d + 1))) Pd
  suffices hd : ∀ d ≤ T, (recF d).PosSemidef from hd (T - k) (by omega)
  intro d; induction d with
  | zero => intro _; exact hPf
  | succ d ih =>
    intro hdT; have hlt : T - (d + 1) < T := by omega
    exact Matrix.posSemidef_riccatiStep _ _ (hQ _ hlt) (hR _ hlt) (ih (by omega))

/-- Repaired time-varying Riccati feedback gain
$\mathcal{K}_k = -(\mathcal{R}_k + \mathcal{B}_k^\top \mathcal{P}_{k+1} \mathcal{B}_k)^{-1}
\mathcal{B}_k^\top \mathcal{P}_{k+1} \mathcal{A}_k$ (`\label{eq:DP}`, using $\mathcal{P}_{k+1}$). -/
noncomputable def ltvRiccatiK {nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (R : ℕ → Matrix (Fin nu) (Fin nu) ℝ)
    (Pf : Matrix (Fin nx) (Fin nx) ℝ) (T k : ℕ) : Matrix (Fin nu) (Fin nx) ℝ :=
  -Matrix.lqrGain (A k) (B k) (R k) (ltvRiccatiP A B Q R Pf T (k + 1))

/-- Definitional formula for `ltvRiccatiK`. -/
theorem ltvRiccatiK_def {nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (R : ℕ → Matrix (Fin nu) (Fin nu) ℝ)
    (Pf : Matrix (Fin nx) (Fin nx) ℝ) (T k : ℕ) :
    ltvRiccatiK A B Q R Pf T k =
      -Matrix.lqrGain (A k) (B k) (R k) (ltvRiccatiP A B Q R Pf T (k + 1)) := rfl

/-- **LTI agreement of `ltvRiccatiP` with `Matrix.riccatiIter`**. -/
theorem ltvRiccatiP_const {nx nu : ℕ}
    (A₀ : Matrix (Fin nx) (Fin nx) ℝ) (B₀ : Matrix (Fin nx) (Fin nu) ℝ)
    (Q₀ : Matrix (Fin nx) (Fin nx) ℝ) (R₀ : Matrix (Fin nu) (Fin nu) ℝ)
    (Pf : Matrix (Fin nx) (Fin nx) ℝ) (T k : ℕ) :
    ltvRiccatiP (fun _ ↦ A₀) (fun _ ↦ B₀) (fun _ ↦ Q₀) (fun _ ↦ R₀) Pf T k =
      Matrix.riccatiIter A₀ B₀ Q₀ R₀ Pf (T - k) := by
  rw [ltvRiccatiP]; generalize T - k = d
  induction d with
  | zero => rw [Matrix.riccatiIter_zero]; rfl
  | succ d ih => dsimp only; rw [ih, Matrix.riccatiIter_succ]

/-- **LTI agreement of `ltvRiccatiK` with `-Matrix.lqrGain`**. -/
theorem ltvRiccatiK_const {nx nu : ℕ}
    (A₀ : Matrix (Fin nx) (Fin nx) ℝ) (B₀ : Matrix (Fin nx) (Fin nu) ℝ)
    (Q₀ : Matrix (Fin nx) (Fin nx) ℝ) (R₀ : Matrix (Fin nu) (Fin nu) ℝ)
    (Pf : Matrix (Fin nx) (Fin nx) ℝ) (T k : ℕ) :
    ltvRiccatiK (fun _ ↦ A₀) (fun _ ↦ B₀) (fun _ ↦ Q₀) (fun _ ↦ R₀) Pf T k =
      -Matrix.lqrGain A₀ B₀ R₀ (Matrix.riccatiIter A₀ B₀ Q₀ R₀ Pf (T - 1 - k)) := by
  rw [ltvRiccatiK_def, ltvRiccatiP_const, show T - (k + 1) = T - 1 - k by omega]

/-- **Counterexample to the unshifted `\mathcal{P}_k` index in `\label{eq:DP}`**
(`arXiv:2012.10423v1`, line 812). -/
theorem ltvRiccatiK_ne_unshifted_gain :
    let A : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let B : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Q : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let R : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Pf : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P₀ := ltvRiccatiP A B Q R Pf 1 0
    ltvRiccatiK A B Q R Pf 1 0 0 0 = -1 / 2 ∧
      (-Matrix.lqrGain (A 0) (B 0) (R 0) P₀) 0 0 = -1 / 3 ∧
      ltvRiccatiK A B Q R Pf 1 0 ≠ -Matrix.lqrGain (A 0) (B 0) (R 0) P₀ := by
  intro A B Q R Pf P₀
  have hinv : ∀ c : ℝ, c ≠ 0 →
      (Matrix.of fun _ _ : Fin 1 ↦ c)⁻¹ = Matrix.of fun _ _ : Fin 1 ↦ c⁻¹ := fun c hc ↦ by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; rw [Matrix.mul_apply]; simp [mul_inv_cancel₀ hc]
  have hH1 : Matrix.lqrControlHessian (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.of fun _ _ ↦ (2 : ℝ) := by
    ext a b; fin_cases a; fin_cases b; simp [Matrix.lqrControlHessian_apply]; norm_num
  have hP0 : P₀ = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
    dsimp only [P₀]
    rw [ltvRiccatiP_of_lt _ _ _ _ _ (by decide : 0 < 1), ltvRiccatiP_of_le _ _ _ _ _ le_rfl]
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.riccatiStep_apply]; dsimp only [A, B, Q, R, Pf]
    rw [hH1, hinv 2 (by norm_num)]; simp; norm_num
  have hKtrue : ltvRiccatiK A B Q R Pf 1 0 0 0 = -1 / 2 := by
    rw [ltvRiccatiK_def, ltvRiccatiP_of_le _ _ _ _ _ le_rfl, Matrix.neg_apply,
      Matrix.lqrGain_apply]
    dsimp only [A, B, R, Pf]; rw [hH1, hinv 2 (by norm_num)]; simp [Matrix.mul_apply]; norm_num
  have hKbad : (-Matrix.lqrGain (A 0) (B 0) (R 0) P₀) 0 0 = -1 / 3 := by
    rw [hP0, Matrix.neg_apply, Matrix.lqrGain_apply]; dsimp only [A, B, R]
    have hH2 : Matrix.lqrControlHessian (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of fun _ _ ↦ (1 / 2 : ℝ)) =
          Matrix.of fun _ _ ↦ (3 / 2 : ℝ) := by
      ext a b; fin_cases a; fin_cases b; simp [Matrix.lqrControlHessian_apply]; norm_num
    rw [hH2, hinv (3 / 2) (by norm_num)]; simp [Matrix.mul_apply]; norm_num
  refine ⟨hKtrue, hKbad, fun heq ↦ ?_⟩
  have h00 := congrArg (fun M ↦ M 0 0) heq; linarith

/-- Prestabilizing control map $u_k = \mathcal{K}_k x_k + u_k^c$ (`\label{eq:prestabilizer}`). -/
def prestabilizeControl {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (K : ℕ → Matrix (Fin nu) (Fin nx) ℝ) (x₀ : Fin nx → ℝ)
    (uc : Fin T → Fin nu → ℝ) (k : Fin T) : Fin nu → ℝ :=
  K k.1 *ᵥ ltvRollout (fun t ↦ A t + B t * K t) B x₀
    (fun t ↦ if h : t < T then uc ⟨t, h⟩ else 0) k.1 + uc k

/-- Inverse prestabilizer map $u_k^c = u_k - \mathcal{K}_k x_k$. -/
def unprestabilizeControl {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (K : ℕ → Matrix (Fin nu) (Fin nx) ℝ) (x₀ : Fin nx → ℝ)
    (u : Fin T → Fin nu → ℝ) (k : Fin T) : Fin nu → ℝ :=
  u k - K k.1 *ᵥ ltvRollout A B x₀ (fun t ↦ if h : t < T then u ⟨t, h⟩ else 0) k.1

/-- Open-loop rollout under `prestabilizeControl` agrees with closed-loop rollout for `t ≤ T`. -/
theorem ltvRollout_prestabilizeControl {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (K : ℕ → Matrix (Fin nu) (Fin nx) ℝ) (x₀ : Fin nx → ℝ)
    (uc : Fin T → Fin nu → ℝ) {t : ℕ} (ht : t ≤ T) :
    ltvRollout A B x₀
        (fun j ↦ if h : j < T then prestabilizeControl A B K x₀ uc ⟨j, h⟩ else 0) t =
      ltvRollout (fun j ↦ A j + B j * K j) B x₀
        (fun j ↦ if h : j < T then uc ⟨j, h⟩ else 0) t := by
  induction t with
  | zero => rw [ltvRollout_zero, ltvRollout_zero]
  | succ m ih =>
    have hmT : m < T := ht
    rw [ltvRollout_succ, ltvRollout_succ, ih (Nat.le_of_succ_le ht)]
    simp only [hmT, ↓reduceDIte, prestabilizeControl, Matrix.mulVec_add, Matrix.add_mulVec,
      Matrix.mulVec_mulVec]; abel

@[simp, grind =] lemma unprestabilizeControl_prestabilizeControl {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (K : ℕ → Matrix (Fin nu) (Fin nx) ℝ) (x₀ : Fin nx → ℝ) (uc : Fin T → Fin nu → ℝ) :
    unprestabilizeControl A B K x₀ (prestabilizeControl A B K x₀ uc) = uc := by
  funext k
  rw [unprestabilizeControl, ltvRollout_prestabilizeControl A B K x₀ uc k.2.le, prestabilizeControl]
  abel

@[simp, grind =] lemma prestabilizeControl_unprestabilizeControl {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (K : ℕ → Matrix (Fin nu) (Fin nx) ℝ) (x₀ : Fin nx → ℝ) (u : Fin T → Fin nu → ℝ) :
    prestabilizeControl A B K x₀ (unprestabilizeControl A B K x₀ u) = u := by
  have hroll : ∀ t ≤ T,
      ltvRollout (fun j ↦ A j + B j * K j) B x₀
          (fun j ↦ if h : j < T then unprestabilizeControl A B K x₀ u ⟨j, h⟩ else 0) t =
        ltvRollout A B x₀ (fun j ↦ if h : j < T then u ⟨j, h⟩ else 0) t := by
    intro t ht; induction t with
    | zero => rw [ltvRollout_zero, ltvRollout_zero]
    | succ m ih =>
      have hmT : m < T := ht
      rw [ltvRollout_succ, ltvRollout_succ, ih (Nat.le_of_succ_le ht)]
      simp only [hmT, ↓reduceDIte, unprestabilizeControl, Matrix.mulVec_sub, Matrix.add_mulVec,
        Matrix.mulVec_mulVec]; abel
  funext k; rw [prestabilizeControl, hroll k.1 k.2.le, unprestabilizeControl]; abel

/-- **Prestabilizer bijection (`\label{eq:prestabilizer}`)** between `uc` and `u`. -/
def prestabilizerEquiv {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (K : ℕ → Matrix (Fin nu) (Fin nx) ℝ) (x₀ : Fin nx → ℝ) :
    (Fin T → Fin nu → ℝ) ≃ (Fin T → Fin nu → ℝ) where
  toFun := prestabilizeControl A B K x₀
  invFun := unprestabilizeControl A B K x₀
  left_inv := unprestabilizeControl_prestabilizeControl A B K x₀
  right_inv := prestabilizeControl_unprestabilizeControl A B K x₀

/-- Affine decomposition of `prestabilizeControl` into its zero-state linear map plus offset. -/
theorem prestabilizeControl_eq_linear_add_offset {T nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (K : ℕ → Matrix (Fin nu) (Fin nx) ℝ) (x₀ : Fin nx → ℝ) (uc : Fin T → Fin nu → ℝ) :
    prestabilizeControl A B K x₀ uc =
      prestabilizeControl A B K 0 uc + prestabilizeControl A B K x₀ 0 := by
  funext k; simp only [Pi.add_apply, prestabilizeControl]
  have hlin := ltvRollout_add (fun t ↦ A t + B t * K t) B 0 x₀
    (fun t ↦ if h : t < T then uc ⟨t, h⟩ else 0) 0 k.1
  have hzero : (fun t ↦ if h : t < T then (0 : Fin T → Fin nu → ℝ) ⟨t, h⟩ else 0) = 0 := by
    funext t; simp
  rw [zero_add, add_zero] at hlin
  rw [hlin, hzero, Matrix.mulVec_add, Pi.zero_apply, add_zero]; abel

/-- Finite-horizon time-varying quadratic cost
$J_T(x_0, u) = \sum_{k=0}^{T-1} (x_k^\top \mathcal{Q}_k x_k + u_k^\top \mathcal{R}_k u_k) +
x_T^\top P_f x_T$. -/
def ltvFiniteCost {nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (R : ℕ → Matrix (Fin nu) (Fin nu) ℝ)
    (Pf : Matrix (Fin nx) (Fin nx) ℝ) (T : ℕ) (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) : ℝ :=
  (∑ k ∈ Finset.range T,
      (ltvRollout A B x₀ u k ⬝ᵥ (Q k *ᵥ ltvRollout A B x₀ u k) + u k ⬝ᵥ (R k *ᵥ u k))) +
    ltvRollout A B x₀ u T ⬝ᵥ (Pf *ᵥ ltvRollout A B x₀ u T)

/-- **LTI agreement of `ltvFiniteCost` with `Matrix.lqrFiniteCost`**. -/
theorem ltvFiniteCost_const_eq_lqrFiniteCost {nx nu : ℕ}
    (A₀ : Matrix (Fin nx) (Fin nx) ℝ) (B₀ : Matrix (Fin nx) (Fin nu) ℝ)
    (Q₀ : Matrix (Fin nx) (Fin nx) ℝ) (R₀ : Matrix (Fin nu) (Fin nu) ℝ)
    (Pf : Matrix (Fin nx) (Fin nx) ℝ) (T : ℕ) (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    ltvFiniteCost (fun _ ↦ A₀) (fun _ ↦ B₀) (fun _ ↦ Q₀) (fun _ ↦ R₀) Pf T x₀ u =
      Matrix.lqrFiniteCost A₀ B₀ Q₀ R₀ Pf T x₀ u := by
  rw [ltvFiniteCost, Matrix.lqrFiniteCost_def, ltvRollout_const_eq_controlTrajectory]

/-- **Time-varying finite-horizon completion of squares** (specializing in LTI to
`Matrix.lqrFiniteCost_eq_completion_of_squares`). -/
theorem ltvFiniteCost_eq_completion_of_squares {nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    {Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ} {R : ℕ → Matrix (Fin nu) (Fin nu) ℝ}
    {Pf : Matrix (Fin nx) (Fin nx) ℝ} {T : ℕ}
    (hQ : ∀ k < T, (Q k).PosSemidef) (hR : ∀ k < T, (R k).PosDef) (hPf : Pf.PosSemidef)
    (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    ltvFiniteCost A B Q R Pf T x₀ u =
      x₀ ⬝ᵥ (ltvRiccatiP A B Q R Pf T 0 *ᵥ x₀) +
        ∑ k ∈ Finset.range T,
          (u k - ltvRiccatiK A B Q R Pf T k *ᵥ ltvRollout A B x₀ u k) ⬝ᵥ
            ((R k + (B k)ᵀ * ltvRiccatiP A B Q R Pf T (k + 1) * B k) *ᵥ
              (u k - ltvRiccatiK A B Q R Pf T k *ᵥ ltvRollout A B x₀ u k)) := by
  let x := ltvRollout A B x₀ u
  let P := ltvRiccatiP A B Q R Pf T
  have hstep : ∀ k < T,
      (x k ⬝ᵥ (Q k *ᵥ x k) + u k ⬝ᵥ (R k *ᵥ u k)) =
        (x k ⬝ᵥ (P k *ᵥ x k) - x (k + 1) ⬝ᵥ (P (k + 1) *ᵥ x (k + 1))) +
          (u k - ltvRiccatiK A B Q R Pf T k *ᵥ x k) ⬝ᵥ
            ((R k + (B k)ᵀ * P (k + 1) * B k) *ᵥ
              (u k - ltvRiccatiK A B Q R Pf T k *ᵥ x k)) := fun k hk ↦ by
    have hcomp := Matrix.lqr_step_completion_of_squares (A k) (B k) (Q k) (hR k hk)
      (posSemidef_ltvRiccatiP A B hQ hR hPf (k + 1)) (x k) (u k)
    have hxsucc : x (k + 1) = A k *ᵥ x k + B k *ᵥ u k := ltvRollout_succ A B x₀ u k
    have hPk : P k = Matrix.riccatiStep (A k) (B k) (Q k) (R k) (P (k + 1)) :=
      ltvRiccatiP_of_lt A B Q R Pf hk
    have hdev : u k - ltvRiccatiK A B Q R Pf T k *ᵥ x k =
        u k + Matrix.lqrGain (A k) (B k) (R k) (P (k + 1)) *ᵥ x k := by
      rw [ltvRiccatiK_def, Matrix.neg_mulVec, sub_neg_eq_add]
    rw [hxsucc, hPk, hdev, ← Matrix.lqrControlHessian_def]; linarith
  have htele : ∀ M ≤ T,
      (∑ k ∈ Finset.range M, (x k ⬝ᵥ (P k *ᵥ x k) - x (k + 1) ⬝ᵥ (P (k + 1) *ᵥ x (k + 1)))) =
        x 0 ⬝ᵥ (P 0 *ᵥ x 0) - x M ⬝ᵥ (P M *ᵥ x M) := by
    intro M hMT; induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hMT)]; ring
  have hsum :
      (∑ k ∈ Finset.range T, (x k ⬝ᵥ (Q k *ᵥ x k) + u k ⬝ᵥ (R k *ᵥ u k))) =
        (∑ k ∈ Finset.range T, (x k ⬝ᵥ (P k *ᵥ x k) - x (k + 1) ⬝ᵥ (P (k + 1) *ᵥ x (k + 1)))) +
          ∑ k ∈ Finset.range T,
            (u k - ltvRiccatiK A B Q R Pf T k *ᵥ x k) ⬝ᵥ
              ((R k + (B k)ᵀ * P (k + 1) * B k) *ᵥ
                (u k - ltvRiccatiK A B Q R Pf T k *ᵥ x k)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ hstep k (Finset.mem_range.mp hk)
  rw [ltvFiniteCost]
  change (∑ k ∈ Finset.range T, (x k ⬝ᵥ (Q k *ᵥ x k) + u k ⬝ᵥ (R k *ᵥ u k))) +
      x T ⬝ᵥ (Pf *ᵥ x T) = _
  rw [hsum, htele T le_rfl]
  have hx0 : x 0 = x₀ := ltvRollout_zero A B x₀ u
  have hPT : P T = Pf := ltvRiccatiP_of_le A B Q R Pf le_rfl
  rw [hx0, hPT]; ring

/-- **Prestabilizer objective decoupling (`\label{eq:prestabilizer}`, `\label{eq:DP}`)**: under
$u_k = \mathcal{K}_k x_k + u_k^c$, the finite-horizon LQ cost decouples into
$x_0^\top \mathcal{P}_0 x_0 + \sum_{k=0}^{T-1} (u_k^c)^\top (\mathcal{R}_k +
\mathcal{B}_k^\top \mathcal{P}_{k+1} \mathcal{B}_k) u_k^c$. -/
theorem ltvFiniteCost_prestabilizeControl {nx nu T : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    {Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ} {R : ℕ → Matrix (Fin nu) (Fin nu) ℝ}
    {Pf : Matrix (Fin nx) (Fin nx) ℝ}
    (hQ : ∀ k < T, (Q k).PosSemidef) (hR : ∀ k < T, (R k).PosDef) (hPf : Pf.PosSemidef)
    (x₀ : Fin nx → ℝ) (uc : Fin T → Fin nu → ℝ) :
    ltvFiniteCost A B Q R Pf T x₀
        (fun j ↦ if h : j < T then
          prestabilizeControl A B (ltvRiccatiK A B Q R Pf T) x₀ uc ⟨j, h⟩ else 0) =
      x₀ ⬝ᵥ (ltvRiccatiP A B Q R Pf T 0 *ᵥ x₀) +
        ∑ k : Fin T,
          uc k ⬝ᵥ
            ((R k.1 + (B k.1)ᵀ * ltvRiccatiP A B Q R Pf T (k.1 + 1) * B k.1) *ᵥ uc k) := by
  let K := ltvRiccatiK A B Q R Pf T
  let uExt : ℕ → Fin nu → ℝ :=
    fun j ↦ if h : j < T then prestabilizeControl A B K x₀ uc ⟨j, h⟩ else 0
  let ucExt : ℕ → Fin nu → ℝ := fun j ↦ if h : j < T then uc ⟨j, h⟩ else 0
  rw [ltvFiniteCost_eq_completion_of_squares A B hQ hR hPf x₀ uExt]; congr 1
  have hrhs : (∑ k : Fin T, uc k ⬝ᵥ
      ((R k.1 + (B k.1)ᵀ * ltvRiccatiP A B Q R Pf T (k.1 + 1) * B k.1) *ᵥ uc k)) =
      ∑ j ∈ Finset.range T, ucExt j ⬝ᵥ
        ((R j + (B j)ᵀ * ltvRiccatiP A B Q R Pf T (j + 1) * B j) *ᵥ ucExt j) := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun k _ ↦ by simp [ucExt]
  rw [hrhs]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjT : j < T := Finset.mem_range.mp hj
  have hdev : uExt j - K j *ᵥ ltvRollout A B x₀ uExt j = ucExt j := by
    have hroll : ltvRollout A B x₀ uExt j = ltvRollout (fun t ↦ A t + B t * K t) B x₀ ucExt j :=
      ltvRollout_prestabilizeControl A B K x₀ uc hjT.le
    rw [hroll]; simp only [uExt, ucExt, hjT, ↓reduceDIte, prestabilizeControl]; abel
  rw [hdev]

end RiccatiPrestabilizer

/-! ### 2. Move Blocking and Basis-Function Input Parameterizations -/

section MoveBlockingAndBasis

/-- Basis-function input parameterization $u_k = \sum_{i} \Phi_i(k) v_i$
(`\label{eq:blocking-moves-phi}`). -/
def basisInputSeq {mu nu : ℕ} (Φ : ℕ → Fin mu → Matrix (Fin nu) (Fin nu) ℝ)
    (v : Fin mu → Fin nu → ℝ) (k : ℕ) : Fin nu → ℝ := ∑ i : Fin mu, Φ k i *ᵥ v i

/-- Definitional formula for `basisInputSeq`. -/
theorem basisInputSeq_def {mu nu : ℕ} (Φ : ℕ → Fin mu → Matrix (Fin nu) (Fin nu) ℝ)
    (v : Fin mu → Fin nu → ℝ) (k : ℕ) : basisInputSeq Φ v k = ∑ i : Fin mu, Φ k i *ᵥ v i := rfl

@[simp, grind =] lemma basisInputSeq_apply {mu nu : ℕ}
    (Φ : ℕ → Fin mu → Matrix (Fin nu) (Fin nu) ℝ) (v : Fin mu → Fin nu → ℝ) (k : ℕ) (r : Fin nu) :
    basisInputSeq Φ v k r = (∑ i : Fin mu, Φ k i *ᵥ v i) r := rfl

/-- Move-blocking step-basis input sequence $u_k = \sum_{i} \mathbf{1}_{k \ge k_i} v_i$
(`\label{eq:blocking-moves}`). -/
def moveBlockingInputSeq {mu nu : ℕ} (steps : Fin mu → ℕ)
    (v : Fin mu → Fin nu → ℝ) (k : ℕ) : Fin nu → ℝ := ∑ i : Fin mu, if steps i ≤ k then v i else 0

/-- Definitional formula for `moveBlockingInputSeq`. -/
theorem moveBlockingInputSeq_def {mu nu : ℕ} (steps : Fin mu → ℕ)
    (v : Fin mu → Fin nu → ℝ) (k : ℕ) :
    moveBlockingInputSeq steps v k = ∑ i : Fin mu, if steps i ≤ k then v i else 0 := rfl

@[simp, grind =] lemma moveBlockingInputSeq_apply {mu nu : ℕ} (steps : Fin mu → ℕ)
    (v : Fin mu → Fin nu → ℝ) (k : ℕ) (r : Fin nu) :
    moveBlockingInputSeq steps v k r = ∑ i : Fin mu, if steps i ≤ k then v i r else 0 := by
  rw [moveBlockingInputSeq, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : steps i ≤ k <;> simp [h]

/-- **Move blocking as a special case of `basisInputSeq`**. -/
theorem moveBlockingInputSeq_eq_basisInputSeq {mu nu : ℕ} (steps : Fin mu → ℕ)
    (v : Fin mu → Fin nu → ℝ) (k : ℕ) :
    moveBlockingInputSeq steps v k =
      basisInputSeq (fun t i ↦ if steps i ≤ t then 1 else 0) v k := by
  rw [moveBlockingInputSeq_def, basisInputSeq_def]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : steps i ≤ k <;> simp [h]

/-- End of the `i`-th blocking interval within horizon `T`. -/
def nextMoveStep {mu : ℕ} (T : ℕ) (steps : Fin mu → ℕ) (i : Fin mu) : ℕ :=
  if h : i.1 + 1 < mu then steps ⟨i.1 + 1, h⟩ else T

/-- At switching instant `steps i` under `StrictMono steps`, `moveBlockingInputSeq` sums `v j` over
`j ≤ i`. -/
theorem moveBlockingInputSeq_at_step {mu nu : ℕ} {steps : Fin mu → ℕ}
    (hmono : StrictMono steps) (v : Fin mu → Fin nu → ℝ) (i : Fin mu) :
    moveBlockingInputSeq steps v (steps i) = ∑ j : Fin mu, if j ≤ i then v j else 0 := by
  rw [moveBlockingInputSeq_def]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [hmono.le_iff_le]

/-- **Piecewise-constant property of move blocking** on `[steps i, nextMoveStep T steps i)`. -/
theorem moveBlockingInputSeq_eq_on_block {mu nu T : ℕ} {steps : Fin mu → ℕ}
    (hmono : StrictMono steps) (v : Fin mu → Fin nu → ℝ) (i : Fin mu) {k : ℕ}
    (hlo : steps i ≤ k) (hhi : k < nextMoveStep T steps i) :
    moveBlockingInputSeq steps v k = moveBlockingInputSeq steps v (steps i) := by
  rw [moveBlockingInputSeq_at_step hmono, moveBlockingInputSeq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : steps j ≤ k ↔ j ≤ i := by
    refine ⟨fun _ ↦ ?_, fun hji ↦ (hmono.monotone hji).trans hlo⟩
    by_contra hnot
    have hij : i < j := lt_of_not_ge hnot
    have hsucc : i.1 + 1 < mu := lt_of_le_of_lt hij j.2
    simp only [nextMoveStep, hsucc, ↓reduceDIte] at hhi
    have hle : steps ⟨i.1 + 1, hsucc⟩ ≤ steps j :=
      hmono.monotone (show (⟨i.1 + 1, hsucc⟩ : Fin mu) ≤ j from hij)
    omega
  simp [hiff]

/-- **Injectivity of finite-horizon move blocking** under `StrictMono steps` and
`∀ i, steps i < T`. -/
theorem moveBlockingInputSeq_injective {mu nu T : ℕ} {steps : Fin mu → ℕ}
    (hmono : StrictMono steps) (hT : ∀ i : Fin mu, steps i < T) :
    Function.Injective (fun (v : Fin mu → Fin nu → ℝ) (k : Fin T) ↦
      moveBlockingInputSeq steps v k.1) := by
  intro v₁ v₂ hv
  have hat : ∀ i : Fin mu,
      (∑ j : Fin mu, if j ≤ i then v₁ j else 0) = ∑ j : Fin mu, if j ≤ i then v₂ j else 0 :=
    fun i ↦ by simpa [moveBlockingInputSeq_at_step hmono] using congrFun hv ⟨steps i, hT i⟩
  suffices hall : ∀ n : ℕ, ∀ i : Fin mu, i.1 = n → v₁ i = v₂ i by funext i; exact hall i.1 i rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hin; have hsum := hat i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
    simp only [le_rfl, ↓reduceIte] at hsum
    have herase : (∑ j ∈ Finset.univ.erase i, if j ≤ i then v₁ j else 0) =
        ∑ j ∈ Finset.univ.erase i, if j ≤ i then v₂ j else 0 :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        by_cases hji : j ≤ i
        · simp [hji, ih j.1 (hin ▸ lt_of_le_of_ne hji (Fin.val_ne_of_ne hne)) j rfl]
        · simp [hji]
    rw [herase] at hsum; exact add_right_cancel hsum

/-- Stacked move-blocking basis matrix $\Phi \in \mathbb{R}^{(T n_u) \times (m_u n_u)}$. -/
def moveBlockingMatrix (T : ℕ) {mu nu : ℕ} (steps : Fin mu → ℕ) :
    Matrix (Fin T × Fin nu) (Fin mu × Fin nu) ℝ :=
  Matrix.of fun (k, r) (i, c) ↦ if steps i ≤ k.1 ∧ r = c then 1 else 0

@[simp, grind =] lemma moveBlockingMatrix_mulVec {T mu nu : ℕ} (steps : Fin mu → ℕ)
    (s : Fin mu × Fin nu → ℝ) (k : Fin T) (r : Fin nu) :
    (moveBlockingMatrix T steps *ᵥ s) (k, r) =
      moveBlockingInputSeq steps (fun i c ↦ s (i, c)) k.1 r := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, moveBlockingInputSeq_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases hik : steps i ≤ k.1 <;> simp [moveBlockingMatrix, hik]

/-- Full-column-rank injectivity of `moveBlockingMatrix T steps`. -/
theorem moveBlockingMatrix_mulVec_injective {T mu nu : ℕ} {steps : Fin mu → ℕ}
    (hmono : StrictMono steps) (hT : ∀ i : Fin mu, steps i < T) :
    Function.Injective (moveBlockingMatrix (nu := nu) T steps).mulVec := by
  intro s₁ s₂ hs
  have hv : (fun (k : Fin T) ↦ moveBlockingInputSeq steps (fun i c ↦ s₁ (i, c)) k.1) =
      fun (k : Fin T) ↦ moveBlockingInputSeq steps (fun i c ↦ s₂ (i, c)) k.1 := by
    funext k r; simpa [moveBlockingMatrix_mulVec] using congrFun hs (k, r)
  have hinj := moveBlockingInputSeq_injective (nu := nu) hmono hT hv
  funext ⟨i, c⟩; exact congrFun (congrFun hinj i) c

/-- **Full column rank of move blocking**: `(moveBlockingMatrix T steps).rank = mu * nu`. -/
theorem rank_moveBlockingMatrix {T mu nu : ℕ} {steps : Fin mu → ℕ}
    (hmono : StrictMono steps) (hT : ∀ i : Fin mu, steps i < T) :
    (moveBlockingMatrix (nu := nu) T steps).rank = mu * nu := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (moveBlockingMatrix_mulVec_injective hmono hT),
    Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Control-horizon move-blocking schedule `steps i = i.1` (`i = 0, ..., m_u - 1`). -/
def controlHorizonSteps (mu : ℕ) (i : Fin mu) : ℕ := i.1

@[simp, grind =] lemma controlHorizonSteps_apply (mu : ℕ) (i : Fin mu) :
    controlHorizonSteps mu i = i.1 := rfl

/-- `controlHorizonSteps mu` is strictly monotone. -/
theorem strictMono_controlHorizonSteps (mu : ℕ) : StrictMono (controlHorizonSteps mu) :=
  fun _ _ h ↦ h

/-- Under `controlHorizonSteps mu` (`mu ≤ T`), `moveBlockingMatrix` has rank `mu * nu`. -/
theorem rank_moveBlockingMatrix_controlHorizon {T mu nu : ℕ} (hmu : mu ≤ T) :
    (moveBlockingMatrix (nu := nu) T (controlHorizonSteps mu)).rank = mu * nu :=
  rank_moveBlockingMatrix (strictMono_controlHorizonSteps mu) fun i ↦ lt_of_lt_of_le i.2 hmu

/-- Under `controlHorizonSteps mu`, the input freezes constant for all `k ≥ mu - 1`. -/
theorem moveBlockingInputSeq_controlHorizon_frozen {mu nu : ℕ} (v : Fin mu → Fin nu → ℝ)
    {k : ℕ} (hk : mu ≤ k + 1) :
    moveBlockingInputSeq (controlHorizonSteps mu) v k = ∑ i : Fin mu, v i := by
  rw [moveBlockingInputSeq_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have hik : i.1 ≤ k := by omega
    simp [controlHorizonSteps, hik]

end MoveBlockingAndBasis

/-! ### 3. Section 6 CSTR Benchmark Problem and Non-Degenerate Witness -/

section CSTRBenchmarkAndWitness

/-- CSTR prediction horizon $T = 20$. -/
def cstrHorizon : ℕ := 20

/-- CSTR free-move control horizon $n = 3$. -/
def cstrControlHorizon : ℕ := 3

/-- CSTR input-increment penalty weight $R_{\delta u} = 0.01 \in \mathbb{R}^{1 \times 1}$. -/
noncomputable def cstrDeltaUWeight : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (0.01 : ℝ)

/-- Extended CSTR state vector $[T_r, C_A, u_{-1}]^\top \in \mathbb{R}^3$. -/
def cstrExtendState (x : Fin 2 → ℝ) (uPrev : Fin 1 → ℝ) : Fin 3 → ℝ
  | 0 => x 0
  | 1 => x 1
  | 2 => uPrev 0

/-- Extended $3 \times 3$ state transition matrix for $[x_k^\top, u_{k-1}]^\top$ under
$x_{k+1} = A_k x_k + B_k u_k$ and $u_k = u_{k-1} + \Delta u_k$. -/
def cstrExtendedA (Ap : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (Bp : ℕ → Matrix (Fin 2) (Fin 1) ℝ)
    (k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Ap k 0 0 | 0, 1 => Ap k 0 1 | 0, 2 => Bp k 0 0
    | 1, 0 => Ap k 1 0 | 1, 1 => Ap k 1 1 | 1, 2 => Bp k 1 0
    | 2, 0 => 0        | 2, 1 => 0        | 2, 2 => 1

/-- Extended $3 \times 1$ input matrix for $[x_k^\top, u_{k-1}]^\top$ driven by $\Delta u_k$. -/
def cstrExtendedB (Bp : ℕ → Matrix (Fin 2) (Fin 1) ℝ) (k : ℕ) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ match i with | 0 => Bp k 0 0 | 1 => Bp k 1 0 | 2 => 1

/-- CSTR state weight matrix $R_x = \mathrm{diag}(0, 1, 0)$ selecting concentration $C_A$. -/
def cstrStateWeight : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

/-- Matrix printed at line 1179 of `arXiv:2012.10423v1` with `1` in entry `(1, 2)`. -/
def cstrPrintedStateWeight : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 2 then 1 else 0

/-- Verification of the CSTR state-weight discrepancy on $[T_r, C_A, u_{-1}]^\top$. -/
theorem cstrPrintedStateWeight_mulVec (Tr CA uPrev : ℝ) :
    cstrPrintedStateWeight *ᵥ cstrExtendState ![Tr, CA] ![uPrev] = ![0, uPrev, 0] ∧
      cstrStateWeight *ᵥ cstrExtendState ![Tr, CA] ![uPrev] = ![0, CA, 0] := by
  refine ⟨?_, ?_⟩ <;>
  · funext i; fin_cases i <;>
      simp [cstrPrintedStateWeight, cstrStateWeight, cstrExtendState, Matrix.mulVec, dotProduct]

/-- **Exact equivalence of the CSTR extended-state incremental rollout**: evolving
`[x_k; u_{k-1}] ∈ ℝ^3` under `(cstrExtendedA Ap Bp, cstrExtendedB Bp)` and increments `du` matches
the 2-state rollout driven by cumulative coolant input $u_k = u_{-1} + \sum_{j=0}^k \Delta u_j$. -/
theorem ltvRollout_cstrExtended (Ap : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (Bp : ℕ → Matrix (Fin 2) (Fin 1) ℝ) (x₀ : Fin 2 → ℝ) (uPrev : Fin 1 → ℝ)
    (du : ℕ → Fin 1 → ℝ) (k : ℕ) :
    let uAbs : ℕ → Fin 1 → ℝ := fun t _ ↦ uPrev 0 + ∑ j ∈ Finset.range (t + 1), du j 0
    let uHist : ℕ → Fin 1 → ℝ := fun t _ ↦ uPrev 0 + ∑ j ∈ Finset.range t, du j 0
    ltvRollout (cstrExtendedA Ap Bp) (cstrExtendedB Bp) (cstrExtendState x₀ uPrev) du k =
      cstrExtendState (ltvRollout Ap Bp x₀ uAbs k) (uHist k) := by
  intro uAbs uHist
  induction k with
  | zero => funext i; fin_cases i <;> simp [cstrExtendState, uHist]
  | succ k ih =>
    rw [ltvRollout_succ, ih, ltvRollout_succ]
    have hu : uHist k 0 + du k 0 = uAbs k 0 := by
      simp only [uHist, uAbs, Finset.sum_range_succ]; ring
    funext i; fin_cases i
    · change (cstrExtendedA Ap Bp k *ᵥ cstrExtendState (ltvRollout Ap Bp x₀ uAbs k) (uHist k) +
          cstrExtendedB Bp k *ᵥ du k) 0 =
        (Ap k *ᵥ ltvRollout Ap Bp x₀ uAbs k + Bp k *ᵥ uAbs k) 0
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.isValue, cstrExtendedA, cstrExtendedB, cstrExtendState,
        Matrix.of_apply, ← hu]
      ring
    · change (cstrExtendedA Ap Bp k *ᵥ cstrExtendState (ltvRollout Ap Bp x₀ uAbs k) (uHist k) +
          cstrExtendedB Bp k *ᵥ du k) 1 =
        (Ap k *ᵥ ltvRollout Ap Bp x₀ uAbs k + Bp k *ᵥ uAbs k) 1
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.isValue, cstrExtendedA, cstrExtendedB, cstrExtendState,
        Matrix.of_apply, ← hu]
      ring
    · change (cstrExtendedA Ap Bp k *ᵥ cstrExtendState (ltvRollout Ap Bp x₀ uAbs k) (uHist k) +
          cstrExtendedB Bp k *ᵥ du k) 2 = uHist (k + 1) 0
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one,
        Fin.isValue, cstrExtendedA, cstrExtendedB, cstrExtendState, Matrix.of_apply, uHist,
        Finset.sum_range_succ]
      ring

/-- **CSTR control-horizon / move-blocking bridge** (`arXiv:2012.10423v1`, Section 5.2 &
Section 6): connects `cstrControlHorizon = 3` within `cstrHorizon = 20` to move-blocking rank `3`,
frozen control inputs `u k = u (k - 1)` for `k ≥ cstrControlHorizon`, and the frozen coolant
trajectory `uHist k` in `ltvRollout_cstrExtended` when `du k = 0` for all `k ≥ cstrControlHorizon`.
-/
theorem cstrControlHorizon_moveBlocking_bridge
    (Ap : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (Bp : ℕ → Matrix (Fin 2) (Fin 1) ℝ)
    (x₀ : Fin 2 → ℝ) (uPrev : Fin 1 → ℝ) (du : ℕ → Fin 1 → ℝ)
    (hdu : ∀ k ≥ cstrControlHorizon, du k = 0)
    (v : Fin cstrControlHorizon → Fin 1 → ℝ) :
    (moveBlockingMatrix (nu := 1) cstrHorizon
        (controlHorizonSteps cstrControlHorizon)).rank = 3 ∧
      (∀ k ≥ cstrControlHorizon,
        moveBlockingInputSeq (controlHorizonSteps cstrControlHorizon) v k =
          moveBlockingInputSeq (controlHorizonSteps cstrControlHorizon) v (k - 1)) ∧
      (let uAbs : ℕ → Fin 1 → ℝ :=
         fun t _ ↦ uPrev 0 + ∑ j ∈ Finset.range (t + 1), du j 0
       let uHist : ℕ → Fin 1 → ℝ :=
         fun t _ ↦ uPrev 0 + ∑ j ∈ Finset.range t, du j 0
       ∀ k ≥ cstrControlHorizon,
         uHist k 0 = uPrev 0 + ∑ j ∈ Finset.range cstrControlHorizon, du j 0 ∧
         ltvRollout (cstrExtendedA Ap Bp) (cstrExtendedB Bp)
           (cstrExtendState x₀ uPrev) du k =
           cstrExtendState (ltvRollout Ap Bp x₀ uAbs k) (uHist k) ∧
         ltvRollout (cstrExtendedA Ap Bp) (cstrExtendedB Bp)
           (cstrExtendState x₀ uPrev) du k 2 =
           uPrev 0 + ∑ j ∈ Finset.range cstrControlHorizon, du j 0) := by
  refine ⟨?_, fun k hk ↦ ?_, ?_⟩
  · simpa [cstrControlHorizon] using
      rank_moveBlockingMatrix (nu := 1) (strictMono_controlHorizonSteps cstrControlHorizon)
        fun i ↦ lt_of_lt_of_le i.2 (by decide : cstrControlHorizon ≤ cstrHorizon)
  · rw [moveBlockingInputSeq_controlHorizon_frozen v (by omega),
      moveBlockingInputSeq_controlHorizon_frozen v (by omega)]
  · intro uAbs uHist k hk
    have hsum : ∑ j ∈ Finset.range k, du j 0 =
        ∑ j ∈ Finset.range cstrControlHorizon, du j 0 := by
      symm
      exact Finset.sum_subset (Finset.range_mono hk) fun j hjk hjnot ↦ by
        have hjge : cstrControlHorizon ≤ j := by
          by_contra hlt; exact hjnot (Finset.mem_range.mpr (lt_of_not_ge hlt))
        simp [hdu j hjge]
    have huHist : uHist k 0 = uPrev 0 + ∑ j ∈ Finset.range cstrControlHorizon, du j 0 := by
      dsimp only [uHist]; rw [hsum]
    have hroll := ltvRollout_cstrExtended Ap Bp x₀ uPrev du k
    refine ⟨huHist, hroll, ?_⟩
    rw [hroll]; dsimp only [cstrExtendState]; exact huHist

/-- Under the CSTR control-horizon constraint `du k = 0` for `k ≥ cstrControlHorizon`, the
absolute coolant input `uAbs` in `ltvRollout_cstrExtended` coincides at every step with
`moveBlockingInputSeq (controlHorizonSteps cstrControlHorizon)`. -/
theorem cstrExtended_uAbs_eq_moveBlocking (uPrev : Fin 1 → ℝ) (du : ℕ → Fin 1 → ℝ)
    (hdu : ∀ k ≥ cstrControlHorizon, du k = 0) :
    let uAbs : ℕ → Fin 1 → ℝ := fun t _ ↦ uPrev 0 + ∑ j ∈ Finset.range (t + 1), du j 0
    let v : Fin cstrControlHorizon → Fin 1 → ℝ :=
      fun i ↦ if i.1 = 0 then uPrev + du 0 else du i.1
    ∀ k, uAbs k = moveBlockingInputSeq (controlHorizonSteps cstrControlHorizon) v k := by
  intro uAbs v k; funext r; fin_cases r
  simp only [uAbs, moveBlockingInputSeq_apply, controlHorizonSteps_apply]
  change uPrev 0 + ∑ j ∈ Finset.range (k + 1), du j 0 =
    ∑ i : Fin 3, if i.1 ≤ k then v i 0 else 0
  rw [Fin.sum_univ_three]
  rcases k with _ | _ | _ | k
  · simp [v]
  · simp [v, Finset.sum_range_succ]; ring
  · simp [v, Finset.sum_range_succ]; ring
  · have hsum : ∑ j ∈ Finset.range (k + 4), du j 0 =
        ∑ j ∈ Finset.range cstrControlHorizon, du j 0 := by
      symm
      exact Finset.sum_subset
        (Finset.range_mono (by unfold cstrControlHorizon; omega : cstrControlHorizon ≤ k + 4))
        fun j _ hjnot ↦ by
          have hjge : cstrControlHorizon ≤ j := by
            by_contra hlt; exact hjnot (Finset.mem_range.mpr (lt_of_not_ge hlt))
          simp [hdu j hjge]
    rw [hsum]
    simp [cstrControlHorizon, v, Finset.sum_range_succ]; ring

/-- CSTR coolant temperature and increment box constraints over `T` steps:
$285.15 \le T_{c,k} \le 312.15$ and $-3 \le T_{c,k} - T_{c,k-1} \le 3$. -/
def IsCSTRInputAdmissible (TcPrev : ℝ) (Tc : ℕ → ℝ) (T : ℕ) : Prop :=
  ∀ k < T,
    (285.15 : ℝ) ≤ Tc k ∧ Tc k ≤ (312.15 : ℝ) ∧
      (-3 : ℝ) ≤ Tc k - (if k = 0 then TcPrev else Tc (k - 1)) ∧
        Tc k - (if k = 0 then TcPrev else Tc (k - 1)) ≤ (3 : ℝ)

/-- CSTR closed-loop performance index
$J = \sum_{k=0}^N \left((C_A(k) - C_{A,k}^{\mathrm{ref}})^2 + 0.01 (T_{c,k} - T_{c,k-1})^2\right)$
(`\label{eq:cost_J}`). -/
noncomputable def cstrClosedLoopIndex (N : ℕ) (CA CAref : ℕ → ℝ) (TcPrev : ℝ) (Tc : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    ((CA k - CAref k) ^ 2 + (0.01 : ℝ) * (Tc k - if k = 0 then TcPrev else Tc (k - 1)) ^ 2)

/-- Nonnegativity of `cstrClosedLoopIndex`. -/
theorem cstrClosedLoopIndex_nonneg (N : ℕ) (CA CAref : ℕ → ℝ) (TcPrev : ℝ) (Tc : ℕ → ℝ) :
    0 ≤ cstrClosedLoopIndex N CA CAref TcPrev Tc :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Non-trivial feasible CSTR coolant trajectory starting from $u_{-1} = 298.15$ over $T = 20$. -/
theorem exists_nontrivial_cstrInputAdmissible :
    ∃ Tc : ℕ → ℝ, Tc 0 ≠ 298.15 ∧ IsCSTRInputAdmissible 298.15 Tc cstrHorizon := by
  refine ⟨fun k ↦ if k = 0 then 299.15 else if k = 1 then 300.15 else 301.15, by norm_num, ?_⟩
  intro k _; rcases k with _ | _ | _ | k <;> norm_num

/-- **Concrete non-degenerate LTI witness** ($T = 2$, $n_x = 2$, $n_u = 1$) with unstable upper
triangular dynamics $A_0 = \begin{bmatrix} 2 & 1 \\ 0 & 1 \end{bmatrix}$ and $B_0 = \begin{bmatrix}
0 \\ 1 \end{bmatrix}$, certifying `C * condenseF = 0`, `C *ᵥ condensef = e` (`e ≠ 0`), `rank C = 4`,
`rank condenseF = 2`, move-blocking injectivity, and Riccati completion of squares. -/
theorem ltiBenchmarkWitness :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if j = 1 then 1 else 0
    let B₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let x₀ : Fin 2 → ℝ := ![1, -1]
    let C := mpcEqualityMatrix (T := 2) (fun _ ↦ A₀) (fun _ ↦ B₀)
    let F := condenseF (T := 2) (fun _ ↦ A₀) (fun _ ↦ B₀)
    let f := condensef (T := 2) (nu := 1) (fun _ ↦ A₀) x₀
    let e := mpcEqualityRhs (T := 2) (fun _ ↦ A₀) x₀
    C * F = 0 ∧ C *ᵥ f = e ∧ e ≠ 0 ∧ C.rank = 4 ∧ F.rank = 2 ∧
      Function.Injective (moveBlockingMatrix (nu := 1) 2 (controlHorizonSteps 2)).mulVec ∧
      ∀ u : ℕ → Fin 1 → ℝ,
        Matrix.lqrFiniteCost A₀ B₀ 1 1 1 2 x₀ u =
          x₀ ⬝ᵥ (Matrix.riccatiIter A₀ B₀ 1 1 1 2 *ᵥ x₀) +
            ∑ k ∈ Finset.range 2,
              (u k + Matrix.lqrGain A₀ B₀ 1 (Matrix.riccatiIter A₀ B₀ 1 1 1 (2 - 1 - k)) *ᵥ
                  Matrix.controlTrajectory A₀ B₀ x₀ u k) ⬝ᵥ
                (Matrix.lqrControlHessian B₀ 1 (Matrix.riccatiIter A₀ B₀ 1 1 1 (2 - 1 - k)) *ᵥ
                  (u k + Matrix.lqrGain A₀ B₀ 1 (Matrix.riccatiIter A₀ B₀ 1 1 1 (2 - 1 - k)) *ᵥ
                    Matrix.controlTrajectory A₀ B₀ x₀ u k)) := by
  refine ⟨mpcEqualityMatrix_mul_condenseF _ _, mpcEqualityMatrix_mulVec_condensef _ _ _, ?_,
    by simpa using rank_mpcEqualityMatrix (T := 2) (nx := 2) (nu := 1) _ _,
    by simpa using rank_condenseF (T := 2) (nx := 2) (nu := 1) _ _,
    moveBlockingMatrix_mulVec_injective (strictMono_controlHorizonSteps 2) (fun i ↦ i.2),
    fun u ↦ Matrix.lqrFiniteCost_eq_completion_of_squares _ _ Matrix.PosDef.one.posSemidef
      Matrix.PosDef.one Matrix.PosDef.one.posSemidef 2 _ u⟩
  intro he
  have h0 := congrFun he (0, 0)
  simp [mpcEqualityRhs_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  norm_num at h0

end CSTRBenchmarkAndWitness

end Papers.arxiv_2012_10423
