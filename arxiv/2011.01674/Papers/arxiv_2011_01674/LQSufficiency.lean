module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aathira Prasad, Puduru Viswanadha Reddy,
   "Open-loop potential difference games with inequality constraints", arXiv:2011.01674,
   https://arxiv.org/abs/2011.01674. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2011_01674.Defs
public import Papers.arxiv_2011_01674.LQGame

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Section 4.1: Value-Function Riccati Equations, Convexity, and Sufficiency of LCP Solutions

This module formalizes Section 4.1 (eqs. (45)–(52), Lemmas 4.6–4.7, and Theorem 4.8) of Prasad and
Reddy (`arXiv:2011.01674`), together with a concrete joint non-vacuity witness:

1. Symmetric value-function Riccati difference equations (`SymmetricRiccatiData`, `eSeq`, `wSeq`,
   `valFun`, eq. (46)) and completion-of-the-square reformulation
   (`value_function_completion_of_square`, eq. (47)).
2. Lemma 4.6 (`lemma_4_6_nc_to_sc`): TPBVP solutions vanish the completed-square residual and solve
   the backward recursion (46b).
3. Lemma 4.7 (`hessianMat`, `lq_obj_eq_quadratic_hessian`, `lemma_4_7_strictConvex_of_posDef`):
   static Hessian decomposition and strict convexity under positive definiteness of `hessianMat`.
4. Theorem 4.8 (`theorem_4_8_ocp_optimal`, `theorem_4_8_lcp_olne`) and a concrete non-degenerate
   2-player joint non-vacuity witness (`theorem_4_8_nonvacuity_witness`).
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2011_01674

/-! ### 1. Value-Function Riccati Equations (eq. (46)) and Completion of the Square (eq. (47)) -/

section ValueFunctionRiccati

variable {N K n r : ℕ} {m s : Fin N → ℕ}

/-- Solution data for the symmetric value-function backward Riccati difference equations
(eq. (46a), `eq:LQDGSC`). -/
structure SymmetricRiccatiData (G : LQGameData N K n r m s) (O : LQOCPData K n m s) where
  /-- Symmetric value-function quadratic matrices `E_k ∈ ℝ^{n × n}` for `k ≤ K`. -/
  E : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ
  /-- Control-weight Schur matrices `T_k = R_k + B_kᵀ E_{k+1} B_k ∈ ℝ^{m × m}` for `k < K`. -/
  T : Fin K → Matrix (JointIdx m) (JointIdx m) ℝ
  /-- Defining identity `T_k = R_k + B_kᵀ E_{k+1} B_k`. -/
  T_eq : ∀ k : Fin K, T k = O.R k + (G.B k)ᵀ * E k.succ * G.B k
  /-- Invertibility of `T_k` for each `k < K`. -/
  T_inv : ∀ k : Fin K, IsUnit (T k).det
  /-- Terminal condition `E_K = Q_K`. -/
  E_last : E (Fin.last K) = O.Q (Fin.last K)
  /-- Backward Riccati recursion (eq. (46a)). -/
  E_step : ∀ k : Fin K,
    E k.castSucc = (G.A k)ᵀ * E k.succ * G.A k + O.Q k.castSucc -
      (G.A k)ᵀ * E k.succ * G.B k * (T k)⁻¹ * (G.B k)ᵀ * E k.succ * G.A k

variable {G : LQGameData N K n r m s} {O : LQOCPData K n m s}

/-- Every Riccati matrix `E_k` is symmetric. -/
theorem E_isSymm (S : SymmetricRiccatiData G O) (k : Fin (K + 1)) : (S.E k).IsSymm := by
  have hind : ∀ (d : ℕ) (j : Fin (K + 1)), K - j.1 = d → (S.E j).IsSymm := by
    intro d; induction d with
    | zero =>
      intro j hj; rw [show j = Fin.last K by ext; simp; omega, S.E_last]; exact O.Q_symm _
    | succ d ih =>
      intro j hj
      let jf : Fin K := ⟨j.1, by omega⟩
      have hEs : (S.E jf.succ).IsSymm := ih jf.succ (by simp [jf]; omega)
      have hTs : (S.T jf).IsSymm := by
        rw [Matrix.IsSymm, S.T_eq jf, Matrix.transpose_add, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_transpose, (O.R_symm jf).eq, hEs.eq,
          Matrix.mul_assoc]
      have hTinv : ((S.T jf)⁻¹).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hTs.eq]
      rw [show j = jf.castSucc by ext; rfl, S.E_step jf, Matrix.IsSymm, Matrix.transpose_sub,
        Matrix.transpose_add]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hEs.eq, (O.Q_symm _).eq,
        hTinv.eq, Matrix.mul_assoc]
  exact hind (K - k.1) k rfl

/-- Every Schur matrix `T_k = R_k + B_kᵀ E_{k+1} B_k` is symmetric. -/
theorem T_isSymm (S : SymmetricRiccatiData G O) (k : Fin K) : (S.T k).IsSymm := by
  rw [Matrix.IsSymm, S.T_eq k, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (O.R_symm k).eq, (E_isSymm S k.succ).eq, Matrix.mul_assoc]

private theorem T_inv_isSymm (S : SymmetricRiccatiData G O) (k : Fin K) : ((S.T k)⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (T_isSymm S k).eq]

private noncomputable def eSeqAux (S : SymmetricRiccatiData G O) (vStar : VProfile K s)
    (muStar : Fin (K + 1) → ConCod r) : (d : ℕ) → d ≤ K → StateVec n
  | 0, _ => stageRHS G O vStar muStar (Fin.last K)
  | d + 1, hd =>
    let k : Fin K := ⟨K - (d + 1), by omega⟩
    let eNext := eSeqAux S vStar muStar d (by omega)
    matVec (G.A k)ᵀ eNext -
      matVec ((G.A k)ᵀ * S.E k.succ * G.B k * (S.T k)⁻¹ * (G.B k)ᵀ) eNext +
      stageRHS G O vStar muStar k.castSucc

/-- Backward linear value-function vector sequence `{e_k, k = 0, ..., K}` (eq. (46b)). -/
noncomputable def eSeq (S : SymmetricRiccatiData G O) (vStar : VProfile K s)
    (muStar : Fin (K + 1) → ConCod r) (k : Fin (K + 1)) : StateVec n :=
  eSeqAux S vStar muStar (K - k.1) (Nat.sub_le K k.1)

/-- Terminal value `e_K = p_K + L_K v_K^* - M_Kᵀ μ_K^*`. -/
@[simp] theorem eSeq_last (S : SymmetricRiccatiData G O) (vStar : VProfile K s)
    (muStar : Fin (K + 1) → ConCod r) :
    eSeq S vStar muStar (Fin.last K) = stageRHS G O vStar muStar (Fin.last K) := by
  simp [eSeq, eSeqAux]

/-- Backward recursion step for `eSeq` (eq. (46b)). -/
@[simp] theorem eSeq_castSucc (S : SymmetricRiccatiData G O) (vStar : VProfile K s)
    (muStar : Fin (K + 1) → ConCod r) (k : Fin K) :
    eSeq S vStar muStar k.castSucc =
      matVec (G.A k)ᵀ (eSeq S vStar muStar k.succ) -
        matVec ((G.A k)ᵀ * S.E k.succ * G.B k * (S.T k)⁻¹ * (G.B k)ᵀ)
          (eSeq S vStar muStar k.succ) +
        stageRHS G O vStar muStar k.castSucc := by
  have hcongr : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (h₁ : d₁ ≤ K) (h₂ : d₂ ≤ K),
      eSeqAux S vStar muStar d₁ h₁ = eSeqAux S vStar muStar d₂ h₂ := fun h _ _ ↦ by subst h; rfl
  have hle : (K - k.succ.1) + 1 ≤ K := by have := k.isLt; simp; omega
  rw [eSeq, hcongr (by have := k.isLt; simp; omega : K - k.castSucc.1 = (K - k.succ.1) + 1) _ hle]
  simp only [eSeqAux]
  have hk : (⟨K - (K - k.succ.1 + 1), by have := k.isLt; simp; omega⟩ : Fin K) = k := by
    ext; have := k.isLt; simp; omega
  rw [hk]; rfl

private noncomputable def wSeqAux (S : SymmetricRiccatiData G O) (vStar : VProfile K s)
    (muStar : Fin (K + 1) → ConCod r) : (d : ℕ) → d ≤ K → ℝ
  | 0, _ => 0
  | d + 1, hd =>
    let k : Fin K := ⟨K - (d + 1), by omega⟩
    let eNext := eSeq S vStar muStar k.succ
    wSeqAux S vStar muStar d (by omega) -
      (1 / 2 : ℝ) * ⟪eNext, matVec (G.B k * (S.T k)⁻¹ * (G.B k)ᵀ) eNext⟫_ℝ

/-- Backward scalar value-function offset sequence `{w_k, k = 0, ..., K}` (eq. (46c) with the
exact `1/2` factor required by eq. (47)). -/
noncomputable def wSeq (S : SymmetricRiccatiData G O) (vStar : VProfile K s)
    (muStar : Fin (K + 1) → ConCod r) (k : Fin (K + 1)) : ℝ :=
  wSeqAux S vStar muStar (K - k.1) (Nat.sub_le K k.1)

/-- Terminal value `w_K = 0`. -/
@[simp] theorem wSeq_last (S : SymmetricRiccatiData G O) (vStar : VProfile K s)
    (muStar : Fin (K + 1) → ConCod r) : wSeq S vStar muStar (Fin.last K) = 0 := by
  simp [wSeq, wSeqAux]

/-- Backward recursion step for `wSeq` (eq. (46c)). -/
@[simp] theorem wSeq_castSucc (S : SymmetricRiccatiData G O) (vStar : VProfile K s)
    (muStar : Fin (K + 1) → ConCod r) (k : Fin K) :
    wSeq S vStar muStar k.castSucc =
      wSeq S vStar muStar k.succ -
        (1 / 2 : ℝ) * ⟪eSeq S vStar muStar k.succ,
          matVec (G.B k * (S.T k)⁻¹ * (G.B k)ᵀ) (eSeq S vStar muStar k.succ)⟫_ℝ := by
  have hcongr : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (h₁ : d₁ ≤ K) (h₂ : d₂ ≤ K),
      wSeqAux S vStar muStar d₁ h₁ = wSeqAux S vStar muStar d₂ h₂ := fun h _ _ ↦ by subst h; rfl
  have hle : (K - k.succ.1) + 1 ≤ K := by have := k.isLt; simp; omega
  rw [wSeq, hcongr (by have := k.isLt; simp; omega : K - k.castSucc.1 = (K - k.succ.1) + 1) _ hle]
  simp only [wSeqAux]
  have hk : (⟨K - (K - k.succ.1 + 1), by have := k.isLt; simp; omega⟩ : Fin K) = k := by
    ext; have := k.isLt; simp; omega
  rw [hk]; rfl

/-- Quadratic value function `W_k(x) = (1/2) xᵀ E_k x + e_kᵀ x + w_k` (Section 4.1). -/
noncomputable def valFun (S : SymmetricRiccatiData G O) (vStar : VProfile K s)
    (muStar : Fin (K + 1) → ConCod r) (k : Fin (K + 1)) (x : StateVec n) : ℝ :=
  (1 / 2 : ℝ) * quadForm (S.E k) x + ⟪eSeq S vStar muStar k, x⟫_ℝ + wSeq S vStar muStar k

/-- Definitional equality for `valFun`. -/
theorem valFun_def (S : SymmetricRiccatiData G O) (vStar : VProfile K s)
    (muStar : Fin (K + 1) → ConCod r) (k : Fin (K + 1)) (x : StateVec n) :
    valFun S vStar muStar k x =
      (1 / 2 : ℝ) * quadForm (S.E k) x + ⟪eSeq S vStar muStar k, x⟫_ℝ +
        wSeq S vStar muStar k := by rfl

/-- Evaluation formula for `valFun`. -/
@[simp] theorem valFun_apply (S : SymmetricRiccatiData G O) (vStar : VProfile K s)
    (muStar : Fin (K + 1) → ConCod r) (k : Fin (K + 1)) (x : StateVec n) :
    valFun S vStar muStar k x =
      (1 / 2 : ℝ) * quadForm (S.E k) x + ⟪eSeq S vStar muStar k, x⟫_ℝ +
        wSeq S vStar muStar k := by rfl

private theorem quadForm_add {α : Type*} [Fintype α] {A : Matrix α α ℝ} (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ α) :
    quadForm A (x + y) = quadForm A x + 2 * ⟪x, matVec A y⟫_ℝ + quadForm A y := by
  simp only [quadForm_def, matVec_add, inner_add_left, inner_add_right]
  linarith [show ⟪y, matVec A x⟫_ℝ = ⟪x, matVec A y⟫_ℝ by
    rw [inner_matVec_eq_transpose, hA.eq, real_inner_comm]]

private theorem quadForm_sub {α : Type*} [Fintype α] {A : Matrix α α ℝ} (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ α) :
    quadForm A (x - y) = quadForm A x - 2 * ⟪x, matVec A y⟫_ℝ + quadForm A y := by
  simp only [sub_eq_add_neg, quadForm_add hA x (-y), matVec_neg, inner_neg_right, quadForm_def,
    inner_neg_left, neg_neg]; ring

private theorem quadForm_matVec {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (x : EuclideanSpace ℝ β) :
    quadForm A (matVec B x) = quadForm (Bᵀ * A * B) x := by
  rw [quadForm_def, quadForm_def, real_inner_comm, inner_matVec_eq_transpose, real_inner_comm,
    ← matVec_mul, ← matVec_mul, Matrix.mul_assoc]

private theorem sum_fin_telescope {K : ℕ} (f : Fin (K + 1) → ℝ) :
    ∑ k : Fin K, (f k.succ - f k.castSucc) = f (Fin.last K) - f 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [show ∀ k : Fin K, k.castSucc.succ = k.succ.castSucc from fun _ ↦ Fin.ext rfl]
    rw [ih (fun j : Fin (K + 1) ↦ f j.castSucc),
      show (Fin.last K).succ = Fin.last (K + 1) from Fin.ext rfl,
      show (0 : Fin (K + 1)).castSucc = (0 : Fin (K + 2)) from rfl]; ring

private theorem valFun_step_identity (S : SymmetricRiccatiData G O) (vStar : VProfile K s)
    (muStar : Fin (K + 1) → ConCod r) (k : Fin K) (x : StateVec n) (u : JointVec m) :
    valFun S vStar muStar k.castSucc x +
        (1 / 2 : ℝ) * quadForm (S.T k)
          (u + matVec ((S.T k)⁻¹ * (G.B k)ᵀ)
            (matVec (S.E k.succ * G.A k) x + eSeq S vStar muStar k.succ)) =
      valFun S vStar muStar k.succ (matVec (G.A k) x + matVec (G.B k) u) +
        (1 / 2 : ℝ) * quadForm (O.Q k.castSucc) x +
        ⟪stageRHS G O vStar muStar k.castSucc, x⟫_ℝ + (1 / 2 : ℝ) * quadForm (O.R k) u := by
  set E' := S.E k.succ; set e' := eSeq S vStar muStar k.succ
  set b := matVec (G.B k)ᵀ (matVec (E' * G.A k) x + e')
  have hE' : E'.IsSymm := E_isSymm S k.succ
  have hsq : quadForm (S.T k) (u + matVec ((S.T k)⁻¹ * (G.B k)ᵀ) (matVec (E' * G.A k) x + e')) =
      quadForm (S.T k) u + 2 * ⟪u, b⟫_ℝ + quadForm (S.T k)⁻¹ b := by
    rw [matVec_mul, quadForm_add (T_isSymm S k)]
    have h1 : matVec (S.T k) (matVec (S.T k)⁻¹ b) = b := by
      rw [← matVec_mul, Matrix.mul_nonsing_inv (S.T k) (S.T_inv k), matVec_one]
    rw [quadForm_def (S.T k) (matVec (S.T k)⁻¹ b), h1, quadForm_def (S.T k)⁻¹,
      real_inner_comm (matVec (S.T k)⁻¹ b) b]
  have hb_exp : quadForm (S.T k)⁻¹ b =
      quadForm ((G.A k)ᵀ * E' * G.B k * (S.T k)⁻¹ * (G.B k)ᵀ * E' * G.A k) x +
      2 * ⟪matVec ((G.A k)ᵀ * E' * G.B k * (S.T k)⁻¹ * (G.B k)ᵀ) e', x⟫_ℝ +
      ⟪e', matVec (G.B k * (S.T k)⁻¹ * (G.B k)ᵀ) e'⟫_ℝ := by
    dsimp only [b]; rw [matVec_add, quadForm_add (T_inv_isSymm S k)]
    have h1 : quadForm (S.T k)⁻¹ (matVec (G.B k)ᵀ (matVec (E' * G.A k) x)) =
        quadForm ((G.A k)ᵀ * E' * G.B k * (S.T k)⁻¹ * (G.B k)ᵀ * E' * G.A k) x := by
      rw [← matVec_mul, quadForm_matVec]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hE'.eq, Matrix.mul_assoc]
    have h2 : ⟪matVec (G.B k)ᵀ (matVec (E' * G.A k) x),
          matVec (S.T k)⁻¹ (matVec (G.B k)ᵀ e')⟫_ℝ =
        ⟪matVec ((G.A k)ᵀ * E' * G.B k * (S.T k)⁻¹ * (G.B k)ᵀ) e', x⟫_ℝ := by
      rw [real_inner_comm, ← matVec_mul, ← matVec_mul, inner_matVec_eq_transpose, ← matVec_mul]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hE'.eq, Matrix.mul_assoc]
    rw [h1, h2, quadForm_matVec, Matrix.transpose_transpose, ← quadForm_def]
  have hnext : quadForm E' (matVec (G.A k) x + matVec (G.B k) u) =
      quadForm ((G.A k)ᵀ * E' * G.A k) x +
      2 * ⟪u, matVec (G.B k)ᵀ (matVec (E' * G.A k) x)⟫_ℝ +
      quadForm ((G.B k)ᵀ * E' * G.B k) u := by
    rw [quadForm_add hE', quadForm_matVec, quadForm_matVec,
      show ⟪matVec (G.A k) x, matVec E' (matVec (G.B k) u)⟫_ℝ =
        ⟪u, matVec (G.B k)ᵀ (matVec (E' * G.A k) x)⟫_ℝ by
        rw [← matVec_mul, inner_matVec_eq_transpose, real_inner_comm, Matrix.transpose_mul,
          hE'.eq, matVec_mul, matVec_mul]]
  have hTu : quadForm (S.T k) u = quadForm (O.R k) u + quadForm ((G.B k)ᵀ * E' * G.B k) u := by
    simp only [quadForm_def, S.T_eq k, add_matVec, inner_add_right, E']
  have hEx : quadForm (S.E k.castSucc) x =
      quadForm ((G.A k)ᵀ * E' * G.A k) x + quadForm (O.Q k.castSucc) x -
      quadForm ((G.A k)ᵀ * E' * G.B k * (S.T k)⁻¹ * (G.B k)ᵀ * E' * G.A k) x := by
    simp only [quadForm_def, S.E_step k, sub_matVec, add_matVec, inner_sub_right, inner_add_right,
      E']
  have he_next : ⟪e', matVec (G.A k) x + matVec (G.B k) u⟫_ℝ =
      ⟪matVec (G.A k)ᵀ e', x⟫_ℝ + ⟪u, matVec (G.B k)ᵀ e'⟫_ℝ := by
    rw [inner_add_right, inner_matVec_eq_transpose, inner_matVec_eq_transpose,
      real_inner_comm (matVec (G.B k)ᵀ e') u]
  have hub : ⟪u, b⟫_ℝ =
      ⟪u, matVec (G.B k)ᵀ (matVec (E' * G.A k) x)⟫_ℝ + ⟪u, matVec (G.B k)ᵀ e'⟫_ℝ := by
    dsimp only [b]; rw [matVec_add, inner_add_right]
  simp only [valFun_apply, eSeq_castSucc, wSeq_castSucc, inner_add_left, inner_sub_left]
  rw [hsq, hb_exp, hnext, hTu, hEx, he_next, hub]; ring

/-- **Completion-of-the-Square Objective Identity (eq. (47), `eq:static`)**: for any `(u, v)` and
any reference `(vStar, muStar)`, the LQ potential objective equals `W_0(x_0)` plus the sum of
completed `T_k`-squares plus the `v`-and-multiplier sum. -/
theorem value_function_completion_of_square (S : SymmetricRiccatiData G O)
    (vStar : VProfile K s) (muStar : Fin (K + 1) → ConCod r)
    (u : UProfile K m) (v : VProfile K s) :
    let x := G.toNZDG.stateTraj u
    G.toNZDG.potentialObj O.toPotentialCosts u v =
      valFun S vStar muStar 0 G.x0 +
      ∑ k : Fin K, (1 / 2 : ℝ) * quadForm (S.T k)
        (u k + matVec ((S.T k)⁻¹ * (G.B k)ᵀ)
          (matVec (S.E k.succ * G.A k) (x k.castSucc) + eSeq S vStar muStar k.succ)) +
      ∑ k : Fin (K + 1),
        ((1 / 2 : ℝ) * quadForm (O.D k) (v k) + ⟪O.d k, v k⟫_ℝ +
          ⟪x k, matVec (O.L k) (v k - vStar k)⟫_ℝ + ⟪muStar k, matVec (G.M k) (x k)⟫_ℝ) := by
  dsimp only; set x := G.toNZDG.stateTraj u
  have htel := sum_fin_telescope (fun k : Fin (K + 1) ↦ valFun S vStar muStar k (x k))
  simp only [x, NZDG.stateTraj_zero, LQGameData.toNZDG_x0] at htel
  have hstep : ∀ k : Fin K,
      (1 / 2 : ℝ) * quadForm (S.T k)
        (u k + matVec ((S.T k)⁻¹ * (G.B k)ᵀ)
          (matVec (S.E k.succ * G.A k) (x k.castSucc) + eSeq S vStar muStar k.succ)) =
      (valFun S vStar muStar k.succ (x k.succ) - valFun S vStar muStar k.castSucc (x k.castSucc)) +
      ((1 / 2 : ℝ) * quadForm (O.Q k.castSucc) (x k.castSucc) +
        ⟪stageRHS G O vStar muStar k.castSucc, x k.castSucc⟫_ℝ +
        (1 / 2 : ℝ) * quadForm (O.R k) (u k)) := fun k ↦ by
    have h := valFun_step_identity S vStar muStar k (x k.castSucc) (u k)
    rw [show matVec (G.A k) (x k.castSucc) + matVec (G.B k) (u k) = x k.succ by simp [x]] at h
    linarith
  have hsum_sq :
      valFun S vStar muStar 0 G.x0 +
        ∑ k : Fin K, (1 / 2 : ℝ) * quadForm (S.T k)
          (u k + matVec ((S.T k)⁻¹ * (G.B k)ᵀ)
            (matVec (S.E k.succ * G.A k) (x k.castSucc) + eSeq S vStar muStar k.succ)) =
      valFun S vStar muStar (Fin.last K) (x (Fin.last K)) +
        ∑ k : Fin K, ((1 / 2 : ℝ) * quadForm (O.Q k.castSucc) (x k.castSucc) +
          ⟪stageRHS G O vStar muStar k.castSucc, x k.castSucc⟫_ℝ +
          (1 / 2 : ℝ) * quadForm (O.R k) (u k)) := by
    simp_rw [hstep, Finset.sum_add_distrib]; linarith [htel]
  have hlast : valFun S vStar muStar (Fin.last K) (x (Fin.last K)) =
      (1 / 2 : ℝ) * quadForm (O.Q (Fin.last K)) (x (Fin.last K)) +
        ⟪stageRHS G O vStar muStar (Fin.last K), x (Fin.last K)⟫_ℝ := by
    simp [valFun_apply, S.E_last]
  have hlin : ∀ k : Fin (K + 1),
      ⟪stageRHS G O vStar muStar k, x k⟫_ℝ +
        ⟪x k, matVec (O.L k) (v k - vStar k)⟫_ℝ + ⟪muStar k, matVec (G.M k) (x k)⟫_ℝ =
      ⟪O.p k, x k⟫_ℝ + ⟪x k, matVec (O.L k) (v k)⟫_ℝ := fun k ↦ by
    simp only [stageRHS_def, inner_sub_left, inner_add_left, matVec_sub, inner_sub_right,
      inner_matVec_eq_transpose, real_inner_comm (matVec (O.L k) (vStar k)) (x k)]; ring
  rw [hsum_sq, hlast, Fin.sum_univ_castSucc]
  simp only [NZDG.potentialObj_apply, LQOCPData.toPotentialCosts_P, LQOCPData.toPotentialCosts_PK,
    x]
  have hcombine :
      (∑ k : Fin K, ((1 / 2 : ℝ) * quadForm (O.Q k.castSucc) (x k.castSucc) +
          ⟪stageRHS G O vStar muStar k.castSucc, x k.castSucc⟫_ℝ +
          (1 / 2 : ℝ) * quadForm (O.R k) (u k))) +
        (∑ k : Fin K, ((1 / 2 : ℝ) * quadForm (O.D k.castSucc) (v k.castSucc) +
          ⟪O.d k.castSucc, v k.castSucc⟫_ℝ +
          ⟪x k.castSucc, matVec (O.L k.castSucc) (v k.castSucc - vStar k.castSucc)⟫_ℝ +
          ⟪muStar k.castSucc, matVec (G.M k.castSucc) (x k.castSucc)⟫_ℝ)) =
      ∑ k : Fin K, ((1 / 2 : ℝ) * quadForm (O.Q k.castSucc) (x k.castSucc) +
        ⟪O.p k.castSucc, x k.castSucc⟫_ℝ + (1 / 2 : ℝ) * quadForm (O.R k) (u k) +
        (1 / 2 : ℝ) * quadForm (O.D k.castSucc) (v k.castSucc) + ⟪O.d k.castSucc, v k.castSucc⟫_ℝ +
        ⟪x k.castSucc, matVec (O.L k.castSucc) (v k.castSucc)⟫_ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by linarith [hlin k.castSucc]
  linarith [hcombine, hlin (Fin.last K)]

/-! ### 2. Lemma 4.6 (`lem:NCtoSC`, `OLPDG.tex:884-921`) -/

/-- **Lemma 4.6** (`lem:NCtoSC`): if `(xBar, uBar, lamBar)` solves the LQ two-point boundary
value problem (eq. (35a)–(35d)) for `(vStar, muStar)` and `S` solves the symmetric Riccati
equation (46a), then `eBar k := lamBar k - E_k xBar_k` satisfies both the completed-square
vanishing condition `uBar_k + T_k⁻¹ B_kᵀ (E_{k+1} A_k xBar_k + eBar_{k+1}) = 0` and the backward
recursion `eBar = eSeq S vStar muStar` (eq. (46b)). -/
theorem lemma_4_6_nc_to_sc (S : SymmetricRiccatiData G O)
    {xBar : Fin (K + 1) → StateVec n} {uBar : UProfile K m} {vStar : VProfile K s}
    {lamBar : Fin (K + 1) → StateVec n} {muStar : Fin (K + 1) → ConCod r}
    (htpbvp : SatisfiesLQTPBVP G O xBar uBar vStar lamBar muStar) :
    let eBar : Fin (K + 1) → StateVec n := fun k ↦ lamBar k - matVec (S.E k) (xBar k)
    (∀ k : Fin K,
      uBar k + matVec ((S.T k)⁻¹ * (G.B k)ᵀ)
        (matVec (S.E k.succ * G.A k) (xBar k.castSucc) + eBar k.succ) = 0) ∧
    (∀ k : Fin (K + 1), eBar k = eSeq S vStar muStar k) := by
  dsimp only; set eBar : Fin (K + 1) → StateVec n := fun k ↦ lamBar k - matVec (S.E k) (xBar k)
  rw [satisfiesLQTPBVP_def] at htpbvp
  rcases htpbvp with ⟨hu_eq, ⟨-, hx_step⟩, hlam_step, hlam_last⟩
  have hres : ∀ k : Fin K,
      uBar k + matVec ((S.T k)⁻¹ * (G.B k)ᵀ)
        (matVec (S.E k.succ * G.A k) (xBar k.castSucc) + eBar k.succ) = 0 := fun k ↦ by
    have hmulT : matVec (S.T k) (uBar k + matVec ((S.T k)⁻¹ * (G.B k)ᵀ)
        (matVec (S.E k.succ * G.A k) (xBar k.castSucc) + eBar k.succ)) = 0 := by
      have hTTinv : S.T k * ((S.T k)⁻¹ * (G.B k)ᵀ) = (G.B k)ᵀ := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv (S.T k) (S.T_inv k), Matrix.one_mul]
      rw [matVec_add, ← matVec_mul, hTTinv, S.T_eq k, add_matVec,
        show matVec (S.E k.succ * G.A k) (xBar k.castSucc) + eBar k.succ =
          lamBar k.succ - matVec (S.E k.succ * G.B k) (uBar k) by
          simp only [eBar, hx_step k, matVec_add, matVec_mul]; abel,
        matVec_sub, ← matVec_mul, ← Matrix.mul_assoc]
      calc matVec (O.R k) (uBar k) + matVec ((G.B k)ᵀ * S.E k.succ * G.B k) (uBar k) +
            (matVec (G.B k)ᵀ (lamBar k.succ) - matVec ((G.B k)ᵀ * S.E k.succ * G.B k) (uBar k))
          = matVec (O.R k) (uBar k) + matVec (G.B k)ᵀ (lamBar k.succ) := by abel
        _ = 0 := hu_eq k
    simpa only [← matVec_mul, Matrix.nonsing_inv_mul (S.T k) (S.T_inv k), matVec_one,
      matVec_zero] using congrArg (matVec (S.T k)⁻¹) hmulT
  have he_eq : ∀ (d : ℕ) (j : Fin (K + 1)), K - j.1 = d → eBar j = eSeq S vStar muStar j := by
    intro d; induction d with
    | zero =>
      intro j hj; rw [show j = Fin.last K by ext; simp; omega, eSeq_last]
      simp only [eBar, hlam_last, S.E_last, stageRHS_def]; abel
    | succ d ih =>
      intro j hj; let kf : Fin K := ⟨j.1, by omega⟩
      rw [show j = kf.castSucc by ext; rfl, eSeq_castSucc, ← ih kf.succ (by simp [kf]; omega)]
      have hAu : matVec ((G.A kf)ᵀ * S.E kf.succ * G.B kf)
          (matVec ((S.T kf)⁻¹ * (G.B kf)ᵀ)
            (matVec (S.E kf.succ * G.A kf) (xBar kf.castSucc) + eBar kf.succ)) =
          -(matVec ((G.A kf)ᵀ * S.E kf.succ * G.B kf) (uBar kf)) := by
        rw [eq_neg_of_add_eq_zero_right (hres kf), matVec_neg]
      simp only [matVec_add, ← matVec_mul, Matrix.mul_assoc] at hAu
      have hxA : matVec ((G.A kf)ᵀ * S.E kf.succ) (xBar kf.succ) =
          matVec ((G.A kf)ᵀ * S.E kf.succ * G.A kf) (xBar kf.castSucc) +
            matVec ((G.A kf)ᵀ * S.E kf.succ * G.B kf) (uBar kf) := by
        simp only [hx_step kf, matVec_add, ← matVec_mul, Matrix.mul_assoc]
      have hEstep : matVec (S.E kf.castSucc) (xBar kf.castSucc) =
          matVec ((G.A kf)ᵀ * S.E kf.succ * G.A kf) (xBar kf.castSucc) +
            matVec (O.Q kf.castSucc) (xBar kf.castSucc) -
            matVec ((G.A kf)ᵀ * S.E kf.succ * G.B kf * (S.T kf)⁻¹ * (G.B kf)ᵀ *
              S.E kf.succ * G.A kf) (xBar kf.castSucc) := by
        simp only [S.E_step kf, sub_matVec, add_matVec]
      have hlam_eq' : lamBar kf.castSucc =
          matVec (O.Q kf.castSucc) (xBar kf.castSucc) + matVec (G.A kf)ᵀ (lamBar kf.succ) +
            stageRHS G O vStar muStar kf.castSucc := by
        simp only [hlam_step kf, stageRHS_def]; abel
      change lamBar kf.castSucc - matVec (S.E kf.castSucc) (xBar kf.castSucc) = _
      rw [hlam_eq', hEstep,
        show matVec (G.A kf)ᵀ (eBar kf.succ) =
          matVec (G.A kf)ᵀ (lamBar kf.succ) - matVec ((G.A kf)ᵀ * S.E kf.succ) (xBar kf.succ) by
          simp only [eBar, matVec_sub, ← matVec_mul], hxA,
        show matVec ((G.A kf)ᵀ * S.E kf.succ * G.B kf * (S.T kf)⁻¹ * (G.B kf)ᵀ) (eBar kf.succ) =
          -(matVec ((G.A kf)ᵀ * S.E kf.succ * G.B kf) (uBar kf)) -
            matVec ((G.A kf)ᵀ * S.E kf.succ * G.B kf * (S.T kf)⁻¹ * (G.B kf)ᵀ *
              S.E kf.succ * G.A kf) (xBar kf.castSucc) by
          simpa only [Matrix.mul_assoc] using eq_sub_of_add_eq' hAu]
      abel
  exact ⟨hres, fun k ↦ he_eq (K - k.1) k rfl⟩

end ValueFunctionRiccati

/-! ### 3. Open-Loop State Transition, Static Hessian, and Lemma 4.7 (`eq:convexity`) -/

section StaticHessian

variable {N K n r : ℕ} {m s : Fin N → ℕ}

private noncomputable def stateTransAAux (G : LQGameData N K n r m s) (j : Fin (K + 1)) :
    (d : ℕ) → j.1 + d ≤ K → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => 1
  | d + 1, hd => G.A ⟨j.1 + d, by omega⟩ * stateTransAAux G j d (by omega)

/-- Open-loop forward state transition matrix `A_{t-1} ⋯ A_j` for `j ≤ t`, `I` for `j = t`, and
`0` for `t < j`. -/
noncomputable def stateTransA (G : LQGameData N K n r m s) (j t : Fin (K + 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  if h : j ≤ t then stateTransAAux G j (t.1 - j.1) (by omega) else 0

/-- Diagonal value `stateTransA G j j = I`. -/
@[simp] theorem stateTransA_self (G : LQGameData N K n r m s) (j : Fin (K + 1)) :
    stateTransA G j j = 1 := by
  have hcongr : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (h₁ : j.1 + d₁ ≤ K) (h₂ : j.1 + d₂ ≤ K),
      stateTransAAux G j d₁ h₁ = stateTransAAux G j d₂ h₂ := fun h _ _ ↦ by subst h; rfl
  simp only [stateTransA, le_rfl, ↓reduceDIte]
  exact (hcongr (Nat.sub_self j.1) _ (by omega)).trans rfl

/-- `stateTransA G j t = 0` when `t < j`. -/
theorem stateTransA_of_lt (G : LQGameData N K n r m s) {j t : Fin (K + 1)} (h : t < j) :
    stateTransA G j t = 0 := by simp [stateTransA, not_le.mpr h]

/-- One-step forward transition `stateTransA G j (k + 1) = A_k * stateTransA G j k` for `j ≤ k`. -/
theorem stateTransA_succ (G : LQGameData N K n r m s) {j : Fin (K + 1)} {k : Fin K}
    (h : j ≤ k.castSucc) :
    stateTransA G j k.succ = G.A k * stateTransA G j k.castSucc := by
  have hcongr : ∀ {d₁ d₂ : ℕ} (he : d₁ = d₂) (h₁ : j.1 + d₁ ≤ K) (h₂ : j.1 + d₂ ≤ K),
      stateTransAAux G j d₁ h₁ = stateTransAAux G j d₂ h₂ := fun he _ _ ↦ by subst he; rfl
  have hval : j.1 ≤ k.1 := h
  simp only [stateTransA, le_trans h (Fin.castSucc_le_succ k), h, ↓reduceDIte]
  rw [hcongr (show k.succ.1 - j.1 = (k.castSucc.1 - j.1) + 1 by simp; omega) (by omega)
    (by simp; omega)]; simp only [stateTransAAux]
  rw [show (⟨j.1 + (k.castSucc.1 - j.1), by simp; omega⟩ : Fin K) = k by ext; simp; omega]

/-- Semigroup composition `stateTransA G k t * stateTransA G j k = stateTransA G j t` for
`j ≤ k ≤ t`. -/
theorem stateTransA_mul (G : LQGameData N K n r m s) {j k t : Fin (K + 1)}
    (hjk : j ≤ k) (hkt : k ≤ t) :
    stateTransA G k t * stateTransA G j k = stateTransA G j t := by
  have hind : ∀ (d : ℕ) (t : Fin (K + 1)), k ≤ t → t.1 - k.1 = d →
      stateTransA G k t * stateTransA G j k = stateTransA G j t := by
    intro d; induction d with
    | zero =>
      intro t hkt' hd
      rw [show t = k by ext; have : k.1 ≤ t.1 := hkt'; omega, stateTransA_self, Matrix.one_mul]
    | succ d ih =>
      intro t hkt' hd; have hkt_val : k.1 ≤ t.1 := hkt'; let tf : Fin K := ⟨t.1 - 1, by omega⟩
      have hktf : k ≤ tf.castSucc := by change k.1 ≤ tf.1; simp [tf]; omega
      rw [show t = tf.succ by ext; simp [tf]; omega, stateTransA_succ G hktf,
        stateTransA_succ G (le_trans hjk hktf), Matrix.mul_assoc,
        ih tf.castSucc hktf (by simp [tf]; omega)]
  exact hind (t.1 - k.1) t hkt rfl

/-- Homogeneous linear state response `x_t^hom(u) = ∑_{l < t} (A_{t-1} ⋯ A_{l+1}) B_l u_l`. -/
noncomputable def stateTrajHom (G : LQGameData N K n r m s) (u : UProfile K m)
    (t : Fin (K + 1)) : StateVec n :=
  ∑ l : Fin K, matVec (stateTransA G l.succ t * G.B l) (u l)

/-- Definitional equality for `stateTrajHom`. -/
theorem stateTrajHom_def (G : LQGameData N K n r m s) (u : UProfile K m) (t : Fin (K + 1)) :
    stateTrajHom G u t = ∑ l : Fin K, matVec (stateTransA G l.succ t * G.B l) (u l) := by rfl

private theorem stateTraj_eq_add_hom (G : LQGameData N K n r m s) (u : UProfile K m)
    (t : Fin (K + 1)) :
    G.toNZDG.stateTraj u t = matVec (stateTransA G 0 t) G.x0 + stateTrajHom G u t := by
  refine Fin.induction ?_ (fun k ih ↦ ?_) t
  · simp [stateTrajHom, fun l : Fin K ↦ stateTransA_of_lt G (Fin.succ_pos l)]
  · rw [NZDG.stateTraj_succ, LQGameData.toNZDG_f, ih, matVec_add, ← matVec_mul,
      ← stateTransA_succ G (Fin.zero_le k.castSucc), add_assoc]
    congr 1; rw [stateTrajHom_def, stateTrajHom_def, matVec_sum]
    symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), stateTransA_self, Matrix.one_mul,
      add_comm (matVec (G.B k) (u k))]
    symm; congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      stateTransA_of_lt G Fin.castSucc_lt_succ, Matrix.zero_mul, zero_matVec, matVec_zero, zero_add]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hne : l ≠ k := (Finset.mem_erase.mp hl).1
    rw [← matVec_mul, ← Matrix.mul_assoc]
    by_cases hle : l.succ ≤ k.castSucc
    · rw [stateTransA_succ G hle]
    · have hgt1 : k.castSucc < l.succ := not_le.mp hle
      have hgt2 : k.succ < l.succ := by
        have h1 : k.1 < l.1 + 1 := hgt1
        have h2 : l.1 ≠ k.1 := fun h ↦ hne (Fin.ext h)
        change k.1 + 1 < l.1 + 1; omega
      rw [stateTransA_of_lt G hgt1, stateTransA_of_lt G hgt2, Matrix.mul_zero, Matrix.zero_mul]

/-- Affine decomposition of `G.toNZDG.stateTraj u t` into homogeneous initial-state evolution and
linear control response. -/
theorem stateTraj_eq_sum_stateTransA (G : LQGameData N K n r m s) (u : UProfile K m)
    (t : Fin (K + 1)) :
    G.toNZDG.stateTraj u t =
      matVec (stateTransA G 0 t) G.x0 +
        ∑ l ∈ Finset.univ.filter (fun l : Fin K ↦ l.1 < t.1),
          matVec (stateTransA G l.succ t * G.B l) (u l) := by
  rw [stateTraj_eq_add_hom, stateTrajHom_def]; congr 1; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hl
  rw [stateTransA_of_lt G (show t < l.succ by change t.1 < l.1 + 1; omega),
    Matrix.zero_mul, zero_matVec]

private theorem stateTraj_sub_eq_hom (G : LQGameData N K n r m s) (u₁ u₂ : UProfile K m)
    (t : Fin (K + 1)) :
    G.toNZDG.stateTraj u₁ t - G.toNZDG.stateTraj u₂ t =
      stateTrajHom G (fun l ↦ u₁ l - u₂ l) t := by
  rw [stateTraj_eq_add_hom G u₁ t, stateTraj_eq_add_hom G u₂ t, add_sub_add_left_eq_sub,
    stateTrajHom_def, stateTrajHom_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ (matVec_sub _ _ _).symm

variable {G : LQGameData N K n r m s} {O : LQOCPData K n m s}

/-- Sensitivity matrix `Υ_k^τ = B_τᵀ E_{τ+1} A_τ ⋯ A_{k+1}` for `k < τ` and `0` otherwise
(Lemma 4.7, eq. (49)). -/
noncomputable def upsilonMat (S : SymmetricRiccatiData G O) (k τ : Fin K) :
    Matrix (JointIdx m) (Fin n) ℝ :=
  if k < τ then (G.B τ)ᵀ * S.E τ.succ * G.A τ * stateTransA G k.succ τ.castSucc else 0

/-- Definitional equality for `upsilonMat`. -/
theorem upsilonMat_def (S : SymmetricRiccatiData G O) (k τ : Fin K) :
    upsilonMat S k τ =
      if k < τ then (G.B τ)ᵀ * S.E τ.succ * G.A τ * stateTransA G k.succ τ.castSucc else 0 := by
  rfl

/-- `upsilonMat S k τ = 0` when `τ ≤ k`. -/
theorem upsilonMat_of_le (S : SymmetricRiccatiData G O) {k τ : Fin K} (h : τ ≤ k) :
    upsilonMat S k τ = 0 := by simp [upsilonMat, not_lt.mpr h]

/-- Evaluation of `upsilonMat S k τ` when `k < τ`. -/
theorem upsilonMat_of_lt (S : SymmetricRiccatiData G O) {k τ : Fin K} (h : k < τ) :
    upsilonMat S k τ = (G.B τ)ᵀ * S.E τ.succ * G.A τ * stateTransA G k.succ τ.castSucc := by
  simp [upsilonMat, h]

/-- Factorization `Υ_l^τ = Υ_k^τ A_k ⋯ A_{l+1}` for `l < k < τ`. -/
theorem upsilonMat_factor (S : SymmetricRiccatiData G O) {l k τ : Fin K}
    (hlk : l < k) (hkτ : k < τ) :
    upsilonMat S l τ = upsilonMat S k τ * (G.A k * stateTransA G l.succ k.castSucc) := by
  rw [upsilonMat_of_lt S (lt_trans hlk hkτ), upsilonMat_of_lt S hkτ]
  have h1 : l.succ ≤ k.castSucc := by change l.1 + 1 ≤ k.1; exact hlk
  have h2 : k.succ ≤ τ.castSucc := by change k.1 + 1 ≤ τ.1; exact hkτ
  rw [← stateTransA_succ G h1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    stateTransA_mul G (le_trans h1 (Fin.castSucc_le_succ k)) h2]
  simp only [Matrix.mul_assoc]

/-- Stacked static decision index `(Fin K × JointIdx m) ⊕ (Fin (K + 1) × JointIdx s)`. -/
public abbrev DecisionIdx (K : ℕ) {N : ℕ} (m s : Fin N → ℕ) :=
  (Fin K × JointIdx m) ⊕ (Fin (K + 1) × JointIdx s)

/-- Pack `(u, v)` into `EuclideanSpace ℝ (DecisionIdx K m s)`. -/
def packDecision (u : UProfile K m) (v : VProfile K s) :
    EuclideanSpace ℝ (DecisionIdx K m s) :=
  WithLp.toLp 2 (Sum.elim (fun p : Fin K × JointIdx m ↦ u p.1 p.2)
    (fun q : Fin (K + 1) × JointIdx s ↦ v q.1 q.2))

/-- Definitional equality for `packDecision`. -/
theorem packDecision_def (u : UProfile K m) (v : VProfile K s) :
    packDecision u v =
      WithLp.toLp 2 (Sum.elim (fun p : Fin K × JointIdx m ↦ u p.1 p.2)
        (fun q : Fin (K + 1) × JointIdx s ↦ v q.1 q.2)) := by rfl

/-- Evaluation of `packDecision` on `u`-coordinates. -/
@[simp] theorem packDecision_inl (u : UProfile K m) (v : VProfile K s)
    (k : Fin K) (p : JointIdx m) : packDecision u v (Sum.inl (k, p)) = u k p := by rfl

/-- Evaluation of `packDecision` on `v`-coordinates. -/
@[simp] theorem packDecision_inr (u : UProfile K m) (v : VProfile K s)
    (k : Fin (K + 1)) (q : JointIdx s) : packDecision u v (Sum.inr (k, q)) = v k q := by rfl

/-- Extract the `u`-profile from a packed decision vector. -/
def unpackU (z : EuclideanSpace ℝ (DecisionIdx K m s)) : UProfile K m :=
  fun k ↦ WithLp.toLp 2 (fun p ↦ z (Sum.inl (k, p)))

/-- Extract the `v`-profile from a packed decision vector. -/
def unpackV (z : EuclideanSpace ℝ (DecisionIdx K m s)) : VProfile K s :=
  fun k ↦ WithLp.toLp 2 (fun q ↦ z (Sum.inr (k, q)))

/-- Coordinate evaluation of `unpackU`. -/
@[simp] theorem unpackU_apply (z : EuclideanSpace ℝ (DecisionIdx K m s))
    (k : Fin K) (p : JointIdx m) : unpackU z k p = z (Sum.inl (k, p)) := by rfl

/-- Coordinate evaluation of `unpackV`. -/
@[simp] theorem unpackV_apply (z : EuclideanSpace ℝ (DecisionIdx K m s))
    (k : Fin (K + 1)) (q : JointIdx s) : unpackV z k q = z (Sum.inr (k, q)) := by rfl

/-- Roundtrip identity `packDecision (unpackU z) (unpackV z) = z`. -/
@[simp] theorem packDecision_unpack (z : EuclideanSpace ℝ (DecisionIdx K m s)) :
    packDecision (unpackU z) (unpackV z) = z := by ext idx; cases idx <;> rfl

/-- Roundtrip identity `unpackU (packDecision u v) = u`. -/
@[simp] theorem unpackU_packDecision (u : UProfile K m) (v : VProfile K s) :
    unpackU (packDecision u v) = u := by funext k; ext p; rfl

/-- Roundtrip identity `unpackV (packDecision u v) = v`. -/
@[simp] theorem unpackV_packDecision (u : UProfile K m) (v : VProfile K s) :
    unpackV (packDecision u v) = v := by funext k; ext q; rfl

private def packU (u : UProfile K m) : EuclideanSpace ℝ (Fin K × JointIdx m) :=
  WithLp.toLp 2 (fun p ↦ u p.1 p.2)

private def packV (v : VProfile K s) : EuclideanSpace ℝ (Fin (K + 1) × JointIdx s) :=
  WithLp.toLp 2 (fun q ↦ v q.1 q.2)

/-- Block-diagonal Hessian block `D = ⊕_{k=0}^K D_k` (Lemma 4.7, eq. (50)). -/
def hessianD (O : LQOCPData K n m s) :
    Matrix (Fin (K + 1) × JointIdx s) (Fin (K + 1) × JointIdx s) ℝ :=
  Matrix.of fun ⟨k₁, p₁⟩ ⟨k₂, p₂⟩ ↦ if k₁ = k₂ then O.D k₁ p₁ p₂ else 0

/-- Cross-term Hessian block `C` with `(l, k)` subblock `B_lᵀ (A_{k-1} ⋯ A_{l+1})ᵀ L_k` for
`l < k` and `0` otherwise (Lemma 4.7, eq. (50)). -/
noncomputable def hessianC (G : LQGameData N K n r m s) (O : LQOCPData K n m s) :
    Matrix (Fin K × JointIdx m) (Fin (K + 1) × JointIdx s) ℝ :=
  Matrix.of fun ⟨l, p⟩ ⟨k, q⟩ ↦
    if l.1 < k.1 then ((G.B l)ᵀ * (stateTransA G l.succ k)ᵀ * O.L k) p q else 0

private noncomputable def hessianYLowerBlock (S : SymmetricRiccatiData G O) (k l : Fin K) :
    Matrix (JointIdx m) (JointIdx m) ℝ :=
  if l = k then
    S.T k + ∑ τ ∈ Finset.univ.filter (fun τ : Fin K ↦ k.1 < τ.1),
      (G.B k)ᵀ * (upsilonMat S k τ)ᵀ * (S.T τ)⁻¹ * upsilonMat S k τ * G.B k
  else
    (G.B k)ᵀ * S.E k.succ * G.A k * stateTransA G l.succ k.castSucc * G.B l +
      (G.B k)ᵀ * (∑ τ ∈ Finset.univ.filter (fun τ : Fin K ↦ k.1 < τ.1),
        (upsilonMat S k τ)ᵀ * (S.T τ)⁻¹ * upsilonMat S k τ) *
      G.A k * stateTransA G l.succ k.castSucc * G.B l

/-- `(k, l)` subblock of `hessianY` matching Lemma 4.7 (eq. (50)) with upper blocks equal to the
transpose of lower blocks. -/
noncomputable def hessianYBlock (S : SymmetricRiccatiData G O) (k l : Fin K) :
    Matrix (JointIdx m) (JointIdx m) ℝ :=
  if l ≤ k then hessianYLowerBlock S k l else (hessianYLowerBlock S l k)ᵀ

/-- Control Hessian block `Y` of Lemma 4.7 (eq. (50)). -/
noncomputable def hessianY (S : SymmetricRiccatiData G O) :
    Matrix (Fin K × JointIdx m) (Fin K × JointIdx m) ℝ :=
  Matrix.of fun ⟨k, p⟩ ⟨l, q⟩ ↦ hessianYBlock S k l p q

/-- Full static Hessian matrix `H = [Y, C; Cᵀ, D]` (Lemma 4.7, eq. (50), `eq:Hessian`). -/
noncomputable def hessianMat (S : SymmetricRiccatiData G O) :
    Matrix (DecisionIdx K m s) (DecisionIdx K m s) ℝ :=
  Matrix.fromBlocks (hessianY S) (hessianC G O) (hessianC G O)ᵀ (hessianD O)

/-- Definitional equality for `hessianMat`. -/
theorem hessianMat_def (S : SymmetricRiccatiData G O) :
    hessianMat S =
      Matrix.fromBlocks (hessianY S) (hessianC G O) (hessianC G O)ᵀ (hessianD O) := by rfl

private noncomputable def zHomBlock (S : SymmetricRiccatiData G O) (τ l : Fin K) :
    Matrix (JointIdx m) (JointIdx m) ℝ :=
  if τ = l then 1 else if l < τ then (S.T τ)⁻¹ * upsilonMat S l τ * G.B l else 0

private theorem hessianYLowerBlock_eq_sum (S : SymmetricRiccatiData G O) {k l : Fin K}
    (hlk : l ≤ k) :
    hessianYLowerBlock S k l = ∑ τ : Fin K, (zHomBlock S τ k)ᵀ * S.T τ * zHomBlock S τ l := by
  have hsplit : ∑ τ : Fin K, (zHomBlock S τ k)ᵀ * S.T τ * zHomBlock S τ l =
      (zHomBlock S k k)ᵀ * S.T k * zHomBlock S k l +
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin K ↦ k.1 < τ.1),
          (zHomBlock S τ k)ᵀ * S.T τ * zHomBlock S τ l := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    congr 1; symm
    refine Finset.sum_subset (fun τ hτ ↦ ?_) (fun τ hτ hnot ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      exact Finset.mem_erase.mpr ⟨fun h ↦ by subst h; omega, Finset.mem_univ τ⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hlt : ¬ k < τ := not_lt.mpr (show τ ≤ k from hnot)
      simp [zHomBlock, (Finset.mem_erase.mp hτ).1, hlt]
  rw [hsplit]
  have hgt : ∀ τ ∈ Finset.univ.filter (fun τ : Fin K ↦ k.1 < τ.1),
      (zHomBlock S τ k)ᵀ * S.T τ * zHomBlock S τ l =
        (G.B k)ᵀ * (upsilonMat S k τ)ᵀ * (S.T τ)⁻¹ * upsilonMat S l τ * G.B l := by
    intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    have hkτ : k < τ := hτ
    have hlτ : l < τ := lt_of_le_of_lt hlk hkτ
    simp only [zHomBlock, ne_of_gt hkτ, ne_of_gt hlτ, hkτ, hlτ, ↓reduceIte, Matrix.transpose_mul,
      (T_inv_isSymm S τ).eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (S.T τ)⁻¹ (S.T τ), Matrix.nonsing_inv_mul (S.T τ) (S.T_inv τ),
      Matrix.one_mul]
  rw [Finset.sum_congr rfl hgt]
  by_cases h : l = k
  · subst h; simp only [hessianYLowerBlock, ↓reduceIte, zHomBlock, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one]
  · have hlt : l < k := lt_of_le_of_ne hlk h
    simp only [hessianYLowerBlock, h, ↓reduceIte, zHomBlock, ne_of_gt hlt, hlt,
      Matrix.transpose_one, Matrix.one_mul]
    congr 1
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (S.T k) (S.T_inv k),
        Matrix.one_mul, upsilonMat_of_lt S hlt]
    · rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      rw [upsilonMat_factor S hlt hτ]; simp only [Matrix.mul_assoc]

private theorem hessianYBlock_eq_sum (S : SymmetricRiccatiData G O) (k l : Fin K) :
    hessianYBlock S k l = ∑ τ : Fin K, (zHomBlock S τ k)ᵀ * S.T τ * zHomBlock S τ l := by
  by_cases hlk : l ≤ k
  · simp only [hessianYBlock, hlk, ↓reduceIte, hessianYLowerBlock_eq_sum S hlk]
  · simp only [hessianYBlock, hlk, ↓reduceIte,
      hessianYLowerBlock_eq_sum S (le_of_lt (not_le.mp hlk)), Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, (T_isSymm S τ).eq,
      Matrix.mul_assoc]

/-- The static Hessian matrix `hessianMat S` is symmetric. -/
theorem hessianMat_isSymm (S : SymmetricRiccatiData G O) : (hessianMat S).IsSymm := by
  have hY : (hessianY S).IsSymm := by
    ext ⟨k, p⟩ ⟨l, q⟩
    simp only [Matrix.transpose_apply, hessianY, Matrix.of_apply, hessianYBlock_eq_sum]
    have htr : (∑ τ : Fin K, (zHomBlock S τ l)ᵀ * S.T τ * zHomBlock S τ k)ᵀ =
        ∑ τ : Fin K, (zHomBlock S τ k)ᵀ * S.T τ * zHomBlock S τ l := by
      rw [Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun τ _ ↦ by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, (T_isSymm S τ).eq,
          Matrix.mul_assoc]
    simpa [Matrix.transpose_apply] using congrFun (congrFun htr p) q
  have hD : (hessianD O).IsSymm := by
    ext ⟨k₁, p₁⟩ ⟨k₂, p₂⟩
    simp only [Matrix.transpose_apply, hessianD, Matrix.of_apply]
    by_cases h : k₁ = k₂
    · subst h; simp only [↓reduceIte]
      simpa [Matrix.transpose_apply] using congrFun (congrFun (O.D_symm k₁).eq p₁) p₂
    · simp [h, Ne.symm h]
  rw [Matrix.IsSymm, hessianMat_def, Matrix.fromBlocks_transpose, Matrix.transpose_transpose,
    hY.eq, hD.eq]

private noncomputable def zHom (S : SymmetricRiccatiData G O) (u : UProfile K m) (τ : Fin K) :
    JointVec m :=
  u τ + matVec ((S.T τ)⁻¹ * (G.B τ)ᵀ * S.E τ.succ * G.A τ) (stateTrajHom G u τ.castSucc)

private theorem zHom_eq_sum (S : SymmetricRiccatiData G O) (u : UProfile K m) (τ : Fin K) :
    zHom S u τ = ∑ l : Fin K, matVec (zHomBlock S τ l) (u l) := by
  rw [zHom, stateTrajHom_def, matVec_sum]
  symm
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ τ),
    show zHomBlock S τ τ = 1 by simp [zHomBlock], matVec_one]
  symm; congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ τ),
    stateTransA_of_lt G Fin.castSucc_lt_succ, Matrix.zero_mul, zero_matVec, matVec_zero, zero_add]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hne : τ ≠ l := (Finset.mem_erase.mp hl).1.symm
  by_cases hlt : l < τ
  · simp only [zHomBlock, hne, hlt, ↓reduceIte, upsilonMat_of_lt S hlt, ← matVec_mul,
      Matrix.mul_assoc]
  · have hgt : τ.castSucc < l.succ := by
      have : τ.1 ≤ l.1 := not_lt.mp hlt; change τ.1 < l.1 + 1; omega
    simp only [zHomBlock, hne, hlt, ↓reduceIte, stateTransA_of_lt G hgt, Matrix.zero_mul,
      zero_matVec, matVec_zero]

private theorem sum_quadForm_zHom (S : SymmetricRiccatiData G O) (u : UProfile K m) :
    ∑ τ : Fin K, quadForm (S.T τ) (zHom S u τ) = quadForm (hessianY S) (packU u) := by
  have hL : ∑ τ : Fin K, quadForm (S.T τ) (zHom S u τ) =
      ∑ k : Fin K, ∑ l : Fin K, ⟪u k, matVec (hessianYBlock S k l) (u l)⟫_ℝ := by
    have h1 : ∀ τ : Fin K, quadForm (S.T τ) (zHom S u τ) =
        ∑ k : Fin K, ∑ l : Fin K,
          ⟪u k, matVec ((zHomBlock S τ k)ᵀ * S.T τ * zHomBlock S τ l) (u l)⟫_ℝ := fun τ ↦ by
      rw [quadForm_def, zHom_eq_sum, matVec_sum, sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [inner_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by
          rw [real_inner_comm, inner_matVec_eq_transpose, real_inner_comm, ← matVec_mul,
            ← matVec_mul, Matrix.mul_assoc]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hessianYBlock_eq_sum, sum_matVec, inner_sum]
  rw [hL, quadForm_def, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [PiLp.inner_apply, matVec_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply,
    conj_trivial, packU, hessianY, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.sum_mul]

private theorem quadForm_hessianMat_packDecision (S : SymmetricRiccatiData G O)
    (u : UProfile K m) (v : VProfile K s) :
    (1 / 2 : ℝ) * quadForm (hessianMat S) (packDecision u v) =
      (1 / 2 : ℝ) * quadForm (hessianY S) (packU u) +
      ∑ k : Fin (K + 1), ⟪stateTrajHom G u k, matVec (O.L k) (v k)⟫_ℝ +
      ∑ k : Fin (K + 1), (1 / 2 : ℝ) * quadForm (O.D k) (v k) := by
  have hblock : quadForm (hessianMat S) (packDecision u v) =
      quadForm (hessianY S) (packU u) + 2 * ⟪packU u, matVec (hessianC G O) (packV v)⟫_ℝ +
      quadForm (hessianD O) (packV v) := by
    have hsplit : quadForm (hessianMat S) (packDecision u v) =
        quadForm (hessianY S) (packU u) + ⟪packU u, matVec (hessianC G O) (packV v)⟫_ℝ +
        ⟪packV v, matVec (hessianC G O)ᵀ (packU u)⟫_ℝ + quadForm (hessianD O) (packV v) := by
      simp only [quadForm_def, PiLp.inner_apply, matVec_apply, Matrix.mulVec, dotProduct,
        RCLike.inner_apply, conj_trivial, hessianMat_def, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, packDecision_def, Sum.elim_inl, Sum.elim_inr, packU, packV,
        add_mul, Finset.sum_add_distrib]; ring
    rw [hsplit, real_inner_comm _ (packV v), ← inner_matVec_eq_transpose]; ring
  have hC : ⟪packU u, matVec (hessianC G O) (packV v)⟫_ℝ =
      ∑ k : Fin (K + 1), ⟪stateTrajHom G u k, matVec (O.L k) (v k)⟫_ℝ := by
    have h1 : ∀ (l : Fin K) (k : Fin (K + 1)),
        ⟪u l, matVec (Matrix.of fun p q ↦ if l.1 < k.1 then
            ((G.B l)ᵀ * (stateTransA G l.succ k)ᵀ * O.L k) p q else 0) (v k)⟫_ℝ =
        ⟪matVec (stateTransA G l.succ k * G.B l) (u l), matVec (O.L k) (v k)⟫_ℝ := fun l k ↦ by
      by_cases hlt : l.1 < k.1
      · rw [show (Matrix.of fun p q ↦ if l.1 < k.1 then
            ((G.B l)ᵀ * (stateTransA G l.succ k)ᵀ * O.L k) p q else 0) =
            (stateTransA G l.succ k * G.B l)ᵀ * O.L k by ext p q; simp [hlt, Matrix.transpose_mul],
          matVec_mul, inner_matVec_eq_transpose, Matrix.transpose_transpose]
      · rw [show (Matrix.of fun p q ↦ if l.1 < k.1 then
            ((G.B l)ᵀ * (stateTransA G l.succ k)ᵀ * O.L k) p q else 0) = 0 by ext p q; simp [hlt],
          zero_matVec, stateTransA_of_lt G (show k < l.succ by change k.1 < l.1 + 1; omega),
          Matrix.zero_mul, zero_matVec, inner_zero_left, inner_zero_right]
    have h2 : ⟪packU u, matVec (hessianC G O) (packV v)⟫_ℝ =
        ∑ l : Fin K, ∑ k : Fin (K + 1),
          ⟪u l, matVec (Matrix.of fun p q ↦ if l.1 < k.1 then
            ((G.B l)ᵀ * (stateTransA G l.succ k)ᵀ * O.L k) p q else 0) (v k)⟫_ℝ := by
      simp only [PiLp.inner_apply, matVec_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply,
        conj_trivial, packU, packV, hessianC, Matrix.of_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.sum_mul]
    rw [h2]; simp_rw [h1]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [stateTrajHom_def, sum_inner]
  have hD : quadForm (hessianD O) (packV v) = ∑ k : Fin (K + 1), quadForm (O.D k) (v k) := by
    simp only [quadForm_def, PiLp.inner_apply, matVec_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial, packV, hessianD, Matrix.of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ congrArg (· * _) ?_
    rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [Ne.symm hk'])
      (fun h ↦ (h (Finset.mem_univ k)).elim)]; simp
  rw [hblock, hC, hD, ← Finset.mul_sum]; ring

/-- **Exact Static Quadratic Decomposition (Lemma 4.7)**: there exist a linear functional `linTerm`
and constant `constTerm` such that for all `(u, v)`,
`J(x_0, u, v) = (1/2) zᵀ H z + linTerm z + constTerm` where `z = packDecision u v`. -/
theorem lq_obj_eq_quadratic_hessian (S : SymmetricRiccatiData G O) :
    ∃ (linTerm : EuclideanSpace ℝ (DecisionIdx K m s) →ₗ[ℝ] ℝ) (constTerm : ℝ),
      ∀ (u : UProfile K m) (v : VProfile K s),
        G.toNZDG.potentialObj O.toPotentialCosts u v =
          (1 / 2 : ℝ) * quadForm (hessianMat S) (packDecision u v) +
            linTerm (packDecision u v) + constTerm := by
  let e0 := eSeq S (fun _ ↦ 0) (fun _ ↦ 0)
  let r0 : Fin K → JointVec m := fun τ ↦
    matVec ((S.T τ)⁻¹ * (G.B τ)ᵀ)
      (matVec (S.E τ.succ * G.A τ * stateTransA G 0 τ.castSucc) G.x0 + e0 τ.succ)
  let linFun : EuclideanSpace ℝ (DecisionIdx K m s) → ℝ := fun z ↦
    (∑ τ : Fin K, ⟪matVec (S.T τ) (r0 τ), zHom S (unpackU z) τ⟫_ℝ) +
    (∑ k : Fin (K + 1), (⟪O.d k, unpackV z k⟫_ℝ +
      ⟪matVec (stateTransA G 0 k) G.x0, matVec (O.L k) (unpackV z k)⟫_ℝ))
  have hzhom_add : ∀ (z₁ z₂ : EuclideanSpace ℝ (DecisionIdx K m s)) (τ : Fin K),
      zHom S (unpackU (z₁ + z₂)) τ = zHom S (unpackU z₁) τ + zHom S (unpackU z₂) τ :=
    fun z₁ z₂ τ ↦ by
      simp only [zHom_eq_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [← matVec_add]; exact congrArg (matVec _) (by ext p; simp)
  have hzhom_smul : ∀ (c : ℝ) (z : EuclideanSpace ℝ (DecisionIdx K m s)) (τ : Fin K),
      zHom S (unpackU (c • z)) τ = c • zHom S (unpackU z) τ := fun c z τ ↦ by
    simp only [zHom_eq_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [← matVec_smul]; exact congrArg (matVec _) (by ext p; simp)
  have hunpackV_add : ∀ (z₁ z₂ : EuclideanSpace ℝ (DecisionIdx K m s)) (k : Fin (K + 1)),
      unpackV (z₁ + z₂) k = unpackV z₁ k + unpackV z₂ k := fun _ _ _ ↦ by ext q; simp
  have hunpackV_smul : ∀ (c : ℝ) (z : EuclideanSpace ℝ (DecisionIdx K m s)) (k : Fin (K + 1)),
      unpackV (c • z) k = c • unpackV z k := fun _ _ _ ↦ by ext q; simp
  let linTerm : EuclideanSpace ℝ (DecisionIdx K m s) →ₗ[ℝ] ℝ :=
    { toFun := linFun
      map_add' := fun z₁ z₂ ↦ by
        simp only [linFun, hzhom_add, hunpackV_add, inner_add_right, matVec_add,
          Finset.sum_add_distrib]; ring
      map_smul' := fun c z ↦ by
        simp only [linFun, hzhom_smul, hunpackV_smul, inner_smul_right, matVec_smul, ← mul_add,
          ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul] }
  refine ⟨linTerm,
    valFun S (fun _ ↦ 0) (fun _ ↦ 0) 0 G.x0 + ∑ τ : Fin K, (1 / 2 : ℝ) * quadForm (S.T τ) (r0 τ),
    fun u v ↦ ?_⟩
  have hcomp := value_function_completion_of_square S (fun _ ↦ 0) (fun _ ↦ 0) u v
  dsimp only at hcomp; rw [hcomp, quadForm_hessianMat_packDecision, ← sum_quadForm_zHom]
  have hres_split : ∀ τ : Fin K,
      u τ + matVec ((S.T τ)⁻¹ * (G.B τ)ᵀ)
        (matVec (S.E τ.succ * G.A τ) (G.toNZDG.stateTraj u τ.castSucc) + e0 τ.succ) =
      zHom S u τ + r0 τ := fun τ ↦ by
    simp only [zHom, r0, stateTraj_eq_add_hom G u τ.castSucc, matVec_add, ← matVec_mul,
      Matrix.mul_assoc]; abel
  have hsum_T :
      ∑ τ : Fin K, (1 / 2 : ℝ) * quadForm (S.T τ)
        (u τ + matVec ((S.T τ)⁻¹ * (G.B τ)ᵀ)
          (matVec (S.E τ.succ * G.A τ) (G.toNZDG.stateTraj u τ.castSucc) + e0 τ.succ)) =
      (1 / 2 : ℝ) * (∑ τ : Fin K, quadForm (S.T τ) (zHom S u τ)) +
      (∑ τ : Fin K, ⟪matVec (S.T τ) (r0 τ), zHom S u τ⟫_ℝ) +
      (∑ τ : Fin K, (1 / 2 : ℝ) * quadForm (S.T τ) (r0 τ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ ↦ by
      rw [hres_split τ, quadForm_add (T_isSymm S τ), real_inner_comm (zHom S u τ)]; ring
  have hsum_v :
      ∑ k : Fin (K + 1), ((1 / 2 : ℝ) * quadForm (O.D k) (v k) + ⟪O.d k, v k⟫_ℝ +
          ⟪G.toNZDG.stateTraj u k, matVec (O.L k) (v k - 0)⟫_ℝ +
          ⟪(0 : ConCod r), matVec (G.M k) (G.toNZDG.stateTraj u k)⟫_ℝ) =
      (∑ k : Fin (K + 1), (1 / 2 : ℝ) * quadForm (O.D k) (v k)) +
      (∑ k : Fin (K + 1), ⟪stateTrajHom G u k, matVec (O.L k) (v k)⟫_ℝ) +
      (∑ k : Fin (K + 1),
        (⟪O.d k, v k⟫_ℝ + ⟪matVec (stateTransA G 0 k) G.x0, matVec (O.L k) (v k)⟫_ℝ)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [sub_zero, inner_zero_left, add_zero, stateTraj_eq_add_hom G u k, inner_add_left]; ring
  rw [hsum_T, hsum_v, show linTerm (packDecision u v) =
      (∑ τ : Fin K, ⟪matVec (S.T τ) (r0 τ), zHom S u τ⟫_ℝ) +
      (∑ k : Fin (K + 1),
        (⟪O.d k, v k⟫_ℝ + ⟪matVec (stateTransA G 0 k) G.x0, matVec (O.L k) (v k)⟫_ℝ)) by
      simp [linTerm, linFun]]; ring

private theorem quadForm_pos_of_posDef {α : Type*} [Fintype α]
    {A : Matrix α α ℝ} (hA : A.PosDef) {x : EuclideanSpace ℝ α} (hx : x ≠ 0) :
    0 < quadForm A x := by
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (by ext i; exact congrFun h i)
  rw [show quadForm A x = star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) by
    simp only [quadForm_def, PiLp.inner_apply, matVec_apply, dotProduct, RCLike.inner_apply,
      conj_trivial, star_trivial]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
  exact hA.dotProduct_mulVec_pos hx'

/-- **Lemma 4.7** (`eq:convexity`): if the static Hessian matrix `hessianMat S` is positive
definite, then the LQ potential objective `J(x_0, u, v)` is strictly convex on `ℝ^{Km + (K+1)s}`. -/
theorem lemma_4_7_strictConvex_of_posDef (S : SymmetricRiccatiData G O)
    (hH : (hessianMat S).PosDef) :
    StrictConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ (DecisionIdx K m s) ↦
        G.toNZDG.potentialObj O.toPotentialCosts (unpackU z) (unpackV z)) := by
  rcases lq_obj_eq_quadratic_hessian S with ⟨linTerm, constTerm, hquad⟩
  refine ⟨convex_univ, fun z₁ _ z₂ _ hne a b ha hb hab ↦ ?_⟩; dsimp only
  have hfz : ∀ z : EuclideanSpace ℝ (DecisionIdx K m s),
      G.toNZDG.potentialObj O.toPotentialCosts (unpackU z) (unpackV z) =
        (1 / 2 : ℝ) * quadForm (hessianMat S) z + linTerm z + constTerm := fun z ↦ by
    simpa only [packDecision_unpack] using hquad (unpackU z) (unpackV z)
  rw [hfz (a • z₁ + b • z₂), hfz z₁, hfz z₂, map_add, map_smul, map_smul]
  have hsym := hessianMat_isSymm S
  have hq_comb : quadForm (hessianMat S) (a • z₁ + b • z₂) =
      a ^ 2 * quadForm (hessianMat S) z₁ + 2 * a * b * ⟪z₁, matVec (hessianMat S) z₂⟫_ℝ +
        b ^ 2 * quadForm (hessianMat S) z₂ := by
    rw [quadForm_add hsym]
    simp only [quadForm_def, matVec_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
  have hq_diff : a * quadForm (hessianMat S) z₁ + b * quadForm (hessianMat S) z₂ -
      quadForm (hessianMat S) (a • z₁ + b • z₂) = a * b * quadForm (hessianMat S) (z₁ - z₂) := by
    rw [hq_comb, quadForm_sub hsym, show a = 1 - b by linarith]; ring
  have hpos := quadForm_pos_of_posDef hH (sub_ne_zero.mpr hne)
  have hdiff_pos : 0 < (1 / 2 : ℝ) * (a * b * quadForm (hessianMat S) (z₁ - z₂)) := by positivity
  simp only [smul_eq_mul]
  have hc : a * constTerm + b * constTerm = constTerm := by rw [← add_mul, hab, one_mul]
  linarith

end StaticHessian

/-! ### 4. Theorem 4.8 (`thm:LCPOLNE`, `OLPDG.tex:980-1023`) and Joint Non-Vacuity Witness -/

section Theorem48

variable {N K n r : ℕ} {m s : Fin N → ℕ}
variable {G : LQGameData N K n r m s} {O : LQOCPData K n m s}

private theorem inner_nonneg_of_vecNonneg {ι : Type*} [Fintype ι]
    {a b : EuclideanSpace ℝ ι} (ha : VecNonneg a) (hb : VecNonneg b) : 0 ≤ ⟪a, b⟫_ℝ := by
  rw [vecNonneg_iff] at ha hb; rw [PiLp.inner_apply]
  exact Finset.sum_nonneg fun i _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial]; exact mul_nonneg (hb i) (ha i)

/-- **Theorem 4.8 (OCP Optimality and Uniqueness)**: under `AffineRiccatiData D`,
`SymmetricRiccatiData S`, positive definiteness of `hessianMat S`, and a solution `(vStar, muStar)`
of `pLCP(x_0)` and `LCP(x_0)` whose induced open-loop control `uStar = affineControl D vStar muStar`
is admissible (`uStar k ∈ G.toNZDG.jointU k`), `(uStar, vStar)` is the unique optimal solution of
`OCP1`. -/
theorem theorem_4_8_ocp_optimal (D : AffineRiccatiData G O) (S : SymmetricRiccatiData G O)
    (hH : (hessianMat S).PosDef)
    {vStar : VProfile K s} {muStar : Fin (K + 1) → ConCod r}
    (hpLCP : Complementarity.IsLCPSolution (pLCPMat G O 0) (pLCPVec G O 0 G.x0)
      (packStageLCP (vStar 0) (muStar 0)))
    (hLCP : Complementarity.IsLCPSolution (lcpMat D) (lcpVec D) (packStackedLCP vStar muStar))
    (huStar_adm : ∀ k : Fin K, affineControl D vStar muStar k ∈ G.toNZDG.jointU k) :
    let uStar := affineControl D vStar muStar
    G.toNZDG.IsOCPOptimal O.toPotentialCosts uStar vStar ∧
    ∀ u v, G.toNZDG.IsAdmissiblePair u v → (u ≠ uStar ∨ v ≠ vStar) →
      G.toNZDG.potentialObj O.toPotentialCosts uStar vStar <
        G.toNZDG.potentialObj O.toPotentialCosts u v := by
  dsimp only; set uStar := affineControl D vStar muStar; set xStar := G.toNZDG.stateTraj uStar
  have hkkt := (lcp_and_plcp0_iff_lq_kkt D vStar muStar).mp ⟨hpLCP, hLCP⟩
  rw [satisfiesLQKKT_def] at hkkt; rcases hkkt with ⟨htpbvp, hvc, hhc⟩
  have hnc := lemma_4_6_nc_to_sc S htpbvp; dsimp only at hnc; rcases hnc with ⟨hresStar, heBar⟩
  have hres0 : ∀ k : Fin K,
      uStar k + matVec ((S.T k)⁻¹ * (G.B k)ᵀ)
        (matVec (S.E k.succ * G.A k) (xStar k.castSucc) + eSeq S vStar muStar k.succ) = 0 :=
    fun k ↦ by rw [← heBar k.succ]; exact hresStar k
  have hadmStar : G.toNZDG.IsAdmissiblePair uStar vStar := by
    rw [NZDG.isAdmissiblePair_iff]
    exact ⟨huStar_adm, fun k ↦ by
      rw [LQGameData.toNZDG_h]; exact ⟨(vecComp_iff.mp (hhc k)).1, (vecComp_iff.mp (hvc k)).2.1⟩⟩
  have hgap : ∀ u v, G.toNZDG.IsAdmissiblePair u v →
      (1 / 2 : ℝ) * quadForm (hessianMat S) (packDecision u v - packDecision uStar vStar) ≤
        G.toNZDG.potentialObj O.toPotentialCosts u v -
          G.toNZDG.potentialObj O.toPotentialCosts uStar vStar := by
    intro u v hadm; rw [NZDG.isAdmissiblePair_iff] at hadm; set x := G.toNZDG.stateTraj u
    have hcomp := value_function_completion_of_square S vStar muStar u v
    have hcompStar := value_function_completion_of_square S vStar muStar uStar vStar
    dsimp only at hcomp hcompStar
    have hzeroStar : ∑ k : Fin K, (1 / 2 : ℝ) * quadForm (S.T k)
          (uStar k + matVec ((S.T k)⁻¹ * (G.B k)ᵀ)
            (matVec (S.E k.succ * G.A k) (xStar k.castSucc) + eSeq S vStar muStar k.succ)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [hres0 k, quadForm_def, matVec_zero, inner_zero_right, mul_zero]
    have hres_eq : ∀ k : Fin K,
        u k + matVec ((S.T k)⁻¹ * (G.B k)ᵀ)
          (matVec (S.E k.succ * G.A k) (x k.castSucc) + eSeq S vStar muStar k.succ) =
        zHom S (fun l ↦ u l - uStar l) k := fun k ↦ by
      have hsub := sub_zero (u k + matVec ((S.T k)⁻¹ * (G.B k)ᵀ)
        (matVec (S.E k.succ * G.A k) (x k.castSucc) + eSeq S vStar muStar k.succ))
      rw [← hres0 k] at hsub; rw [← hsub, zHom, ← stateTraj_sub_eq_hom G u uStar k.castSucc]
      simp only [x, xStar, matVec_sub, matVec_add, ← matVec_mul, Matrix.mul_assoc]; abel
    have hsum_Y : ∑ k : Fin K, (1 / 2 : ℝ) * quadForm (S.T k)
          (u k + matVec ((S.T k)⁻¹ * (G.B k)ᵀ)
            (matVec (S.E k.succ * G.A k) (x k.castSucc) + eSeq S vStar muStar k.succ)) =
        (1 / 2 : ℝ) * quadForm (hessianY S) (packU (fun l ↦ u l - uStar l)) := by
      simp_rw [hres_eq]; rw [← Finset.mul_sum, sum_quadForm_zHom]
    have hquad_sub := quadForm_hessianMat_packDecision S
      (fun l ↦ u l - uStar l) (fun k ↦ v k - vStar k)
    rw [show packDecision (fun l ↦ u l - uStar l) (fun k ↦ v k - vStar k) =
      packDecision u v - packDecision uStar vStar by ext idx; cases idx <;> rfl] at hquad_sub
    have hstage_ge : ∀ k : Fin (K + 1),
        (1 / 2 : ℝ) * quadForm (O.D k) (v k - vStar k) +
          ⟪stateTrajHom G (fun l ↦ u l - uStar l) k, matVec (O.L k) (v k - vStar k)⟫_ℝ ≤
        ((1 / 2 : ℝ) * quadForm (O.D k) (v k) + ⟪O.d k, v k⟫_ℝ +
          ⟪x k, matVec (O.L k) (v k - vStar k)⟫_ℝ + ⟪muStar k, matVec (G.M k) (x k)⟫_ℝ) -
        ((1 / 2 : ℝ) * quadForm (O.D k) (vStar k) + ⟪O.d k, vStar k⟫_ℝ +
          ⟪xStar k, matVec (O.L k) (vStar k - vStar k)⟫_ℝ +
          ⟪muStar k, matVec (G.M k) (xStar k)⟫_ℝ) := fun k ↦ by
      set g := matVec (O.D k) (vStar k) + O.d k + matVec (O.L k)ᵀ (xStar k) -
        matVec (G.Nmat k)ᵀ (muStar k)
      have hgv_ge : 0 ≤ ⟪g, v k - vStar k⟫_ℝ := by
        rw [inner_sub_right, (vecComp_iff_inner_eq_zero.mp (hvc k)).2.2, sub_zero]
        exact inner_nonneg_of_vecNonneg (vecComp_iff.mp (hvc k)).1 (hadm.2 k).2
      have hmuh_nonneg : 0 ≤ ⟪muStar k, G.toNZDG.h k (x k) (v k)⟫_ℝ :=
        inner_nonneg_of_vecNonneg (vecComp_iff.mp (hhc k)).2.1 (hadm.2 k).1
      have hmuh_star : ⟪muStar k, G.toNZDG.h k (xStar k) (vStar k)⟫_ℝ = 0 := by
        rw [LQGameData.toNZDG_h, real_inner_comm]; exact (vecComp_iff_inner_eq_zero.mp (hhc k)).2.2
      have hD_exp : quadForm (O.D k) (v k) - quadForm (O.D k) (vStar k) =
          quadForm (O.D k) (v k - vStar k) + 2 * ⟪matVec (O.D k) (vStar k), v k - vStar k⟫_ℝ := by
        have h := quadForm_sub (O.D_symm k) (v k) (vStar k)
        have h1 := real_inner_comm (v k) (matVec (O.D k) (vStar k))
        have h2 := real_inner_comm (vStar k) (matVec (O.D k) (vStar k))
        simp only [quadForm_def, inner_sub_right] at h ⊢; linarith
      have hx_split : ⟪x k, matVec (O.L k) (v k - vStar k)⟫_ℝ =
          ⟪stateTrajHom G (fun l ↦ u l - uStar l) k, matVec (O.L k) (v k - vStar k)⟫_ℝ +
          ⟪matVec (O.L k)ᵀ (xStar k), v k - vStar k⟫_ℝ := by
        rw [show x k = stateTrajHom G (fun l ↦ u l - uStar l) k + xStar k by
          rw [← stateTraj_sub_eq_hom G u uStar k]; abel, inner_add_left]
        exact congrArg (_ + ·) (inner_matVec_eq_transpose _ _ _)
      have hmu_split :
          ⟪muStar k, matVec (G.M k) (x k)⟫_ℝ - ⟪muStar k, matVec (G.M k) (xStar k)⟫_ℝ =
            ⟪muStar k, G.toNZDG.h k (x k) (v k)⟫_ℝ -
              ⟪muStar k, G.toNZDG.h k (xStar k) (vStar k)⟫_ℝ -
              ⟪matVec (G.Nmat k)ᵀ (muStar k), v k - vStar k⟫_ℝ := by
        simp only [LQGameData.toNZDG_h, inner_add_right, inner_sub_right,
          inner_matVec_eq_transpose]; ring
      have hgv_diff : ⟪g, v k - vStar k⟫_ℝ =
          ⟪matVec (O.D k) (vStar k), v k - vStar k⟫_ℝ + ⟪O.d k, v k⟫_ℝ - ⟪O.d k, vStar k⟫_ℝ +
          ⟪matVec (O.L k)ᵀ (xStar k), v k - vStar k⟫_ℝ -
          ⟪matVec (G.Nmat k)ᵀ (muStar k), v k - vStar k⟫_ℝ := by
        simp only [g, inner_sub_left, inner_add_left, inner_sub_right]; ring
      have hsub_zero : ⟪xStar k, matVec (O.L k) (vStar k - vStar k)⟫_ℝ = 0 := by
        rw [sub_self, matVec_zero, inner_zero_right]
      linarith
    have hsum_ge := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hstage_ge k
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_ge
    linarith [hcomp, hcompStar, hzeroStar, hsum_Y, hquad_sub]
  refine ⟨(NZDG.isOCPOptimal_iff _ _).mpr ⟨hadmStar, fun u v hadm ↦ ?_⟩, fun u v hadm hne ↦ ?_⟩
  · have hq_nonneg : 0 ≤ quadForm (hessianMat S) (packDecision u v - packDecision uStar vStar) := by
      by_cases heq : packDecision u v - packDecision uStar vStar = 0
      · rw [heq, quadForm_def, matVec_zero, inner_zero_right]
      · exact le_of_lt (quadForm_pos_of_posDef hH heq)
    linarith [hgap u v hadm]
  · have hpack_ne : packDecision u v - packDecision uStar vStar ≠ 0 := fun h0 ↦ by
      have heq := sub_eq_zero.mp h0
      rcases hne with hu | hv
      · exact hu (by rw [← unpackU_packDecision u v, heq, unpackU_packDecision])
      · exact hv (by rw [← unpackV_packDecision u v, heq, unpackV_packDecision])
    linarith [hgap u v hadm, quadForm_pos_of_posDef hH hpack_ne]

/-- **Theorem 4.8 (`thm:LCPOLNE`)**: under Theorem 4.2's potential conditions (`hpot`),
`AffineRiccatiData D`, `SymmetricRiccatiData S`, positive definiteness of `hessianMat S`, and a
solution `(vStar, muStar)` of `pLCP(x_0)` and `LCP(x_0)` with admissible `affineControl`, the
strategy pair `(affineControl D vStar muStar, vStar)` is an open-loop Nash equilibrium of
`G.toNZDG`. -/
theorem theorem_4_8_lcp_olne [NeZero N] (G : LQGameData N K n r m s)
    (hpot : G.SatisfiesPotentialCond)
    (D : AffineRiccatiData G (G.potentialOCPData hpot))
    (S : SymmetricRiccatiData G (G.potentialOCPData hpot))
    (hH : (hessianMat S).PosDef)
    {vStar : VProfile K s} {muStar : Fin (K + 1) → ConCod r}
    (hpLCP : Complementarity.IsLCPSolution (pLCPMat G (G.potentialOCPData hpot) 0)
      (pLCPVec G (G.potentialOCPData hpot) 0 G.x0) (packStageLCP (vStar 0) (muStar 0)))
    (hLCP : Complementarity.IsLCPSolution (lcpMat D) (lcpVec D) (packStackedLCP vStar muStar))
    (huStar_adm : ∀ k : Fin K, affineControl D vStar muStar k ∈ G.toNZDG.jointU k) :
    G.toNZDG.IsOpenLoopNashEquilibrium (affineControl D vStar muStar) vStar :=
  (NZDG.isOLPDGWith_iff _ _).mp (theorem_4_2_lq_restrictions G hpot).2.2.1 _ _
    (theorem_4_8_ocp_optimal D S hH hpLCP hLCP huStar_adm).1

/-! ### 5. Concrete Joint Non-Vacuity Witness for Theorem 4.8 and Assumption 4.1 -/

section NonVacuityWitness

private abbrev witnessDim : Fin 2 → ℕ := fun _ ↦ 1

private noncomputable def witnessGame : LQGameData 2 1 1 2 witnessDim witnessDim where
  x0 := 0
  U _ _ := {w | -1 ≤ w 0 ∧ w 0 ≤ 1}
  A _ := 1
  B _ := Matrix.of fun _ _ ↦ 1
  M _ := Matrix.of fun _ _ ↦ 1
  Nmat _ := Matrix.of fun q p ↦ if q.1 = p.1.1 then (-1 : ℝ) else 1
  rVec _ := WithLp.toLp 2 (fun _ ↦ (3 : ℝ))
  Q _ _ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  p _ _ := 0
  R _ _ := 1
  D _ _ := (4 : ℝ) • (1 : Matrix (JointIdx witnessDim) (JointIdx witnessDim) ℝ)
  d k _ := WithLp.toLp 2 (fun p : JointIdx witnessDim ↦
    if k.1 = 0 then (if p.1.1 = 0 then (-20 : ℝ) else 0) else (-4 : ℝ))
  L _ _ := Matrix.of fun _ _ ↦ 1
  Q_symm _ _ := by ext i j; fin_cases i; fin_cases j; simp
  R_symm _ _ := by ext p q; simp [Matrix.one_apply, eq_comm]
  D_symm _ _ := by ext p q; simp [Matrix.one_apply, eq_comm]

private theorem witnessGame_potential : witnessGame.SatisfiesPotentialCond := by
  rw [LQGameData.satisfiesPotentialCond_def]
  exact ⟨fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ _ _ _ _ ↦ rfl⟩

private noncomputable abbrev witnessOCP := witnessGame.potentialOCPData witnessGame_potential

private theorem witnessOCP_Q (k : Fin 2) :
    witnessOCP.Q k = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  witnessGame.potentialOCPData_Q witnessGame_potential k 0
private theorem witnessOCP_p (k : Fin 2) : witnessOCP.p k = 0 :=
  witnessGame.potentialOCPData_p witnessGame_potential k 0
private theorem witnessOCP_L (k : Fin 2) : witnessOCP.L k = Matrix.of fun _ _ ↦ 1 :=
  witnessGame.potentialOCPData_L witnessGame_potential k 0
private theorem witnessOCP_R (k : Fin 1) : witnessOCP.R k = 1 := by
  ext ⟨i, a⟩ q; exact witnessGame.potentialOCPData_R witnessGame_potential k i a q
private theorem witnessOCP_D (k : Fin 2) :
    witnessOCP.D k = (4 : ℝ) • (1 : Matrix (JointIdx witnessDim) (JointIdx witnessDim) ℝ) := by
  ext ⟨i, a⟩ q; exact witnessGame.potentialOCPData_D witnessGame_potential k i a q
private theorem witnessOCP_d (k : Fin 2) : witnessOCP.d k = witnessGame.d k 0 := by
  ext ⟨i, a⟩; exact witnessGame.potentialOCPData_d witnessGame_potential k i a
private theorem mat_one_inv {α : Type*} [Fintype α] [DecidableEq α] :
    (1 : Matrix α α ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)

private theorem witness_Smat (k : Fin 1) :
    Smat witnessGame witnessOCP k = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [Smat_def, witnessOCP_R, mat_one_inv, Matrix.mul_one]
  ext i j; fin_cases i; fin_cases j; simp [witnessGame, Matrix.mul_apply]

private theorem witness_five_inv :
    ((5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (1 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])

private noncomputable def witnessAffineRiccati : AffineRiccatiData witnessGame witnessOCP where
  R_inv k := by rw [witnessOCP_R, Matrix.det_one]; exact isUnit_one
  H k := if k.1 = 0 then ((12 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    else ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  Gamma _ := (5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  Gamma_eq k := by rw [witness_Smat]; ext i j; fin_cases i; fin_cases j; simp; norm_num
  Gamma_inv _ := by
    rw [show ((5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = 5 by simp]; norm_num
  H_last := by ext i j; fin_cases i; fin_cases j; simp [witnessOCP_Q]
  H_step k := by
    fin_cases k; rw [witness_five_inv]; ext i j; fin_cases i; fin_cases j
    simp [witnessOCP_Q, witnessGame]; norm_num

private def witnessT0 : Matrix (JointIdx witnessDim) (JointIdx witnessDim) ℝ :=
  Matrix.of fun p q ↦ if p = q then (3 : ℝ) else 2

private noncomputable def witnessT0Inv : Matrix (JointIdx witnessDim) (JointIdx witnessDim) ℝ :=
  Matrix.of fun p q ↦ if p = q then (3 / 5 : ℝ) else (-2 / 5 : ℝ)

private theorem witnessT0_mul_inv : witnessT0 * witnessT0Inv = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [witnessT0, witnessT0Inv, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two] <;>
    norm_num

private noncomputable def witnessSymmRiccati : SymmetricRiccatiData witnessGame witnessOCP where
  E k := if k.1 = 0 then ((12 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    else ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  T _ := witnessT0
  T_eq k := by
    fin_cases k; rw [witnessOCP_R]; ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [witnessT0, witnessGame, Matrix.mul_apply] <;> norm_num
  T_inv _ := isUnit_iff_exists_inv.mpr
    ⟨witnessT0Inv.det, by rw [← Matrix.det_mul, witnessT0_mul_inv, Matrix.det_one]⟩
  E_last := by ext i j; fin_cases i; fin_cases j; simp [witnessOCP_Q]
  E_step k := by
    fin_cases k; change (if (0 : ℕ) = 0 then _ else _) = _
    rw [Matrix.inv_eq_right_inv witnessT0_mul_inv]; ext i j; fin_cases i; fin_cases j
    simp [witnessOCP_Q, witnessGame, witnessT0Inv, Matrix.mul_apply, Fintype.sum_sigma,
      Fin.sum_univ_two]; norm_num

private theorem witness_hessian_posDef : (hessianMat witnessSymmRiccati).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
             exact hessianMat_isSymm witnessSymmRiccati, fun x hx ↦ ?_⟩
  let z : EuclideanSpace ℝ (DecisionIdx 1 witnessDim witnessDim) := WithLp.toLp 2 x
  let u := unpackU z; let v := unpackV z
  let u0 := x (Sum.inl (0, ⟨0, 0⟩)); let u1 := x (Sum.inl (0, ⟨1, 0⟩))
  let v00 := x (Sum.inr (0, ⟨0, 0⟩)); let v01 := x (Sum.inr (0, ⟨1, 0⟩))
  let v10 := x (Sum.inr (1, ⟨0, 0⟩)); let v11 := x (Sum.inr (1, ⟨1, 0⟩))
  have hq : star x ⬝ᵥ (hessianMat witnessSymmRiccati *ᵥ x) =
      quadForm (hessianMat witnessSymmRiccati) (packDecision u v) := by
    rw [packDecision_unpack]
    simp only [quadForm_def, PiLp.inner_apply, matVec_apply, dotProduct, RCLike.inner_apply,
      conj_trivial, star_trivial, z]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hdecomp := quadForm_hessianMat_packDecision witnessSymmRiccati u v
  have hx0 : stateTrajHom witnessGame u 0 = 0 := by
    rw [stateTrajHom_def, Fin.sum_univ_one]
    change matVec (stateTransA witnessGame 1 0 * witnessGame.B 0) (u 0) = 0
    rw [stateTransA_of_lt witnessGame (show (0 : Fin 2) < 1 by decide), Matrix.zero_mul,
      zero_matVec]
  have hY : quadForm (hessianY witnessSymmRiccati) (packU u) =
      3 * u0 ^ 2 + 4 * u0 * u1 + 3 * u1 ^ 2 := by
    rw [← sum_quadForm_zHom, Fin.sum_univ_one, show zHom witnessSymmRiccati u 0 = u 0 by
      rw [zHom]; change u 0 + matVec _ (stateTrajHom witnessGame u 0) = u 0
      rw [hx0, matVec_zero, add_zero]]
    simp only [quadForm_def, PiLp.inner_apply, matVec_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one,
      witnessSymmRiccati, witnessT0, Matrix.of_apply, u, z, unpackU_apply, u0, u1]; norm_num; ring
  have hC : ∑ k : Fin 2, ⟪stateTrajHom witnessGame u k, matVec (witnessOCP.L k) (v k)⟫_ℝ =
      (u0 + u1) * (v10 + v11) := by
    rw [Fin.sum_univ_two, hx0, inner_zero_left, zero_add,
      show stateTrajHom witnessGame u 1 = matVec (witnessGame.B 0) (u 0) by
        rw [stateTrajHom_def, Fin.sum_univ_one]
        change matVec (stateTransA witnessGame 1 1 * witnessGame.B 0) (u 0) = _
        rw [stateTransA_self, Matrix.one_mul], witnessOCP_L]
    simp only [PiLp.inner_apply, matVec_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply,
      conj_trivial, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one, witnessGame,
      Matrix.of_apply, u, v, z, unpackU_apply, unpackV_apply, u0, u1, v10, v11]; ring
  have hD : ∑ k : Fin 2, (1 / 2 : ℝ) * quadForm (witnessOCP.D k) (v k) =
      2 * (v00 ^ 2 + v01 ^ 2 + v10 ^ 2 + v11 ^ 2) := by
    rw [Fin.sum_univ_two, witnessOCP_D, witnessOCP_D]
    simp only [quadForm_def, PiLp.inner_apply, matVec_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, v, z, unpackV_apply, v00, v01, v10, v11]
    norm_num; ring
  have hnz : u0 ≠ 0 ∨ u1 ≠ 0 ∨ v00 ≠ 0 ∨ v01 ≠ 0 ∨ v10 ≠ 0 ∨ v11 ≠ 0 := by
    by_contra hall; push Not at hall; rcases hall with ⟨hu0, hu1, hv00, hv01, hv10, hv11⟩
    apply hx; funext idx; rcases idx with ⟨k, ⟨i, a⟩⟩ | ⟨k, ⟨i, a⟩⟩
    · fin_cases k; fin_cases i <;> fin_cases a <;> assumption
    · fin_cases k <;> fin_cases i <;> fin_cases a <;> assumption
  have hpos_sq : 0 < u0 ^ 2 + u1 ^ 2 + 4 * v00 ^ 2 + 4 * v01 ^ 2 + 2 * v10 ^ 2 + 2 * v11 ^ 2 := by
    rcases hnz with h | h | h | h | h | h <;> positivity
  rw [hq]; nlinarith [hdecomp, hY, hC, hD, sq_nonneg ((u0 + u1) + (v10 + v11)),
    sq_nonneg (u0 + u1), sq_nonneg (v10 - v11)]

private noncomputable def witnessVStar : VProfile 1 witnessDim := fun k ↦
  WithLp.toLp 2 (fun p : JointIdx witnessDim ↦
    if k.1 = 0 then (if p.1.1 = 0 then (4 : ℝ) else 1) else (5 / 4 : ℝ))
private noncomputable def witnessMuStar : Fin 2 → ConCod 2 := fun k ↦
  WithLp.toLp 2 (fun q : Fin 2 ↦ if k.1 = 0 ∧ q.1 = 0 then (4 : ℝ) else 0)

private theorem witness_assumption41 : witnessGame.Assumption41 := by
  have hreach0 : witnessGame.toNZDG.reachableStates 0 = {0} := by
    ext x; simp only [NZDG.mem_reachableStates_iff, NZDG.stateTraj_zero, LQGameData.toNZDG_x0,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨fun _ ↦ 0,
      fun _ ↦ (NZDG.mem_jointU_iff _).mpr fun _ ↦ by simp [witnessGame, Set.mem_ofPred_eq], h.symm⟩⟩
  have hreach1 : witnessGame.toNZDG.reachableStates 1 = {x | -2 ≤ x 0 ∧ x 0 ≤ 2} := by
    ext x; simp only [NZDG.mem_reachableStates_iff, Set.mem_ofPred_eq]
    have htraj1 : ∀ u : UProfile 1 witnessDim,
        witnessGame.toNZDG.stateTraj u 1 0 = u 0 ⟨0, 0⟩ + u 0 ⟨1, 0⟩ := fun u ↦ by
      rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, NZDG.stateTraj_succ,
        show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl, NZDG.stateTraj_zero, LQGameData.toNZDG_f]
      simp [witnessGame, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h0 := (NZDG.mem_jointU_iff _).mp (hu 0) 0
      have h1 := (NZDG.mem_jointU_iff _).mp (hu 0) 1
      simp only [witnessGame, LQGameData.toNZDG_U, Set.mem_ofPred_eq, playerVec_apply] at h0 h1
      rw [htraj1]; constructor <;> linarith
    · rintro ⟨hlo, hhi⟩
      refine ⟨fun _ ↦ WithLp.toLp 2 (fun _ ↦ x 0 / 2), fun k ↦ (NZDG.mem_jointU_iff _).mpr ?_, ?_⟩
      · intro i; rw [Subsingleton.elim k 0]
        simp only [witnessGame, LQGameData.toNZDG_U, Set.mem_ofPred_eq, playerVec_apply]
        constructor <;> linarith
      · ext j; rw [Subsingleton.elim j 0, htraj1]; simp
  have hreach_ge : ∀ (k : Fin 2) (x : StateVec 1),
      x ∈ witnessGame.toNZDG.reachableStates k → -2 ≤ x 0 := fun k x hx ↦
    Fin.cases (fun h ↦ by rw [hreach0] at h; rw [Set.mem_singleton_iff.mp h]; simp)
      (fun k' h ↦ by
        rw [Subsingleton.elim k' 0] at h
        exact ((show x ∈ {y : StateVec 1 | -2 ≤ y 0 ∧ y 0 ≤ 2} from hreach1 ▸ h)).1) k hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    refine Fin.cases (by rw [hreach0]; exact convex_singleton 0) (fun k' ↦ by
      rw [Subsingleton.elim k' 0]; change Convex ℝ (witnessGame.toNZDG.reachableStates 1)
      rw [hreach1]; intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      constructor <;> nlinarith) k
  · intro k i x v hx hv; have hxlo := hreach_ge k x hx
    fin_cases i
    · refine ⟨WithLp.toLp 2 (fun _ ↦ v ⟨1, 0⟩), (NZDG.mem_feasibleVSlice_iff _).mpr ?_⟩
      have hv1 : 0 ≤ v ⟨1, 0⟩ := by simpa using (vecNonneg_iff.mp (hv 1 (by decide))) 0
      rw [vecNonneg_iff, vecNonneg_iff]
      exact ⟨fun q ↦ by fin_cases q <;>
        simp [witnessGame, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two] <;>
        linarith, fun ⟨p, a⟩ ↦ by fin_cases p <;> fin_cases a <;> simp [hv1]⟩
    · refine ⟨WithLp.toLp 2 (fun _ ↦ v ⟨0, 0⟩), (NZDG.mem_feasibleVSlice_iff _).mpr ?_⟩
      have hv0 : 0 ≤ v ⟨0, 0⟩ := by simpa using (vecNonneg_iff.mp (hv 0 (by decide))) 0
      rw [vecNonneg_iff, vecNonneg_iff]
      exact ⟨fun q ↦ by fin_cases q <;>
        simp [witnessGame, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two] <;>
        linarith, fun ⟨p, a⟩ ↦ by fin_cases p <;> fin_cases a <;> simp [hv0]⟩
  · intro k i x v _ w₁ hw₁ w₂ hw₂ a b ha hb hab
    rw [NZDG.mem_feasibleVSlice_iff, vecNonneg_iff, vecNonneg_iff] at hw₁ hw₂ ⊢
    have hupd : updatePlayerVec v i (a • w₁ + b • w₂) =
        a • updatePlayerVec v i w₁ + b • updatePlayerVec v i w₂ := by
      ext ⟨p, j⟩; by_cases hp : p = i
      · subst hp; simp
      · simp only [updatePlayerVec_ne _ hp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          ← add_mul, hab, one_mul]
    have hcomb : witnessGame.toNZDG.h k x (updatePlayerVec v i (a • w₁ + b • w₂)) =
        a • witnessGame.toNZDG.h k x (updatePlayerVec v i w₁) +
          b • witnessGame.toNZDG.h k x (updatePlayerVec v i w₂) := by
      ext q; simp only [LQGameData.toNZDG_h, hupd, matVec_add, matVec_smul, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      have h1 : matVec (witnessGame.M k) x q = a * matVec (witnessGame.M k) x q +
          b * matVec (witnessGame.M k) x q := by rw [← add_mul, hab, one_mul]
      have h2 : witnessGame.rVec k q = a * witnessGame.rVec k q +
          b * witnessGame.rVec k q := by rw [← add_mul, hab, one_mul]
      linarith
    exact ⟨fun q ↦ by
        rw [hcomb]; exact add_nonneg (mul_nonneg ha (hw₁.1 q)) (mul_nonneg hb (hw₂.1 q)),
      fun p ↦ by
        rw [hupd]; exact add_nonneg (mul_nonneg ha (hw₁.2 p)) (mul_nonneg hb (hw₂.2 p))⟩
  · intro k i x v _
    let B : ℝ := max (|x 0 + v ⟨1, 0⟩ + 3|) (|x 0 + v ⟨0, 0⟩ + 3|) + 1
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨B, fun w hw ↦ ?_⟩
    rw [NZDG.mem_feasibleVSlice_iff, vecNonneg_iff, vecNonneg_iff] at hw
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hw_nn : 0 ≤ w 0 := by have h := hw.2 ⟨i, 0⟩; fin_cases i <;> simpa using h
    have hw_ub : w 0 ≤ B := by
      fin_cases i
      · have h := hw.1 0
        simp [witnessGame, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two] at h
        linarith [le_abs_self (x 0 + v ⟨1, 0⟩ + 3),
          le_max_left (|x 0 + v ⟨1, 0⟩ + 3|) (|x 0 + v ⟨0, 0⟩ + 3|)]
      · have h := hw.1 1
        simp [witnessGame, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two] at h
        linarith [le_abs_self (x 0 + v ⟨0, 0⟩ + 3),
          le_max_right (|x 0 + v ⟨1, 0⟩ + 3|) (|x 0 + v ⟨0, 0⟩ + 3|)]
    simp [Real.sqrt_sq hw_nn, hw_ub]

/-- **Joint Non-Vacuity Witness for Theorem 4.8 and Assumption 4.1**: there exists a concrete
non-degenerate 2-player LQ open-loop potential difference game (`K = 1`, nonzero `A, B, Q, R, D, L,
M, N, r, d`) simultaneously satisfying `SatisfiesPotentialCond`, `Assumption41`,
`AffineRiccatiData`, `SymmetricRiccatiData`, `(hessianMat S).PosDef`, and having a nontrivial LCP
solution `(vStar, muStar)` (with `vStar ≠ 0`, `muStar ≠ 0`, and `uStar ≠ 0`) that yields an
open-loop Nash equilibrium via `theorem_4_8_lcp_olne`. -/
theorem theorem_4_8_nonvacuity_witness :
    ∃ (G : LQGameData 2 1 1 2 (fun _ ↦ 1) (fun _ ↦ 1))
      (hpot : G.SatisfiesPotentialCond) (_ : G.Assumption41)
      (D : AffineRiccatiData G (G.potentialOCPData hpot))
      (S : SymmetricRiccatiData G (G.potentialOCPData hpot))
      (vStar : VProfile 1 (fun _ ↦ 1)) (muStar : Fin 2 → ConCod 2),
      (hessianMat S).PosDef ∧
      Complementarity.IsLCPSolution (pLCPMat G (G.potentialOCPData hpot) 0)
        (pLCPVec G (G.potentialOCPData hpot) 0 G.x0) (packStageLCP (vStar 0) (muStar 0)) ∧
      Complementarity.IsLCPSolution (lcpMat D) (lcpVec D) (packStackedLCP vStar muStar) ∧
      (∀ k : Fin 1, affineControl D vStar muStar k ∈ G.toNZDG.jointU k) ∧
      vStar ≠ 0 ∧ muStar ≠ 0 ∧ affineControl D vStar muStar ≠ 0 ∧
      G.toNZDG.IsOpenLoopNashEquilibrium (affineControl D vStar muStar) vStar := by
  have hpLCP : Complementarity.IsLCPSolution (pLCPMat witnessGame witnessOCP 0)
      (pLCPVec witnessGame witnessOCP 0 witnessGame.x0)
      (packStageLCP (witnessVStar 0) (witnessMuStar 0)) := by
    rw [isLCPSolution_pLCP_iff, vecComp_iff, vecComp_iff, vecNonneg_iff, vecNonneg_iff,
      vecNonneg_iff, vecNonneg_iff]
    refine ⟨⟨fun ⟨i, a⟩ ↦ ?_, fun ⟨i, a⟩ ↦ by fin_cases i <;> fin_cases a <;> simp [witnessVStar],
      fun ⟨i, a⟩ ↦ ?_⟩, ⟨fun q ↦ ?_, fun q ↦ by fin_cases q <;> simp [witnessMuStar], fun q ↦ ?_⟩⟩
    all_goals first
      | (fin_cases i <;> fin_cases a <;>
          simp [witnessOCP_D, witnessOCP_d, witnessOCP_L, witnessGame, witnessVStar, witnessMuStar,
            Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two]; norm_num)
      | (fin_cases q <;>
          simp [witnessGame, witnessVStar, witnessMuStar, Matrix.mulVec, dotProduct,
            Fintype.sum_sigma, Fin.sum_univ_two] <;> norm_num)
  have hbeta1 : betaSeq witnessAffineRiccati witnessVStar witnessMuStar 1 =
      WithLp.toLp 2 (fun _ ↦ (5 / 2 : ℝ)) := by
    change betaSeq witnessAffineRiccati witnessVStar witnessMuStar (Fin.last 1) = _
    rw [betaSeq_last, stageRHS_def]; ext j; fin_cases j
    simp [witnessOCP_p, witnessOCP_L, witnessGame, witnessVStar, witnessMuStar,
      Matrix.mulVec, dotProduct]; norm_num
  have hx1 : affineStateTraj witnessAffineRiccati witnessVStar witnessMuStar 1 =
      WithLp.toLp 2 (fun _ ↦ (-1 : ℝ)) := by
    change affineStateTraj witnessAffineRiccati witnessVStar witnessMuStar (0 : Fin 1).succ = _
    rw [affineStateTraj_succ, show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl,
      affineStateTraj_zero, Abar_def, Bbar_def,
      show (witnessAffineRiccati.Gamma 0)⁻¹ = _ from witness_five_inv, witness_Smat]
    change _ + matVec _ (betaSeq witnessAffineRiccati witnessVStar witnessMuStar 1) = _
    rw [hbeta1]; ext j; fin_cases j; simp [witnessGame, Matrix.mulVec, dotProduct]; norm_num
  have hLCP : Complementarity.IsLCPSolution (lcpMat witnessAffineRiccati)
      (lcpVec witnessAffineRiccati) (packStackedLCP witnessVStar witnessMuStar) := by
    have hstage1 : Complementarity.IsLCPSolution (pLCPMat witnessGame witnessOCP 1)
        (pLCPVec witnessGame witnessOCP 1
          (affineStateTraj witnessAffineRiccati witnessVStar witnessMuStar 1))
        (packStageLCP (witnessVStar 1) (witnessMuStar 1)) := by
      rw [hx1, isLCPSolution_pLCP_iff, vecComp_iff, vecComp_iff, vecNonneg_iff, vecNonneg_iff,
        vecNonneg_iff, vecNonneg_iff]
      refine ⟨⟨fun ⟨i, a⟩ ↦ ?_,
        fun ⟨i, a⟩ ↦ by fin_cases i <;> fin_cases a <;> simp [witnessVStar] <;> norm_num,
        fun ⟨i, a⟩ ↦ ?_⟩, ⟨fun q ↦ ?_, fun q ↦ by fin_cases q <;> simp [witnessMuStar],
        fun q ↦ by fin_cases q <;> simp [witnessMuStar]⟩⟩
      all_goals first
        | (fin_cases i <;> fin_cases a <;>
            simp [witnessOCP_D, witnessOCP_d, witnessOCP_L, witnessGame, witnessVStar,
              witnessMuStar, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two] <;>
            norm_num)
        | (fin_cases q <;>
            simp [witnessGame, witnessVStar, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
              Fin.sum_univ_two])
    rw [Complementarity.isLCPSolution_iff] at hstage1 ⊢
    exact ⟨fun ⟨k, idx⟩ ↦ by rw [Subsingleton.elim k 0, packStackedLCP_apply]; exact hstage1.1 idx,
      fun ⟨k, idx⟩ ↦ by rw [Subsingleton.elim k 0, lcpMat_mulVec_add_lcpVec]; exact hstage1.2.1 idx,
      fun ⟨k, idx⟩ ↦ by
        rw [Subsingleton.elim k 0, packStackedLCP_apply, lcpMat_mulVec_add_lcpVec]
        exact hstage1.2.2 idx⟩
  have hu0 : affineControl witnessAffineRiccati witnessVStar witnessMuStar 0 =
      WithLp.toLp 2 (fun _ ↦ (-1 / 2 : ℝ)) := by
    rw [affineControl_apply, witnessOCP_R, mat_one_inv, Matrix.one_mul]
    change -(matVec _ (matVec (witnessAffineRiccati.H 1)
      (affineStateTraj witnessAffineRiccati witnessVStar witnessMuStar 1) +
      betaSeq witnessAffineRiccati witnessVStar witnessMuStar 1)) = _
    rw [hx1, hbeta1]; ext ⟨i, a⟩; fin_cases i <;> fin_cases a <;>
      simp [witnessGame, witnessAffineRiccati, Matrix.mulVec, dotProduct] <;> norm_num
  have hu_adm : ∀ k : Fin 1,
      affineControl witnessAffineRiccati witnessVStar witnessMuStar k ∈
        witnessGame.toNZDG.jointU k := fun k ↦ by
    rw [Subsingleton.elim k 0, NZDG.mem_jointU_iff]; intro i; rw [hu0]
    simp only [witnessGame, LQGameData.toNZDG_U, Set.mem_ofPred_eq, playerVec_apply]; norm_num
  have hv_ne : witnessVStar ≠ 0 := fun h ↦ by
    simpa [witnessVStar] using congrFun (congrArg (fun f : VProfile 1 witnessDim ↦ (f 0).ofLp) h)
      ⟨0, 0⟩
  have hmu_ne : witnessMuStar ≠ 0 := fun h ↦ by
    simpa [witnessMuStar] using congrFun (congrArg (fun f : Fin 2 → ConCod 2 ↦ (f 0).ofLp) h) 0
  have hu_ne : affineControl witnessAffineRiccati witnessVStar witnessMuStar ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg (fun f : UProfile 1 witnessDim ↦ (f 0).ofLp) h) ⟨0, 0⟩
    rw [hu0] at h0; norm_num at h0
  exact ⟨witnessGame, witnessGame_potential, witness_assumption41, witnessAffineRiccati,
    witnessSymmRiccati, witnessVStar, witnessMuStar, witness_hessian_posDef, hpLCP, hLCP, hu_adm,
    hv_ne, hmu_ne, hu_ne,
    theorem_4_8_lcp_olne witnessGame witnessGame_potential witnessAffineRiccati
      witnessSymmRiccati witness_hessian_posDef hpLCP hLCP hu_adm⟩

end NonVacuityWitness

end Theorem48

end Papers.arxiv_2011_01674
