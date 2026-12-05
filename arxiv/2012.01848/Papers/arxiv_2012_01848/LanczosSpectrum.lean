module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Schiela, Matthias Stöcklein, Martin
   Weiser, "A Primal-Dual Projection Algorithm for Efficient Constraint Preconditioning",
   arXiv:2012.01848, https://arxiv.org/abs/2012.01848, DOI: https://doi.org/10.1137/20m1380739.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import Mathlib.Analysis.Matrix.Order

/-!
# Preconditioned Conjugate Gradient Lanczos Tridiagonalization and Eigenvalue Enclosure

Algebraic and spectral theory connecting the preconditioned conjugate gradient (PCG) recursion for
$A x = b$ with symmetric positive definite preconditioner $Q_A$ to the symmetric Lanczos
tridiagonalization of the split-preconditioned operator
$\widehat{A} = Q_A^{-1/2} A Q_A^{-1/2}$, formalizing Section 6.1 (lines 1249–1261) of
Schiela–Stöcklein–Weiser:

1. **Guarded PCG state recursion**: iterates `Papers.arxiv_2012_01848.pcgIterate`, residuals
`Papers.arxiv_2012_01848.pcgResidual`,
   preconditioned residuals `Papers.arxiv_2012_01848.pcgPrecondResidual`, search directions
   `Papers.arxiv_2012_01848.pcgDir`, and
   step scalars `Papers.arxiv_2012_01848.pcgAlpha` and `Papers.arxiv_2012_01848.pcgBeta`,
   together with the exact residual invariant
   $r_j = b - A x_j$ and zero-residual solution exactness.
2. **Non-breakdown positivity and CG orthogonality**: under `A.PosDef`, `Q_A.PosDef`, and
   `∀ j ≤ k, r_j ≠ 0`, strict positivity of $\delta_j = r_j^\top z_j$, $\alpha_j$, and $\beta_j$,
   $Q_A^{-1}$-orthogonality of residuals, residual-direction orthogonality, and $A$-conjugacy of
   search directions.
3. **PCG–Lanczos tridiagonal matrix and orthonormal compression**: symmetric tridiagonal matrix
   `Papers.arxiv_2012_01848.cgLanczosMatrix` with positive off-diagonal entries $\sqrt{\beta_i} /
   \alpha_i$,
   sign-alternating normalized residual basis `Papers.arxiv_2012_01848.lanczosBasisMatrix`
   satisfying $V^\top V = I$
   and $V^\top (L^{-1} A L^{-1}) V = T_k$ ($L = Q_A^{1/2}$), positive definiteness of $T_k$, and
   Rayleigh–Ritz eigenvalue enclosure $\sigma(T_k) \subseteq [\lambda_{\min}(Q_A^{-1} A),
   \lambda_{\max}(Q_A^{-1} A)]$, witnessed on a concrete `Fin 3` system.

## Main declarations

- `Papers.arxiv_2012_01848.pcgStepAlpha`, `Papers.arxiv_2012_01848.pcgStepBeta`,
  `Papers.arxiv_2012_01848.pcgStep`, `Papers.arxiv_2012_01848.pcgStep_def`,
  `Papers.arxiv_2012_01848.pcgStateSeq`, `Papers.arxiv_2012_01848.pcgStateSeq_zero`,
  `Papers.arxiv_2012_01848.pcgStateSeq_succ`,
  `Papers.arxiv_2012_01848.pcgIterate`, `Papers.arxiv_2012_01848.pcgIterate_def`,
  `Papers.arxiv_2012_01848.pcgIterate_zero`,
  `Papers.arxiv_2012_01848.pcgResidual`, `Papers.arxiv_2012_01848.pcgResidual_def`,
  `Papers.arxiv_2012_01848.pcgResidual_zero`,
  `Papers.arxiv_2012_01848.pcgPrecondResidual`,
  `Papers.arxiv_2012_01848.pcgPrecondResidual_def`,
  `Papers.arxiv_2012_01848.pcgPrecondResidual_zero`,
  `Papers.arxiv_2012_01848.pcgPrecondResidual_eq`,
  `Papers.arxiv_2012_01848.pcgDir`, `Papers.arxiv_2012_01848.pcgDir_def`,
  `Papers.arxiv_2012_01848.pcgDir_zero`,
  `Papers.arxiv_2012_01848.pcgAlpha`, `Papers.arxiv_2012_01848.pcgAlpha_def`,
  `Papers.arxiv_2012_01848.pcgBeta`, `Papers.arxiv_2012_01848.pcgBeta_def`,
  `Papers.arxiv_2012_01848.pcgIterate_succ`, `Papers.arxiv_2012_01848.pcgResidual_succ`,
  `Papers.arxiv_2012_01848.pcgPrecondResidual_succ`, `Papers.arxiv_2012_01848.pcgDir_succ`,
  `Papers.arxiv_2012_01848.pcgResidual_eq_sub_mulVec`,
  `Papers.arxiv_2012_01848.mulVec_pcgIterate_eq_of_pcgResidual_eq_zero`.
- `Papers.arxiv_2012_01848.cgLanczosMatrix`, `Papers.arxiv_2012_01848.cgLanczosMatrix_def`,
  `Papers.arxiv_2012_01848.cgLanczosMatrix_zero_zero`,
  `Papers.arxiv_2012_01848.cgLanczosMatrix_succ_succ`,
  `Papers.arxiv_2012_01848.cgLanczosMatrix_castSucc_succ`,
  `Papers.arxiv_2012_01848.cgLanczosMatrix_succ_castSucc`,
  `Papers.arxiv_2012_01848.cgLanczosMatrix_eq_zero_of_dist_gt_one`,
  `Papers.arxiv_2012_01848.isSymm_cgLanczosMatrix`,
  `Papers.arxiv_2012_01848.isHermitian_cgLanczosMatrix`.
- `Papers.arxiv_2012_01848.pcgBeta_nonneg`,
  `Papers.arxiv_2012_01848.pcgResidual_dotProduct_pcgPrecondResidual_pos`,
  `Papers.arxiv_2012_01848.pcgResidual_dotProduct_pcgPrecondResidual_eq_zero`,
  `Papers.arxiv_2012_01848.pcgResidual_succ_dotProduct_pcgPrecondResidual_eq_zero`,
  `Papers.arxiv_2012_01848.pcgResidual_dotProduct_pcgDir_eq_zero`,
  `Papers.arxiv_2012_01848.pcgDir_dotProduct_mulVec_eq_zero`,
  `Papers.arxiv_2012_01848.pcgResidual_dotProduct_pcgDir_eq`,
  `Papers.arxiv_2012_01848.pcgDir_ne_zero`, `Papers.arxiv_2012_01848.pcgAlpha_pos`,
  `Papers.arxiv_2012_01848.pcgBeta_pos`.
- `Papers.arxiv_2012_01848.lanczosBasisMatrix`,
  `Papers.arxiv_2012_01848.lanczosBasisMatrix_def`,
  `Papers.arxiv_2012_01848.transpose_lanczosBasisMatrix_apply`,
  `Papers.arxiv_2012_01848.transpose_lanczosBasisMatrix_mul_self`,
  `Papers.arxiv_2012_01848.lanczosBasisMatrix_tridiagonal_eq`,
  `Papers.arxiv_2012_01848.posDef_cgLanczosMatrix`,
  `Papers.arxiv_2012_01848.spectrum_precond_eq_symmPrecond_sqrt`,
  `Papers.arxiv_2012_01848.exists_mem_spectrum_le_of_mem_spectrum_cgLanczosMatrix`,
  `Papers.arxiv_2012_01848.spectrum_cgLanczosMatrix_subset_Icc`,
  `Papers.arxiv_2012_01848.lanczosSpectrum_fin_three_witness`.

## Source correspondence

Read against `paper_arxiv.tex`, Section 6.1 (lines 1249–1261):
- PCG recursion and Lanczos tridiagonal matrix $T_k$ (lines 1250–1259):
  `Papers.arxiv_2012_01848.pcgStateSeq`, `Papers.arxiv_2012_01848.pcgIterate`,
  `Papers.arxiv_2012_01848.pcgResidual`, `Papers.arxiv_2012_01848.pcgPrecondResidual`,
  `Papers.arxiv_2012_01848.pcgDir`, `Papers.arxiv_2012_01848.pcgAlpha`,
  `Papers.arxiv_2012_01848.pcgBeta`, `Papers.arxiv_2012_01848.cgLanczosMatrix`,
  `Papers.arxiv_2012_01848.lanczosBasisMatrix`,
  `Papers.arxiv_2012_01848.transpose_lanczosBasisMatrix_mul_self`,
  `Papers.arxiv_2012_01848.lanczosBasisMatrix_tridiagonal_eq`,
  `Papers.arxiv_2012_01848.posDef_cgLanczosMatrix`.
- Eigenvalue enclosure of $T_k$ inside the spectrum of $Q_A^{-1} A$ (lines 1259–1261):
  `Papers.arxiv_2012_01848.spectrum_precond_eq_symmPrecond_sqrt`,
  `Papers.arxiv_2012_01848.exists_mem_spectrum_le_of_mem_spectrum_cgLanczosMatrix`,
  `Papers.arxiv_2012_01848.spectrum_cgLanczosMatrix_subset_Icc`,
  `Papers.arxiv_2012_01848.lanczosSpectrum_fin_three_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_01848

open Matrix

open scoped MatrixOrder ComplexOrder

section PCGRecursion

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Guarded single-step PCG step-size functional `(r ⬝ᵥ z) / (d ⬝ᵥ (A *ᵥ d))`. -/
noncomputable def pcgStepAlpha (A : Matrix n n ℝ) (r z d : n → ℝ) : ℝ :=
  if d ⬝ᵥ (A *ᵥ d) = 0 then 0 else (r ⬝ᵥ z) / (d ⬝ᵥ (A *ᵥ d))

/-- Guarded single-step PCG Fletcher–Reeves functional `(r' ⬝ᵥ z') / (r ⬝ᵥ z)`. -/
noncomputable def pcgStepBeta (r z r' z' : n → ℝ) : ℝ :=
  if r ⬝ᵥ z = 0 then 0 else (r' ⬝ᵥ z') / (r ⬝ᵥ z)

/-- Single-step state transition `(x, r, z, d) ↦ (x', r', z', d')` of preconditioned conjugate
gradient. -/
noncomputable def pcgStep (A Q_A : Matrix n n ℝ)
    (st : (n → ℝ) × (n → ℝ) × (n → ℝ) × (n → ℝ)) :
    (n → ℝ) × (n → ℝ) × (n → ℝ) × (n → ℝ) :=
  let α := pcgStepAlpha A st.2.1 st.2.2.1 st.2.2.2
  let r' := st.2.1 - α • (A *ᵥ st.2.2.2)
  let z' := Q_A⁻¹ *ᵥ r'
  (st.1 + α • st.2.2.2, r', z', z' + pcgStepBeta st.2.1 st.2.2.1 r' z' • st.2.2.2)

theorem pcgStep_def (A Q_A : Matrix n n ℝ)
    (st : (n → ℝ) × (n → ℝ) × (n → ℝ) × (n → ℝ)) :
    pcgStep A Q_A st =
      let x := st.1
      let r := st.2.1
      let z := st.2.2.1
      let d := st.2.2.2
      let δ := r ⬝ᵥ z
      let denom := d ⬝ᵥ (A *ᵥ d)
      let α := if denom = 0 then 0 else δ / denom
      let x' := x + α • d
      let r' := r - α • (A *ᵥ d)
      let z' := Q_A⁻¹ *ᵥ r'
      let β := if δ = 0 then 0 else (r' ⬝ᵥ z') / δ
      let d' := z' + β • d
      (x', r', z', d') := by
  dsimp only [pcgStep, pcgStepAlpha, pcgStepBeta]

/-- Combined state sequence `(x_k, r_k, z_k, d_k)` of the preconditioned conjugate gradient
algorithm for `A *ᵥ x = b` with preconditioner `Q_A` and initial iterate `x₀`, using
division-by-zero guards on the step scalars. -/
noncomputable def pcgStateSeq (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) :
    ℕ → (n → ℝ) × (n → ℝ) × (n → ℝ) × (n → ℝ)
  | 0 =>
    let r₀ := b - A *ᵥ x₀
    let z₀ := Q_A⁻¹ *ᵥ r₀
    (x₀, r₀, z₀, z₀)
  | k + 1 => pcgStep A Q_A (pcgStateSeq A Q_A b x₀ k)

@[simp, grind =]
theorem pcgStateSeq_zero (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) :
    pcgStateSeq A Q_A b x₀ 0 =
      (x₀, b - A *ᵥ x₀, Q_A⁻¹ *ᵥ (b - A *ᵥ x₀), Q_A⁻¹ *ᵥ (b - A *ᵥ x₀)) := by
  dsimp only [pcgStateSeq]

theorem pcgStateSeq_succ (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    pcgStateSeq A Q_A b x₀ (k + 1) = pcgStep A Q_A (pcgStateSeq A Q_A b x₀ k) := by
  dsimp only [pcgStateSeq]

/-- The `k`-th PCG iterate vector `x_k`. -/
noncomputable def pcgIterate (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) : n → ℝ :=
  (pcgStateSeq A Q_A b x₀ k).1

theorem pcgIterate_def (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    pcgIterate A Q_A b x₀ k = (pcgStateSeq A Q_A b x₀ k).1 := rfl

/-- The `k`-th PCG residual vector `r_k`. -/
noncomputable def pcgResidual (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) : n → ℝ :=
  (pcgStateSeq A Q_A b x₀ k).2.1

theorem pcgResidual_def (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    pcgResidual A Q_A b x₀ k = (pcgStateSeq A Q_A b x₀ k).2.1 := rfl

/-- The `k`-th PCG preconditioned residual vector `z_k = Q_A⁻¹ *ᵥ r_k`. -/
noncomputable def pcgPrecondResidual (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) : n → ℝ :=
  (pcgStateSeq A Q_A b x₀ k).2.2.1

theorem pcgPrecondResidual_def (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    pcgPrecondResidual A Q_A b x₀ k = (pcgStateSeq A Q_A b x₀ k).2.2.1 := rfl

/-- The `k`-th PCG search direction vector `d_k`. -/
noncomputable def pcgDir (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) : n → ℝ :=
  (pcgStateSeq A Q_A b x₀ k).2.2.2

theorem pcgDir_def (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    pcgDir A Q_A b x₀ k = (pcgStateSeq A Q_A b x₀ k).2.2.2 := rfl

/-- The `k`-th PCG step length scalar `α_k = (r_k ⬝ᵥ z_k) / (d_k ⬝ᵥ (A *ᵥ d_k))`, guarded at `0`. -/
noncomputable def pcgAlpha (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) : ℝ :=
  pcgStepAlpha A (pcgResidual A Q_A b x₀ k) (pcgPrecondResidual A Q_A b x₀ k)
    (pcgDir A Q_A b x₀ k)

theorem pcgAlpha_def (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    pcgAlpha A Q_A b x₀ k =
      if pcgDir A Q_A b x₀ k ⬝ᵥ (A *ᵥ pcgDir A Q_A b x₀ k) = 0 then 0
      else (pcgResidual A Q_A b x₀ k ⬝ᵥ pcgPrecondResidual A Q_A b x₀ k) /
        (pcgDir A Q_A b x₀ k ⬝ᵥ (A *ᵥ pcgDir A Q_A b x₀ k)) := by
  dsimp only [pcgAlpha, pcgStepAlpha]

/-- The `k`-th PCG Fletcher–Reeves conjugacy scalar
`β_k = (r_{k+1} ⬝ᵥ z_{k+1}) / (r_k ⬝ᵥ z_k)`, guarded at `0`. -/
noncomputable def pcgBeta (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) : ℝ :=
  pcgStepBeta (pcgResidual A Q_A b x₀ k) (pcgPrecondResidual A Q_A b x₀ k)
    (pcgResidual A Q_A b x₀ (k + 1)) (pcgPrecondResidual A Q_A b x₀ (k + 1))

theorem pcgBeta_def (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    pcgBeta A Q_A b x₀ k =
      if pcgResidual A Q_A b x₀ k ⬝ᵥ pcgPrecondResidual A Q_A b x₀ k = 0 then 0
      else (pcgResidual A Q_A b x₀ (k + 1) ⬝ᵥ pcgPrecondResidual A Q_A b x₀ (k + 1)) /
        (pcgResidual A Q_A b x₀ k ⬝ᵥ pcgPrecondResidual A Q_A b x₀ k) := by
  dsimp only [pcgBeta, pcgStepBeta]

@[simp, grind =]
theorem pcgIterate_zero (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) :
    pcgIterate A Q_A b x₀ 0 = x₀ := by
  rw [pcgIterate_def, pcgStateSeq_zero]

@[simp, grind =]
theorem pcgResidual_zero (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) :
    pcgResidual A Q_A b x₀ 0 = b - A *ᵥ x₀ := by
  rw [pcgResidual_def, pcgStateSeq_zero]

@[simp, grind =]
theorem pcgPrecondResidual_zero (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) :
    pcgPrecondResidual A Q_A b x₀ 0 = Q_A⁻¹ *ᵥ (b - A *ᵥ x₀) := by
  rw [pcgPrecondResidual_def, pcgStateSeq_zero]

@[simp, grind =]
theorem pcgDir_zero (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) :
    pcgDir A Q_A b x₀ 0 = Q_A⁻¹ *ᵥ (b - A *ᵥ x₀) := by
  rw [pcgDir_def, pcgStateSeq_zero]

@[simp, grind =]
theorem pcgIterate_succ (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    pcgIterate A Q_A b x₀ (k + 1) =
      pcgIterate A Q_A b x₀ k + pcgAlpha A Q_A b x₀ k • pcgDir A Q_A b x₀ k := by
  rw [pcgIterate_def, pcgStateSeq_succ, pcgAlpha, pcgIterate_def, pcgResidual_def,
    pcgPrecondResidual_def, pcgDir_def]
  dsimp only [pcgStep]

@[simp, grind =]
theorem pcgResidual_succ (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    pcgResidual A Q_A b x₀ (k + 1) =
      pcgResidual A Q_A b x₀ k - pcgAlpha A Q_A b x₀ k • (A *ᵥ pcgDir A Q_A b x₀ k) := by
  rw [pcgResidual_def, pcgStateSeq_succ, pcgAlpha, pcgResidual_def, pcgPrecondResidual_def,
    pcgDir_def]
  dsimp only [pcgStep]

@[simp, grind =]
theorem pcgPrecondResidual_succ (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    pcgPrecondResidual A Q_A b x₀ (k + 1) =
      Q_A⁻¹ *ᵥ pcgResidual A Q_A b x₀ (k + 1) := by
  rw [pcgPrecondResidual_def, pcgResidual_def, pcgStateSeq_succ]
  dsimp only [pcgStep]

/-- At every step `k`, `pcgPrecondResidual` equals `Q_A⁻¹ *ᵥ pcgResidual`. -/
theorem pcgPrecondResidual_eq (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    pcgPrecondResidual A Q_A b x₀ k = Q_A⁻¹ *ᵥ pcgResidual A Q_A b x₀ k := by
  cases k
  · rw [pcgPrecondResidual_zero, pcgResidual_zero]
  · exact pcgPrecondResidual_succ A Q_A b x₀ _

@[simp, grind =]
theorem pcgDir_succ (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    pcgDir A Q_A b x₀ (k + 1) =
      pcgPrecondResidual A Q_A b x₀ (k + 1) + pcgBeta A Q_A b x₀ k • pcgDir A Q_A b x₀ k := by
  rw [pcgBeta, pcgDir_def, pcgDir_def, pcgPrecondResidual_def, pcgPrecondResidual_def,
    pcgResidual_def, pcgResidual_def, pcgStateSeq_succ]
  dsimp only [pcgStep]

/-- Exact residual invariant `r_j = b - A *ᵥ x_j` for every PCG step `j`. -/
theorem pcgResidual_eq_sub_mulVec (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (j : ℕ) :
    pcgResidual A Q_A b x₀ j = b - A *ᵥ pcgIterate A Q_A b x₀ j := by
  induction j with
  | zero => rw [pcgResidual_zero, pcgIterate_zero]
  | succ j ih =>
    rw [pcgResidual_succ, ih, pcgIterate_succ, mulVec_add, mulVec_smul, sub_sub]

/-- When the `j`-th PCG residual vanishes, the `j`-th iterate solves `A *ᵥ x_j = b`. -/
theorem mulVec_pcgIterate_eq_of_pcgResidual_eq_zero {A Q_A : Matrix n n ℝ} {b x₀ : n → ℝ} {j : ℕ}
    (hr : pcgResidual A Q_A b x₀ j = 0) :
    A *ᵥ pcgIterate A Q_A b x₀ j = b := by
  rw [pcgResidual_eq_sub_mulVec] at hr
  exact (sub_eq_zero.mp hr).symm

end PCGRecursion

section LanczosTridiagonalDef

/-- Symmetric `(k + 1) × (k + 1)` Lanczos tridiagonal matrix constructed from PCG scalars `α` and
`β`, with diagonal entries `1 / α_0` and `1 / α_{i+1} + β_i / α_i` and off-diagonal entries
`√β_i / α_i`. -/
noncomputable def cgLanczosMatrix (k : ℕ) (α β : ℕ → ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.val = j.val then
      if i.val = 0 then (α 0)⁻¹ else (α i.val)⁻¹ + β (i.val - 1) / α (i.val - 1)
    else if i.val + 1 = j.val then
      Real.sqrt (β i.val) / α i.val
    else if j.val + 1 = i.val then
      Real.sqrt (β j.val) / α j.val
    else 0

theorem cgLanczosMatrix_def (k : ℕ) (α β : ℕ → ℝ) (i j : Fin (k + 1)) :
    cgLanczosMatrix k α β i j =
      if i.val = j.val then
        if i.val = 0 then (α 0)⁻¹ else (α i.val)⁻¹ + β (i.val - 1) / α (i.val - 1)
      else if i.val + 1 = j.val then
        Real.sqrt (β i.val) / α i.val
      else if j.val + 1 = i.val then
        Real.sqrt (β j.val) / α j.val
      else 0 := rfl

@[simp, grind =]
theorem cgLanczosMatrix_zero_zero (k : ℕ) (α β : ℕ → ℝ) :
    cgLanczosMatrix k α β 0 0 = (α 0)⁻¹ := by
  simp [cgLanczosMatrix_def]

@[simp, grind =]
theorem cgLanczosMatrix_succ_succ {k : ℕ} (α β : ℕ → ℝ) (i : Fin k) :
    cgLanczosMatrix k α β i.succ i.succ = (α (i.val + 1))⁻¹ + β i.val / α i.val := by
  simp [cgLanczosMatrix_def]

@[simp, grind =]
theorem cgLanczosMatrix_castSucc_succ {k : ℕ} (α β : ℕ → ℝ) (i : Fin k) :
    cgLanczosMatrix k α β i.castSucc i.succ = Real.sqrt (β i.val) / α i.val := by
  rw [cgLanczosMatrix_def]
  simp [Fin.val_castSucc, Fin.val_succ]

@[simp, grind =]
theorem cgLanczosMatrix_succ_castSucc {k : ℕ} (α β : ℕ → ℝ) (i : Fin k) :
    cgLanczosMatrix k α β i.succ i.castSucc = Real.sqrt (β i.val) / α i.val := by
  rw [cgLanczosMatrix_def]
  have hne2 : i.val + 1 + 1 ≠ i.val := by omega
  simp [Fin.val_castSucc, Fin.val_succ, hne2]

/-- Entries of `Papers.arxiv_2012_01848.cgLanczosMatrix` strictly outside the tridiagonal band
vanish. -/
theorem cgLanczosMatrix_eq_zero_of_dist_gt_one {k : ℕ} (α β : ℕ → ℝ) {i j : Fin (k + 1)}
    (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    cgLanczosMatrix k α β i j = 0 := by
  rw [cgLanczosMatrix_def]
  have h1 : i.val ≠ j.val := by omega
  have h2 : i.val + 1 ≠ j.val := by omega
  have h3 : j.val + 1 ≠ i.val := by omega
  simp [h1, h2, h3]

/-- `Papers.arxiv_2012_01848.cgLanczosMatrix` is unconditionally symmetric. -/
theorem isSymm_cgLanczosMatrix (k : ℕ) (α β : ℕ → ℝ) :
    (cgLanczosMatrix k α β).IsSymm := by
  ext i j
  rw [transpose_apply, cgLanczosMatrix_def, cgLanczosMatrix_def]
  by_cases hij : j.val = i.val
  · simp [hij]
  · have hji : i.val ≠ j.val := Ne.symm hij
    by_cases h1 : j.val + 1 = i.val
    · have h2 : i.val + 1 ≠ j.val := by omega
      simp [hij, hji, h1, h2]
    · by_cases h2 : i.val + 1 = j.val
      · simp [hij, hji, h1, h2]
      · simp [hij, hji, h1, h2]

/-- `Papers.arxiv_2012_01848.cgLanczosMatrix` is unconditionally Hermitian over `ℝ`. -/
theorem isHermitian_cgLanczosMatrix (k : ℕ) (α β : ℕ → ℝ) :
    (cgLanczosMatrix k α β).IsHermitian :=
  isSymm_cgLanczosMatrix k α β

end LanczosTridiagonalDef

section PCGOrthogonalityAndLanczos

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma transpose_mul_apply_eq_dotProduct {p q : Type*} (M : Matrix n p ℝ)
    (N : Matrix n q ℝ) (i : p) (j : q) :
    (Mᵀ * N) i j = Mᵀ i ⬝ᵥ Nᵀ j := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct]

omit [DecidableEq n] in
private lemma transpose_mul_mul_apply_eq_dotProduct {p q : Type*} (M : Matrix n p ℝ)
    (B : Matrix n n ℝ) (N : Matrix n q ℝ) (i : p) (j : q) :
    (Mᵀ * B * N) i j = Mᵀ i ⬝ᵥ (B *ᵥ Nᵀ j) := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, transpose_apply, mulVec, dotProduct]

private lemma div_sqrt_self {x : ℝ} (hx : 0 ≤ x) : x / Real.sqrt x = Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · rw [div_eq_iff (Real.sqrt_pos.mpr hpos).ne', Real.mul_self_sqrt hx]

private lemma posDef_inv_of_posDef {M : Matrix n n ℝ} (hM : M.PosDef) : M⁻¹.PosDef := by
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM.isUnit
  have hsymm : M⁻¹.IsSymm := by
    have h1 : Mᵀ = M := hM.isHermitian
    rw [IsSymm, transpose_nonsing_inv, h1]
  have hconj : M⁻¹ * M * (M⁻¹)ᴴ = M⁻¹ := by
    have hct : (M⁻¹)ᴴ = M⁻¹ := hsymm
    rw [hct, nonsing_inv_mul M hdet, Matrix.one_mul]
  rw [← hconj]
  exact posDef_symmPrecond hM hM.isUnit

omit [DecidableEq n] in
private lemma dotProduct_mulVec_pos_of_posDef {M : Matrix n n ℝ} (hM : M.PosDef) {v : n → ℝ}
    (hv : v ≠ 0) : 0 < v ⬝ᵥ (M *ᵥ v) := by
  have h := hM.dotProduct_mulVec_pos hv
  rwa [star_trivial] at h

omit [DecidableEq n] in
private lemma dotProduct_mulVec_nonneg_of_posDef {M : Matrix n n ℝ} (hM : M.PosDef) (v : n → ℝ) :
    0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  have h := hM.posSemidef.dotProduct_mulVec_nonneg v
  rwa [star_trivial] at h

omit [DecidableEq n] in
private lemma dotProduct_mulVec_comm_of_isHermitian {M : Matrix n n ℝ} (hM : M.IsHermitian)
    (u v : n → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  have hsymm : Mᵀ = M := hM
  rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, dotProduct_comm]

/-- For positive definite `Q_A`, every PCG scalar `β_j` is nonnegative regardless of breakdown. -/
theorem pcgBeta_nonneg {A Q_A : Matrix n n ℝ} (hQA : Q_A.PosDef) (b x₀ : n → ℝ) (j : ℕ) :
    0 ≤ pcgBeta A Q_A b x₀ j := by
  have hQAinv : Q_A⁻¹.PosDef := posDef_inv_of_posDef hQA
  rw [pcgBeta_def]
  split_ifs with h0
  · exact le_rfl
  · refine div_nonneg ?_ ?_
    · rw [pcgPrecondResidual_eq]
      exact dotProduct_mulVec_nonneg_of_posDef hQAinv _
    · rw [pcgPrecondResidual_eq]
      exact dotProduct_mulVec_nonneg_of_posDef hQAinv _

private def pcgInvProp (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (m : ℕ) : Prop :=
  (∀ i j, i < j → j ≤ m → pcgResidual A Q_A b x₀ j ⬝ᵥ pcgPrecondResidual A Q_A b x₀ i = 0) ∧
  (∀ i j, i < j → j ≤ m → pcgResidual A Q_A b x₀ j ⬝ᵥ pcgDir A Q_A b x₀ i = 0) ∧
  (∀ i j, i < j → j ≤ m → pcgDir A Q_A b x₀ j ⬝ᵥ (A *ᵥ pcgDir A Q_A b x₀ i) = 0) ∧
  (∀ j ≤ m, pcgResidual A Q_A b x₀ j ⬝ᵥ pcgDir A Q_A b x₀ j =
      pcgResidual A Q_A b x₀ j ⬝ᵥ pcgPrecondResidual A Q_A b x₀ j)

private lemma pcg_step_consequences {A Q_A : Matrix n n ℝ} (hA : A.PosDef) (hQA : Q_A.PosDef)
    {b x₀ : n → ℝ} {m : ℕ} (hinv : pcgInvProp A Q_A b x₀ m)
    (hr : ∀ j ≤ m, pcgResidual A Q_A b x₀ j ≠ 0) :
    (∀ j ≤ m, 0 < pcgResidual A Q_A b x₀ j ⬝ᵥ pcgPrecondResidual A Q_A b x₀ j) ∧
    (∀ j ≤ m, pcgDir A Q_A b x₀ j ≠ 0) ∧
    (∀ j ≤ m, 0 < pcgAlpha A Q_A b x₀ j) ∧
    (∀ i ≤ m, pcgResidual A Q_A b x₀ (m + 1) ⬝ᵥ pcgDir A Q_A b x₀ i = 0) ∧
    (∀ i ≤ m, pcgResidual A Q_A b x₀ (m + 1) ⬝ᵥ pcgPrecondResidual A Q_A b x₀ i = 0) ∧
    (pcgResidual A Q_A b x₀ (m + 1) ⬝ᵥ pcgDir A Q_A b x₀ (m + 1) =
      pcgResidual A Q_A b x₀ (m + 1) ⬝ᵥ pcgPrecondResidual A Q_A b x₀ (m + 1)) ∧
    (∀ i ≤ m, pcgDir A Q_A b x₀ (m + 1) ⬝ᵥ (A *ᵥ pcgDir A Q_A b x₀ i) = 0) := by
  have hQAinv : Q_A⁻¹.PosDef := posDef_inv_of_posDef hQA
  have hδ_pos : ∀ j ≤ m, 0 < pcgResidual A Q_A b x₀ j ⬝ᵥ pcgPrecondResidual A Q_A b x₀ j :=
    fun j hj ↦ by
      rw [pcgPrecondResidual_eq]
      exact dotProduct_mulVec_pos_of_posDef hQAinv (hr j hj)
  have hd_ne : ∀ j ≤ m, pcgDir A Q_A b x₀ j ≠ 0 := fun j hj h0 ↦ by
    have hpos := hδ_pos j hj
    rw [← hinv.2.2.2 j hj, h0, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hdAd_pos : ∀ j ≤ m, 0 < pcgDir A Q_A b x₀ j ⬝ᵥ (A *ᵥ pcgDir A Q_A b x₀ j) :=
    fun j hj ↦ dotProduct_mulVec_pos_of_posDef hA (hd_ne j hj)
  have hα_eq : ∀ j ≤ m, pcgAlpha A Q_A b x₀ j =
      (pcgResidual A Q_A b x₀ j ⬝ᵥ pcgPrecondResidual A Q_A b x₀ j) /
        (pcgDir A Q_A b x₀ j ⬝ᵥ (A *ᵥ pcgDir A Q_A b x₀ j)) := fun j hj ↦ by
    rw [pcgAlpha_def, ite_eq_right (hdAd_pos j hj).ne']
  have hα_pos : ∀ j ≤ m, 0 < pcgAlpha A Q_A b x₀ j := fun j hj ↦ by
    rw [hα_eq j hj]; exact div_pos (hδ_pos j hj) (hdAd_pos j hj)
  have hrd_next : ∀ i ≤ m, pcgResidual A Q_A b x₀ (m + 1) ⬝ᵥ pcgDir A Q_A b x₀ i = 0 := by
    intro i hi
    rw [pcgResidual_succ, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_comm (A *ᵥ pcgDir A Q_A b x₀ m) (pcgDir A Q_A b x₀ i),
      dotProduct_mulVec_comm_of_isHermitian hA.isHermitian (pcgDir A Q_A b x₀ i)]
    rcases eq_or_lt_of_le hi with rfl | hilt
    · rw [hinv.2.2.2 i le_rfl, hα_eq i le_rfl, div_mul_cancel₀ _ (hdAd_pos i le_rfl).ne', sub_self]
    · rw [hinv.2.1 i m hilt le_rfl, hinv.2.2.1 i m hilt le_rfl, mul_zero, sub_zero]
  have hrz_next : ∀ i ≤ m, pcgResidual A Q_A b x₀ (m + 1) ⬝ᵥ pcgPrecondResidual A Q_A b x₀ i = 0 :=
    fun i hi ↦ by
      induction i with
      | zero =>
        rw [pcgPrecondResidual_zero, ← pcgDir_zero]
        exact hrd_next 0 (Nat.zero_le m)
      | succ s ih =>
        have hdir := pcgDir_succ A Q_A b x₀ s
        have hz_eq : pcgPrecondResidual A Q_A b x₀ (s + 1) =
            pcgDir A Q_A b x₀ (s + 1) - pcgBeta A Q_A b x₀ s • pcgDir A Q_A b x₀ s :=
          eq_sub_of_add_eq hdir.symm
        rw [hz_eq, dotProduct_sub, dotProduct_smul, smul_eq_mul, hrd_next (s + 1) hi,
          hrd_next s (Nat.le_of_succ_le hi), mul_zero, sub_zero]
  have hrd_self_next : pcgResidual A Q_A b x₀ (m + 1) ⬝ᵥ pcgDir A Q_A b x₀ (m + 1) =
      pcgResidual A Q_A b x₀ (m + 1) ⬝ᵥ pcgPrecondResidual A Q_A b x₀ (m + 1) := by
    rw [pcgDir_succ, dotProduct_add, dotProduct_smul, smul_eq_mul, hrd_next m le_rfl, mul_zero,
      add_zero]
  have hdAd_next : ∀ i ≤ m, pcgDir A Q_A b x₀ (m + 1) ⬝ᵥ (A *ᵥ pcgDir A Q_A b x₀ i) = 0 := by
    intro i hi
    have hAdi : A *ᵥ pcgDir A Q_A b x₀ i =
        (pcgAlpha A Q_A b x₀ i)⁻¹ •
          (pcgResidual A Q_A b x₀ i - pcgResidual A Q_A b x₀ (i + 1)) := by
      have hsub : pcgAlpha A Q_A b x₀ i • (A *ᵥ pcgDir A Q_A b x₀ i) =
          pcgResidual A Q_A b x₀ i - pcgResidual A Q_A b x₀ (i + 1) := by
        rw [pcgResidual_succ]; abel
      rw [← hsub, inv_smul_smul₀ (hα_pos i hi).ne']
    have hzr_comm : ∀ a c, pcgPrecondResidual A Q_A b x₀ a ⬝ᵥ pcgResidual A Q_A b x₀ c =
        pcgResidual A Q_A b x₀ c ⬝ᵥ pcgPrecondResidual A Q_A b x₀ a := fun a c ↦
      dotProduct_comm _ _
    have hrz_symm : ∀ a c, pcgResidual A Q_A b x₀ a ⬝ᵥ pcgPrecondResidual A Q_A b x₀ c =
        pcgResidual A Q_A b x₀ c ⬝ᵥ pcgPrecondResidual A Q_A b x₀ a := fun a c ↦ by
      rw [pcgPrecondResidual_eq A Q_A b x₀ c,
        dotProduct_mulVec_comm_of_isHermitian hQAinv.isHermitian, ← pcgPrecondResidual_eq]
    have hz_term : pcgPrecondResidual A Q_A b x₀ (m + 1) ⬝ᵥ (A *ᵥ pcgDir A Q_A b x₀ i) =
        (pcgAlpha A Q_A b x₀ i)⁻¹ *
          (-pcgResidual A Q_A b x₀ (i + 1) ⬝ᵥ pcgPrecondResidual A Q_A b x₀ (m + 1)) := by
      rw [hAdi, dotProduct_smul, smul_eq_mul, dotProduct_sub, hzr_comm, hzr_comm,
        hrz_symm i (m + 1), hrz_next i hi, zero_sub, neg_dotProduct]
    rw [pcgDir_succ, add_dotProduct, smul_dotProduct, smul_eq_mul, hz_term]
    rcases eq_or_lt_of_le hi with rfl | hilt
    · have hβ_eq : pcgBeta A Q_A b x₀ i =
          (pcgResidual A Q_A b x₀ (i + 1) ⬝ᵥ pcgPrecondResidual A Q_A b x₀ (i + 1)) /
            (pcgResidual A Q_A b x₀ i ⬝ᵥ pcgPrecondResidual A Q_A b x₀ i) := by
        rw [pcgBeta_def, ite_eq_right (hδ_pos i le_rfl).ne']
      have hdAd_i : pcgDir A Q_A b x₀ i ⬝ᵥ (A *ᵥ pcgDir A Q_A b x₀ i) =
          (pcgResidual A Q_A b x₀ i ⬝ᵥ pcgPrecondResidual A Q_A b x₀ i) /
            pcgAlpha A Q_A b x₀ i := by
        rw [hα_eq i le_rfl, div_div_cancel₀ (hδ_pos i le_rfl).ne']
      rw [hβ_eq, hdAd_i, neg_dotProduct]
      have hδne := (hδ_pos i le_rfl).ne'
      rw [div_mul_div_cancel₀ hδne, inv_mul_eq_div, neg_div, neg_add_cancel]
    · rw [neg_dotProduct, hrz_symm (i + 1) (m + 1), hrz_next (i + 1) hilt, neg_zero, mul_zero,
        zero_add, hinv.2.2.1 i m hilt le_rfl, mul_zero]
  exact ⟨hδ_pos, hd_ne, hα_pos, hrd_next, hrz_next, hrd_self_next, hdAd_next⟩

private lemma pcgInvProp_of_nonbreakdown {A Q_A : Matrix n n ℝ} (hA : A.PosDef) (hQA : Q_A.PosDef)
    {b x₀ : n → ℝ} {k : ℕ} (hr : ∀ j ≤ k, pcgResidual A Q_A b x₀ j ≠ 0) :
    pcgInvProp A Q_A b x₀ k := by
  induction k with
  | zero =>
    refine ⟨fun _ _ hij hj ↦ by omega, fun _ _ hij hj ↦ by omega,
      fun _ _ hij hj ↦ by omega, fun j hj ↦ ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rw [pcgDir_zero, pcgPrecondResidual_zero]
  | succ m ih =>
    have hrm : ∀ j ≤ m, pcgResidual A Q_A b x₀ j ≠ 0 := fun j hj ↦ hr j (Nat.le_succ_of_le hj)
    have hinvm := ih hrm
    have hstep := pcg_step_consequences hA hQA hinvm hrm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij hj
      rcases eq_or_lt_of_le hj with rfl | hjlt
      · exact hstep.2.2.2.2.1 i (Nat.le_of_lt_succ hij)
      · exact hinvm.1 i j hij (Nat.le_of_lt_succ hjlt)
    · intro i j hij hj
      rcases eq_or_lt_of_le hj with rfl | hjlt
      · exact hstep.2.2.2.1 i (Nat.le_of_lt_succ hij)
      · exact hinvm.2.1 i j hij (Nat.le_of_lt_succ hjlt)
    · intro i j hij hj
      rcases eq_or_lt_of_le hj with rfl | hjlt
      · exact hstep.2.2.2.2.2.2 i (Nat.le_of_lt_succ hij)
      · exact hinvm.2.2.1 i j hij (Nat.le_of_lt_succ hjlt)
    · intro j hj
      rcases eq_or_lt_of_le hj with rfl | hjlt
      · exact hstep.2.2.2.2.2.1
      · exact hinvm.2.2.2 j (Nat.le_of_lt_succ hjlt)

/-- Strict positivity of `r_j ⬝ᵥ z_j` up to step `k` under PCG non-breakdown. -/
theorem pcgResidual_dotProduct_pcgPrecondResidual_pos {A Q_A : Matrix n n ℝ} (hA : A.PosDef)
    (hQA : Q_A.PosDef) {b x₀ : n → ℝ} {k : ℕ} (hr : ∀ j ≤ k, pcgResidual A Q_A b x₀ j ≠ 0)
    {j : ℕ} (hj : j ≤ k) :
    0 < pcgResidual A Q_A b x₀ j ⬝ᵥ pcgPrecondResidual A Q_A b x₀ j :=
  (pcg_step_consequences hA hQA (pcgInvProp_of_nonbreakdown hA hQA hr) hr).1 j hj

/-- Residual `Q_A⁻¹`-orthogonality `r_j ⬝ᵥ z_i = 0` for `i < j ≤ k`. -/
theorem pcgResidual_dotProduct_pcgPrecondResidual_eq_zero {A Q_A : Matrix n n ℝ} (hA : A.PosDef)
    (hQA : Q_A.PosDef) {b x₀ : n → ℝ} {k : ℕ} (hr : ∀ j ≤ k, pcgResidual A Q_A b x₀ j ≠ 0)
    {i j : ℕ} (hij : i < j) (hj : j ≤ k) :
    pcgResidual A Q_A b x₀ j ⬝ᵥ pcgPrecondResidual A Q_A b x₀ i = 0 :=
  (pcgInvProp_of_nonbreakdown hA hQA hr).1 i j hij hj

/-- One-step-ahead residual `Q_A⁻¹`-orthogonality `r_{k+1} ⬝ᵥ z_i = 0` for all `i ≤ k`. -/
theorem pcgResidual_succ_dotProduct_pcgPrecondResidual_eq_zero {A Q_A : Matrix n n ℝ}
    (hA : A.PosDef) (hQA : Q_A.PosDef) {b x₀ : n → ℝ} {k : ℕ}
    (hr : ∀ j ≤ k, pcgResidual A Q_A b x₀ j ≠ 0) {i : ℕ} (hi : i ≤ k) :
    pcgResidual A Q_A b x₀ (k + 1) ⬝ᵥ pcgPrecondResidual A Q_A b x₀ i = 0 :=
  (pcg_step_consequences hA hQA (pcgInvProp_of_nonbreakdown hA hQA hr) hr).2.2.2.2.1 i hi

/-- Residual-direction orthogonality `r_j ⬝ᵥ d_i = 0` for `i < j ≤ k`. -/
theorem pcgResidual_dotProduct_pcgDir_eq_zero {A Q_A : Matrix n n ℝ} (hA : A.PosDef)
    (hQA : Q_A.PosDef) {b x₀ : n → ℝ} {k : ℕ} (hr : ∀ j ≤ k, pcgResidual A Q_A b x₀ j ≠ 0)
    {i j : ℕ} (hij : i < j) (hj : j ≤ k) :
    pcgResidual A Q_A b x₀ j ⬝ᵥ pcgDir A Q_A b x₀ i = 0 :=
  (pcgInvProp_of_nonbreakdown hA hQA hr).2.1 i j hij hj

/-- Search-direction `A`-conjugacy `d_j ⬝ᵥ (A *ᵥ d_i) = 0` for `i < j ≤ k`. -/
theorem pcgDir_dotProduct_mulVec_eq_zero {A Q_A : Matrix n n ℝ} (hA : A.PosDef)
    (hQA : Q_A.PosDef) {b x₀ : n → ℝ} {k : ℕ} (hr : ∀ j ≤ k, pcgResidual A Q_A b x₀ j ≠ 0)
    {i j : ℕ} (hij : i < j) (hj : j ≤ k) :
    pcgDir A Q_A b x₀ j ⬝ᵥ (A *ᵥ pcgDir A Q_A b x₀ i) = 0 :=
  (pcgInvProp_of_nonbreakdown hA hQA hr).2.2.1 i j hij hj

/-- Diagonal residual-direction identity `r_j ⬝ᵥ d_j = r_j ⬝ᵥ z_j` for `j ≤ k`. -/
theorem pcgResidual_dotProduct_pcgDir_eq {A Q_A : Matrix n n ℝ} (hA : A.PosDef)
    (hQA : Q_A.PosDef) {b x₀ : n → ℝ} {k : ℕ} (hr : ∀ j ≤ k, pcgResidual A Q_A b x₀ j ≠ 0)
    {j : ℕ} (hj : j ≤ k) :
    pcgResidual A Q_A b x₀ j ⬝ᵥ pcgDir A Q_A b x₀ j =
      pcgResidual A Q_A b x₀ j ⬝ᵥ pcgPrecondResidual A Q_A b x₀ j :=
  (pcgInvProp_of_nonbreakdown hA hQA hr).2.2.2 j hj

/-- Non-vanishing of search directions `d_j ≠ 0` for `j ≤ k` under PCG non-breakdown. -/
theorem pcgDir_ne_zero {A Q_A : Matrix n n ℝ} (hA : A.PosDef) (hQA : Q_A.PosDef) {b x₀ : n → ℝ}
    {k : ℕ} (hr : ∀ j ≤ k, pcgResidual A Q_A b x₀ j ≠ 0) {j : ℕ} (hj : j ≤ k) :
    pcgDir A Q_A b x₀ j ≠ 0 :=
  (pcg_step_consequences hA hQA (pcgInvProp_of_nonbreakdown hA hQA hr) hr).2.1 j hj

/-- Strict positivity of step lengths `0 < α_j` for `j ≤ k` under PCG non-breakdown. -/
theorem pcgAlpha_pos {A Q_A : Matrix n n ℝ} (hA : A.PosDef) (hQA : Q_A.PosDef) {b x₀ : n → ℝ}
    {k : ℕ} (hr : ∀ j ≤ k, pcgResidual A Q_A b x₀ j ≠ 0) {j : ℕ} (hj : j ≤ k) :
    0 < pcgAlpha A Q_A b x₀ j :=
  (pcg_step_consequences hA hQA (pcgInvProp_of_nonbreakdown hA hQA hr) hr).2.2.1 j hj

/-- Strict positivity of conjugacy scalars `0 < β_j` for `j < k` under PCG non-breakdown. -/
theorem pcgBeta_pos {A Q_A : Matrix n n ℝ} (hA : A.PosDef) (hQA : Q_A.PosDef) {b x₀ : n → ℝ}
    {k : ℕ} (hr : ∀ j ≤ k, pcgResidual A Q_A b x₀ j ≠ 0) {j : ℕ} (hj : j < k) :
    0 < pcgBeta A Q_A b x₀ j := by
  have hδj := pcgResidual_dotProduct_pcgPrecondResidual_pos hA hQA hr (Nat.le_of_lt hj)
  have hδj1 := pcgResidual_dotProduct_pcgPrecondResidual_pos hA hQA hr hj
  rw [pcgBeta_def, ite_eq_right hδj.ne']
  exact div_pos hδj1 hδj

/-- Sign-alternating normalized residual Lanczos basis matrix `V ∈ ℝ^{n × (k + 1)}` whose `j`-th
column is `((-1)^j / √(r_j ⬝ᵥ z_j)) • ((CFC.sqrt Q_A)⁻¹ *ᵥ r_j)`. -/
noncomputable def lanczosBasisMatrix (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    Matrix n (Fin (k + 1)) ℝ :=
  let L := CFC.sqrt Q_A
  Matrix.of fun i j ↦
    (((-1 : ℝ) ^ j.val /
        Real.sqrt (pcgResidual A Q_A b x₀ j.val ⬝ᵥ pcgPrecondResidual A Q_A b x₀ j.val)) •
      (L⁻¹ *ᵥ pcgResidual A Q_A b x₀ j.val)) i

theorem lanczosBasisMatrix_def (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ)
    (i : n) (j : Fin (k + 1)) :
    lanczosBasisMatrix A Q_A b x₀ k i j =
      ((-1 : ℝ) ^ j.val /
        Real.sqrt (pcgResidual A Q_A b x₀ j.val ⬝ᵥ pcgPrecondResidual A Q_A b x₀ j.val)) *
      ((CFC.sqrt Q_A)⁻¹ *ᵥ pcgResidual A Q_A b x₀ j.val) i := rfl

@[simp, grind =]
theorem transpose_lanczosBasisMatrix_apply (A Q_A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ)
    (j : Fin (k + 1)) :
    (lanczosBasisMatrix A Q_A b x₀ k)ᵀ j =
      ((-1 : ℝ) ^ j.val /
        Real.sqrt (pcgResidual A Q_A b x₀ j.val ⬝ᵥ pcgPrecondResidual A Q_A b x₀ j.val)) •
      ((CFC.sqrt Q_A)⁻¹ *ᵥ pcgResidual A Q_A b x₀ j.val) := rfl

private lemma sqrt_posDef_props {Q_A : Matrix n n ℝ} (hQA : Q_A.PosDef) :
    let L := CFC.sqrt Q_A
    IsUnit L ∧ Lᵀ = L ∧ L * L = Q_A ∧ L⁻¹ * L⁻¹ = Q_A⁻¹ ∧ (L⁻¹)ᵀ = L⁻¹ := by
  dsimp only
  set L := CFC.sqrt Q_A
  have hnonneg : 0 ≤ Q_A := hQA.posSemidef.nonneg
  have hL0 : 0 ≤ L := CFC.sqrt_nonneg Q_A
  have hL_symm : Lᵀ = L := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact IsSelfAdjoint.of_nonneg hL0
  have hL_sq : L * L = Q_A := by rw [← sq, CFC.sq_sqrt Q_A]
  have hL_det : L.det ≠ 0 := by
    rw [hQA.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hQA.posSemidef.det_nonneg]
    exact (Real.sqrt_pos.mpr hQA.det_pos).ne'
  have hL_unit : IsUnit L := L.isUnit_iff_isUnit_det.mpr hL_det.isUnit
  have hL_det_unit : IsUnit L.det := hL_det.isUnit
  have hLinv_sq : L⁻¹ * L⁻¹ = Q_A⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    calc
      Q_A * (L⁻¹ * L⁻¹) = L * (L * L⁻¹) * L⁻¹ := by rw [← hL_sq]; simp only [Matrix.mul_assoc]
      _ = L * 1 * L⁻¹ := by rw [mul_nonsing_inv L hL_det_unit]
      _ = 1 := by rw [Matrix.mul_one, mul_nonsing_inv L hL_det_unit]
  have hLinv_symm : (L⁻¹)ᵀ = L⁻¹ := by rw [transpose_nonsing_inv, hL_symm]
  exact ⟨hL_unit, hL_symm, hL_sq, hLinv_sq, hLinv_symm⟩

private lemma dotProduct_inv_sqrt_mulVec {Q_A : Matrix n n ℝ} (hQA : Q_A.PosDef) (u v : n → ℝ) :
    ((CFC.sqrt Q_A)⁻¹ *ᵥ u) ⬝ᵥ ((CFC.sqrt Q_A)⁻¹ *ᵥ v) = u ⬝ᵥ (Q_A⁻¹ *ᵥ v) := by
  obtain ⟨_, _, _, hLinv_sq, hLinv_symm⟩ := sqrt_posDef_props hQA
  set L := CFC.sqrt Q_A
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hLinv_symm, mulVec_mulVec,
    hLinv_sq, dotProduct_comm]

private lemma rz_orth_general {A Q_A : Matrix n n ℝ} (hA : A.PosDef) (hQA : Q_A.PosDef)
    {b x₀ : n → ℝ} {k : ℕ} (hr : ∀ j ≤ k, pcgResidual A Q_A b x₀ j ≠ 0)
    {i s : ℕ} (hi : i ≤ k) (hs : s ≤ k + 1) (hne : i ≠ s) :
    pcgPrecondResidual A Q_A b x₀ i ⬝ᵥ pcgResidual A Q_A b x₀ s = 0 := by
  have hQAinv : Q_A⁻¹.PosDef := posDef_inv_of_posDef hQA
  have hcomm : pcgPrecondResidual A Q_A b x₀ i ⬝ᵥ pcgResidual A Q_A b x₀ s =
      pcgResidual A Q_A b x₀ s ⬝ᵥ pcgPrecondResidual A Q_A b x₀ i := by
    rw [dotProduct_comm]
  rcases lt_or_gt_of_ne hne with his | hsi
  · rw [hcomm]
    rcases eq_or_lt_of_le hs with rfl | hslt
    · exact pcgResidual_succ_dotProduct_pcgPrecondResidual_eq_zero hA hQA hr hi
    · exact pcgResidual_dotProduct_pcgPrecondResidual_eq_zero hA hQA hr his
        (Nat.le_of_lt_succ hslt)
  · rw [hcomm, pcgPrecondResidual_eq, dotProduct_mulVec_comm_of_isHermitian hQAinv.isHermitian,
      ← pcgPrecondResidual_eq]
    exact pcgResidual_dotProduct_pcgPrecondResidual_eq_zero hA hQA hr hsi hi

/-- **Orthonormality of the PCG–Lanczos basis**: `Vᵀ * V = 1`. -/
theorem transpose_lanczosBasisMatrix_mul_self {A Q_A : Matrix n n ℝ} (hA : A.PosDef)
    (hQA : Q_A.PosDef) {b x₀ : n → ℝ} {k : ℕ} (hr : ∀ j ≤ k, pcgResidual A Q_A b x₀ j ≠ 0) :
    (lanczosBasisMatrix A Q_A b x₀ k)ᵀ * lanczosBasisMatrix A Q_A b x₀ k = 1 := by
  set V := lanczosBasisMatrix A Q_A b x₀ k
  ext i j
  rw [transpose_mul_apply_eq_dotProduct, transpose_lanczosBasisMatrix_apply,
    transpose_lanczosBasisMatrix_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, dotProduct_inv_sqrt_mulVec hQA, ← pcgPrecondResidual_eq]
  by_cases hij : i = j
  · subst hij
    rw [one_apply_eq]
    have hδ := pcgResidual_dotProduct_pcgPrecondResidual_pos hA hQA hr (Nat.le_of_lt_succ i.isLt)
    have hsign : (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hsq : Real.sqrt (pcgResidual A Q_A b x₀ i.val ⬝ᵥ pcgPrecondResidual A Q_A b x₀ i.val) *
        Real.sqrt (pcgResidual A Q_A b x₀ i.val ⬝ᵥ pcgPrecondResidual A Q_A b x₀ i.val) =
        pcgResidual A Q_A b x₀ i.val ⬝ᵥ pcgPrecondResidual A Q_A b x₀ i.val :=
      Real.mul_self_sqrt hδ.le
    calc
      (-1 : ℝ) ^ i.val /
          Real.sqrt (pcgResidual A Q_A b x₀ i.val ⬝ᵥ pcgPrecondResidual A Q_A b x₀ i.val) *
        ((-1 : ℝ) ^ i.val /
            Real.sqrt (pcgResidual A Q_A b x₀ i.val ⬝ᵥ pcgPrecondResidual A Q_A b x₀ i.val) *
          (pcgResidual A Q_A b x₀ i.val ⬝ᵥ pcgPrecondResidual A Q_A b x₀ i.val))
      _ = ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val) *
          (pcgResidual A Q_A b x₀ i.val ⬝ᵥ pcgPrecondResidual A Q_A b x₀ i.val) /
          (Real.sqrt (pcgResidual A Q_A b x₀ i.val ⬝ᵥ pcgPrecondResidual A Q_A b x₀ i.val) *
            Real.sqrt (pcgResidual A Q_A b x₀ i.val ⬝ᵥ pcgPrecondResidual A Q_A b x₀ i.val)) := by
            ring
      _ = 1 := by rw [hsign, one_mul, hsq, div_self hδ.ne']
  · rw [one_apply_ne hij]
    have hval_ne : i.val ≠ j.val := Fin.val_ne_of_ne hij
    have horth : pcgResidual A Q_A b x₀ i.val ⬝ᵥ pcgPrecondResidual A Q_A b x₀ j.val = 0 := by
      rw [dotProduct_comm]
      exact rz_orth_general hA hQA hr (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt i.isLt) hval_ne.symm
    rw [horth, mul_zero, mul_zero]

private lemma z_dotProduct_A_mulVec_d {A Q_A : Matrix n n ℝ} (hA : A.PosDef) (hQA : Q_A.PosDef)
    {b x₀ : n → ℝ} {k : ℕ} (hr : ∀ j ≤ k, pcgResidual A Q_A b x₀ j ≠ 0)
    {i m : ℕ} (hi : i ≤ k) (hm : m ≤ k) :
    pcgPrecondResidual A Q_A b x₀ i ⬝ᵥ (A *ᵥ pcgDir A Q_A b x₀ m) =
      if i = m then
        (pcgResidual A Q_A b x₀ i ⬝ᵥ pcgPrecondResidual A Q_A b x₀ i) / pcgAlpha A Q_A b x₀ m
      else if i = m + 1 then
        -((pcgResidual A Q_A b x₀ i ⬝ᵥ pcgPrecondResidual A Q_A b x₀ i) / pcgAlpha A Q_A b x₀ m)
      else 0 := by
  have hα_pos := pcgAlpha_pos hA hQA hr hm
  have hAdm : A *ᵥ pcgDir A Q_A b x₀ m =
      (pcgAlpha A Q_A b x₀ m)⁻¹ • (pcgResidual A Q_A b x₀ m - pcgResidual A Q_A b x₀ (m + 1)) := by
    have hsub : pcgAlpha A Q_A b x₀ m • (A *ᵥ pcgDir A Q_A b x₀ m) =
        pcgResidual A Q_A b x₀ m - pcgResidual A Q_A b x₀ (m + 1) := by
      rw [pcgResidual_succ]; abel
    rw [← hsub, inv_smul_smul₀ hα_pos.ne']
  rw [hAdm, dotProduct_smul, smul_eq_mul, dotProduct_sub]
  by_cases him : i = m
  · subst him
    have horth : pcgPrecondResidual A Q_A b x₀ i ⬝ᵥ pcgResidual A Q_A b x₀ (i + 1) = 0 :=
      rz_orth_general hA hQA hr hi (Nat.add_le_add_right hi 1) (by omega)
    rw [ite_eq_left rfl, horth, sub_zero, dotProduct_comm, inv_mul_eq_div]
  · rw [ite_eq_right him, rz_orth_general hA hQA hr hi (Nat.le_succ_of_le hm) him, zero_sub]
    by_cases him1 : i = m + 1
    · subst him1
      rw [ite_eq_left rfl, dotProduct_comm, mul_neg, inv_mul_eq_div]
    · rw [ite_eq_right him1, rz_orth_general hA hQA hr hi (Nat.add_le_add_right hm 1) him1,
        neg_zero, mul_zero]

/-- **PCG–Lanczos tridiagonal compression identity**:
`Vᵀ * (L⁻¹ * A * L⁻¹) * V = cgLanczosMatrix k (pcgAlpha A Q_A b x₀) (pcgBeta A Q_A b x₀)`
for `L = CFC.sqrt Q_A` and `V = lanczosBasisMatrix A Q_A b x₀ k`. -/
theorem lanczosBasisMatrix_tridiagonal_eq {A Q_A : Matrix n n ℝ} (hA : A.PosDef)
    (hQA : Q_A.PosDef) {b x₀ : n → ℝ} {k : ℕ} (hr : ∀ j ≤ k, pcgResidual A Q_A b x₀ j ≠ 0) :
    let L := CFC.sqrt Q_A
    let V := lanczosBasisMatrix A Q_A b x₀ k
    Vᵀ * (L⁻¹ * A * L⁻¹) * V =
      cgLanczosMatrix k (pcgAlpha A Q_A b x₀) (pcgBeta A Q_A b x₀) := by
  dsimp only
  obtain ⟨_, _, _, hLinv_sq, _⟩ := sqrt_posDef_props hQA
  set L := CFC.sqrt Q_A
  set V := lanczosBasisMatrix A Q_A b x₀ k
  set α := pcgAlpha A Q_A b x₀
  set β := pcgBeta A Q_A b x₀
  let δ : ℕ → ℝ := fun s ↦ pcgResidual A Q_A b x₀ s ⬝ᵥ pcgPrecondResidual A Q_A b x₀ s
  ext i j
  have hi_le : i.val ≤ k := Nat.le_of_lt_succ i.isLt
  have hδi : 0 < δ i.val := pcgResidual_dotProduct_pcgPrecondResidual_pos hA hQA hr hi_le
  have hAhat_col : (L⁻¹ * A * L⁻¹) *ᵥ (L⁻¹ *ᵥ pcgResidual A Q_A b x₀ j.val) =
      L⁻¹ *ᵥ (A *ᵥ pcgPrecondResidual A Q_A b x₀ j.val) := by
    rw [mulVec_mulVec, Matrix.mul_assoc (L⁻¹ * A) L⁻¹ L⁻¹, hLinv_sq, Matrix.mul_assoc,
      ← mulVec_mulVec, ← mulVec_mulVec, ← pcgPrecondResidual_eq]
  have hlhs : (Vᵀ * (L⁻¹ * A * L⁻¹) * V) i j =
      ((-1 : ℝ) ^ i.val / Real.sqrt (δ i.val)) * ((-1 : ℝ) ^ j.val / Real.sqrt (δ j.val)) *
        (pcgPrecondResidual A Q_A b x₀ i.val ⬝ᵥ (A *ᵥ pcgPrecondResidual A Q_A b x₀ j.val)) := by
    rw [transpose_mul_mul_apply_eq_dotProduct, transpose_lanczosBasisMatrix_apply,
      transpose_lanczosBasisMatrix_apply, mulVec_smul, hAhat_col, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, dotProduct_inv_sqrt_mulVec hQA,
      dotProduct_mulVec_comm_of_isHermitian (posDef_inv_of_posDef hQA).isHermitian,
      ← pcgPrecondResidual_eq,
      dotProduct_comm (A *ᵥ pcgPrecondResidual A Q_A b x₀ j.val)
        (pcgPrecondResidual A Q_A b x₀ i.val)]
    exact (mul_assoc _ _ _).symm
  rw [hlhs, cgLanczosMatrix_def]
  have hsign_sq : ∀ m : ℕ, (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := fun m ↦ by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsign_adj : ∀ m : ℕ, (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1) = -1 := fun m ↦ by
    rw [pow_succ, ← mul_assoc, hsign_sq, one_mul]
  rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
  · have hzj : pcgPrecondResidual A Q_A b x₀ j.val = pcgDir A Q_A b x₀ 0 := by
      rw [hj0, pcgPrecondResidual_zero, pcgDir_zero]
    rw [hzj, z_dotProduct_A_mulVec_d hA hQA hr hi_le (Nat.zero_le k)]
    by_cases hi0 : i.val = 0
    · have hij_eq : i.val = j.val := hi0.trans hj0.symm
      rw [ite_eq_left hij_eq, ite_eq_left hi0, ite_eq_left hi0]
      have hδ0_pos : 0 < δ 0 := by rwa [← hi0]
      have hsq : Real.sqrt (δ 0) * Real.sqrt (δ 0) = δ 0 := Real.mul_self_sqrt hδ0_pos.le
      rw [hi0, hj0]
      dsimp only [δ, α] at hsq hδ0_pos ⊢
      set r0 := pcgResidual A Q_A b x₀ 0 ⬝ᵥ pcgPrecondResidual A Q_A b x₀ 0
      calc ((-1 : ℝ) ^ 0 / Real.sqrt r0) * ((-1 : ℝ) ^ 0 / Real.sqrt r0) *
              (r0 / pcgAlpha A Q_A b x₀ 0)
          = r0 / (Real.sqrt r0 * Real.sqrt r0) * (pcgAlpha A Q_A b x₀ 0)⁻¹ := by ring
        _ = (pcgAlpha A Q_A b x₀ 0)⁻¹ := by rw [hsq, div_self hδ0_pos.ne', one_mul]
    · have hij_ne : i.val ≠ j.val := by omega
      rw [ite_eq_right hi0, ite_eq_right hij_ne]
      by_cases hi1 : i.val = 1
      · rw [ite_eq_left hi1, ite_eq_right (by omega : i.val + 1 ≠ j.val),
          ite_eq_left (by omega : j.val + 1 = i.val), hj0]
        have hδ0_pos : 0 < δ 0 :=
          pcgResidual_dotProduct_pcgPrecondResidual_pos hA hQA hr (Nat.zero_le k)
        have hβ0 : β 0 = δ 1 / δ 0 := by
          rw [show β 0 = pcgBeta A Q_A b x₀ 0 from rfl, pcgBeta_def, ite_eq_right hδ0_pos.ne']
        have hδ1_pos : 0 < δ 1 := by rwa [← hi1]
        rw [hi1, hβ0, Real.sqrt_div hδ1_pos.le]
        dsimp only [δ, α] at hδ1_pos ⊢
        set r1 := pcgResidual A Q_A b x₀ 1 ⬝ᵥ pcgPrecondResidual A Q_A b x₀ 1
        set r0 := pcgResidual A Q_A b x₀ 0 ⬝ᵥ pcgPrecondResidual A Q_A b x₀ 0
        calc ((-1 : ℝ) ^ 1 / Real.sqrt r1) * ((-1 : ℝ) ^ 0 / Real.sqrt r0) *
                (-(r1 / pcgAlpha A Q_A b x₀ 0))
            = (r1 / Real.sqrt r1) / Real.sqrt r0 / pcgAlpha A Q_A b x₀ 0 := by ring
          _ = (Real.sqrt r1 / Real.sqrt r0) / pcgAlpha A Q_A b x₀ 0 := by
              rw [div_sqrt_self hδ1_pos.le]
      · rw [ite_eq_right hi1, ite_eq_right (by omega : i.val + 1 ≠ j.val),
          ite_eq_right (by omega : j.val + 1 ≠ i.val), mul_zero]
  · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_one.mpr hjpos
    have hm_lt : m < k := by omega
    have hm_le : m ≤ k := Nat.le_of_lt hm_lt
    have hzj : pcgPrecondResidual A Q_A b x₀ j.val =
        pcgDir A Q_A b x₀ (m + 1) - β m • pcgDir A Q_A b x₀ m := by
      rw [hm_eq]; exact eq_sub_of_add_eq (pcgDir_succ A Q_A b x₀ m).symm
    have hδm_pos : 0 < δ m := pcgResidual_dotProduct_pcgPrecondResidual_pos hA hQA hr hm_le
    have hδm1_pos : 0 < δ (m + 1) := pcgResidual_dotProduct_pcgPrecondResidual_pos hA hQA hr hm_lt
    have hβm : β m = δ (m + 1) / δ m := by
      rw [show β m = pcgBeta A Q_A b x₀ m from rfl, pcgBeta_def, ite_eq_right hδm_pos.ne']
    rw [hzj, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      z_dotProduct_A_mulVec_d hA hQA hr hi_le hm_lt, z_dotProduct_A_mulVec_d hA hQA hr hi_le hm_le]
    by_cases hij_eq : i.val = j.val
    · rw [ite_eq_left hij_eq, ite_eq_right (by omega : i.val ≠ 0)]
      have him1 : i.val = m + 1 := hij_eq.trans hm_eq
      rw [ite_eq_left him1, ite_eq_right (by omega : i.val ≠ m), ite_eq_left him1]
      have hsq : Real.sqrt (δ (m + 1)) * Real.sqrt (δ (m + 1)) = δ (m + 1) :=
        Real.mul_self_sqrt hδm1_pos.le
      rw [him1, hm_eq, Nat.add_sub_cancel]
      dsimp only [δ, α] at hsq hδm1_pos ⊢
      set rm1 := pcgResidual A Q_A b x₀ (m + 1) ⬝ᵥ pcgPrecondResidual A Q_A b x₀ (m + 1)
      calc ((-1 : ℝ) ^ (m + 1) / Real.sqrt rm1) * ((-1 : ℝ) ^ (m + 1) / Real.sqrt rm1) *
              (rm1 / pcgAlpha A Q_A b x₀ (m + 1) - β m * -(rm1 / pcgAlpha A Q_A b x₀ m))
          = ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) * (rm1 / (Real.sqrt rm1 * Real.sqrt rm1)) *
              ((pcgAlpha A Q_A b x₀ (m + 1))⁻¹ + β m / pcgAlpha A Q_A b x₀ m) := by ring
        _ = (pcgAlpha A Q_A b x₀ (m + 1))⁻¹ + β m / pcgAlpha A Q_A b x₀ m := by
            rw [hsign_sq, one_mul, hsq, div_self hδm1_pos.ne', one_mul]
    · rw [ite_eq_right hij_eq]
      by_cases hij1 : i.val + 1 = j.val
      · have him : i.val = m := by omega
        rw [ite_eq_left hij1, ite_eq_right (by omega : i.val ≠ m + 1),
          ite_eq_right (by omega : i.val ≠ m + 2), ite_eq_left him, him, hm_eq, hβm,
          Real.sqrt_div hδm1_pos.le]
        dsimp only [δ, α] at hδm_pos hδm1_pos ⊢
        set rm := pcgResidual A Q_A b x₀ m ⬝ᵥ pcgPrecondResidual A Q_A b x₀ m
        set rm1 := pcgResidual A Q_A b x₀ (m + 1) ⬝ᵥ pcgPrecondResidual A Q_A b x₀ (m + 1)
        calc ((-1 : ℝ) ^ m / Real.sqrt rm) * ((-1 : ℝ) ^ (m + 1) / Real.sqrt rm1) *
                (0 - rm1 / rm * (rm / pcgAlpha A Q_A b x₀ m))
            = -((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1)) * (rm / rm) *
                ((rm1 / Real.sqrt rm1) / Real.sqrt rm) / pcgAlpha A Q_A b x₀ m := by ring
          _ = (Real.sqrt rm1 / Real.sqrt rm) / pcgAlpha A Q_A b x₀ m := by
              rw [hsign_adj, neg_neg, one_mul, div_self hδm_pos.ne', one_mul,
                div_sqrt_self hδm1_pos.le]
      · rw [ite_eq_right hij1]
        by_cases hji1 : j.val + 1 = i.val
        · have him2 : i.val = m + 2 := by omega
          have hδm2_pos : 0 < δ (m + 2) := by rwa [← him2]
          have hβm1 : β (m + 1) = δ (m + 2) / δ (m + 1) := by
            rw [show β (m + 1) = pcgBeta A Q_A b x₀ (m + 1) from rfl, pcgBeta_def,
              ite_eq_right hδm1_pos.ne']
          rw [ite_eq_left hji1, ite_eq_right (by omega : i.val ≠ m + 1), ite_eq_left him2,
            ite_eq_right (by omega : i.val ≠ m), ite_eq_right (by omega : i.val ≠ m + 1),
            him2, hm_eq, hβm1, Real.sqrt_div hδm2_pos.le]
          have hsign2 : (-1 : ℝ) ^ (m + 2) * (-1 : ℝ) ^ (m + 1) = -1 := by
            rw [mul_comm]; exact hsign_adj (m + 1)
          dsimp only [δ, α] at hδm2_pos ⊢
          set rm1 := pcgResidual A Q_A b x₀ (m + 1) ⬝ᵥ pcgPrecondResidual A Q_A b x₀ (m + 1)
          set rm2 := pcgResidual A Q_A b x₀ (m + 2) ⬝ᵥ pcgPrecondResidual A Q_A b x₀ (m + 2)
          calc ((-1 : ℝ) ^ (m + 2) / Real.sqrt rm2) * ((-1 : ℝ) ^ (m + 1) / Real.sqrt rm1) *
                  (-(rm2 / pcgAlpha A Q_A b x₀ (m + 1)) - β m * 0)
              = -((-1 : ℝ) ^ (m + 2) * (-1 : ℝ) ^ (m + 1)) *
                  ((rm2 / Real.sqrt rm2) / Real.sqrt rm1) / pcgAlpha A Q_A b x₀ (m + 1) := by ring
            _ = (Real.sqrt rm2 / Real.sqrt rm1) / pcgAlpha A Q_A b x₀ (m + 1) := by
                rw [hsign2, neg_neg, one_mul, div_sqrt_self hδm2_pos.le]
        · rw [ite_eq_right hji1, ite_eq_right (by omega : i.val ≠ m + 1),
            ite_eq_right (by omega : i.val ≠ m + 2), ite_eq_right (by omega : i.val ≠ m),
            ite_eq_right (by omega : i.val ≠ m + 1), mul_zero, sub_zero, mul_zero]

/-- **Positive definiteness of the PCG–Lanczos tridiagonal matrix** under `A.PosDef`, `Q_A.PosDef`,
and non-breakdown up to step `k`. -/
theorem posDef_cgLanczosMatrix {A Q_A : Matrix n n ℝ} (hA : A.PosDef) (hQA : Q_A.PosDef)
    {b x₀ : n → ℝ} {k : ℕ} (hr : ∀ j ≤ k, pcgResidual A Q_A b x₀ j ≠ 0) :
    (cgLanczosMatrix k (pcgAlpha A Q_A b x₀) (pcgBeta A Q_A b x₀)).PosDef := by
  obtain ⟨hL_unit, _, _, _, hLinv_symm⟩ := sqrt_posDef_props hQA
  set L := CFC.sqrt Q_A
  set V := lanczosBasisMatrix A Q_A b x₀ k
  have hAhat : (L⁻¹ * A * L⁻¹).PosDef := by
    have hct : L⁻¹ * A * (L⁻¹)ᴴ = L⁻¹ * A * L⁻¹ := by
      have h1 : (L⁻¹)ᴴ = L⁻¹ := hLinv_symm
      rw [h1]
    rw [← hct]
    exact posDef_symmPrecond hA hL_unit
  have hV_orth := transpose_lanczosBasisMatrix_mul_self hA hQA hr
  have hV_inj : Function.Injective V.mulVec := fun x y hxy ↦ by
    calc
      x = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) *ᵥ x := (one_mulVec x).symm
      _ = (Vᵀ * V) *ᵥ x := by rw [hV_orth]
      _ = Vᵀ *ᵥ (V *ᵥ x) := (mulVec_mulVec x Vᵀ V).symm
      _ = Vᵀ *ᵥ (V *ᵥ y) := by rw [hxy]
      _ = (Vᵀ * V) *ᵥ y := mulVec_mulVec y Vᵀ V
      _ = y := by rw [hV_orth, one_mulVec]
  rw [← lanczosBasisMatrix_tridiagonal_eq hA hQA hr]
  exact hAhat.conjTranspose_mul_mul_same hV_inj

/-- Similarity spectrum equality `spectrum ℝ (Q_A⁻¹ * A) = spectrum ℝ (L⁻¹ * A * L⁻¹)` for
`L = CFC.sqrt Q_A` when `Q_A.PosDef`. -/
theorem spectrum_precond_eq_symmPrecond_sqrt {Q_A : Matrix n n ℝ} (hQA : Q_A.PosDef)
    (A : Matrix n n ℝ) :
    spectrum ℝ (Q_A⁻¹ * A) = spectrum ℝ ((CFC.sqrt Q_A)⁻¹ * A * (CFC.sqrt Q_A)⁻¹) := by
  obtain ⟨hL_unit, _, _, hLinv_sq, _⟩ := sqrt_posDef_props hQA
  set L := CFC.sqrt Q_A
  have hleft : Q_A⁻¹ * A = L⁻¹ * (L⁻¹ * A) := by rw [← hLinv_sq, Matrix.mul_assoc]
  rw [hleft, spectrum_leftPrecond_eq_rightPrecond hL_unit]

private lemma rayleigh_mem_Icc_eigenvalues {M : Matrix n n ℝ} [Nonempty n] (hM : M.IsHermitian)
    {w : n → ℝ} (hw : w ⬝ᵥ w = 1) :
    ∃ i₁ i₂ : n, hM.eigenvalues i₁ ≤ w ⬝ᵥ (M *ᵥ w) ∧ w ⬝ᵥ (M *ᵥ w) ≤ hM.eigenvalues i₂ := by
  let U := hM.eigenvectorUnitary
  let z : n → ℝ := (star (U : Matrix n n ℝ)) *ᵥ w
  have hUU : (U : Matrix n n ℝ) * (star (U : Matrix n n ℝ)) = 1 := Unitary.coe_mul_star_self U
  have hUz : (U : Matrix n n ℝ) *ᵥ z = w := by
    dsimp only [z]
    rw [mulVec_mulVec, hUU, one_mulVec]
  have hz_norm : ∑ i : n, (z i) ^ 2 = 1 := by
    have hzz : z ⬝ᵥ z = 1 := by
      dsimp only [z]
      have hstarT : (star (U : Matrix n n ℝ))ᵀ = (U : Matrix n n ℝ) := by
        change ((U : Matrix n n ℝ)ᴴ)ᵀ = (U : Matrix n n ℝ)
        ext a b; simp
      rw [dotProduct_mulVec, ← mulVec_transpose, hstarT, mulVec_mulVec, hUU, one_mulVec, hw]
    simpa only [dotProduct, sq] using hzz
  have hray : w ⬝ᵥ (M *ᵥ w) = ∑ i : n, hM.eigenvalues i * (z i) ^ 2 := by
    have hspec : M = (U : Matrix n n ℝ) * diagonal hM.eigenvalues *
        (star (U : Matrix n n ℝ)) := by
      simpa using hM.spectral_theorem
    conv_lhs => rw [hspec]
    have hMw : ((U : Matrix n n ℝ) * diagonal hM.eigenvalues * (star (U : Matrix n n ℝ))) *ᵥ w =
        (U : Matrix n n ℝ) *ᵥ (diagonal hM.eigenvalues *ᵥ z) := by
      dsimp only [z]
      simp only [Matrix.mul_assoc, mulVec_mulVec]
    rw [hMw, ← hUz, dotProduct_mulVec, ← mulVec_transpose]
    have hUTU : (U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ) = 1 := Unitary.coe_star_mul_self U
    rw [mulVec_mulVec z (U : Matrix n n ℝ)ᵀ (U : Matrix n n ℝ), hUTU, one_mulVec]
    simp only [mulVec_diagonal, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_min_image Finset.univ hM.eigenvalues Finset.univ_nonempty
  obtain ⟨i₂, _, hi₂⟩ := Finset.exists_max_image Finset.univ hM.eigenvalues Finset.univ_nonempty
  refine ⟨i₁, i₂, ?_, ?_⟩
  · rw [hray, ← mul_one (hM.eigenvalues i₁), ← hz_norm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hi₁ i (Finset.mem_univ i))
      (sq_nonneg _)
  · rw [hray, ← mul_one (hM.eigenvalues i₂), ← hz_norm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hi₂ i (Finset.mem_univ i))
      (sq_nonneg _)

/-- **Eigenvalue enclosure of `Papers.arxiv_2012_01848.cgLanczosMatrix` (witnessed form)**: every
eigenvalue
`μ ∈ spectrum ℝ T_k` lies between two eigenvalues `λ₁, λ₂ ∈ spectrum ℝ (Q_A⁻¹ * A)`. -/
theorem exists_mem_spectrum_le_of_mem_spectrum_cgLanczosMatrix {A Q_A : Matrix n n ℝ}
    (hA : A.PosDef) (hQA : Q_A.PosDef) {b x₀ : n → ℝ} {k : ℕ}
    (hr : ∀ j ≤ k, pcgResidual A Q_A b x₀ j ≠ 0) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (cgLanczosMatrix k (pcgAlpha A Q_A b x₀) (pcgBeta A Q_A b x₀))) :
    ∃ lam₁ lam₂ : ℝ, lam₁ ∈ spectrum ℝ (Q_A⁻¹ * A) ∧ lam₂ ∈ spectrum ℝ (Q_A⁻¹ * A) ∧
      lam₁ ≤ μ ∧ μ ≤ lam₂ := by
  have hne_n : Nonempty n := by
    by_contra hemp
    have hu0 : pcgResidual A Q_A b x₀ 0 = 0 := funext fun i ↦ False.elim (hemp ⟨i⟩)
    exact hr 0 (Nat.zero_le k) hu0
  obtain ⟨_, _, _, _, hLinv_symm⟩ := sqrt_posDef_props hQA
  set L := CFC.sqrt Q_A
  set Ahat := L⁻¹ * A * L⁻¹
  set V := lanczosBasisMatrix A Q_A b x₀ k
  set Tk := cgLanczosMatrix k (pcgAlpha A Q_A b x₀) (pcgBeta A Q_A b x₀)
  have hTk_herm : Tk.IsHermitian := isHermitian_cgLanczosMatrix k _ _
  have hAhat_herm : Ahat.IsHermitian := by
    have hct : L⁻¹ * A * (L⁻¹)ᴴ = L⁻¹ * A * L⁻¹ := by
      have h1 : (L⁻¹)ᴴ = L⁻¹ := hLinv_symm
      rw [h1]
    dsimp only [Ahat]
    rw [← hct]
    exact isHermitian_symmPrecond hA.isHermitian L
  rw [hTk_herm.spectrum_real_eq_range_eigenvalues] at hμ
  rcases hμ with ⟨j, rfl⟩
  let y : Fin (k + 1) → ℝ := ⇑(hTk_herm.eigenvectorBasis j)
  have hy_eig : Tk *ᵥ y = hTk_herm.eigenvalues j • y := hTk_herm.mulVec_eigenvectorBasis j
  have hy_norm : y ⬝ᵥ y = 1 := by
    have h1 := hTk_herm.eigenvectorBasis.orthonormal.1 j
    have hsq : ‖hTk_herm.eigenvectorBasis j‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsq
    exact hsq
  let w : n → ℝ := V *ᵥ y
  have hw_norm : w ⬝ᵥ w = 1 := by
    dsimp only [w]
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec y Vᵀ V,
      transpose_lanczosBasisMatrix_mul_self hA hQA hr, one_mulVec, hy_norm]
  have hμ_ray : hTk_herm.eigenvalues j = w ⬝ᵥ (Ahat *ᵥ w) := by
    have hyT : y ⬝ᵥ (Tk *ᵥ y) = hTk_herm.eigenvalues j := by
      rw [hy_eig, dotProduct_smul, smul_eq_mul, hy_norm, mul_one]
    have htri : Vᵀ * Ahat * V = Tk := lanczosBasisMatrix_tridiagonal_eq hA hQA hr
    rw [← hyT, ← htri]
    dsimp only [w]
    rw [← mulVec_mulVec y (Vᵀ * Ahat) V, ← mulVec_mulVec (V *ᵥ y) Vᵀ Ahat,
      dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
  obtain ⟨i₁, i₂, hle₁, hle₂⟩ := rayleigh_mem_Icc_eigenvalues hAhat_herm hw_norm
  rw [spectrum_precond_eq_symmPrecond_sqrt hQA A]
  exact ⟨hAhat_herm.eigenvalues i₁, hAhat_herm.eigenvalues i₂,
    hAhat_herm.eigenvalues_mem_spectrum_real i₁, hAhat_herm.eigenvalues_mem_spectrum_real i₂,
    hμ_ray ▸ hle₁, hμ_ray ▸ hle₂⟩

/-- **Eigenvalue interval enclosure of `Papers.arxiv_2012_01848.cgLanczosMatrix`**:
`spectrum ℝ T_k ⊆ Set.Icc (sInf (spectrum ℝ (Q_A⁻¹ * A))) (sSup (spectrum ℝ (Q_A⁻¹ * A)))`. -/
theorem spectrum_cgLanczosMatrix_subset_Icc {A Q_A : Matrix n n ℝ} (hA : A.PosDef)
    (hQA : Q_A.PosDef) {b x₀ : n → ℝ} {k : ℕ} (hr : ∀ j ≤ k, pcgResidual A Q_A b x₀ j ≠ 0) :
    spectrum ℝ (cgLanczosMatrix k (pcgAlpha A Q_A b x₀) (pcgBeta A Q_A b x₀)) ⊆
      Set.Icc (sInf (spectrum ℝ (Q_A⁻¹ * A))) (sSup (spectrum ℝ (Q_A⁻¹ * A))) := by
  intro μ hμ
  obtain ⟨lam₁, lam₂, hmem₁, hmem₂, hle₁, hle₂⟩ :=
    exists_mem_spectrum_le_of_mem_spectrum_cgLanczosMatrix hA hQA hr hμ
  have hfin : (spectrum ℝ (Q_A⁻¹ * A)).Finite := (Q_A⁻¹ * A).finite_real_spectrum
  exact ⟨(csInf_le hfin.bddBelow hmem₁).trans hle₁, hle₂.trans (le_csSup hfin.bddAbove hmem₂)⟩

end PCGOrthogonalityAndLanczos

section FinThreeWitness

/-- Concrete nontrivial `Fin 3` witness (`A = diagonal ![1, 2, 4]`, `Q_A = 1`, `b = ![1, 2, 4]`,
`x₀ = 0`, `k = 1`): non-breakdown holds on `{0, 1}`, the `3 × 2` Lanczos basis `V` satisfies
`Vᵀ * V = 1` and `Vᵀ * (L⁻¹ * A * L⁻¹) * V = T_1`, `T_1` is positive definite, and every eigenvalue
of `T_1` lies in `[1, 4]`. -/
theorem lanczosSpectrum_fin_three_witness :
    let d : Fin 3 → ℝ := ![(1 : ℝ), 2, 4]
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d
    let Q_A : Matrix (Fin 3) (Fin 3) ℝ := 1
    let b : Fin 3 → ℝ := ![(1 : ℝ), 2, 4]
    let L := CFC.sqrt Q_A
    let V := lanczosBasisMatrix A Q_A b 0 1
    let T₁ := cgLanczosMatrix 1 (pcgAlpha A Q_A b 0) (pcgBeta A Q_A b 0)
    (∀ j ≤ 1, pcgResidual A Q_A b 0 j ≠ 0) ∧
    Vᵀ * V = 1 ∧
    Vᵀ * (L⁻¹ * A * L⁻¹) * V = T₁ ∧
    T₁.PosDef ∧
    spectrum ℝ T₁ ⊆ Set.Icc (1 : ℝ) 4 := by
  dsimp only
  set d : Fin 3 → ℝ := ![(1 : ℝ), 2, 4]
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d
  set Q_A : Matrix (Fin 3) (Fin 3) ℝ := 1
  set b : Fin 3 → ℝ := ![(1 : ℝ), 2, 4]
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> norm_num [d]
  have hQA : Q_A.PosDef := Matrix.PosDef.one
  have hr0 : pcgResidual A Q_A b 0 0 = b := by
    rw [pcgResidual_zero, mulVec_zero, sub_zero]
  have hz0 : pcgPrecondResidual A Q_A b 0 0 = b := by
    rw [pcgPrecondResidual_zero, show Q_A = 1 from rfl, _root_.inv_one, one_mulVec, mulVec_zero,
      sub_zero]
  have hd0 : pcgDir A Q_A b 0 0 = b := hz0
  have hAd0 : A *ᵥ b = ![(1 : ℝ), 4, 16] := by
    ext i
    rw [show A = Matrix.diagonal d from rfl, mulVec_diagonal]
    fin_cases i <;> norm_num [d, b]
  have hbb : b ⬝ᵥ b = 21 := by
    simp only [dotProduct, Fin.sum_univ_three, b]
    norm_num
  have hbAb : b ⬝ᵥ (A *ᵥ b) = 73 := by
    rw [hAd0]
    simp only [dotProduct, Fin.sum_univ_three, b]
    norm_num
  have hα0 : pcgAlpha A Q_A b 0 0 = 21 / 73 := by
    rw [pcgAlpha_def, hr0, hz0, hd0, hbb, hbAb]
    norm_num
  have hr : ∀ j ≤ 1, pcgResidual A Q_A b 0 j ≠ 0 := by
    intro j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · intro h0
      have h00 := congr_fun h0 0
      rw [hr0] at h00
      norm_num [b] at h00
    · intro h1
      have h10 := congr_fun h1 0
      rw [pcgResidual_succ, hr0, hd0, hAd0, hα0] at h10
      norm_num [b] at h10
  refine ⟨hr, transpose_lanczosBasisMatrix_mul_self hA hQA hr,
    lanczosBasisMatrix_tridiagonal_eq hA hQA hr,
    posDef_cgLanczosMatrix hA hQA hr, fun μ hμ ↦ ?_⟩
  obtain ⟨lam₁, lam₂, hmem₁, hmem₂, hle₁, hle₂⟩ :=
    exists_mem_spectrum_le_of_mem_spectrum_cgLanczosMatrix hA hQA hr hμ
  have hQinvA : Q_A⁻¹ * A = A := by rw [show Q_A = 1 from rfl, _root_.inv_one, Matrix.one_mul]
  rw [hQinvA] at hmem₁ hmem₂
  have hspec_A : ∀ t ∈ spectrum ℝ A, t ∈ Set.Icc (1 : ℝ) 4 := by
    intro t ht
    rw [show A = Matrix.diagonal d from rfl, spectrum_diagonal] at ht
    rcases ht with ⟨i, rfl⟩
    fin_cases i <;> norm_num [d]
  exact ⟨(hspec_A lam₁ hmem₁).1.trans hle₁, hle₂.trans (hspec_A lam₂ hmem₂).2⟩

end FinThreeWitness

end Papers.arxiv_2012_01848
