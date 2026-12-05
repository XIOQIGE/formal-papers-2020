module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Khojasteh Salkuyeh, "A new iterative
   method for solving a class of two-by-two block complex linear systems", arXiv:2011.06818v2,
   https://arxiv.org/abs/2011.06818. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Papers.arxiv_2011_06818.InexactASSS

import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.RestartedGMRES
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Preconditioned Global Conjugate Gradient Method for Multi-RHS Systems

Formalization of Algorithm 2 (preconditioned global CG for `P⁻¹ A X = P⁻¹ B` with Frobenius
inner product `⟨X, Y⟩ = trace(Xᵀ Y)`), mutual Frobenius orthogonality, Frobenius energy-norm
optimality, bridge to `Matrix.cgIterate`, finite termination in at most `Fintype.card I` steps,
Chebyshev convergence bound, and 4-RHS solver wrapper `globalCGSolve4` from Section 3 of
Davod Khojasteh Salkuyeh, *"A new iterative method for solving a class of two-by-two block
complex linear systems"* (`arXiv:2011.06818v2`, Calcolo 2021), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2011_06818.globalCGState`, `globalCGX`, `globalCGR`, `globalCGZ`, `globalCGDir`,
  `globalCGAlpha`, `globalCGBeta`, `globalCGKrylov`, `globalCGR_eq_sub_mul`,
  `globalCGZ_eq_inv_mul`.
- `globalCG_orthog`, `globalCG_mem_krylov_and_orthog`, `isLeast_frobEnergy_globalCGX`,
  `globalCGX_eq_cgIterate`, `globalCGX_eq_inv_mul_of_card_le`, `globalCG_chebyshev_bound`,
  `globalCGSolve4`.

## Source correspondence

- `ASSS-Rev.tex` (`arXiv:2011.06818v2`), Section 3 (`ASSS-Rev.tex:569-597`): Algorithm 2
  (Global CG), multi-RHS solver `globalCGSolve4`.
-/

@[expose] public section

namespace Papers.arxiv_2011_06818

noncomputable section GlobalCGSection

open Matrix Polynomial
open scoped Kronecker MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

section Helpers

private lemma isUnit_inv_of_isUnit {J R : Type*} [Fintype J] [DecidableEq J] [CommRing R]
    {A : Matrix J J R} (hA : IsUnit A) : IsUnit A⁻¹ :=
  isUnit_iff_exists_inv.mpr ⟨A, Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)⟩

private lemma mul_inv_cancel_left_mat {J₁ J₂ : Type*} [Fintype J₁] [DecidableEq J₁]
    {A : Matrix J₁ J₁ ℝ} (hA : IsUnit A) (X : Matrix J₁ J₂ ℝ) : A * (A⁻¹ * X) = X := by
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), Matrix.one_mul]

private lemma inv_mul_cancel_left_mat {J₁ J₂ : Type*} [Fintype J₁] [DecidableEq J₁]
    {A : Matrix J₁ J₁ ℝ} (hA : IsUnit A) (X : Matrix J₁ J₂ ℝ) : A⁻¹ * (A * X) = X := by
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA), Matrix.one_mul]

private lemma isUnit_of_posDef_sqrt {J : Type*} [Fintype J] [DecidableEq J] {P : Matrix J J ℝ}
    (hP : P.PosDef) : IsUnit (CFC.sqrt P) := by
  have hdet : (CFC.sqrt P).det ≠ 0 := by
    rw [hP.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hP.posSemidef.det_nonneg]
    exact (Real.sqrt_pos.mpr hP.det_pos).ne'
  exact (CFC.sqrt P).isUnit_iff_isUnit_det.mpr hdet.isUnit

private lemma sqrt_mul_inv_eq_inv_sqrt {J : Type*} [Fintype J] [DecidableEq J]
    {P : Matrix J J ℝ} (hP : P.PosDef) : CFC.sqrt P * P⁻¹ = (CFC.sqrt P)⁻¹ := by
  have hS_det := (CFC.sqrt P).isUnit_iff_isUnit_det.mp (isUnit_of_posDef_sqrt hP)
  have hP_nonneg : 0 ≤ P := hP.posSemidef.nonneg
  have hsq : CFC.sqrt P * CFC.sqrt P = P := by rw [← sq, CFC.sq_sqrt P]
  have hsq_inv : (CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹ = P⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc P * ((CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹)
        = (CFC.sqrt P * CFC.sqrt P) * ((CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹) := by
          conv_lhs => arg 1; rw [← hsq]
      _ = CFC.sqrt P * (CFC.sqrt P * (CFC.sqrt P)⁻¹) * (CFC.sqrt P)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hS_det, Matrix.mul_one, Matrix.mul_nonsing_inv _ hS_det]
  rw [← hsq_inv, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hS_det, Matrix.one_mul]

private lemma posDef_sqrt_inv_conj {J : Type*} [Fintype J] [DecidableEq J]
    {A P : Matrix J J ℝ} (hA : A.PosDef) (hP : P.PosDef) :
    ((CFC.sqrt P)⁻¹ * A * (CFC.sqrt P)⁻¹).PosDef := by
  have hP_nonneg : 0 ≤ P := hP.posSemidef.nonneg
  have hS_symm : (CFC.sqrt P).IsSymm := by simpa only [sub_zero] using (CFC.sqrt_nonneg P).1.isSymm
  have hSinv_symm : ((CFC.sqrt P)⁻¹).IsSymm := by rw [IsSymm, transpose_nonsing_inv, hS_symm.eq]
  have h := hA.conjTranspose_mul_mul_same
    (mulVec_injective_of_isUnit (isUnit_inv_of_isUnit (isUnit_of_posDef_sqrt hP)))
  rwa [conjTranspose_eq_transpose_of_trivial, hSinv_symm.eq] at h

private lemma sqrt_inv_conj_inv {J : Type*} [Fintype J] [DecidableEq J]
    {A P : Matrix J J ℝ} (hA : A.PosDef) (hP : P.PosDef) :
    ((CFC.sqrt P)⁻¹ * A * (CFC.sqrt P)⁻¹)⁻¹ = CFC.sqrt P * A⁻¹ * CFC.sqrt P := by
  have hS_det := (CFC.sqrt P).isUnit_iff_isUnit_det.mp (isUnit_of_posDef_sqrt hP)
  have hA_det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  refine Matrix.inv_eq_right_inv ?_
  calc (CFC.sqrt P)⁻¹ * A * (CFC.sqrt P)⁻¹ * (CFC.sqrt P * A⁻¹ * CFC.sqrt P)
      = ((CFC.sqrt P)⁻¹ * A * ((CFC.sqrt P)⁻¹ * CFC.sqrt P)) * (A⁻¹ * CFC.sqrt P) := by
        simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt P)⁻¹ * (A * A⁻¹ * CFC.sqrt P) := by
        rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_one, Matrix.mul_assoc (CFC.sqrt P)⁻¹ A,
          ← Matrix.mul_assoc A A⁻¹]
    _ = 1 := by
        rw [Matrix.mul_nonsing_inv _ hA_det, Matrix.one_mul, Matrix.nonsing_inv_mul _ hS_det]

end Helpers

section Defs

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- State quadruple `(X_j, R_j, Z_j, P_j)` of preconditioned global CG for `P⁻¹ A X = P⁻¹ B`. -/
def globalCGState (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) :
    ℕ → Matrix I J ℝ × Matrix I J ℝ × Matrix I J ℝ × Matrix I J ℝ
  | 0 => let R₀ := B - A * X₀; let Z₀ := P⁻¹ * R₀; (X₀, R₀, Z₀, Z₀)
  | j + 1 =>
      let st := globalCGState A P B X₀ j
      let α := ⟪st.2.1, st.2.2.1⟫_ℝ / ⟪A * st.2.2.2, st.2.2.2⟫_ℝ
      let R' := st.2.1 - α • (A * st.2.2.2); let Z' := P⁻¹ * R'
      let β := ⟪R', Z'⟫_ℝ / ⟪st.2.1, st.2.2.1⟫_ℝ
      (st.1 + α • st.2.2.2, R', Z', Z' + β • st.2.2.2)

/-- `j`-th iterate `X_j` of preconditioned global CG. -/
def globalCGX (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) (j : ℕ) : Matrix I J ℝ :=
  (globalCGState A P B X₀ j).1
/-- `j`-th residual `R_j` of preconditioned global CG. -/
def globalCGR (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) (j : ℕ) : Matrix I J ℝ :=
  (globalCGState A P B X₀ j).2.1
/-- `j`-th preconditioned residual `Z_j = P⁻¹ R_j` of preconditioned global CG. -/
def globalCGZ (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) (j : ℕ) : Matrix I J ℝ :=
  (globalCGState A P B X₀ j).2.2.1
/-- `j`-th search direction `P_j` of preconditioned global CG. -/
def globalCGDir (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) (j : ℕ) : Matrix I J ℝ :=
  (globalCGState A P B X₀ j).2.2.2
/-- Step length `α_j` of preconditioned global CG. -/
def globalCGAlpha (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) (j : ℕ) : ℝ :=
  ⟪globalCGR A P B X₀ j, globalCGZ A P B X₀ j⟫_ℝ /
    ⟪A * globalCGDir A P B X₀ j, globalCGDir A P B X₀ j⟫_ℝ
/-- Direction-update parameter `β_j` of preconditioned global CG. -/
def globalCGBeta (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) (j : ℕ) : ℝ :=
  ⟪globalCGR A P B X₀ (j + 1), globalCGZ A P B X₀ (j + 1)⟫_ℝ /
    ⟪globalCGR A P B X₀ j, globalCGZ A P B X₀ j⟫_ℝ
/-- Initial iterate `X_0`. -/
@[simp] theorem globalCGX_zero (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) :
    globalCGX A P B X₀ 0 = X₀ := rfl
/-- Initial residual `R_0 = B - A X_0`. -/
@[simp] theorem globalCGR_zero (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) :
    globalCGR A P B X₀ 0 = B - A * X₀ := rfl
/-- Initial preconditioned residual `Z_0 = P⁻¹ (B - A X_0)`. -/
@[simp] theorem globalCGZ_zero (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) :
    globalCGZ A P B X₀ 0 = P⁻¹ * (B - A * X₀) := rfl
/-- Initial search direction `P_0 = Z_0`. -/
@[simp] theorem globalCGDir_zero (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) :
    globalCGDir A P B X₀ 0 = P⁻¹ * (B - A * X₀) := rfl
/-- Recurrence `X_{j+1} = X_j + α_j P_j`. -/
theorem globalCGX_succ (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) (j : ℕ) :
    globalCGX A P B X₀ (j + 1) =
      globalCGX A P B X₀ j + globalCGAlpha A P B X₀ j • globalCGDir A P B X₀ j := rfl
/-- Recurrence `R_{j+1} = R_j - α_j A P_j`. -/
theorem globalCGR_succ (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) (j : ℕ) :
    globalCGR A P B X₀ (j + 1) =
      globalCGR A P B X₀ j - globalCGAlpha A P B X₀ j • (A * globalCGDir A P B X₀ j) := rfl
/-- Recurrence `Z_{j+1} = P⁻¹ R_{j+1}`. -/
theorem globalCGZ_succ (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) (j : ℕ) :
    globalCGZ A P B X₀ (j + 1) = P⁻¹ * globalCGR A P B X₀ (j + 1) := rfl
/-- Recurrence `P_{j+1} = Z_{j+1} + β_j P_j`. -/
theorem globalCGDir_succ (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) (j : ℕ) :
    globalCGDir A P B X₀ (j + 1) =
      globalCGZ A P B X₀ (j + 1) + globalCGBeta A P B X₀ j • globalCGDir A P B X₀ j := rfl
/-- Residual identity `R_j = B - A X_j`. -/
theorem globalCGR_eq_sub_mul (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) (j : ℕ) :
    globalCGR A P B X₀ j = B - A * globalCGX A P B X₀ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [globalCGR_succ, globalCGX_succ, ih, Matrix.mul_add, Matrix.mul_smul]; abel
/-- Preconditioned residual identity `Z_j = P⁻¹ R_j`. -/
theorem globalCGZ_eq_inv_mul (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) (j : ℕ) :
    globalCGZ A P B X₀ j = P⁻¹ * globalCGR A P B X₀ j := by cases j <;> rfl
/-- Block Krylov subspace `𝒦_k(P⁻¹ A, Z_0)` spanned by `{(P⁻¹ A)^i Z_0 | i < k}`. -/
def globalCGKrylov (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) (k : ℕ) :
    Submodule ℝ (Matrix I J ℝ) :=
  Submodule.span ℝ ((fun i : ℕ ↦ (P⁻¹ * A) ^ i * globalCGZ A P B X₀ 0) '' Set.Iio k)
/-- Definitional expansion of `globalCGKrylov`. -/
theorem globalCGKrylov_def (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) (k : ℕ) :
    globalCGKrylov A P B X₀ k =
      Submodule.span ℝ ((fun i : ℕ ↦ (P⁻¹ * A) ^ i * globalCGZ A P B X₀ 0) '' Set.Iio k) := rfl

omit [DecidableEq I] in
private lemma frobenius_inner_smul_left (c : ℝ) (X Y : Matrix I J ℝ) :
    ⟪c • X, Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  simp only [frobenius_inner_eq_dotProduct_vec, vec_smul, smul_dotProduct, smul_eq_mul]

omit [DecidableEq I] in
private lemma frobenius_inner_smul_right (c : ℝ) (X Y : Matrix I J ℝ) :
    ⟪X, c • Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  simp only [frobenius_inner_eq_dotProduct_vec, vec_smul, dotProduct_smul, smul_eq_mul]

omit [DecidableEq I] in
private lemma frobenius_inner_pos_of_posDef {M : Matrix I I ℝ} (hM : M.PosDef)
    {X : Matrix I J ℝ} (hX : X ≠ 0) : 0 < ⟪X, M * X⟫_ℝ := by
  classical
  rw [frobenius_inner_eq_dotProduct_vec, ← one_kronecker_mulVec_vec]
  simpa [star_trivial] using (PosDef.one_kronecker hM).dotProduct_mulVec_pos
    (fun h ↦ hX (vec_inj.mp h))

omit [DecidableEq I] in
private lemma frobenius_inner_symm_mul {M : Matrix I I ℝ} (hM : M.IsSymm)
    (X Y : Matrix I J ℝ) : ⟪M * X, Y⟫_ℝ = ⟪X, M * Y⟫_ℝ := by
  rw [frobenius_inner_mul_left, hM.eq]

private lemma mul_inv_mul_mem_globalCGKrylov (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) (k : ℕ)
    {W : Matrix I J ℝ} (hW : W ∈ globalCGKrylov A P B X₀ k) :
    (P⁻¹ * A) * W ∈ globalCGKrylov A P B X₀ (k + 1) := by
  let f : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ :=
    { toFun := fun Y ↦ (P⁻¹ * A) * Y, map_add' := fun X Y ↦ Matrix.mul_add (P⁻¹ * A) X Y
      map_smul' := fun c X ↦ Matrix.mul_smul (P⁻¹ * A) c X }
  have hle : (globalCGKrylov A P B X₀ k).map f ≤ globalCGKrylov A P B X₀ (k + 1) := by
    rw [globalCGKrylov, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨i + 1, Nat.succ_lt_succ hi, by
      simp [f, pow_succ', Matrix.mul_assoc]⟩
  exact hle (Submodule.mem_map_of_mem hW)

private lemma globalCGR_succ_of_eq_zero (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) {k : ℕ}
    (hk : globalCGR A P B X₀ k = 0) :
    globalCGR A P B X₀ (k + 1) = 0 ∧ globalCGZ A P B X₀ (k + 1) = 0 ∧
      globalCGDir A P B X₀ (k + 1) = 0 ∧ globalCGX A P B X₀ (k + 1) = globalCGX A P B X₀ k := by
  have hα : globalCGAlpha A P B X₀ k = 0 := by simp [globalCGAlpha, hk]
  have hR1 : globalCGR A P B X₀ (k + 1) = 0 := by rw [globalCGR_succ, hk, hα, zero_smul, sub_zero]
  have hZ1 : globalCGZ A P B X₀ (k + 1) = 0 := by rw [globalCGZ_succ, hR1, Matrix.mul_zero]
  have hβ : globalCGBeta A P B X₀ k = 0 := by simp [globalCGBeta, hR1]
  exact ⟨hR1, hZ1, by rw [globalCGDir_succ, hZ1, hβ, zero_smul, add_zero],
    by rw [globalCGX_succ, hα, zero_smul, add_zero]⟩

private lemma globalCGR_eq_zero_of_le (A P : Matrix I I ℝ) (B X₀ : Matrix I J ℝ) {i k : ℕ}
    (hi : globalCGR A P B X₀ i = 0) (hik : i ≤ k) :
    globalCGR A P B X₀ k = 0 ∧ globalCGX A P B X₀ k = globalCGX A P B X₀ i := by
  induction k, hik using Nat.le_induction with
  | base => exact ⟨hi, rfl⟩
  | succ m _ ih =>
      have h := globalCGR_succ_of_eq_zero A P B X₀ ih.1
      exact ⟨h.1, h.2.2.2.trans ih.2⟩

private lemma globalCG_invariants {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef)
    (B X₀ : Matrix I J ℝ) (k : ℕ) :
    (globalCGX A P B X₀ k - X₀ ∈ globalCGKrylov A P B X₀ k) ∧
    (globalCGZ A P B X₀ k ∈ globalCGKrylov A P B X₀ (k + 1)) ∧
    (globalCGDir A P B X₀ k ∈ globalCGKrylov A P B X₀ (k + 1)) ∧
    (∀ i < k, ⟪globalCGR A P B X₀ k, globalCGZ A P B X₀ i⟫_ℝ = 0 ∧
      ⟪globalCGR A P B X₀ k, globalCGDir A P B X₀ i⟫_ℝ = 0 ∧
      ⟪A * globalCGDir A P B X₀ k, globalCGDir A P B X₀ i⟫_ℝ = 0) ∧
    (∀ W ∈ globalCGKrylov A P B X₀ k, ⟪globalCGR A P B X₀ k, W⟫_ℝ = 0) ∧
    (globalCGR A P B X₀ k ≠ 0 →
      globalCGKrylov A P B X₀ (k + 1) =
        globalCGKrylov A P B X₀ k ⊔ (ℝ ∙ globalCGDir A P B X₀ k) ∧
      0 < ⟪globalCGR A P B X₀ k, globalCGZ A P B X₀ k⟫_ℝ ∧
      0 < ⟪A * globalCGDir A P B X₀ k, globalCGDir A P B X₀ k⟫_ℝ ∧
      globalCGAlpha A P B X₀ k ≠ 0) := by
  have hPinv := hP.inv; have hAs := hA.isHermitian.isSymm; have hPs := hPinv.isHermitian.isSymm
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
        have hK0 : globalCGKrylov A P B X₀ 0 = ⊥ := by
          rw [globalCGKrylov, show Set.Iio (0 : ℕ) = ∅ by ext; simp, Set.image_empty,
            Submodule.span_empty]
        refine ⟨by rw [globalCGX_zero, sub_self]; exact Submodule.zero_mem _,
          Submodule.subset_span ⟨0, Set.mem_Iio.mpr zero_lt_one, by simp⟩,
          Submodule.subset_span ⟨0, Set.mem_Iio.mpr zero_lt_one, by simp⟩,
          fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
          fun W hW ↦ by rw [hK0, Submodule.mem_bot] at hW; rw [hW, inner_zero_right],
          fun hR0 ↦ ?_⟩
        have hRZ : 0 < ⟪globalCGR A P B X₀ 0, globalCGZ A P B X₀ 0⟫_ℝ := by
          rw [globalCGZ_eq_inv_mul]; exact frobenius_inner_pos_of_posDef hPinv hR0
        have hAD : 0 < ⟪A * globalCGDir A P B X₀ 0, globalCGDir A P B X₀ 0⟫_ℝ := by
          rw [real_inner_comm]
          exact frobenius_inner_pos_of_posDef hA fun h0 ↦ by
            have hZ0 : globalCGZ A P B X₀ 0 = 0 := h0
            rw [hZ0, inner_zero_right] at hRZ; exact lt_irrefl 0 hRZ
        refine ⟨?_, hRZ, hAD, div_ne_zero hRZ.ne' hAD.ne'⟩
        rw [hK0, bot_sup_eq, globalCGKrylov, show Set.Iio (1 : ℕ) = {0} by ext; simp,
          Set.image_singleton, pow_zero, Matrix.one_mul, globalCGDir_zero, globalCGZ_zero]
    | succ k =>
        have ih_le : ∀ j ≤ k, _ := fun j hj ↦ ih j (Nat.lt_succ_of_le hj)
        rcases ih_le k le_rfl with ⟨hX_mem, hZ_mem, hD_mem, h_orth, _, h_ne⟩
        by_cases hRk : globalCGR A P B X₀ k = 0
        · obtain ⟨hR1, hZ1, hD1, hX1⟩ := globalCGR_succ_of_eq_zero A P B X₀ hRk
          refine ⟨?_, by rw [hZ1]; exact Submodule.zero_mem _,
            by rw [hD1]; exact Submodule.zero_mem _, fun i _ ↦ by simp [hR1, hD1],
            fun W _ ↦ by simp [hR1], fun hne ↦ absurd hR1 hne⟩
          rw [hX1]
          exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ k))) hX_mem
        · obtain ⟨hK_span, hRZ_k, hAD_k, _⟩ := h_ne hRk
          have hK_mono : globalCGKrylov A P B X₀ k ≤ globalCGKrylov A P B X₀ (k + 1) :=
            Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ k)))
          have hK_mono1 : globalCGKrylov A P B X₀ (k + 1) ≤ globalCGKrylov A P B X₀ (k + 2) :=
            Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ (k + 1))))
          have hX1_mem : globalCGX A P B X₀ (k + 1) - X₀ ∈ globalCGKrylov A P B X₀ (k + 1) := by
            rw [globalCGX_succ, show globalCGX A P B X₀ k +
                globalCGAlpha A P B X₀ k • globalCGDir A P B X₀ k - X₀ =
              (globalCGX A P B X₀ k - X₀) + globalCGAlpha A P B X₀ k • globalCGDir A P B X₀ k
              by abel]
            exact Submodule.add_mem _ (hK_mono hX_mem) (Submodule.smul_mem _ _ hD_mem)
          have hZ1_mem : globalCGZ A P B X₀ (k + 1) ∈ globalCGKrylov A P B X₀ (k + 2) := by
            rw [globalCGZ_succ, globalCGR_succ, Matrix.mul_sub, Matrix.mul_smul,
              ← globalCGZ_eq_inv_mul, ← Matrix.mul_assoc]
            exact Submodule.sub_mem _ (hK_mono1 hZ_mem)
              (Submodule.smul_mem _ _ (mul_inv_mul_mem_globalCGKrylov A P B X₀ (k + 1) hD_mem))
          have hD1_mem : globalCGDir A P B X₀ (k + 1) ∈ globalCGKrylov A P B X₀ (k + 2) :=
            Submodule.add_mem _ hZ1_mem (Submodule.smul_mem _ _ (hK_mono1 hD_mem))
          have hRD_k : ⟪globalCGR A P B X₀ k, globalCGDir A P B X₀ k⟫_ℝ =
              ⟪globalCGR A P B X₀ k, globalCGZ A P B X₀ k⟫_ℝ := by
            cases k with
            | zero => rfl
            | succ j => rw [globalCGDir_succ, inner_add_right, frobenius_inner_smul_right,
                (h_orth j (Nat.lt_succ_self j)).2.1, mul_zero, add_zero]
          have hα_mul : globalCGAlpha A P B X₀ k *
              ⟪A * globalCGDir A P B X₀ k, globalCGDir A P B X₀ k⟫_ℝ =
              ⟪globalCGR A P B X₀ k, globalCGZ A P B X₀ k⟫_ℝ := div_mul_cancel₀ _ hAD_k.ne'
          have hR1_D_lt : ∀ i < k + 1,
              ⟪globalCGR A P B X₀ (k + 1), globalCGDir A P B X₀ i⟫_ℝ = 0 := fun i hi ↦ by
            rw [globalCGR_succ, inner_sub_left, frobenius_inner_smul_left]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | hi_eq
            · rw [(h_orth i hi_lt).2.1, (h_orth i hi_lt).2.2, mul_zero, sub_zero]
            · subst hi_eq; rw [hRD_k, hα_mul, sub_self]
          have hR1_Z_lt : ∀ i < k + 1,
              ⟪globalCGR A P B X₀ (k + 1), globalCGZ A P B X₀ i⟫_ℝ = 0 := fun i hi ↦ by
            cases i with
            | zero => simpa [globalCGDir_zero, globalCGZ_zero] using hR1_D_lt 0 hi
            | succ j =>
                rw [show globalCGZ A P B X₀ (j + 1) = globalCGDir A P B X₀ (j + 1) -
                    globalCGBeta A P B X₀ j • globalCGDir A P B X₀ j by rw [globalCGDir_succ]; abel,
                  inner_sub_right, frobenius_inner_smul_right, hR1_D_lt (j + 1) hi,
                  hR1_D_lt j (Nat.lt_of_succ_lt hi), mul_zero, sub_zero]
          have hK_span_all : globalCGKrylov A P B X₀ (k + 1) =
              Submodule.span ℝ ((fun i ↦ globalCGDir A P B X₀ i) '' Set.Iio (k + 1)) := by
            have hle_m : ∀ m ≤ k, globalCGKrylov A P B X₀ (m + 1) =
                Submodule.span ℝ ((fun i ↦ globalCGDir A P B X₀ i) '' Set.Iio (m + 1)) := by
              intro m hm; induction m with
              | zero => rw [globalCGKrylov, show Set.Iio (1 : ℕ) = {0} by ext; simp,
                  Set.image_singleton, Set.image_singleton, pow_zero, Matrix.one_mul,
                  globalCGDir_zero, globalCGZ_zero]
              | succ t iht =>
                  have hRt : globalCGR A P B X₀ (t + 1) ≠ 0 := fun h0 ↦
                    hRk (globalCGR_eq_zero_of_le A P B X₀ h0 hm).1
                  rw [(ih_le (t + 1) hm).2.2.2.2.2 hRt |>.1, iht (Nat.le_of_succ_le hm),
                    show Set.Iio (t + 2) = insert (t + 1) (Set.Iio (t + 1)) by
                      ext x; simp [Nat.lt_succ_iff], Set.image_insert_eq, Submodule.span_insert,
                    sup_comm]
            exact hle_m k le_rfl
          have hR1_korth : ∀ W ∈ globalCGKrylov A P B X₀ (k + 1),
              ⟪globalCGR A P B X₀ (k + 1), W⟫_ℝ = 0 := fun W hW ↦ by
            rw [hK_span_all] at hW
            refine Submodule.span_induction (fun _ ⟨i, hi, heq⟩ ↦ heq ▸ hR1_D_lt i hi)
              (inner_zero_right _) (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
              (fun c _ _ ha ↦ by rw [frobenius_inner_smul_right, ha, mul_zero]) hW
          have hinvA_D : ∀ i ≤ k, (P⁻¹ * A) * globalCGDir A P B X₀ i =
              (globalCGAlpha A P B X₀ i)⁻¹ •
                (globalCGZ A P B X₀ i - globalCGZ A P B X₀ (i + 1)) := fun i hik ↦ by
            have hRi : globalCGR A P B X₀ i ≠ 0 := fun h0 ↦
              hRk (globalCGR_eq_zero_of_le A P B X₀ h0 hik).1
            have hαi : globalCGAlpha A P B X₀ i ≠ 0 := (ih_le i hik).2.2.2.2.2 hRi |>.2.2.2
            have hZsub : globalCGZ A P B X₀ i - globalCGZ A P B X₀ (i + 1) =
                globalCGAlpha A P B X₀ i • ((P⁻¹ * A) * globalCGDir A P B X₀ i) := by
              rw [globalCGZ_eq_inv_mul, globalCGZ_succ, globalCGR_succ, Matrix.mul_sub,
                Matrix.mul_smul, ← Matrix.mul_assoc, sub_sub_cancel]
            rw [hZsub, smul_smul, inv_mul_cancel₀ hαi, one_smul]
          have hD1_AD : ∀ i < k + 1,
              ⟪A * globalCGDir A P B X₀ (k + 1), globalCGDir A P B X₀ i⟫_ℝ = 0 := fun i hi ↦ by
            have hik : i ≤ k := Nat.lt_succ_iff.mp hi
            rw [globalCGDir_succ, Matrix.mul_add, Matrix.mul_smul, inner_add_left,
              frobenius_inner_smul_left]
            rw [show ⟪A * globalCGZ A P B X₀ (k + 1), globalCGDir A P B X₀ i⟫_ℝ =
                ⟪globalCGR A P B X₀ (k + 1), (P⁻¹ * A) * globalCGDir A P B X₀ i⟫_ℝ by
              rw [frobenius_inner_symm_mul hAs, globalCGZ_succ, frobenius_inner_symm_mul hPs,
                Matrix.mul_assoc], hinvA_D i hik, frobenius_inner_smul_right, inner_sub_right]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | hi_eq
            · rw [hR1_Z_lt i hi, hR1_Z_lt (i + 1) (Nat.succ_lt_succ hi_lt), sub_zero, mul_zero,
                zero_add, (h_orth i hi_lt).2.2, mul_zero]
            · subst hi_eq
              rw [hR1_Z_lt i (Nat.lt_succ_self i), zero_sub, mul_neg,
                show globalCGBeta A P B X₀ i *
                    ⟪A * globalCGDir A P B X₀ i, globalCGDir A P B X₀ i⟫_ℝ =
                  (globalCGAlpha A P B X₀ i)⁻¹ *
                    ⟪globalCGR A P B X₀ (i + 1), globalCGZ A P B X₀ (i + 1)⟫_ℝ by
                  simp only [globalCGBeta, globalCGAlpha]; field_simp [hRZ_k.ne', hAD_k.ne']]; ring
          refine ⟨hX1_mem, hZ1_mem, hD1_mem, fun i hi ↦
            ⟨hR1_Z_lt i hi, hR1_D_lt i hi, hD1_AD i hi⟩, hR1_korth, fun hR1 ↦ ?_⟩
          have hRZ_1 : 0 < ⟪globalCGR A P B X₀ (k + 1), globalCGZ A P B X₀ (k + 1)⟫_ℝ := by
            rw [globalCGZ_succ]; exact frobenius_inner_pos_of_posDef hPinv hR1
          have hRD_1 : ⟪globalCGR A P B X₀ (k + 1), globalCGDir A P B X₀ (k + 1)⟫_ℝ =
              ⟪globalCGR A P B X₀ (k + 1), globalCGZ A P B X₀ (k + 1)⟫_ℝ := by
            rw [globalCGDir_succ, inner_add_right, frobenius_inner_smul_right,
              hR1_D_lt k (Nat.lt_succ_self k), mul_zero, add_zero]
          have hAD_1 : 0 < ⟪A * globalCGDir A P B X₀ (k + 1), globalCGDir A P B X₀ (k + 1)⟫_ℝ := by
            rw [real_inner_comm]
            exact frobenius_inner_pos_of_posDef hA fun h0 ↦ by
              rw [h0, inner_zero_right] at hRD_1; linarith
          have hK_eq_next : globalCGKrylov A P B X₀ (k + 2) =
              globalCGKrylov A P B X₀ (k + 1) ⊔ (ℝ ∙ globalCGDir A P B X₀ (k + 1)) := by
            refine le_antisymm ?_ (sup_le hK_mono1
              ((Submodule.span_singleton_le_iff_mem _ _).mpr hD1_mem))
            rw [globalCGKrylov, show Set.Iio (k + 2) = insert (k + 1) (Set.Iio (k + 1)) by
              ext x; simp [Nat.lt_succ_iff], Set.image_insert_eq, Submodule.span_insert, sup_comm]
            refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
            have hpow_k : (P⁻¹ * A) ^ k * globalCGZ A P B X₀ 0 ∈
                globalCGKrylov A P B X₀ k ⊔ (ℝ ∙ globalCGDir A P B X₀ k) := by
              rw [← hK_span]; exact Submodule.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩
            rcases Submodule.mem_sup.mp hpow_k with ⟨w, hw, y, hy, hwy⟩
            rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
            rw [show (P⁻¹ * A) ^ (k + 1) * globalCGZ A P B X₀ 0 =
                (P⁻¹ * A) * w + c • ((P⁻¹ * A) * globalCGDir A P B X₀ k) by
              rw [pow_succ', Matrix.mul_assoc, ← hwy, Matrix.mul_add, Matrix.mul_smul]]
            have hZ1_in : globalCGZ A P B X₀ (k + 1) ∈ globalCGKrylov A P B X₀ (k + 1) ⊔
                (ℝ ∙ globalCGDir A P B X₀ (k + 1)) := by
              rw [show globalCGZ A P B X₀ (k + 1) = globalCGDir A P B X₀ (k + 1) -
                  globalCGBeta A P B X₀ k • globalCGDir A P B X₀ k by rw [globalCGDir_succ]; abel]
              exact Submodule.sub_mem _
                (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
                (Submodule.mem_sup_left (Submodule.smul_mem _ _ hD_mem))
            exact Submodule.add_mem _
              (Submodule.mem_sup_left (mul_inv_mul_mem_globalCGKrylov A P B X₀ k hw))
              (Submodule.smul_mem _ _ (by
                rw [hinvA_D k le_rfl]
                exact Submodule.smul_mem _ _ (Submodule.sub_mem _
                  (Submodule.mem_sup_left hZ_mem) hZ1_in)))
          exact ⟨hK_eq_next, hRZ_1, hAD_1, div_ne_zero hRZ_1.ne' hAD_1.ne'⟩

/-- **Mutual Frobenius orthogonality of preconditioned global CG** for SPD `A, P`. -/
theorem globalCG_orthog {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef)
    (B X₀ : Matrix I J ℝ) {i j : ℕ} (hij : i < j) :
    ⟪globalCGR A P B X₀ j, globalCGZ A P B X₀ i⟫_ℝ = 0 ∧
    ⟪globalCGR A P B X₀ j, globalCGDir A P B X₀ i⟫_ℝ = 0 ∧
    ⟪A * globalCGDir A P B X₀ j, globalCGDir A P B X₀ i⟫_ℝ = 0 :=
  (globalCG_invariants hA hP B X₀ j).2.2.2.1 i hij

/-- Krylov subspace membership and Galerkin orthogonality of `globalCGX` and `globalCGR`. -/
theorem globalCG_mem_krylov_and_orthog {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef)
    (B X₀ : Matrix I J ℝ) (j : ℕ) :
    globalCGX A P B X₀ j - X₀ ∈ globalCGKrylov A P B X₀ j ∧
      ∀ W ∈ globalCGKrylov A P B X₀ j, ⟪globalCGR A P B X₀ j, W⟫_ℝ = 0 :=
  ⟨(globalCG_invariants hA hP B X₀ j).1, (globalCG_invariants hA hP B X₀ j).2.2.2.2.1⟩

/-- **Frobenius energy-norm optimality of preconditioned global CG**. -/
theorem isLeast_frobEnergy_globalCGX {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef)
    (B X₀ : Matrix I J ℝ) (j : ℕ) :
    let X_star := A⁻¹ * B
    let E : Matrix I J ℝ → ℝ := fun Y ↦ ⟪A * (Y - X_star), Y - X_star⟫_ℝ
    IsLeast {e : ℝ | ∃ Y, Y - X₀ ∈ globalCGKrylov A P B X₀ j ∧ E Y = e}
      (E (globalCGX A P B X₀ j)) := by
  intro X_star E
  obtain ⟨hmem, horth⟩ := globalCG_mem_krylov_and_orthog hA hP B X₀ j
  refine ⟨⟨globalCGX A P B X₀ j, hmem, rfl⟩, ?_⟩; rintro _ ⟨Y, hY, rfl⟩
  let D := Y - globalCGX A P B X₀ j
  have hD_mem : D ∈ globalCGKrylov A P B X₀ j := by
    rw [show D = (Y - X₀) - (globalCGX A P B X₀ j - X₀) by simp [D]]
    exact Submodule.sub_mem _ hY hmem
  have hcross : ⟪A * (globalCGX A P B X₀ j - X_star), D⟫_ℝ = 0 := by
    rw [show A * (globalCGX A P B X₀ j - X_star) = -globalCGR A P B X₀ j by
        rw [Matrix.mul_sub, mul_inv_cancel_left_mat hA.isUnit, globalCGR_eq_sub_mul]; abel,
      inner_neg_left, horth D hD_mem, neg_zero]
  have hcross' : ⟪A * D, globalCGX A P B X₀ j - X_star⟫_ℝ = 0 := by
    rw [frobenius_inner_symm_mul hA.isHermitian.isSymm, real_inner_comm, hcross]
  have hD_nonneg : 0 ≤ ⟪A * D, D⟫_ℝ := by
    by_cases hD0 : D = 0
    · simp [hD0]
    · rw [real_inner_comm]; exact (frobenius_inner_pos_of_posDef hA hD0).le
  dsimp only [E]
  rw [show Y - X_star = (globalCGX A P B X₀ j - X_star) + D by simp [D],
    Matrix.mul_add, inner_add_left, inner_add_right, inner_add_right, hcross, hcross']; linarith

private lemma aeval_one_kronecker [DecidableEq J] {A : Matrix I I ℝ} (p : ℝ[X]) :
    aeval ((1 : Matrix J J ℝ) ⊗ₖ A) p = (1 : Matrix J J ℝ) ⊗ₖ aeval A p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, kronecker_add]
  | monomial n c =>
      have hpow : ∀ m : ℕ, ((1 : Matrix J J ℝ) ⊗ₖ A) ^ m = (1 : Matrix J J ℝ) ⊗ₖ (A ^ m) := by
        intro m; induction m with
        | zero => simp
        | succ m ihm => rw [pow_succ, ihm, ← mul_kronecker_mul, Matrix.one_mul, ← pow_succ]
      rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, hpow,
        kronecker_smul]

private lemma one_kronecker_sqrt_inv_conj_inv_mul [DecidableEq J] {A P : Matrix I I ℝ}
    (hA : A.PosDef) (hP : P.PosDef) (B : Matrix I J ℝ) :
    (((1 : Matrix J J ℝ) ⊗ₖ ((CFC.sqrt P)⁻¹ * A * (CFC.sqrt P)⁻¹))⁻¹) *ᵥ
        ((CFC.sqrt P)⁻¹ * B).vec = (CFC.sqrt P * (A⁻¹ * B)).vec := by
  have hS_unit := isUnit_of_posDef_sqrt hP
  have hAt : ((CFC.sqrt P)⁻¹ * A * (CFC.sqrt P)⁻¹).PosDef := posDef_sqrt_inv_conj hA hP
  have hAt_det := ((CFC.sqrt P)⁻¹ * A * (CFC.sqrt P)⁻¹).isUnit_iff_isUnit_det.mp hAt.isUnit
  have hK_inv : ((1 : Matrix J J ℝ) ⊗ₖ ((CFC.sqrt P)⁻¹ * A * (CFC.sqrt P)⁻¹))⁻¹ =
      (1 : Matrix J J ℝ) ⊗ₖ (CFC.sqrt P * A⁻¹ * CFC.sqrt P) := by
    rw [← sqrt_inv_conj_inv hA hP]; refine Matrix.inv_eq_right_inv ?_
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_nonsing_inv _ hAt_det, one_kronecker_one]
  rw [hK_inv, one_kronecker_mulVec_vec]; congr 1
  calc CFC.sqrt P * A⁻¹ * CFC.sqrt P * ((CFC.sqrt P)⁻¹ * B)
      = CFC.sqrt P * A⁻¹ * (CFC.sqrt P * (CFC.sqrt P)⁻¹) * B := by simp only [Matrix.mul_assoc]
    _ = CFC.sqrt P * (A⁻¹ * B) := by
        rw [Matrix.mul_nonsing_inv _ ((CFC.sqrt P).isUnit_iff_isUnit_det.mp hS_unit),
          Matrix.mul_one, Matrix.mul_assoc]

/-- **Bridge from preconditioned global CG to `Matrix.cgIterate`**. -/
theorem globalCGX_eq_cgIterate [DecidableEq J] {A P : Matrix I I ℝ} (hA : A.PosDef)
    (hP : P.PosDef) (B X₀ : Matrix I J ℝ) (j : ℕ) :
    WithLp.toLp 2 (CFC.sqrt P * globalCGX A P B X₀ j).vec =
      ((1 : Matrix J J ℝ) ⊗ₖ ((CFC.sqrt P)⁻¹ * A * (CFC.sqrt P)⁻¹)).cgIterate
        (WithLp.toLp 2 ((CFC.sqrt P)⁻¹ * B).vec)
        (WithLp.toLp 2 (CFC.sqrt P * X₀).vec) j := by
  let S := CFC.sqrt P; let At := S⁻¹ * A * S⁻¹; let Bt := S⁻¹ * B; let X0t := S * X₀
  have hS_unit := isUnit_of_posDef_sqrt hP; have hS_det := S.isUnit_iff_isUnit_det.mp hS_unit
  have hS_symm : S.IsSymm := by
    have hP_nonneg : 0 ≤ P := hP.posSemidef.nonneg
    simpa only [sub_zero] using (CFC.sqrt_nonneg P).1.isSymm
  have hSinv_symm : (S⁻¹).IsSymm := by rw [IsSymm, transpose_nonsing_inv, hS_symm.eq]
  have hAt : At.PosDef := posDef_sqrt_inv_conj hA hP
  have hK_pd : ((1 : Matrix J J ℝ) ⊗ₖ At).PosDef := PosDef.one_kronecker hAt
  let toEuc : Matrix I J ℝ → EuclideanSpace ℝ (J × I) := fun M ↦ WithLp.toLp 2 M.vec
  have hmul_S : ∀ Y : Matrix I J ℝ, Bt - At * (S * Y) = S⁻¹ * (B - A * Y) := fun Y ↦ by
    calc Bt - At * (S * Y) = S⁻¹ * B - S⁻¹ * A * (S⁻¹ * S) * Y := by
          simp only [Bt, At, Matrix.mul_assoc]
      _ = S⁻¹ * (B - A * Y) := by
          rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_assoc]
  have hr0_eq : toEuc Bt - ((1 : Matrix J J ℝ) ⊗ₖ At).toEuclideanLin (toEuc X0t) =
      toEuc (S⁻¹ * globalCGR A P B X₀ 0) := by
    apply WithLp.ofLp_injective 2
    change Bt.vec - ((1 : Matrix J J ℝ) ⊗ₖ At) *ᵥ X0t.vec = (S⁻¹ * globalCGR A P B X₀ 0).vec
    rw [one_kronecker_mulVec_vec, ← vec_sub, globalCGR_zero]; exact congrArg Matrix.vec (hmul_S X₀)
  have hpow_conj : ∀ i : ℕ, At ^ i * (S⁻¹ * globalCGR A P B X₀ 0) =
      S * ((P⁻¹ * A) ^ i * globalCGZ A P B X₀ 0) := fun i ↦ by
    induction i with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.one_mul, globalCGR_zero,
        globalCGZ_zero, ← Matrix.mul_assoc, sqrt_mul_inv_eq_inv_sqrt hP]
    | succ i ih =>
        have hAtS : At * S = S * (P⁻¹ * A) := by
          calc At * S = S⁻¹ * A * (S⁻¹ * S) := by simp only [At, Matrix.mul_assoc]
            _ = S * (P⁻¹ * A) := by rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_one,
                ← sqrt_mul_inv_eq_inv_sqrt hP, Matrix.mul_assoc]
        rw [pow_succ', pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc At S, hAtS,
          Matrix.mul_assoc S, Matrix.mul_assoc (P⁻¹ * A)]
  have hX_mem : toEuc (S * globalCGX A P B X₀ j) - toEuc X0t ∈
      Module.End.krylovSubspace ((1 : Matrix J J ℝ) ⊗ₖ At).toEuclideanLin
        (toEuc Bt - ((1 : Matrix J J ℝ) ⊗ₖ At).toEuclideanLin (toEuc X0t)) j := by
    have hmem := (globalCG_mem_krylov_and_orthog hA hP B X₀ j).1
    rw [show toEuc (S * globalCGX A P B X₀ j) - toEuc X0t =
        toEuc (S * (globalCGX A P B X₀ j - X₀)) by
      apply WithLp.ofLp_injective 2; simp [toEuc, X0t, Matrix.mul_sub, vec_sub], hr0_eq]
    suffices hspan : ∀ W ∈ globalCGKrylov A P B X₀ j, toEuc (S * W) ∈
        Module.End.krylovSubspace ((1 : Matrix J J ℝ) ⊗ₖ At).toEuclideanLin
          (toEuc (S⁻¹ * globalCGR A P B X₀ 0)) j from hspan _ hmem
    intro W hW; rw [globalCGKrylov] at hW
    refine Submodule.span_induction (fun _ ⟨i, hi, heq⟩ ↦ ?_) ?_ ?_ ?_ hW
    · rw [← heq, ← hpow_conj i, Module.End.mem_krylovSubspace_iff_exists_degreeLT]
      refine ⟨(X : ℝ[X]) ^ i, mem_degreeLT.mpr
        (by simpa [degree_X_pow] using WithBot.coe_lt_coe.mpr hi), ?_⟩
      rw [aeval_toEuclideanLin_eq, aeval_one_kronecker]; apply WithLp.ofLp_injective 2
      change ((1 : Matrix J J ℝ) ⊗ₖ aeval At ((X : ℝ[X]) ^ i)) *ᵥ
          (S⁻¹ * globalCGR A P B X₀ 0).vec = (At ^ i * (S⁻¹ * globalCGR A P B X₀ 0)).vec
      rw [map_pow, aeval_X, one_kronecker_mulVec_vec]
    · rw [Matrix.mul_zero, show toEuc 0 = 0 by apply WithLp.ofLp_injective 2; ext; simp [toEuc]]
      exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [Matrix.mul_add, show toEuc (S * a + S * b) = toEuc (S * a) + toEuc (S * b) by
        apply WithLp.ofLp_injective 2; simp [toEuc, vec_add]]
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      rw [Matrix.mul_smul, show toEuc (c • (S * a)) = c • toEuc (S * a) by
        apply WithLp.ofLp_injective 2; simp [toEuc, vec_smul]]
      exact Submodule.smul_mem _ c ha
  have horth_euc : ∀ w ∈ Module.End.krylovSubspace ((1 : Matrix J J ℝ) ⊗ₖ At).toEuclideanLin
      (toEuc Bt - ((1 : Matrix J J ℝ) ⊗ₖ At).toEuclideanLin (toEuc X0t)) j,
      ⟪toEuc Bt - ((1 : Matrix J J ℝ) ⊗ₖ At).toEuclideanLin (toEuc (S * globalCGX A P B X₀ j)),
        w⟫_ℝ = 0 := by
    have hres : toEuc Bt - ((1 : Matrix J J ℝ) ⊗ₖ At).toEuclideanLin
        (toEuc (S * globalCGX A P B X₀ j)) = toEuc (S⁻¹ * globalCGR A P B X₀ j) := by
      apply WithLp.ofLp_injective 2
      change Bt.vec - ((1 : Matrix J J ℝ) ⊗ₖ At) *ᵥ (S * globalCGX A P B X₀ j).vec =
        (S⁻¹ * globalCGR A P B X₀ j).vec
      rw [one_kronecker_mulVec_vec, ← vec_sub, globalCGR_eq_sub_mul]
      exact congrArg Matrix.vec (hmul_S (globalCGX A P B X₀ j))
    rw [hres, hr0_eq]; intro w hw
    obtain ⟨q, hq, hqw⟩ := Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hw
    by_cases hq0 : q = 0
    · rw [← hqw, hq0, map_zero, LinearMap.zero_apply, inner_zero_right]
    · have hq_deg : q.natDegree < j := by
        have hlt := mem_degreeLT.mp hq
        rw [degree_eq_natDegree hq0] at hlt; exact WithBot.coe_lt_coe.mp hlt
      have hq_eval : aeval At q * (S⁻¹ * globalCGR A P B X₀ 0) =
          ∑ i ∈ Finset.range j, q.coeff i • (At ^ i * (S⁻¹ * globalCGR A P B X₀ 0)) := by
        conv_lhs => rw [q.as_sum_range_C_mul_X_pow' hq_deg, map_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, map_pow, aeval_X, smul_mul_assoc,
          one_mul, Matrix.smul_mul]
      have hW_mem : S⁻¹ * (aeval At q * (S⁻¹ * globalCGR A P B X₀ 0)) ∈
          globalCGKrylov A P B X₀ j := by
        rw [hq_eval, Matrix.mul_sum]; refine Submodule.sum_mem _ fun i hi ↦ ?_
        rw [Matrix.mul_smul, hpow_conj i, inv_mul_cancel_left_mat hS_unit]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.mp hi, rfl⟩)
      have hw_eq : w = toEuc (S * (S⁻¹ * (aeval At q * (S⁻¹ * globalCGR A P B X₀ 0)))) := by
        rw [← hqw, aeval_toEuclideanLin_eq, aeval_one_kronecker]; apply WithLp.ofLp_injective 2
        change ((1 : Matrix J J ℝ) ⊗ₖ aeval At q) *ᵥ (S⁻¹ * globalCGR A P B X₀ 0).vec =
          (S * (S⁻¹ * (aeval At q * (S⁻¹ * globalCGR A P B X₀ 0)))).vec
        rw [one_kronecker_mulVec_vec, mul_inv_cancel_left_mat hS_unit]
      rw [hw_eq, show ⟪toEuc (S⁻¹ * globalCGR A P B X₀ j),
          toEuc (S * (S⁻¹ * (aeval At q * (S⁻¹ * globalCGR A P B X₀ 0))))⟫_ℝ =
          ⟪S⁻¹ * globalCGR A P B X₀ j,
            S * (S⁻¹ * (aeval At q * (S⁻¹ * globalCGR A P B X₀ 0)))⟫_ℝ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
          frobenius_inner_eq_dotProduct_vec]]
      rw [frobenius_inner_symm_mul hSinv_symm, inv_mul_cancel_left_mat hS_unit]
      exact (globalCG_mem_krylov_and_orthog hA hP B X₀ j).2 _ hW_mem
  exact ((Matrix.existsUnique_cgIterate_orthog hK_pd (toEuc Bt) (toEuc X0t) j).2
    (toEuc (S * globalCGX A P B X₀ j)) hX_mem).2.mp horth_euc

/-- **Finite termination of preconditioned global CG** in at most `Fintype.card I` steps. -/
theorem globalCGX_eq_inv_mul_of_card_le {A P : Matrix I I ℝ} (hA : A.PosDef)
    (hP : P.PosDef) (B X₀ : Matrix I J ℝ) {j : ℕ} (hj : Fintype.card I ≤ j) :
    globalCGX A P B X₀ j = A⁻¹ * B ∧ globalCGR A P B X₀ j = 0 := by
  classical
  let S := CFC.sqrt P; let At := S⁻¹ * A * S⁻¹; let Bt := S⁻¹ * B; let X0t := S * X₀
  have hS_unit := isUnit_of_posDef_sqrt hP; have hAt : At.PosDef := posDef_sqrt_inv_conj hA hP
  have hK_pd : ((1 : Matrix J J ℝ) ⊗ₖ At).PosDef := PosDef.one_kronecker hAt
  let μ := minpoly ℝ At
  have hμ_deg : μ.natDegree ≤ Fintype.card I :=
    (natDegree_le_of_dvd (minpoly.dvd ℝ At (Matrix.aeval_self_charpoly At))
      At.charpoly_monic.ne_zero).trans At.charpoly_natDegree_eq_dim.le
  have hc0 : μ.eval 0 ≠ 0 := Matrix.eval_zero_minpoly_ne_zero_of_isUnit hAt.isUnit
  let p : ℝ[X] := C (μ.eval 0)⁻¹ * μ
  have hp_mem : p ∈ residualPolySet ℝ j := mem_residualPolySet_iff.mpr
    ⟨mem_degreeLE.mpr (degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans
      (hμ_deg.trans hj))), by simp [p, inv_mul_cancel₀ hc0]⟩
  let toEuc : Matrix I J ℝ → EuclideanSpace ℝ (J × I) := fun M ↦ WithLp.toLp 2 M.vec
  have hleast := (Matrix.isLeast_energyNorm_cgIterate_sub hK_pd (toEuc Bt) (toEuc X0t) j).2
    ⟨p, hp_mem, rfl⟩
  dsimp only at hleast
  rw [aeval_toEuclideanLin_eq, show aeval ((1 : Matrix J J ℝ) ⊗ₖ At) p = 0 by
      rw [aeval_one_kronecker, show aeval At p = 0 by simp [p, μ, minpoly.aeval ℝ At],
        kronecker_zero],
    map_zero, LinearMap.zero_apply, Matrix.energyNorm_zero_right] at hleast
  have heq_euc := sub_eq_zero.mp ((Matrix.energyNorm_eq_zero_iff hK_pd).mp
    (le_antisymm hleast (Matrix.energyNorm_nonneg _ _)))
  rw [← globalCGX_eq_cgIterate hA hP B X₀ j] at heq_euc
  have hvec_eq : (S * globalCGX A P B X₀ j).vec = (S * (A⁻¹ * B)).vec := by
    have hof := congrArg WithLp.ofLp heq_euc
    change (S * globalCGX A P B X₀ j).vec = (((1 : Matrix J J ℝ) ⊗ₖ At)⁻¹) *ᵥ Bt.vec at hof
    exact hof.trans (one_kronecker_sqrt_inv_conj_inv_mul hA hP B)
  have hX_eq : globalCGX A P B X₀ j = A⁻¹ * B := by
    have h1 := congrArg (S⁻¹ * ·) (vec_inj.mp hvec_eq)
    rwa [inv_mul_cancel_left_mat hS_unit, inv_mul_cancel_left_mat hS_unit] at h1
  exact ⟨hX_eq, by rw [globalCGR_eq_sub_mul, hX_eq, mul_inv_cancel_left_mat hA.isUnit, sub_self]⟩

end Defs

section GlobalCGChebyshev

private lemma energyNorm_one_kronecker_eq_sqrt_frob {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {M : Matrix I I ℝ} (Y : Matrix I J ℝ) :
    ((1 : Matrix J J ℝ) ⊗ₖ M).energyNorm (WithLp.toLp 2 Y.vec) =
      Real.sqrt ((Yᵀ * (M * Y)).trace) := by
  rw [Matrix.energyNorm_def, RCLike.re_to_real]; congr 1
  have h1 : inner ℝ (WithLp.toLp 2 Y.vec) (((1 : Matrix J J ℝ) ⊗ₖ M).toEuclideanLin
      (WithLp.toLp 2 Y.vec)) = Y.vec ⬝ᵥ (M * Y).vec := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change Y.vec ⬝ᵥ (((1 : Matrix J J ℝ) ⊗ₖ M) *ᵥ Y.vec) = _; rw [one_kronecker_mulVec_vec]
  rw [h1]; simp only [dotProduct, Matrix.vec, Fintype.sum_prod_type, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply]

private lemma one_kronecker_eigenvalue_mem_Icc {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {At : Matrix I I ℝ} (hAt : At.PosDef) (p : J × I) :
    (PosDef.one_kronecker hAt : ((1 : Matrix J J ℝ) ⊗ₖ At).PosDef).isHermitian.eigenvalues p ∈
      Set.Icc hAt.isHermitian.isSymm.minEigenvalue hAt.isHermitian.isSymm.maxEigenvalue := by
  let hK_pd : ((1 : Matrix J J ℝ) ⊗ₖ At).PosDef := PosDef.one_kronecker hAt
  let v : EuclideanSpace ℝ (J × I) := hK_pd.isHermitian.eigenvectorBasis p
  have hdot_pos : 0 < v.ofLp ⬝ᵥ v.ofLp := by
    have hsq : 0 < ‖v‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (hK_pd.isHermitian.eigenvectorBasis.orthonormal.ne_zero p))
    rwa [EuclideanSpace.real_norm_sq_eq,
      show ∑ q, v.ofLp q ^ 2 = v.ofLp ⬝ᵥ v.ofLp by simp [dotProduct, sq]] at hsq
  have hray : v.ofLp ⬝ᵥ (((1 : Matrix J J ℝ) ⊗ₖ At) *ᵥ v.ofLp) =
      hK_pd.isHermitian.eigenvalues p * (v.ofLp ⬝ᵥ v.ofLp) := by
    rw [hK_pd.isHermitian.mulVec_eigenvectorBasis p, dotProduct_smul, smul_eq_mul]
  have hblock : v.ofLp ⬝ᵥ (((1 : Matrix J J ℝ) ⊗ₖ At) *ᵥ v.ofLp) =
      ∑ r : J, (fun i ↦ v.ofLp (r, i)) ⬝ᵥ (At *ᵥ fun i ↦ v.ofLp (r, i)) := by
    simpa [star_trivial] using Matrix.star_dotProduct_one_kronecker_mulVec At v.ofLp
  have hdot_sum : v.ofLp ⬝ᵥ v.ofLp =
      ∑ r : J, (fun i ↦ v.ofLp (r, i)) ⬝ᵥ (fun i ↦ v.ofLp (r, i)) := by
    simp [dotProduct, Fintype.sum_prod_type]
  have : Nonempty I := ⟨p.2⟩
  have hlo : hAt.isHermitian.isSymm.minEigenvalue * (v.ofLp ⬝ᵥ v.ofLp) ≤
      hK_pd.isHermitian.eigenvalues p * (v.ofLp ⬝ᵥ v.ofLp) := by
    rw [← hray, hblock, hdot_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ ↦ hAt.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le _
  have hhi : hK_pd.isHermitian.eigenvalues p * (v.ofLp ⬝ᵥ v.ofLp) ≤
      hAt.isHermitian.isSymm.maxEigenvalue * (v.ofLp ⬝ᵥ v.ofLp) := by
    rw [← hray, hblock, hdot_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ ↦
      hAt.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul _
  exact ⟨le_of_mul_le_mul_right hlo hdot_pos, le_of_mul_le_mul_right hhi hdot_pos⟩

/-- **Chebyshev convergence rate for preconditioned global CG** in the Frobenius `A`-norm. -/
theorem globalCG_chebyshev_bound {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [Nonempty I] {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef)
    (B X₀ : Matrix I J ℝ) (j : ℕ) :
    let X_star := A⁻¹ * B; let S := CFC.sqrt P; let κ := (S⁻¹ * A * S⁻¹).l2CondNumber
    Real.sqrt (((globalCGX A P B X₀ j - X_star)ᵀ *
        (A * (globalCGX A P B X₀ j - X_star))).trace) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ j *
        Real.sqrt (((X₀ - X_star)ᵀ * (A * (X₀ - X_star))).trace) := by
  classical
  intro X_star S κ
  let At := S⁻¹ * A * S⁻¹; let Bt := S⁻¹ * B; let X0t := S * X₀
  have hS_unit := isUnit_of_posDef_sqrt hP
  have hS_symm : S.IsSymm := by
    have hP_nonneg : 0 ≤ P := hP.posSemidef.nonneg
    simpa only [sub_zero] using (CFC.sqrt_nonneg P).1.isSymm
  have hAt : At.PosDef := posDef_sqrt_inv_conj hA hP
  have hK_pd : ((1 : Matrix J J ℝ) ⊗ₖ At).PosDef := PosDef.one_kronecker hAt
  have hcheb := Matrix.energyNorm_cgIterate_sub_le_chebyshev hK_pd hAt.isSymm_minEigenvalue_pos
    hAt.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
    (one_kronecker_eigenvalue_mem_Icc hAt) (WithLp.toLp 2 Bt.vec) (WithLp.toLp 2 X0t.vec) j
  dsimp only at hcheb
  have hK_inv_mul : ((1 : Matrix J J ℝ) ⊗ₖ At)⁻¹.toEuclideanLin (WithLp.toLp 2 Bt.vec) =
      WithLp.toLp 2 (S * X_star).vec :=
    WithLp.ofLp_injective 2 (one_kronecker_sqrt_inv_conj_inv_mul hA hP B)
  have htr_id : ∀ Y : Matrix I J ℝ,
      ((S * (Y - X_star))ᵀ * (At * (S * (Y - X_star)))).trace =
        ((Y - X_star)ᵀ * (A * (Y - X_star))).trace := fun Y ↦ by
    congr 1; rw [Matrix.transpose_mul, hS_symm.eq]
    calc (Y - X_star)ᵀ * S * (At * (S * (Y - X_star)))
        = (Y - X_star)ᵀ * (S * S⁻¹) * A * (S⁻¹ * S) * (Y - X_star) := by
          simp only [At, Matrix.mul_assoc]
      _ = (Y - X_star)ᵀ * (A * (Y - X_star)) := by
          rw [Matrix.mul_nonsing_inv S (S.isUnit_iff_isUnit_det.mp hS_unit),
            Matrix.nonsing_inv_mul S (S.isUnit_iff_isUnit_det.mp hS_unit),
            Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]
  have hLHS : ((1 : Matrix J J ℝ) ⊗ₖ At).energyNorm
      (((1 : Matrix J J ℝ) ⊗ₖ At).cgIterate (WithLp.toLp 2 Bt.vec) (WithLp.toLp 2 X0t.vec) j -
        ((1 : Matrix J J ℝ) ⊗ₖ At)⁻¹.toEuclideanLin (WithLp.toLp 2 Bt.vec)) =
      Real.sqrt (((globalCGX A P B X₀ j - X_star)ᵀ *
        (A * (globalCGX A P B X₀ j - X_star))).trace) := by
    rw [← globalCGX_eq_cgIterate hA hP B X₀ j, hK_inv_mul,
      show WithLp.toLp 2 (S * globalCGX A P B X₀ j).vec - WithLp.toLp 2 (S * X_star).vec =
        WithLp.toLp 2 (S * (globalCGX A P B X₀ j - X_star)).vec by
          apply WithLp.ofLp_injective 2; simp [Matrix.mul_sub, vec_sub],
      energyNorm_one_kronecker_eq_sqrt_frob, htr_id]
  have hRHS : ((1 : Matrix J J ℝ) ⊗ₖ At).energyNorm (WithLp.toLp 2 X0t.vec -
        ((1 : Matrix J J ℝ) ⊗ₖ At)⁻¹.toEuclideanLin (WithLp.toLp 2 Bt.vec)) =
      Real.sqrt (((X₀ - X_star)ᵀ * (A * (X₀ - X_star))).trace) := by
    rw [hK_inv_mul,
      show WithLp.toLp 2 X0t.vec - WithLp.toLp 2 (S * X_star).vec =
        WithLp.toLp 2 (S * (X₀ - X_star)).vec by
          apply WithLp.ofLp_injective 2; simp [X0t, Matrix.mul_sub, vec_sub],
      energyNorm_one_kronecker_eq_sqrt_frob, htr_id]
  rwa [hLHS, hRHS, ← l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hAt] at hcheb

end GlobalCGChebyshev

section GlobalCGSolve4

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Solve `(I₄ ⊗ A) x = r` via `j` steps of global CG with preconditioner `P` and zero initial
guess. -/
def globalCGSolve4 (A P : Matrix I I ℝ) (j : ℕ) (r : Fin 4 × I → ℝ) : Fin 4 × I → ℝ :=
  (globalCGX A P ((vecLinearEquiv ℝ I (Fin 4)).symm r) 0 j).vec

/-- Definitional expansion of `globalCGSolve4`. -/
theorem globalCGSolve4_def (A P : Matrix I I ℝ) (j : ℕ) (r : Fin 4 × I → ℝ) :
    globalCGSolve4 A P j r =
      (globalCGX A P ((vecLinearEquiv ℝ I (Fin 4)).symm r) 0 j).vec := rfl

/-- Exactness of `globalCGSolve4` when `j ≥ Fintype.card I` for SPD `A, P`. -/
theorem globalCGSolve4_eq_one_kronecker_inv {A P : Matrix I I ℝ} (hA : A.PosDef)
    (hP : P.PosDef) {j : ℕ} (hj : Fintype.card I ≤ j) (r : Fin 4 × I → ℝ) :
    globalCGSolve4 A P j r = ((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ A)⁻¹ *ᵥ r := by
  have hunit : IsUnit ((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ A) := (PosDef.one_kronecker hA).isUnit
  refine mulVec_injective_iff_isUnit.mpr hunit ?_
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _
    (((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ A).isUnit_iff_isUnit_det.mp hunit), one_mulVec]
  let e := vecLinearEquiv ℝ I (Fin 4)
  have hr : (e.symm r).vec = r := by rw [← coe_vecLinearEquiv]; exact e.apply_symm_apply r
  conv_lhs => rw [globalCGSolve4_def, one_kronecker_mulVec_vec]
  rw [(globalCGX_eq_inv_mul_of_card_le hA hP _ 0 hj).1, mul_inv_cancel_left_mat hA.isUnit, hr]

end GlobalCGSolve4

end GlobalCGSection

end Papers.arxiv_2011_06818
