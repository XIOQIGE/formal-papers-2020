module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Hibbard, Kirsten Tuggle, Takashi
   Tanaka, "Point-Based Value Iteration and Approximately Optimal Dynamic Sensor Selection for
   Linear-Gaussian Processes", arXiv:2012.12842 (v1), https://arxiv.org/abs/2012.12842. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12842.Defs

import PaperLib.Optimization.Conic.SymmFrobenius
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Matrix Inversion Perturbation Bounds and Covariance Update Slope Estimates

Supplementary matrix Loewner-order and trace inequalities for the Kalman error covariance update
(`arXiv:2012.12842v1`, Appendix A):

- Precision-weighted Kalman gain factor $K(M, N) = (M^{-1} + N)^{-1} M^{-1}$ (`kalmanGainFactor`)
  and the Sherman–Morrison–Woodbury Loewner perturbation bound
  $((M + A X A^\top)^{-1} + N)^{-1} \preceq (M^{-1} + N)^{-1} + K(M, N) A X A^\top K(M, N)^\top$
  for $M \succ 0$, $N \succeq 0$, and $X \succeq 0$ (`posSemidef_woodbury_perturbation_bound`,
  `posSemidef_woodbury_perturbation_bound_unfactored`).
- Operator gain-bound predicate $A^\top K(M, N)^\top K(M, N) A \preceq \alpha I$
  (`IsPerturbationGainBounded`), its equivalence with
  $\mathrm{Tr}(K(M, N) A X A^\top K(M, N)^\top) \le \alpha\,\mathrm{Tr}(X)$ for all $X \succeq 0$
  (`forall_trace_kalmanGainFactor_conj_le_iff`), and concrete sufficient conditions
  (`isPerturbationGainBounded_of_zero_right`, `isPerturbationGainBounded_zero_matrix`,
  `isPerturbationGainBounded_of_conditioned_contraction`).
- Perturbation upper bounds for $f(P + \Delta P, S)$ (`covUpdatePerturbationBound`,
  `posSemidef_covUpdate_add_le_perturbation`, `exists_posSemidef_covUpdate_add_le_of_gainBounded`,
  `exists_posSemidef_covUpdate_add_le`) and uniform gain-bound predicates
  (`IsUniformGainBoundedOn`, `IsUniformGainBounded`,
  `isUniformGainBoundedOn_of_conditioned_contraction`).

## Main declarations

- `Papers.«arxiv-2012.12842».kalmanGainFactor`,
  `Papers.«arxiv-2012.12842».transpose_kalmanGainFactor`,
  `Papers.«arxiv-2012.12842».posSemidef_woodbury_perturbation_bound`,
  `Papers.«arxiv-2012.12842».posSemidef_woodbury_perturbation_bound_unfactored`.
- `Papers.«arxiv-2012.12842».IsPerturbationGainBounded`,
  `Papers.«arxiv-2012.12842».forall_trace_kalmanGainFactor_conj_le_iff`,
  `Papers.«arxiv-2012.12842».trace_perturbation_le_of_isPerturbationGainBounded`,
  `Papers.«arxiv-2012.12842».isPerturbationGainBounded_of_conditioned_contraction`.
- `Papers.«arxiv-2012.12842».covUpdatePerturbationBound`,
  `Papers.«arxiv-2012.12842».posSemidef_covUpdate_add_le_perturbation`,
  `Papers.«arxiv-2012.12842».exists_posSemidef_covUpdate_add_le_of_gainBounded`,
  `Papers.«arxiv-2012.12842».exists_posSemidef_covUpdate_add_le`,
  `Papers.«arxiv-2012.12842».IsUniformGainBoundedOn`,
  `Papers.«arxiv-2012.12842».IsUniformGainBounded`.

## Source correspondence

- `ACC_extended_version.tex` (`arXiv:2012.12842v1`), Appendix A (`\label{sec:a1}`):
  - Lemma 3(i) (`\label{lem:matrixinversion}`, L970–977, L985–1018, Eqs. `\ref{lemma3-1}`–
    `\ref{lemma3-6}`): `kalmanGainFactor`, `posSemidef_woodbury_perturbation_bound`,
    `posSemidef_woodbury_perturbation_bound_unfactored` (generalized to $N \succeq 0$ so Lemma 4
    applies to $N = C_S^\top V_S^{-1} C_S$ when $|S| < n$).
  - Lemma 3(ii) (`\label{lem:matrixinversion}`, L978–982, L1020–1033):
    `IsPerturbationGainBounded`, `forall_trace_kalmanGainFactor_conj_le_iff`,
    `trace_perturbation_le_of_isPerturbationGainBounded`, `isPerturbationGainBounded_of_zero_right`,
    `isPerturbationGainBounded_zero_matrix`, `isPerturbationGainBounded_of_conditioned_contraction`.
  - Lemma 4 (`\label{lem:f_ub}`, L1036–1044): `covUpdatePerturbationBound`,
    `posSemidef_covUpdate_add_le_perturbation`, `exists_posSemidef_covUpdate_add_le_of_gainBounded`,
    `exists_posSemidef_covUpdate_add_le`, `IsUniformGainBoundedOn`, `IsUniformGainBounded`.

## Formalization notes

- In `ACC_extended_version.tex` (`arXiv:2012.12842v1`), Lemma 3(ii) (L978–981) and Lemma 4
  (L1038–1040), the trace inequality
  $\mathrm{Tr}((M^{-1} + N)^{-1} M^{-1} A X A^\top M^{-1} (M^{-1} + N)^{-1}) \le \mathrm{Tr}(X)$
  fails under Schur stability of $A$ alone: non-normal Schur-stable $A$ can satisfy $\|A\|_2 > 1$
  (violating L1031 even for scalar $M, N \succ 0$), and in L1020–1024
  $Z := M^{1/2} (I + M^{1/2} N M^{1/2})^{-1} M^{-1/2}$ is non-symmetric when $M$ and $N$ do not
  commute, so $Z^\top Z \prec I$ need not hold without conditioning. Also in L1040,
  $f(P + \Delta P)$ means $f(P + \Delta P, S)$ as at L636.
-/

public section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2012_12842

/-! ### Kalman gain factor and Sherman–Morrison–Woodbury perturbation bound -/

section GainFactor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Precision-weighted Kalman gain factor $(M^{-1} + N)^{-1} M^{-1}$ governing first-order
covariance perturbations across a measurement update. -/
noncomputable def kalmanGainFactor (M N : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (M⁻¹ + N)⁻¹ * M⁻¹

lemma kalmanGainFactor_def (M N : Matrix ι ι ℝ) :
    kalmanGainFactor M N = (M⁻¹ + N)⁻¹ * M⁻¹ := by rfl

@[simp, grind =]
lemma kalmanGainFactor_apply (M N : Matrix ι ι ℝ) (i j : ι) :
    kalmanGainFactor M N i j = ((M⁻¹ + N)⁻¹ * M⁻¹) i j := by rfl

/-- When $M$ and $N$ are symmetric, the transpose of `kalmanGainFactor M N` is
$M^{-1} (M^{-1} + N)^{-1}$. -/
theorem transpose_kalmanGainFactor_of_isSymm {M N : Matrix ι ι ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) :
    (kalmanGainFactor M N)ᵀ = M⁻¹ * (M⁻¹ + N)⁻¹ := by
  have hMinv : M⁻¹ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hM.eq]
  have hMN : (M⁻¹ + N)ᵀ = M⁻¹ + N := by rw [Matrix.transpose_add, hMinv, hN.eq]
  rw [kalmanGainFactor_def, Matrix.transpose_mul, hMinv, Matrix.transpose_nonsing_inv, hMN]

/-- When $M \succ 0$ and $N \succeq 0$, `(kalmanGainFactor M N)ᵀ = M⁻¹ * (M⁻¹ + N)⁻¹`. -/
theorem transpose_kalmanGainFactor {M N : Matrix ι ι ℝ}
    (hM : M.PosDef) (hN : N.PosSemidef) :
    (kalmanGainFactor M N)ᵀ = M⁻¹ * (M⁻¹ + N)⁻¹ :=
  transpose_kalmanGainFactor_of_isSymm
    (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian)
    (Matrix.isHermitian_iff_isSymm.mp hN.isHermitian)

/-- When $N = 0$ and $M \succ 0$, the gain factor reduces to the identity matrix. -/
theorem kalmanGainFactor_zero_right {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    kalmanGainFactor M 0 = 1 := by
  have hMinv_unit : IsUnit M⁻¹.det := Matrix.isUnit_iff_isUnit_det _ |>.mp hM.inv.isUnit
  rw [kalmanGainFactor_def, add_zero, Matrix.nonsing_inv_mul _ hMinv_unit]

/-- Helper for nonsingular inverse of a negated positive definite matrix: $(-D)^{-1} = -D^{-1}$ and
$-D$ is a unit whenever $D \succ 0$. -/
private lemma isUnit_neg_and_inv_neg_of_posDef {D : Matrix ι ι ℝ} (hD : D.PosDef) :
    IsUnit (-D) ∧ (-D)⁻¹ = -D⁻¹ := by
  have hdet : IsUnit D.det := Matrix.isUnit_iff_isUnit_det _ |>.mp hD.isUnit
  have hmul_l : (-D⁻¹) * (-D) = 1 := by rw [neg_mul_neg, Matrix.nonsing_inv_mul _ hdet]
  exact ⟨hD.isUnit.neg, Matrix.inv_eq_left_inv hmul_l⟩

/-- **Sherman–Morrison–Woodbury Loewner perturbation bound**: for $M \succ 0$, $N \succeq 0$,
$X \succeq 0$, and $A \in M_n(\mathbb{R})$,
$((M + A X A^\top)^{-1} + N)^{-1} \preceq (M^{-1} + N)^{-1} + K(M, N) (A X A^\top) K(M, N)^\top$. -/
theorem posSemidef_woodbury_perturbation_bound {M N X : Matrix ι ι ℝ} (A : Matrix ι ι ℝ)
    (hM : M.PosDef) (hN : N.PosSemidef) (hX : X.PosSemidef) :
    ((M⁻¹ + N)⁻¹ + kalmanGainFactor M N * (A * X * Aᵀ) * (kalmanGainFactor M N)ᵀ -
      ((M + A * X * Aᵀ)⁻¹ + N)⁻¹).PosSemidef := by
  set SX : Matrix ι ι ℝ := CFC.sqrt X
  have hSX_symm : SXᵀ = SX :=
    Matrix.isHermitian_iff_isSymm.mp (CFC.sqrt_nonneg X).posSemidef.isHermitian
  have hSX_sq : SX * SX = X := CFC.sqrt_mul_sqrt_self X hX.nonneg
  set F : Matrix ι ι ℝ := SX * Aᵀ
  have hFtF : Fᵀ * F = A * X * Aᵀ := by
    dsimp only [F]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hSX_symm, Matrix.mul_assoc,
      ← Matrix.mul_assoc SX SX Aᵀ, hSX_sq, ← Matrix.mul_assoc]
  have hMinv_symm : M⁻¹ᵀ = M⁻¹ := Matrix.isHermitian_iff_isSymm.mp hM.inv.isHermitian
  set D : Matrix ι ι ℝ := 1 + F * M⁻¹ * Fᵀ
  have hFMF_psd : (F * M⁻¹ * Fᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hM.inv.posSemidef.mul_mul_conjTranspose_same F
  have hD_posDef : D.PosDef := Matrix.PosDef.one.add_posSemidef hFMF_psd
  have hStep1 : (M + A * X * Aᵀ)⁻¹ = M⁻¹ - M⁻¹ * Fᵀ * D⁻¹ * F * M⁻¹ := by
    have h1 := Matrix.add_mul_mul_inv_eq_sub M Fᵀ (1 : Matrix ι ι ℝ) F hM.isUnit isUnit_one
      (by simpa [D] using hD_posDef.isUnit)
    simpa [mul_one, hFtF, D] using h1
  set P₀ : Matrix ι ι ℝ := M⁻¹ + N
  have hP₀_posDef : P₀.PosDef := hM.inv.add_posSemidef hN
  have hM_det : IsUnit M.det := Matrix.isUnit_iff_isUnit_det _ |>.mp hM.isUnit
  have hM_sub_P₀inv : (M - P₀⁻¹).PosSemidef := by
    have hinv := posSemidef_inv_sub_inv_of_posDef (N := P₀) hM.inv (by simpa [P₀] using hN)
    rwa [Matrix.nonsing_inv_nonsing_inv M hM_det] at hinv
  set B : Matrix ι ι ℝ := F * M⁻¹
  have hBt : Bᵀ = M⁻¹ * Fᵀ := by dsimp only [B]; rw [Matrix.transpose_mul, hMinv_symm]
  have hR_psd : (B * (M - P₀⁻¹) * Bᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hM_sub_P₀inv.mul_mul_conjTranspose_same B
  set Q : Matrix ι ι ℝ := 1 + B * (M - P₀⁻¹) * Bᵀ
  have hQ_posDef : Q.PosDef := Matrix.PosDef.one.add_posSemidef hR_psd
  obtain ⟨hNegDinv_unit, hNegDinv_eq⟩ := isUnit_neg_and_inv_neg_of_posDef hD_posDef.inv
  have hNegDinv_inv : (-D⁻¹)⁻¹ = -D := by
    rw [hNegDinv_eq,
      Matrix.nonsing_inv_nonsing_inv D (Matrix.isUnit_iff_isUnit_det _ |>.mp hD_posDef.isUnit)]
  obtain ⟨hNegQ_unit, hNegQ_inv⟩ := isUnit_neg_and_inv_neg_of_posDef hQ_posDef
  have hCap_eq : (-D⁻¹)⁻¹ + B * P₀⁻¹ * Bᵀ = -Q := by
    rw [hNegDinv_inv]; dsimp only [D, Q, B]; rw [hBt, Matrix.mul_sub, Matrix.sub_mul]
    have hMM : F * M⁻¹ * M * (M⁻¹ * Fᵀ) = F * M⁻¹ * Fᵀ := by
      rw [Matrix.mul_assoc F M⁻¹ M, Matrix.nonsing_inv_mul M hM_det, mul_one, ← Matrix.mul_assoc]
    rw [hMM]; simp only [Matrix.mul_assoc]; abel
  have hStep2 : ((M + A * X * Aᵀ)⁻¹ + N)⁻¹ =
      P₀⁻¹ + kalmanGainFactor M N * Fᵀ * Q⁻¹ * F * (kalmanGainFactor M N)ᵀ := by
    have hrewrite : (M + A * X * Aᵀ)⁻¹ + N = P₀ + Bᵀ * (-D⁻¹) * B := by
      rw [hStep1, hBt]; dsimp only [P₀, B]
      simp only [Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg, Matrix.mul_assoc]; abel
    rw [hrewrite]
    have h2 := Matrix.add_mul_mul_inv_eq_sub P₀ Bᵀ (-D⁻¹) B hP₀_posDef.isUnit hNegDinv_unit
      (hCap_eq ▸ hNegQ_unit)
    rw [hCap_eq, hNegQ_inv] at h2
    rw [h2, transpose_kalmanGainFactor hM hN, kalmanGainFactor_def, hBt]
    dsimp only [P₀, B]; simp only [Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc]
  have hOne_sub_Qinv : ((1 : Matrix ι ι ℝ) - Q⁻¹).PosSemidef := by
    simpa using posSemidef_inv_sub_inv_of_posDef (N := Q) Matrix.PosDef.one
      (by simpa [Q] using hR_psd)
  set L : Matrix ι ι ℝ := kalmanGainFactor M N * Fᵀ
  have hDiff_eq : P₀⁻¹ + kalmanGainFactor M N * (A * X * Aᵀ) * (kalmanGainFactor M N)ᵀ -
      ((M + A * X * Aᵀ)⁻¹ + N)⁻¹ = L * ((1 : Matrix ι ι ℝ) - Q⁻¹) * Lᵀ := by
    rw [hStep2, ← hFtF]; dsimp only [L]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
      mul_one, Matrix.mul_assoc]; abel
  rw [hDiff_eq, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hOne_sub_Qinv.mul_mul_conjTranspose_same L

/-- Unfactored Sherman–Morrison–Woodbury Loewner perturbation bound: for $M \succ 0$, $N \succeq 0$,
and $X \succeq 0$, $((M + A X A^\top)^{-1} + N)^{-1} \preceq (M^{-1} + N)^{-1} +
(M^{-1} + N)^{-1} M^{-1} A X A^\top M^{-1} (M^{-1} + N)^{-1}$. -/
theorem posSemidef_woodbury_perturbation_bound_unfactored {M N X : Matrix ι ι ℝ}
    (A : Matrix ι ι ℝ) (hM : M.PosDef) (hN : N.PosSemidef) (hX : X.PosSemidef) :
    ((M⁻¹ + N)⁻¹ + (M⁻¹ + N)⁻¹ * M⁻¹ * A * X * Aᵀ * M⁻¹ * (M⁻¹ + N)⁻¹ -
      ((M + A * X * Aᵀ)⁻¹ + N)⁻¹).PosSemidef := by
  have h := posSemidef_woodbury_perturbation_bound A hM hN hX
  rw [transpose_kalmanGainFactor hM hN, kalmanGainFactor_def] at h
  simpa only [Matrix.mul_assoc] using h

end GainFactor

/-! ### Exact trace-gain characterization and conditioned contraction criteria -/

section PerturbationGainBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Operator gain-bound condition $A^\top K(M, N)^\top K(M, N) A \preceq \alpha I$ at rate
$\alpha \in \mathbb{R}$, where $K(M, N) = (M^{-1} + N)^{-1} M^{-1}$. -/
def IsPerturbationGainBounded (α : ℝ) (A M N : Matrix ι ι ℝ) : Prop :=
  (α • (1 : Matrix ι ι ℝ) -
    Aᵀ * (kalmanGainFactor M N)ᵀ * kalmanGainFactor M N * A).PosSemidef

lemma isPerturbationGainBounded_def (α : ℝ) (A M N : Matrix ι ι ℝ) :
    IsPerturbationGainBounded α A M N = (α • (1 : Matrix ι ι ℝ) -
      Aᵀ * (kalmanGainFactor M N)ᵀ * kalmanGainFactor M N * A).PosSemidef := by rfl

@[simp, grind =]
lemma isPerturbationGainBounded_iff {α : ℝ} {A M N : Matrix ι ι ℝ} :
    IsPerturbationGainBounded α A M N ↔ (α • (1 : Matrix ι ι ℝ) -
      Aᵀ * (kalmanGainFactor M N)ᵀ * kalmanGainFactor M N * A).PosSemidef := by rfl

/-- Monotonicity of `IsPerturbationGainBounded` in the rate parameter $\alpha$. -/
theorem IsPerturbationGainBounded.mono {α α' : ℝ} {A M N : Matrix ι ι ℝ}
    (hα : α ≤ α') (h : IsPerturbationGainBounded α A M N) :
    IsPerturbationGainBounded α' A M N := by
  rw [isPerturbationGainBounded_iff] at h ⊢
  have hdiff : ((α' - α) • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr hα)
  have heq : α' • (1 : Matrix ι ι ℝ) - Aᵀ * (kalmanGainFactor M N)ᵀ * kalmanGainFactor M N * A =
      ((α' - α) • 1) + (α • 1 - Aᵀ * (kalmanGainFactor M N)ᵀ * kalmanGainFactor M N * A) := by
    rw [sub_smul]; abel
  exact heq ▸ hdiff.add h

/-- **Exact dual characterization of the perturbation trace inequality**:
$\mathrm{Tr}(K(M, N) (A X A^\top) K(M, N)^\top) \le \alpha\,\mathrm{Tr}(X)$ holds for all
$X \succeq 0$ if and only if `IsPerturbationGainBounded α A M N` holds. -/
theorem forall_trace_kalmanGainFactor_conj_le_iff (α : ℝ) (A M N : Matrix ι ι ℝ) :
    (∀ X : Matrix ι ι ℝ, X.PosSemidef →
      (kalmanGainFactor M N * (A * X * Aᵀ) * (kalmanGainFactor M N)ᵀ).trace ≤ α * X.trace) ↔
      IsPerturbationGainBounded α A M N := by
  set K : Matrix ι ι ℝ := kalmanGainFactor M N
  set G : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - Aᵀ * Kᵀ * K * A
  have hG_symm : G.IsSymm := by
    dsimp only [G]
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [isPerturbationGainBounded_iff, show α • (1 : Matrix ι ι ℝ) - Aᵀ * Kᵀ * K * A = G from rfl,
    hG_symm.posSemidef_iff_forall_trace_mul_nonneg]
  refine forall_congr' fun X ↦ imp_congr_right fun _ ↦ ?_
  have hcyc : (K * (A * X * Aᵀ) * Kᵀ).trace = (Aᵀ * Kᵀ * K * A * X).trace := by
    have h1 : K * (A * X * Aᵀ) * Kᵀ = (K * A * X) * (K * A)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm (K * A * X) (K * A)ᵀ]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hGX : (G * X).trace = α * X.trace - (Aᵀ * Kᵀ * K * A * X).trace := by
    dsimp only [G]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul]
  rw [hGX, hcyc, sub_nonneg]

/-- Under `IsPerturbationGainBounded α A M N`, every $X \succeq 0$ satisfies
$\mathrm{Tr}(K(M, N) (A X A^\top) K(M, N)^\top) \le \alpha\,\mathrm{Tr}(X)$. -/
theorem trace_kalmanGainFactor_conj_le_of_isPerturbationGainBounded {α : ℝ}
    {A M N X : Matrix ι ι ℝ} (hG : IsPerturbationGainBounded α A M N) (hX : X.PosSemidef) :
    (kalmanGainFactor M N * (A * X * Aᵀ) * (kalmanGainFactor M N)ᵀ).trace ≤ α * X.trace :=
  (forall_trace_kalmanGainFactor_conj_le_iff α A M N).mpr hG X hX

/-- Unit-rate ($\alpha = 1$) unfactored trace bound: when $M \succ 0$, $N \succeq 0$,
`IsPerturbationGainBounded 1 A M N`, and $X \succeq 0$,
$\mathrm{Tr}((M^{-1} + N)^{-1} M^{-1} A X A^\top M^{-1} (M^{-1} + N)^{-1}) \le \mathrm{Tr}(X)$. -/
theorem trace_perturbation_le_of_isPerturbationGainBounded {A M N X : Matrix ι ι ℝ}
    (hM : M.PosDef) (hN : N.PosSemidef) (hG : IsPerturbationGainBounded 1 A M N)
    (hX : X.PosSemidef) :
    ((M⁻¹ + N)⁻¹ * M⁻¹ * A * X * Aᵀ * M⁻¹ * (M⁻¹ + N)⁻¹).trace ≤ X.trace := by
  have h := trace_kalmanGainFactor_conj_le_of_isPerturbationGainBounded hG hX
  rw [one_mul, transpose_kalmanGainFactor hM hN, kalmanGainFactor_def] at h
  simpa only [Matrix.mul_assoc] using h

/-- Open-loop sufficient condition ($N = 0$): if $M \succ 0$ and $A^\top A \preceq \alpha I$, then
`IsPerturbationGainBounded α A M 0` holds. -/
theorem isPerturbationGainBounded_of_zero_right {α : ℝ} {A M : Matrix ι ι ℝ}
    (hM : M.PosDef) (hA : (α • (1 : Matrix ι ι ℝ) - Aᵀ * A).PosSemidef) :
    IsPerturbationGainBounded α A M 0 := by
  rwa [isPerturbationGainBounded_iff, kalmanGainFactor_zero_right hM, Matrix.transpose_one,
    mul_one, mul_one]

/-- Zero-dynamics sufficient condition ($A = 0$): for every $\alpha \ge 0$ and arbitrary $M, N$,
`IsPerturbationGainBounded α 0 M N` holds. -/
theorem isPerturbationGainBounded_zero_matrix {α : ℝ} (hα : 0 ≤ α) (M N : Matrix ι ι ℝ) :
    IsPerturbationGainBounded α 0 M N := by
  rw [isPerturbationGainBounded_iff]; simpa using Matrix.PosDef.one.posSemidef.smul hα

/-- Polynomial-sum-of-squares helper: if $0 \preceq Z \preceq I$, then $0 \preceq I - Z^2$. -/
private lemma posSemidef_one_sub_sq {Z : Matrix ι ι ℝ}
    (hZ0 : Z.PosSemidef) (hZ1 : ((1 : Matrix ι ι ℝ) - Z).PosSemidef) :
    ((1 : Matrix ι ι ℝ) - Z * Z).PosSemidef := by
  have hZ_symm : Zᵀ = Z := Matrix.isHermitian_iff_isSymm.mp hZ0.isHermitian
  have h1Z_symm : ((1 : Matrix ι ι ℝ) - Z)ᵀ = 1 - Z := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hZ_symm]
  have ht1 : (((1 : Matrix ι ι ℝ) - Z) * (1 - Z) * (1 - Z)).PosSemidef := by
    have h := hZ1.mul_mul_conjTranspose_same (1 - Z)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, h1Z_symm] at h
  have ht2 : ((3 : ℝ) • (((1 : Matrix ι ι ℝ) - Z) * Z * (1 - Z))).PosSemidef := by
    have h := hZ0.mul_mul_conjTranspose_same (1 - Z)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, h1Z_symm] at h
    exact h.smul (by positivity)
  have ht3 : ((2 : ℝ) • (Z * ((1 : Matrix ι ι ℝ) - Z) * Z)).PosSemidef := by
    have h := hZ1.mul_mul_conjTranspose_same Z
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hZ_symm] at h
    exact h.smul (by positivity)
  have hid : (1 : Matrix ι ι ℝ) - Z * Z =
      ((1 - Z) * (1 - Z) * (1 - Z) + (3 : ℝ) • ((1 - Z) * Z * (1 - Z))) +
        (2 : ℝ) • (Z * (1 - Z) * Z) := by
    ext i j; simp only [Matrix.sub_mul, Matrix.mul_sub, mul_one, one_mul, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  exact hid ▸ (ht1.add ht2).add ht3

/-- **Conditioned contraction sufficient condition**: if $0 < m_0$,
$m_0 I \preceq M \preceq m_1 I$, $N \succeq 0$, $A^\top A \preceq \rho I$, and
$(m_1 / m_0) \rho \le \alpha$, then `IsPerturbationGainBounded α A M N` holds. -/
theorem isPerturbationGainBounded_of_conditioned_contraction {m₀ m₁ ρ α : ℝ}
    {A M N : Matrix ι ι ℝ} (hm₀ : 0 < m₀)
    (hM_lo : (M - m₀ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hM_hi : (m₁ • (1 : Matrix ι ι ℝ) - M).PosSemidef) (hN : N.PosSemidef)
    (hA : (ρ • (1 : Matrix ι ι ℝ) - Aᵀ * A).PosSemidef) (hα : (m₁ / m₀) * ρ ≤ α) :
    IsPerturbationGainBounded α A M N := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [isPerturbationGainBounded_iff, Subsingleton.elim (α • (1 : Matrix ι ι ℝ) -
      Aᵀ * (kalmanGainFactor M N)ᵀ * kalmanGainFactor M N * A) 0]
    exact Matrix.PosSemidef.zero
  have hm₁ : 0 ≤ m₁ := by
    have heq : (m₁ - m₀) • (1 : Matrix ι ι ℝ) = (m₁ • 1 - M) + (M - m₀ • 1) := by
      rw [sub_smul]; abel
    have htr : 0 ≤ ((m₁ - m₀) • (1 : Matrix ι ι ℝ)).trace := (heq ▸ hM_hi.add hM_lo).trace_nonneg
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htr
    exact hm₀.le.trans
      (sub_nonneg.mp (nonneg_of_mul_nonneg_left htr (Nat.cast_pos.mpr Fintype.card_pos)))
  have hm₀_one : (m₀ • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hm₀
  have hM : M.PosDef := Matrix.posDef_of_posDef_of_posSemidef_sub hm₀_one hM_lo
  set S : Matrix ι ι ℝ := CFC.sqrt M
  have hS_symm : Sᵀ = S :=
    Matrix.isHermitian_iff_isSymm.mp (CFC.sqrt_nonneg M).posSemidef.isHermitian
  have hSS : S * S = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hS_det : IsUnit S.det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_of_mul_isUnit_left (hSS ▸ hM.isUnit))
  have hSinv_symm : S⁻¹ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS_symm]
  have hMinv_eq : M⁻¹ = S⁻¹ * S⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [← hSS, Matrix.mul_assoc S S (S⁻¹ * S⁻¹), ← Matrix.mul_assoc S S⁻¹ S⁻¹,
      Matrix.mul_nonsing_inv S hS_det, one_mul, Matrix.mul_nonsing_inv S hS_det]
  set H : Matrix ι ι ℝ := S * N * S
  have hH_psd : H.PosSemidef := by
    simpa [H, Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm] using
      hN.mul_mul_conjTranspose_same S
  have h1H_posDef : ((1 : Matrix ι ι ℝ) + H).PosDef := Matrix.PosDef.one.add_posSemidef hH_psd
  have h1H_det : IsUnit ((1 : Matrix ι ι ℝ) + H).det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp h1H_posDef.isUnit
  set Z : Matrix ι ι ℝ := ((1 : Matrix ι ι ℝ) + H)⁻¹
  have hZ_psd : Z.PosSemidef := h1H_posDef.inv.posSemidef
  have hZ_symm : Zᵀ = Z := Matrix.isHermitian_iff_isSymm.mp hZ_psd.isHermitian
  have h1_sub_Zsq : ((1 : Matrix ι ι ℝ) - Z * Z).PosSemidef := by
    refine posSemidef_one_sub_sq hZ_psd ?_
    have hinv1 : (1 : Matrix ι ι ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one 1)
    have h := posSemidef_inv_sub_inv_of_posDef (N := 1 + H) Matrix.PosDef.one
      (by simpa using hH_psd)
    rwa [hinv1] at h
  have hMN_inv : (M⁻¹ + N)⁻¹ = S * Z * S := Matrix.inv_eq_right_inv <| by
    have hSNS : S⁻¹ * (S * N * S) * S⁻¹ = N := by
      rw [← Matrix.mul_assoc S⁻¹ (S * N) S, ← Matrix.mul_assoc S⁻¹ S N,
        Matrix.nonsing_inv_mul S hS_det, one_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv S hS_det, mul_one]
    have hfactor : M⁻¹ + N = S⁻¹ * ((1 : Matrix ι ι ℝ) + H) * S⁻¹ := by
      dsimp only [H]; rw [Matrix.mul_add, Matrix.add_mul, mul_one, ← hMinv_eq, hSNS]
    rw [hfactor]
    calc S⁻¹ * (1 + H) * S⁻¹ * (S * Z * S)
        = S⁻¹ * ((1 + H) * ((S⁻¹ * S) * Z)) * S := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        dsimp only [Z]; rw [Matrix.nonsing_inv_mul S hS_det, one_mul,
          Matrix.mul_nonsing_inv (1 + H) h1H_det, mul_one, Matrix.nonsing_inv_mul S hS_det]
  set K : Matrix ι ι ℝ := kalmanGainFactor M N
  have hK_eq : K = S * Z * S⁻¹ := by
    rw [show K = kalmanGainFactor M N from rfl, kalmanGainFactor_def, hMN_inv, hMinv_eq,
      ← Matrix.mul_assoc (S * Z * S) S⁻¹ S⁻¹, Matrix.mul_assoc (S * Z) S S⁻¹,
      Matrix.mul_nonsing_inv S hS_det, mul_one]
  have hKtK : Kᵀ * K = (S⁻¹ * Z) * M * (S⁻¹ * Z)ᵀ := by
    rw [hK_eq, ← hSS]
    simp only [Matrix.transpose_mul, hS_symm, hSinv_symm, hZ_symm, Matrix.mul_assoc]
  have hB1 : (m₁ • (S⁻¹ * Z * Z * S⁻¹) - Kᵀ * K).PosSemidef := by
    have hconj := hM_hi.mul_mul_conjTranspose_same (S⁻¹ * Z)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, ← hKtK]
      at hconj
    simpa only [Matrix.mul_smul, Matrix.smul_mul, mul_one, Matrix.transpose_mul, hSinv_symm,
      hZ_symm, Matrix.mul_assoc] using hconj
  have hB2 : (m₁ • M⁻¹ - m₁ • (S⁻¹ * Z * Z * S⁻¹)).PosSemidef := by
    have hconj := h1_sub_Zsq.mul_mul_conjTranspose_same S⁻¹
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hSinv_symm, Matrix.mul_sub, Matrix.sub_mul,
      mul_one, ← hMinv_eq] at hconj
    simpa only [smul_sub, Matrix.mul_assoc] using hconj.smul hm₁
  have hB3 : ((m₁ / m₀) • (1 : Matrix ι ι ℝ) - m₁ • M⁻¹).PosSemidef := by
    have hinv_m₀ : (m₀ • (1 : Matrix ι ι ℝ))⁻¹ = m₀⁻¹ • (1 : Matrix ι ι ℝ) :=
      Matrix.inv_eq_right_inv
        (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hm₀.ne', one_mul, one_smul])
    have hMinv_ub := hinv_m₀ ▸ posSemidef_inv_sub_inv_of_posDef hm₀_one hM_lo
    simpa [smul_sub, smul_smul, div_eq_mul_inv] using hMinv_ub.smul hm₁
  have hKtK_ub : ((m₁ / m₀) • (1 : Matrix ι ι ℝ) - Kᵀ * K).PosSemidef := by
    have heq : (m₁ / m₀) • (1 : Matrix ι ι ℝ) - Kᵀ * K =
        ((m₁ / m₀) • 1 - m₁ • M⁻¹) + (m₁ • M⁻¹ - m₁ • (S⁻¹ * Z * Z * S⁻¹)) +
          (m₁ • (S⁻¹ * Z * Z * S⁻¹) - Kᵀ * K) := by abel
    exact heq ▸ (hB3.add hB2).add hB1
  have hConjA : ((m₁ / m₀) • (Aᵀ * A) - Aᵀ * Kᵀ * K * A).PosSemidef := by
    have hconj := hKtK_ub.mul_mul_conjTranspose_same Aᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one] at hconj
    simpa only [Matrix.mul_assoc] using hconj
  have hScaleA : (((m₁ / m₀) * ρ) • (1 : Matrix ι ι ℝ) - (m₁ / m₀) • (Aᵀ * A)).PosSemidef := by
    simpa [smul_sub, smul_smul] using hA.smul (div_nonneg hm₁ hm₀.le)
  have hGap : ((α - (m₁ / m₀) * ρ) • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr hα)
  rw [isPerturbationGainBounded_iff]
  have hFinal : α • (1 : Matrix ι ι ℝ) - Aᵀ * Kᵀ * K * A =
      ((α - (m₁ / m₀) * ρ) • 1) + (((m₁ / m₀) * ρ) • 1 - (m₁ / m₀) • (Aᵀ * A)) +
        ((m₁ / m₀) • (Aᵀ * A) - Aᵀ * Kᵀ * K * A) := by rw [sub_smul]; abel
  exact hFinal ▸ (hGap.add hScaleA).add hConjA

/-- Every positive semidefinite matrix satisfies $P \preceq \mathrm{Tr}(P)\,I$. -/
theorem posSemidef_trace_smul_one_sub {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    (P.trace • (1 : Matrix ι ι ℝ) - P).PosSemidef := by
  let hH := hP.isHermitian
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Unitary.coe_mul_star_self hH.eigenvectorUnitary)
  have hspec : P = U * Matrix.diagonal hH.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hdiag_nonneg : ∀ i : ι, 0 ≤ P.trace - hH.eigenvalues i := fun i ↦ by
    have htr : P.trace = ∑ j : ι, hH.eigenvalues j := by simpa using hH.trace_eq_sum_eigenvalues
    rw [htr, sub_nonneg]
    exact Finset.single_le_sum (fun j _ ↦ hP.eigenvalues_nonneg j) (Finset.mem_univ i)
  have heq : P.trace • (1 : Matrix ι ι ℝ) - P =
      U * Matrix.diagonal (fun i : ι ↦ P.trace - hH.eigenvalues i) * Uᴴ := by
    have hdiag_sub : Matrix.diagonal (fun i : ι ↦ P.trace - hH.eigenvalues i) =
        P.trace • (1 : Matrix ι ι ℝ) - Matrix.diagonal hH.eigenvalues := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
      hU_mul, ← hspec]
  exact heq ▸ (Matrix.PosSemidef.diagonal hdiag_nonneg).mul_mul_conjTranspose_same U

end PerturbationGainBound

/-! ### Perturbation upper bounds for the Kalman error covariance update -/

section CovariancePerturbation

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

/-- Positive semidefinite upper-bound term
$\Delta f(P, \Delta P, S) = K(A P A^\top + W, C_S^\top V_S^{-1} C_S)\,(A \Delta P A^\top)\,
K(A P A^\top + W, C_S^\top V_S^{-1} C_S)^\top$ majorizing $f(P + \Delta P, S) - f(P, S)$. -/
noncomputable def covUpdatePerturbationBound (A W : Matrix ι ι ℝ) (C : Matrix κ ι ℝ)
    (V : Matrix κ κ ℝ) (P ΔP : Matrix ι ι ℝ) (S : Finset κ) : Matrix ι ι ℝ :=
  kalmanGainFactor (A * P * Aᵀ + W) (sensorInfoMatrix C V S) * (A * ΔP * Aᵀ) *
    (kalmanGainFactor (A * P * Aᵀ + W) (sensorInfoMatrix C V S))ᵀ

lemma covUpdatePerturbationBound_def (A W : Matrix ι ι ℝ) (C : Matrix κ ι ℝ)
    (V : Matrix κ κ ℝ) (P ΔP : Matrix ι ι ℝ) (S : Finset κ) :
    covUpdatePerturbationBound A W C V P ΔP S =
      kalmanGainFactor (A * P * Aᵀ + W) (sensorInfoMatrix C V S) * (A * ΔP * Aᵀ) *
        (kalmanGainFactor (A * P * Aᵀ + W) (sensorInfoMatrix C V S))ᵀ := by rfl

@[simp, grind =]
lemma covUpdatePerturbationBound_apply (A W : Matrix ι ι ℝ) (C : Matrix κ ι ℝ)
    (V : Matrix κ κ ℝ) (P ΔP : Matrix ι ι ℝ) (S : Finset κ) (i j : ι) :
    covUpdatePerturbationBound A W C V P ΔP S i j =
      (kalmanGainFactor (A * P * Aᵀ + W) (sensorInfoMatrix C V S) * (A * ΔP * Aᵀ) *
        (kalmanGainFactor (A * P * Aᵀ + W) (sensorInfoMatrix C V S))ᵀ) i j := by rfl

/-- Unfactored formula for `covUpdatePerturbationBound` when $W \succ 0, V \succ 0, P \succeq 0$. -/
theorem covUpdatePerturbationBound_eq_unfactored (A : Matrix ι ι ℝ) {W : Matrix ι ι ℝ}
    (C : Matrix κ ι ℝ) {V : Matrix κ κ ℝ} {P : Matrix ι ι ℝ} (ΔP : Matrix ι ι ℝ)
    (hW : W.PosDef) (hV : V.PosDef) (hP : P.PosSemidef) (S : Finset κ) :
    covUpdatePerturbationBound A W C V P ΔP S =
      ((A * P * Aᵀ + W)⁻¹ + sensorInfoMatrix C V S)⁻¹ * (A * P * Aᵀ + W)⁻¹ * A * ΔP * Aᵀ *
        (A * P * Aᵀ + W)⁻¹ * ((A * P * Aᵀ + W)⁻¹ + sensorInfoMatrix C V S)⁻¹ := by
  rw [covUpdatePerturbationBound_def,
    transpose_kalmanGainFactor (posDef_priorCov A hW hP) (posSemidef_sensorInfoMatrix C hV S),
    kalmanGainFactor_def]
  simp only [Matrix.mul_assoc]

/-- Positive semidefiniteness of `covUpdatePerturbationBound` whenever $\Delta P \succeq 0$. -/
theorem posSemidef_covUpdatePerturbationBound (A W : Matrix ι ι ℝ) (C : Matrix κ ι ℝ)
    (V : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) {ΔP : Matrix ι ι ℝ} (hΔP : ΔP.PosSemidef)
    (S : Finset κ) : (covUpdatePerturbationBound A W C V P ΔP S).PosSemidef := by
  set K : Matrix ι ι ℝ := kalmanGainFactor (A * P * Aᵀ + W) (sensorInfoMatrix C V S)
  have heq : covUpdatePerturbationBound A W C V P ΔP S = (K * A) * ΔP * (K * A)ᴴ := by
    rw [covUpdatePerturbationBound_def, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [K, Matrix.transpose_mul, Matrix.mul_assoc]
  exact heq ▸ hΔP.mul_mul_conjTranspose_same (K * A)

/-- **Unconditional Loewner perturbation upper bound for `covUpdate`**: for $W \succ 0$,
$V \succ 0$, $P \succeq 0$, $\Delta P \succeq 0$, and $S$,
$f(P + \Delta P, S) \preceq f(P, S) + \Delta f(P, \Delta P, S)$. -/
theorem posSemidef_covUpdate_add_le_perturbation (A : Matrix ι ι ℝ) {W : Matrix ι ι ℝ}
    (C : Matrix κ ι ℝ) {V : Matrix κ κ ℝ} {P ΔP : Matrix ι ι ℝ}
    (hW : W.PosDef) (hV : V.PosDef) (hP : P.PosSemidef) (hΔP : ΔP.PosSemidef) (S : Finset κ) :
    (covUpdate A W C V P S + covUpdatePerturbationBound A W C V P ΔP S -
      covUpdate A W C V (P + ΔP) S).PosSemidef := by
  have hprior_add : A * (P + ΔP) * Aᵀ + W = (A * P * Aᵀ + W) + A * ΔP * Aᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul]; abel
  simpa only [covUpdate_def, covUpdatePerturbationBound_def, hprior_add] using
    posSemidef_woodbury_perturbation_bound A (posDef_priorCov A hW hP)
      (posSemidef_sensorInfoMatrix C hV S) hΔP

/-- Trace bound on `covUpdatePerturbationBound` under `IsPerturbationGainBounded`. -/
theorem trace_covUpdatePerturbationBound_le {α : ℝ} {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ}
    {V : Matrix κ κ ℝ} {P ΔP : Matrix ι ι ℝ} {S : Finset κ}
    (hG : IsPerturbationGainBounded α A (A * P * Aᵀ + W) (sensorInfoMatrix C V S))
    (hΔP : ΔP.PosSemidef) :
    (covUpdatePerturbationBound A W C V P ΔP S).trace ≤ α * ΔP.trace :=
  covUpdatePerturbationBound_def A W C V P ΔP S ▸
    trace_kalmanGainFactor_conj_le_of_isPerturbationGainBounded hG hΔP

/-- **Covariance update perturbation bound at general gain rate $\alpha$**: under $W \succ 0$,
$V \succ 0$, $P \succeq 0$, $\Delta P \succeq 0$, and `IsPerturbationGainBounded`, there exists
$\Delta f \succeq 0$ with $f(P + \Delta P, S) \preceq f(P, S) + \Delta f$ and
$\mathrm{Tr}(\Delta f) \le \alpha\,\mathrm{Tr}(\Delta P)$. -/
theorem exists_posSemidef_covUpdate_add_le_of_gainBounded {α : ℝ} (A : Matrix ι ι ℝ)
    {W : Matrix ι ι ℝ} (C : Matrix κ ι ℝ) {V : Matrix κ κ ℝ} {P ΔP : Matrix ι ι ℝ}
    (hW : W.PosDef) (hV : V.PosDef) (hP : P.PosSemidef) (hΔP : ΔP.PosSemidef) (S : Finset κ)
    (hG : IsPerturbationGainBounded α A (A * P * Aᵀ + W) (sensorInfoMatrix C V S)) :
    ∃ Δf : Matrix ι ι ℝ, Δf.PosSemidef ∧
      (covUpdate A W C V P S + Δf - covUpdate A W C V (P + ΔP) S).PosSemidef ∧
      Δf.trace ≤ α * ΔP.trace :=
  ⟨covUpdatePerturbationBound A W C V P ΔP S,
    posSemidef_covUpdatePerturbationBound A W C V P hΔP S,
    posSemidef_covUpdate_add_le_perturbation A C hW hV hP hΔP S,
    trace_covUpdatePerturbationBound_le hG hΔP⟩

/-- **Unit-rate covariance update perturbation bound**: under $W \succ 0$, $V \succ 0$,
$P \succeq 0$, $\Delta P \succeq 0$, and `IsPerturbationGainBounded 1`, there exists
$\Delta f \succeq 0$ with $f(P + \Delta P, S) \preceq f(P, S) + \Delta f$ and
$\mathrm{Tr}(\Delta f) \le \mathrm{Tr}(\Delta P)$. -/
theorem exists_posSemidef_covUpdate_add_le (A : Matrix ι ι ℝ) {W : Matrix ι ι ℝ}
    (C : Matrix κ ι ℝ) {V : Matrix κ κ ℝ} {P ΔP : Matrix ι ι ℝ}
    (hW : W.PosDef) (hV : V.PosDef) (hP : P.PosSemidef) (hΔP : ΔP.PosSemidef) (S : Finset κ)
    (hG : IsPerturbationGainBounded 1 A (A * P * Aᵀ + W) (sensorInfoMatrix C V S)) :
    ∃ Δf : Matrix ι ι ℝ, Δf.PosSemidef ∧
      (covUpdate A W C V P S + Δf - covUpdate A W C V (P + ΔP) S).PosSemidef ∧
      Δf.trace ≤ ΔP.trace := by
  simpa only [one_mul] using
    exists_posSemidef_covUpdate_add_le_of_gainBounded A C hW hV hP hΔP S hG

/-- Uniform perturbation gain bound at rate $\alpha$ on $\mathbb{S}_+^n(\gamma)$. -/
def IsUniformGainBoundedOn (admissible : Finset (Finset κ)) (γ α : ℝ)
    (A W : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) : Prop :=
  ∀ P ∈ traceBoundedPSD ι γ, ∀ S ∈ admissible,
    IsPerturbationGainBounded α A (A * P * Aᵀ + W) (sensorInfoMatrix C V S)

lemma isUniformGainBoundedOn_def (admissible : Finset (Finset κ)) (γ α : ℝ)
    (A W : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) :
    IsUniformGainBoundedOn admissible γ α A W C V =
      ∀ P ∈ traceBoundedPSD ι γ, ∀ S ∈ admissible,
        IsPerturbationGainBounded α A (A * P * Aᵀ + W) (sensorInfoMatrix C V S) := by rfl

@[simp, grind =]
lemma isUniformGainBoundedOn_iff {admissible : Finset (Finset κ)} {γ α : ℝ}
    {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ} :
    IsUniformGainBoundedOn admissible γ α A W C V ↔
      ∀ P ∈ traceBoundedPSD ι γ, ∀ S ∈ admissible,
        IsPerturbationGainBounded α A (A * P * Aᵀ + W) (sensorInfoMatrix C V S) := by rfl

/-- Global perturbation gain bound at rate $\alpha$ over all $P \succeq 0$. -/
def IsUniformGainBounded (admissible : Finset (Finset κ)) (α : ℝ)
    (A W : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) : Prop :=
  ∀ P : Matrix ι ι ℝ, P.PosSemidef → ∀ S ∈ admissible,
    IsPerturbationGainBounded α A (A * P * Aᵀ + W) (sensorInfoMatrix C V S)

lemma isUniformGainBounded_def (admissible : Finset (Finset κ)) (α : ℝ)
    (A W : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) :
    IsUniformGainBounded admissible α A W C V =
      ∀ P : Matrix ι ι ℝ, P.PosSemidef → ∀ S ∈ admissible,
        IsPerturbationGainBounded α A (A * P * Aᵀ + W) (sensorInfoMatrix C V S) := by rfl

@[simp, grind =]
lemma isUniformGainBounded_iff {admissible : Finset (Finset κ)} {α : ℝ}
    {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ} :
    IsUniformGainBounded admissible α A W C V ↔
      ∀ P : Matrix ι ι ℝ, P.PosSemidef → ∀ S ∈ admissible,
        IsPerturbationGainBounded α A (A * P * Aᵀ + W) (sensorInfoMatrix C V S) := by rfl

/-- A global gain bound on $\mathbb{S}_+^n$ restricts to $\mathbb{S}_+^n(\gamma)$. -/
theorem IsUniformGainBounded.isUniformGainBoundedOn {admissible : Finset (Finset κ)}
    {α : ℝ} {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ}
    (h : IsUniformGainBounded admissible α A W C V) (γ : ℝ) :
    IsUniformGainBoundedOn admissible γ α A W C V := by
  rw [isUniformGainBoundedOn_iff]
  exact fun P hP S hS ↦ isUniformGainBounded_iff.mp h P (mem_traceBoundedPSD_iff.mp hP).1 S hS

/-- Zero-dynamics ($A = 0$) satisfies `IsUniformGainBounded` for every $\alpha \ge 0$. -/
theorem isUniformGainBounded_zero_matrix (admissible : Finset (Finset κ)) {α : ℝ} (hα : 0 ≤ α)
    (W : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) :
    IsUniformGainBounded admissible α 0 W C V := by
  rw [isUniformGainBounded_iff]
  exact fun _ _ _ _ ↦ isPerturbationGainBounded_zero_matrix hα _ _

/-- Zero-measurement ($C = 0$) satisfies `IsUniformGainBounded` when $W \succ 0$ and
$A^\top A \preceq \alpha I$. -/
theorem isUniformGainBounded_zero_sensors (admissible : Finset (Finset κ)) {α : ℝ}
    {A W : Matrix ι ι ℝ} (V : Matrix κ κ ℝ) (hW : W.PosDef)
    (hA : (α • (1 : Matrix ι ι ℝ) - Aᵀ * A).PosSemidef) :
    IsUniformGainBounded admissible α A W (0 : Matrix κ ι ℝ) V := by
  rw [isUniformGainBounded_iff]
  intro P hP S _
  have hInfoZero : sensorInfoMatrix (0 : Matrix κ ι ℝ) V S = 0 := by
    simp [sensorInfoMatrix_def, sensorSubmatrix_def]
  exact hInfoZero ▸ isPerturbationGainBounded_of_zero_right (posDef_priorCov A hW hP) hA

/-- **Conditioned contraction criterion for `IsUniformGainBoundedOn`**: if $0 < w_0$,
$w_0 I \preceq W \preceq w_1 I$, $V \succ 0$, $\gamma \ge 0$, $A A^\top \preceq \rho_1 I$,
$A^\top A \preceq \rho_2 I$, and $(((\rho_1 \gamma + w_1) / w_0) \rho_2) \le \alpha$, then
`IsUniformGainBoundedOn admissible γ α A W C V` holds. -/
theorem isUniformGainBoundedOn_of_conditioned_contraction (admissible : Finset (Finset κ))
    {γ w₀ w₁ ρ₁ ρ₂ α : ℝ} {A W : Matrix ι ι ℝ} (C : Matrix κ ι ℝ) {V : Matrix κ κ ℝ}
    (hw₀ : 0 < w₀) (hW_lo : (W - w₀ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hW_hi : (w₁ • (1 : Matrix ι ι ℝ) - W).PosSemidef) (hV : V.PosDef) (hγ : 0 ≤ γ)
    (hAAt : (ρ₁ • (1 : Matrix ι ι ℝ) - A * Aᵀ).PosSemidef)
    (hAtA : (ρ₂ • (1 : Matrix ι ι ℝ) - Aᵀ * A).PosSemidef)
    (hα : ((ρ₁ * γ + w₁) / w₀) * ρ₂ ≤ α) :
    IsUniformGainBoundedOn admissible γ α A W C V := by
  rw [isUniformGainBoundedOn_iff]
  intro P hP S _
  obtain ⟨hP_psd, hP_tr⟩ := mem_traceBoundedPSD_iff.mp hP
  have hAPA_psd : (A * P * Aᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hP_psd.mul_mul_conjTranspose_same A
  have hM_lo : (A * P * Aᵀ + W - w₀ • (1 : Matrix ι ι ℝ)).PosSemidef :=
    add_sub_assoc (A * P * Aᵀ) W (w₀ • 1) ▸ hAPA_psd.add hW_lo
  have hP_le_γ : (γ • (1 : Matrix ι ι ℝ) - P).PosSemidef := by
    have h1 := posSemidef_trace_smul_one_sub hP_psd
    have h2 := Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr hP_tr) (x := (1 : Matrix ι ι ℝ))
    have heq : γ • (1 : Matrix ι ι ℝ) - P =
        ((γ - P.trace) • 1) + (P.trace • 1 - P) := by rw [sub_smul]; abel
    exact heq ▸ h2.add h1
  have hAPA_ub : ((ρ₁ * γ) • (1 : Matrix ι ι ℝ) - A * P * Aᵀ).PosSemidef := by
    have hconj := hP_le_γ.mul_mul_conjTranspose_same A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, mul_one] at hconj
    have hscale := hAAt.smul hγ
    rw [smul_sub, smul_smul, mul_comm γ ρ₁] at hscale
    exact sub_add_sub_cancel ((ρ₁ * γ) • 1) (γ • (A * Aᵀ)) (A * P * Aᵀ) ▸ hscale.add hconj
  have hM_hi : ((ρ₁ * γ + w₁) • (1 : Matrix ι ι ℝ) - (A * P * Aᵀ + W)).PosSemidef := by
    have heq : (ρ₁ * γ + w₁) • (1 : Matrix ι ι ℝ) - (A * P * Aᵀ + W) =
        ((ρ₁ * γ) • 1 - A * P * Aᵀ) + (w₁ • 1 - W) := by rw [add_smul]; abel
    exact heq ▸ hAPA_ub.add hW_hi
  exact isPerturbationGainBounded_of_conditioned_contraction hw₀ hM_lo hM_hi
    (posSemidef_sensorInfoMatrix C hV S) hAtA hα

end CovariancePerturbation

end Papers.arxiv_2012_12842
