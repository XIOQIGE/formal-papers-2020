module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jemima M. Tabeart, Sarah L. Dance, Amos S.
   Lawless, Nancy K. Nichols, Joanne A. Waller, "New bounds on the condition number of the
   Hessian of the preconditioned variational data assimilation problem", arXiv:2010.08416,
   https://arxiv.org/abs/2010.08416. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_08416.Defs
public import PaperLib.Analysis.Matrix.CirculantHermitian
public import PaperLib.Analysis.Matrix.SkewHermitianSpectral
public import PaperLib.Analysis.Matrix.WangZhangMajorization
public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Background Eigenvalue Inequalities, Haben's Bounds, and Rank-`p` Spectral Reduction

This module formalizes Section 2.1 (outer-loop increments and innovation vectors), Section 2.2
(eigenvalue ordering convention, Wang–Zhang product eigenvalue inequalities, and Haben's
3D-Var/4D-Var condition-number bounds), and Section 3 Lemma 1 (exact rank-`p` reduction and
spectral shift decomposition of the preconditioned Hessian) of Tabeart et al., "New bounds on the
condition number of the Hessian of the preconditioned variational data assimilation problem"
(`arXiv:2010.08416`):

- **Outer-loop increments and innovations** (`outerLoopPriorIncrement`, `innovationVec`):
  prior increment `δx_b^{(l)} = x^b - x_0^{(l)}`, nonlinear innovation vector
  `d_i^{(l)} = y_i - h_i[x_i^{(l)}]`, and base outer-loop identities.
- **Descending eigenvalue ordering** (`eigDesc`, `eigDesc_antitone`,
  `eigDesc_zero_eq_maxEigenvalue`, `eigDesc_last_eq_minEigenvalue`).
- **Theorem 1 (, Wang & Zhang 1992, Theorem 3)**:
  `wangZhang_lidskii_sum_le_RCLike`, `wangZhang_lidskii_sum_le_of_fintype`, and `k = 1`
  specialization `wangZhang_lidskii_single_le`.
- **Theorem 2 (, Wang & Zhang 1992, Theorem 4)**:
  `wangZhang_wangsum_ge_RCLike`, `wangZhang_wangsum_ge_of_fintype`, and `k = 1`
  specialization `wangZhang_wangsum_single_ge`.
- **Underdetermined observation assumption and whitened covariance** (`UnderdeterminedObsAssm`,
  `whitenedObsCov`, `whitenedObsCov_posSemidef`, `whitenedObsCov_charpoly_eq`).
- **Lemma 1 and full spectral shift**:
  `minEigenvalue_precondUpdate_eq_zero`, `minEigenvalue_precondHessian_eq_one`,
  `maxEigenvalue_precondHessian_eq_one_add`, `condNumber_precondHessian_eq_one_add_sqrt`,
  `condNumber_precondHessian_eq_one_add_whitenedObsCov`,
  `condNumber_precondHessian_eq_one_add_B_mul` (`\eqref{eq:6:kShinevalsa}`),
  `condNumber_precondHessian_eq_one_add_Rinv_mul` (`\eqref{eq:6:kShinevalsb}`), and the full
  eigenvalue shift formulas `eigenvalues₀_precondHessian_castLE` and
  `eigenvalues₀_precondHessian_eq_one_of_le` used in Section 5.
- **Theorem 3 (, `\eqref{eq:6:habenbound}`, Haben 2011, Theorem 6.2.1)**:
  `haben_condNumber_bound` (general 4D-Var form) and `haben_condNumber_bound_threeDVar` (3D-Var
  form).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Tabeart20PreconditioningResubCleanCopy.tex` (`arXiv:2010.08416`):
  - Section 2.1 (eqs. `\eqref{eq:6:IncCostFn}`–`\eqref{eq:6:PrecondCostFn}`):
    `outerLoopPriorIncrement`, `innovationVec`.
  - Section 2.2: `eigDesc`, Theorem 1 (,
    `wangZhang_lidskii_sum_le_RCLike`, `wangZhang_lidskii_single_le`), Theorem 2
    (, `wangZhang_wangsum_ge_RCLike`, `wangZhang_wangsum_single_ge`),
    Theorem 3 (, `\eqref{eq:6:habenbound}`, `haben_condNumber_bound`,
    `haben_condNumber_bound_threeDVar`).
  - Section 3 (, , `\eqref{eq:6:kShinevalsa}`,
    `\eqref{eq:6:kShinevalsb}`) and Section 5 (full spectrum shift of `Ŝ`):
    `UnderdeterminedObsAssm`, `whitenedObsCov`, `condNumber_precondHessian_eq_one_add_B_mul`,
    `condNumber_precondHessian_eq_one_add_Rinv_mul`, `eigenvalues₀_precondHessian_castLE`,
    `eigenvalues₀_precondHessian_eq_one_of_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2010_08416

open Matrix
open scoped ComplexOrder MatrixOrder

/-! ### 1. Outer-Loop Increments and Innovation Vectors (Section 2.1) -/

section OuterLoopDefinitions

/-- Prior state increment `δx_b^{(l)} = x^b - x_0^{(l)}` at the `l`-th Gauss–Newton outer loop
(`Section 2.1`, `\eqref{eq:6:IncCostFn}`). -/
def outerLoopPriorIncrement {ιN : Type*} (xB x0_l : ιN → ℝ) : ιN → ℝ :=
  xB - x0_l

theorem outerLoopPriorIncrement_def {ιN : Type*} (xB x0_l : ιN → ℝ) :
    outerLoopPriorIncrement xB x0_l = xB - x0_l := by
  rfl

@[simp]
theorem outerLoopPriorIncrement_apply {ιN : Type*} (xB x0_l : ιN → ℝ) (k : ιN) :
    outerLoopPriorIncrement xB x0_l k = xB k - x0_l k := by
  rfl

/-- At outer loop `l = 0` initialized at `x_0^{(0)} = x^b`, the prior increment vanishes:
`δx_b^{(0)} = 0`. -/
@[simp]
theorem outerLoopPriorIncrement_self {ιN : Type*} (xB : ιN → ℝ) :
    outerLoopPriorIncrement xB xB = 0 := by
  ext k
  simp [outerLoopPriorIncrement]

/-- Transformed prior increment `δz_b^{(0)} = B⁻¹/² δx_b^{(0)}` vanishes when `x_0^{(0)} = x^b`. -/
theorem transformedPriorIncrement_self {ιN : Type*} [Fintype ιN] [DecidableEq ιN]
    (B : Matrix ιN ιN ℝ) (xB : ιN → ℝ) :
    (CFC.sqrt B)⁻¹ *ᵥ outerLoopPriorIncrement xB xB = 0 := by
  rw [outerLoopPriorIncrement_self, mulVec_zero]

/-- Nonlinear innovation vector `d_i^{(l)} = y_i - h_i[x_i^{(l)}]` measuring the misfit between
observations `y_i` and the nonlinear observation operator applied to the `l`-th outer-loop state
estimate `x_i^{(l)}` (`Section 2.1`, `\eqref{eq:6:IncCostFn}`). -/
def innovationVec {ιN ιp : Type*} (y_i : ιp → ℝ) (h_i : (ιN → ℝ) → (ιp → ℝ))
    (x_il : ιN → ℝ) : ιp → ℝ :=
  y_i - h_i x_il

theorem innovationVec_def {ιN ιp : Type*} (y_i : ιp → ℝ) (h_i : (ιN → ℝ) → (ιp → ℝ))
    (x_il : ιN → ℝ) :
    innovationVec y_i h_i x_il = y_i - h_i x_il := by
  rfl

@[simp]
theorem innovationVec_apply {ιN ιp : Type*} (y_i : ιp → ℝ) (h_i : (ιN → ℝ) → (ιp → ℝ))
    (x_il : ιN → ℝ) (j : ιp) :
    innovationVec y_i h_i x_il j = y_i j - h_i x_il j := by
  rfl

/-- Exact model-observation agreement `y_i = h_i[x_i^{(l)}]` yields zero innovation. -/
@[simp]
theorem innovationVec_of_eq {ιN ιp : Type*} (h_i : (ιN → ℝ) → (ιp → ℝ)) (x_il : ιN → ℝ) :
    innovationVec (h_i x_il) h_i x_il = 0 := by
  ext j
  simp [innovationVec]

end OuterLoopDefinitions

/-! ### 2. Descending Eigenvalue Ordering Convention (Section 2.2) -/

section EigenvalueOrdering

/-- Eigenvalues of a Hermitian matrix ordered in non-increasing order
`λ_0(A) ≥ λ_1(A) ≥ ... ≥ λ_{k-1}(A)` (0-indexed counterpart of the paper's 1-indexed convention
`λ_max(A) = λ_1(A) ≥ λ_2(A) ≥ ... ≥ λ_k(A) = λ_min(A)` in `Section 2.2`). -/
noncomputable def eigDesc {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) : Fin (Fintype.card n) → ℝ :=
  hA.eigenvalues₀

theorem eigDesc_def {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    eigDesc hA = hA.eigenvalues₀ := by
  rfl

@[simp]
theorem eigDesc_apply {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i : Fin (Fintype.card n)) :
    eigDesc hA i = hA.eigenvalues₀ i := by
  rfl

/-- The descending eigenvalue sequence `eigDesc hA` is antitone (`λ_i(A) ≥ λ_j(A)` for `i ≤ j`). -/
theorem eigDesc_antitone {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Antitone (eigDesc hA) :=
  hA.eigenvalues₀_antitone

/-- The leading descending eigenvalue `eigDesc hA 0` equals `hA.maxEigenvalue`. -/
theorem eigDesc_zero_eq_maxEigenvalue {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    eigDesc hA ⟨0, Fintype.card_pos⟩ = hA.maxEigenvalue :=
  hA.maxEigenvalue_def.symm

/-- The trailing descending eigenvalue `eigDesc hA (card n - 1)` equals `hA.minEigenvalue`. -/
theorem eigDesc_last_eq_minEigenvalue {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    eigDesc hA ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      hA.minEigenvalue :=
  hA.minEigenvalue_eq_eigenvalues₀_last.symm

end EigenvalueOrdering

/-! ### 3. Wang–Zhang Product Eigenvalue Inequalities (Theorems 1 and 2) -/

section WangZhangTheorems

/-- **Theorem 1 (, Wang and Zhang 1992, Theorem 3)**:
For positive semi-definite Hermitian matrices `F, G ∈ 𝕜^{d × d}` and an order-preserving index
selection `idx : Fin k ↪o Fin d`, the partial sum of `k` eigenvalues of `F * G` at indices `idx`
satisfies `∑_{t=1}^k λ_{i_t}(F G) ≤ ∑_{t=1}^k λ_{i_t}(F) λ_t(G)`. -/
theorem wangZhang_lidskii_sum_le_RCLike {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    {F G : Matrix (Fin d) (Fin d) 𝕜} (hF : F.PosSemidef) (hG : G.PosSemidef)
    (idx : Fin k ↪o Fin d) :
    ∑ t : Fin k,
        (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀
          (Fin.cast (Fintype.card_fin d).symm (idx t)) ≤
      ∑ t : Fin k, hF.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm (idx t)) *
        hG.isHermitian.eigenvalues₀ (Fin.castLE
          (by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding idx.toEmbedding)
          t) :=
  hF.sum_eigenvalues₀_sqrt_mul_mul_sqrt_le hG idx

/-- **Theorem 1 (general finite index type)**: Wang–Zhang Theorem 3 on an arbitrary finite
index type `n`. -/
theorem wangZhang_lidskii_sum_le_of_fintype {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {k : ℕ} {F G : Matrix n n 𝕜} (hF : F.PosSemidef) (hG : G.PosSemidef)
    (idx : Fin k ↪o Fin (Fintype.card n)) :
    ∑ t : Fin k, (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ (idx t) ≤
      ∑ t : Fin k, hF.isHermitian.eigenvalues₀ (idx t) *
        hG.isHermitian.eigenvalues₀ (Fin.castLE (by
          simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding idx.toEmbedding) t) :=
  hF.sum_eigenvalues₀_sqrt_mul_mul_sqrt_le_of_fintype hG idx

/-- **Theorem 1 (`k = 1` specialization)**: `λ_i(F * G) ≤ λ_i(F) * λ_max(G)` for positive
semi-definite Hermitian matrices `F, G`. -/
theorem wangZhang_lidskii_single_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] {F G : Matrix n n 𝕜} (hF : F.PosSemidef) (hG : G.PosSemidef)
    (i : Fin (Fintype.card n)) :
    (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ i ≤
      hF.isHermitian.eigenvalues₀ i * hG.isHermitian.maxEigenvalue := by
  simpa only [hG.isHermitian.maxEigenvalue_def] using
    hF.eigenvalues₀_sqrt_mul_mul_sqrt_le_mul hG i

/-- **Theorem 2 (, Wang and Zhang 1992, Theorem 4)**:
For positive semi-definite Hermitian matrices `F, G ∈ 𝕜^{d × d}` and an order-preserving index
selection `idx : Fin k ↪o Fin d`,
`∑_{t=1}^k λ_{i_t}(F) λ_{d - t + 1}(G) ≤ ∑_{t=1}^k λ_{i_t}(F G)`. -/
theorem wangZhang_wangsum_ge_RCLike {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ}
    {F G : Matrix (Fin d) (Fin d) 𝕜} (hF : F.PosSemidef) (hG : G.PosSemidef)
    (idx : Fin k ↪o Fin d) :
    ∑ t : Fin k, hF.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm (idx t)) *
        hG.isHermitian.eigenvalues₀ ⟨d - 1 - t.1, by
          rw [Fintype.card_fin]; have := t.2
          have hkd : k ≤ d := by
            simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding idx.toEmbedding
          omega⟩ ≤
      ∑ t : Fin k,
        (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀
          (Fin.cast (Fintype.card_fin d).symm (idx t)) :=
  hF.sum_le_sum_eigenvalues₀_sqrt_mul_mul_sqrt hG idx

/-- **Theorem 2 (general finite index type)**: Wang–Zhang Theorem 4 on an arbitrary finite
index type `n`. -/
theorem wangZhang_wangsum_ge_of_fintype {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {k : ℕ} {F G : Matrix n n 𝕜} (hF : F.PosSemidef) (hG : G.PosSemidef)
    (idx : Fin k ↪o Fin (Fintype.card n)) :
    ∑ t : Fin k, hF.isHermitian.eigenvalues₀ (idx t) *
        hG.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1 - t.1, by
          have := t.2
          have hkn : k ≤ Fintype.card n := by
            simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding idx.toEmbedding
          omega⟩ ≤
      ∑ t : Fin k, (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ (idx t) :=
  hF.sum_le_sum_eigenvalues₀_sqrt_mul_mul_sqrt_of_fintype hG idx

/-- **Theorem 2 (`k = 1` specialization)**: `λ_i(F) * λ_min(G) ≤ λ_i(F * G)` for positive
semi-definite Hermitian matrices `F, G`. -/
theorem wangZhang_wangsum_single_ge {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] {F G : Matrix n n 𝕜} (hF : F.PosSemidef) (hG : G.PosSemidef)
    (i : Fin (Fintype.card n)) :
    hF.isHermitian.eigenvalues₀ i * hG.isHermitian.minEigenvalue ≤
      (isHermitian_sqrt_mul_mul_sqrt F hG.isHermitian).eigenvalues₀ i := by
  simpa only [hG.isHermitian.minEigenvalue_eq_eigenvalues₀_last] using
    hF.mul_le_eigenvalues₀_sqrt_mul_mul_sqrt hG i

end WangZhangTheorems

/-! ### 4. Underdetermined Observation Assumption and Whitened Covariance -/

section WhitenedObservationCovariance

/-- Key dimension assumption: the total number of observations `p`
across the assimilation window is strictly smaller than the number of state variables `N`
(`p < N`). -/
def UnderdeterminedObsAssm (ιp ιN : Type*) [Fintype ιp] [Fintype ιN] : Prop :=
  Fintype.card ιp < Fintype.card ιN

@[simp]
theorem underdeterminedObsAssm_iff (ιp ιN : Type*) [Fintype ιp] [Fintype ιN] :
    UnderdeterminedObsAssm ιp ιN ↔ Fintype.card ιp < Fintype.card ιN :=
  Iff.rfl

/-- Under `p < N`, the state index type `ιN` is automatically nonempty. -/
theorem UnderdeterminedObsAssm.nonempty_state {ιp ιN : Type*} [Fintype ιp] [Fintype ιN]
    (h : UnderdeterminedObsAssm ιp ιN) : Nonempty ιN :=
  Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt h)

/-- Whitened observation-space background covariance matrix
`R̂⁻¹/² Ĥ B Ĥᵀ R̂⁻¹/² ∈ ℝ^{p × p}` appearing in Haben's bounds (`\eqref{eq:6:habenbound}`). -/
noncomputable def whitenedObsCov {ιN ιp : Type*} [Fintype ιN]
    [Fintype ιp] [DecidableEq ιp] (B : Matrix ιN ιN ℝ) (Rhat : Matrix ιp ιp ℝ)
    (Hhat : Matrix ιp ιN ℝ) : Matrix ιp ιp ℝ :=
  (CFC.sqrt Rhat)⁻¹ * Hhat * B * Hhatᵀ * (CFC.sqrt Rhat)⁻¹

theorem whitenedObsCov_def {ιN ιp : Type*} [Fintype ιN]
    [Fintype ιp] [DecidableEq ιp] (B : Matrix ιN ιN ℝ) (Rhat : Matrix ιp ιp ℝ)
    (Hhat : Matrix ιp ιN ℝ) :
    whitenedObsCov B Rhat Hhat =
      (CFC.sqrt Rhat)⁻¹ * Hhat * B * Hhatᵀ * (CFC.sqrt Rhat)⁻¹ := by
  rfl

private noncomputable def whitenedObsDesign {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN]
    [Fintype ιp] [DecidableEq ιp] (B : Matrix ιN ιN ℝ) (Rhat : Matrix ιp ιp ℝ)
    (Hhat : Matrix ιp ιN ℝ) : Matrix ιp ιN ℝ :=
  (CFC.sqrt Rhat)⁻¹ * Hhat * CFC.sqrt B

private lemma whitenedObsDesign_mul_transpose_self {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN]
    [Fintype ιp] [DecidableEq ιp] {B : Matrix ιN ιN ℝ} (hB : B.PosSemidef)
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    whitenedObsDesign B Rhat Hhat * (whitenedObsDesign B Rhat Hhat)ᵀ =
      whitenedObsCov B Rhat Hhat := by
  have hBsym : (CFC.sqrt B)ᵀ = CFC.sqrt B := by
    have hh : (CFC.sqrt B).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian
    exact hh.isSymm.eq
  have hRsym : (CFC.sqrt Rhat)⁻¹ᵀ = (CFC.sqrt Rhat)⁻¹ := hR.inv_cfc_sqrt_transpose
  have hBsq : CFC.sqrt B * CFC.sqrt B = B := by
    calc CFC.sqrt B * CFC.sqrt B = CFC.sqrt B * (CFC.sqrt B)ᵀ := by rw [hBsym]
      _ = B := hB.sqrt_mul_transpose_sqrt
  simp only [whitenedObsDesign, whitenedObsCov_def, Matrix.transpose_mul, hBsym, hRsym,
    Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc (CFC.sqrt B), hBsq]

private lemma whitenedObsDesign_transpose_mul_self {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN]
    [Fintype ιp] [DecidableEq ιp] {B : Matrix ιN ιN ℝ} (hB : B.PosDef)
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    (whitenedObsDesign B Rhat Hhat)ᵀ * whitenedObsDesign B Rhat Hhat =
      CFC.sqrt B * Hhatᵀ * Rhat⁻¹ * Hhat * CFC.sqrt B := by
  have hBsym : (CFC.sqrt B)ᵀ = CFC.sqrt B := hB.posDef_cfc_sqrt.isHermitian.isSymm.eq
  have hRsym : (CFC.sqrt Rhat)⁻¹ᵀ = (CFC.sqrt Rhat)⁻¹ := hR.inv_cfc_sqrt_transpose
  have hRinv : (CFC.sqrt Rhat)⁻¹ * (CFC.sqrt Rhat)⁻¹ = Rhat⁻¹ := by
    calc (CFC.sqrt Rhat)⁻¹ * (CFC.sqrt Rhat)⁻¹
        = (CFC.sqrt Rhat)⁻¹ * (CFC.sqrt Rhat)⁻¹ᵀ := by rw [hRsym]
      _ = Rhat⁻¹ := hR.inv_cfc_sqrt_mul_transpose
  simp only [whitenedObsDesign, Matrix.transpose_mul, hBsym, hRsym, Matrix.mul_assoc]
  congr 2
  rw [← Matrix.mul_assoc (CFC.sqrt Rhat)⁻¹, hRinv]

/-- For any positive semidefinite background covariance `B` and positive definite observation
error covariance `Rhat`, the whitened observation-space covariance `whitenedObsCov B Rhat Hhat`
is positive semidefinite. -/
theorem whitenedObsCov_posSemidef {ιN ιp : Type*} [Fintype ιN]
    [Fintype ιp] [DecidableEq ιp] {B : Matrix ιN ιN ℝ} (hB : B.PosSemidef)
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    (whitenedObsCov B Rhat Hhat).PosSemidef := by
  classical
  rw [← whitenedObsDesign_mul_transpose_self hB hR Hhat]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_self_mul_conjTranspose (whitenedObsDesign B Rhat Hhat)

/-- Characteristic polynomial invariance under cyclic similarity:
`det(λI - R̂⁻¹/² Ĥ B Ĥᵀ R̂⁻¹/²) = det(λI - R̂⁻¹ Ĥ B Ĥᵀ)`. -/
theorem whitenedObsCov_charpoly_eq {ιN ιp : Type*} [Fintype ιN]
    [Fintype ιp] [DecidableEq ιp] (B : Matrix ιN ιN ℝ)
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    (whitenedObsCov B Rhat Hhat).charpoly = (Rhat⁻¹ * Hhat * B * Hhatᵀ).charpoly := by
  have hRinv : (CFC.sqrt Rhat)⁻¹ * (CFC.sqrt Rhat)⁻¹ = Rhat⁻¹ := by
    calc (CFC.sqrt Rhat)⁻¹ * (CFC.sqrt Rhat)⁻¹
        = (CFC.sqrt Rhat)⁻¹ * (CFC.sqrt Rhat)⁻¹ᵀ := by rw [hR.inv_cfc_sqrt_transpose]
      _ = Rhat⁻¹ := hR.inv_cfc_sqrt_mul_transpose
  have h1 : whitenedObsCov B Rhat Hhat =
      (CFC.sqrt Rhat)⁻¹ * (Hhat * B * Hhatᵀ * (CFC.sqrt Rhat)⁻¹) := by
    simp only [whitenedObsCov_def, Matrix.mul_assoc]
  rw [h1, Matrix.charpoly_mul_comm]
  have h2 : (Hhat * B * Hhatᵀ * (CFC.sqrt Rhat)⁻¹) * (CFC.sqrt Rhat)⁻¹ =
      (Hhat * B * Hhatᵀ) * Rhat⁻¹ := by
    simp only [Matrix.mul_assoc, hRinv]
  rw [h2, Matrix.charpoly_mul_comm]
  simp only [Matrix.mul_assoc]

end WhitenedObservationCovariance

/-! ### 5. Lemma 1 and Full Spectral Shift of the Preconditioned Hessian -/

section PrecondHessianSpectrum

private lemma maxEigenvalue_congr {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {A B : Matrix m m ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

private lemma eigenvalues₀_congr {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

/-- Low-rank preconditioned observation update `C = B¹/² Ĥᵀ R̂⁻¹ Ĥ B¹/²` (`Section 3`,
). -/
noncomputable def precondUpdate {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN]
    [Fintype ιp] [DecidableEq ιp] (B : Matrix ιN ιN ℝ) (Rhat : Matrix ιp ιp ℝ)
    (Hhat : Matrix ιp ιN ℝ) : Matrix ιN ιN ℝ :=
  CFC.sqrt B * Hhatᵀ * Rhat⁻¹ * Hhat * CFC.sqrt B

theorem precondUpdate_def {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN]
    [Fintype ιp] [DecidableEq ιp] (B : Matrix ιN ιN ℝ) (Rhat : Matrix ιp ιp ℝ)
    (Hhat : Matrix ιp ιN ℝ) :
    precondUpdate B Rhat Hhat = CFC.sqrt B * Hhatᵀ * Rhat⁻¹ * Hhat * CFC.sqrt B := by
  rfl

/-- The low-rank update `C = B¹/² Ĥᵀ R̂⁻¹ Ĥ B¹/²` is symmetric (Hermitian). -/
theorem isHermitian_precondUpdate {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN]
    [Fintype ιp] [DecidableEq ιp] {B : Matrix ιN ιN ℝ} (hB : B.PosDef)
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    (precondUpdate B Rhat Hhat).IsHermitian := by
  rw [precondUpdate_def, ← whitenedObsDesign_transpose_mul_self hB hR Hhat]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    isHermitian_conjTranspose_mul_self (whitenedObsDesign B Rhat Hhat)

/-- The observation-space pullback Gram matrix `Ĥᵀ R̂⁻¹ Ĥ` is positive semidefinite. -/
theorem posSemidef_obsGram {ιN ιp : Type*} [Finite ιN] [Fintype ιp] [DecidableEq ιp]
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    (Hhatᵀ * Rhat⁻¹ * Hhat).PosSemidef := by
  classical
  have _ := Fintype.ofFinite ιN
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hR.inv.posSemidef.conjTranspose_mul_mul_same Hhat

/-- The pushed-forward background covariance matrix `Ĥ B Ĥᵀ` is positive semidefinite. -/
theorem posSemidef_priorObsGram {ιN ιp : Type*} [Fintype ιN] [Finite ιp]
    {B : Matrix ιN ιN ℝ} (hB : B.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    (Hhat * B * Hhatᵀ).PosSemidef := by
  classical
  have _ := Fintype.ofFinite ιp
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hB.posSemidef.mul_mul_conjTranspose_same Hhat

/-- Under `p < N`, the rank-deficient update `C = B¹/² Ĥᵀ R̂⁻¹ Ĥ B¹/²` has minimum eigenvalue
`λ_min(C) = 0`. -/
theorem minEigenvalue_precondUpdate_eq_zero {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN]
    [Nonempty ιN] [Fintype ιp] [DecidableEq ιp] (hKey : UnderdeterminedObsAssm ιp ιN)
    {B : Matrix ιN ιN ℝ} (hB : B.PosDef) {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef)
    (Hhat : Matrix ιp ιN ℝ) :
    (isHermitian_precondUpdate hB hR Hhat).minEigenvalue = 0 := by
  have hlt : Fintype.card ιp < Fintype.card ιN := hKey
  let X := whitenedObsDesign B Rhat Hhat
  have hX : precondUpdate B Rhat Hhat = Xᴴ * X := by
    rw [precondUpdate_def, conjTranspose_eq_transpose_of_trivial]
    exact (whitenedObsDesign_transpose_mul_self hB hR Hhat).symm
  rw [(isHermitian_precondUpdate hB hR Hhat).minEigenvalue_congr hX
    (isHermitian_conjTranspose_mul_self X),
    (isHermitian_conjTranspose_mul_self X).minEigenvalue_eq_eigenvalues₀_last]
  exact eigenvalues₀_conjTranspose_mul_self_eq_zero_of_le X
    ⟨Fintype.card ιN - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ (by dsimp; omega)

/-- Under `p < N`, the minimum eigenvalue of the preconditioned Hessian `Ŝ = I_N + C` is `1`. -/
theorem minEigenvalue_precondHessian_eq_one {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN]
    [Nonempty ιN] [Fintype ιp] [DecidableEq ιp] (hKey : UnderdeterminedObsAssm ιp ιN)
    {B : Matrix ιN ιN ℝ} (hB : B.PosDef) {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef)
    (Hhat : Matrix ιp ιN ℝ) :
    (precondHessian_posDef hB hR Hhat).isHermitian.minEigenvalue = 1 := by
  have hC := isHermitian_precondUpdate hB hR Hhat
  have hS : precondHessian B Rhat Hhat =
      precondUpdate B Rhat Hhat + (1 : ℝ) • (1 : Matrix ιN ιN ℝ) := by
    rw [precondHessian_def, precondUpdate_def, one_smul, add_comm]
  rw [(precondHessian_posDef hB hR Hhat).isHermitian.minEigenvalue_congr hS (hC.add_smul_one 1),
    hC.minEigenvalue_add_smul_one 1, minEigenvalue_precondUpdate_eq_zero hKey hB hR Hhat, zero_add]

/-- The largest eigenvalue of `Ŝ = I_N + C` equals `1 + λ_max(C)`. -/
theorem maxEigenvalue_precondHessian_eq_one_add {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN]
    [Nonempty ιN] [Fintype ιp] [DecidableEq ιp] {B : Matrix ιN ιN ℝ} (hB : B.PosDef)
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    (precondHessian_posDef hB hR Hhat).isHermitian.maxEigenvalue =
      1 + (isHermitian_precondUpdate hB hR Hhat).maxEigenvalue := by
  have hC := isHermitian_precondUpdate hB hR Hhat
  have hS : precondHessian B Rhat Hhat =
      precondUpdate B Rhat Hhat + (1 : ℝ) • (1 : Matrix ιN ιN ℝ) := by
    rw [precondHessian_def, precondUpdate_def, one_smul, add_comm]
  rw [maxEigenvalue_congr hS (precondHessian_posDef hB hR Hhat).isHermitian (hC.add_smul_one 1),
    hC.maxEigenvalue_add_smul_one 1, add_comm]

/-- Under `p < N`, `κ(Ŝ) = 1 + λ_max(B¹/² Ĥᵀ R̂⁻¹ Ĥ B¹/²)`. -/
theorem condNumber_precondHessian_eq_one_add_sqrt {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN]
    [Nonempty ιN] [Fintype ιp] [DecidableEq ιp] (hKey : UnderdeterminedObsAssm ιp ιN)
    {B : Matrix ιN ιN ℝ} (hB : B.PosDef) {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef)
    (Hhat : Matrix ιp ιN ℝ) :
    condNumber (precondHessian B Rhat Hhat) =
      1 + (isHermitian_precondUpdate hB hR Hhat).maxEigenvalue := by
  rw [condNumber_precondHessian_eq_ratio hB hR Hhat,
    maxEigenvalue_precondHessian_eq_one_add hB hR Hhat,
    minEigenvalue_precondHessian_eq_one hKey hB hR Hhat, div_one]

/-- Under `p < N` (with `Nonempty ιp`), `κ(Ŝ) = 1 + λ_max(R̂⁻¹/² Ĥ B Ĥᵀ R̂⁻¹/²)`. -/
theorem condNumber_precondHessian_eq_one_add_whitenedObsCov {ιN ιp : Type*} [Fintype ιN]
    [DecidableEq ιN] [Fintype ιp] [DecidableEq ιp] [Nonempty ιp]
    (hKey : UnderdeterminedObsAssm ιp ιN) {B : Matrix ιN ιN ℝ} (hB : B.PosDef)
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    condNumber (precondHessian B Rhat Hhat) =
      1 + (whitenedObsCov_posSemidef hB.posSemidef hR Hhat).isHermitian.maxEigenvalue := by
  have : Nonempty ιN := hKey.nonempty_state
  let X := whitenedObsDesign B Rhat Hhat
  have hX_ata : precondUpdate B Rhat Hhat = Xᴴ * X := by
    rw [precondUpdate_def, conjTranspose_eq_transpose_of_trivial]
    exact (whitenedObsDesign_transpose_mul_self hB hR Hhat).symm
  have hX_aat : whitenedObsCov B Rhat Hhat = X * Xᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial]
    exact (whitenedObsDesign_mul_transpose_self hB.posSemidef hR Hhat).symm
  rw [condNumber_precondHessian_eq_one_add_sqrt hKey hB hR Hhat]
  congr 1
  rw [maxEigenvalue_congr hX_ata (isHermitian_precondUpdate hB hR Hhat)
      (isHermitian_conjTranspose_mul_self X),
    maxEigenvalue_congr hX_aat
      (whitenedObsCov_posSemidef hB.posSemidef hR Hhat).isHermitian
      (isHermitian_mul_conjTranspose_self X)]
  exact (maxEigenvalue_mul_conjTranspose_self_eq X).symm

/-- **Lemma 1, equation `\eqref{eq:6:kShinevalsa}`**:
under `p < N`, `κ(Ŝ) = 1 + λ_1(B Ĥᵀ R̂⁻¹ Ĥ)`. -/
theorem condNumber_precondHessian_eq_one_add_B_mul {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN]
    [Nonempty ιN] [Fintype ιp] [DecidableEq ιp] (hKey : UnderdeterminedObsAssm ιp ιN)
    {B : Matrix ιN ιN ℝ} (hB : B.PosDef) {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef)
    (Hhat : Matrix ιp ιN ℝ) :
    condNumber (precondHessian B Rhat Hhat) =
      1 + (isHermitian_sqrt_mul_mul_sqrt B (posSemidef_obsGram hR Hhat).isHermitian).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ := by
  rw [condNumber_precondHessian_eq_one_add_sqrt hKey hB hR Hhat,
    IsHermitian.maxEigenvalue_def]
  congr 1
  have heq : precondUpdate B Rhat Hhat =
      CFC.sqrt B * (Hhatᵀ * Rhat⁻¹ * Hhat) * CFC.sqrt B := by
    rw [precondUpdate_def]
    simp only [Matrix.mul_assoc]
  exact congrFun (eigenvalues₀_congr heq _ _) ⟨0, Fintype.card_pos⟩

/-- **Lemma 1, equation `\eqref{eq:6:kShinevalsb}`**:
under `p < N` (with `Nonempty ιp`), `κ(Ŝ) = 1 + λ_1(R̂⁻¹ Ĥ B Ĥᵀ)`. -/
theorem condNumber_precondHessian_eq_one_add_Rinv_mul {ιN ιp : Type*} [Fintype ιN]
    [DecidableEq ιN] [Fintype ιp] [DecidableEq ιp] [Nonempty ιp]
    (hKey : UnderdeterminedObsAssm ιp ιN) {B : Matrix ιN ιN ℝ} (hB : B.PosDef)
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    condNumber (precondHessian B Rhat Hhat) =
      1 + (isHermitian_sqrt_mul_mul_sqrt Rhat⁻¹
        (posSemidef_priorObsGram hB Hhat).isHermitian).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [condNumber_precondHessian_eq_one_add_whitenedObsCov hKey hB hR Hhat,
    IsHermitian.maxEigenvalue_def]
  congr 1
  have hchar : (Rhat⁻¹ * (Hhat * B * Hhatᵀ)).charpoly = (whitenedObsCov B Rhat Hhat).charpoly := by
    rw [whitenedObsCov_charpoly_eq B hR Hhat]
    simp only [Matrix.mul_assoc]
  have heq := hR.inv.posSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_eq_of_charpoly_eq
    (posSemidef_priorObsGram hB Hhat)
    (whitenedObsCov_posSemidef hB.posSemidef hR Hhat).isHermitian hchar
  exact (congrFun heq ⟨0, Fintype.card_pos⟩).symm

/-- **Full spectrum shift (first `p` eigenvalues, Section 5)**: when `card ιp ≤ card ιN`, for
every `i : Fin (card ιp)`, the `i`-th largest eigenvalue of `Ŝ` equals
`1 + λ_i(R̂⁻¹/² Ĥ B Ĥᵀ R̂⁻¹/²)`. -/
theorem eigenvalues₀_precondHessian_castLE {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN]
    [Fintype ιp] [DecidableEq ιp] (hcard : Fintype.card ιp ≤ Fintype.card ιN)
    {B : Matrix ιN ιN ℝ} (hB : B.PosDef) {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef)
    (Hhat : Matrix ιp ιN ℝ) (i : Fin (Fintype.card ιp)) :
    (precondHessian_posDef hB hR Hhat).isHermitian.eigenvalues₀ (Fin.castLE hcard i) =
      1 + (whitenedObsCov_posSemidef hB.posSemidef hR Hhat).isHermitian.eigenvalues₀ i := by
  let X := whitenedObsDesign B Rhat Hhat
  have hS : precondHessian B Rhat Hhat = Xᴴ * X + (1 : ℝ) • (1 : Matrix ιN ιN ℝ) := by
    rw [precondHessian_def, conjTranspose_eq_transpose_of_trivial,
      whitenedObsDesign_transpose_mul_self hB hR Hhat, one_smul, add_comm]
  have hW : whitenedObsCov B Rhat Hhat = X * Xᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial]
    exact (whitenedObsDesign_mul_transpose_self hB.posSemidef hR Hhat).symm
  have h1 : (precondHessian_posDef hB hR Hhat).isHermitian.eigenvalues₀ (Fin.castLE hcard i) =
      (isHermitian_conjTranspose_mul_self X).eigenvalues₀ (Fin.castLE hcard i) + 1 := by
    rw [congrFun (eigenvalues₀_congr hS _ ((isHermitian_conjTranspose_mul_self X).add_smul_one 1))
        (Fin.castLE hcard i),
      (isHermitian_conjTranspose_mul_self X).eigenvalues₀_add_smul_one 1]
  have h2 : (whitenedObsCov_posSemidef hB.posSemidef hR Hhat).isHermitian.eigenvalues₀ i =
      (isHermitian_mul_conjTranspose_self X).eigenvalues₀ i :=
    congrFun (eigenvalues₀_congr hW _ _) i
  rw [h1, h2, eigenvalues₀_conjTranspose_mul_self_castLE X hcard i, add_comm]

/-- **Full spectrum shift (remaining `N - p` unit eigenvalues, Section 5)**: for every index
`j : Fin (card ιN)` with `card ιp ≤ j.1`, the `j`-th largest eigenvalue of `Ŝ` equals `1`. -/
theorem eigenvalues₀_precondHessian_eq_one_of_le {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN]
    [Fintype ιp] [DecidableEq ιp] {B : Matrix ιN ιN ℝ} (hB : B.PosDef)
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ)
    (j : Fin (Fintype.card ιN)) (hj : Fintype.card ιp ≤ j.1) :
    (precondHessian_posDef hB hR Hhat).isHermitian.eigenvalues₀ j = 1 := by
  let X := whitenedObsDesign B Rhat Hhat
  have hS : precondHessian B Rhat Hhat = Xᴴ * X + (1 : ℝ) • (1 : Matrix ιN ιN ℝ) := by
    rw [precondHessian_def, conjTranspose_eq_transpose_of_trivial,
      whitenedObsDesign_transpose_mul_self hB hR Hhat, one_smul, add_comm]
  rw [congrFun (eigenvalues₀_congr hS _ ((isHermitian_conjTranspose_mul_self X).add_smul_one 1)) j,
    (isHermitian_conjTranspose_mul_self X).eigenvalues₀_add_smul_one 1,
    eigenvalues₀_conjTranspose_mul_self_eq_zero_of_le X j hj, zero_add]

end PrecondHessianSpectrum

/-! ### 6. Haben's Condition-Number Bounds (Theorem 3) -/

section HabenBounds

open scoped Matrix.Norms.Operator

/-- **Theorem 3 (4D-Var general form, , `\eqref{eq:6:habenbound}`,
Haben 2011, Theorem 6.2.1)**: under `p < N` and positive definiteness of `B` and `R̂`, the
spectral 2-norm condition number of the preconditioned 4D-Var Hessian satisfies
`1 + p⁻¹ ∑_{i, j} (R̂⁻¹/² Ĥ B Ĥᵀ R̂⁻¹/²)_{i,j} ≤ κ(Ŝ) ≤ 1 + ‖R̂⁻¹/² Ĥ B Ĥᵀ R̂⁻¹/²‖_∞`. -/
theorem haben_condNumber_bound {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN]
    [Fintype ιp] [DecidableEq ιp] [Nonempty ιp]
    (hKey : UnderdeterminedObsAssm ιp ιN) {B : Matrix ιN ιN ℝ} (hB : B.PosDef)
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    1 + (Fintype.card ιp : ℝ)⁻¹ * ∑ i : ιp, ∑ j : ιp, whitenedObsCov B Rhat Hhat i j ≤
        condNumber (precondHessian B Rhat Hhat) ∧
      condNumber (precondHessian B Rhat Hhat) ≤
        1 + ‖whitenedObsCov B Rhat Hhat‖ := by
  rw [condNumber_precondHessian_eq_one_add_whitenedObsCov hKey hB hR Hhat]
  have hW := whitenedObsCov_posSemidef hB.posSemidef hR Hhat
  exact ⟨add_le_add_right hW.sum_div_card_le_maxEigenvalue 1,
    add_le_add_right hW.maxEigenvalue_le_linfty_opNorm 1⟩

/-- **Theorem 3 (3D-Var form, , `\eqref{eq:6:habenbound}`,
Haben 2011, Theorem 6.2.1)**: for `0 < p < N`, `B ∈ ℝ^{N × N}` positive definite,
`R ∈ ℝ^{p × p}` positive definite, and `H ∈ ℝ^{p × N}`, the condition number satisfies
`1 + p⁻¹ ∑_{i, j} (R⁻¹/² H B Hᵀ R⁻¹/²)_{i,j} ≤ κ(I_N + B¹/² Hᵀ R⁻¹ H B¹/²) ≤`
`1 + ‖R⁻¹/² H B Hᵀ R⁻¹/²‖_∞`. -/
theorem haben_condNumber_bound_threeDVar {N p : ℕ} (hp : 0 < p) (hKey : p < N)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.PosDef)
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.PosDef) (H : Matrix (Fin p) (Fin N) ℝ) :
    1 + (p : ℝ)⁻¹ * ∑ i : Fin p, ∑ j : Fin p,
          whitenedObsCov B R H i j ≤
        condNumber (precondHessian B R H) ∧
      condNumber (precondHessian B R H) ≤
        1 + ‖whitenedObsCov B R H‖ := by
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  have hKey' : UnderdeterminedObsAssm (Fin p) (Fin N) := by
    simpa only [underdeterminedObsAssm_iff, Fintype.card_fin] using hKey
  simpa only [Fintype.card_fin] using haben_condNumber_bound hKey' hB hR H

end HabenBounds

end Papers.arxiv_2010_08416
