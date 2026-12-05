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
public import PaperLib.Combinatorics.HadamardMatrix.BackCirculant
public import PaperLib.LinearAlgebra.Matrix.CirculantDFT
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# General and Circulant Bounds on the Preconditioned Hessian Condition Number

This module formalizes Section 3 of Tabeart et al., "New bounds on
the condition number of the Hessian of the preconditioned variational data assimilation problem"
(`arXiv:2010.08416`):

- Key assumption `p < N` (`KeyAssumption`) and exact rank-`p` condition-number formulas
  `κ(Ŝ) = 1 + λ_1(B Ĥᵀ R̂⁻¹ Ĥ) = 1 + λ_1(R̂⁻¹ Ĥ B Ĥᵀ) = 1 + λ_max(R̂⁻¹/² Ĥ B Ĥᵀ R̂⁻¹/²)`
  (`condNumber_precondHessian_eq_one_add_prod_eigenvalues₀`,
  `condNumber_precondHessian_eq_one_add_maxEigenvalue_whitened`).
- Theorem 4 (`general_condNumber_bounds` and 3D-Var specialization
  `general_condNumber_bounds_threeDVar`): general two-sided bounds on `κ(Ŝ)` in terms of the
  extremal eigenvalues of `B`, `R̂`, `Ĥᵀ R̂⁻¹ Ĥ`, and `Ĥ B Ĥᵀ`.
- Corollary 1 (`factorised_condNumber_bounds` and 3D-Var specialization
  `factorised_condNumber_bounds_threeDVar`): factorised two-sided bounds separating `B`, `R̂`,
  and `Ĥ Ĥᵀ`.
- Definition 2 (`IsCirculantMatrix`, `circulantOfFirstRow`) and Theorem 5
  (`circulantEigenvalue`, `circulantEigenvector`, `circulantOfFirstRow_mulVec_eigenvector`,
  `circulant_spectral_decomposition`): discrete Fourier eigenvalues, eigenvectors, and unitary
  spectral decomposition of circulant matrices.
- Corollary 2 (`circulant_haben_bounds_eq_and_exact`,
  `circulant_haben_bounds_eq_and_exact_of_nonneg`): collapse of Haben's upper and lower bounds to
  the exact value of `κ(Ŝ)` when `Ĥ B Ĥᵀ` and `R̂` are circulant and
  `R̂⁻¹/² Ĥ B Ĥᵀ R̂⁻¹/²` has positive (or nonnegative) entries.
- Modular shift-equivariance preservation (`isRowCirculant_mul_mul_transpose_of_shift_equiv`):
  when `B` is circulant and `H` is equivariant under regular grid shifts `s` with `N = s * p`,
  `H B Hᵀ` is circulant.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Tabeart20PreconditioningResubCleanCopy.tex` (`arXiv:2010.08416`):
  - Assumption 1: `KeyAssumption`.
  - Lemma 1 (, `\eqref{eq:6:kShinevalsa}`, `\eqref{eq:6:kShinevalsb}`):
    `condNumber_precondHessian_eq_one_add_prod_eigenvalues₀`,
    `condNumber_precondHessian_eq_one_add_maxEigenvalue_whitened`.
  - Theorem 4 (, `\eqref{eq:6:BnormHRH}`): `general_condNumber_bounds`,
    `general_condNumber_bounds_threeDVar`.
  - Corollary 1 (, `\eqref{eq:6:factoredprecond}`):
    `factorised_condNumber_bounds`, `factorised_condNumber_bounds_threeDVar`.
  - Definition 2: `IsCirculantMatrix`, `circulantOfFirstRow`.
  - Theorem 5 (, `\eqref{eq:6:CirculantEvals}`,
    `\eqref{eq:6:CirculantEvecs}`): `circulantEigenvalue`, `circulantEigenvector`,
    `circulantOfFirstRow_mulVec_eigenvector`, `circulant_spectral_decomposition`.
  - Corollary 2 & regularly spaced observation remark:
    `circulant_haben_bounds_eq_and_exact`, `circulant_haben_bounds_eq_and_exact_of_nonneg`,
    `isRowCirculant_mul_mul_transpose_of_shift_equiv`.

## Formalization Notes

None (in the proof of Theorem 4 , the text writes `d = N` instead of
`d = p` when applying Theorem 2  to `\eqref{eq:6:kShinevalsb}`, and
swaps the factor order between the two lower-bound terms; the stated inequality
`\eqref{eq:6:BnormHRH}` itself is exact and proved in full).
-/

public section

namespace Papers.arxiv_2010_08416

open Matrix
open scoped MatrixOrder

/-! ### 1. Key Assumption and Exact Rank-`p` Condition Number Reduction (Lemma 1) -/

section RankReduction

/-- Key dimension assumption: the total number of observations across the
assimilation window is strictly smaller than the state dimension (`p < N`). -/
@[expose] def KeyAssumption (ιp ιN : Type*) [Fintype ιp] [Fintype ιN] : Prop :=
  Fintype.card ιp < Fintype.card ιN

@[simp]
theorem keyAssumption_iff (ιp ιN : Type*) [Fintype ιp] [Fintype ιN] :
    KeyAssumption ιp ιN ↔ Fintype.card ιp < Fintype.card ιN :=
  Iff.rfl

private lemma inv_cfc_sqrt_mul_self_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
  calc (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹
      = (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ᵀ := by rw [hA.inv_cfc_sqrt_transpose]
    _ = A⁻¹ := hA.inv_cfc_sqrt_mul_transpose

private noncomputable def whitenedFactor {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN]
    [Fintype ιp] [DecidableEq ιp] (B : Matrix ιN ιN ℝ) (Rhat : Matrix ιp ιp ℝ)
    (Hhat : Matrix ιp ιN ℝ) : Matrix ιp ιN ℝ :=
  (CFC.sqrt Rhat)⁻¹ * Hhat * CFC.sqrt B

private lemma whitenedFactor_transpose_mul_self {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN]
    [Fintype ιp] [DecidableEq ιp] {B : Matrix ιN ιN ℝ} (hB : B.PosDef)
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    (whitenedFactor B Rhat Hhat)ᵀ * whitenedFactor B Rhat Hhat =
      CFC.sqrt B * Hhatᵀ * Rhat⁻¹ * Hhat * CFC.sqrt B := by
  have hBsym : (CFC.sqrt B)ᵀ = CFC.sqrt B := hB.posDef_cfc_sqrt.isHermitian.isSymm.eq
  have hRsym : (CFC.sqrt Rhat)⁻¹ᵀ = (CFC.sqrt Rhat)⁻¹ := hR.inv_cfc_sqrt_transpose
  have hRinv : (CFC.sqrt Rhat)⁻¹ * (CFC.sqrt Rhat)⁻¹ = Rhat⁻¹ :=
    inv_cfc_sqrt_mul_self_of_posDef hR
  simp only [whitenedFactor, Matrix.transpose_mul, hBsym, hRsym, Matrix.mul_assoc]
  congr 2
  rw [← Matrix.mul_assoc (CFC.sqrt Rhat)⁻¹ (CFC.sqrt Rhat)⁻¹, hRinv]

private lemma whitenedFactor_mul_transpose_self {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN]
    [Fintype ιp] [DecidableEq ιp] {B : Matrix ιN ιN ℝ} (hB : B.PosDef)
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    whitenedFactor B Rhat Hhat * (whitenedFactor B Rhat Hhat)ᵀ =
      (CFC.sqrt Rhat)⁻¹ * Hhat * B * Hhatᵀ * (CFC.sqrt Rhat)⁻¹ := by
  have hBsym : (CFC.sqrt B)ᵀ = CFC.sqrt B := hB.posDef_cfc_sqrt.isHermitian.isSymm.eq
  have hRsym : (CFC.sqrt Rhat)⁻¹ᵀ = (CFC.sqrt Rhat)⁻¹ := hR.inv_cfc_sqrt_transpose
  have hBsq : CFC.sqrt B * CFC.sqrt B = B := by
    calc CFC.sqrt B * CFC.sqrt B = CFC.sqrt B * (CFC.sqrt B)ᵀ := by rw [hBsym]
      _ = B := hB.posSemidef.sqrt_mul_transpose_sqrt
  simp only [whitenedFactor, Matrix.transpose_mul, hBsym, hRsym, Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc (CFC.sqrt B) (CFC.sqrt B), hBsq]

private lemma precondHessian_eq_one_add_whitenedFactor {ιN ιp : Type*} [Fintype ιN]
    [DecidableEq ιN] [Fintype ιp] [DecidableEq ιp] {B : Matrix ιN ιN ℝ} (hB : B.PosDef)
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    precondHessian B Rhat Hhat =
      1 + (whitenedFactor B Rhat Hhat)ᵀ * whitenedFactor B Rhat Hhat := by
  rw [precondHessian_def, whitenedFactor_transpose_mul_self hB hR Hhat]

/-- Positive semidefiniteness of `Ĥᵀ R̂⁻¹ Ĥ` for positive definite `R̂`. -/
theorem hrh_posSemidef {ιN ιp : Type*} [Finite ιN] [Fintype ιp] [DecidableEq ιp]
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    (Hhatᵀ * Rhat⁻¹ * Hhat).PosSemidef := by
  have _ := Fintype.ofFinite ιN
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hR.inv.posSemidef.conjTranspose_mul_mul_same Hhat

/-- Positive semidefiniteness of `Ĥ B Ĥᵀ` for positive definite `B`. -/
theorem hbh_posSemidef {ιN ιp : Type*} [Fintype ιN] [Finite ιp]
    {B : Matrix ιN ιN ℝ} (hB : B.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    (Hhat * B * Hhatᵀ).PosSemidef := by
  classical
  have _ := Fintype.ofFinite ιp
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hB.posSemidef.mul_mul_conjTranspose_same Hhat

/-- Positive semidefiniteness of the whitened Gram matrix `R̂⁻¹/² Ĥ B Ĥᵀ R̂⁻¹/²`. -/
theorem whitened_posSemidef {ιN ιp : Type*} [Fintype ιN] [Fintype ιp] [DecidableEq ιp]
    {B : Matrix ιN ιN ℝ} (hB : B.PosDef) {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef)
    (Hhat : Matrix ιp ιN ℝ) :
    ((CFC.sqrt Rhat)⁻¹ * Hhat * B * Hhatᵀ * (CFC.sqrt Rhat)⁻¹).PosSemidef := by
  classical
  rw [← whitenedFactor_mul_transpose_self hB hR Hhat]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_self_mul_conjTranspose (whitenedFactor B Rhat Hhat)

private lemma maxEigenvalue_congr {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {A B : Matrix m m ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

/-- **Lemma 1 (whitened form, )**: under `p < N`, the condition number
of the preconditioned Hessian equals `1 + λ_max(R̂⁻¹/² Ĥ B Ĥᵀ R̂⁻¹/²)`. -/
theorem condNumber_precondHessian_eq_one_add_maxEigenvalue_whitened {ιN ιp : Type*}
    [Fintype ιN] [DecidableEq ιN] [Fintype ιp] [DecidableEq ιp] [Nonempty ιp]
    (hKey : Fintype.card ιp < Fintype.card ιN) {B : Matrix ιN ιN ℝ} (hB : B.PosDef)
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    condNumber (precondHessian B Rhat Hhat) =
      1 + (whitened_posSemidef hB hR Hhat).isHermitian.maxEigenvalue := by
  have hNpos : 0 < Fintype.card ιN := Nat.zero_lt_of_lt hKey
  let _ : Nonempty ιN := Fintype.card_pos_iff.mp hNpos
  let A := whitenedFactor B Rhat Hhat
  have hAta : (Aᴴ * A).IsHermitian := isHermitian_conjTranspose_mul_self A
  have hAat : (A * Aᴴ).IsHermitian := isHermitian_mul_conjTranspose_self A
  have hmin0 : hAta.minEigenvalue = 0 := by
    rw [hAta.minEigenvalue_eq_eigenvalues₀_last]
    exact eigenvalues₀_conjTranspose_mul_self_eq_zero_of_le A
      ⟨Fintype.card ιN - 1, Nat.sub_lt hNpos Nat.one_pos⟩ (by dsimp; omega)
  have hS_eq : precondHessian B Rhat Hhat = Aᴴ * A + (1 : ℝ) • 1 := by
    rw [precondHessian_eq_one_add_whitenedFactor hB hR Hhat,
      conjTranspose_eq_transpose_of_trivial, one_smul, add_comm]
  have hS_herm : (precondHessian B Rhat Hhat).IsHermitian :=
    (precondHessian_posDef hB hR Hhat).isHermitian
  have hS_min : hS_herm.minEigenvalue = 1 := by
    rw [hS_herm.minEigenvalue_congr hS_eq (hAta.add_smul_one (1 : ℝ)),
      hAta.minEigenvalue_add_smul_one (1 : ℝ), hmin0, zero_add]
  have hS_max : hS_herm.maxEigenvalue = 1 + hAat.maxEigenvalue := by
    rw [maxEigenvalue_congr hS_eq hS_herm (hAta.add_smul_one (1 : ℝ)),
      hAta.maxEigenvalue_add_smul_one (1 : ℝ), ← maxEigenvalue_mul_conjTranspose_self_eq A,
      add_comm]
  have hW_eq : A * Aᴴ = (CFC.sqrt Rhat)⁻¹ * Hhat * B * Hhatᵀ * (CFC.sqrt Rhat)⁻¹ := by
    rw [conjTranspose_eq_transpose_of_trivial, whitenedFactor_mul_transpose_self hB hR Hhat]
  rw [condNumber_precondHessian_eq_ratio hB hR Hhat,
    maxEigenvalue_congr rfl (precondHessian_posDef hB hR Hhat).isHermitian hS_herm,
    hS_herm.minEigenvalue_congr rfl hS_herm, hS_max, hS_min, div_one,
    maxEigenvalue_congr hW_eq hAat (whitened_posSemidef hB hR Hhat).isHermitian]

/-- **Lemma 1 (, `\eqref{eq:6:kShinevalsa}`,
`\eqref{eq:6:kShinevalsb}`)**: under `p < N`, the condition number of
`Ŝ = I + B¹/² Ĥᵀ R̂⁻¹ Ĥ B¹/²` satisfies
`κ(Ŝ) = 1 + λ_1(B Ĥᵀ R̂⁻¹ Ĥ) = 1 + λ_1(R̂⁻¹ Ĥ B Ĥᵀ)`. -/
theorem condNumber_precondHessian_eq_one_add_prod_eigenvalues₀ {ιN ιp : Type*}
    [Fintype ιN] [DecidableEq ιN] [Fintype ιp] [DecidableEq ιp] [Nonempty ιp]
    (hKey : Fintype.card ιp < Fintype.card ιN) {B : Matrix ιN ιN ℝ} (hB : B.PosDef)
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    condNumber (precondHessian B Rhat Hhat) =
        1 + (isHermitian_sqrt_mul_mul_sqrt B (hrh_posSemidef hR Hhat).isHermitian).eigenvalues₀
          ⟨0, Nat.zero_lt_of_lt hKey⟩ ∧
      condNumber (precondHessian B Rhat Hhat) =
        1 + (isHermitian_sqrt_mul_mul_sqrt Rhat⁻¹
          (hbh_posSemidef hB Hhat).isHermitian).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  let _ : Nonempty ιN := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hKey)
  let A := whitenedFactor B Rhat Hhat
  let HRH := Hhatᵀ * Rhat⁻¹ * Hhat
  let HBH := Hhat * B * Hhatᵀ
  let W := (CFC.sqrt Rhat)⁻¹ * Hhat * B * Hhatᵀ * (CFC.sqrt Rhat)⁻¹
  have hBsym : (CFC.sqrt B)ᵀ = CFC.sqrt B := hB.posDef_cfc_sqrt.isHermitian.isSymm.eq
  have hBsq : CFC.sqrt B * CFC.sqrt B = B := by
    calc CFC.sqrt B * CFC.sqrt B = CFC.sqrt B * (CFC.sqrt B)ᵀ := by rw [hBsym]
      _ = B := hB.posSemidef.sqrt_mul_transpose_sqrt
  have hRinv : (CFC.sqrt Rhat)⁻¹ * (CFC.sqrt Rhat)⁻¹ = Rhat⁻¹ :=
    inv_cfc_sqrt_mul_self_of_posDef hR
  have hchar1 : (B * HRH).charpoly = (Aᴴ * A).charpoly := by
    have h1 : B * HRH = CFC.sqrt B * (CFC.sqrt B * HRH) := by
      simp only [HRH, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (CFC.sqrt B) (CFC.sqrt B), hBsq]
    have h2 : Aᴴ * A = (CFC.sqrt B * HRH) * CFC.sqrt B := by
      rw [conjTranspose_eq_transpose_of_trivial, whitenedFactor_transpose_mul_self hB hR Hhat]
      simp only [HRH, Matrix.mul_assoc]
    rw [h1, h2]
    exact Matrix.charpoly_mul_comm (CFC.sqrt B) (CFC.sqrt B * HRH)
  have heig1 :
      (isHermitian_sqrt_mul_mul_sqrt B (hrh_posSemidef hR Hhat).isHermitian).eigenvalues₀ =
        (isHermitian_conjTranspose_mul_self A).eigenvalues₀ :=
    hB.posSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_eq_of_charpoly_eq (hrh_posSemidef hR Hhat)
      (isHermitian_conjTranspose_mul_self A) hchar1
  have hchar2 : (Rhat⁻¹ * HBH).charpoly = W.charpoly := by
    have h1 : Rhat⁻¹ * HBH = (CFC.sqrt Rhat)⁻¹ * ((CFC.sqrt Rhat)⁻¹ * HBH) := by
      simp only [HBH, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (CFC.sqrt Rhat)⁻¹ (CFC.sqrt Rhat)⁻¹, hRinv]
    have h2 : W = ((CFC.sqrt Rhat)⁻¹ * HBH) * (CFC.sqrt Rhat)⁻¹ := by
      simp only [W, HBH, Matrix.mul_assoc]
    rw [h1, h2]
    exact Matrix.charpoly_mul_comm (CFC.sqrt Rhat)⁻¹ ((CFC.sqrt Rhat)⁻¹ * HBH)
  have heig2 :
      (isHermitian_sqrt_mul_mul_sqrt Rhat⁻¹ (hbh_posSemidef hB Hhat).isHermitian).eigenvalues₀ =
        (whitened_posSemidef hB hR Hhat).isHermitian.eigenvalues₀ :=
    hR.inv.posSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_eq_of_charpoly_eq (hbh_posSemidef hB Hhat)
      (whitened_posSemidef hB hR Hhat).isHermitian hchar2
  have hmain := condNumber_precondHessian_eq_one_add_maxEigenvalue_whitened hKey hB hR Hhat
  refine ⟨?_, ?_⟩
  · rw [hmain, maxEigenvalue_congr
      (by rw [conjTranspose_eq_transpose_of_trivial, whitenedFactor_mul_transpose_self hB hR Hhat])
      (whitened_posSemidef hB hR Hhat).isHermitian (isHermitian_mul_conjTranspose_self A),
      maxEigenvalue_mul_conjTranspose_self_eq A, IsHermitian.maxEigenvalue_def, heig1]
  · rw [hmain, IsHermitian.maxEigenvalue_def, heig2]

end RankReduction

/-! ### 2. General Bounds on the Condition Number (Theorem 4) -/

section GeneralBounds

private lemma maxEigenvalue_inv_le_sq_inv_cfc_sqrt {ιp : Type*} [Fintype ιp] [DecidableEq ιp]
    [Nonempty ιp] {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) :
    hR.inv.isHermitian.maxEigenvalue ≤ hR.posDef_cfc_sqrt.inv.isHermitian.maxEigenvalue ^ 2 := by
  let S := (CFC.sqrt Rhat)⁻¹
  have hS : S.PosDef := hR.posDef_cfc_sqrt.inv
  have hS_sym : Sᵀ = S := hR.inv_cfc_sqrt_transpose
  have hS_sq : S * S = Rhat⁻¹ := inv_cfc_sqrt_mul_self_of_posDef hR
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ιp))
  let i₀ := e ⟨0, Fintype.card_pos⟩
  let u_lp := hR.inv.isHermitian.eigenvectorBasis i₀
  let u : ιp → ℝ := u_lp.ofLp
  have hu_norm : ‖u_lp‖ = 1 :=
    hR.inv.isHermitian.eigenvectorBasis.norm_eq_one i₀
  have hu_dot : u ⬝ᵥ u = 1 := by
    have hsq : ‖u_lp‖ ^ 2 = u ⬝ᵥ u := by
      rw [EuclideanSpace.norm_sq_eq]; simp [u, dotProduct, Real.norm_eq_abs, sq]
    simpa only [hu_norm, one_pow] using hsq.symm
  have hu_eig : Rhat⁻¹ *ᵥ u = hR.inv.isHermitian.maxEigenvalue • u := by
    have hv := hR.inv.isHermitian.mulVec_eigenvectorBasis i₀
    have hev : hR.inv.isHermitian.eigenvalues i₀ = hR.inv.isHermitian.maxEigenvalue := by
      rw [hR.inv.isHermitian.eigenvalues_apply_equivOfCardEq, IsHermitian.maxEigenvalue_def]
    simpa only [u, u_lp, hev] using hv
  have hSu_norm : ‖(WithLp.toLp 2 (S *ᵥ u) : EuclideanSpace ℝ ιp)‖ ≤
      hS.isHermitian.maxEigenvalue := by
    have hop := (toEuclideanCLM (𝕜 := ℝ) S).le_opNorm u_lp
    rw [l2_opNorm_toEuclideanCLM, hS.posSemidef.l2_opNorm_eq_maxEigenvalue, hu_norm, mul_one]
      at hop
    exact hop
  have hquad : hR.inv.isHermitian.maxEigenvalue = (S *ᵥ u) ⬝ᵥ (S *ᵥ u) := by
    calc hR.inv.isHermitian.maxEigenvalue
        = u ⬝ᵥ (hR.inv.isHermitian.maxEigenvalue • u) := by
          rw [dotProduct_smul, hu_dot, smul_eq_mul, mul_one]
      _ = u ⬝ᵥ (Rhat⁻¹ *ᵥ u) := by rw [← hu_eig]
      _ = u ⬝ᵥ ((Sᵀ * S) *ᵥ u) := by rw [hS_sym, hS_sq]
      _ = (u ᵥ* Sᵀ) ⬝ᵥ (S *ᵥ u) := by rw [← mulVec_mulVec, dotProduct_mulVec]
      _ = (Sᵀᵀ *ᵥ u) ⬝ᵥ (S *ᵥ u) := congrArg (· ⬝ᵥ (S *ᵥ u)) (mulVec_transpose Sᵀ u).symm
      _ = (S *ᵥ u) ⬝ᵥ (S *ᵥ u) := by rw [transpose_transpose]
  have hSu_dot : (S *ᵥ u) ⬝ᵥ (S *ᵥ u) ≤ hS.isHermitian.maxEigenvalue ^ 2 := by
    have hsq : ‖(WithLp.toLp 2 (S *ᵥ u) : EuclideanSpace ℝ ιp)‖ ^ 2 = (S *ᵥ u) ⬝ᵥ (S *ᵥ u) := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    rw [← hsq]
    have hSmax_nn : 0 ≤ hS.isHermitian.maxEigenvalue :=
      hS.minEigenvalue_pos.le.trans hS.isHermitian.minEigenvalue_le_maxEigenvalue
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hSmax_nn]
      exact hSu_norm)
  linarith

private lemma minEigenvalue_div_minEigenvalue_le_sqrt_mul_zero {ιp : Type*} [Fintype ιp]
    [DecidableEq ιp] [Nonempty ιp] {Rhat P : Matrix ιp ιp ℝ} (hR : Rhat.PosDef)
    (hP : P.PosSemidef) :
    hP.isHermitian.minEigenvalue / hR.isHermitian.minEigenvalue ≤
      (isHermitian_sqrt_mul_mul_sqrt Rhat⁻¹ hP.isHermitian).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ := by
  let S := (CFC.sqrt Rhat)⁻¹
  have hS : S.PosDef := hR.posDef_cfc_sqrt.inv
  have hS_sym : Sᵀ = S := hR.inv_cfc_sqrt_transpose
  have hRinv : S * S = Rhat⁻¹ := inv_cfc_sqrt_mul_self_of_posDef hR
  let W := S * P * S
  have hW : W.IsHermitian := by
    have h := hP.mul_mul_conjTranspose_same S
    rw [conjTranspose_eq_transpose_of_trivial, hS_sym] at h
    exact h.isHermitian
  have hchar : (Rhat⁻¹ * P).charpoly = W.charpoly := by
    have h1 : Rhat⁻¹ * P = S * (S * P) := by rw [← Matrix.mul_assoc, hRinv]
    have h2 : W = (S * P) * S := rfl
    rw [h1, h2]
    exact Matrix.charpoly_mul_comm S (S * P)
  have heig :
      (isHermitian_sqrt_mul_mul_sqrt Rhat⁻¹ hP.isHermitian).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        hW.maxEigenvalue := by
    rw [IsHermitian.maxEigenvalue_def]
    exact congrFun
      (hR.inv.posSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_eq_of_charpoly_eq hP hW hchar) _
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ιp))
  let i₀ := e ⟨0, Fintype.card_pos⟩
  let v_lp := hS.isHermitian.eigenvectorBasis i₀
  let v : ιp → ℝ := v_lp.ofLp
  have hv_norm : ‖v_lp‖ = 1 :=
    hS.isHermitian.eigenvectorBasis.norm_eq_one i₀
  have hv_dot : v ⬝ᵥ v = 1 := by
    have hsq : ‖v_lp‖ ^ 2 = v ⬝ᵥ v := by
      rw [EuclideanSpace.norm_sq_eq]; simp [v, dotProduct, Real.norm_eq_abs, sq]
    simpa only [hv_norm, one_pow] using hsq.symm
  have hv_eig : S *ᵥ v = hS.isHermitian.maxEigenvalue • v := by
    have hv := hS.isHermitian.mulVec_eigenvectorBasis i₀
    have hev : hS.isHermitian.eigenvalues i₀ = hS.isHermitian.maxEigenvalue := by
      rw [hS.isHermitian.eigenvalues_apply_equivOfCardEq, IsHermitian.maxEigenvalue_def]
    simpa only [v, v_lp, hev] using hv
  have hSv_dot : (S *ᵥ v) ⬝ᵥ (S *ᵥ v) = hS.isHermitian.maxEigenvalue ^ 2 := by
    rw [hv_eig, smul_dotProduct, dotProduct_smul, hv_dot, smul_eq_mul, smul_eq_mul, mul_one, sq]
  have hlow : hP.isHermitian.minEigenvalue * hR.inv.isHermitian.maxEigenvalue ≤
      (S *ᵥ v) ⬝ᵥ (P *ᵥ (S *ᵥ v)) := by
    have h1 := hP.isHermitian.minEigenvalue_mul_dotProduct_le (S *ᵥ v)
    rw [hSv_dot] at h1
    have h2 : hP.isHermitian.minEigenvalue * hR.inv.isHermitian.maxEigenvalue ≤
        hP.isHermitian.minEigenvalue * hS.isHermitian.maxEigenvalue ^ 2 :=
      mul_le_mul_of_nonneg_left (maxEigenvalue_inv_le_sq_inv_cfc_sqrt hR)
        (hP.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hP)
    exact h2.trans h1
  have hquad : (S *ᵥ v) ⬝ᵥ (P *ᵥ (S *ᵥ v)) = v ⬝ᵥ (W *ᵥ v) := by
    calc (S *ᵥ v) ⬝ᵥ (P *ᵥ (S *ᵥ v))
        = (Sᵀᵀ *ᵥ v) ⬝ᵥ (P *ᵥ (S *ᵥ v)) := by rw [transpose_transpose]
      _ = (v ᵥ* Sᵀ) ⬝ᵥ (P *ᵥ (S *ᵥ v)) := congrArg (· ⬝ᵥ (P *ᵥ (S *ᵥ v))) (mulVec_transpose Sᵀ v)
      _ = v ⬝ᵥ (Sᵀ *ᵥ (P *ᵥ (S *ᵥ v))) := (dotProduct_mulVec v Sᵀ _).symm
      _ = v ⬝ᵥ (W *ᵥ v) := by simp only [W, hS_sym, mulVec_mulVec, Matrix.mul_assoc]
  have hup : v ⬝ᵥ (W *ᵥ v) ≤ hW.maxEigenvalue := by
    simpa only [hv_dot, mul_one] using hW.dotProduct_le_maxEigenvalue_mul v
  rw [heig, div_eq_mul_inv, ← hR.maxEigenvalue_inv]
  linarith

/-- **Theorem 4 (, `\eqref{eq:6:BnormHRH}`)**: general two-sided bounds on
the condition number of the preconditioned 4D-Var Hessian `Ŝ = I + B¹/² Ĥᵀ R̂⁻¹ Ĥ B¹/²` under
the key dimension assumption `p < N`. -/
theorem general_condNumber_bounds {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN] [Nonempty ιN]
    [Fintype ιp] [DecidableEq ιp] [Nonempty ιp]
    (hKey : Fintype.card ιp < Fintype.card ιN) {B : Matrix ιN ιN ℝ} (hB : B.PosDef)
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    let hHRH := hrh_posSemidef hR Hhat
    let hHBH := hbh_posSemidef hB Hhat
    1 + max (hHRH.isHermitian.maxEigenvalue * hB.isHermitian.minEigenvalue)
          (max (hHBH.isHermitian.maxEigenvalue / hR.isHermitian.maxEigenvalue)
            (hHBH.isHermitian.minEigenvalue / hR.isHermitian.minEigenvalue)) ≤
      condNumber (precondHessian B Rhat Hhat) ∧
    condNumber (precondHessian B Rhat Hhat) ≤
      1 + min (hB.isHermitian.maxEigenvalue * hHRH.isHermitian.maxEigenvalue)
            (hHBH.isHermitian.maxEigenvalue / hR.isHermitian.minEigenvalue) := by
  let hHRH := hrh_posSemidef hR Hhat
  let hHBH := hbh_posSemidef hB Hhat
  obtain ⟨hk1, hk2⟩ := condNumber_precondHessian_eq_one_add_prod_eigenvalues₀ hKey hB hR Hhat
  refine ⟨?_, ?_⟩
  · have hlo : max (hHRH.isHermitian.maxEigenvalue * hB.isHermitian.minEigenvalue)
        (max (hHBH.isHermitian.maxEigenvalue / hR.isHermitian.maxEigenvalue)
          (hHBH.isHermitian.minEigenvalue / hR.isHermitian.minEigenvalue)) ≤
        (isHermitian_sqrt_mul_mul_sqrt B hHRH.isHermitian).eigenvalues₀
          ⟨0, Nat.zero_lt_of_lt hKey⟩ := by
      refine max_le ?_ (max_le ?_ ?_)
      · have h1 := hHRH.mul_le_eigenvalues₀_sqrt_mul_mul_sqrt hB.posSemidef
          ⟨0, Nat.zero_lt_of_lt hKey⟩
        rw [hHRH.eigenvalues₀_sqrt_mul_mul_sqrt_symm hB.posSemidef,
          ← IsHermitian.maxEigenvalue_def, ← IsHermitian.minEigenvalue_eq_eigenvalues₀_last] at h1
        exact h1
      · have h2 := hHBH.mul_le_eigenvalues₀_sqrt_mul_mul_sqrt hR.inv.posSemidef
          ⟨0, Fintype.card_pos⟩
        rw [hHBH.eigenvalues₀_sqrt_mul_mul_sqrt_symm hR.inv.posSemidef,
          ← IsHermitian.maxEigenvalue_def, ← IsHermitian.minEigenvalue_eq_eigenvalues₀_last,
          hR.minEigenvalue_inv, ← div_eq_mul_inv] at h2
        linarith
      · have h3 := minEigenvalue_div_minEigenvalue_le_sqrt_mul_zero hR hHBH
        linarith
    linarith
  · have hhi :
        (isHermitian_sqrt_mul_mul_sqrt B hHRH.isHermitian).eigenvalues₀
            ⟨0, Nat.zero_lt_of_lt hKey⟩ ≤
          min (hB.isHermitian.maxEigenvalue * hHRH.isHermitian.maxEigenvalue)
            (hHBH.isHermitian.maxEigenvalue / hR.isHermitian.minEigenvalue) := by
      refine le_min ?_ ?_
      · have h1 := hB.posSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_le_mul hHRH
          ⟨0, Nat.zero_lt_of_lt hKey⟩
        rw [← hB.isHermitian.maxEigenvalue_def, ← hHRH.isHermitian.maxEigenvalue_def] at h1
        exact h1
      · have h2 := hR.inv.posSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_le_mul hHBH
          ⟨0, Fintype.card_pos⟩
        rw [← hR.inv.isHermitian.maxEigenvalue_def, ← hHBH.isHermitian.maxEigenvalue_def,
          hR.maxEigenvalue_inv, inv_mul_eq_div] at h2
        linarith
    linarith

/-- **3D-Var specialization of Theorem 4**: when `n = 0`, the 4D-Var
preconditioned Hessian reduces to `I + B¹/² H₀ᵀ R₀⁻¹ H₀ B¹/²` (`precondHessian_threeDVar`) and
satisfies the two-sided general bounds for `0 < p₀ < N`. -/
theorem general_condNumber_bounds_threeDVar {N p₀ : ℕ} [NeZero N] [NeZero p₀] (hKey : p₀ < N)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.PosDef)
    {R₀ : Matrix (Fin p₀) (Fin p₀) ℝ} (hR₀ : R₀.PosDef)
    (H₀ : Matrix (Fin p₀) (Fin N) ℝ) (M : Fin 0 → Matrix (Fin N) (Fin N) ℝ) :
    let hHRH := hrh_posSemidef hR₀ H₀
    let hHBH := hbh_posSemidef hB H₀
    1 + max (hHRH.isHermitian.maxEigenvalue * hB.isHermitian.minEigenvalue)
          (max (hHBH.isHermitian.maxEigenvalue / hR₀.isHermitian.maxEigenvalue)
            (hHBH.isHermitian.minEigenvalue / hR₀.isHermitian.minEigenvalue)) ≤
      condNumber (precondHessian B (genObsCov (fun _ : Fin 1 ↦ R₀))
        (genObsOp (fun _ : Fin 1 ↦ H₀) M)) ∧
    condNumber (precondHessian B (genObsCov (fun _ : Fin 1 ↦ R₀))
        (genObsOp (fun _ : Fin 1 ↦ H₀) M)) ≤
      1 + min (hB.isHermitian.maxEigenvalue * hHRH.isHermitian.maxEigenvalue)
            (hHBH.isHermitian.maxEigenvalue / hR₀.isHermitian.minEigenvalue) := by
  rw [precondHessian_threeDVar B hR₀ H₀ M]
  exact general_condNumber_bounds (by simpa only [Fintype.card_fin] using hKey) hB hR₀ H₀

end GeneralBounds

/-! ### 3. Factorised Bounds Separating `B`, `R̂`, and `Ĥ Ĥᵀ` (Corollary 1) -/

section FactorisedBounds

/-- Positive semidefiniteness of `Ĥ Ĥᵀ`. -/
theorem hht_posSemidef {ιN ιp : Type*} [Fintype ιN] [Finite ιp] (Hhat : Matrix ιp ιN ℝ) :
    (Hhat * Hhatᵀ).PosSemidef := by
  classical
  have _ := Fintype.ofFinite ιp
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose Hhat

private lemma maxEigenvalue_hrh_eq_sqrt_mul_hht {ιN ιp : Type*} [Fintype ιN]
    [DecidableEq ιN] [Nonempty ιN] [Fintype ιp] [DecidableEq ιp] [Nonempty ιp]
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    (hrh_posSemidef hR Hhat).isHermitian.maxEigenvalue =
      (isHermitian_sqrt_mul_mul_sqrt Rhat⁻¹ (hht_posSemidef Hhat).isHermitian).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ := by
  let M : Matrix ιp ιN ℝ := (CFC.sqrt Rhat)⁻¹ * Hhat
  have hRsym : (CFC.sqrt Rhat)⁻¹ᵀ = (CFC.sqrt Rhat)⁻¹ := hR.inv_cfc_sqrt_transpose
  have hRinv : (CFC.sqrt Rhat)⁻¹ * (CFC.sqrt Rhat)⁻¹ = Rhat⁻¹ :=
    inv_cfc_sqrt_mul_self_of_posDef hR
  have hMtm : Mᴴ * M = Hhatᵀ * Rhat⁻¹ * Hhat := by
    simp only [M, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hRsym,
      Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc (CFC.sqrt Rhat)⁻¹ (CFC.sqrt Rhat)⁻¹, hRinv]
  have hMmt : M * Mᴴ = (CFC.sqrt Rhat)⁻¹ * (Hhat * Hhatᵀ) * (CFC.sqrt Rhat)⁻¹ := by
    simp only [M, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hRsym,
      Matrix.mul_assoc]
  have hchar : (Rhat⁻¹ * (Hhat * Hhatᵀ)).charpoly = (M * Mᴴ).charpoly := by
    have h1 : Rhat⁻¹ * (Hhat * Hhatᵀ) =
        (CFC.sqrt Rhat)⁻¹ * ((CFC.sqrt Rhat)⁻¹ * (Hhat * Hhatᵀ)) := by
      rw [← hRinv, Matrix.mul_assoc]
    rw [h1, hMmt]
    exact Matrix.charpoly_mul_comm (CFC.sqrt Rhat)⁻¹ ((CFC.sqrt Rhat)⁻¹ * (Hhat * Hhatᵀ))
  rw [maxEigenvalue_congr hMtm.symm (hrh_posSemidef hR Hhat).isHermitian
      (isHermitian_conjTranspose_mul_self M),
    ← maxEigenvalue_mul_conjTranspose_self_eq M, IsHermitian.maxEigenvalue_def,
    hR.inv.posSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_eq_of_charpoly_eq (hht_posSemidef Hhat)
      (isHermitian_mul_conjTranspose_self M) hchar]

/-- Positive semidefiniteness of `Ĥᵀ Ĥ`. -/
theorem hth_posSemidef {ιN ιp : Type*} [Finite ιN] [Fintype ιp] (Hhat : Matrix ιp ιN ℝ) :
    (Hhatᵀ * Hhat).PosSemidef := by
  classical
  have _ := Fintype.ofFinite ιN
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Hhat

private lemma maxEigenvalue_hbh_eq_sqrt_mul_hth {ιN ιp : Type*} [Fintype ιN]
    [DecidableEq ιN] [Nonempty ιN] [Fintype ιp] [DecidableEq ιp] [Nonempty ιp]
    {B : Matrix ιN ιN ℝ} (hB : B.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    (hbh_posSemidef hB Hhat).isHermitian.maxEigenvalue =
      (isHermitian_sqrt_mul_mul_sqrt (Hhatᵀ * Hhat) hB.posSemidef.isHermitian).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ := by
  let L : Matrix ιp ιN ℝ := Hhat * CFC.sqrt B
  have hBsym : (CFC.sqrt B)ᵀ = CFC.sqrt B := hB.posDef_cfc_sqrt.isHermitian.isSymm.eq
  have hBsq : CFC.sqrt B * CFC.sqrt B = B := by
    calc CFC.sqrt B * CFC.sqrt B = CFC.sqrt B * (CFC.sqrt B)ᵀ := by rw [hBsym]
      _ = B := hB.posSemidef.sqrt_mul_transpose_sqrt
  have hLlt : L * Lᴴ = Hhat * B * Hhatᵀ := by
    simp only [L, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hBsym,
      Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc (CFC.sqrt B) (CFC.sqrt B), hBsq]
  have hLtl : Lᴴ * L = CFC.sqrt B * (Hhatᵀ * Hhat) * CFC.sqrt B := by
    simp only [L, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hBsym,
      Matrix.mul_assoc]
  have hchar : ((Hhatᵀ * Hhat) * B).charpoly = (Lᴴ * L).charpoly := by
    have h1 : (Hhatᵀ * Hhat) * B = ((Hhatᵀ * Hhat) * CFC.sqrt B) * CFC.sqrt B := by
      calc (Hhatᵀ * Hhat) * B = (Hhatᵀ * Hhat) * (CFC.sqrt B * CFC.sqrt B) := by rw [hBsq]
        _ = ((Hhatᵀ * Hhat) * CFC.sqrt B) * CFC.sqrt B := by simp only [Matrix.mul_assoc]
    have h2 : Lᴴ * L = CFC.sqrt B * ((Hhatᵀ * Hhat) * CFC.sqrt B) := by
      rw [hLtl, Matrix.mul_assoc]
    rw [h1, h2]
    exact Matrix.charpoly_mul_comm ((Hhatᵀ * Hhat) * CFC.sqrt B) (CFC.sqrt B)
  rw [maxEigenvalue_congr hLlt.symm (hbh_posSemidef hB Hhat).isHermitian
      (isHermitian_mul_conjTranspose_self L),
    maxEigenvalue_mul_conjTranspose_self_eq L, IsHermitian.maxEigenvalue_def,
    (hth_posSemidef Hhat).eigenvalues₀_sqrt_mul_mul_sqrt_eq_of_charpoly_eq hB.posSemidef
      (isHermitian_conjTranspose_mul_self L) hchar]

/-- **Corollary 1 (, `\eqref{eq:6:factoredprecond}`)**:
factorised two-sided bounds on `κ(Ŝ)` separating the contributions of `B`, `R̂`, and `Ĥ Ĥᵀ` under
the key dimension assumption `p < N`. -/
theorem factorised_condNumber_bounds {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN] [Nonempty ιN]
    [Fintype ιp] [DecidableEq ιp] [Nonempty ιp]
    (hKey : Fintype.card ιp < Fintype.card ιN) {B : Matrix ιN ιN ℝ} (hB : B.PosDef)
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    let hHHT := hht_posSemidef Hhat
    1 + max (hHHT.isHermitian.minEigenvalue * hB.isHermitian.minEigenvalue /
              hR.isHermitian.minEigenvalue)
          (hHHT.isHermitian.maxEigenvalue * hB.isHermitian.minEigenvalue /
            hR.isHermitian.maxEigenvalue) ≤
      condNumber (precondHessian B Rhat Hhat) ∧
    condNumber (precondHessian B Rhat Hhat) ≤
      1 + (hB.isHermitian.maxEigenvalue / hR.isHermitian.minEigenvalue) *
            hHHT.isHermitian.maxEigenvalue := by
  let hHHT := hht_posSemidef Hhat
  let hHTH := hth_posSemidef Hhat
  obtain ⟨hgen_lo, hgen_hi⟩ := general_condNumber_bounds hKey hB hR Hhat
  have hRmax_pos : 0 < hR.isHermitian.maxEigenvalue :=
    hR.minEigenvalue_pos.trans_le hR.isHermitian.minEigenvalue_le_maxEigenvalue
  have hBmax_pos : 0 < hB.isHermitian.maxEigenvalue :=
    hB.minEigenvalue_pos.trans_le hB.isHermitian.minEigenvalue_le_maxEigenvalue
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ hgen_lo
    refine add_le_add_right (max_le ?_ ?_) (1 : ℝ)
    · have hmin_div := minEigenvalue_div_minEigenvalue_le_sqrt_mul_zero hR hHHT
      rw [← maxEigenvalue_hrh_eq_sqrt_mul_hht hR Hhat] at hmin_div
      have hmul := mul_le_mul_of_nonneg_right hmin_div hB.minEigenvalue_pos.le
      rw [div_mul_eq_mul_div] at hmul
      exact hmul.trans (le_max_left _ _)
    · have hmax_eq : hHHT.isHermitian.maxEigenvalue = hHTH.isHermitian.maxEigenvalue := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          maxEigenvalue_mul_conjTranspose_self_eq Hhat
      have hprod := hHTH.mul_le_eigenvalues₀_sqrt_mul_mul_sqrt hB.posSemidef ⟨0, Fintype.card_pos⟩
      rw [← IsHermitian.maxEigenvalue_def, ← IsHermitian.minEigenvalue_eq_eigenvalues₀_last,
        ← maxEigenvalue_hbh_eq_sqrt_mul_hth hB Hhat, ← hmax_eq] at hprod
      have hdiv := div_le_div_of_nonneg_right hprod hRmax_pos.le
      exact hdiv.trans ((le_max_left _ _).trans (le_max_right _ _))
  · refine hgen_hi.trans (add_le_add_right ((min_le_left _ _).trans ?_) (1 : ℝ))
    have h1 := hR.inv.posSemidef.eigenvalues₀_sqrt_mul_mul_sqrt_le_mul hHHT ⟨0, Fintype.card_pos⟩
    rw [← maxEigenvalue_hrh_eq_sqrt_mul_hht hR Hhat,
      ← IsHermitian.maxEigenvalue_def, ← IsHermitian.maxEigenvalue_def,
      hR.maxEigenvalue_inv, inv_mul_eq_div] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hBmax_pos.le
    linarith [mul_div_assoc' hB.isHermitian.maxEigenvalue hHHT.isHermitian.maxEigenvalue
      hR.isHermitian.minEigenvalue,
      div_mul_eq_mul_div hB.isHermitian.maxEigenvalue hR.isHermitian.minEigenvalue
        hHHT.isHermitian.maxEigenvalue]

/-- **3D-Var specialization of Corollary 1**: when `n = 0`,
the factorised bounds apply directly to the preconditioned 3D-Var Hessian for `0 < p₀ < N`. -/
theorem factorised_condNumber_bounds_threeDVar {N p₀ : ℕ} [NeZero N] [NeZero p₀] (hKey : p₀ < N)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.PosDef)
    {R₀ : Matrix (Fin p₀) (Fin p₀) ℝ} (hR₀ : R₀.PosDef)
    (H₀ : Matrix (Fin p₀) (Fin N) ℝ) (M : Fin 0 → Matrix (Fin N) (Fin N) ℝ) :
    let hHHT := hht_posSemidef H₀
    1 + max (hHHT.isHermitian.minEigenvalue * hB.isHermitian.minEigenvalue /
              hR₀.isHermitian.minEigenvalue)
          (hHHT.isHermitian.maxEigenvalue * hB.isHermitian.minEigenvalue /
            hR₀.isHermitian.maxEigenvalue) ≤
      condNumber (precondHessian B (genObsCov (fun _ : Fin 1 ↦ R₀))
        (genObsOp (fun _ : Fin 1 ↦ H₀) M)) ∧
    condNumber (precondHessian B (genObsCov (fun _ : Fin 1 ↦ R₀))
        (genObsOp (fun _ : Fin 1 ↦ H₀) M)) ≤
      1 + (hB.isHermitian.maxEigenvalue / hR₀.isHermitian.minEigenvalue) *
            hHHT.isHermitian.maxEigenvalue := by
  rw [precondHessian_threeDVar B hR₀ H₀ M]
  exact factorised_condNumber_bounds (by simpa only [Fintype.card_fin] using hKey) hB hR₀ H₀

end FactorisedBounds

/-! ### 4. Circulant Matrices and DFT Spectral Decomposition (Definition 2 & Theorem 5) -/

section CirculantSpectral

/-- **Definition 2**: a real `n × n` matrix `C` is circulant if each
row is a cyclic right-shift of the preceding row (`C.IsRowCirculant`). -/
@[expose] def IsCirculantMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  C.IsRowCirculant

@[simp]
theorem isCirculantMatrix_iff {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    IsCirculantMatrix C ↔ C.IsRowCirculant :=
  Iff.rfl

/-- Construct an `n × n` real circulant matrix from its first row `c : Fin n → ℝ`. -/
@[expose] def circulantOfFirstRow {n : ℕ} (c : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.rowCirculant c

theorem circulantOfFirstRow_def {n : ℕ} (c : Fin n → ℝ) :
    circulantOfFirstRow c = Matrix.rowCirculant c :=
  rfl

@[simp]
theorem circulantOfFirstRow_apply {n : ℕ} (c : Fin n → ℝ) (i j : Fin n) :
    circulantOfFirstRow c i j = c (j - i) :=
  Matrix.rowCirculant_apply c i j

theorem isCirculantMatrix_circulantOfFirstRow {n : ℕ} (c : Fin n → ℝ) :
    IsCirculantMatrix (circulantOfFirstRow c) :=
  Matrix.isRowCirculant_rowCirculant c

/-- **Theorem 5 (, `\eqref{eq:6:CirculantEvals}`)**: the `m`-th
discrete Fourier eigenvalue `γ_m = ∑_{k=0}^{n-1} c_k ω^{mk}` with `ω = exp(-2πi/n)`. -/
@[expose] noncomputable def circulantEigenvalue {n : ℕ} (c : Fin n → ℝ) (m : Fin n) : ℂ :=
  Matrix.dftCirculantEigenvalue (fun k ↦ (c k : ℂ)) m

theorem circulantEigenvalue_def {n : ℕ} (c : Fin n → ℝ) :
    circulantEigenvalue c = fun m : Fin n ↦
      ∑ k : Fin n,
        (c k : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (n : ℂ)) :=
  rfl

@[simp]
theorem circulantEigenvalue_apply {n : ℕ} (c : Fin n → ℝ) (m : Fin n) :
    circulantEigenvalue c m =
      ∑ k : Fin n,
        (c k : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (n : ℂ)) :=
  rfl

/-- **Theorem 5 (, `\eqref{eq:6:CirculantEvecs}`)**: the `m`-th
normalized discrete Fourier eigenvector `v_m = N⁻¹/² (1, ω^m, ..., ω^{m(N-1)})ᵀ`. -/
@[expose] noncomputable def circulantEigenvector {n : ℕ} (m : Fin n) : Fin n → ℂ :=
  fun k ↦ Matrix.dftMatrix n k m

theorem circulantEigenvector_def {n : ℕ} (m : Fin n) :
    circulantEigenvector m = fun k ↦ Matrix.dftMatrix n k m :=
  rfl

@[simp]
theorem circulantEigenvector_apply {n : ℕ} (m k : Fin n) :
    circulantEigenvector m k = Matrix.dftMatrix n k m :=
  rfl

/-- **Theorem 5 eigenvector equation**: every Fourier mode
`circulantEigenvector m` is an eigenvector of `circulantOfFirstRow c` with eigenvalue
`circulantEigenvalue c m`. -/
theorem circulantOfFirstRow_mulVec_eigenvector {n : ℕ} [NeZero n] (c : Fin n → ℝ) (m : Fin n) :
    (circulantOfFirstRow c).map Complex.ofReal *ᵥ circulantEigenvector m =
      circulantEigenvalue c m • circulantEigenvector m := by
  have hcol : circulantEigenvector m = (Matrix.dftMatrix n).col m := rfl
  rw [circulantOfFirstRow_def, Matrix.map_rowCirculant, hcol]
  exact Matrix.rowCirculant_mulVec_dftMatrix_col (fun k ↦ (c k : ℂ)) m

/-- **Unitary DFT spectral decomposition of real circulant matrices**:
`C = F * diag(γ) * Fᴴ`, where `F = Matrix.dftMatrix n` and `γ = circulantEigenvalue c`. -/
theorem circulant_spectral_decomposition {n : ℕ} (c : Fin n → ℝ) :
    (circulantOfFirstRow c).map Complex.ofReal =
      Matrix.dftMatrix n * Matrix.diagonal (circulantEigenvalue c) * (Matrix.dftMatrix n)ᴴ :=
  Matrix.rowCirculant_map_ofReal_eq_dftMatrix_mul_diagonal c

end CirculantSpectral

/-! ### 5. Exact Circulant Collapse of Haben's Bounds (Corollary 2) and Shift Equivariance -/

section CirculantExactness

section HabenExact

open scoped Matrix.Norms.Operator

private lemma whitened_isRowCirculant {N p : ℕ} {B : Matrix (Fin N) (Fin N) ℝ}
    {Rhat : Matrix (Fin p) (Fin p) ℝ} (hR : Rhat.PosDef) (Hhat : Matrix (Fin p) (Fin N) ℝ)
    (hHBH_circ : (Hhat * B * Hhatᵀ).IsRowCirculant)
    (hR_circ : Rhat.IsRowCirculant) :
    ((CFC.sqrt Rhat)⁻¹ * Hhat * B * Hhatᵀ * (CFC.sqrt Rhat)⁻¹).IsRowCirculant := by
  have hRsqrt_inv : (CFC.sqrt Rhat)⁻¹.IsRowCirculant := hR_circ.inv_cfc_sqrt hR
  have hprod :
      ((CFC.sqrt Rhat)⁻¹ * (Hhat * B * Hhatᵀ) * (CFC.sqrt Rhat)⁻¹).IsRowCirculant :=
    (hRsqrt_inv.mul hHBH_circ).mul hRsqrt_inv
  simpa only [Matrix.mul_assoc] using hprod

/-- **Corollary 2 (entrywise nonnegative form, )**: if
`Ĥ B Ĥᵀ` and `R̂` are circulant and all entries of `M = R̂⁻¹/² Ĥ B Ĥᵀ R̂⁻¹/²` are nonnegative,
then Haben's lower and upper bounds in `\eqref{eq:6:habenbound}` coincide and equal `κ(Ŝ)`. -/
theorem circulant_haben_bounds_eq_and_exact_of_nonneg {N p : ℕ} (hp : 0 < p) (hKey : p < N)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.PosDef)
    {Rhat : Matrix (Fin p) (Fin p) ℝ} (hR : Rhat.PosDef)
    (Hhat : Matrix (Fin p) (Fin N) ℝ)
    (hHBH_circ : (Hhat * B * Hhatᵀ).IsRowCirculant)
    (hR_circ : Rhat.IsRowCirculant)
    (hnonneg : ∀ i j : Fin p,
      0 ≤ ((CFC.sqrt Rhat)⁻¹ * Hhat * B * Hhatᵀ * (CFC.sqrt Rhat)⁻¹) i j) :
    let M := (CFC.sqrt Rhat)⁻¹ * Hhat * B * Hhatᵀ * (CFC.sqrt Rhat)⁻¹
    1 + (p : ℝ)⁻¹ * ∑ i : Fin p, ∑ j : Fin p, M i j = 1 + ‖M‖ ∧
      condNumber (precondHessian B Rhat Hhat) =
        1 + (p : ℝ)⁻¹ * ∑ i : Fin p, ∑ j : Fin p, M i j ∧
      condNumber (precondHessian B Rhat Hhat) = 1 + ‖M‖ := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  let M := (CFC.sqrt Rhat)⁻¹ * Hhat * B * Hhatᵀ * (CFC.sqrt Rhat)⁻¹
  have hM_psd : M.PosSemidef := whitened_posSemidef hB hR Hhat
  have hM_circ : M.IsRowCirculant :=
    whitened_isRowCirculant hR Hhat hHBH_circ hR_circ
  have havg_norm := hM_psd.sum_div_card_eq_linfty_opNorm_of_isRowCirculant hM_circ hnonneg
  have havg_max := hM_psd.sum_div_card_eq_maxEigenvalue_of_isRowCirculant hM_circ hnonneg
  have hcond := condNumber_precondHessian_eq_one_add_maxEigenvalue_whitened
    (by simpa only [Fintype.card_fin] using hKey) hB hR Hhat
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (1 + ·) havg_norm
  · exact hcond.trans (congrArg (1 + ·) havg_max.symm)
  · exact hcond.trans (congrArg (1 + ·) (havg_max.symm.trans havg_norm))

/-- **Corollary 2**: if `Ĥ B Ĥᵀ` and `R̂` are circulant
and all entries of `M = R̂⁻¹/² Ĥ B Ĥᵀ R̂⁻¹/²` are positive, then Haben's lower and upper bounds
in `\eqref{eq:6:habenbound}` are equal and yield the exact value of `κ(Ŝ)`. -/
theorem circulant_haben_bounds_eq_and_exact {N p : ℕ} (hp : 0 < p) (hKey : p < N)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.PosDef)
    {Rhat : Matrix (Fin p) (Fin p) ℝ} (hR : Rhat.PosDef)
    (Hhat : Matrix (Fin p) (Fin N) ℝ)
    (hHBH_circ : (Hhat * B * Hhatᵀ).IsRowCirculant)
    (hR_circ : Rhat.IsRowCirculant)
    (hpos : ∀ i j : Fin p,
      0 < ((CFC.sqrt Rhat)⁻¹ * Hhat * B * Hhatᵀ * (CFC.sqrt Rhat)⁻¹) i j) :
    let M := (CFC.sqrt Rhat)⁻¹ * Hhat * B * Hhatᵀ * (CFC.sqrt Rhat)⁻¹
    1 + (p : ℝ)⁻¹ * ∑ i : Fin p, ∑ j : Fin p, M i j = 1 + ‖M‖ ∧
      condNumber (precondHessian B Rhat Hhat) =
        1 + (p : ℝ)⁻¹ * ∑ i : Fin p, ∑ j : Fin p, M i j ∧
      condNumber (precondHessian B Rhat Hhat) = 1 + ‖M‖ :=
  circulant_haben_bounds_eq_and_exact_of_nonneg hp hKey hB hR Hhat hHBH_circ hR_circ
    fun i j ↦ (hpos i j).le

end HabenExact

section ShiftEquivariance

private lemma fin_ofNat_add {m : ℕ} [NeZero m] (a b : ℕ) :
    Fin.ofNat m (a + b) = Fin.ofNat m a + Fin.ofNat m b := by
  ext
  simp [Fin.val_add, Nat.add_mod]

private lemma fin_ofNat_val_eq_self {m : ℕ} [NeZero m] (i : Fin m) :
    Fin.ofNat m i.1 = i := by
  simp

private lemma shift_equiv_nat {p N s : ℕ} [NeZero p] [NeZero N]
    {H : Matrix (Fin p) (Fin N) ℝ}
    (hshift : ∀ (i : Fin p) (j : Fin N), H (i + 1) (j + Fin.ofNat N s) = H i j) :
    ∀ (k : ℕ) (i : Fin p) (j : Fin N),
      H (i + Fin.ofNat p k) (j + Fin.ofNat N (k * s)) = H i j
  | 0, i, j => by simp
  | k + 1, i, j => by
    have hp_step : i + Fin.ofNat p (k + 1) = (i + Fin.ofNat p k) + 1 := by
      rw [fin_ofNat_add, add_assoc]; rfl
    have hN_step : j + Fin.ofNat N ((k + 1) * s) =
        (j + Fin.ofNat N (k * s)) + Fin.ofNat N s := by
      rw [Nat.add_mul, Nat.one_mul, fin_ofNat_add, add_assoc]
    rw [hp_step, hN_step, hshift, shift_equiv_nat hshift k i j]

private lemma fin_mul_shift_sub {p N s : ℕ} [NeZero N] (hN : N = s * p)
    (i₁ i₂ : Fin p) :
    Fin.ofNat N (i₂.1 * s) - Fin.ofNat N (i₁.1 * s) =
      Fin.ofNat N ((i₂ - i₁).1 * s) := by
  rw [Fin.val_sub]
  by_cases hle : i₁.1 ≤ i₂.1
  · have hmod : (p - i₁.1 + i₂.1) % p = i₂.1 - i₁.1 := by
      rw [show p - i₁.1 + i₂.1 = (i₂.1 - i₁.1) + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hmul : i₂.1 * s = i₁.1 * s + (i₂.1 - i₁.1) * s := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hle]
    have hcast : Fin.ofNat N (i₂.1 * s) =
        Fin.ofNat N (i₁.1 * s) + Fin.ofNat N ((i₂.1 - i₁.1) * s) := by
      rw [← fin_ofNat_add, ← hmul]
    rw [hcast, add_sub_cancel_left]
  · have hmod : (p - i₁.1 + i₂.1) % p = p - i₁.1 + i₂.1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hi₁ : i₁.1 < p := i₁.2
    have hmul : i₂.1 * s + N = i₁.1 * s + (p - i₁.1 + i₂.1) * s := by
      rw [hN, mul_comm s p, ← Nat.add_mul, ← Nat.add_mul]
      exact congrArg (· * s) (by omega)
    have hN0 : Fin.ofNat N N = 0 := by ext; simp
    have hcast : Fin.ofNat N (i₂.1 * s) =
        Fin.ofNat N (i₁.1 * s) + Fin.ofNat N ((p - i₁.1 + i₂.1) * s) := by
      calc Fin.ofNat N (i₂.1 * s) = Fin.ofNat N (i₂.1 * s) + Fin.ofNat N N := by
            rw [hN0, add_zero]
        _ = Fin.ofNat N (i₂.1 * s + N) := by rw [← fin_ofNat_add]
        _ = Fin.ofNat N (i₁.1 * s + (p - i₁.1 + i₂.1) * s) := by rw [hmul]
        _ = Fin.ofNat N (i₁.1 * s) + Fin.ofNat N ((p - i₁.1 + i₂.1) * s) := by
            rw [fin_ofNat_add]
    rw [hcast, add_sub_cancel_left]

/-- **Regularly spaced observation remark (Section 3.2)**: if `B` is circulant on `Fin N` with
`N = s * p` (`[NeZero p]`, `[NeZero N]`) and `H` is equivariant under simultaneous cyclic shifts by
`1` in observation index and `s` in state index (`H (i + 1) (j + s) = H i j`), then `H B Hᵀ` is
circulant. -/
theorem isRowCirculant_mul_mul_transpose_of_shift_equiv {N p s : ℕ} [NeZero p] [NeZero N]
    (hN : N = s * p) {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsRowCirculant)
    (H : Matrix (Fin p) (Fin N) ℝ)
    (hshift : ∀ (i : Fin p) (j : Fin N), H (i + 1) (j + Fin.ofNat N s) = H i j) :
    (H * B * Hᵀ).IsRowCirculant := by
  have hH_row : ∀ (i : Fin p) (j : Fin N), H i j = H 0 (j - Fin.ofNat N (i.1 * s)) := by
    intro i j
    have h := shift_equiv_nat hshift i.1 0 (j - Fin.ofNat N (i.1 * s))
    simpa only [zero_add, fin_ofNat_val_eq_self, sub_add_cancel] using h
  have hB_shift : ∀ (u₁ u₂ c : Fin N), B (u₁ + c) (u₂ + c) = B u₁ u₂ := by
    intro u₁ u₂ c
    rcases hB with ⟨b, rfl⟩
    simp only [Matrix.rowCirculant_apply, add_sub_add_right_eq_sub]
  refine ⟨fun d : Fin p ↦ ∑ u₂ : Fin N, ∑ u₁ : Fin N,
      H 0 u₁ * B u₁ u₂ * H 0 (u₂ - Fin.ofNat N (d.1 * s)), ?_⟩
  ext i₁ i₂
  simp only [Matrix.rowCirculant_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  let c₁ : Fin N := Fin.ofNat N (i₁.1 * s)
  let c₂ : Fin N := Fin.ofNat N (i₂.1 * s)
  refine (Fintype.sum_equiv (Equiv.addRight c₁) _ _ fun u₂ ↦ ?_).symm
  refine Fintype.sum_equiv (Equiv.addRight c₁) _ _ fun u₁ ↦ ?_
  simp only [Equiv.coe_addRight]
  have h1 : H i₁ (u₁ + c₁) = H 0 u₁ := by
    rw [hH_row i₁ (u₁ + c₁), add_sub_cancel_right]
  have h2 : H i₂ (u₂ + c₁) = H 0 (u₂ - Fin.ofNat N ((i₂ - i₁).1 * s)) := by
    rw [hH_row i₂ (u₂ + c₁), ← fin_mul_shift_sub hN i₁ i₂]
    congr 1
    abel
  rw [h1, h2, hB_shift u₁ u₂ c₁]

end ShiftEquivariance

end CirculantExactness

end Papers.arxiv_2010_08416
