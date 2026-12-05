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

public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Optimization.Control.BalancedTruncation
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.Sqrt

/-!
# System-Theoretic Model Reduction: Tustin, Balanced Truncation, and LQG-BT

Formalizes Section III of Huang and Kramer (`arXiv:2012.02305v1`), covering the discrete-to-
continuous bilinear Tustin transformation, continuous-time Lyapunov Gramians and state-space
balancing, square-root balanced truncation (Algorithm 2), and Linear-Quadratic-Gaussian balanced
truncation (LQG-BT) under standard Lean axioms.

## Main declarations

- **Bilinear Tustin C2D / D2C transformation**: `Papers.arxiv_2012_02305.tustinC2DA`,
  `Papers.arxiv_2012_02305.tustinD2CA`, `Papers.arxiv_2012_02305.tustinC2DB`,
  `Papers.arxiv_2012_02305.tustinC2DC`, `Papers.arxiv_2012_02305.tustinC2DD`,
  `Papers.arxiv_2012_02305.tustinD2CB`, `Papers.arxiv_2012_02305.tustinD2CC`,
  `Papers.arxiv_2012_02305.tustinD2CD`,
  `Papers.arxiv_2012_02305.isUnit_one_sub_smul_of_isHurwitzStable`,
  `Papers.arxiv_2012_02305.isUnit_one_add_of_isSchurStable`,
  `Papers.arxiv_2012_02305.tustinD2CA_tustinC2DA`,
  `Papers.arxiv_2012_02305.tustinC2DA_tustinD2CA`,
  `Papers.arxiv_2012_02305.tustinD2C_tustinC2D_BCD`,
  `Papers.arxiv_2012_02305.isHurwitzStable_tustinD2CA`,
  `Papers.arxiv_2012_02305.isSchurStable_tustinC2DA`.
- **Balanced truncation & Algorithm 2**:
  `Papers.arxiv_2012_02305.controllabilityGramian_lyapunov_existsUnique`,
  `Papers.arxiv_2012_02305.observabilityGramian_lyapunov_existsUnique`,
  `Papers.arxiv_2012_02305.transformedCtrlGramian_lyapunov`,
  `Papers.arxiv_2012_02305.transformedObsGramian_lyapunov`,
  `Papers.arxiv_2012_02305.transformedGramian_mul_eq_conj`,
  `Papers.arxiv_2012_02305.diagonal_sq_eq_conj_of_balanced`,
  `Papers.arxiv_2012_02305.btTruncLeftProj`,
  `Papers.arxiv_2012_02305.btTruncRightProj`,
  `Papers.arxiv_2012_02305.btTrunc_biorthogonal_and_balanced`,
  `Papers.arxiv_2012_02305.btTrunc_full_isUnit_and_balanced`,
  `Papers.arxiv_2012_02305.btTrunc_preserves_stability_and_gramians`,
  `Papers.arxiv_2012_02305.alg2Literal_slice_before_svd_counterexample`.
- **LQG-BT & sharpness**:
  `Papers.arxiv_2012_02305.IsLQGFilterARE`,
  `Papers.arxiv_2012_02305.IsLQGControlARE`,
  `Papers.arxiv_2012_02305.existsUnique_stabilizing_lqgControlARE`,
  `Papers.arxiv_2012_02305.existsUnique_stabilizing_lqgFilterARE`,
  `Papers.arxiv_2012_02305.existsUnique_posDef_lqgControlARE_of_isObservable`,
  `Papers.arxiv_2012_02305.existsUnique_posDef_lqgFilterARE_of_isControllable`,
  `Papers.arxiv_2012_02305.lqgARE_stabilizable_detectable_not_posDef_witness`,
  `Papers.arxiv_2012_02305.existsUnique_lqgBalancedTruncation`.

## Source correspondence

Corresponds to `Yuang-Kramer-balanced-model-reduction-iterative-linear-quadratic-regulator-2020.tex`
(`arXiv:2012.02305v1`):
- Section III intro (`\label{sec:ROM}`, line 240): bilinear Tustin discretization/conversion.
- Section III.A (`\label{sec:BT}`, lines 248–279, Algorithm 2 `\label{alg:BT}`): Lyapunov
  Gramians, state-space coordinate transformation, and square-root balanced truncation.
- Section III.B (`\label{sec:LQGBT}`, lines 282–288): filter and control LQG algebraic Riccati
  equations and LQG-balanced truncation.

## Formalization Notes

1. Algorithm 2 (`\label{alg:BT}`, line 275) writes `svd(L[:, 1:r]ᵀ R[:, 1:r])`, slicing columns
   before computing the SVD rather than computing the SVD of `Lᵀ R` and truncating to the leading
   `r` singular triplets. Formalized counterexample:
   `Papers.arxiv_2012_02305.alg2Literal_slice_before_svd_counterexample`.
2. Section III.B (`\label{sec:LQGBT}`, line 283) states that stabilizability of `(A, B)` and
   detectability of `(A, C)` yield unique positive definite solutions `P, Q` to the LQG AREs. In
   fact, stabilizability and detectability guarantee unique positive semidefinite stabilizing
   solutions; strict positive definiteness requires controllability of `(A, B)` and observability
   of `(A, C)`. Formalized sharpness witness:
   `Papers.arxiv_2012_02305.lqgARE_stabilizable_detectable_not_posDef_witness`.
-/

public section
noncomputable section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2012_02305

/-! ### 1. Bilinear Tustin Transformation (C2D / D2C) -/

section Tustin

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- Continuous-to-discrete bilinear Tustin state matrix
`A_d = (I + (h / 2) A_c) (I - (h / 2) A_c)⁻¹`. -/
def tustinC2DA (h : ℝ) (A_c : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 + (h / 2) • A_c) * (1 - (h / 2) • A_c)⁻¹

theorem tustinC2DA_def (h : ℝ) (A_c : Matrix n n ℝ) :
    tustinC2DA h A_c = (1 + (h / 2) • A_c) * (1 - (h / 2) • A_c)⁻¹ := by rfl

/-- Discrete-to-continuous bilinear Tustin state matrix
`A_c = (2 / h) (A_d - I) (A_d + I)⁻¹`. -/
def tustinD2CA (h : ℝ) (A_d : Matrix n n ℝ) : Matrix n n ℝ :=
  (2 / h) • ((A_d - 1) * (A_d + 1)⁻¹)

theorem tustinD2CA_def (h : ℝ) (A_d : Matrix n n ℝ) :
    tustinD2CA h A_d = (2 / h) • ((A_d - 1) * (A_d + 1)⁻¹) := by rfl

/-- Continuous-to-discrete Tustin input matrix `B_d = √h (I - (h / 2) A_c)⁻¹ B_c`. -/
def tustinC2DB (h : ℝ) (A_c : Matrix n n ℝ) (B_c : Matrix n m ℝ) : Matrix n m ℝ :=
  Real.sqrt h • ((1 - (h / 2) • A_c)⁻¹ * B_c)

theorem tustinC2DB_def (h : ℝ) (A_c : Matrix n n ℝ) (B_c : Matrix n m ℝ) :
    tustinC2DB h A_c B_c = Real.sqrt h • ((1 - (h / 2) • A_c)⁻¹ * B_c) := by rfl

/-- Continuous-to-discrete Tustin output matrix `C_d = √h C_c (I - (h / 2) A_c)⁻¹`. -/
def tustinC2DC (h : ℝ) (A_c : Matrix n n ℝ) (C_c : Matrix p n ℝ) : Matrix p n ℝ :=
  Real.sqrt h • (C_c * (1 - (h / 2) • A_c)⁻¹)

theorem tustinC2DC_def (h : ℝ) (A_c : Matrix n n ℝ) (C_c : Matrix p n ℝ) :
    tustinC2DC h A_c C_c = Real.sqrt h • (C_c * (1 - (h / 2) • A_c)⁻¹) := by rfl

/-- Continuous-to-discrete Tustin feedthrough matrix
`D_d = D_c + (h / 2) C_c (I - (h / 2) A_c)⁻¹ B_c`. -/
def tustinC2DD (h : ℝ) (A_c : Matrix n n ℝ) (B_c : Matrix n m ℝ) (C_c : Matrix p n ℝ)
    (D_c : Matrix p m ℝ) : Matrix p m ℝ :=
  D_c + (h / 2) • (C_c * (1 - (h / 2) • A_c)⁻¹ * B_c)

theorem tustinC2DD_def (h : ℝ) (A_c : Matrix n n ℝ) (B_c : Matrix n m ℝ) (C_c : Matrix p n ℝ)
    (D_c : Matrix p m ℝ) :
    tustinC2DD h A_c B_c C_c D_c = D_c + (h / 2) • (C_c * (1 - (h / 2) • A_c)⁻¹ * B_c) := by rfl

/-- Discrete-to-continuous Tustin input matrix `B_c = (2 / √h) (A_d + I)⁻¹ B_d`. -/
def tustinD2CB (h : ℝ) (A_d : Matrix n n ℝ) (B_d : Matrix n m ℝ) : Matrix n m ℝ :=
  (2 / Real.sqrt h) • ((A_d + 1)⁻¹ * B_d)

theorem tustinD2CB_def (h : ℝ) (A_d : Matrix n n ℝ) (B_d : Matrix n m ℝ) :
    tustinD2CB h A_d B_d = (2 / Real.sqrt h) • ((A_d + 1)⁻¹ * B_d) := by rfl

/-- Discrete-to-continuous Tustin output matrix `C_c = (2 / √h) C_d (A_d + I)⁻¹`. -/
def tustinD2CC (h : ℝ) (A_d : Matrix n n ℝ) (C_d : Matrix p n ℝ) : Matrix p n ℝ :=
  (2 / Real.sqrt h) • (C_d * (A_d + 1)⁻¹)

theorem tustinD2CC_def (h : ℝ) (A_d : Matrix n n ℝ) (C_d : Matrix p n ℝ) :
    tustinD2CC h A_d C_d = (2 / Real.sqrt h) • (C_d * (A_d + 1)⁻¹) := by rfl

/-- Discrete-to-continuous Tustin feedthrough matrix `D_c = D_d - C_d (A_d + I)⁻¹ B_d`. -/
def tustinD2CD (A_d : Matrix n n ℝ) (B_d : Matrix n m ℝ) (C_d : Matrix p n ℝ)
    (D_d : Matrix p m ℝ) : Matrix p m ℝ :=
  D_d - C_d * (A_d + 1)⁻¹ * B_d

theorem tustinD2CD_def (A_d : Matrix n n ℝ) (B_d : Matrix n m ℝ) (C_d : Matrix p n ℝ)
    (D_d : Matrix p m ℝ) :
    tustinD2CD A_d B_d C_d D_d = D_d - C_d * (A_d + 1)⁻¹ * B_d := by rfl

private lemma norm_cayley_lt_one_iff {w : ℂ} (hw : 1 - w ≠ 0) :
    ‖(1 + w) / (1 - w)‖ < 1 ↔ w.re < 0 := by
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hw), Complex.norm_def, Complex.norm_def,
    Real.sqrt_lt_sqrt_iff (Complex.normSq_nonneg _)]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
    Complex.sub_re, Complex.sub_im]
  constructor <;> intro h <;> nlinarith

private lemma re_invCayley_lt_zero_iff {z : ℂ} (hz : z + 1 ≠ 0) :
    ((z - 1) / (z + 1)).re < 0 ↔ ‖z‖ < 1 := by
  have hden : 0 < Complex.normSq (z + 1) := Complex.normSq_pos.mpr hz
  have hre : ((z - 1) / (z + 1)).re = (Complex.normSq z - 1) / Complex.normSq (z + 1) := by
    rw [Complex.div_re]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.add_re,
      Complex.add_im, Complex.normSq_apply]
    ring
  rw [hre, div_lt_iff₀ hden, zero_mul, sub_lt_zero, Complex.norm_def, Real.sqrt_lt' zero_lt_one,
    one_pow]

private lemma mem_spectrum_of_eigenvector {M : Matrix n n ℂ} {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : M *ᵥ v = μ • v) : μ ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  exact ⟨v, hv, by
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      heig, sub_self]⟩

private lemma exists_eigenvector_of_mem_spectrum {M : Matrix n n ℂ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ M) : ∃ v : n → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at hμ
  obtain ⟨v, hv, hsub⟩ := hμ
  rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hsub
  exact ⟨v, hv, (sub_eq_zero.mp hsub).symm⟩

private lemma mapMatrix_smul_real (c : ℝ) (M : Matrix n n ℝ) :
    Complex.ofRealHom.mapMatrix (c • M) = (c : ℂ) • Complex.ofRealHom.mapMatrix M := by
  ext i j; simp [RingHom.mapMatrix_apply]

/-- If `A_c` is Hurwitz stable and `h > 0`, then `I - (h / 2) A_c` is invertible. -/
theorem isUnit_one_sub_smul_of_isHurwitzStable {h : ℝ} (hh : 0 < h) {A_c : Matrix n n ℝ}
    (hA : A_c.IsHurwitzStable) : IsUnit (1 - (h / 2) • A_c) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have hdetC : (Complex.ofRealHom.mapMatrix (1 - (h / 2) • A_c)).det = 0 := by
    rw [← RingHom.map_det, hdet, map_zero]
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetC
  rw [map_sub, map_one, mapMatrix_smul_real, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec] at hMv
  have heig : A_c.map (algebraMap ℝ ℂ) *ᵥ v = ((2 / h : ℝ) : ℂ) • v := by
    have hsub : ((h / 2 : ℝ) : ℂ) • (A_c.map (algebraMap ℝ ℂ) *ᵥ v) = v :=
      (sub_eq_zero.mp hMv).symm
    have hmul := congrArg (((2 / h : ℝ) : ℂ) • ·) hsub
    rw [smul_smul, ← Complex.ofReal_mul, show (2 / h) * (h / 2) = 1 by field_simp,
      Complex.ofReal_one, one_smul] at hmul
    exact hmul
  have hre := (Matrix.isHurwitzStable_iff_forall_eigenvector A_c).mp hA ((2 / h : ℝ) : ℂ) v hv heig
  rw [Complex.ofReal_re] at hre
  have hpos : (0 : ℝ) < 2 / h := by positivity
  linarith

/-- If `A_d` is Schur stable, then `A_d + I` is invertible. -/
theorem isUnit_one_add_of_isSchurStable {A_d : Matrix n n ℝ} (hA : A_d.IsSchurStable) :
    IsUnit (A_d + 1) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have hdetC : (Complex.ofRealHom.mapMatrix (A_d + 1)).det = 0 := by
    rw [← RingHom.map_det, hdet, map_zero]
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetC
  rw [map_add, map_one, Matrix.add_mulVec, Matrix.one_mulVec] at hMv
  have hspec : (-1 : ℂ) ∈ spectrum ℂ (A_d.map Complex.ofRealHom) :=
    mem_spectrum_of_eigenvector hv (by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left hMv)
  have hlt := (Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA) (-1 : ℂ) hspec
  simp at hlt

private lemma tustinC2DA_add_one {h : ℝ} {A_c : Matrix n n ℝ}
    (hu : IsUnit (1 - (h / 2) • A_c)) :
    tustinC2DA h A_c + 1 = (2 : ℝ) • (1 - (h / 2) • A_c)⁻¹ := by
  have hdet : IsUnit (1 - (h / 2) • A_c).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [tustinC2DA_def]
  calc
    (1 + (h / 2) • A_c) * (1 - (h / 2) • A_c)⁻¹ + 1
      = (1 + (h / 2) • A_c) * (1 - (h / 2) • A_c)⁻¹ +
          (1 - (h / 2) • A_c) * (1 - (h / 2) • A_c)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hdet]
    _ = ((1 + (h / 2) • A_c) + (1 - (h / 2) • A_c)) * (1 - (h / 2) • A_c)⁻¹ :=
        (Matrix.add_mul _ _ _).symm
    _ = (2 : ℝ) • (1 - (h / 2) • A_c)⁻¹ := by
        rw [show (1 + (h / 2) • A_c) + (1 - (h / 2) • A_c) = (2 : ℝ) • (1 : Matrix n n ℝ) by
          rw [two_smul]; abel, Matrix.smul_mul, Matrix.one_mul]

private lemma tustinC2DA_sub_one {h : ℝ} {A_c : Matrix n n ℝ}
    (hu : IsUnit (1 - (h / 2) • A_c)) :
    tustinC2DA h A_c - 1 = h • (A_c * (1 - (h / 2) • A_c)⁻¹) := by
  have hdet : IsUnit (1 - (h / 2) • A_c).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [tustinC2DA_def]
  calc
    (1 + (h / 2) • A_c) * (1 - (h / 2) • A_c)⁻¹ - 1
      = (1 + (h / 2) • A_c) * (1 - (h / 2) • A_c)⁻¹ -
          (1 - (h / 2) • A_c) * (1 - (h / 2) • A_c)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hdet]
    _ = ((1 + (h / 2) • A_c) - (1 - (h / 2) • A_c)) * (1 - (h / 2) • A_c)⁻¹ :=
        (Matrix.sub_mul _ _ _).symm
    _ = h • (A_c * (1 - (h / 2) • A_c)⁻¹) := by
        rw [show (1 + (h / 2) • A_c) - (1 - (h / 2) • A_c) = h • A_c by ext i j; simp; ring,
          Matrix.smul_mul]

private lemma inv_tustinC2DA_add_one {h : ℝ} {A_c : Matrix n n ℝ}
    (hu : IsUnit (1 - (h / 2) • A_c)) :
    (tustinC2DA h A_c + 1)⁻¹ = (2⁻¹ : ℝ) • (1 - (h / 2) • A_c) := by
  have hdet : IsUnit (1 - (h / 2) • A_c).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [tustinC2DA_add_one hu]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
    Matrix.nonsing_inv_mul _ hdet]

/-- Exact D2C-after-C2D inverse for Hurwitz-stable `A_c` and `h > 0`. -/
theorem tustinD2CA_tustinC2DA {h : ℝ} (hh : 0 < h) {A_c : Matrix n n ℝ}
    (hA : A_c.IsHurwitzStable) : tustinD2CA h (tustinC2DA h A_c) = A_c := by
  have hu := isUnit_one_sub_smul_of_isHurwitzStable hh hA
  have hdet : IsUnit (1 - (h / 2) • A_c).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [tustinD2CA_def, tustinC2DA_sub_one hu, inv_tustinC2DA_add_one hu, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
    Matrix.mul_one, show (2 / h) * h * 2⁻¹ = 1 by field_simp, one_smul]

/-- Exact C2D-after-D2C inverse for Schur-stable `A_d` and `h > 0`. -/
theorem tustinC2DA_tustinD2CA {h : ℝ} (hh : 0 < h) {A_d : Matrix n n ℝ}
    (hA : A_d.IsSchurStable) : tustinC2DA h (tustinD2CA h A_d) = A_d := by
  have hu := isUnit_one_add_of_isSchurStable hA
  have hdet : IsUnit (A_d + 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hsub : 1 - (h / 2) • tustinD2CA h A_d = (2 : ℝ) • (A_d + 1)⁻¹ := by
    rw [tustinD2CA_def, smul_smul, show (h / 2) * (2 / h) = 1 by field_simp, one_smul]
    calc
      1 - (A_d - 1) * (A_d + 1)⁻¹
        = (A_d + 1) * (A_d + 1)⁻¹ - (A_d - 1) * (A_d + 1)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hdet]
      _ = ((A_d + 1) - (A_d - 1)) * (A_d + 1)⁻¹ := (Matrix.sub_mul _ _ _).symm
      _ = (2 : ℝ) • (A_d + 1)⁻¹ := by
          rw [show (A_d + 1) - (A_d - 1) = (2 : ℝ) • (1 : Matrix n n ℝ) by rw [two_smul]; abel,
            Matrix.smul_mul, Matrix.one_mul]
  have hadd : 1 + (h / 2) • tustinD2CA h A_d = (2 : ℝ) • (A_d * (A_d + 1)⁻¹) := by
    rw [tustinD2CA_def, smul_smul, show (h / 2) * (2 / h) = 1 by field_simp, one_smul]
    calc
      1 + (A_d - 1) * (A_d + 1)⁻¹
        = (A_d + 1) * (A_d + 1)⁻¹ + (A_d - 1) * (A_d + 1)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hdet]
      _ = ((A_d + 1) + (A_d - 1)) * (A_d + 1)⁻¹ := (Matrix.add_mul _ _ _).symm
      _ = (2 : ℝ) • (A_d * (A_d + 1)⁻¹) := by
          rw [show (A_d + 1) + (A_d - 1) = (2 : ℝ) • A_d by rw [two_smul]; abel, Matrix.smul_mul]
  have hinv : (1 - (h / 2) • tustinD2CA h A_d)⁻¹ = (2⁻¹ : ℝ) • (A_d + 1) := by
    rw [hsub]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
      Matrix.nonsing_inv_mul _ hdet]
  rw [tustinC2DA_def, hadd, hinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ two_ne_zero, one_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
    Matrix.mul_one]

/-- Exact D2C-after-C2D inverse for `(B, C, D)` under Hurwitz-stable `A_c` and `h > 0`. -/
theorem tustinD2C_tustinC2D_BCD {h : ℝ} (hh : 0 < h) {A_c : Matrix n n ℝ}
    (hA : A_c.IsHurwitzStable) (B_c : Matrix n m ℝ) (C_c : Matrix p n ℝ) (D_c : Matrix p m ℝ) :
    tustinD2CB h (tustinC2DA h A_c) (tustinC2DB h A_c B_c) = B_c ∧
      tustinD2CC h (tustinC2DA h A_c) (tustinC2DC h A_c C_c) = C_c ∧
      tustinD2CD (tustinC2DA h A_c) (tustinC2DB h A_c B_c) (tustinC2DC h A_c C_c)
        (tustinC2DD h A_c B_c C_c D_c) = D_c := by
  have hu := isUnit_one_sub_smul_of_isHurwitzStable hh hA
  have hdet : IsUnit (1 - (h / 2) • A_c).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hsqrt : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [tustinD2CB_def, tustinC2DB_def, inv_tustinC2DA_add_one hu, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
      show (2 / Real.sqrt h) * 2⁻¹ * Real.sqrt h = 1 by field_simp, one_smul]
  · rw [tustinD2CC_def, tustinC2DC_def, inv_tustinC2DA_add_one hu, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one,
      show (2 / Real.sqrt h) * Real.sqrt h * 2⁻¹ = 1 by field_simp, one_smul]
  · rw [tustinD2CD_def, tustinC2DD_def, tustinC2DC_def, tustinC2DB_def, inv_tustinC2DA_add_one hu]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hprod : C_c * (1 - (h / 2) • A_c)⁻¹ * (1 - (h / 2) • A_c) *
        ((1 - (h / 2) • A_c)⁻¹ * B_c) = C_c * (1 - (h / 2) • A_c)⁻¹ * B_c := by
      rw [Matrix.mul_assoc C_c, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, ← Matrix.mul_assoc]
    rw [hprod, show Real.sqrt h * (2⁻¹ * Real.sqrt h) = h / 2 by
      linarith [Real.mul_self_sqrt hh.le], add_sub_cancel_right]

/-- **Tustin D2C stability theorem**: if `A_d` is Schur stable and `h > 0`, then
`tustinD2CA h A_d` is Hurwitz stable. -/
theorem isHurwitzStable_tustinD2CA {h : ℝ} (hh : 0 < h) {A_d : Matrix n n ℝ}
    (hA : A_d.IsSchurStable) : (tustinD2CA h A_d).IsHurwitzStable := by
  have hu := isUnit_one_add_of_isSchurStable hA
  have hdet : IsUnit (A_d + 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro lam v hv heig
  set Ac : Matrix n n ℂ := Complex.ofRealHom.mapMatrix A_d
  set Ninv : Matrix n n ℂ := Complex.ofRealHom.mapMatrix (A_d + 1)⁻¹
  set u : n → ℂ := Ninv *ᵥ v
  have hN_mul : (Ac + 1) * Ninv = 1 := by
    have hm := congrArg Complex.ofRealHom.mapMatrix (Matrix.mul_nonsing_inv (A_d + 1) hdet)
    rwa [map_mul, map_add, map_one] at hm
  have hvu : (Ac + 1) *ᵥ u = v := by rw [Matrix.mulVec_mulVec, hN_mul, Matrix.one_mulVec]
  have hu_ne : u ≠ 0 := fun hu0 ↦ hv (by rw [← hvu, hu0, Matrix.mulVec_zero])
  have hmap : Complex.ofRealHom.mapMatrix (tustinD2CA h A_d) =
      ((2 / h : ℝ) : ℂ) • ((Ac - 1) * Ninv) := by
    rw [tustinD2CA_def, mapMatrix_smul_real, map_mul, map_sub, map_one]
  change Complex.ofRealHom.mapMatrix (tustinD2CA h A_d) *ᵥ v = lam • v at heig
  rw [hmap, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at heig
  set w : ℂ := ((h / 2 : ℝ) : ℂ) * lam
  have heq : (Ac - 1) *ᵥ u = w • ((Ac + 1) *ᵥ u) := by
    have hmul := congrArg (((h / 2 : ℝ) : ℂ) • ·) heig
    rw [smul_smul, ← Complex.ofReal_mul, show (h / 2) * (2 / h) = 1 by field_simp,
      Complex.ofReal_one, one_smul, smul_smul] at hmul
    simpa only [u, w, hvu] using hmul
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, smul_add] at heq
  have hlin : (1 - w) • (Ac *ᵥ u) = (1 + w) • u := by
    ext i
    have hi := congrFun heq i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  have h1w : 1 - w ≠ 0 := by
    intro h0
    have hw1 : w = 1 := (sub_eq_zero.mp h0).symm
    rw [h0, zero_smul, hw1] at hlin
    have h2u : (2 : ℂ) • u = 0 := by
      simpa [show (1 : ℂ) + 1 = 2 by norm_num] using hlin.symm
    exact hu_ne ((smul_eq_zero.mp h2u).resolve_left two_ne_zero)
  have heigA : Ac *ᵥ u = ((1 + w) / (1 - w)) • u := by
    have hmul := congrArg ((1 - w)⁻¹ • ·) hlin
    rw [smul_smul, inv_mul_cancel₀ h1w, one_smul, smul_smul, inv_mul_eq_div] at hmul
    exact hmul
  have hspec : (1 + w) / (1 - w) ∈ spectrum ℂ (A_d.map Complex.ofRealHom) :=
    mem_spectrum_of_eigenvector hu_ne heigA
  have hnorm := (Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA) _ hspec
  have hwre : (h / 2) * lam.re < 0 := by
    simpa [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using
      (norm_cayley_lt_one_iff h1w).mp hnorm
  nlinarith

/-- **Tustin C2D stability theorem**: if `A_c` is Hurwitz stable and `h > 0`, then
`tustinC2DA h A_c` is Schur stable. -/
theorem isSchurStable_tustinC2DA {h : ℝ} (hh : 0 < h) {A_c : Matrix n n ℝ}
    (hA : A_c.IsHurwitzStable) : (tustinC2DA h A_c).IsSchurStable := by
  have hu := isUnit_one_sub_smul_of_isHurwitzStable hh hA
  have hdet : IsUnit (1 - (h / 2) • A_c).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ
  obtain ⟨v, hv, heig⟩ := exists_eigenvector_of_mem_spectrum hμ
  set Ac : Matrix n n ℂ := Complex.ofRealHom.mapMatrix A_c
  set M : Matrix n n ℂ := 1 - ((h / 2 : ℝ) : ℂ) • Ac
  set Minv : Matrix n n ℂ := Complex.ofRealHom.mapMatrix (1 - (h / 2) • A_c)⁻¹
  set u : n → ℂ := Minv *ᵥ v
  have hM_mul : M * Minv = 1 := by
    have hm := congrArg Complex.ofRealHom.mapMatrix
      (Matrix.mul_nonsing_inv (1 - (h / 2) • A_c) hdet)
    rwa [map_mul, map_sub, map_one, mapMatrix_smul_real] at hm
  have hvu : M *ᵥ u = v := by rw [Matrix.mulVec_mulVec, hM_mul, Matrix.one_mulVec]
  have hu_ne : u ≠ 0 := fun hu0 ↦ hv (by rw [← hvu, hu0, Matrix.mulVec_zero])
  have hmap : Complex.ofRealHom.mapMatrix (tustinC2DA h A_c) =
      (1 + ((h / 2 : ℝ) : ℂ) • Ac) * Minv := by
    rw [tustinC2DA_def, map_mul, map_add, map_one, mapMatrix_smul_real]
  change Complex.ofRealHom.mapMatrix (tustinC2DA h A_c) *ᵥ v = μ • v at heig
  rw [hmap, ← Matrix.mulVec_mulVec] at heig
  have heq : (1 + ((h / 2 : ℝ) : ℂ) • Ac) *ᵥ u = μ • (M *ᵥ u) := by
    simpa only [u, hvu] using heig
  have hlin : (((h / 2 : ℝ) : ℂ) * (μ + 1)) • (Ac *ᵥ u) = (μ - 1) • u := by
    ext i
    have hi := congrFun heq i
    simp only [M, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  have hμ1 : μ + 1 ≠ 0 := by
    intro h0
    have hμneg : μ = -1 := eq_neg_of_add_eq_zero_left h0
    rw [h0, mul_zero, zero_smul, hμneg] at hlin
    have h2u : (-2 : ℂ) • u = 0 := by
      simpa [show (-1 : ℂ) - 1 = -2 by norm_num] using hlin.symm
    exact hu_ne ((smul_eq_zero.mp h2u).resolve_left (by norm_num))
  have hc_ne : ((h / 2 : ℝ) : ℂ) * (μ + 1) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hμ1
  have heigA : Ac *ᵥ u = (((2 / h : ℝ) : ℂ) * ((μ - 1) / (μ + 1))) • u := by
    have hmul := congrArg ((((h / 2 : ℝ) : ℂ) * (μ + 1))⁻¹ • ·) hlin
    rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul, smul_smul] at hmul
    rw [hmul]; congr 1
    push_cast
    rw [mul_inv, inv_div]
    ring
  have hre := (Matrix.isHurwitzStable_iff_forall_eigenvector A_c).mp hA _ u hu_ne heigA
  have hre' : (2 / h) * ((μ - 1) / (μ + 1)).re < 0 := by
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hre
  have hpos : (0 : ℝ) < 2 / h := by positivity
  exact (re_invCayley_lt_zero_iff hμ1).mp (by nlinarith)

end Tustin

/-! ### 2. Section III.A: Lyapunov Gramians, State Transformations, and Algorithm 2 -/

section LyapunovAndTransform

variable {n m p : Type*} [Fintype n]

/-- Continuous-time controllability Lyapunov equation `A * P + P * Aᵀ + B * Bᵀ = 0` has a unique
solution `P = infiniteControllabilityGramian A B`, which is positive definite iff `(A, B)` is
controllable. -/
theorem controllabilityGramian_lyapunov_existsUnique [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    (∃! P : Matrix n n ℝ, A * P + P * Aᵀ + B * Bᵀ = 0) ∧
      A * infiniteControllabilityGramian A B + infiniteControllabilityGramian A B * Aᵀ +
        B * Bᵀ = 0 ∧
      ((infiniteControllabilityGramian A B).PosDef ↔ A.IsControllable B) := by
  have hlyap : A * infiniteControllabilityGramian A B +
      infiniteControllabilityGramian A B * Aᵀ + B * Bᵀ = 0 := by
    rw [hA.mul_infiniteControllabilityGramian_add_mul_transpose B, neg_add_cancel]
  refine ⟨⟨infiniteControllabilityGramian A B, hlyap, fun P hP ↦ ?_⟩, hlyap,
    hA.posDef_infiniteControllabilityGramian_iff B⟩
  exact hA.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq
    (eq_neg_of_add_eq_zero_left hP)

/-- Continuous-time observability Lyapunov equation `Q * A + Aᵀ * Q + Cᵀ * C = 0` has a unique
solution `Q = infiniteObservabilityGramian A C`, which is positive definite iff `(A, C)` is
observable. -/
theorem observabilityGramian_lyapunov_existsUnique [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (C : Matrix p n ℝ) :
    (∃! Q : Matrix n n ℝ, Q * A + Aᵀ * Q + Cᵀ * C = 0) ∧
      infiniteObservabilityGramian A C * A + Aᵀ * infiniteObservabilityGramian A C +
        Cᵀ * C = 0 ∧
      ((infiniteObservabilityGramian A C).PosDef ↔ A.IsObservable C) := by
  have hlyap : infiniteObservabilityGramian A C * A +
      Aᵀ * infiniteObservabilityGramian A C + Cᵀ * C = 0 := by
    rw [add_comm (infiniteObservabilityGramian A C * A),
      hA.transpose_mul_infiniteObservabilityGramian_add_mul C, neg_add_cancel]
  refine ⟨⟨infiniteObservabilityGramian A C, hlyap, fun Q hQ ↦ ?_⟩, hlyap,
    hA.posDef_infiniteObservabilityGramian_iff C⟩
  exact hA.eq_infiniteObservabilityGramian_of_transpose_mul_add_mul_eq
    (eq_neg_of_add_eq_zero_left (by rwa [add_comm (Aᵀ * Q)]))

/-- Transformed state matrix `Ã = T⁻¹ A T` under coordinate change `x = T x̃`. -/
def transformedA [DecidableEq n] (T A : Matrix n n ℝ) : Matrix n n ℝ := T⁻¹ * A * T

theorem transformedA_def [DecidableEq n] (T A : Matrix n n ℝ) :
    transformedA T A = T⁻¹ * A * T := by rfl

/-- Transformed input matrix `B̃ = T⁻¹ B` under coordinate change `x = T x̃`. -/
def transformedB [DecidableEq n] (T : Matrix n n ℝ) (B : Matrix n m ℝ) : Matrix n m ℝ := T⁻¹ * B

theorem transformedB_def [DecidableEq n] (T : Matrix n n ℝ) (B : Matrix n m ℝ) :
    transformedB T B = T⁻¹ * B := by rfl

/-- Transformed output matrix `C̃ = C T` under coordinate change `x = T x̃`. -/
def transformedC (T : Matrix n n ℝ) (C : Matrix p n ℝ) : Matrix p n ℝ := C * T

theorem transformedC_def (T : Matrix n n ℝ) (C : Matrix p n ℝ) :
    transformedC T C = C * T := by rfl

/-- Transformed controllability Gramian `P̃ = T⁻¹ P (T⁻¹)ᵀ` under `x = T x̃`. -/
def transformedCtrlGramian [DecidableEq n] (T P : Matrix n n ℝ) : Matrix n n ℝ :=
  T⁻¹ * P * (T⁻¹)ᵀ

theorem transformedCtrlGramian_def [DecidableEq n] (T P : Matrix n n ℝ) :
    transformedCtrlGramian T P = T⁻¹ * P * (T⁻¹)ᵀ := by rfl

/-- Transformed observability Gramian `Q̃ = Tᵀ Q T` under `x = T x̃`. -/
def transformedObsGramian (T Q : Matrix n n ℝ) : Matrix n n ℝ := Tᵀ * Q * T

theorem transformedObsGramian_def (T Q : Matrix n n ℝ) :
    transformedObsGramian T Q = Tᵀ * Q * T := by rfl

/-- State transformation preserves the controllability Lyapunov equation:
`Ã P̃ + P̃ Ãᵀ + B̃ B̃ᵀ = 0`. -/
theorem transformedCtrlGramian_lyapunov [DecidableEq n] [Fintype m] {T A P : Matrix n n ℝ}
    {B : Matrix n m ℝ} (hT : IsUnit T) (hLyap : A * P + P * Aᵀ + B * Bᵀ = 0) :
    transformedA T A * transformedCtrlGramian T P +
      transformedCtrlGramian T P * (transformedA T A)ᵀ +
      transformedB T B * (transformedB T B)ᵀ = 0 := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hTT : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hdet
  have hTT_tr : (T⁻¹)ᵀ * Tᵀ = 1 := by rw [← Matrix.transpose_mul, hTT, Matrix.transpose_one]
  rw [transformedA_def, transformedCtrlGramian_def, transformedB_def]
  have h1 : (T⁻¹ * A * T) * (T⁻¹ * P * (T⁻¹)ᵀ) = T⁻¹ * (A * P) * (T⁻¹)ᵀ := by
    calc
      (T⁻¹ * A * T) * (T⁻¹ * P * (T⁻¹)ᵀ)
        = T⁻¹ * A * (T * T⁻¹) * P * (T⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = T⁻¹ * (A * P) * (T⁻¹)ᵀ := by rw [hTT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h2 : (T⁻¹ * P * (T⁻¹)ᵀ) * (T⁻¹ * A * T)ᵀ = T⁻¹ * (P * Aᵀ) * (T⁻¹)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul]
    calc
      T⁻¹ * P * (T⁻¹)ᵀ * (Tᵀ * (Aᵀ * (T⁻¹)ᵀ))
        = T⁻¹ * P * ((T⁻¹)ᵀ * Tᵀ) * Aᵀ * (T⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = T⁻¹ * (P * Aᵀ) * (T⁻¹)ᵀ := by rw [hTT_tr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h3 : (T⁻¹ * B) * (T⁻¹ * B)ᵀ = T⁻¹ * (B * Bᵀ) * (T⁻¹)ᵀ := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [h1, h2, h3, ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add,
    hLyap, Matrix.mul_zero, Matrix.zero_mul]

/-- State transformation preserves the observability Lyapunov equation:
`Q̃ Ã + Ãᵀ Q̃ + C̃ᵀ C̃ = 0`. -/
theorem transformedObsGramian_lyapunov [DecidableEq n] [Fintype p] {T A Q : Matrix n n ℝ}
    {C : Matrix p n ℝ} (hT : IsUnit T) (hLyap : Q * A + Aᵀ * Q + Cᵀ * C = 0) :
    transformedObsGramian T Q * transformedA T A +
      (transformedA T A)ᵀ * transformedObsGramian T Q +
      (transformedC T C)ᵀ * transformedC T C = 0 := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hTT : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hdet
  have hTT_tr : (T⁻¹)ᵀ * Tᵀ = 1 := by rw [← Matrix.transpose_mul, hTT, Matrix.transpose_one]
  rw [transformedA_def, transformedObsGramian_def, transformedC_def]
  have h1 : (Tᵀ * Q * T) * (T⁻¹ * A * T) = Tᵀ * (Q * A) * T := by
    calc
      (Tᵀ * Q * T) * (T⁻¹ * A * T)
        = Tᵀ * Q * (T * T⁻¹) * A * T := by simp only [Matrix.mul_assoc]
      _ = Tᵀ * (Q * A) * T := by rw [hTT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h2 : (T⁻¹ * A * T)ᵀ * (Tᵀ * Q * T) = Tᵀ * (Aᵀ * Q) * T := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul]
    calc
      Tᵀ * (Aᵀ * (T⁻¹)ᵀ) * (Tᵀ * Q * T)
        = Tᵀ * Aᵀ * ((T⁻¹)ᵀ * Tᵀ) * Q * T := by simp only [Matrix.mul_assoc]
      _ = Tᵀ * (Aᵀ * Q) * T := by rw [hTT_tr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h3 : (C * T)ᵀ * (C * T) = Tᵀ * (Cᵀ * C) * T := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [h1, h2, h3, ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add,
    hLyap, Matrix.mul_zero, Matrix.zero_mul]

/-- Similarity invariance of the Gramian product (Section III.A):
`P̃ Q̃ = T⁻¹ (P Q) T`. -/
theorem transformedGramian_mul_eq_conj [DecidableEq n] {T P Q : Matrix n n ℝ} (hT : IsUnit T) :
    transformedCtrlGramian T P * transformedObsGramian T Q = T⁻¹ * (P * Q) * T := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hTT_tr : (T⁻¹)ᵀ * Tᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv T hdet, Matrix.transpose_one]
  rw [transformedCtrlGramian_def, transformedObsGramian_def]
  calc
    T⁻¹ * P * (T⁻¹)ᵀ * (Tᵀ * Q * T)
      = T⁻¹ * P * ((T⁻¹)ᵀ * Tᵀ) * Q * T := by simp only [Matrix.mul_assoc]
    _ = T⁻¹ * (P * Q) * T := by rw [hTT_tr, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Balanced diagonalization identity (Section III.A): if `P̃ = Q̃ = diag(σ)`, then
`diag(σ²) = T⁻¹ (P Q) T`. -/
theorem diagonal_sq_eq_conj_of_balanced [DecidableEq n] {T P Q : Matrix n n ℝ} {σ : n → ℝ}
    (hT : IsUnit T) (hP : transformedCtrlGramian T P = diagonal σ)
    (hQ : transformedObsGramian T Q = diagonal σ) :
    diagonal (fun i ↦ σ i ^ 2) = T⁻¹ * (P * Q) * T := by
  calc
    diagonal (fun i ↦ σ i ^ 2)
      = diagonal σ * diagonal σ := by rw [diagonal_mul_diagonal]; congr 1; funext i; ring
    _ = transformedCtrlGramian T P * transformedObsGramian T Q := by rw [hP, hQ]
    _ = T⁻¹ * (P * Q) * T := transformedGramian_mul_eq_conj hT

/-- Left projection matrix `T_l` of corrected square-root Balanced Truncation (Algorithm 2):
compute the ordered thin SVD of `Lᵀ * R` first, then truncate to the leading `r` triplets. -/
def btTruncLeftProj {m_L m_R r : ℕ} (L : Matrix n (Fin m_L) ℝ) (R : Matrix n (Fin m_R) ℝ)
    (hr : r ≤ min m_L m_R) : Matrix (Fin r) n ℝ :=
  btLeftProj L ((canonicalThinSVD (Lᵀ * R)).U.submatrix id (Fin.castLE hr))
    (btHankelSingularValues L R ∘ Fin.castLE hr)

theorem btTruncLeftProj_def {m_L m_R r : ℕ} (L : Matrix n (Fin m_L) ℝ)
    (R : Matrix n (Fin m_R) ℝ) (hr : r ≤ min m_L m_R) :
    btTruncLeftProj L R hr =
      btLeftProj L ((canonicalThinSVD (Lᵀ * R)).U.submatrix id (Fin.castLE hr))
        (btHankelSingularValues L R ∘ Fin.castLE hr) := by rfl

/-- Right projection matrix `T_r` of corrected square-root Balanced Truncation (Algorithm 2):
compute the ordered thin SVD of `Lᵀ * R` first, then truncate to the leading `r` triplets. -/
def btTruncRightProj {m_L m_R r : ℕ} (L : Matrix n (Fin m_L) ℝ) (R : Matrix n (Fin m_R) ℝ)
    (hr : r ≤ min m_L m_R) : Matrix n (Fin r) ℝ :=
  btRightProj R ((canonicalThinSVD (Lᵀ * R)).V.submatrix id (Fin.castLE hr))
    (btHankelSingularValues L R ∘ Fin.castLE hr)

theorem btTruncRightProj_def {m_L m_R r : ℕ} (L : Matrix n (Fin m_L) ℝ)
    (R : Matrix n (Fin m_R) ℝ) (hr : r ≤ min m_L m_R) :
    btTruncRightProj L R hr =
      btRightProj R ((canonicalThinSVD (Lᵀ * R)).V.submatrix id (Fin.castLE hr))
        (btHankelSingularValues L R ∘ Fin.castLE hr) := by rfl

/-- **Biorthogonality and Gramian balancing of corrected Algorithm 2**: whenever the leading `r`
Hankel singular values of `Lᵀ * R` are positive, `T_l * T_r = I_r`,
`T_l (R Rᵀ) T_lᵀ = diag(δ)`, and `T_rᵀ (L Lᵀ) T_r = diag(δ)`. -/
theorem btTrunc_biorthogonal_and_balanced {m_L m_R r : ℕ} (L : Matrix n (Fin m_L) ℝ)
    (R : Matrix n (Fin m_R) ℝ) (hr : r ≤ min m_L m_R)
    (hpos : ∀ i : Fin r, 0 < btHankelSingularValues L R (Fin.castLE hr i)) :
    let δ := btHankelSingularValues L R ∘ Fin.castLE hr
    btTruncLeftProj L R hr * btTruncRightProj L R hr = 1 ∧
      btTruncLeftProj L R hr * (R * Rᵀ) * (btTruncLeftProj L R hr)ᵀ = diagonal δ ∧
      (btTruncRightProj L R hr)ᵀ * (L * Lᵀ) * btTruncRightProj L R hr = diagonal δ := by
  have hSVD : (canonicalThinSVD (Lᵀ * R)).IsCompactSVD (Lᵀ * R) :=
    ((CompactSVD.isOrderedThinSVD_iff _ _).mp (isOrderedThinSVD_canonicalThinSVD (Lᵀ * R))).1
  have ⟨hU, _, hMZ, hMU⟩ := hSVD.submatrix_truncation hr
  have hδ : btHankelSingularValues L R ∘ Fin.castLE hr =
      (canonicalThinSVD (Lᵀ * R)).s ∘ Fin.castLE hr := by
    funext i; exact btHankelSingularValues_apply L R (Fin.castLE hr i)
  have hpos' : ∀ i : Fin r, 0 < ((canonicalThinSVD (Lᵀ * R)).s ∘ Fin.castLE hr) i := by
    intro i; simpa only [Function.comp_apply, ← btHankelSingularValues_apply] using hpos i
  refine ⟨?_, ?_, ?_⟩
  · rw [btTruncLeftProj_def, btTruncRightProj_def, hδ]
    exact btLeftProj_mul_btRightProj_of_mul_eq hU hMZ hpos'
  · rw [btTruncLeftProj_def, hδ]
    exact btLeftProj_mul_gramian_mul_transpose hU hMZ hMU hpos'
  · rw [btTruncRightProj_def, hδ]
    exact transpose_btRightProj_mul_gramian_mul hU hMZ hpos'

/-- **Full-order exact balancing (`r = d`)**: for square-root factors of `P, Q : Matrix (Fin d) _`,
when all `d` Hankel singular values are positive, `T_r` is invertible with `T_r⁻¹ = T_l` and
simultaneously diagonalizes `P` and `Q` to `diag(δ)`. -/
theorem btTrunc_full_isUnit_and_balanced {d : ℕ} {P Q L R : Matrix (Fin d) (Fin d) ℝ}
    (hP : P = R * Rᵀ) (hQ : Q = L * Lᵀ)
    (hpos : ∀ i : Fin d,
      0 < btHankelSingularValues L R (Fin.castLE (le_of_eq (min_self d).symm) i)) :
    let hr : d ≤ min d d := le_of_eq (min_self d).symm
    let T_l := btTruncLeftProj L R hr
    let T_r := btTruncRightProj L R hr
    let δ := btHankelSingularValues L R ∘ Fin.castLE hr
    IsUnit T_r ∧ T_l = T_r⁻¹ ∧ T_r⁻¹ * P * (T_r⁻¹)ᵀ = diagonal δ ∧
      T_rᵀ * Q * T_r = diagonal δ := by
  intro hr T_l T_r δ
  have hSVD : (canonicalThinSVD (Lᵀ * R)).IsCompactSVD (Lᵀ * R) :=
    ((CompactSVD.isOrderedThinSVD_iff _ _).mp (isOrderedThinSVD_canonicalThinSVD (Lᵀ * R))).1
  have ⟨hU, _, hMZ, hMU⟩ := hSVD.submatrix_truncation hr
  have hpos' : ∀ i : Fin d, 0 < ((canonicalThinSVD (Lᵀ * R)).s ∘ Fin.castLE hr) i := by
    intro i; simpa only [Function.comp_apply, ← btHankelSingularValues_apply] using hpos i
  simpa only [T_l, T_r, δ, btTruncLeftProj_def, btTruncRightProj_def,
    btHankelSingularValues_def] using
    isUnit_and_inv_btRightProj_full hP hQ hU hMZ hMU hpos'

/-- **Stability preservation for corrected Algorithm 2 (Pernebo–Silverman)**: under Hurwitz
stability of `A`, Gramian factorizations `P = R Rᵀ` and `Q = L Lᵀ`, positive retained Hankel
singular values, and a spectral gap at truncation order `r`, the reduced model
`(btReducedA T_l A T_r, btReducedB T_l B, btReducedC C T_r)` is Hurwitz stable and balanced with
both infinite-horizon Gramians equal to `diag(δ)`. -/
theorem btTrunc_preserves_stability_and_gramians [DecidableEq n] [Fintype m] [Fintype p]
    {m_L m_R r : ℕ} {A P Q : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {L : Matrix n (Fin m_L) ℝ} {R : Matrix n (Fin m_R) ℝ}
    (hA : A.IsHurwitzStable) (hP : P = R * Rᵀ) (hQ : Q = L * Lᵀ)
    (hLyapP : A * P + P * Aᵀ + B * Bᵀ = 0) (hLyapQ : Q * A + Aᵀ * Q + Cᵀ * C = 0)
    (hr : r ≤ min m_L m_R)
    (hpos : ∀ i : Fin r, 0 < btHankelSingularValues L R (Fin.castLE hr i))
    (hgap : ∀ (i : Fin r) (j : Fin (min m_L m_R)), r ≤ (j : ℕ) →
      btHankelSingularValues L R (Fin.castLE hr i) ≠ btHankelSingularValues L R j) :
    let T_l := btTruncLeftProj L R hr
    let T_r := btTruncRightProj L R hr
    let δ := btHankelSingularValues L R ∘ Fin.castLE hr
    (btReducedA T_l A T_r).IsHurwitzStable ∧
      infiniteControllabilityGramian (btReducedA T_l A T_r) (btReducedB T_l B) = diagonal δ ∧
      infiniteObservabilityGramian (btReducedA T_l A T_r) (btReducedC C T_r) = diagonal δ := by
  have hSVD : (canonicalThinSVD (Lᵀ * R)).IsCompactSVD (Lᵀ * R) :=
    ((CompactSVD.isOrderedThinSVD_iff _ _).mp (isOrderedThinSVD_canonicalThinSVD (Lᵀ * R))).1
  have hLyapP' : A * P + P * Aᵀ = -(B * Bᵀ) := eq_neg_of_add_eq_zero_left hLyapP
  have hLyapQ' : Aᵀ * Q + Q * A = -(Cᵀ * C) :=
    eq_neg_of_add_eq_zero_left (by rwa [add_comm (Aᵀ * Q)])
  have hpos' : ∀ i : Fin r, 0 < (canonicalThinSVD (Lᵀ * R)).s (Fin.castLE hr i) := by
    intro i; simpa only [btHankelSingularValues_apply] using hpos i
  have hgap' : ∀ (i : Fin r) (j : Fin (min m_L m_R)), r ≤ (j : ℕ) →
      (canonicalThinSVD (Lᵀ * R)).s (Fin.castLE hr i) ≠ (canonicalThinSVD (Lᵀ * R)).s j := by
    intro i j hij; simpa only [btHankelSingularValues_apply] using hgap i j hij
  simpa only [btTruncLeftProj_def, btTruncRightProj_def, btHankelSingularValues_def] using
    hA.btReducedA_of_spectral_gap hP hQ hLyapP' hLyapQ' hSVD hr hpos' hgap'

/-- Literal Algorithm 2 line 275 product `L[:, 1:r]ᵀ R[:, 1:r]` obtained by slicing columns of `L`
and `R` prior to computing the SVD. -/
def alg2LiteralSVDProduct {m_L m_R r : ℕ} (hL : r ≤ m_L) (hR : r ≤ m_R)
    (L : Matrix n (Fin m_L) ℝ) (R : Matrix n (Fin m_R) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (L.submatrix id (Fin.castLE hL))ᵀ * (R.submatrix id (Fin.castLE hR))

theorem alg2LiteralSVDProduct_def {m_L m_R r : ℕ} (hL : r ≤ m_L) (hR : r ≤ m_R)
    (L : Matrix n (Fin m_L) ℝ) (R : Matrix n (Fin m_R) ℝ) :
    alg2LiteralSVDProduct hL hR L R =
      (L.submatrix id (Fin.castLE hL))ᵀ * (R.submatrix id (Fin.castLE hR)) := by rfl

/-- **Erratum counterexample for Algorithm 2 line 275 (pre-SVD column slicing)**:
on `Fin 2` with Hurwitz-stable `A = -I₂`, positive-definite Lyapunov Gramians `P = R Rᵀ` and
`Q = L Lᵀ`, and truncation order `r = 1`, slicing columns before the SVD produces
`alg2LiteralSVDProduct = 0` (losing all nonzero Hankel singular values so `Σ^{-1/2}` is singular),
whereas the full thin SVD of `Lᵀ R` has positive Hankel singular value `2` and yields valid
biorthogonal balanced truncation projectors `T_l * T_r = I₁`. -/
theorem alg2Literal_slice_before_svd_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -1
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2 * Real.sqrt 2, Real.sqrt 2]
    let C : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![Real.sqrt 2, Real.sqrt 2]
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (2 : ℝ) else if i = 1 ∧ j = 0 then 1 else 0
    let P : Matrix (Fin 2) (Fin 2) ℝ := R * Rᵀ
    let Q : Matrix (Fin 2) (Fin 2) ℝ := L * Lᵀ
    let h1 : 1 ≤ 2 := by omega
    let h1m : 1 ≤ min 2 2 := by omega
    A.IsHurwitzStable ∧ P.PosDef ∧ Q.PosDef ∧
      A * P + P * Aᵀ + B * Bᵀ = 0 ∧ Q * A + Aᵀ * Q + Cᵀ * C = 0 ∧
      alg2LiteralSVDProduct h1 h1 L R = 0 ∧
      btHankelSingularValues L R ⟨0, by decide⟩ = 2 ∧
      btTruncLeftProj L R h1m * btTruncRightProj L R h1m = 1 := by
  intro A B C L R P Q h1 h1m
  have hA : A.IsHurwitzStable := Matrix.isHurwitzStable_neg_one
  have hP_eq : P = diagonal ![4, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, R, Matrix.mul_apply]; norm_num
  have hQ_eq : Q = 1 := by simp [Q, L]
  have hP_pd : P.PosDef := by
    rw [hP_eq, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hQ_pd : Q.PosDef := by rw [hQ_eq]; exact Matrix.PosDef.one
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hLyapP : A * P + P * Aᵀ + B * Bᵀ = 0 := by
    rw [hP_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> nlinarith
  have hLyapQ : Q * A + Aᵀ * Q + Cᵀ * C = 0 := by
    rw [hQ_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, C] <;> nlinarith
  have hlit : alg2LiteralSVDProduct h1 h1 L R = 0 := by
    rw [alg2LiteralSVDProduct_def]
    ext i j; fin_cases i; fin_cases j; simp [L, R, Matrix.mul_apply]
  let D : CompactSVD 2 2 (min 2 2) :=
    ⟨Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0,
     fun i ↦ if i.1 = 0 then (2 : ℝ) else 1,
     Matrix.of fun i j ↦ if i.1 + j.1 = 1 then (1 : ℝ) else 0⟩
  have huniv : (Finset.univ : Finset (Fin (min 2 2))) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    decide
  have hD : D.IsOrderedThinSVD (Lᵀ * R) := by
    rw [CompactSVD.isOrderedThinSVD_iff, CompactSVD.isCompactSVD_iff]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]
    · intro i; fin_cases i <;> simp [D]
    · ext i j
      rw [CompactSVD.eval_apply, huniv]
      fin_cases i <;> fin_cases j <;> simp [D, L, R]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [D]
  have hs_eq : btHankelSingularValues L R = D.s := by
    rw [btHankelSingularValues_def]
    exact (isOrderedThinSVD_canonicalThinSVD (Lᵀ * R)).singularValues_unique hD
  have hs0 : btHankelSingularValues L R ⟨0, by decide⟩ = 2 := by rw [hs_eq]; simp [D]
  have hpos : ∀ i : Fin 1, 0 < btHankelSingularValues L R (Fin.castLE h1m i) := by
    intro i; fin_cases i
    change 0 < btHankelSingularValues L R ⟨0, by decide⟩
    rw [hs0]; norm_num
  exact ⟨hA, hP_pd, hQ_pd, hLyapP, hLyapQ, hlit, hs0,
    (btTrunc_biorthogonal_and_balanced L R h1m hpos).1⟩

end LyapunovAndTransform

/-! ### 3. Section III.B: LQG Algebraic Riccati Equations, Sharpness, and LQG-BT -/

section LQGBalancedTruncation

open scoped MatrixOrder

variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]

/-- Section III.B filter LQG algebraic Riccati equation (line 285):
`P` is symmetric and `A P + P Aᵀ - P Cᵀ C P + B Bᵀ = 0`. -/
def IsLQGFilterARE (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (P : Matrix n n ℝ) : Prop :=
  P.IsSymm ∧ A * P + P * Aᵀ - P * Cᵀ * C * P + B * Bᵀ = 0

theorem isLQGFilterARE_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (P : Matrix n n ℝ) :
    IsLQGFilterARE A B C P = (P.IsSymm ∧ A * P + P * Aᵀ - P * Cᵀ * C * P + B * Bᵀ = 0) := by rfl

@[simp, grind =]
theorem isLQGFilterARE_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {P : Matrix n n ℝ} :
    IsLQGFilterARE A B C P ↔ P.IsSymm ∧ A * P + P * Aᵀ - P * Cᵀ * C * P + B * Bᵀ = 0 := by
  exact Iff.rfl

/-- Section III.B control LQG algebraic Riccati equation (line 286):
`Q` is symmetric and `Aᵀ Q + Q A - Q B R⁻¹ Bᵀ Q + Cᵀ C = 0`. -/
def IsLQGControlARE [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (R : Matrix m m ℝ) (Q : Matrix n n ℝ) : Prop :=
  IsContinuousARE A B R (Cᵀ * C) Q

theorem isLQGControlARE_def [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (R : Matrix m m ℝ) (Q : Matrix n n ℝ) :
    IsLQGControlARE A B C R Q = IsContinuousARE A B R (Cᵀ * C) Q := by rfl

@[simp, grind =]
theorem isLQGControlARE_iff [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {R : Matrix m m ℝ} {Q : Matrix n n ℝ} :
    IsLQGControlARE A B C R Q ↔
      Q.IsSymm ∧ Aᵀ * Q + Q * A - Q * B * R⁻¹ * Bᵀ * Q + Cᵀ * C = 0 := by
  rw [isLQGControlARE_def, Matrix.isContinuousARE_iff, Matrix.careResidual_def]

/-- Under continuous stabilizability of `(A, B)`, continuous detectability of `(A, C)`, and
`R.PosDef`, the control LQG ARE has a unique positive-semidefinite stabilizing solution `Q`
(closed-loop `A - B R⁻¹ Bᵀ Q` Hurwitz stable). -/
theorem existsUnique_stabilizing_lqgControlARE [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hstab : IsContinuousStabilizable A B) (hdet : IsContinuousDetectable A C) :
    ∃! Q : Matrix n n ℝ,
      Q.PosSemidef ∧ IsLQGControlARE A B C R Q ∧
        (A - B * R⁻¹ * Bᵀ * Q).IsHurwitzStable := by
  have hcl : ∀ Q : Matrix n n ℝ,
      careClosedLoop A B R Q = A - B * R⁻¹ * Bᵀ * Q := fun Q ↦ by
    rw [Matrix.careClosedLoop_def, Matrix.careGain_def]; simp only [Matrix.mul_assoc]
  simpa only [Matrix.isStabilizingCARE_iff, ← isLQGControlARE_def, hcl, and_assoc] using
    Matrix.existsUnique_isStabilizingCARE_of_isContinuousStabilizable hR hstab hdet

/-- Under continuous stabilizability of `(A, B)` and continuous detectability of `(A, C)`, the
filter LQG ARE has a unique positive-semidefinite stabilizing solution `P`
(filter error matrix `A - P Cᵀ C` Hurwitz stable). -/
theorem existsUnique_stabilizing_lqgFilterARE [DecidableEq n] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C : Matrix p n ℝ} (hstab : IsContinuousStabilizable A B)
    (hdet : IsContinuousDetectable A C) :
    ∃! P : Matrix n n ℝ,
      P.PosSemidef ∧ IsLQGFilterARE A B C P ∧ (A - P * Cᵀ * C).IsHurwitzStable := by
  classical
  have hstab' : IsContinuousStabilizable Aᵀ Cᵀ :=
    Matrix.isContinuousDetectable_iff_isContinuousStabilizable_transpose.mp hdet
  have hdet' : IsContinuousDetectable Aᵀ Bᵀ :=
    Matrix.isContinuousStabilizable_iff_isContinuousDetectable_transpose.mp hstab
  have h1 : (1 : Matrix p p ℝ).PosDef := Matrix.PosDef.one
  have h1inv : (1 : Matrix p p ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hres : ∀ P : Matrix n n ℝ,
      careResidual Aᵀ Cᵀ (1 : Matrix p p ℝ)⁻¹ (Bᵀᵀ * Bᵀ) P =
        A * P + P * Aᵀ - P * Cᵀ * C * P + B * Bᵀ := fun P ↦ by
    simp only [Matrix.careResidual_def, h1inv, Matrix.transpose_transpose, Matrix.mul_one]
  have hcl : ∀ P : Matrix n n ℝ, P.IsSymm →
      (careClosedLoop Aᵀ Cᵀ (1 : Matrix p p ℝ) P)ᵀ = A - P * Cᵀ * C := fun P hP ↦ by
    simp only [Matrix.careClosedLoop_def, Matrix.careGain_def, h1inv, Matrix.one_mul,
      Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq,
      Matrix.mul_assoc]
  obtain ⟨Pstar, ⟨hP_psd, hP_stab⟩, huniq⟩ :=
    Matrix.existsUnique_isStabilizingCARE_of_isContinuousStabilizable h1 hstab' hdet'
  have ⟨hP_care, hP_hurw⟩ := Matrix.isStabilizingCARE_iff.mp hP_stab
  have ⟨hP_symm, hP_res⟩ := Matrix.isContinuousARE_iff.mp hP_care
  refine ⟨Pstar, ⟨hP_psd, ⟨hP_symm, by rwa [hres] at hP_res⟩, ?_⟩, ?_⟩
  · have htr := (Matrix.isHurwitzStable_transpose_iff _).mpr hP_hurw
    rwa [hcl Pstar hP_symm] at htr
  · intro P ⟨hpsd, ⟨hsymm, heq⟩, hhurw⟩
    refine huniq P ⟨hpsd, Matrix.isStabilizingCARE_iff.mpr ⟨Matrix.isContinuousARE_iff.mpr
      ⟨hsymm, by rw [hres]; exact heq⟩, ?_⟩⟩
    rw [← Matrix.isHurwitzStable_transpose_iff, hcl P hsymm]
    exact hhurw

/-- **Control LQG ARE strict positive definiteness**: under `R.PosDef`, continuous stabilizability
of `(A, B)`, and Kalman observability of `(A, C)`, there is a unique positive-definite solution `Q`
to the control LQG ARE, and it is automatically stabilizing. -/
theorem existsUnique_posDef_lqgControlARE_of_isObservable [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hstab : IsContinuousStabilizable A B) (hobs : IsObservable A C) :
    (∃! Q : Matrix n n ℝ, Q.PosDef ∧ IsLQGControlARE A B C R Q) ∧
      ∀ Q : Matrix n n ℝ, Q.PosDef → IsLQGControlARE A B C R Q →
        (A - B * R⁻¹ * Bᵀ * Q).IsHurwitzStable := by
  obtain ⟨huniq, hstab_all⟩ :=
    Matrix.existsUnique_posDef_isContinuousARE_of_isObservable hR hstab hobs
  refine ⟨by simpa only [← isLQGControlARE_def] using huniq, fun Q hQ hcare ↦ ?_⟩
  have hcl := (Matrix.isStabilizingCARE_iff.mp (hstab_all Q hQ hcare)).2
  simpa only [Matrix.careClosedLoop_def, Matrix.careGain_def, Matrix.mul_assoc] using hcl

/-- **Filter LQG ARE strict positive definiteness**: under Kalman controllability of `(A, B)` and
continuous detectability of `(A, C)`, there is a unique positive-definite solution `P` to the
filter LQG ARE, and its filter error matrix `A - P Cᵀ C` is automatically Hurwitz stable. -/
theorem existsUnique_posDef_lqgFilterARE_of_isControllable [DecidableEq n] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C : Matrix p n ℝ} (hctrl : IsControllable A B)
    (hdet : IsContinuousDetectable A C) :
    (∃! P : Matrix n n ℝ, P.PosDef ∧ IsLQGFilterARE A B C P) ∧
      ∀ P : Matrix n n ℝ, P.PosDef → IsLQGFilterARE A B C P →
        (A - P * Cᵀ * C).IsHurwitzStable := by
  classical
  have h1 : (1 : Matrix p p ℝ).PosDef := Matrix.PosDef.one
  have h1inv : (1 : Matrix p p ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  obtain ⟨⟨Pstar, ⟨hP_pd, hP_eq⟩, huniq⟩, hstab_all⟩ :=
    Matrix.existsUnique_posDef_dualCARE_of_isControllable h1 hctrl hdet
  simp only [h1inv, Matrix.mul_one] at hP_eq huniq hstab_all
  refine ⟨⟨Pstar, ⟨hP_pd, hP_pd.isHermitian.isSymm, hP_eq⟩, fun P ⟨hpd, _, heq⟩ ↦
      huniq P ⟨hpd, heq⟩⟩, fun P hpd ⟨_, heq⟩ ↦ hstab_all P hpd heq⟩

/-- **Sharpness counterexample for Section III.B line 283**: on `Fin 2` with nontrivial
rank-1 `(B, C)` and Hurwitz-stable `A = diag(-1, -2)`, `(A, B)` is continuously stabilizable and
`(A, C)` is continuously detectable, yet the unique stabilizing PSD solutions to the filter and
control LQG AREs are `P = diag(1/2, 0)` and `Q = diag(0, 1/4)`, neither of which is positive
definite. Hence stabilizability and detectability alone do not imply positive-definite LQG ARE
solutions without controllability and observability. -/
theorem lqgARE_stabilizable_detectable_not_posDef_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, -2]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then (1 : ℝ) else 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 0]
    let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1 / 4]
    IsContinuousStabilizable A B ∧ IsContinuousDetectable A C ∧ R.PosDef ∧
      (∀ P : Matrix (Fin 2) (Fin 2) ℝ,
        P.PosSemidef ∧ IsLQGFilterARE A B C P ∧ (A - P * Cᵀ * C).IsHurwitzStable ↔ P = P₀) ∧
      (∀ Q : Matrix (Fin 2) (Fin 2) ℝ,
        Q.PosSemidef ∧ IsLQGControlARE A B C R Q ∧
          (A - B * R⁻¹ * Bᵀ * Q).IsHurwitzStable ↔ Q = Q₀) ∧
      ¬ P₀.PosDef ∧ ¬ Q₀.PosDef := by
  intro A B C R P₀ Q₀
  have hA : A.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hstab : IsContinuousStabilizable A B := hA.isContinuousStabilizable B
  have hdet : IsContinuousDetectable A C := hA.isContinuousDetectable C
  have hR : R.PosDef := Matrix.PosDef.one
  have hRinv : R⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hP₀_psd : P₀.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hQ₀_psd : Q₀.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hP₀_are : IsLQGFilterARE A B C P₀ := by
    refine ⟨hP₀_psd.isHermitian.isSymm, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, C, P₀, Matrix.mul_apply]; norm_num
  have hQ₀_are : IsLQGControlARE A B C R Q₀ := by
    rw [isLQGControlARE_iff, hRinv, Matrix.mul_one]
    refine ⟨hQ₀_psd.isHermitian.isSymm, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, C, Q₀, Matrix.mul_apply]; norm_num
  have hP₀_cl : (A - P₀ * Cᵀ * C).IsHurwitzStable := by
    have hzero : P₀ * Cᵀ * C = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P₀, C, Matrix.mul_apply]
    rw [hzero, sub_zero]; exact hA
  have hQ₀_cl : (A - B * R⁻¹ * Bᵀ * Q₀).IsHurwitzStable := by
    have hzero : B * R⁻¹ * Bᵀ * Q₀ = 0 := by
      rw [hRinv, Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, Q₀, Matrix.mul_apply]
    rw [hzero, sub_zero]; exact hA
  obtain ⟨Pstar, _, hPuniq⟩ := existsUnique_stabilizing_lqgFilterARE hstab hdet
  obtain ⟨Qstar, _, hQuniq⟩ := existsUnique_stabilizing_lqgControlARE hR hstab hdet
  have hPstar_eq : P₀ = Pstar := hPuniq P₀ ⟨hP₀_psd, hP₀_are, hP₀_cl⟩
  have hQstar_eq : Q₀ = Qstar := hQuniq Q₀ ⟨hQ₀_psd, hQ₀_are, hQ₀_cl⟩
  have hnotP : ¬ P₀.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; push Not; exact ⟨1, by norm_num⟩
  have hnotQ : ¬ Q₀.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; push Not; exact ⟨0, by norm_num⟩
  refine ⟨hstab, hdet, hR, ?_, ?_, hnotP, hnotQ⟩
  · intro P
    exact ⟨fun h ↦ (hPuniq P h).trans hPstar_eq.symm, fun h ↦ h ▸ ⟨hP₀_psd, hP₀_are, hP₀_cl⟩⟩
  · intro Q
    exact ⟨fun h ↦ (hQuniq Q h).trans hQstar_eq.symm, fun h ↦ h ▸ ⟨hQ₀_psd, hQ₀_are, hQ₀_cl⟩⟩

/-- **LQG-Balanced Truncation existence and square-root balancing (Section III.B)**:
for controllable `(A, B)`, observable `(A, C)` on `Fin d`, positive-definite control weight `R`,
and any reduced order `r ≤ d`, the unique positive-definite filter and control LQG ARE solutions
`P, Q` admit square-root factors `P = R_lqg R_lqgᵀ`, `Q = L_lqg L_lqgᵀ` whose LQG singular values
`δ_i` are all strictly positive and whose square-root projection matrices `(T_l, T_r)` satisfy
biorthogonality `T_l * T_r = I_r` and balanced congruence
`T_l P T_lᵀ = diag(δ_r) = T_rᵀ Q T_r`. -/
theorem existsUnique_lqgBalancedTruncation [DecidableEq m] {d r : ℕ} (hr : r ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) m ℝ} {C : Matrix p (Fin d) ℝ}
    {R : Matrix m m ℝ} (hR : R.PosDef) (hctrl : IsControllable A B) (hobs : IsObservable A C) :
    ∃ P Q R_lqg L_lqg : Matrix (Fin d) (Fin d) ℝ,
      P.PosDef ∧ IsLQGFilterARE A B C P ∧ (A - P * Cᵀ * C).IsHurwitzStable ∧
      Q.PosDef ∧ IsLQGControlARE A B C R Q ∧ (A - B * R⁻¹ * Bᵀ * Q).IsHurwitzStable ∧
      R_lqg * R_lqgᵀ = P ∧ L_lqg * L_lqgᵀ = Q ∧
      let hrm : r ≤ min d d := by simpa [min_self] using hr
      let δ : Fin r → ℝ := btHankelSingularValues L_lqg R_lqg ∘ Fin.castLE hrm
      let T_l : Matrix (Fin r) (Fin d) ℝ := btTruncLeftProj L_lqg R_lqg hrm
      let T_r : Matrix (Fin d) (Fin r) ℝ := btTruncRightProj L_lqg R_lqg hrm
      (∀ i : Fin r, 0 < δ i) ∧
        T_l * T_r = 1 ∧ T_l * P * T_lᵀ = diagonal δ ∧ T_rᵀ * Q * T_r = diagonal δ := by
  have hstab : IsContinuousStabilizable A B := hctrl.isContinuousStabilizable
  have hdet : IsContinuousDetectable A C := hobs.isContinuousDetectable
  obtain ⟨⟨P, ⟨hP_pd, hP_are⟩, _⟩, hP_stab⟩ :=
    existsUnique_posDef_lqgFilterARE_of_isControllable hctrl hdet
  obtain ⟨⟨Q, ⟨hQ_pd, hQ_are⟩, _⟩, hQ_stab⟩ :=
    existsUnique_posDef_lqgControlARE_of_isObservable hR hstab hobs
  classical
  let R_lqg : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt P
  let L_lqg : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt Q
  have hR_fac : R_lqg * R_lqgᵀ = P := hP_pd.posSemidef.sqrt_mul_transpose_sqrt
  have hL_fac : L_lqg * L_lqgᵀ = Q := hQ_pd.posSemidef.sqrt_mul_transpose_sqrt
  refine ⟨P, Q, R_lqg, L_lqg, hP_pd, hP_are, hP_stab P hP_pd hP_are,
    hQ_pd, hQ_are, hQ_stab Q hQ_pd hQ_are, hR_fac, hL_fac, ?_⟩
  intro hrm δ T_l T_r
  have hR_det : R_lqg.det ≠ 0 := fun h0 ↦
    ((Matrix.isUnit_iff_isUnit_det P).mp hP_pd.isUnit).ne_zero
      (by rw [← hR_fac, Matrix.det_mul, h0, zero_mul])
  have hL_det : L_lqg.det ≠ 0 := fun h0 ↦
    ((Matrix.isUnit_iff_isUnit_det Q).mp hQ_pd.isUnit).ne_zero
      (by rw [← hL_fac, Matrix.det_mul, h0, zero_mul])
  have hLR_det : IsUnit (L_lqgᵀ * R_lqg).det := by
    rw [isUnit_iff_ne_zero, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hL_det hR_det
  have hsurj : Function.Surjective (L_lqgᵀ * R_lqg).mulVecLin := fun y ↦
    ⟨(L_lqgᵀ * R_lqg)⁻¹ *ᵥ y, by
      change (L_lqgᵀ * R_lqg) *ᵥ ((L_lqgᵀ * R_lqg)⁻¹ *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hLR_det, Matrix.one_mulVec]⟩
  have hrank : (L_lqgᵀ * R_lqg).rank = d := by
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  have hpos : ∀ i : Fin r, 0 < btHankelSingularValues L_lqg R_lqg (Fin.castLE hrm i) := by
    intro i
    rw [btHankelSingularValues_apply,
      (isOrderedThinSVD_canonicalThinSVD (L_lqgᵀ * R_lqg)).singularValues_pos_iff_lt_rank, hrank]
    exact lt_of_lt_of_le i.isLt hr
  have ⟨hST, hbalP, hbalQ⟩ := btTrunc_biorthogonal_and_balanced L_lqg R_lqg hrm hpos
  rw [hR_fac] at hbalP
  rw [hL_fac] at hbalQ
  exact ⟨hpos, hST, hbalP, hbalQ⟩

end LQGBalancedTruncation

end Papers.arxiv_2012_02305
