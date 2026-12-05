module

/- Source paper attribution (adapted work):
   Adapted from: Jin Zhang and Yanhui Lv, "Finite element method for singularly perturbed
   problems with two parameters on a Bakhvalov-type mesh in 2D", arXiv:2011.12718 (v1),
   https://arxiv.org/abs/2011.12718. Copyright (c) 2020 Jin Zhang and Yanhui Lv, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2011_12718.Defs
public import Papers.arxiv_2011_12718.ExampleProblem
public import PaperLib.NumericalAnalysis.AnisotropicLagrange.TensorMesh

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bakhvalov-Type Mesh and Step-Size Estimates (`arXiv:2011.12718v1`, §3.1)

Formalizes the two-dimensional tensor-product Bakhvalov-type mesh `\mathcal{T}` on `[0, 1]²` from
Section 3.1 (`\eqref{eq:transition-points}`–`\eqref{eq:mesh-y-points}`), proves mesh regularity
(`TensorMesh.IsRegular`), establishes all horizontal and vertical step-size estimates of Lemma 1
(`\label{eq:mesh-x-sizes}`) and Lemma 2 (`\label{eq:mesh-y-sizes}`), proves the exponential-layer
grading estimates of Lemma 3 (`\label{lem:Error-condition}`) together with transition-point tail
bounds, and proves the refined transition-cell estimate of Lemma 4 (`\label{eq:better-mesh}`).

## Main declarations
- Mesh nodes & carrier: `sigmaX`, `sigmaY`, `phiBakhvalov0`, `phiBakhvalov1`, `bakhvalovX`,
  `bakhvalovY`, `bakhvalovMesh`, `TwoParamCoeffs.bakhvalovMesh`, `sigmaY_eq_sigmaX`,
  `bakhvalovY_eq_bakhvalovX`, `bakhvalovX_sub`, `hx_bakhvalovMesh_sub`, `bakhvalovY_sub`,
  `hy_bakhvalovMesh_sub`
- Parameters & regularity: `IsBakhvalovMeshParams`, `isRegular_bakhvalovMesh`,
  `isBakhvalovMeshParams_exampleRange`
- Horizontal step bounds: `hx_mono_left`, `hx_zero_ge`, `hx_left_penult_bounds`,
  `hx_left_trans_bounds`, `hx_mid_bounds`, `hx_right_trans_bounds`, `hx_right_penult_bounds`,
  `hx_anti_right`, `hx_last_ge`, `one_sub_x_right_trans_le`, `x_left_penult_le`, `hx_global_bounds`
- Vertical step bounds & counterexample: `meshYC1`, `meshYC2`, `hy_mono_left`, `hy_zero_ge`,
  `hy_left_penult_bounds`, `hy_left_trans_bounds`, `hy_mid_bounds`, `hy_right_trans_bounds`,
  `hy_right_penult_bounds`, `hy_anti_right`, `hy_last_ge`, `hy_global_bounds`,
  `counterexample_lemma2_printed_hy_upper`
- Layer grading & transition tails: `hx_rpow_mul_exp_{left,right}_le`,
  `hy_rpow_mul_exp_{bottom,top}_le`, `hx_pow_mul_exp_{left,right}_le`,
  `hy_pow_mul_exp_{bottom,top}_le`, `exp_x_left_trans_le`, `exp_x_quarter_eq`,
  `exp_one_sub_x_right_trans_le`, `exp_one_sub_x_three_quarters_eq`, `exp_y_bottom_trans_le`,
  `exp_y_quarter_eq`, `exp_one_sub_y_top_trans_le`, `exp_one_sub_y_three_quarters_eq`
- Refined transition-cell estimate: `hx_right_trans_rpow_le`, `hx_left_trans_rpow_le`,
  `hx_right_trans_sqrt_le`

## Source correspondence
- `V6-11-20.tex`: Section 3.1 (`\eqref{eq:transition-points}`,
  `\eqref{eq:mesh-x-points}`, `\eqref{eq:mesh-y-points}`, Lemma 1 `\label{eq:mesh-x-sizes}`,
  Lemma 2 `\label{eq:mesh-y-sizes}`, Lemma 3 `\label{lem:Error-condition}`,
  Lemma 4 `\label{eq:better-mesh}`).

## Formalization notes
- In Section 3.1, Lemma 2 (`\label{eq:mesh-y-sizes}`, lines 305–309), the displayed upper bounds
  for `h_{y, N/4 - 2}`, `h_{y, N/4 - 1}`, `h_{y, 3N/4}`, and `h_{y, 3N/4 + 1}` print the
  horizontal decay factor `p` in the denominators (`(τ / p) √ε₁` and `(4 τ / p) N⁻¹`) instead of
  the vertical mesh parameter `δ` from `\eqref{eq:mesh-y-points}`. When `δ < p`, the printed
  bound `(τ / p) √ε₁` fails on admissible Section 6 parameters (witnessed by
  `counterexample_lemma2_printed_hy_upper` for `p = 1/2`, `δ = 1/4`, `τ = 2`, `N = 8`,
  `ε₁ = 10⁻⁶`, `ε₂ = 10⁻³`). Replacing `p` with `δ` yields the true bounds `(τ / δ) √ε₁` and
  `(4 τ / δ) N⁻¹` proved below.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2011_12718

open FiniteElement.AnisotropicLagrange Set

/-! ### 1. Transition Points, Generating Functions, and 2D Bakhvalov Mesh -/

section MeshDefinitions

/-- Horizontal transition point `σ_{x,j} = (τ / (p μ)) ln μ`. -/
def sigmaX (tau p muVal : ℝ) : ℝ := (tau / (p * muVal)) * Real.log muVal
/-- Vertical transition point `σ_y = (τ / δ) √ε₁ ln(1 / √ε₁)`. -/
def sigmaY (tau delta ε₁ : ℝ) : ℝ :=
  (tau / delta) * Real.sqrt ε₁ * Real.log ((Real.sqrt ε₁)⁻¹)
/-- Left Bakhvalov mesh-generating function `φ₀(q, t) = -ln(1 - 4 (1 - q) t)`. -/
def phiBakhvalov0 (q t : ℝ) : ℝ := -Real.log (1 - 4 * (1 - q) * t)
/-- Right Bakhvalov mesh-generating function `φ₁(q, t) = -ln(1 - 4 (1 - q) (1 - t))`. -/
def phiBakhvalov1 (q t : ℝ) : ℝ := -Real.log (1 - 4 * (1 - q) * (1 - t))

/-- One-dimensional horizontal Bakhvalov-type mesh nodes `x_i` on `[0, 1]`. -/
def bakhvalovX (N : ℕ) (tau p mu0Val mu1Val : ℝ) (i : ℕ) : ℝ :=
  if i ≤ N / 4 then (tau / (p * mu0Val)) * phiBakhvalov0 mu0Val⁻¹ ((i : ℝ) / (N : ℝ))
  else if i < 3 * N / 4 then
    sigmaX tau p mu0Val +
      2 * ((i : ℝ) / (N : ℝ) - 1 / 4) * (1 - sigmaX tau p mu0Val - sigmaX tau p mu1Val)
  else 1 - (tau / (p * mu1Val)) * phiBakhvalov1 mu1Val⁻¹ ((i : ℝ) / (N : ℝ))

/-- One-dimensional vertical Bakhvalov-type mesh nodes `y_j` on `[0, 1]`. -/
def bakhvalovY (N : ℕ) (tau delta ε₁ : ℝ) (j : ℕ) : ℝ :=
  if j ≤ N / 4 then
    (tau / delta) * Real.sqrt ε₁ * phiBakhvalov0 (Real.sqrt ε₁) ((j : ℝ) / (N : ℝ))
  else if j < 3 * N / 4 then
    sigmaY tau delta ε₁ + 2 * ((j : ℝ) / (N : ℝ) - 1 / 4) * (1 - 2 * sigmaY tau delta ε₁)
  else 1 - (tau / delta) * Real.sqrt ε₁ * phiBakhvalov1 (Real.sqrt ε₁) ((j : ℝ) / (N : ℝ))

/-- Two-dimensional tensor-product Bakhvalov-type mesh `\mathcal{T}` on `[0, 1]²`. -/
def bakhvalovMesh (N : ℕ) (tau p delta mu0Val mu1Val ε₁ : ℝ) : TensorMesh :=
  ⟨N, bakhvalovX N tau p mu0Val mu1Val, bakhvalovY N tau delta ε₁⟩

/-- Bakhvalov-type mesh associated with PDE coefficients `M : TwoParamCoeffs` via `μ₀` and `μ₁`. -/
def TwoParamCoeffs.bakhvalovMesh (M : TwoParamCoeffs) (N : ℕ)
    (tau p delta lam beta ε₁ ε₂ : ℝ) : TensorMesh :=
  Papers.arxiv_2011_12718.bakhvalovMesh N tau p delta
    (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁

theorem sigmaX_def (tau p muVal : ℝ) :
    sigmaX tau p muVal = (tau / (p * muVal)) * Real.log muVal := rfl
theorem sigmaY_def (tau delta ε₁ : ℝ) :
    sigmaY tau delta ε₁ = (tau / delta) * Real.sqrt ε₁ * Real.log ((Real.sqrt ε₁)⁻¹) := rfl
theorem phiBakhvalov0_def (q t : ℝ) : phiBakhvalov0 q t = -Real.log (1 - 4 * (1 - q) * t) := rfl
theorem phiBakhvalov1_def (q t : ℝ) :
    phiBakhvalov1 q t = -Real.log (1 - 4 * (1 - q) * (1 - t)) := rfl
theorem bakhvalovMesh_def (N : ℕ) (tau p delta mu0Val mu1Val ε₁ : ℝ) :
    bakhvalovMesh N tau p delta mu0Val mu1Val ε₁ =
      ⟨N, bakhvalovX N tau p mu0Val mu1Val, bakhvalovY N tau delta ε₁⟩ := rfl
@[simp, grind =] theorem bakhvalovMesh_N (N : ℕ) (tau p delta mu0Val mu1Val ε₁ : ℝ) :
    (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).N = N := rfl
@[simp, grind =] theorem bakhvalovMesh_x (N : ℕ) (tau p delta mu0Val mu1Val ε₁ : ℝ) :
    (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).x = bakhvalovX N tau p mu0Val mu1Val := rfl
@[simp, grind =] theorem bakhvalovMesh_y (N : ℕ) (tau p delta mu0Val mu1Val ε₁ : ℝ) :
    (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).y = bakhvalovY N tau delta ε₁ := rfl
theorem TwoParamCoeffs.bakhvalovMesh_def (M : TwoParamCoeffs) (N : ℕ)
    (tau p delta lam beta ε₁ ε₂ : ℝ) :
    M.bakhvalovMesh N tau p delta lam beta ε₁ ε₂ =
      Papers.arxiv_2011_12718.bakhvalovMesh N tau p delta
        (mu0 M.maxB beta ε₁ ε₂) (mu1 lam beta ε₁ ε₂) ε₁ := rfl

/-- Identification of `sigmaY` as the symmetric case of `sigmaX` with `μ = (√ε₁)⁻¹`. -/
theorem sigmaY_eq_sigmaX (tau delta ε₁ : ℝ) :
    sigmaY tau delta ε₁ = sigmaX tau delta (Real.sqrt ε₁)⁻¹ := by
  rw [sigmaY_def, sigmaX_def, div_mul_eq_div_div, div_inv_eq_mul]

/-- Identification `bakhvalovY N tau delta ε₁ j = bakhvalovX N tau delta (√ε₁)⁻¹ (√ε₁)⁻¹ j`. -/
theorem bakhvalovY_eq_bakhvalovX (N : ℕ) (tau delta ε₁ : ℝ) (j : ℕ) :
    bakhvalovY N tau delta ε₁ j =
      bakhvalovX N tau delta (Real.sqrt ε₁)⁻¹ (Real.sqrt ε₁)⁻¹ j := by
  unfold bakhvalovY bakhvalovX
  rw [inv_inv, show tau / (delta * (Real.sqrt ε₁)⁻¹) = (tau / delta) * Real.sqrt ε₁ by
    rw [div_mul_eq_div_div, div_inv_eq_mul], ← sigmaY_eq_sigmaX]
  split_ifs <;> ring

@[simp] theorem phiBakhvalov0_zero (q : ℝ) : phiBakhvalov0 q 0 = 0 := by simp [phiBakhvalov0_def]
@[simp] theorem phiBakhvalov1_one (q : ℝ) : phiBakhvalov1 q 1 = 0 := by simp [phiBakhvalov1_def]
theorem phiBakhvalov0_quarter (q : ℝ) : phiBakhvalov0 q (1 / 4) = -Real.log q := by
  rw [phiBakhvalov0_def]; congr 2; ring
theorem phiBakhvalov1_three_quarters (q : ℝ) : phiBakhvalov1 q (3 / 4) = -Real.log q := by
  rw [phiBakhvalov1_def]; congr 2; ring
theorem phiBakhvalov1_eq_phiBakhvalov0_one_sub (q t : ℝ) :
    phiBakhvalov1 q t = phiBakhvalov0 q (1 - t) := rfl

private lemma cast_quarter_div {N : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N) :
    ((N / 4 : ℕ) : ℝ) / (N : ℝ) = 1 / 4 := by
  rcases hN4 with ⟨m, rfl⟩; have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [Nat.mul_div_cancel_left m (by omega)]; push_cast; field_simp [hm.ne']

private lemma cast_three_quarter_div {N : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N) :
    ((3 * N / 4 : ℕ) : ℝ) / (N : ℝ) = 3 / 4 := by
  rcases hN4 with ⟨m, rfl⟩; have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [show 3 * (4 * m) / 4 = 3 * m by omega]; push_cast; field_simp [hm.ne']

/-- Left-branch formula for `bakhvalovX` on the closed range `i ≤ N / 4`. -/
theorem bakhvalovX_eq_left {N : ℕ} {tau p mu0Val mu1Val : ℝ} {i : ℕ} (hi : i ≤ N / 4) :
    bakhvalovX N tau p mu0Val mu1Val i =
      (tau / (p * mu0Val)) * phiBakhvalov0 mu0Val⁻¹ ((i : ℝ) / (N : ℝ)) := by
  unfold bakhvalovX; exact ite_eq_left_iff.mpr fun h ↦ (h hi).elim

/-- Horizontal left endpoint `x_0 = 0`. -/
@[simp] theorem bakhvalovX_zero (N : ℕ) (tau p mu0Val mu1Val : ℝ) :
    bakhvalovX N tau p mu0Val mu1Val 0 = 0 := by rw [bakhvalovX_eq_left (Nat.zero_le _)]; simp

/-- Horizontal left transition node `x_{N/4} = σ_{x,0}`. -/
theorem bakhvalovX_quarter {N : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N) (tau p mu0Val mu1Val : ℝ) :
    bakhvalovX N tau p mu0Val mu1Val (N / 4) = sigmaX tau p mu0Val := by
  rw [bakhvalovX_eq_left le_rfl, cast_quarter_div hN4 hN, phiBakhvalov0_quarter, Real.log_inv,
    neg_neg, sigmaX_def]

/-- Right-branch formula for `bakhvalovX` on the closed range `3 * N / 4 ≤ i`. -/
theorem bakhvalovX_eq_right {N : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N) {tau p mu0Val mu1Val : ℝ}
    {i : ℕ} (hi : 3 * N / 4 ≤ i) :
    bakhvalovX N tau p mu0Val mu1Val i =
      1 - (tau / (p * mu1Val)) * phiBakhvalov1 mu1Val⁻¹ ((i : ℝ) / (N : ℝ)) := by
  unfold bakhvalovX; split_ifs <;> first | rfl | omega

/-- Horizontal right transition node `x_{3N/4} = 1 - σ_{x,1}`. -/
theorem bakhvalovX_three_quarters {N : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N) (tau p mu0Val mu1Val : ℝ) :
    bakhvalovX N tau p mu0Val mu1Val (3 * N / 4) = 1 - sigmaX tau p mu1Val := by
  rw [bakhvalovX_eq_right hN4 hN le_rfl, cast_three_quarter_div hN4 hN,
    phiBakhvalov1_three_quarters, Real.log_inv, neg_neg, sigmaX_def]

/-- Horizontal right endpoint `x_N = 1`. -/
theorem bakhvalovX_N {N : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N) (tau p mu0Val mu1Val : ℝ) :
    bakhvalovX N tau p mu0Val mu1Val N = 1 := by
  rw [bakhvalovX_eq_right hN4 hN (by omega), div_self (Nat.cast_pos.mpr hN).ne',
    phiBakhvalov1_one, mul_zero, sub_zero]

/-- Middle-branch formula for `bakhvalovX` on the closed range `N / 4 ≤ i ≤ 3 * N / 4`, agreeing
  with the outer branches at both transition indices `N / 4` and `3 * N / 4`. -/
theorem bakhvalovX_eq_mid {N : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N) {tau p mu0Val mu1Val : ℝ}
    {i : ℕ} (hi1 : N / 4 ≤ i) (hi2 : i ≤ 3 * N / 4) :
    bakhvalovX N tau p mu0Val mu1Val i =
      sigmaX tau p mu0Val +
        2 * ((i : ℝ) / (N : ℝ) - 1 / 4) * (1 - sigmaX tau p mu0Val - sigmaX tau p mu1Val) := by
  rcases eq_or_lt_of_le hi1 with rfl | hlt1
  · rw [bakhvalovX_quarter hN4 hN, cast_quarter_div hN4 hN]; ring
  · rcases eq_or_lt_of_le hi2 with rfl | hlt2
    · rw [bakhvalovX_three_quarters hN4 hN, cast_three_quarter_div hN4 hN]; ring
    · unfold bakhvalovX
      rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hlt1 h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hlt2).elim]

/-- Vertical bottom endpoint `y_0 = 0`. -/
@[simp] theorem bakhvalovY_zero (N : ℕ) (tau delta ε₁ : ℝ) : bakhvalovY N tau delta ε₁ 0 = 0 := by
  rw [bakhvalovY_eq_bakhvalovX]; exact bakhvalovX_zero _ _ _ _ _
/-- Vertical bottom transition node `y_{N/4} = σ_y`. -/
theorem bakhvalovY_quarter {N : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N) (tau delta ε₁ : ℝ) :
    bakhvalovY N tau delta ε₁ (N / 4) = sigmaY tau delta ε₁ := by
  rw [bakhvalovY_eq_bakhvalovX, bakhvalovX_quarter hN4 hN, ← sigmaY_eq_sigmaX]
/-- Vertical top transition node `y_{3N/4} = 1 - σ_y`. -/
theorem bakhvalovY_three_quarters {N : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N) (tau delta ε₁ : ℝ) :
    bakhvalovY N tau delta ε₁ (3 * N / 4) = 1 - sigmaY tau delta ε₁ := by
  rw [bakhvalovY_eq_bakhvalovX, bakhvalovX_three_quarters hN4 hN, ← sigmaY_eq_sigmaX]
/-- Vertical top endpoint `y_N = 1`. -/
theorem bakhvalovY_N {N : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N) (tau delta ε₁ : ℝ) :
    bakhvalovY N tau delta ε₁ N = 1 := by
  rw [bakhvalovY_eq_bakhvalovX]; exact bakhvalovX_N hN4 hN _ _ _ _

/-- Horizontal reflection symmetry `x_{N - i}(μ₀, μ₁) = 1 - x_i(μ₁, μ₀)` for `i ≤ N`. -/
theorem bakhvalovX_sub {N : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N) (tau p mu0Val mu1Val : ℝ)
    {i : ℕ} (hi : i ≤ N) :
    bakhvalovX N tau p mu0Val mu1Val (N - i) = 1 - bakhvalovX N tau p mu1Val mu0Val i := by
  have hsub : ((N - i : ℕ) : ℝ) / (N : ℝ) = 1 - (i : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub hi, sub_div, div_self (Nat.cast_pos.mpr hN).ne']
  by_cases h1 : i ≤ N / 4
  · rw [bakhvalovX_eq_right hN4 hN (by omega), bakhvalovX_eq_left h1, hsub,
      phiBakhvalov1_eq_phiBakhvalov0_one_sub, sub_sub_cancel]
  · by_cases h2 : i ≤ 3 * N / 4
    · rw [bakhvalovX_eq_mid hN4 hN (by omega) (by omega),
        bakhvalovX_eq_mid hN4 hN (by omega) h2, hsub]; ring
    · rw [bakhvalovX_eq_left (by omega), bakhvalovX_eq_right hN4 hN (by omega), hsub,
        phiBakhvalov1_eq_phiBakhvalov0_one_sub]; ring

/-- Horizontal step reflection `h_{x, N - 1 - i}(μ₀, μ₁) = h_{x, i}(μ₁, μ₀)` for `i < N`. -/
theorem hx_bakhvalovMesh_sub {N : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N)
    (tau p delta mu0Val mu1Val ε₁ : ℝ) {i : ℕ} (hi : i < N) :
    (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx (N - 1 - i) =
      (bakhvalovMesh N tau p delta mu1Val mu0Val ε₁).hx i := by
  rw [TensorMesh.hx_def, TensorMesh.hx_def, bakhvalovMesh_x, bakhvalovMesh_x,
    show N - 1 - i + 1 = N - i by omega, show N - 1 - i = N - (i + 1) by omega,
    bakhvalovX_sub hN4 hN tau p mu0Val mu1Val hi.le,
    bakhvalovX_sub hN4 hN tau p mu0Val mu1Val (by omega : i + 1 ≤ N)]; ring

/-- Vertical reflection symmetry `y_{N - j} = 1 - y_j` for `j ≤ N`. -/
theorem bakhvalovY_sub {N : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N) (tau delta ε₁ : ℝ)
    {j : ℕ} (hj : j ≤ N) :
    bakhvalovY N tau delta ε₁ (N - j) = 1 - bakhvalovY N tau delta ε₁ j := by
  rw [bakhvalovY_eq_bakhvalovX, bakhvalovY_eq_bakhvalovX]
  exact bakhvalovX_sub hN4 hN tau delta (Real.sqrt ε₁)⁻¹ (Real.sqrt ε₁)⁻¹ hj

/-- Vertical step reflection `h_{y, N - 1 - j} = h_{y, j}` for `j < N`. -/
theorem hy_bakhvalovMesh_sub {N : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N)
    (tau p delta mu0Val mu1Val ε₁ : ℝ) {j : ℕ} (hj : j < N) :
    (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy (N - 1 - j) =
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy j := by
  rw [TensorMesh.hy_def, TensorMesh.hy_def, bakhvalovMesh_y,
    show N - 1 - j + 1 = N - j by omega, show N - 1 - j = N - (j + 1) by omega,
    bakhvalovY_sub hN4 hN tau delta ε₁ hj.le,
    bakhvalovY_sub hN4 hN tau delta ε₁ (by omega : j + 1 ≤ N)]; ring

end MeshDefinitions

/-! ### 2. Admissible Mesh Parameter Regime and Mesh Regularity -/

section ParamsAndRegularity

/-- Standing Bakhvalov mesh parameter assumptions (`N ≥ 8`, `4 ∣ N`, `k ≥ 1`, `τ ≥ k + 1`,
  `p ∈ (0, 1)`, `δ > 0`, `0 < ε₁`, `√ε₁ ≤ 3/4`, `μ₁⁻¹ ≤ μ₀⁻¹ ≤ N⁻¹`, and
  `σ_{x,0}, σ_{x,1}, σ_y ≤ 1/4`). -/
def IsBakhvalovMeshParams (N k : ℕ) (tau p delta mu0Val mu1Val ε₁ : ℝ) : Prop :=
  8 ≤ N ∧ 4 ∣ N ∧ 1 ≤ k ∧ ((k + 1 : ℕ) : ℝ) ≤ tau ∧ 0 < p ∧ p < 1 ∧ 0 < delta ∧
    0 < ε₁ ∧ Real.sqrt ε₁ ≤ 3 / 4 ∧ 0 < mu0Val ∧ 0 < mu1Val ∧
    mu1Val⁻¹ ≤ mu0Val⁻¹ ∧ mu0Val⁻¹ ≤ (N : ℝ)⁻¹ ∧
    sigmaX tau p mu0Val ≤ 1 / 4 ∧ sigmaX tau p mu1Val ≤ 1 / 4 ∧ sigmaY tau delta ε₁ ≤ 1 / 4

@[simp, grind =] theorem isBakhvalovMeshParams_iff {N k : ℕ}
    {tau p delta mu0Val mu1Val ε₁ : ℝ} :
    IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁ ↔
      8 ≤ N ∧ 4 ∣ N ∧ 1 ≤ k ∧ ((k + 1 : ℕ) : ℝ) ≤ tau ∧ 0 < p ∧ p < 1 ∧ 0 < delta ∧
        0 < ε₁ ∧ Real.sqrt ε₁ ≤ 3 / 4 ∧ 0 < mu0Val ∧ 0 < mu1Val ∧
        mu1Val⁻¹ ≤ mu0Val⁻¹ ∧ mu0Val⁻¹ ≤ (N : ℝ)⁻¹ ∧
        sigmaX tau p mu0Val ≤ 1 / 4 ∧ sigmaX tau p mu1Val ≤ 1 / 4 ∧
        sigmaY tau delta ε₁ ≤ 1 / 4 := Iff.rfl

section ParamAccessors
variable {N k : ℕ} {tau p delta mu0Val mu1Val ε₁ : ℝ}
  (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
include h

theorem IsBakhvalovMeshParams.N_ge_eight : 8 ≤ N := h.1
theorem IsBakhvalovMeshParams.N_pos : 0 < N := by have := h.1; omega
theorem IsBakhvalovMeshParams.four_dvd : 4 ∣ N := h.2.1
theorem IsBakhvalovMeshParams.k_ge_one : 1 ≤ k := h.2.2.1
theorem IsBakhvalovMeshParams.tau_ge : ((k + 1 : ℕ) : ℝ) ≤ tau := h.2.2.2.1
theorem IsBakhvalovMeshParams.tau_pos : 0 < tau := by
  have hk : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right h.2.2.1 1
  linarith [h.2.2.2.1]
theorem IsBakhvalovMeshParams.p_pos : 0 < p := h.2.2.2.2.1
theorem IsBakhvalovMeshParams.p_lt_one : p < 1 := h.2.2.2.2.2.1
theorem IsBakhvalovMeshParams.delta_pos : 0 < delta := h.2.2.2.2.2.2.1
theorem IsBakhvalovMeshParams.eps1_pos : 0 < ε₁ := h.2.2.2.2.2.2.2.1
theorem IsBakhvalovMeshParams.sqrt_eps1_le : Real.sqrt ε₁ ≤ 3 / 4 := h.2.2.2.2.2.2.2.2.1
theorem IsBakhvalovMeshParams.mu0_pos : 0 < mu0Val := h.2.2.2.2.2.2.2.2.2.1
theorem IsBakhvalovMeshParams.mu1_pos : 0 < mu1Val := h.2.2.2.2.2.2.2.2.2.2.1
theorem IsBakhvalovMeshParams.inv_mu1_le_inv_mu0 : mu1Val⁻¹ ≤ mu0Val⁻¹ :=
  h.2.2.2.2.2.2.2.2.2.2.2.1
theorem IsBakhvalovMeshParams.inv_mu0_le_inv_N : mu0Val⁻¹ ≤ (N : ℝ)⁻¹ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem IsBakhvalovMeshParams.sigmaX0_le : sigmaX tau p mu0Val ≤ 1 / 4 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem IsBakhvalovMeshParams.sigmaX1_le : sigmaX tau p mu1Val ≤ 1 / 4 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem IsBakhvalovMeshParams.sigmaY_le : sigmaY tau delta ε₁ ≤ 1 / 4 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem IsBakhvalovMeshParams.inv_mu0_le_eighth : mu0Val⁻¹ ≤ 1 / 8 :=
  h.inv_mu0_le_inv_N.trans
    ((inv_anti₀ (by norm_num) (by exact_mod_cast h.1 : (8 : ℝ) ≤ N)).trans_eq (by norm_num))
theorem IsBakhvalovMeshParams.inv_mu1_le_eighth : mu1Val⁻¹ ≤ 1 / 8 :=
  h.inv_mu1_le_inv_mu0.trans h.inv_mu0_le_eighth
theorem IsBakhvalovMeshParams.swap_right :
    IsBakhvalovMeshParams N k tau p delta mu1Val mu1Val ε₁ :=
  ⟨h.N_ge_eight, h.four_dvd, h.k_ge_one, h.tau_ge, h.p_pos, h.p_lt_one, h.delta_pos,
    h.eps1_pos, h.sqrt_eps1_le, h.mu1_pos, h.mu1_pos, le_rfl,
    h.inv_mu1_le_inv_mu0.trans h.inv_mu0_le_inv_N, h.sigmaX1_le, h.sigmaX1_le, h.sigmaY_le⟩
end ParamAccessors

private lemma log_ratio_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log (b / a) ∧ Real.log (b / a) ≤ (b - a) / a := by
  have hb : 0 < b := ha.trans_le hab
  constructor
  · have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [show Real.log (a / b) = -Real.log (b / a) by rw [← Real.log_inv, inv_div]] at h1
    linarith [show 1 - a / b = (b - a) / b by field_simp [hb.ne']]
  · linarith [Real.log_le_sub_one_of_pos (div_pos hb ha),
      show b / a - 1 = (b - a) / a by field_simp [ha.ne']]

private def leftDenom (q : ℝ) (N i : ℕ) : ℝ := 1 - 4 * (1 - q) * ((i : ℝ) / (N : ℝ))

private lemma leftDenom_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N i : ℕ}
    (hN4 : 4 ∣ N) (hN : 0 < N) (hi : i ≤ N / 4) : 0 < leftDenom q N i := by
  have hi_le := (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) (Nat.cast_pos.mpr hN).le).trans_eq
    (cast_quarter_div hN4 hN)
  dsimp [leftDenom]; nlinarith

private lemma leftDenom_sub_succ (q : ℝ) {N : ℕ} (hN : 0 < N) (i : ℕ) :
    leftDenom q N i - leftDenom q N (i + 1) = 4 * (1 - q) * (N : ℝ)⁻¹ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  dsimp [leftDenom]; push_cast; field_simp [hNpos.ne']; ring

private lemma leftDenom_succ_lt {q : ℝ} (hq1 : q < 1) {N : ℕ} (hN : 0 < N) (i : ℕ) :
    leftDenom q N (i + 1) < leftDenom q N i := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have h1q : 0 < 1 - q := sub_pos.mpr hq1
  linarith [leftDenom_sub_succ q hN i, show 0 < 4 * (1 - q) * (N : ℝ)⁻¹ by positivity]

private lemma leftDenom_zero (q : ℝ) (N : ℕ) : leftDenom q N 0 = 1 := by simp [leftDenom]
private lemma leftDenom_quarter (q : ℝ) {N : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N) :
    leftDenom q N (N / 4) = q := by dsimp [leftDenom]; rw [cast_quarter_div hN4 hN]; ring
private lemma leftDenom_quarter_sub_one (q : ℝ) {N : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N) :
    leftDenom q N (N / 4 - 1) = q + 4 * (1 - q) * (N : ℝ)⁻¹ := by
  have hsub := leftDenom_sub_succ q hN (N / 4 - 1)
  rw [show N / 4 - 1 + 1 = N / 4 by omega, leftDenom_quarter q hN4 hN] at hsub; linarith
private lemma leftDenom_quarter_sub_two (q : ℝ) {N : ℕ} (hN4 : 4 ∣ N) (hN8 : 8 ≤ N) :
    leftDenom q N (N / 4 - 2) = q + 8 * (1 - q) * (N : ℝ)⁻¹ := by
  have hsub := leftDenom_sub_succ q (by omega : 0 < N) (N / 4 - 2)
  rw [show N / 4 - 2 + 1 = N / 4 - 1 by omega, leftDenom_quarter_sub_one q hN4 (by omega)] at hsub
  linarith

private lemma hx_left_eq_log {N : ℕ} {tau p mu0Val mu1Val : ℝ} {i : ℕ}
    (hN4 : 4 ∣ N) (hN : 0 < N) (hm0 : 0 < mu0Val) (hm01 : mu0Val⁻¹ < 1) (hi : i + 1 ≤ N / 4) :
    bakhvalovX N tau p mu0Val mu1Val (i + 1) - bakhvalovX N tau p mu0Val mu1Val i =
      (tau / (p * mu0Val)) *
        Real.log (leftDenom mu0Val⁻¹ N i / leftDenom mu0Val⁻¹ N (i + 1)) := by
  rw [bakhvalovX_eq_left hi, bakhvalovX_eq_left (by omega : i ≤ N / 4),
    phiBakhvalov0_def, phiBakhvalov0_def]
  have ha := leftDenom_pos (inv_pos.mpr hm0) hm01 hN4 hN hi
  have hb := leftDenom_pos (inv_pos.mpr hm0) hm01 hN4 hN (by omega : i ≤ N / 4)
  change (tau / (p * mu0Val)) * -Real.log (leftDenom mu0Val⁻¹ N (i + 1)) -
      (tau / (p * mu0Val)) * -Real.log (leftDenom mu0Val⁻¹ N i) = _
  rw [Real.log_div hb.ne' ha.ne']; ring

private lemma hx_left_step_bounds {N : ℕ} {tau p mu0Val mu1Val : ℝ} {i : ℕ}
    (hN4 : 4 ∣ N) (hN : 0 < N) (htau : 0 < tau) (hp : 0 < p)
    (hm0 : 0 < mu0Val) (hm01 : mu0Val⁻¹ < 1) (hi : i + 1 ≤ N / 4) :
    (tau / (p * mu0Val)) * (4 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹ / leftDenom mu0Val⁻¹ N i) ≤
      bakhvalovX N tau p mu0Val mu1Val (i + 1) - bakhvalovX N tau p mu0Val mu1Val i ∧
    bakhvalovX N tau p mu0Val mu1Val (i + 1) - bakhvalovX N tau p mu0Val mu1Val i ≤
      (tau / (p * mu0Val)) * (4 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹ / leftDenom mu0Val⁻¹ N (i + 1)) := by
  rw [hx_left_eq_log hN4 hN hm0 hm01 hi]
  have hlog := log_ratio_bounds (leftDenom_pos (inv_pos.mpr hm0) hm01 hN4 hN hi)
    (leftDenom_succ_lt hm01 hN i).le
  rw [leftDenom_sub_succ mu0Val⁻¹ hN i] at hlog
  exact ⟨mul_le_mul_of_nonneg_left hlog.1 (by positivity),
    mul_le_mul_of_nonneg_left hlog.2 (by positivity)⟩

private lemma bakhvalovX_mid_step_eq {N : ℕ} {tau p mu0Val mu1Val : ℝ}
    (hN4 : 4 ∣ N) (hN : 0 < N) {i : ℕ} (hi1 : N / 4 ≤ i) (hi2 : i + 1 ≤ 3 * N / 4) :
    bakhvalovX N tau p mu0Val mu1Val (i + 1) - bakhvalovX N tau p mu0Val mu1Val i =
      2 * (N : ℝ)⁻¹ * (1 - sigmaX tau p mu0Val - sigmaX tau p mu1Val) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [bakhvalovX_eq_mid hN4 hN (by omega) hi2, bakhvalovX_eq_mid hN4 hN hi1 (by omega)]
  push_cast; field_simp [hNpos.ne']; ring

private lemma bakhvalovX_strictMonoOn {N : ℕ} {tau p mu0Val mu1Val : ℝ}
    (hN4 : 4 ∣ N) (hN : 0 < N) (htau : 0 < tau) (hp : 0 < p)
    (hm0 : 0 < mu0Val) (hm1 : 0 < mu1Val) (hm01 : mu0Val⁻¹ < 1) (hm11 : mu1Val⁻¹ < 1)
    (hs0 : sigmaX tau p mu0Val ≤ 1 / 4) (hs1 : sigmaX tau p mu1Val ≤ 1 / 4) :
    StrictMonoOn (bakhvalovX N tau p mu0Val mu1Val) (Set.Iic N) := by
  have hstep : ∀ i < N, bakhvalovX N tau p mu0Val mu1Val i <
      bakhvalovX N tau p mu0Val mu1Val (i + 1) := fun i hi ↦ by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    by_cases h1 : i + 1 ≤ N / 4
    · have hbd := (hx_left_step_bounds (mu1Val := mu1Val) hN4 hN htau hp hm0 hm01 h1).1
      have hd := leftDenom_pos (inv_pos.mpr hm0) hm01 hN4 hN (by omega : i ≤ N / 4)
      have h1m : 0 < 1 - mu0Val⁻¹ := sub_pos.mpr hm01
      linarith [show 0 < (tau / (p * mu0Val)) *
        (4 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹ / leftDenom mu0Val⁻¹ N i) by positivity]
    · by_cases h2 : i + 1 ≤ 3 * N / 4
      · have hmid := bakhvalovX_mid_step_eq (tau := tau) (p := p) (mu0Val := mu0Val)
          (mu1Val := mu1Val) hN4 hN (by omega) h2
        have h1s : 0 < 1 - sigmaX tau p mu0Val - sigmaX tau p mu1Val := by linarith
        linarith [show 0 < 2 * (N : ℝ)⁻¹ * (1 - sigmaX tau p mu0Val - sigmaX tau p mu1Val) by
          positivity]
      · set j := N - 1 - i
        have hbd := (hx_left_step_bounds (mu1Val := mu0Val) hN4 hN htau hp hm1 hm11
          (by omega : j + 1 ≤ N / 4)).1
        have hd := leftDenom_pos (inv_pos.mpr hm1) hm11 hN4 hN (by omega : j ≤ N / 4)
        have h1m : 0 < 1 - mu1Val⁻¹ := sub_pos.mpr hm11
        have href := hx_bakhvalovMesh_sub hN4 hN tau p 1 mu0Val mu1Val 1 (i := j) (by omega)
        simp only [TensorMesh.hx_def, bakhvalovMesh_x, show N - 1 - j = i by omega] at href
        linarith [show 0 < (tau / (p * mu1Val)) *
          (4 * (1 - mu1Val⁻¹) * (N : ℝ)⁻¹ / leftDenom mu1Val⁻¹ N j) by positivity]
  have hlt_add : ∀ a d, a + d + 1 ≤ N →
      bakhvalovX N tau p mu0Val mu1Val a < bakhvalovX N tau p mu0Val mu1Val (a + d + 1) := by
    intro a d; induction d with
    | zero => intro hle; exact hstep a (by omega)
    | succ d ih =>
      intro hle
      exact (ih (by omega)).trans (by simpa [Nat.add_assoc] using hstep (a + d + 1) (by omega))
  intro a ha b hb hab; have : a ≤ N := ha; have : b ≤ N := hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlt_add a d (by omega)

/-- Regularity (`TensorMesh.IsRegular`) of `bakhvalovMesh` under `IsBakhvalovMeshParams`. -/
theorem isRegular_bakhvalovMesh {N k : ℕ} {tau p delta mu0Val mu1Val ε₁ : ℝ}
    (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).IsRegular := by
  have hsmX := bakhvalovX_strictMonoOn h.four_dvd h.N_pos h.tau_pos h.p_pos h.mu0_pos h.mu1_pos
    (lt_of_le_of_lt h.inv_mu0_le_eighth (by norm_num))
    (lt_of_le_of_lt h.inv_mu1_le_eighth (by norm_num)) h.sigmaX0_le h.sigmaX1_le
  have hsy_eq : sigmaX tau delta (Real.sqrt ε₁)⁻¹ ≤ 1 / 4 := by
    rw [← sigmaY_eq_sigmaX]; exact h.sigmaY_le
  have hsmY : StrictMonoOn (bakhvalovY N tau delta ε₁) (Set.Iic N) := by
    rw [show bakhvalovY N tau delta ε₁ =
      bakhvalovX N tau delta (Real.sqrt ε₁)⁻¹ (Real.sqrt ε₁)⁻¹ from
      funext (bakhvalovY_eq_bakhvalovX N tau delta ε₁)]
    exact bakhvalovX_strictMonoOn h.four_dvd h.N_pos h.tau_pos h.delta_pos
      (inv_pos.mpr (Real.sqrt_pos.mpr h.eps1_pos)) (inv_pos.mpr (Real.sqrt_pos.mpr h.eps1_pos))
      (by rw [inv_inv]; linarith [h.sqrt_eps1_le])
      (by rw [inv_inv]; linarith [h.sqrt_eps1_le]) hsy_eq hsy_eq
  rw [TensorMesh.isRegular_iff, bakhvalovMesh_N, bakhvalovMesh_x, bakhvalovMesh_y]
  exact ⟨h.N_pos, hsmX, hsmY, bakhvalovX_zero _ _ _ _ _, bakhvalovX_N h.four_dvd h.N_pos _ _ _ _,
    bakhvalovY_zero _ _ _ _, bakhvalovY_N h.four_dvd h.N_pos _ _ _⟩

private lemma log_div_le_of_rpow_ge {x B : ℝ} (hx : 0 < x) (hB : 0 < B)
    (hge : B ^ (4 : ℝ) ≤ x ^ (3 : ℝ)) : Real.log x / x ≤ 4 / B := by
  have hlog : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 4 : ℝ))
    rw [Real.log_rpow hx] at h1; linarith
  have hB_le : B ≤ x ^ (3 / 4 : ℝ) := by
    have h2 := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul hB.le, ← Real.rpow_mul hx.le] at h2; norm_num at h2; exact h2
  have hrew : x ^ (1 / 4 : ℝ) / x = (x ^ (3 / 4 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hx.le, div_eq_mul_inv, show x⁻¹ = x ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
      ← Real.rpow_add hx]; congr 1; norm_num
  have hdiv : Real.log x / x ≤ 4 * (x ^ (3 / 4 : ℝ))⁻¹ :=
    (div_le_div_of_nonneg_right hlog hx.le).trans_eq (by rw [mul_div_assoc, hrew])
  linarith [inv_anti₀ hB hB_le, show 4 * B⁻¹ = 4 / B by rw [div_eq_mul_inv]]

/-- Intended-domain non-vacuity: every `(ε₁, ε₂)` in `InExampleParamRange` satisfies
  `IsBakhvalovMeshParams` for `exampleCoeffs` with `k = 1`, `τ = 2`, `p = 1/2`, `δ = 1/4`,
  `8 ≤ N ≤ 400`, and `4 ∣ N`. -/
theorem isBakhvalovMeshParams_exampleRange {N : ℕ} {ε₁ ε₂ : ℝ}
    (hN8 : 8 ≤ N) (hN4 : 4 ∣ N) (hN400 : N ≤ 400) (hR : InExampleParamRange ε₁ ε₂) :
    IsBakhvalovMeshParams N 1 2 (1 / 2) (1 / 4)
      (mu0 exampleCoeffs.maxB 1 ε₁ ε₂) (mu1 1 1 ε₁ ε₂) ε₁ := by
  rw [maxB_exampleCoeffs, isBakhvalovMeshParams_iff]
  have hε₁ := hR.eps1_pos; have hsε_pos := Real.sqrt_pos.mpr hε₁
  have hsε_le : Real.sqrt ε₁ ≤ 1 / 1000 :=
    (Real.sqrt_le_sqrt (hR.eps1_le.trans_eq (by norm_num :
      (10 : ℝ) ^ (-6 : ℤ) = (1 / 1000 : ℝ) ^ 2))).trans_eq (Real.sqrt_sq (by norm_num))
  rcases hR.four_hundred_le_mu0_and_mu1 with ⟨hinv400, h400, hm01⟩
  have hm0_pos : 0 < mu0 2 1 ε₁ ε₂ := by linarith
  have hm1_pos : 0 < mu1 1 1 ε₁ ε₂ := by linarith
  have hinvN : (mu0 2 1 ε₁ ε₂)⁻¹ ≤ (N : ℝ)⁻¹ :=
    hinv400.trans ((by norm_num : (1 / 400 : ℝ) = (400 : ℝ)⁻¹).trans_le
      (inv_anti₀ (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hN400)))
  have hsigX : ∀ m : ℝ, (400 : ℝ) ≤ m → sigmaX 2 (1 / 2) m ≤ 1 / 4 := fun m hm ↦ by
    rw [sigmaX_def, show (2 : ℝ) / ((1 / 2) * m) * Real.log m = 4 * (Real.log m / m) by ring]
    linarith [log_div_le_of_rpow_ge (by linarith) (by norm_num : (0 : ℝ) < 64)
      ((by norm_num : (64 : ℝ) ^ (4 : ℝ) ≤ (400 : ℝ) ^ (3 : ℝ)).trans
        (Real.rpow_le_rpow (by norm_num) hm (by norm_num)))]
  have hsigY : sigmaY 2 (1 / 4) ε₁ ≤ 1 / 4 := by
    rw [sigmaY_eq_sigmaX, sigmaX_def,
      show (2 : ℝ) / ((1 / 4) * (Real.sqrt ε₁)⁻¹) * Real.log (Real.sqrt ε₁)⁻¹ =
        8 * (Real.log (Real.sqrt ε₁)⁻¹ / (Real.sqrt ε₁)⁻¹) by ring]
    linarith [log_div_le_of_rpow_ge (inv_pos.mpr hsε_pos) (by norm_num : (0 : ℝ) < 128)
      ((by norm_num : (128 : ℝ) ^ (4 : ℝ) ≤ (1000 : ℝ) ^ (3 : ℝ)).trans
        (Real.rpow_le_rpow (by norm_num) (by linarith [inv_anti₀ hsε_pos hsε_le]) (by norm_num)))]
  refine ⟨hN8, hN4, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, hε₁,
    by linarith, hm0_pos, hm1_pos, inv_anti₀ hm0_pos hm01, hinvN, hsigX _ h400,
    hsigX _ (h400.trans hm01), hsigY⟩

end ParamsAndRegularity

/-! ### 3. Horizontal Step-Size Estimates (Lemma 1, `\label{eq:mesh-x-sizes}`) -/

section HorizontalSteps

variable {N k : ℕ} {tau p delta mu0Val mu1Val ε₁ : ℝ}

private lemma hx_left_mono_general {N : ℕ} {tau p mu0Val mu1Val : ℝ}
    (hN4 : 4 ∣ N) (hN : 0 < N) (htau : 0 < tau) (hp : 0 < p)
    (hm0 : 0 < mu0Val) (hm01 : mu0Val⁻¹ < 1) {i j : ℕ} (hij : i ≤ j) (hj : j + 1 ≤ N / 4) :
    bakhvalovX N tau p mu0Val mu1Val (i + 1) - bakhvalovX N tau p mu0Val mu1Val i ≤
      bakhvalovX N tau p mu0Val mu1Val (j + 1) - bakhvalovX N tau p mu0Val mu1Val j := by
  rw [hx_left_eq_log hN4 hN hm0 hm01 (by omega), hx_left_eq_log hN4 hN hm0 hm01 hj]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hdi1 := leftDenom_pos (inv_pos.mpr hm0) hm01 hN4 hN (by omega : i + 1 ≤ N / 4)
  have hdj1 := leftDenom_pos (inv_pos.mpr hm0) hm01 hN4 hN hj
  have hdi := leftDenom_pos (inv_pos.mpr hm0) hm01 hN4 hN (by omega : i ≤ N / 4)
  refine Real.log_le_log (div_pos hdi hdi1) ?_
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have h1m : 0 ≤ 1 - mu0Val⁻¹ := by linarith
  have hratio : ∀ r, 0 < leftDenom mu0Val⁻¹ N (r + 1) →
      leftDenom mu0Val⁻¹ N r / leftDenom mu0Val⁻¹ N (r + 1) =
        1 + 4 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹ / leftDenom mu0Val⁻¹ N (r + 1) := fun r hr ↦ by
    rw [show leftDenom mu0Val⁻¹ N r =
      leftDenom mu0Val⁻¹ N (r + 1) + 4 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹ by
      linarith [leftDenom_sub_succ mu0Val⁻¹ hN r], add_div, div_self hr.ne']
  rw [hratio i hdi1, hratio j hdj1]
  have hdle : leftDenom mu0Val⁻¹ N (j + 1) ≤ leftDenom mu0Val⁻¹ N (i + 1) := by
    dsimp [leftDenom]
    nlinarith [div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right hij 1)) hNpos.le]
  linarith [div_le_div_of_nonneg_left (show 0 ≤ 4 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹ by positivity)
    hdj1 hdle]

/-- Horizontal step sizes increase monotonically across the left layer `0 ≤ i ≤ j ≤ N / 4 - 2`. -/
theorem hx_mono_left (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ N / 4 - 2) :
    (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx i ≤
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx j := by
  have hN8 := h.N_ge_eight; have hN4 := h.four_dvd
  exact hx_left_mono_general hN4 h.N_pos h.tau_pos h.p_pos h.mu0_pos
    (lt_of_le_of_lt h.inv_mu0_le_eighth (by norm_num)) hij (by omega)

/-- Lower bound on the finest left horizontal step `h_{x,0} ≥ (7 τ / (2 p)) μ₀⁻¹ N⁻¹`. -/
theorem hx_zero_ge (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    (7 * tau / (2 * p)) * mu0Val⁻¹ * (N : ℝ)⁻¹ ≤
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx 0 := by
  have hN8 := h.N_ge_eight; have hN4 := h.four_dvd
  have htau := h.tau_pos; have hp := h.p_pos; have hm0 := h.mu0_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr h.N_pos
  have hbd := (hx_left_step_bounds (mu1Val := mu1Val) hN4 h.N_pos htau hp hm0
    (lt_of_le_of_lt h.inv_mu0_le_eighth (by norm_num)) (i := 0) (by omega)).1
  rw [leftDenom_zero, div_one] at hbd; rw [TensorMesh.hx_def, bakhvalovMesh_x]
  refine le_trans ?_ hbd
  rw [show (7 * tau / (2 * p)) * mu0Val⁻¹ * (N : ℝ)⁻¹ =
    (tau / (p * mu0Val)) * (4 * (7 / 8 : ℝ) * (N : ℝ)⁻¹) by
    field_simp [hp.ne', hm0.ne', hNpos.ne']; ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by linarith [h.inv_mu0_le_eighth]) (inv_nonneg.mpr hNpos.le))
    (by positivity)

/-- Penultimate left-layer horizontal step bounds
  `(τ / (4 p)) μ₀⁻¹ ≤ h_{x, N/4 - 2} ≤ (τ / p) μ₀⁻¹`. -/
theorem hx_left_penult_bounds (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    (tau / (4 * p)) * mu0Val⁻¹ ≤
        (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx (N / 4 - 2) ∧
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx (N / 4 - 2) ≤ (tau / p) * mu0Val⁻¹ := by
  have hN8 := h.N_ge_eight; have hN4 := h.four_dvd; have hN := h.N_pos
  have htau := h.tau_pos; have hp := h.p_pos; have hm0 := h.mu0_pos
  have hm0_8 := h.inv_mu0_le_eighth; have hm0_N := h.inv_mu0_le_inv_N
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hbd := hx_left_step_bounds (mu1Val := mu1Val) hN4 hN htau hp hm0
    (lt_of_le_of_lt hm0_8 (by norm_num)) (i := N / 4 - 2) (by omega)
  rw [show N / 4 - 2 + 1 = N / 4 - 1 by omega, leftDenom_quarter_sub_two mu0Val⁻¹ hN4 hN8,
    leftDenom_quarter_sub_one mu0Val⁻¹ hN4 hN] at hbd
  rw [TensorMesh.hx_def, bakhvalovMesh_x, show N / 4 - 2 + 1 = N / 4 - 1 by omega]
  have h1m : 0 < 1 - mu0Val⁻¹ := by linarith
  constructor
  · have hlow : (1 / 4 : ℝ) ≤
        4 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹ / (mu0Val⁻¹ + 8 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [show (7 / 8 : ℝ) ≤ 1 - mu0Val⁻¹ by linarith, inv_pos.mpr hNpos]
    exact (le_of_eq (by field_simp [hp.ne', hm0.ne'])).trans
      ((mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ tau / (p * mu0Val))).trans hbd.1)
  · have hup : 4 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹ / (mu0Val⁻¹ + 4 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹) ≤ 1 :=
      by rw [div_le_one (by positivity)]; linarith [inv_pos.mpr hm0]
    exact hbd.2.trans
      ((mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ tau / (p * mu0Val))).trans_eq
        (by field_simp [hp.ne', hm0.ne']))

/-- Left transition-cell horizontal step bounds
  `(τ / (2 p)) μ₀⁻¹ ≤ h_{x, N/4 - 1} ≤ (4 τ / p) N⁻¹`. -/
theorem hx_left_trans_bounds (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    (tau / (2 * p)) * mu0Val⁻¹ ≤
        (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx (N / 4 - 1) ∧
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx (N / 4 - 1) ≤
        (4 * tau / p) * (N : ℝ)⁻¹ := by
  have hN8 := h.N_ge_eight; have hN4 := h.four_dvd; have hN := h.N_pos
  have htau := h.tau_pos; have hp := h.p_pos; have hm0 := h.mu0_pos
  have hm0_8 := h.inv_mu0_le_eighth; have hm0_N := h.inv_mu0_le_inv_N
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hbd := hx_left_step_bounds (mu1Val := mu1Val) hN4 hN htau hp hm0
    (lt_of_le_of_lt hm0_8 (by norm_num)) (i := N / 4 - 1) (by omega)
  rw [show N / 4 - 1 + 1 = N / 4 by omega, leftDenom_quarter_sub_one mu0Val⁻¹ hN4 hN,
    leftDenom_quarter mu0Val⁻¹ hN4 hN] at hbd
  rw [TensorMesh.hx_def, bakhvalovMesh_x, show N / 4 - 1 + 1 = N / 4 by omega]
  have h1m : 0 < 1 - mu0Val⁻¹ := by linarith
  constructor
  · have hlow : (1 / 2 : ℝ) ≤
        4 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹ / (mu0Val⁻¹ + 4 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [show (7 / 8 : ℝ) ≤ 1 - mu0Val⁻¹ by linarith, inv_pos.mpr hNpos]
    exact (le_of_eq (by field_simp [hp.ne', hm0.ne'])).trans
      ((mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ tau / (p * mu0Val))).trans hbd.1)
  · refine hbd.2.trans ?_
    rw [show (tau / (p * mu0Val)) * (4 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹ / mu0Val⁻¹) =
      (4 * tau / p) * (N : ℝ)⁻¹ * (1 - mu0Val⁻¹) by field_simp [hp.ne', hm0.ne', hNpos.ne']]
    exact mul_le_of_le_one_right (by positivity) (by linarith [inv_pos.mpr hm0])

/-- Uniform middle-region horizontal step bounds `N⁻¹ ≤ h_{x,i} ≤ 2 N⁻¹` for
  `N / 4 ≤ i ≤ 3 * N / 4 - 1`. -/
theorem hx_mid_bounds (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) {i : ℕ}
    (hi1 : N / 4 ≤ i) (hi2 : i ≤ 3 * N / 4 - 1) :
    (N : ℝ)⁻¹ ≤ (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx i ∧
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx i ≤ 2 * (N : ℝ)⁻¹ := by
  have hN8 := h.N_ge_eight; have hN4 := h.four_dvd; have hN := h.N_pos
  have hNi : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  rw [TensorMesh.hx_def, bakhvalovMesh_x, bakhvalovX_mid_step_eq hN4 hN hi1 (by omega)]
  have hsig_nonneg : ∀ m : ℝ, 0 < m → m⁻¹ ≤ 1 / 8 → 0 ≤ sigmaX tau p m := fun m hm hm8 ↦ by
    have := mul_le_mul_of_nonneg_left hm8 hm.le; rw [mul_inv_cancel₀ hm.ne'] at this
    have := h.tau_pos; have := h.p_pos
    rw [sigmaX_def]; exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have := hsig_nonneg _ h.mu0_pos h.inv_mu0_le_eighth
  have := hsig_nonneg _ h.mu1_pos h.inv_mu1_le_eighth
  constructor <;> nlinarith [h.sigmaX0_le, h.sigmaX1_le]

private lemma hx_right_eq_symm_left {N : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N)
    (tau p delta mu0Val mu1Val ε₁ : ℝ) {i : ℕ} (hi : 3 * N / 4 ≤ i) (hiN : i < N) :
    (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx i =
      (bakhvalovMesh N tau p delta mu1Val mu1Val ε₁).hx (N - 1 - i) := by
  have href := hx_bakhvalovMesh_sub hN4 hN tau p delta mu0Val mu1Val ε₁ (i := N - 1 - i) (by omega)
  rw [show N - 1 - (N - 1 - i) = i by omega] at href
  rw [href, TensorMesh.hx_def, TensorMesh.hx_def, bakhvalovMesh_x, bakhvalovMesh_x,
    bakhvalovX_eq_left (by omega : N - 1 - i + 1 ≤ N / 4),
    bakhvalovX_eq_left (by omega : N - 1 - i ≤ N / 4),
    bakhvalovX_eq_left (by omega : N - 1 - i + 1 ≤ N / 4),
    bakhvalovX_eq_left (by omega : N - 1 - i ≤ N / 4)]

/-- Right transition-cell horizontal step bounds
  `(τ / (2 p)) μ₁⁻¹ ≤ h_{x, 3N/4} ≤ (4 τ / p) N⁻¹`. -/
theorem hx_right_trans_bounds (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    (tau / (2 * p)) * mu1Val⁻¹ ≤
        (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx (3 * N / 4) ∧
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx (3 * N / 4) ≤
        (4 * tau / p) * (N : ℝ)⁻¹ := by
  have hN := h.N_pos; have hN4 := h.four_dvd; have hN8 := h.N_ge_eight
  rw [hx_right_eq_symm_left hN4 hN _ _ _ _ _ _ le_rfl (by omega),
    show N - 1 - 3 * N / 4 = N / 4 - 1 by omega]
  exact hx_left_trans_bounds h.swap_right

/-- Penultimate right-layer horizontal step bounds
  `(τ / (4 p)) μ₁⁻¹ ≤ h_{x, 3N/4 + 1} ≤ (τ / p) μ₁⁻¹`. -/
theorem hx_right_penult_bounds (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    (tau / (4 * p)) * mu1Val⁻¹ ≤
        (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx (3 * N / 4 + 1) ∧
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx (3 * N / 4 + 1) ≤
        (tau / p) * mu1Val⁻¹ := by
  have hN := h.N_pos; have hN4 := h.four_dvd; have hN8 := h.N_ge_eight
  rw [hx_right_eq_symm_left hN4 hN _ _ _ _ _ _ (by omega) (by omega),
    show N - 1 - (3 * N / 4 + 1) = N / 4 - 2 by omega]
  exact hx_left_penult_bounds h.swap_right

/-- Horizontal step sizes decrease monotonically across `3 * N / 4 + 1 ≤ i ≤ j ≤ N - 1`. -/
theorem hx_anti_right (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) {i j : ℕ}
    (hi : 3 * N / 4 + 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N - 1) :
    (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx j ≤
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx i := by
  have hN := h.N_pos; have hN8 := h.N_ge_eight; rcases h.four_dvd with ⟨m, rfl⟩
  rw [hx_right_eq_symm_left ⟨m, rfl⟩ hN _ _ _ _ _ _ (i := j) (by omega) (by omega),
    hx_right_eq_symm_left ⟨m, rfl⟩ hN _ _ _ _ _ _ (i := i) (by omega) (by omega)]
  exact hx_mono_left h.swap_right (by omega) (by omega)

/-- Lower bound on the finest right horizontal step `h_{x, N - 1} ≥ (7 τ / (2 p)) μ₁⁻¹ N⁻¹`. -/
theorem hx_last_ge (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    (7 * tau / (2 * p)) * mu1Val⁻¹ * (N : ℝ)⁻¹ ≤
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx (N - 1) := by
  have hN := h.N_pos; have hN4 := h.four_dvd; have hN8 := h.N_ge_eight
  rw [hx_right_eq_symm_left hN4 hN _ _ _ _ _ _ (by omega) (by omega),
    show N - 1 - (N - 1) = 0 by omega]
  exact hx_zero_ge h.swap_right

/-- Left penultimate horizontal node bound `x_{N/4 - 2} ≤ (τ / p) μ₀⁻¹ ln N`. -/
theorem x_left_penult_le (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).x (N / 4 - 2) ≤
      (tau / p) * mu0Val⁻¹ * Real.log (N : ℝ) := by
  have hN := h.N_pos; have hN4 := h.four_dvd; have hN8 := h.N_ge_eight
  have htau := h.tau_pos; have hp := h.p_pos; have hm0 := h.mu0_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [bakhvalovMesh_x, bakhvalovX_eq_left (by omega : N / 4 - 2 ≤ N / 4), phiBakhvalov0_def]
  change (tau / (p * mu0Val)) * -Real.log (leftDenom mu0Val⁻¹ N (N / 4 - 2)) ≤ _
  rw [leftDenom_quarter_sub_two mu0Val⁻¹ hN4 hN8]
  have hd_ge : (N : ℝ)⁻¹ ≤ mu0Val⁻¹ + 8 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹ := by
    nlinarith [h.inv_mu0_le_eighth, inv_pos.mpr hm0, inv_pos.mpr hNpos]
  have hlog : -Real.log (mu0Val⁻¹ + 8 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹) ≤ Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (inv_pos.mpr hNpos) hd_ge; rw [Real.log_inv] at h1; linarith
  exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by field_simp [hp.ne', hm0.ne'])

/-- Right penultimate horizontal node bound `1 - x_{3N/4 + 2} ≤ (τ / p) μ₁⁻¹ ln N`. -/
theorem one_sub_x_right_trans_le (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    1 - (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).x (3 * N / 4 + 2) ≤
      (tau / p) * mu1Val⁻¹ * Real.log (N : ℝ) := by
  have hN := h.N_pos; have hN4 := h.four_dvd; have hN8 := h.N_ge_eight
  rw [bakhvalovMesh_x, show 3 * N / 4 + 2 = N - (N / 4 - 2) by omega,
    bakhvalovX_sub hN4 hN tau p mu0Val mu1Val (by omega : N / 4 - 2 ≤ N), sub_sub_cancel,
    bakhvalovX_eq_left (by omega : N / 4 - 2 ≤ N / 4)]
  have hleft := x_left_penult_le h.swap_right
  rwa [bakhvalovMesh_x, bakhvalovX_eq_left (by omega : N / 4 - 2 ≤ N / 4)] at hleft

/-- Global horizontal step-size bounds valid for every `i < N`:
  `min (τ / (2 p)) 1 * μ₁⁻¹ * N⁻¹ ≤ h_{x,i} ≤ max (4 τ / p) 2 * N⁻¹`. -/
theorem hx_global_bounds (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    {i : ℕ} (hi : i < N) :
    min (tau / (2 * p)) 1 * mu1Val⁻¹ * (N : ℝ)⁻¹ ≤
        (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx i ∧
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx i ≤
        max (4 * tau / p) 2 * (N : ℝ)⁻¹ := by
  have hN := h.N_pos; have hN4 := h.four_dvd; have hN8 := h.N_ge_eight
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have htau := h.tau_pos; have hp := h.p_pos; have hm0 := h.mu0_pos; have hm1 := h.mu1_pos
  have hm10 := h.inv_mu1_le_inv_mu0; have hm0N := h.inv_mu0_le_inv_N
  have hm1N : mu1Val⁻¹ ≤ (N : ℝ)⁻¹ := hm10.trans hm0N
  have hinv_le1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
  have h7 : tau / (2 * p) ≤ 7 * tau / (2 * p) := by
    have : 0 ≤ tau / (2 * p) := by positivity
    linarith [show 7 * tau / (2 * p) = 7 * (tau / (2 * p)) by ring]
  have h4 : tau / p ≤ 4 * tau / p := by
    linarith [show 0 ≤ tau / p by positivity, show 4 * tau / p = 4 * (tau / p) by ring]
  by_cases h1 : i ≤ N / 4 - 2
  · exact ⟨(calc min (tau / (2 * p)) 1 * mu1Val⁻¹ * (N : ℝ)⁻¹
        ≤ (tau / (2 * p)) * mu1Val⁻¹ * (N : ℝ)⁻¹ := by gcongr; exact min_le_left _ _
      _ ≤ (7 * tau / (2 * p)) * mu0Val⁻¹ * (N : ℝ)⁻¹ := by gcongr).trans
      ((hx_zero_ge h).trans (hx_mono_left h (Nat.zero_le i) h1)),
    ((hx_mono_left h h1 le_rfl).trans (hx_left_penult_bounds h).2).trans
      (by calc (tau / p) * mu0Val⁻¹ ≤ (4 * tau / p) * (N : ℝ)⁻¹ := by gcongr
        _ ≤ max (4 * tau / p) 2 * (N : ℝ)⁻¹ := by gcongr; exact le_max_left _ _)⟩
  · by_cases h2 : i = N / 4 - 1
    · subst h2; rcases hx_left_trans_bounds h with ⟨hl, hu⟩
      exact ⟨(calc min (tau / (2 * p)) 1 * mu1Val⁻¹ * (N : ℝ)⁻¹
          ≤ (tau / (2 * p)) * mu0Val⁻¹ * 1 := by gcongr; exact min_le_left _ _
        _ = (tau / (2 * p)) * mu0Val⁻¹ := mul_one _).trans hl,
        hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hNpos.le))⟩
    · by_cases h3 : i ≤ 3 * N / 4 - 1
      · rcases hx_mid_bounds h (by omega) h3 with ⟨hl, hu⟩
        have hm1_le1 : mu1Val⁻¹ ≤ 1 := h.inv_mu1_le_eighth.trans (by norm_num)
        exact ⟨(calc min (tau / (2 * p)) 1 * mu1Val⁻¹ * (N : ℝ)⁻¹
            ≤ 1 * 1 * (N : ℝ)⁻¹ := by gcongr; exact min_le_right _ _
          _ = (N : ℝ)⁻¹ := by ring).trans hl,
          hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hNpos.le))⟩
      · by_cases h4' : i = 3 * N / 4
        · subst h4'; rcases hx_right_trans_bounds h with ⟨hl, hu⟩
          exact ⟨(calc min (tau / (2 * p)) 1 * mu1Val⁻¹ * (N : ℝ)⁻¹
              ≤ (tau / (2 * p)) * mu1Val⁻¹ * 1 := by gcongr; exact min_le_left _ _
            _ = (tau / (2 * p)) * mu1Val⁻¹ := mul_one _).trans hl,
            hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hNpos.le))⟩
        · exact ⟨(calc min (tau / (2 * p)) 1 * mu1Val⁻¹ * (N : ℝ)⁻¹
              ≤ (tau / (2 * p)) * mu1Val⁻¹ * (N : ℝ)⁻¹ := by gcongr; exact min_le_left _ _
            _ ≤ (7 * tau / (2 * p)) * mu1Val⁻¹ * (N : ℝ)⁻¹ := by gcongr).trans
            ((hx_last_ge h).trans (hx_anti_right h (by omega) (by omega) le_rfl)),
          ((hx_anti_right h le_rfl (by omega) (by omega)).trans (hx_right_penult_bounds h).2).trans
            (by calc (tau / p) * mu1Val⁻¹ ≤ (4 * tau / p) * (N : ℝ)⁻¹ := by gcongr
              _ ≤ max (4 * tau / p) 2 * (N : ℝ)⁻¹ := by gcongr; exact le_max_left _ _)⟩

end HorizontalSteps

/-! ### 4. Vertical Step-Size Estimates (Lemma 2, `\label{eq:mesh-y-sizes}`) and Erratum 1 -/

section VerticalSteps

variable {N k : ℕ} {tau p delta mu0Val mu1Val ε₁ c0 : ℝ}

/-- Lower-bound constant `C₁ = τ / (δ (√c₀ + 8))` for penultimate vertical layer steps. -/
def meshYC1 (tau delta c0 : ℝ) : ℝ := tau / (delta * (Real.sqrt c0 + 8))
/-- Lower-bound constant `C₂ = τ / (δ (√c₀ + 4))` for transition vertical layer steps. -/
def meshYC2 (tau delta c0 : ℝ) : ℝ := tau / (delta * (Real.sqrt c0 + 4))
theorem meshYC1_def (tau delta c0 : ℝ) :
    meshYC1 tau delta c0 = tau / (delta * (Real.sqrt c0 + 8)) := rfl
theorem meshYC2_def (tau delta c0 : ℝ) :
    meshYC2 tau delta c0 = tau / (delta * (Real.sqrt c0 + 4)) := rfl
theorem meshYC1_pos (htau : 0 < tau) (hd : 0 < delta) : 0 < meshYC1 tau delta c0 := by
  rw [meshYC1_def]; have := Real.sqrt_nonneg c0; positivity
theorem meshYC2_pos (htau : 0 < tau) (hd : 0 < delta) : 0 < meshYC2 tau delta c0 := by
  rw [meshYC2_def]; have := Real.sqrt_nonneg c0; positivity

private lemma hy_eq_hx_symm (N : ℕ) (tau p delta mu0Val mu1Val ε₁ : ℝ) (j : ℕ) :
    (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy j =
      bakhvalovX N tau delta (Real.sqrt ε₁)⁻¹ (Real.sqrt ε₁)⁻¹ (j + 1) -
        bakhvalovX N tau delta (Real.sqrt ε₁)⁻¹ (Real.sqrt ε₁)⁻¹ j := by
  rw [TensorMesh.hy_def, bakhvalovMesh_y, bakhvalovY_eq_bakhvalovX, bakhvalovY_eq_bakhvalovX]

private lemma hy_bottom_step_bounds (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    {j : ℕ} (hj : j + 1 ≤ N / 4) :
    ((tau / delta) * Real.sqrt ε₁) *
        (4 * (1 - Real.sqrt ε₁) * (N : ℝ)⁻¹ / leftDenom (Real.sqrt ε₁) N j) ≤
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy j ∧
    (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy j ≤
      ((tau / delta) * Real.sqrt ε₁) *
        (4 * (1 - Real.sqrt ε₁) * (N : ℝ)⁻¹ / leftDenom (Real.sqrt ε₁) N (j + 1)) := by
  have hsε := Real.sqrt_pos.mpr h.eps1_pos
  have hbd := hx_left_step_bounds (mu0Val := (Real.sqrt ε₁)⁻¹) (mu1Val := (Real.sqrt ε₁)⁻¹)
    h.four_dvd h.N_pos h.tau_pos h.delta_pos (inv_pos.mpr hsε)
    (by rw [inv_inv]; linarith [h.sqrt_eps1_le]) hj
  rwa [inv_inv, show tau / (delta * (Real.sqrt ε₁)⁻¹) = (tau / delta) * Real.sqrt ε₁ by
    rw [div_mul_eq_div_div, div_inv_eq_mul], ← hy_eq_hx_symm] at hbd

/-- Vertical step sizes increase monotonically across the bottom layer `0 ≤ i ≤ j ≤ N / 4 - 2`. -/
theorem hy_mono_left (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ N / 4 - 2) :
    (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy i ≤
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy j := by
  have hN8 := h.N_ge_eight; have hN4 := h.four_dvd; have hsε := Real.sqrt_pos.mpr h.eps1_pos
  rw [hy_eq_hx_symm, hy_eq_hx_symm]
  exact hx_left_mono_general hN4 h.N_pos h.tau_pos h.delta_pos (inv_pos.mpr hsε)
    (by rw [inv_inv]; linarith [h.sqrt_eps1_le]) hij (by omega)

/-- Lower bound on the finest bottom vertical step `h_{y,0} ≥ (τ / δ) √ε₁ N⁻¹`. -/
theorem hy_zero_ge (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    (tau / delta) * Real.sqrt ε₁ * (N : ℝ)⁻¹ ≤
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy 0 := by
  have hN8 := h.N_ge_eight; have hN4 := h.four_dvd
  have hbd := (hy_bottom_step_bounds h (j := 0) (by omega)).1; rw [leftDenom_zero, div_one] at hbd
  have h1m : (1 : ℝ) ≤ 4 * (1 - Real.sqrt ε₁) := by linarith [h.sqrt_eps1_le]
  have htau := h.tau_pos; have hd := h.delta_pos
  exact (calc (tau / delta) * Real.sqrt ε₁ * (N : ℝ)⁻¹
      = (tau / delta) * Real.sqrt ε₁ * (1 * (N : ℝ)⁻¹) := by ring
    _ ≤ (tau / delta) * Real.sqrt ε₁ * (4 * (1 - Real.sqrt ε₁) * (N : ℝ)⁻¹) := by gcongr).trans hbd

private lemma sqrt_eps1_le_of_eps1_le {N : ℕ} {c0 ε₁ : ℝ} (hN : 0 < N) (hc0 : 0 ≤ c0)
    (hε : ε₁ ≤ c0 * (N : ℝ) ^ (-2 : ℤ)) : Real.sqrt ε₁ ≤ Real.sqrt c0 * (N : ℝ)⁻¹ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [show c0 * (N : ℝ) ^ (-2 : ℤ) = c0 * ((N : ℝ)⁻¹) ^ 2 by rw [zpow_neg, zpow_two, inv_pow, sq]]
    at hε
  exact (Real.sqrt_le_sqrt hε).trans_eq
    (by rw [Real.sqrt_mul hc0, Real.sqrt_sq (inv_nonneg.mpr hNpos.le)])

private lemma hy_denom_lower_aux {s N c0 m : ℝ} (hs : 0 < s) (hs34 : s ≤ 3 / 4) (hN : 0 < N)
    (hm : 0 < m) (hsN : s ≤ Real.sqrt c0 * N⁻¹) :
    1 / (Real.sqrt c0 + m) ≤ 4 * (1 - s) * N⁻¹ / (s + m * (1 - s) * N⁻¹) := by
  have h1s : 1 / 4 ≤ 1 - s := by linarith
  have hsc0 : 0 ≤ Real.sqrt c0 := Real.sqrt_nonneg c0; have hNi : 0 < N⁻¹ := inv_pos.mpr hN
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hm_le : m * (1 - s) * N⁻¹ ≤ m * N⁻¹ :=
    mul_le_mul_of_nonneg_right (show m * (1 - s) ≤ m by nlinarith) hNi.le
  have h2 := mul_le_mul_of_nonneg_left (show N⁻¹ ≤ 4 * (1 - s) * N⁻¹ by nlinarith)
    (show 0 ≤ Real.sqrt c0 + m by positivity)
  linarith

/-- Penultimate bottom-layer vertical step bounds `C₁ √ε₁ ≤ h_{y, N/4 - 2} ≤ (τ / δ) √ε₁`. -/
theorem hy_left_penult_bounds (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    (hc0 : 0 < c0) (hε : ε₁ ≤ c0 * (N : ℝ) ^ (-2 : ℤ)) :
    meshYC1 tau delta c0 * Real.sqrt ε₁ ≤
        (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy (N / 4 - 2) ∧
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy (N / 4 - 2) ≤
        (tau / delta) * Real.sqrt ε₁ := by
  have hN := h.N_pos; have hN4 := h.four_dvd; have hN8 := h.N_ge_eight
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have htau := h.tau_pos; have hd := h.delta_pos; have hsε := Real.sqrt_pos.mpr h.eps1_pos
  have hbd := hy_bottom_step_bounds h (j := N / 4 - 2) (by omega)
  rw [show N / 4 - 2 + 1 = N / 4 - 1 by omega, leftDenom_quarter_sub_two (Real.sqrt ε₁) hN4 hN8,
    leftDenom_quarter_sub_one (Real.sqrt ε₁) hN4 hN] at hbd
  constructor
  · have hmul := mul_le_mul_of_nonneg_left (hy_denom_lower_aux hsε h.sqrt_eps1_le hNpos
      (by norm_num : (0 : ℝ) < 8) (sqrt_eps1_le_of_eps1_le hN hc0.le hε))
      (by positivity : 0 ≤ (tau / delta) * Real.sqrt ε₁)
    exact (le_of_eq (by rw [meshYC1_def]; field_simp [hd.ne'])).trans (hmul.trans hbd.1)
  · have h1m : 0 < 1 - Real.sqrt ε₁ := by linarith [h.sqrt_eps1_le]
    exact hbd.2.trans (mul_le_of_le_one_right (by positivity)
      (by rw [div_le_one (by positivity)]; linarith))

/-- Bottom transition-cell vertical step bounds `C₂ √ε₁ ≤ h_{y, N/4 - 1} ≤ (4 τ / δ) N⁻¹`. -/
theorem hy_left_trans_bounds (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    (hc0 : 0 < c0) (hε : ε₁ ≤ c0 * (N : ℝ) ^ (-2 : ℤ)) :
    meshYC2 tau delta c0 * Real.sqrt ε₁ ≤
        (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy (N / 4 - 1) ∧
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy (N / 4 - 1) ≤
        (4 * tau / delta) * (N : ℝ)⁻¹ := by
  have hN := h.N_pos; have hN4 := h.four_dvd; have hN8 := h.N_ge_eight
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have htau := h.tau_pos; have hd := h.delta_pos; have hsε := Real.sqrt_pos.mpr h.eps1_pos
  have hbd := hy_bottom_step_bounds h (j := N / 4 - 1) (by omega)
  rw [show N / 4 - 1 + 1 = N / 4 by omega, leftDenom_quarter_sub_one (Real.sqrt ε₁) hN4 hN,
    leftDenom_quarter (Real.sqrt ε₁) hN4 hN] at hbd
  constructor
  · have hmul := mul_le_mul_of_nonneg_left (hy_denom_lower_aux hsε h.sqrt_eps1_le hNpos
      (by norm_num : (0 : ℝ) < 4) (sqrt_eps1_le_of_eps1_le hN hc0.le hε))
      (by positivity : 0 ≤ (tau / delta) * Real.sqrt ε₁)
    exact (le_of_eq (by rw [meshYC2_def]; field_simp [hd.ne'])).trans (hmul.trans hbd.1)
  · refine hbd.2.trans ?_
    rw [show ((tau / delta) * Real.sqrt ε₁) *
      (4 * (1 - Real.sqrt ε₁) * (N : ℝ)⁻¹ / Real.sqrt ε₁) =
      (4 * tau / delta) * (N : ℝ)⁻¹ * (1 - Real.sqrt ε₁) by
      field_simp [hd.ne', hsε.ne', hNpos.ne']]
    exact mul_le_of_le_one_right (by positivity) (by linarith)

/-- Uniform middle-region vertical step bounds `N⁻¹ ≤ h_{y,j} ≤ 2 N⁻¹` for
  `N / 4 ≤ j ≤ 3 * N / 4 - 1`. -/
theorem hy_mid_bounds (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) {j : ℕ}
    (hj1 : N / 4 ≤ j) (hj2 : j ≤ 3 * N / 4 - 1) :
    (N : ℝ)⁻¹ ≤ (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy j ∧
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy j ≤ 2 * (N : ℝ)⁻¹ := by
  have hN := h.N_pos; have hN4 := h.four_dvd; have hN8 := h.N_ge_eight
  have hNi : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  rw [hy_eq_hx_symm, bakhvalovX_mid_step_eq hN4 hN hj1 (by omega), ← sigmaY_eq_sigmaX]
  have hsε := Real.sqrt_pos.mpr h.eps1_pos
  have hsy_ge : 0 ≤ sigmaY tau delta ε₁ := by
    have := h.tau_pos; have := h.delta_pos
    rw [sigmaY_def]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [inv_anti₀ hsε h.sqrt_eps1_le]))
  constructor <;> nlinarith [h.sigmaY_le]

/-- Top transition-cell vertical step bounds `C₂ √ε₁ ≤ h_{y, 3N/4} ≤ (4 τ / δ) N⁻¹`. -/
theorem hy_right_trans_bounds (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    (hc0 : 0 < c0) (hε : ε₁ ≤ c0 * (N : ℝ) ^ (-2 : ℤ)) :
    meshYC2 tau delta c0 * Real.sqrt ε₁ ≤
        (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy (3 * N / 4) ∧
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy (3 * N / 4) ≤
        (4 * tau / delta) * (N : ℝ)⁻¹ := by
  have hN := h.N_pos; have hN4 := h.four_dvd; have hN8 := h.N_ge_eight
  have href := hy_bakhvalovMesh_sub hN4 hN tau p delta mu0Val mu1Val ε₁ (j := N / 4 - 1) (by omega)
  rw [show N - 1 - (N / 4 - 1) = 3 * N / 4 by omega] at href
  rw [href]; exact hy_left_trans_bounds h hc0 hε

/-- Penultimate top-layer vertical step bounds `C₁ √ε₁ ≤ h_{y, 3N/4 + 1} ≤ (τ / δ) √ε₁`. -/
theorem hy_right_penult_bounds (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    (hc0 : 0 < c0) (hε : ε₁ ≤ c0 * (N : ℝ) ^ (-2 : ℤ)) :
    meshYC1 tau delta c0 * Real.sqrt ε₁ ≤
        (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy (3 * N / 4 + 1) ∧
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy (3 * N / 4 + 1) ≤
        (tau / delta) * Real.sqrt ε₁ := by
  have hN := h.N_pos; have hN4 := h.four_dvd; have hN8 := h.N_ge_eight
  have href := hy_bakhvalovMesh_sub hN4 hN tau p delta mu0Val mu1Val ε₁ (j := N / 4 - 2) (by omega)
  rw [show N - 1 - (N / 4 - 2) = 3 * N / 4 + 1 by omega] at href
  rw [href]; exact hy_left_penult_bounds h hc0 hε

/-- Vertical step sizes decrease monotonically across `3 * N / 4 + 1 ≤ i ≤ j ≤ N - 1`. -/
theorem hy_anti_right (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) {i j : ℕ}
    (hi : 3 * N / 4 + 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N - 1) :
    (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy j ≤
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy i := by
  have hN := h.N_pos; have hN8 := h.N_ge_eight; rcases h.four_dvd with ⟨m, rfl⟩
  have hrefi := hy_bakhvalovMesh_sub ⟨m, rfl⟩ hN tau p delta mu0Val mu1Val ε₁
    (j := 4 * m - 1 - i) (by omega)
  have hrefj := hy_bakhvalovMesh_sub ⟨m, rfl⟩ hN tau p delta mu0Val mu1Val ε₁
    (j := 4 * m - 1 - j) (by omega)
  rw [show 4 * m - 1 - (4 * m - 1 - i) = i by omega] at hrefi
  rw [show 4 * m - 1 - (4 * m - 1 - j) = j by omega] at hrefj
  rw [hrefi, hrefj]; exact hy_mono_left h (by omega) (by omega)

/-- Lower bound on the finest top vertical step `h_{y, N - 1} ≥ (τ / δ) √ε₁ N⁻¹`. -/
theorem hy_last_ge (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    (tau / delta) * Real.sqrt ε₁ * (N : ℝ)⁻¹ ≤
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy (N - 1) := by
  have href := hy_bakhvalovMesh_sub h.four_dvd h.N_pos tau p delta mu0Val mu1Val ε₁ (j := 0) h.N_pos
  rw [Nat.sub_zero] at href; rw [href]; exact hy_zero_ge h

/-- From `√ε₁ ≤ 3/4` and `σ_y ≤ 1/4`, the vertical scale factor satisfies `(τ / δ) √ε₁ ≤ 1`. -/
theorem tau_div_delta_mul_sqrt_eps1_le_one
    (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    (tau / delta) * Real.sqrt ε₁ ≤ 1 := by
  have hsε := Real.sqrt_pos.mpr h.eps1_pos
  have hlog43 : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
    have h1 := (log_ratio_bounds (a := 1) (b := 4 / 3) zero_lt_one (by norm_num)).1
    norm_num at h1; exact h1
  have hlog_ge : (1 / 4 : ℝ) ≤ Real.log (Real.sqrt ε₁)⁻¹ :=
    hlog43.trans (Real.log_le_log (by norm_num) (by linarith [inv_anti₀ hsε h.sqrt_eps1_le]))
  have hsy : (tau / delta) * Real.sqrt ε₁ * Real.log (Real.sqrt ε₁)⁻¹ ≤ 1 / 4 := h.sigmaY_le
  have hpos : 0 ≤ (tau / delta) * Real.sqrt ε₁ := by
    have := h.tau_pos; have := h.delta_pos; positivity
  nlinarith

/-- Global vertical step-size bounds valid for every `j < N`:
  `(τ / δ) √ε₁ N⁻¹ ≤ h_{y,j} ≤ max (4 τ / δ) 2 * N⁻¹`. -/
theorem hy_global_bounds (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    {j : ℕ} (hj : j < N) :
    (tau / delta) * Real.sqrt ε₁ * (N : ℝ)⁻¹ ≤
        (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy j ∧
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy j ≤
        max (4 * tau / delta) 2 * (N : ℝ)⁻¹ := by
  have hN := h.N_pos; have hN4 := h.four_dvd; have hN8 := h.N_ge_eight
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNi : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hNpos.le
  have htau := h.tau_pos; have hd := h.delta_pos; have hsε := Real.sqrt_pos.mpr h.eps1_pos
  have hbottom : ∀ r, r + 1 ≤ N / 4 →
      (tau / delta) * Real.sqrt ε₁ * (N : ℝ)⁻¹ ≤
        (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy r ∧
      (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy r ≤
        max (4 * tau / delta) 2 * (N : ℝ)⁻¹ := fun r hr ↦ by
    have hmono : (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy 0 ≤
        (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy r := by
      rw [hy_eq_hx_symm, hy_eq_hx_symm]
      exact hx_left_mono_general hN4 hN htau hd (inv_pos.mpr hsε)
        (by rw [inv_inv]; linarith [h.sqrt_eps1_le]) (Nat.zero_le r) hr
    have hden_ge : Real.sqrt ε₁ ≤ leftDenom (Real.sqrt ε₁) N (r + 1) := by
      have hrle := (div_le_div_of_nonneg_right (Nat.cast_le.mpr hr) hNpos.le).trans_eq
        (cast_quarter_div hN4 hN)
      dsimp [leftDenom]; nlinarith [h.sqrt_eps1_le]
    have h1m_pos : 0 < 1 - Real.sqrt ε₁ := by linarith [h.sqrt_eps1_le]
    have hfrac : 4 * (1 - Real.sqrt ε₁) * (N : ℝ)⁻¹ / leftDenom (Real.sqrt ε₁) N (r + 1) ≤
        4 * (N : ℝ)⁻¹ / Real.sqrt ε₁ :=
      (div_le_div_of_nonneg_left (by positivity) hsε hden_ge).trans
        (div_le_div_of_nonneg_right (by nlinarith) hsε.le)
    have hup : (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy r ≤
        (4 * tau / delta) * (N : ℝ)⁻¹ :=
      (hy_bottom_step_bounds h hr).2.trans
        ((mul_le_mul_of_nonneg_left hfrac (by positivity)).trans_eq
          (by field_simp [hd.ne', hsε.ne', hNpos.ne']))
    exact ⟨(hy_zero_ge h).trans hmono,
      hup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hNi)⟩
  by_cases h1 : j + 1 ≤ N / 4
  · exact hbottom j h1
  · by_cases h2 : j ≤ 3 * N / 4 - 1
    · rcases hy_mid_bounds h (by omega) h2 with ⟨hl, hu⟩
      exact ⟨(mul_le_of_le_one_left hNi (tau_div_delta_mul_sqrt_eps1_le_one h)).trans hl,
        hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hNi)⟩
    · have href := hy_bakhvalovMesh_sub hN4 hN tau p delta mu0Val mu1Val ε₁
        (j := N - 1 - j) (by omega)
      rw [show N - 1 - (N - 1 - j) = j by omega] at href
      rw [href]; exact hbottom (N - 1 - j) (by omega)

/-- Counterexample showing that replacing `δ` with `p` in the vertical step upper bound
  `h_{y, N/4 - 2} ≤ (τ / δ) √ε₁` fails on admissible benchmark parameters (`exampleCoeffs`,
  `p = 1/2`, `δ = 1/4`, `k = 1`, `τ = 2`, `N = 8`, `ε₁ = 10⁻⁶`, `ε₂ = 10⁻³`). -/
theorem counterexample_lemma2_printed_hy_upper :
    let ε₁ : ℝ := (10 : ℝ) ^ (-6 : ℤ)
    let ε₂ : ℝ := (10 : ℝ) ^ (-3 : ℤ)
    let T : TensorMesh := exampleCoeffs.bakhvalovMesh 8 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
    InExampleParamRange ε₁ ε₂ ∧
      exampleCoeffs.IsCoerciveCoeffs 1 1 1 ε₂ ∧
      IsAssumption1Regime exampleCoeffs (1 / 2) (1 / 4) 1 (1 / 4) ε₂ ∧
      IsBakhvalovMeshParams 8 1 2 (1 / 2) (1 / 4)
        (mu0 exampleCoeffs.maxB 1 ε₁ ε₂) (mu1 1 1 ε₁ ε₂) ε₁ ∧
      ε₁ ≤ 1 * (8 : ℝ) ^ (-2 : ℤ) ∧
      (2 / (1 / 2 : ℝ)) * Real.sqrt ε₁ < T.hy (8 / 4 - 2) := by
  intro ε₁ ε₂ T
  have hR : InExampleParamRange ε₁ ε₂ := inExampleParamRange_upper_corner
  have hco := hR.coercive_and_assumption1Regime
  have hpar := isBakhvalovMeshParams_exampleRange (N := 8) le_rfl (by decide) (by decide) hR
  have hεN : ε₁ ≤ 1 * (8 : ℝ) ^ (-2 : ℤ) := by dsimp [ε₁]; norm_num
  have hsε : Real.sqrt ε₁ = 1 / 1000 := by
    dsimp [ε₁]
    rw [show ((10 : ℝ) ^ (-6 : ℤ)) = (1 / 1000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hhy : T.hy (8 / 4 - 2) = 8 * Real.sqrt ε₁ * (-Real.log (1001 / 2000 : ℝ)) := by
    rw [show 8 / 4 - 2 = 0 by norm_num]; dsimp [T]
    rw [TwoParamCoeffs.bakhvalovMesh_def, TensorMesh.hy_def, bakhvalovMesh_y,
      bakhvalovY_eq_bakhvalovX, bakhvalovY_eq_bakhvalovX, bakhvalovX_zero, sub_zero,
      bakhvalovX_eq_left (by norm_num : 0 + 1 ≤ 8 / 4), phiBakhvalov0_def, inv_inv, hsε]
    norm_num
  have hlog_gt : (1 / 2 : ℝ) < -Real.log (1001 / 2000 : ℝ) := by
    have hexp_lt : Real.exp (1 / 2 : ℝ) < 2000 / 1001 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < (2000 / 1001 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h1 := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) hexp_lt; rw [Real.log_exp] at h1
    linarith [show Real.log (2000 / 1001 : ℝ) = -Real.log (1001 / 2000 : ℝ) by
      rw [← Real.log_inv, inv_div]]
  exact ⟨hR, hco.1, hco.2, hpar, hεN, by rw [hhy, hsε]; nlinarith⟩

end VerticalSteps

/-! ### 5. Exponential-Layer Grading (Lemma 3, `\label{lem:Error-condition}`) and Tail Bounds -/

section GradingAndTails

variable {N k l : ℕ} {tau p delta mu0Val mu1Val ε₁ m c0 : ℝ}

private lemma exp_bakhvalovX_left_eq {N : ℕ} {tau p mu0Val mu1Val : ℝ}
    (hN4 : 4 ∣ N) (hN : 0 < N) (hp : 0 < p) (hm0 : 0 < mu0Val) (hm01 : mu0Val⁻¹ < 1)
    {i : ℕ} (hi : i ≤ N / 4) :
    Real.exp (-p * mu0Val * bakhvalovX N tau p mu0Val mu1Val i) =
      (leftDenom mu0Val⁻¹ N i) ^ tau := by
  have hdi := leftDenom_pos (inv_pos.mpr hm0) hm01 hN4 hN hi
  rw [bakhvalovX_eq_left hi, phiBakhvalov0_def]
  change Real.exp (-p * mu0Val * ((tau / (p * mu0Val)) * -Real.log (leftDenom mu0Val⁻¹ N i))) = _
  rw [show -p * mu0Val * ((tau / (p * mu0Val)) * -Real.log (leftDenom mu0Val⁻¹ N i)) =
    Real.log (leftDenom mu0Val⁻¹ N i) * tau by field_simp [hp.ne', hm0.ne'],
    Real.rpow_def_of_pos hdi]

private lemma left_layer_grading_general {N : ℕ} {tau p mu0Val mu1Val m : ℝ}
    (hN4 : 4 ∣ N) (hN8 : 8 ≤ N) (htau : 0 < tau) (hp : 0 < p)
    (hm0 : 0 < mu0Val) (hm01 : mu0Val⁻¹ < 1) (hm : m ∈ Set.Icc (0 : ℝ) tau)
    {i : ℕ} (hi : i ≤ N / 4 - 2) :
    (bakhvalovX N tau p mu0Val mu1Val (i + 1) - bakhvalovX N tau p mu0Val mu1Val i) ^ m *
        Real.exp (-p * mu0Val * bakhvalovX N tau p mu0Val mu1Val i) ≤
      (max 1 (8 * tau / p)) ^ tau * mu0Val ^ (-m) * (N : ℝ) ^ (-m) := by
  have hN : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdi := leftDenom_pos (inv_pos.mpr hm0) hm01 hN4 hN (by omega : i ≤ N / 4)
  have hdi1 := leftDenom_pos (inv_pos.mpr hm0) hm01 hN4 hN (by omega : i + 1 ≤ N / 4)
  have hdi_le1 : leftDenom mu0Val⁻¹ N i ≤ 1 := by
    dsimp [leftDenom]; have h1m : 0 ≤ 1 - mu0Val⁻¹ := by linarith
    linarith [show 0 ≤ 4 * (1 - mu0Val⁻¹) * ((i : ℝ) / (N : ℝ)) by positivity]
  have hstep_pos : 0 < bakhvalovX N tau p mu0Val mu1Val (i + 1) -
      bakhvalovX N tau p mu0Val mu1Val i := by
    have : 0 < 1 - mu0Val⁻¹ := sub_pos.mpr hm01
    exact lt_of_lt_of_le (by positivity)
      (hx_left_step_bounds (mu1Val := mu1Val) hN4 hN htau hp hm0 hm01 (by omega)).1
  have hstep_up : bakhvalovX N tau p mu0Val mu1Val (i + 1) - bakhvalovX N tau p mu0Val mu1Val i ≤
      (4 * tau / p) * mu0Val⁻¹ * (N : ℝ)⁻¹ * (leftDenom mu0Val⁻¹ N (i + 1))⁻¹ := by
    have h1m : 1 - mu0Val⁻¹ ≤ 1 := by linarith [inv_pos.mpr hm0]
    refine (hx_left_step_bounds (mu1Val := mu1Val) hN4 hN htau hp hm0 hm01 (by omega)).2.trans ?_
    calc (tau / (p * mu0Val)) * (4 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹ / leftDenom mu0Val⁻¹ N (i + 1))
        ≤ (tau / (p * mu0Val)) * (4 * 1 * (N : ℝ)⁻¹ / leftDenom mu0Val⁻¹ N (i + 1)) := by gcongr
      _ = (4 * tau / p) * mu0Val⁻¹ * (N : ℝ)⁻¹ * (leftDenom mu0Val⁻¹ N (i + 1))⁻¹ := by
          field_simp [hp.ne', hm0.ne', hNpos.ne', hdi1.ne']
  have hratio : leftDenom mu0Val⁻¹ N i / leftDenom mu0Val⁻¹ N (i + 1) ≤ 2 := by
    rw [div_le_iff₀ hdi1]
    have hq : leftDenom mu0Val⁻¹ N (N / 4 - 1) ≤ leftDenom mu0Val⁻¹ N (i + 1) := by
      dsimp [leftDenom]
      have hle : ((i + 1 : ℕ) : ℝ) / (N : ℝ) ≤ ((N / 4 - 1 : ℕ) : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hNpos.le
      nlinarith [show 0 ≤ 4 * (1 - mu0Val⁻¹) by linarith]
    rw [leftDenom_quarter_sub_one mu0Val⁻¹ hN4 hN] at hq
    linarith [leftDenom_sub_succ mu0Val⁻¹ hN i, inv_pos.mpr hm0]
  have hpow_step : (bakhvalovX N tau p mu0Val mu1Val (i + 1) -
      bakhvalovX N tau p mu0Val mu1Val i) ^ m ≤
      (4 * tau / p) ^ m * mu0Val ^ (-m) * (N : ℝ) ^ (-m) *
        (leftDenom mu0Val⁻¹ N (i + 1)) ^ (-m) := by
    have h1 := Real.rpow_le_rpow hstep_pos.le hstep_up hm.1
    rwa [Real.mul_rpow (by positivity) (inv_nonneg.mpr hdi1.le),
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hNpos.le),
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hm0.le),
      Real.inv_rpow hm0.le, Real.inv_rpow hNpos.le, Real.inv_rpow hdi1.le,
      ← Real.rpow_neg hm0.le, ← Real.rpow_neg hNpos.le, ← Real.rpow_neg hdi1.le] at h1
  have hd_split : (leftDenom mu0Val⁻¹ N (i + 1)) ^ (-m) * (leftDenom mu0Val⁻¹ N i) ^ tau ≤
      (2 : ℝ) ^ m := by
    have hsplit : (leftDenom mu0Val⁻¹ N i) ^ tau =
        (leftDenom mu0Val⁻¹ N i) ^ (tau - m) * (leftDenom mu0Val⁻¹ N i) ^ m := by
      rw [← Real.rpow_add hdi]; congr 1; ring
    have hratio_pow : (leftDenom mu0Val⁻¹ N i) ^ m * (leftDenom mu0Val⁻¹ N (i + 1)) ^ (-m) ≤
        (2 : ℝ) ^ m := by
      rw [Real.rpow_neg hdi1.le, ← div_eq_mul_inv, ← Real.div_rpow hdi.le hdi1.le]
      exact Real.rpow_le_rpow (div_nonneg hdi.le hdi1.le) hratio hm.1
    calc (leftDenom mu0Val⁻¹ N (i + 1)) ^ (-m) * (leftDenom mu0Val⁻¹ N i) ^ tau
        = (leftDenom mu0Val⁻¹ N i) ^ (tau - m) *
            ((leftDenom mu0Val⁻¹ N i) ^ m * (leftDenom mu0Val⁻¹ N (i + 1)) ^ (-m)) := by
          rw [hsplit]; ring
      _ ≤ 1 * (2 : ℝ) ^ m := mul_le_mul (Real.rpow_le_one hdi.le hdi_le1 (sub_nonneg.mpr hm.2))
          hratio_pow (by positivity) zero_le_one
      _ = (2 : ℝ) ^ m := one_mul _
  have hconst : (4 * tau / p) ^ m * (2 : ℝ) ^ m ≤ (max 1 (8 * tau / p)) ^ tau := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show (4 * tau / p) * 2 = 8 * tau / p by ring]
    exact (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hm.1).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hm.2)
  rw [exp_bakhvalovX_left_eq hN4 hN hp hm0 hm01 (by omega)]
  calc (bakhvalovX N tau p mu0Val mu1Val (i + 1) - bakhvalovX N tau p mu0Val mu1Val i) ^ m *
          (leftDenom mu0Val⁻¹ N i) ^ tau
      ≤ ((4 * tau / p) ^ m * mu0Val ^ (-m) * (N : ℝ) ^ (-m) *
          (leftDenom mu0Val⁻¹ N (i + 1)) ^ (-m)) * (leftDenom mu0Val⁻¹ N i) ^ tau :=
        mul_le_mul_of_nonneg_right hpow_step (by positivity)
    _ = ((4 * tau / p) ^ m * ((leftDenom mu0Val⁻¹ N (i + 1)) ^ (-m) *
          (leftDenom mu0Val⁻¹ N i) ^ tau)) * mu0Val ^ (-m) * (N : ℝ) ^ (-m) := by ring
    _ ≤ ((4 * tau / p) ^ m * (2 : ℝ) ^ m) * mu0Val ^ (-m) * (N : ℝ) ^ (-m) := by gcongr
    _ ≤ (max 1 (8 * tau / p)) ^ tau * mu0Val ^ (-m) * (N : ℝ) ^ (-m) := by gcongr

/-- Left horizontal exponential-layer grading estimate for `0 ≤ i ≤ N / 4 - 2` and `m ∈ [0, τ]`. -/
theorem hx_rpow_mul_exp_left_le (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    (hm : m ∈ Set.Icc (0 : ℝ) tau) {i : ℕ} (hi : i ≤ N / 4 - 2) :
    ((bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx i) ^ m *
        Real.exp (-p * mu0Val * (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).x i) ≤
      (max 1 (8 * tau / p)) ^ tau * mu0Val ^ (-m) * (N : ℝ) ^ (-m) :=
  left_layer_grading_general h.four_dvd h.N_ge_eight h.tau_pos h.p_pos h.mu0_pos
    (lt_of_le_of_lt h.inv_mu0_le_eighth (by norm_num)) hm hi

/-- Right horizontal exponential-layer grading estimate for `3 * N / 4 + 1 ≤ i ≤ N - 1` and
  `m ∈ [0, τ]`. -/
theorem hx_rpow_mul_exp_right_le (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    (hm : m ∈ Set.Icc (0 : ℝ) tau) {i : ℕ} (hi1 : 3 * N / 4 + 1 ≤ i) (hi2 : i ≤ N - 1) :
    ((bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx i) ^ m *
        Real.exp (-p * mu1Val * (1 - (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).x (i + 1))) ≤
      (max 1 (8 * tau / p)) ^ tau * mu1Val ^ (-m) * (N : ℝ) ^ (-m) := by
  have hN := h.N_pos; have hN8 := h.N_ge_eight; rcases h.four_dvd with ⟨r, rfl⟩
  rw [hx_right_eq_symm_left ⟨r, rfl⟩ hN _ _ _ _ _ _ (by omega) (by omega), bakhvalovMesh_x,
    show i + 1 = 4 * r - (4 * r - 1 - i) by omega,
    bakhvalovX_sub ⟨r, rfl⟩ hN tau p mu0Val mu1Val (by omega : 4 * r - 1 - i ≤ 4 * r),
    sub_sub_cancel, bakhvalovX_eq_left (by omega : 4 * r - 1 - i ≤ 4 * r / 4)]
  have hleft := hx_rpow_mul_exp_left_le h.swap_right hm (i := 4 * r - 1 - i) (by omega)
  rwa [bakhvalovMesh_x, bakhvalovX_eq_left (by omega : 4 * r - 1 - i ≤ 4 * r / 4)] at hleft

/-- Bottom vertical parabolic-layer grading estimate for `0 ≤ j ≤ N / 4 - 2` and `m ∈ [0, τ]`. -/
theorem hy_rpow_mul_exp_bottom_le (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    (hm : m ∈ Set.Icc (0 : ℝ) tau) {j : ℕ} (hj : j ≤ N / 4 - 2) :
    ((bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy j) ^ m *
        Real.exp (-delta * (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).y j / Real.sqrt ε₁) ≤
      (max 1 (8 * tau / delta)) ^ tau * ε₁ ^ (m / 2) * (N : ℝ) ^ (-m) := by
  have hε₁ := h.eps1_pos; have hsε := Real.sqrt_pos.mpr hε₁
  have hgen := left_layer_grading_general (mu0Val := (Real.sqrt ε₁)⁻¹)
    (mu1Val := (Real.sqrt ε₁)⁻¹) h.four_dvd h.N_ge_eight h.tau_pos h.delta_pos (inv_pos.mpr hsε)
    (by rw [inv_inv]; linarith [h.sqrt_eps1_le]) hm hj
  have hpow : ((Real.sqrt ε₁)⁻¹) ^ (-m) = ε₁ ^ (m / 2) := by
    rw [Real.inv_rpow hsε.le, Real.rpow_neg hsε.le, inv_inv, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hε₁.le]; congr 1; ring
  have hexp_arg : -delta * (Real.sqrt ε₁)⁻¹ *
      bakhvalovX N tau delta (Real.sqrt ε₁)⁻¹ (Real.sqrt ε₁)⁻¹ j =
      -delta * bakhvalovY N tau delta ε₁ j / Real.sqrt ε₁ := by
    rw [bakhvalovY_eq_bakhvalovX]; ring
  rwa [hy_eq_hx_symm, bakhvalovMesh_y, ← hexp_arg, ← hpow]

/-- Top vertical parabolic-layer grading estimate for `3 * N / 4 + 1 ≤ j ≤ N - 1` and
  `m ∈ [0, τ]`. -/
theorem hy_rpow_mul_exp_top_le (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    (hm : m ∈ Set.Icc (0 : ℝ) tau) {j : ℕ} (hj1 : 3 * N / 4 + 1 ≤ j) (hj2 : j ≤ N - 1) :
    ((bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy j) ^ m *
        Real.exp (-delta * (1 - (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).y (j + 1)) /
          Real.sqrt ε₁) ≤
      (max 1 (8 * tau / delta)) ^ tau * ε₁ ^ (m / 2) * (N : ℝ) ^ (-m) := by
  have hN := h.N_pos; have hN8 := h.N_ge_eight; rcases h.four_dvd with ⟨r, rfl⟩
  have href := hy_bakhvalovMesh_sub ⟨r, rfl⟩ hN tau p delta mu0Val mu1Val ε₁
    (j := 4 * r - 1 - j) (by omega)
  rw [show 4 * r - 1 - (4 * r - 1 - j) = j by omega] at href
  rw [href, bakhvalovMesh_y, show j + 1 = 4 * r - (4 * r - 1 - j) by omega,
    bakhvalovY_sub ⟨r, rfl⟩ hN tau delta ε₁ (by omega : 4 * r - 1 - j ≤ 4 * r), sub_sub_cancel]
  exact hy_rpow_mul_exp_bottom_le h hm (j := 4 * r - 1 - j) (by omega)

/-- Natural-number exponent specialization of `hx_rpow_mul_exp_left_le`. -/
theorem hx_pow_mul_exp_left_le (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    (hl : (l : ℝ) ≤ tau) {i : ℕ} (hi : i ≤ N / 4 - 2) :
    ((bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx i) ^ l *
        Real.exp (-p * mu0Val * (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).x i) ≤
      (max 1 (8 * tau / p)) ^ tau * mu0Val ^ (-(l : ℝ)) * (N : ℝ) ^ (-(l : ℝ)) := by
  simpa [Real.rpow_natCast] using hx_rpow_mul_exp_left_le h ⟨Nat.cast_nonneg l, hl⟩ hi

/-- Natural-number exponent specialization of `hx_rpow_mul_exp_right_le`. -/
theorem hx_pow_mul_exp_right_le (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    (hl : (l : ℝ) ≤ tau) {i : ℕ} (hi1 : 3 * N / 4 + 1 ≤ i) (hi2 : i ≤ N - 1) :
    ((bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx i) ^ l *
        Real.exp (-p * mu1Val * (1 - (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).x (i + 1))) ≤
      (max 1 (8 * tau / p)) ^ tau * mu1Val ^ (-(l : ℝ)) * (N : ℝ) ^ (-(l : ℝ)) := by
  simpa [Real.rpow_natCast] using hx_rpow_mul_exp_right_le h ⟨Nat.cast_nonneg l, hl⟩ hi1 hi2

/-- Natural-number exponent specialization of `hy_rpow_mul_exp_bottom_le`. -/
theorem hy_pow_mul_exp_bottom_le (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    (hl : (l : ℝ) ≤ tau) {j : ℕ} (hj : j ≤ N / 4 - 2) :
    ((bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy j) ^ l *
        Real.exp (-delta * (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).y j / Real.sqrt ε₁) ≤
      (max 1 (8 * tau / delta)) ^ tau * ε₁ ^ ((l : ℝ) / 2) * (N : ℝ) ^ (-(l : ℝ)) := by
  simpa [Real.rpow_natCast] using hy_rpow_mul_exp_bottom_le h ⟨Nat.cast_nonneg l, hl⟩ hj

/-- Natural-number exponent specialization of `hy_rpow_mul_exp_top_le`. -/
theorem hy_pow_mul_exp_top_le (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    (hl : (l : ℝ) ≤ tau) {j : ℕ} (hj1 : 3 * N / 4 + 1 ≤ j) (hj2 : j ≤ N - 1) :
    ((bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hy j) ^ l *
        Real.exp (-delta * (1 - (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).y (j + 1)) /
          Real.sqrt ε₁) ≤
      (max 1 (8 * tau / delta)) ^ tau * ε₁ ^ ((l : ℝ) / 2) * (N : ℝ) ^ (-(l : ℝ)) := by
  simpa [Real.rpow_natCast] using hy_rpow_mul_exp_top_le h ⟨Nat.cast_nonneg l, hl⟩ hj1 hj2

/-- Left transition-point exponential tail bound `exp(-p μ₀ x_{N/4 - 1}) ≤ 5 ^ τ * N ^ (-τ)`. -/
theorem exp_x_left_trans_le (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    Real.exp (-p * mu0Val * (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).x (N / 4 - 1)) ≤
      (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau) := by
  have hN := h.N_pos; have hN4 := h.four_dvd; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp := h.p_pos; have hm0 := h.mu0_pos
  have hm01 : mu0Val⁻¹ < 1 := lt_of_le_of_lt h.inv_mu0_le_eighth (by norm_num)
  rw [bakhvalovMesh_x, exp_bakhvalovX_left_eq hN4 hN hp hm0 hm01 (by omega),
    leftDenom_quarter_sub_one mu0Val⁻¹ hN4 hN]
  have hle : mu0Val⁻¹ + 4 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹ ≤ 5 * (N : ℝ)⁻¹ := by
    nlinarith [h.inv_mu0_le_inv_N, inv_pos.mpr hm0, inv_pos.mpr hNpos]
  have h1m : 0 ≤ 1 - mu0Val⁻¹ := by linarith
  have h0 : 0 ≤ mu0Val⁻¹ + 4 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹ := by positivity
  calc (mu0Val⁻¹ + 4 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹) ^ tau
      ≤ (5 * (N : ℝ)⁻¹) ^ tau := Real.rpow_le_rpow h0 hle h.tau_pos.le
    _ = (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau) := by
        rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr hNpos.le), Real.inv_rpow hNpos.le,
          Real.rpow_neg hNpos.le]

/-- Exact left transition-point exponential `exp(-p μ₀ x_{N/4}) = μ₀ ^ (-τ)`. -/
theorem exp_x_quarter_eq (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    Real.exp (-p * mu0Val * (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).x (N / 4)) =
      mu0Val ^ (-tau) := by
  rw [bakhvalovMesh_x, exp_bakhvalovX_left_eq h.four_dvd h.N_pos h.p_pos h.mu0_pos
    (lt_of_le_of_lt h.inv_mu0_le_eighth (by norm_num)) le_rfl,
    leftDenom_quarter mu0Val⁻¹ h.four_dvd h.N_pos, Real.inv_rpow h.mu0_pos.le,
    Real.rpow_neg h.mu0_pos.le]

/-- Right transition-point exponential tail bound
  `exp(-p μ₁ (1 - x_{3N/4 + 1})) ≤ 5 ^ τ * N ^ (-τ)`. -/
theorem exp_one_sub_x_right_trans_le (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    Real.exp (-p * mu1Val *
        (1 - (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).x (3 * N / 4 + 1))) ≤
      (5 : ℝ) ^ tau * (N : ℝ) ^ (-tau) := by
  have hN := h.N_pos; have hN4 := h.four_dvd; have hN8 := h.N_ge_eight
  rw [bakhvalovMesh_x, show 3 * N / 4 + 1 = N - (N / 4 - 1) by omega,
    bakhvalovX_sub hN4 hN tau p mu0Val mu1Val (by omega : N / 4 - 1 ≤ N), sub_sub_cancel,
    bakhvalovX_eq_left (by omega : N / 4 - 1 ≤ N / 4)]
  have hleft := exp_x_left_trans_le h.swap_right
  rwa [bakhvalovMesh_x, bakhvalovX_eq_left (by omega : N / 4 - 1 ≤ N / 4)] at hleft

/-- Exact right transition-point exponential `exp(-p μ₁ (1 - x_{3N/4})) = μ₁ ^ (-τ)`. -/
theorem exp_one_sub_x_three_quarters_eq
    (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    Real.exp (-p * mu1Val * (1 - (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).x (3 * N / 4))) =
      mu1Val ^ (-tau) := by
  have hN := h.N_pos; have hN4 := h.four_dvd
  rw [bakhvalovMesh_x, show 3 * N / 4 = N - N / 4 by omega,
    bakhvalovX_sub hN4 hN tau p mu0Val mu1Val (by omega : N / 4 ≤ N), sub_sub_cancel,
    bakhvalovX_eq_left le_rfl]
  have hleft := exp_x_quarter_eq h.swap_right
  rwa [bakhvalovMesh_x, bakhvalovX_eq_left le_rfl] at hleft

/-- Bottom vertical transition-point tail bound
  `exp(-δ y_{N/4 - 1} / √ε₁) ≤ (√c₀ + 4) ^ τ * N ^ (-τ)` under `ε₁ ≤ c₀ N⁻²`. -/
theorem exp_y_bottom_trans_le (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    (hc0 : 0 < c0) (hε : ε₁ ≤ c0 * (N : ℝ) ^ (-2 : ℤ)) :
    Real.exp (-delta * (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).y (N / 4 - 1) /
        Real.sqrt ε₁) ≤
      (Real.sqrt c0 + 4) ^ tau * (N : ℝ) ^ (-tau) := by
  have hN := h.N_pos; have hN4 := h.four_dvd; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hd := h.delta_pos; have hsε := Real.sqrt_pos.mpr h.eps1_pos
  rw [show -delta * (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).y (N / 4 - 1) / Real.sqrt ε₁ =
      -delta * (Real.sqrt ε₁)⁻¹ *
        bakhvalovX N tau delta (Real.sqrt ε₁)⁻¹ (Real.sqrt ε₁)⁻¹ (N / 4 - 1) by
      rw [bakhvalovMesh_y, bakhvalovY_eq_bakhvalovX]; ring,
    exp_bakhvalovX_left_eq hN4 hN hd (inv_pos.mpr hsε)
      (by rw [inv_inv]; linarith [h.sqrt_eps1_le]) (by omega),
    inv_inv, leftDenom_quarter_sub_one (Real.sqrt ε₁) hN4 hN]
  have hsε_N := sqrt_eps1_le_of_eps1_le hN hc0.le hε
  have hle : Real.sqrt ε₁ + 4 * (1 - Real.sqrt ε₁) * (N : ℝ)⁻¹ ≤
      (Real.sqrt c0 + 4) * (N : ℝ)⁻¹ := by nlinarith [inv_pos.mpr hNpos]
  have h1s : 0 ≤ 1 - Real.sqrt ε₁ := by linarith [h.sqrt_eps1_le]
  have h0 : 0 ≤ Real.sqrt ε₁ + 4 * (1 - Real.sqrt ε₁) * (N : ℝ)⁻¹ := by positivity
  calc (Real.sqrt ε₁ + 4 * (1 - Real.sqrt ε₁) * (N : ℝ)⁻¹) ^ tau
      ≤ ((Real.sqrt c0 + 4) * (N : ℝ)⁻¹) ^ tau := Real.rpow_le_rpow h0 hle h.tau_pos.le
    _ = (Real.sqrt c0 + 4) ^ tau * (N : ℝ) ^ (-tau) := by
        rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hNpos.le), Real.inv_rpow hNpos.le,
          Real.rpow_neg hNpos.le]

/-- Exact bottom vertical transition-point exponential `exp(-δ y_{N/4} / √ε₁) = ε₁ ^ (τ / 2)`. -/
theorem exp_y_quarter_eq (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    Real.exp (-delta * (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).y (N / 4) / Real.sqrt ε₁) =
      ε₁ ^ (tau / 2) := by
  have hsε := Real.sqrt_pos.mpr h.eps1_pos
  rw [show -delta * (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).y (N / 4) / Real.sqrt ε₁ =
      -delta * (Real.sqrt ε₁)⁻¹ *
        bakhvalovX N tau delta (Real.sqrt ε₁)⁻¹ (Real.sqrt ε₁)⁻¹ (N / 4) by
      rw [bakhvalovMesh_y, bakhvalovY_eq_bakhvalovX]; ring,
    exp_bakhvalovX_left_eq h.four_dvd h.N_pos h.delta_pos (inv_pos.mpr hsε)
      (by rw [inv_inv]; linarith [h.sqrt_eps1_le]) le_rfl,
    inv_inv, leftDenom_quarter (Real.sqrt ε₁) h.four_dvd h.N_pos, Real.sqrt_eq_rpow,
    ← Real.rpow_mul h.eps1_pos.le]
  congr 1; ring

/-- Top vertical transition-point tail bound
  `exp(-δ (1 - y_{3N/4 + 1}) / √ε₁) ≤ (√c₀ + 4) ^ τ * N ^ (-τ)` under `ε₁ ≤ c₀ N⁻²`. -/
theorem exp_one_sub_y_top_trans_le (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    (hc0 : 0 < c0) (hε : ε₁ ≤ c0 * (N : ℝ) ^ (-2 : ℤ)) :
    Real.exp (-delta * (1 - (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).y (3 * N / 4 + 1)) /
        Real.sqrt ε₁) ≤
      (Real.sqrt c0 + 4) ^ tau * (N : ℝ) ^ (-tau) := by
  have hN := h.N_pos; have hN4 := h.four_dvd; have hN8 := h.N_ge_eight
  rw [bakhvalovMesh_y, show 3 * N / 4 + 1 = N - (N / 4 - 1) by omega,
    bakhvalovY_sub hN4 hN tau delta ε₁ (by omega : N / 4 - 1 ≤ N), sub_sub_cancel]
  exact exp_y_bottom_trans_le h hc0 hε

/-- Exact top vertical transition-point exponential
  `exp(-δ (1 - y_{3N/4}) / √ε₁) = ε₁ ^ (τ / 2)`. -/
theorem exp_one_sub_y_three_quarters_eq
    (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    Real.exp (-delta * (1 - (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).y (3 * N / 4)) /
        Real.sqrt ε₁) =
      ε₁ ^ (tau / 2) := by
  have hN := h.N_pos; have hN4 := h.four_dvd
  rw [bakhvalovMesh_y, show 3 * N / 4 = N - N / 4 by omega,
    bakhvalovY_sub hN4 hN tau delta ε₁ (by omega : N / 4 ≤ N), sub_sub_cancel]
  exact exp_y_quarter_eq h

end GradingAndTails

/-! ### 6. Refined Transition-Cell Estimate (Lemma 4, `\label{eq:better-mesh}`) -/

section RefinedTransitionStep

variable {N k : ℕ} {tau p delta mu0Val mu1Val ε₁ η : ℝ}

private lemma log_le_rpow_div {x η : ℝ} (hx : 1 ≤ x) (hη : 0 < η) :
    Real.log x ≤ x ^ η / η := by
  have hxpos : 0 < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos η)
  rw [Real.log_rpow hxpos] at h1; exact (le_div_iff₀ hη).mpr (by linarith)

/-- Refined left transition-cell step bound for `η ∈ (0, 1]`:
  `h_{x, N/4 - 1} ≤ (τ / p) * (ln 5 + η⁻¹) * μ₀ ^ (η - 1) * N ^ (-η)`. -/
theorem hx_left_trans_rpow_le (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    (hη : η ∈ Set.Ioc (0 : ℝ) 1) :
    (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx (N / 4 - 1) ≤
      (tau / p) * (Real.log 5 + η⁻¹) * mu0Val ^ (η - 1) * (N : ℝ) ^ (-η) := by
  have hN := h.N_pos; have hN4 := h.four_dvd; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have htau := h.tau_pos; have hp := h.p_pos; have hm0 := h.mu0_pos
  have hm01 : mu0Val⁻¹ < 1 := lt_of_le_of_lt h.inv_mu0_le_eighth (by norm_num)
  have hq_ge1 : (1 : ℝ) ≤ (N : ℝ)⁻¹ * mu0Val := by
    have hmul := mul_le_mul_of_nonneg_right h.inv_mu0_le_inv_N hm0.le
    rwa [inv_mul_cancel₀ hm0.ne'] at hmul
  rw [TensorMesh.hx_def, bakhvalovMesh_x, hx_left_eq_log hN4 hN hm0 hm01 (by omega),
    show N / 4 - 1 + 1 = N / 4 by omega, leftDenom_quarter_sub_one mu0Val⁻¹ hN4 hN,
    leftDenom_quarter mu0Val⁻¹ hN4 hN]
  have harg_le : (mu0Val⁻¹ + 4 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹) / mu0Val⁻¹ ≤
      5 * ((N : ℝ)⁻¹ * mu0Val) := by
    rw [div_le_iff₀ (inv_pos.mpr hm0),
      show 5 * ((N : ℝ)⁻¹ * mu0Val) * mu0Val⁻¹ = 5 * (N : ℝ)⁻¹ by field_simp [hm0.ne']]
    nlinarith [h.inv_mu0_le_inv_N, inv_pos.mpr hm0, inv_pos.mpr hNpos]
  have harg_pos : 0 < (mu0Val⁻¹ + 4 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹) / mu0Val⁻¹ := by
    have : 0 < 1 - mu0Val⁻¹ := sub_pos.mpr hm01; positivity
  have hlog1 : Real.log ((mu0Val⁻¹ + 4 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹) / mu0Val⁻¹) ≤
      Real.log 5 + Real.log ((N : ℝ)⁻¹ * mu0Val) :=
    (Real.log_le_log harg_pos harg_le).trans_eq (Real.log_mul (by norm_num) (by positivity))
  have hlog_tot : Real.log ((mu0Val⁻¹ + 4 * (1 - mu0Val⁻¹) * (N : ℝ)⁻¹) / mu0Val⁻¹) ≤
      (Real.log 5 + η⁻¹) * ((N : ℝ)⁻¹ * mu0Val) ^ η := by
    have hpow_ge1 := Real.one_le_rpow hq_ge1 hη.1.le
    have hlog5 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)
    have hdiv : ((N : ℝ)⁻¹ * mu0Val) ^ η / η = η⁻¹ * ((N : ℝ)⁻¹ * mu0Val) ^ η := by ring
    linarith [hlog1, log_le_rpow_div hq_ge1 hη.1,
      show Real.log 5 ≤ Real.log 5 * ((N : ℝ)⁻¹ * mu0Val) ^ η by nlinarith]
  refine (mul_le_mul_of_nonneg_left hlog_tot (by positivity : 0 ≤ tau / (p * mu0Val))).trans_eq ?_
  rw [Real.mul_rpow (inv_nonneg.mpr hNpos.le) hm0.le, Real.inv_rpow hNpos.le,
    ← Real.rpow_neg hNpos.le]
  have hm0_split : mu0Val⁻¹ * mu0Val ^ η = mu0Val ^ (η - 1) := by
    rw [show mu0Val⁻¹ = mu0Val ^ (-1 : ℝ) by rw [Real.rpow_neg_one], ← Real.rpow_add hm0]
    congr 1; ring
  calc (tau / (p * mu0Val)) * ((Real.log 5 + η⁻¹) * ((N : ℝ) ^ (-η) * mu0Val ^ η))
      = (tau / p) * (Real.log 5 + η⁻¹) * (mu0Val⁻¹ * mu0Val ^ η) * (N : ℝ) ^ (-η) := by
        field_simp [hp.ne', hm0.ne']
    _ = (tau / p) * (Real.log 5 + η⁻¹) * mu0Val ^ (η - 1) * (N : ℝ) ^ (-η) := by rw [hm0_split]

/-- Refined right transition-cell step bound for `η ∈ (0, 1]`:
  `h_{x, 3N/4} ≤ (τ / p) * (ln 5 + η⁻¹) * μ₁ ^ (η - 1) * N ^ (-η)`. -/
theorem hx_right_trans_rpow_le (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁)
    (hη : η ∈ Set.Ioc (0 : ℝ) 1) :
    (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx (3 * N / 4) ≤
      (tau / p) * (Real.log 5 + η⁻¹) * mu1Val ^ (η - 1) * (N : ℝ) ^ (-η) := by
  have hN := h.N_pos; have hN4 := h.four_dvd; have hN8 := h.N_ge_eight
  rw [hx_right_eq_symm_left hN4 hN _ _ _ _ _ _ le_rfl (by omega),
    show N - 1 - 3 * N / 4 = N / 4 - 1 by omega]
  exact hx_left_trans_rpow_le h.swap_right hη

/-- Square-root (`η = 1 / 2`) specialization of `hx_right_trans_rpow_le`:
  `h_{x, 3N/4} ≤ (τ / p) * (ln 5 + 2) * μ₁ ^ (-1/2) * N ^ (-1/2)`. -/
theorem hx_right_trans_sqrt_le (h : IsBakhvalovMeshParams N k tau p delta mu0Val mu1Val ε₁) :
    (bakhvalovMesh N tau p delta mu0Val mu1Val ε₁).hx (3 * N / 4) ≤
      (tau / p) * (Real.log 5 + 2) * mu1Val ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h1 := hx_right_trans_rpow_le h (η := 1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at h1 ⊢; exact h1

end RefinedTransitionStep

end Papers.arxiv_2011_12718
