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

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Numerical Test Problem and Explicit Layer Decomposition (`arXiv:2011.12718v1`, §6)

Formalizes the concrete two-parameter singularly perturbed benchmark boundary value problem from
Section 6 (`\eqref{eq:test-1}`) on the unit square `(0, 1)²`:
`-ε₁ Δu + ε₂ (2 - x) u_x + u = f(x, y)` in `Ω`, `u|_{∂Ω} = 0`.

We verify smoothness, norm evaluations (`b_* = 2`, `‖b'‖_∞ = 1`, `‖c‖_∞ = 1`), coercivity with
`λ = β = γ = 1` (`ε₂ ≥ 0`), agreement of the Section 6 characteristic root formulas with `mu0`
and `mu1`, the Assumption 1 parameter regime on `R(ε₁, ε₂) = (0, 10⁻⁶] × (0, 10⁻³]`, classical BVP
satisfaction and corner compatibility (`\eqref{eq:I-condition-4}`) for `exampleExactSol`, an
explicit separable nine-component decomposition `exampleDecomp` satisfying Assumption 1 uniformly
with constant `C = 1` for every polynomial degree `k : ℕ`, and the Section 6 energy error and
convergence-rate identities (`\eqref{eq:energy-test}`–`\eqref{eq:convergence-test}`).

## Main declarations
- `Papers.«arxiv-2011.12718».exampleB`, `Papers.«arxiv-2011.12718».exampleC`,
  `Papers.«arxiv-2011.12718».exampleCoeffs`,
  `Papers.«arxiv-2011.12718».isCoerciveCoeffs_exampleCoeffs`,
  `Papers.«arxiv-2011.12718».exampleMu0_eq`, `Papers.«arxiv-2011.12718».exampleMu1_eq`,
  `Papers.«arxiv-2011.12718».InExampleParamRange`,
  `Papers.«arxiv-2011.12718».isAssumption1Regime_exampleCoeffs`
- `Papers.«arxiv-2011.12718».exampleExactSol`, `Papers.«arxiv-2011.12718».exampleRHS`,
  `Papers.«arxiv-2011.12718».isDirichletBC_exampleExactSol`,
  `Papers.«arxiv-2011.12718».isClassicalSolution_exampleExactSol`,
  `Papers.«arxiv-2011.12718».isZeroAtCorners_exampleRHS`,
  `Papers.«arxiv-2011.12718».exampleExactSol_center_pos`,
  `Papers.«arxiv-2011.12718».exampleExactSolPrinted`,
  `Papers.«arxiv-2011.12718».counterexample_exampleExactSolPrinted_unbounded_assumption1`
- `Papers.«arxiv-2011.12718».exampleXS`, `Papers.«arxiv-2011.12718».exampleX10`,
  `Papers.«arxiv-2011.12718».exampleX11`, `Papers.«arxiv-2011.12718».exampleYS`,
  `Papers.«arxiv-2011.12718».exampleY20`, `Papers.«arxiv-2011.12718».exampleY21`,
  `Papers.«arxiv-2011.12718».exampleDecomp`,
  `Papers.«arxiv-2011.12718».decomposesOnClosed_exampleDecomp`,
  `Papers.«arxiv-2011.12718».smoothComponents_exampleDecomp`,
  `Papers.«arxiv-2011.12718».hasComponentBounds_exampleDecomp`,
  `Papers.«arxiv-2011.12718».isAssumption1_exampleDecomp`,
  `Papers.«arxiv-2011.12718».exampleEnergyError`, `Papers.«arxiv-2011.12718».convergenceRate`,
  `Papers.«arxiv-2011.12718».convergenceRate_rpow`

## Source correspondence
- `V6-11-20.tex`: Section 6 (`\eqref{eq:test-1}`,
  `\label{eq:real solution}`, `\label{eq:energy-test}`, `\label{eq:convergence-test}`).

## Formalization notes
- In Section 6 (`\label{eq:real solution}`, line 2267), the displayed exact solution writes the
  parabolic boundary-layer factors as `(1 - exp(y / √ε₁))(1 - exp((1 - y) / √ε₁))` without minus
  signs in the exponents. With positive exponents `+y / √ε₁` and `+(1 - y) / √ε₁`, the function
  diverges exponentially at `(1/2, 1/2)` as `ε₁ → 0⁺` within `R(ε₁, ε₂)` and admits no uniform
  Assumption 1 decomposition (`counterexample_exampleExactSolPrinted_unbounded_assumption1`).
  Restoring `-y / √ε₁` and `-(1 - y) / √ε₁` in `exampleExactSol` yields genuine parabolic layers at
  `y = 0` and `y = 1` satisfying Assumption 1 with uniform constant `C = 1` for every degree `k`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2011_12718

open FiniteElement.AnisotropicLagrange Set

/-! ### 1. Test Problem Coefficients, Characteristic Scales, and Parameter Range -/

section CoefficientsAndRegime

/-- Convection coefficient `b(x) = 2 - x` of the Section 6 test problem `\eqref{eq:test-1}`. -/
def exampleB (x : ℝ) : ℝ := 2 - x
/-- Reaction coefficient `c(x) = 1` of the Section 6 test problem `\eqref{eq:test-1}`. -/
def exampleC : ℝ → ℝ := fun _ ↦ 1
/-- Bundled PDE coefficients `(b(x), c(x)) = (2 - x, 1)` for `\eqref{eq:test-1}`. -/
def exampleCoeffs : TwoParamCoeffs := ⟨exampleB, exampleC⟩

theorem exampleB_def : exampleB = fun x ↦ 2 - x := rfl
theorem exampleC_def : exampleC = fun _ ↦ 1 := rfl
theorem exampleCoeffs_def : exampleCoeffs = ⟨exampleB, exampleC⟩ := rfl
@[simp, grind =] theorem exampleB_apply (x : ℝ) : exampleB x = 2 - x := rfl
@[simp, grind =] theorem exampleC_apply (x : ℝ) : exampleC x = 1 := rfl
@[simp, grind =] theorem exampleCoeffs_b : exampleCoeffs.b = exampleB := rfl
@[simp, grind =] theorem exampleCoeffs_c : exampleCoeffs.c = exampleC := rfl

/-- Smoothness `b ∈ C^n(ℝ)` for arbitrary regularity order `n`. -/
theorem contDiff_exampleB {n : WithTop ℕ∞} : ContDiff ℝ n exampleB := contDiff_const.sub contDiff_id
/-- Smoothness `c ∈ C^n(ℝ)` for arbitrary regularity order `n`. -/
theorem contDiff_exampleC {n : WithTop ℕ∞} : ContDiff ℝ n exampleC := contDiff_const
/-- Continuity of `exampleB`. -/
theorem continuous_exampleB : Continuous exampleB := (contDiff_exampleB (n := 0)).continuous
/-- Continuity of `exampleC`. -/
theorem continuous_exampleC : Continuous exampleC := continuous_const

/-- First derivative `b'(x) = -1` of `exampleB`. -/
@[simp] theorem deriv_exampleB : deriv exampleB = fun _ ↦ -1 := by
  ext x; exact (((hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id x)).deriv).trans (by norm_num)
/-- First derivative `c'(x) = 0` of `exampleC`. -/
@[simp] theorem deriv_exampleC : deriv exampleC = 0 := by ext x; exact deriv_const x (1 : ℝ)

private lemma supNormUnit1D_le_of_forall_le {g : ℝ → ℝ} {U : ℝ}
    (hU : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ U) : supNormUnit1D g ≤ U :=
  TwoParamCoeffs.maxB_le_of_forall_le (M := ⟨fun x ↦ |g x|, 0⟩) hU

private lemma supNormUnit1D_const_eq_abs (c : ℝ) : supNormUnit1D (fun _ ↦ c) = |c| :=
  le_antisymm (supNormUnit1D_le_of_forall_le fun _ _ ↦ le_rfl)
    (abs_le_supNormUnit1D continuousOn_const ⟨le_rfl, zero_le_one⟩)

/-- Unit-interval supremum norm `‖b'‖_∞ = 1` for `exampleB`. -/
theorem supNormUnit1D_deriv_exampleB : supNormUnit1D (deriv exampleB) = 1 := by
  rw [deriv_exampleB, supNormUnit1D_const_eq_abs]; norm_num

/-- Maximum convection value `b_* = sup_{x ∈ [0, 1]} (2 - x) = 2` on `[0, 1]`. -/
@[simp] theorem maxB_exampleCoeffs : exampleCoeffs.maxB = 2 := by
  refine le_antisymm (exampleCoeffs.maxB_le_of_forall_le fun x hx ↦ ?_) ?_
  · simp only [exampleCoeffs_b, exampleB_apply]; linarith [hx.1]
  · simpa using exampleCoeffs.le_maxB continuous_exampleB.continuousOn ⟨le_rfl, zero_le_one⟩

/-- Unit-interval supremum norm `‖c‖_∞ = 1` for `exampleC`. -/
@[simp] theorem supNormUnit1D_exampleC : supNormUnit1D exampleC = 1 := by
  simpa [exampleC_def] using supNormUnit1D_const_eq_abs (1 : ℝ)

/-- Coercivity verification (`\eqref{eq:I-condition-2}`–`\eqref{eq:I-condition-3}`) for
  `exampleCoeffs` with `λ = 1`, `β = 1`, `γ = 1` whenever `0 ≤ ε₂`. -/
theorem isCoerciveCoeffs_exampleCoeffs {ε₂ : ℝ} (hε₂ : 0 ≤ ε₂) :
    exampleCoeffs.IsCoerciveCoeffs 1 1 1 ε₂ := by
  rw [TwoParamCoeffs.isCoerciveCoeffs_iff]
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, fun x hx ↦ ?_⟩
  simp only [exampleCoeffs_b, exampleCoeffs_c, exampleB_apply, exampleC_apply, deriv_exampleB]
  exact ⟨by linarith [hx.2], le_rfl, by linarith⟩

/-- Sharpness of `0 ≤ ε₂` in `isCoerciveCoeffs_exampleCoeffs`: coercivity with `γ = 1` fails when
  `ε₂ < 0` because `c(x) - (1/2) ε₂ b'(x) = 1 + ε₂ / 2 < 1`. -/
theorem not_isCoerciveCoeffs_exampleCoeffs_of_neg {ε₂ : ℝ} (hε₂ : ε₂ < 0) :
    ¬exampleCoeffs.IsCoerciveCoeffs 1 1 1 ε₂ := by
  intro hco
  have hskew := hco.gamma_le_skew (x := 0) ⟨le_rfl, zero_le_one⟩
  simp only [exampleCoeffs_b, exampleCoeffs_c, exampleC_apply, deriv_exampleB] at hskew; linarith

/-- Agreement of the Section 6 formula `μ₀ = (-ε₂ + √(ε₂² + ε₁)) / ε₁` with the general root
  `mu0 exampleCoeffs.maxB 1 ε₁ ε₂` when `0 < ε₁`. -/
theorem exampleMu0_eq {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) :
    mu0 exampleCoeffs.maxB 1 ε₁ ε₂ = (-ε₂ + Real.sqrt (ε₂ ^ 2 + ε₁)) / ε₁ := by
  rw [maxB_exampleCoeffs, mu0_def]
  have hrad : (ε₂ * 2) ^ 2 + 4 * ε₁ * 1 = 4 * (ε₂ ^ 2 + ε₁) := by ring
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hrad, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4,
    div_eq_div_iff (mul_ne_zero two_ne_zero hε₁.ne') hε₁.ne']; ring

/-- Agreement of the Section 6 formula `μ₁ = (ε₂ + √(ε₂² + 4 ε₁)) / (2 ε₁)` with `mu1 1 1 ε₁ ε₂`. -/
theorem exampleMu1_eq (ε₁ ε₂ : ℝ) :
    mu1 1 1 ε₁ ε₂ = (ε₂ + Real.sqrt (ε₂ ^ 2 + 4 * ε₁)) / (2 * ε₁) := by simp [mu1_def]

/-- Perturbation parameter range `R(ε₁, ε₂) = {(ε₁, ε₂) | 0 < ε₁ ≤ 10⁻⁶, 0 < ε₂ ≤ 10⁻³}`
  from Section 6 (line 2279). -/
def InExampleParamRange (ε₁ ε₂ : ℝ) : Prop :=
  0 < ε₁ ∧ ε₁ ≤ (10 : ℝ) ^ (-6 : ℤ) ∧ 0 < ε₂ ∧ ε₂ ≤ (10 : ℝ) ^ (-3 : ℤ)

@[simp, grind =] theorem inExampleParamRange_iff {ε₁ ε₂ : ℝ} :
    InExampleParamRange ε₁ ε₂ ↔
      0 < ε₁ ∧ ε₁ ≤ (10 : ℝ) ^ (-6 : ℤ) ∧ 0 < ε₂ ∧ ε₂ ≤ (10 : ℝ) ^ (-3 : ℤ) := Iff.rfl

theorem InExampleParamRange.eps1_pos {ε₁ ε₂ : ℝ} (h : InExampleParamRange ε₁ ε₂) : 0 < ε₁ := h.1
theorem InExampleParamRange.eps1_le {ε₁ ε₂ : ℝ} (h : InExampleParamRange ε₁ ε₂) :
    ε₁ ≤ (10 : ℝ) ^ (-6 : ℤ) := h.2.1
theorem InExampleParamRange.eps2_pos {ε₁ ε₂ : ℝ} (h : InExampleParamRange ε₁ ε₂) : 0 < ε₂ := h.2.2.1
theorem InExampleParamRange.eps2_le {ε₁ ε₂ : ℝ} (h : InExampleParamRange ε₁ ε₂) :
    ε₂ ≤ (10 : ℝ) ^ (-3 : ℤ) := h.2.2.2

/-- Non-vacuity witness: `(10⁻⁶, 10⁻³)` lies in `InExampleParamRange`. -/
theorem inExampleParamRange_upper_corner :
    InExampleParamRange ((10 : ℝ) ^ (-6 : ℤ)) ((10 : ℝ) ^ (-3 : ℤ)) :=
  ⟨by positivity, le_rfl, by positivity, le_rfl⟩

/-- Exact characterization of `IsAssumption1Regime` on `exampleCoeffs` for `p = 1/2`, `k₀ = 1/4`,
  `β = 1`, `δ = 1/4`: the regime holds if and only if `ε₂ ≤ 1/16`. -/
theorem isAssumption1Regime_exampleCoeffs_iff {ε₂ : ℝ} :
    IsAssumption1Regime exampleCoeffs (1 / 2) (1 / 4) 1 (1 / 4) ε₂ ↔ ε₂ ≤ 1 / 16 := by
  rw [isAssumption1Regime_iff, exampleCoeffs_b, supNormUnit1D_deriv_exampleB]
  exact ⟨fun h ↦ by linarith [h.2.2.2.2.2.1],
    fun hε₂ ↦ ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by linarith,
      by norm_num⟩⟩

/-- Verification of `IsAssumption1Regime` for `exampleCoeffs` with `p = 1/2`, `k₀ = 1/4`, `β = 1`,
  `δ = 1/4` whenever `ε₂ ≤ 1/16`. -/
theorem isAssumption1Regime_exampleCoeffs {ε₂ : ℝ} (hε₂ : ε₂ ≤ 1 / 16) :
    IsAssumption1Regime exampleCoeffs (1 / 2) (1 / 4) 1 (1 / 4) ε₂ :=
  isAssumption1Regime_exampleCoeffs_iff.mpr hε₂

/-- Every parameter pair `(ε₁, ε₂)` in `InExampleParamRange` satisfies both coercivity and
  `IsAssumption1Regime` for `exampleCoeffs`. -/
theorem InExampleParamRange.coercive_and_assumption1Regime {ε₁ ε₂ : ℝ}
    (h : InExampleParamRange ε₁ ε₂) :
    exampleCoeffs.IsCoerciveCoeffs 1 1 1 ε₂ ∧
      IsAssumption1Regime exampleCoeffs (1 / 2) (1 / 4) 1 (1 / 4) ε₂ :=
  ⟨isCoerciveCoeffs_exampleCoeffs h.eps2_pos.le,
    isAssumption1Regime_exampleCoeffs (h.eps2_le.trans (by norm_num))⟩

/-- Quantitative characteristic-scale bound across `R(ε₁, ε₂)`: `(μ₀)⁻¹ ≤ 1 / 400`, hence
  `400 ≤ μ₀ ≤ μ₁`. -/
theorem InExampleParamRange.four_hundred_le_mu0_and_mu1 {ε₁ ε₂ : ℝ}
    (h : InExampleParamRange ε₁ ε₂) :
    (mu0 2 1 ε₁ ε₂)⁻¹ ≤ 1 / 400 ∧ 400 ≤ mu0 2 1 ε₁ ε₂ ∧ mu0 2 1 ε₁ ε₂ ≤ mu1 1 1 ε₁ ε₂ := by
  have hε₁ : 0 < ε₁ := h.eps1_pos
  have hε₂ : 0 < ε₂ := h.eps2_pos
  have h1 : ε₁ ≤ 1 / 1000000 := h.eps1_le.trans_eq (by norm_num)
  have h2 : ε₂ ≤ 1 / 1000 := h.eps2_le.trans_eq (by norm_num)
  have hrad : (ε₂ * 2) ^ 2 + 4 * ε₁ * 1 ≤ (3 / 1000 : ℝ) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt ((ε₂ * 2) ^ 2 + 4 * ε₁ * 1) ≤ 3 / 1000 :=
    (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by norm_num))
  have hinv : (mu0 2 1 ε₁ ε₂)⁻¹ ≤ 1 / 400 := by rw [inv_mu0_eq hε₁ zero_lt_one]; linarith
  have hmu0_pos : 0 < mu0 2 1 ε₁ ε₂ := mu0_pos hε₁ zero_lt_one
  have h400 : 400 ≤ mu0 2 1 ε₁ ε₂ := by
    have hmul := mul_le_mul_of_nonneg_left hinv hmu0_pos.le
    rw [mul_inv_cancel₀ hmu0_pos.ne'] at hmul; linarith
  exact ⟨hinv, h400, mu0_le_mu1 hε₁ hε₂.le zero_lt_one (by norm_num) zero_lt_one⟩

end CoefficientsAndRegime

/-! ### 2. Boundary-Layer Exact Solution vs Printed Formula -/

section ExactSolutionAndErratum

/-- Repaired exact boundary-layer solution of the Section 6 test problem `\eqref{eq:test-1}` with
  exponential layers `exp(-μ₀ x)`, `exp(-μ₁ (1 - x))` and parabolic layers `exp(-y / √ε₁)`,
  `exp(-(1 - y) / √ε₁)`. -/
def exampleExactSol (ε₁ ε₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 4 : ℝ) * (1 - Real.exp (-mu0 2 1 ε₁ ε₂ * p.1)) *
    (1 - Real.exp (-mu1 1 1 ε₁ ε₂ * (1 - p.1))) *
    (1 - Real.exp (-p.2 / Real.sqrt ε₁)) * (1 - Real.exp (-(1 - p.2) / Real.sqrt ε₁))

/-- Manufactured PDE right-hand side `f = L u` associated with `exampleExactSol` and
  `exampleCoeffs`. -/
def exampleRHS (ε₁ ε₂ : ℝ) : ℝ × ℝ → ℝ :=
  exampleCoeffs.pdeOp ε₁ ε₂ (exampleExactSol ε₁ ε₂)

/-- Literal formula printed in Section 6 (`\label{eq:real solution}`, line 2267), with positive
  vertical exponents `+y / √ε₁` and `+(1 - y) / √ε₁`. -/
def exampleExactSolPrinted (ε₁ ε₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 4 : ℝ) * (1 - Real.exp (-mu0 2 1 ε₁ ε₂ * p.1)) *
    (1 - Real.exp (-mu1 1 1 ε₁ ε₂ * (1 - p.1))) *
    (1 - Real.exp (p.2 / Real.sqrt ε₁)) * (1 - Real.exp ((1 - p.2) / Real.sqrt ε₁))

theorem exampleExactSol_def (ε₁ ε₂ : ℝ) (p : ℝ × ℝ) :
    exampleExactSol ε₁ ε₂ p =
      (1 / 4 : ℝ) * (1 - Real.exp (-mu0 2 1 ε₁ ε₂ * p.1)) *
        (1 - Real.exp (-mu1 1 1 ε₁ ε₂ * (1 - p.1))) *
        (1 - Real.exp (-p.2 / Real.sqrt ε₁)) * (1 - Real.exp (-(1 - p.2) / Real.sqrt ε₁)) := rfl
theorem exampleRHS_def (ε₁ ε₂ : ℝ) :
    exampleRHS ε₁ ε₂ = exampleCoeffs.pdeOp ε₁ ε₂ (exampleExactSol ε₁ ε₂) := rfl
theorem exampleExactSolPrinted_def (ε₁ ε₂ : ℝ) (p : ℝ × ℝ) :
    exampleExactSolPrinted ε₁ ε₂ p =
      (1 / 4 : ℝ) * (1 - Real.exp (-mu0 2 1 ε₁ ε₂ * p.1)) *
        (1 - Real.exp (-mu1 1 1 ε₁ ε₂ * (1 - p.1))) *
        (1 - Real.exp (p.2 / Real.sqrt ε₁)) * (1 - Real.exp ((1 - p.2) / Real.sqrt ε₁)) := rfl

private def exampleProfileX (ε₁ ε₂ x : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (1 - Real.exp (-mu0 2 1 ε₁ ε₂ * x)) * (1 - Real.exp (-mu1 1 1 ε₁ ε₂ * (1 - x)))
private def exampleProfileY (ε₁ y : ℝ) : ℝ :=
  (1 - Real.exp (-y / Real.sqrt ε₁)) * (1 - Real.exp (-(1 - y) / Real.sqrt ε₁))

private lemma exampleExactSol_eq_sepProd (ε₁ ε₂ : ℝ) :
    exampleExactSol ε₁ ε₂ = fun p ↦ exampleProfileX ε₁ ε₂ p.1 * exampleProfileY ε₁ p.2 := by
  ext p; simp only [exampleExactSol_def, exampleProfileX, exampleProfileY]; ring

private lemma exampleProfileX_zero (ε₁ ε₂ : ℝ) : exampleProfileX ε₁ ε₂ 0 = 0 := by
  simp [exampleProfileX]
private lemma exampleProfileX_one (ε₁ ε₂ : ℝ) : exampleProfileX ε₁ ε₂ 1 = 0 := by
  simp [exampleProfileX]
private lemma exampleProfileY_zero (ε₁ : ℝ) : exampleProfileY ε₁ 0 = 0 := by simp [exampleProfileY]
private lemma exampleProfileY_one (ε₁ : ℝ) : exampleProfileY ε₁ 1 = 0 := by simp [exampleProfileY]

private lemma contDiff_exampleProfileX (ε₁ ε₂ : ℝ) : ContDiff ℝ ⊤ (exampleProfileX ε₁ ε₂) :=
  (contDiff_const.mul
    (contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))).mul
    (contDiff_const.sub (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id))))

private lemma contDiff_exampleProfileY (ε₁ : ℝ) : ContDiff ℝ ⊤ (exampleProfileY ε₁) :=
  (contDiff_const.sub (Real.contDiff_exp.comp (contDiff_id.neg.div_const _))).mul
    (contDiff_const.sub (Real.contDiff_exp.comp
      ((contDiff_const.sub contDiff_id).neg.div_const _)))

private lemma contDiff_top_iteratedDeriv (i : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (iteratedDeriv i g) := by
  induction i with
  | zero => simpa using hg
  | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv'

/-- Real-analytic (`C^ω`, hence `C^∞`) smoothness of `exampleExactSol` on `ℝ × ℝ`. -/
theorem contDiff_exampleExactSol (ε₁ ε₂ : ℝ) : ContDiff ℝ ⊤ (exampleExactSol ε₁ ε₂) := by
  rw [exampleExactSol_eq_sepProd]
  exact ((contDiff_exampleProfileX ε₁ ε₂).comp contDiff_fst).mul
    ((contDiff_exampleProfileY ε₁).comp contDiff_snd)

private lemma exampleRHS_eq_sepProd (ε₁ ε₂ : ℝ) (p : ℝ × ℝ) :
    exampleRHS ε₁ ε₂ p =
      -ε₁ * (iteratedDeriv 2 (exampleProfileX ε₁ ε₂) p.1 * exampleProfileY ε₁ p.2 +
          exampleProfileX ε₁ ε₂ p.1 * iteratedDeriv 2 (exampleProfileY ε₁) p.2) +
        ε₂ * exampleB p.1 * (deriv (exampleProfileX ε₁ ε₂) p.1 * exampleProfileY ε₁ p.2) +
        exampleC p.1 * (exampleProfileX ε₁ ε₂ p.1 * exampleProfileY ε₁ p.2) := by
  rw [exampleRHS_def, TwoParamCoeffs.pdeOp_def, laplacian2D_def, ← iteratedPartialDeriv_one_zero,
    exampleExactSol_eq_sepProd, iteratedPartialDeriv_sepProd, iteratedPartialDeriv_sepProd,
    iteratedPartialDeriv_sepProd, iteratedDeriv_zero, iteratedDeriv_one]
  rfl

/-- Real-analytic (`C^ω`, hence `C^∞`) smoothness of the manufactured right-hand side
  `exampleRHS` on `ℝ × ℝ`. -/
theorem contDiff_exampleRHS (ε₁ ε₂ : ℝ) : ContDiff ℝ ⊤ (exampleRHS ε₁ ε₂) := by
  rw [funext (exampleRHS_eq_sepProd ε₁ ε₂)]
  have hX0 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ exampleProfileX ε₁ ε₂ p.1) :=
    (contDiff_exampleProfileX ε₁ ε₂).comp contDiff_fst
  have hX1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ deriv (exampleProfileX ε₁ ε₂) p.1) := by
    rw [← iteratedDeriv_one]
    exact (contDiff_top_iteratedDeriv 1 (contDiff_exampleProfileX ε₁ ε₂)).comp contDiff_fst
  have hX2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (exampleProfileX ε₁ ε₂) p.1) :=
    (contDiff_top_iteratedDeriv 2 (contDiff_exampleProfileX ε₁ ε₂)).comp contDiff_fst
  have hY0 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ exampleProfileY ε₁ p.2) :=
    (contDiff_exampleProfileY ε₁).comp contDiff_snd
  have hY2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (exampleProfileY ε₁) p.2) :=
    (contDiff_top_iteratedDeriv 2 (contDiff_exampleProfileY ε₁)).comp contDiff_snd
  exact ((contDiff_const.mul ((hX2.mul hY0).add (hX0.mul hY2))).add
    ((contDiff_const.mul (contDiff_exampleB.comp contDiff_fst)).mul (hX1.mul hY0))).add
    ((contDiff_exampleC.comp contDiff_fst).mul (hX0.mul hY0))

/-- Homogeneous Dirichlet boundary condition `exampleExactSol ε₁ ε₂ = 0` on `∂(0, 1)²`. -/
theorem isDirichletBC_exampleExactSol (ε₁ ε₂ : ℝ) : IsDirichletBC (exampleExactSol ε₁ ε₂) := by
  rw [isDirichletBC_iff_sides, exampleExactSol_eq_sepProd]
  exact ⟨fun _ _ ↦ by simp [exampleProfileX_zero], fun _ _ ↦ by simp [exampleProfileX_one],
    fun _ _ ↦ by simp [exampleProfileY_zero], fun _ _ ↦ by simp [exampleProfileY_one]⟩

/-- Classical BVP satisfaction for `exampleExactSol`: `L u = exampleRHS` on `(0, 1)²` and
  `u = 0` on `∂(0, 1)²`. -/
theorem isClassicalSolution_exampleExactSol (ε₁ ε₂ : ℝ) :
    exampleCoeffs.IsClassicalSolution ε₁ ε₂ (exampleRHS ε₁ ε₂) (exampleExactSol ε₁ ε₂) :=
  exampleCoeffs.isClassicalSolution_of_f_eq_pdeOp ε₁ ε₂ (isDirichletBC_exampleExactSol ε₁ ε₂)

private lemma exampleRHS_eq_zero_of_profiles_zero {ε₁ ε₂ x y : ℝ}
    (hX : exampleProfileX ε₁ ε₂ x = 0) (hY : exampleProfileY ε₁ y = 0) :
    exampleRHS ε₁ ε₂ (x, y) = 0 := by rw [exampleRHS_eq_sepProd, hX, hY]; ring

/-- Corner compatibility condition `\eqref{eq:I-condition-4}`:
  `exampleRHS ε₁ ε₂` vanishes at all four corners `(0, 0)`, `(0, 1)`, `(1, 1)`, and `(1, 0)`. -/
theorem isZeroAtCorners_exampleRHS (ε₁ ε₂ : ℝ) : IsZeroAtCorners (exampleRHS ε₁ ε₂) :=
  ⟨exampleRHS_eq_zero_of_profiles_zero (exampleProfileX_zero ε₁ ε₂) (exampleProfileY_zero ε₁),
    exampleRHS_eq_zero_of_profiles_zero (exampleProfileX_zero ε₁ ε₂) (exampleProfileY_one ε₁),
    exampleRHS_eq_zero_of_profiles_zero (exampleProfileX_one ε₁ ε₂) (exampleProfileY_one ε₁),
    exampleRHS_eq_zero_of_profiles_zero (exampleProfileX_one ε₁ ε₂) (exampleProfileY_zero ε₁)⟩

/-- Strict positivity of `exampleExactSol` at the domain midpoint `(1/2, 1/2)` whenever `0 < ε₁`. -/
theorem exampleExactSol_center_pos {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) :
    0 < exampleExactSol ε₁ ε₂ (1 / 2, 1 / 2) := by
  rw [exampleExactSol_def]
  have hm0 : 0 < mu0 2 1 ε₁ ε₂ := mu0_pos hε₁ zero_lt_one
  have hm1 : 0 < mu1 1 1 ε₁ ε₂ := mu1_pos hε₁ zero_lt_one
  have hs : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hε₁
  have h1 : 0 < 1 - Real.exp (-mu0 2 1 ε₁ ε₂ * (1 / 2 : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h2 : 0 < 1 - Real.exp (-mu1 1 1 ε₁ ε₂ * (1 - (1 / 2 : ℝ))) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h3 : 0 < 1 - Real.exp (-(1 / 2 : ℝ) / Real.sqrt ε₁) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hs))
  have h4 : 0 < 1 - Real.exp (-(1 - (1 / 2 : ℝ)) / Real.sqrt ε₁) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hs))
  positivity

/-- Sharpness of `0 < ε₁` in `exampleExactSol_center_pos`: when `ε₁ ≤ 0`, `Real.sqrt ε₁ = 0` so
  `exampleExactSol ε₁ ε₂` vanishes identically. -/
theorem exampleExactSol_eq_zero_of_nonpos {ε₁ : ℝ} (hε₁ : ε₁ ≤ 0) (ε₂ : ℝ) (p : ℝ × ℝ) :
    exampleExactSol ε₁ ε₂ p = 0 := by simp [exampleExactSol_def, Real.sqrt_eq_zero_of_nonpos hε₁]

private lemma para_zero_eval_le {a C ε₁ e : ℝ}
    (h : a ≤ C * ε₁ ^ (-((0 : ℕ) : ℝ) / 2) * e) (hC : 0 ≤ C) (he : e ≤ 1) : a ≤ C := by
  simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one] at h
  exact h.trans (mul_le_of_le_one_right hC he)

private lemma corner_zero_eval_le {a C ε₁ m e₁ e₂ : ℝ}
    (h : a ≤ C * ε₁ ^ (-((0 : ℕ) : ℝ) / 2) * m ^ 0 * e₁ * e₂)
    (hC : 0 ≤ C) (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1) (he₁0 : 0 ≤ e₁) : a ≤ C := by
  simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, pow_zero, mul_one] at h
  exact h.trans ((mul_le_of_le_one_right (mul_nonneg hC he₁0) he₂).trans
    (mul_le_of_le_one_right hC he₁))

private lemma abs_center_le_nine_mul_of_hasComponentBounds {u : ℝ × ℝ → ℝ} {D : NineTermDecomp}
    {k : ℕ} {m₀ m₁ ε₁ C : ℝ} (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) (hdec : D.DecomposesOnClosed u)
    (hbnd : D.HasComponentBounds k (1 / 2) m₀ m₁ ε₁ (1 / 4) C) :
    |u (1 / 2, 1 / 2)| ≤ 9 * C := by
  set p₀ : ℝ × ℝ := (1 / 2, 1 / 2)
  have hp₀ : p₀ ∈ unitSquareClosed := center_mem_unitSquareClosed
  have hC : 0 ≤ C := hbnd.nonneg
  have hz : 0 + 0 ≤ k + 1 := Nat.zero_le _
  have hexp0 : Real.exp (-(1 / 2 : ℝ) * m₀ * p₀.1) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by dsimp [p₀]; linarith)
  have hexp1 : Real.exp (-(1 / 2 : ℝ) * m₁ * (1 - p₀.1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by dsimp [p₀]; linarith)
  have hexpy0 : Real.exp (-(1 / 4 : ℝ) * p₀.2 / Real.sqrt ε₁) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by dsimp [p₀]; norm_num) (Real.sqrt_nonneg _))
  have hexpy1 : Real.exp (-(1 / 4 : ℝ) * (1 - p₀.2) / Real.sqrt ε₁) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by dsimp [p₀]; norm_num) (Real.sqrt_nonneg _))
  rcases hbnd with ⟨hS, h10, h11, h20, h21, h31, h32, h33, h34⟩
  have bS : |D.S p₀| ≤ C := hS p₀ hp₀ 0 0 hz
  have b10 : |D.E10 p₀| ≤ C := (h10 p₀ hp₀ 0 0 hz).trans
    (by simp only [pow_zero, mul_one]; exact mul_le_of_le_one_right hC hexp0)
  have b11 : |D.E11 p₀| ≤ C := (h11 p₀ hp₀ 0 0 hz).trans
    (by simp only [pow_zero, mul_one]; exact mul_le_of_le_one_right hC hexp1)
  have b20 : |D.E20 p₀| ≤ C := para_zero_eval_le (h20 p₀ hp₀ 0 0 hz) hC hexpy0
  have b21 : |D.E21 p₀| ≤ C := para_zero_eval_le (h21 p₀ hp₀ 0 0 hz) hC hexpy1
  have b31 : |D.E31 p₀| ≤ C :=
    corner_zero_eval_le (h31 p₀ hp₀ 0 0 hz) hC hexp0 hexpy0 (Real.exp_pos _).le
  have b32 : |D.E32 p₀| ≤ C :=
    corner_zero_eval_le (h32 p₀ hp₀ 0 0 hz) hC hexp1 hexpy0 (Real.exp_pos _).le
  have b33 : |D.E33 p₀| ≤ C :=
    corner_zero_eval_le (h33 p₀ hp₀ 0 0 hz) hC hexp1 hexpy1 (Real.exp_pos _).le
  have b34 : |D.E34 p₀| ≤ C :=
    corner_zero_eval_le (h34 p₀ hp₀ 0 0 hz) hC hexp0 hexpy1 (Real.exp_pos _).le
  rw [hdec p₀ hp₀, NineTermDecomp.total_def]
  linarith [abs_add_le (D.S p₀ + D.E10 p₀ + D.E11 p₀ + D.E20 p₀ + D.E21 p₀ + D.E31 p₀ +
      D.E32 p₀ + D.E33 p₀) (D.E34 p₀),
    abs_add_le (D.S p₀ + D.E10 p₀ + D.E11 p₀ + D.E20 p₀ + D.E21 p₀ + D.E31 p₀ + D.E32 p₀)
      (D.E33 p₀),
    abs_add_le (D.S p₀ + D.E10 p₀ + D.E11 p₀ + D.E20 p₀ + D.E21 p₀ + D.E31 p₀) (D.E32 p₀),
    abs_add_le (D.S p₀ + D.E10 p₀ + D.E11 p₀ + D.E20 p₀ + D.E21 p₀) (D.E31 p₀),
    abs_add_le (D.S p₀ + D.E10 p₀ + D.E11 p₀ + D.E20 p₀) (D.E21 p₀),
    abs_add_le (D.S p₀ + D.E10 p₀ + D.E11 p₀) (D.E20 p₀),
    abs_add_le (D.S p₀ + D.E10 p₀) (D.E11 p₀), abs_add_le (D.S p₀) (D.E10 p₀)]

private lemma one_third_le_one_sub_exp_neg_half_mul {m : ℝ} (hm : 1 ≤ m) :
    (1 / 3 : ℝ) ≤ 1 - Real.exp (-m * (1 / 2)) := by
  have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hexp_neg : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) hexp_half).trans_eq (by norm_num)
  linarith [Real.exp_le_exp.mpr (by linarith : -m * (1 / 2) ≤ -(1 / 2 : ℝ))]

/-- Erratum counterexample for the literal Section 6 formula `exampleExactSolPrinted` (line 2267):
  for every polynomial degree `k` and every constant `C`, there exist `(ε₁, ε₂)` inside the
  paper's parameter range `R(ε₁, ε₂)` such that `exampleExactSolPrinted ε₁ ε₂` admits no nine-term
  decomposition satisfying the Assumption 1 component bounds with `p = 1/2`, `δ = 1/4`, and `C`. -/
theorem counterexample_exampleExactSolPrinted_unbounded_assumption1 (k : ℕ) (C : ℝ) :
    ∃ ε₁ ε₂ : ℝ, InExampleParamRange ε₁ ε₂ ∧
      ¬∃ D : NineTermDecomp,
        D.DecomposesOnClosed (exampleExactSolPrinted ε₁ ε₂) ∧
          D.HasComponentBounds k (1 / 2) (mu0 2 1 ε₁ ε₂) (mu1 1 1 ε₁ ε₂) ε₁ (1 / 4) C := by
  set M : ℝ := 9 * max C 0 + 1
  have hM : 0 < M := by positivity
  set ε₁ : ℝ := min ((10 : ℝ) ^ (-6 : ℤ)) (1 / (144 * M))
  set ε₂ : ℝ := (10 : ℝ) ^ (-3 : ℤ)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by positivity)
  have hR : InExampleParamRange ε₁ ε₂ := ⟨hε₁_pos, min_le_left _ _, by positivity, le_rfl⟩
  refine ⟨ε₁, ε₂, hR, ?_⟩
  rintro ⟨D, hdec, hbnd⟩
  rcases hR.four_hundred_le_mu0_and_mu1 with ⟨_, h400, hm01⟩
  have hm0_ge1 : 1 ≤ mu0 2 1 ε₁ ε₂ := by linarith
  have hm1_ge1 : 1 ≤ mu1 1 1 ε₁ ε₂ := hm0_ge1.trans hm01
  have hupper : |exampleExactSolPrinted ε₁ ε₂ (1 / 2, 1 / 2)| ≤ 9 * C :=
    abs_center_le_nine_mul_of_hasComponentBounds (by linarith) (by linarith) hdec hbnd
  have hx0 := one_third_le_one_sub_exp_neg_half_mul hm0_ge1
  have hx1 := one_third_le_one_sub_exp_neg_half_mul hm1_ge1
  set t : ℝ := (1 / 2 : ℝ) / Real.sqrt ε₁
  have ht_pos : 0 < t := div_pos (by norm_num) (Real.sqrt_pos.mpr hε₁_pos)
  have ht_sq : 1 / (4 * ε₁) ≤ (1 - Real.exp t) * (1 - Real.exp t) := by
    have hsq1 : t ^ 2 ≤ (Real.exp t - 1) ^ 2 :=
      pow_le_pow_left₀ ht_pos.le (by linarith [Real.add_one_le_exp t]) 2
    have htsq_eq : t ^ 2 = 1 / (4 * ε₁) := by
      dsimp [t]; rw [div_pow, Real.sq_sqrt hε₁_pos.le]; ring
    linarith [htsq_eq, show (Real.exp t - 1) ^ 2 = (1 - Real.exp t) * (1 - Real.exp t) by ring]
  have hval : 1 / (144 * ε₁) ≤ exampleExactSolPrinted ε₁ ε₂ (1 / 2, 1 / 2) := by
    rw [exampleExactSolPrinted_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have hprodX : (1 / 36 : ℝ) ≤
        (1 / 4 : ℝ) * (1 - Real.exp (-mu0 2 1 ε₁ ε₂ * (1 / 2))) *
          (1 - Real.exp (-mu1 1 1 ε₁ ε₂ * (1 / 2))) := by nlinarith
    have hmul := mul_le_mul hprodX ht_sq (by positivity) (by nlinarith)
    exact (le_of_eq (by ring)).trans (hmul.trans_eq (by dsimp [t]; ring))
  have hmin : ε₁ ≤ 1 / (144 * M) := min_le_right _ _
  have hle : 144 * ε₁ ≤ 1 / M := by
    calc 144 * ε₁ ≤ 144 * (1 / (144 * M)) := by linarith
      _ = 1 / M := by field_simp [hM.ne']
  have hM_le : M ≤ 1 / (144 * ε₁) := by
    rw [le_div_iff₀ (by positivity : 0 < 144 * ε₁)]
    exact (mul_le_mul_of_nonneg_left hle hM.le).trans_eq (mul_one_div_cancel hM.ne')
  have hgt : 9 * C < exampleExactSolPrinted ε₁ ε₂ (1 / 2, 1 / 2) :=
    (by dsimp [M]; linarith [le_max_left C 0] : 9 * C < M).trans_le (hM_le.trans hval)
  linarith [le_abs_self (exampleExactSolPrinted ε₁ ε₂ (1 / 2, 1 / 2))]

end ExactSolutionAndErratum

/-! ### 3. Explicit Nine-Term Layer Decomposition and Uniform Assumption 1 Proof -/

section ExplicitDecomposition

/-- Smooth horizontal factor `X_S(x) = 1 / 4`. -/
def exampleXS : ℝ → ℝ := fun _ ↦ 1 / 4
/-- Left exponential-layer horizontal factor `X_{10}(x) = -(1 / 4) exp(-μ₀ x)`. -/
def exampleX10 (ε₁ ε₂ x : ℝ) : ℝ := -(1 / 4 : ℝ) * Real.exp (-mu0 2 1 ε₁ ε₂ * x)
/-- Right exponential-layer horizontal factor
  `X_{11}(x) = -(1 / 4) exp(-μ₁ (1 - x)) + (1 / 4) exp(-μ₀ x - μ₁ (1 - x))`. -/
def exampleX11 (ε₁ ε₂ x : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * Real.exp (-mu1 1 1 ε₁ ε₂ * (1 - x)) +
    (1 / 4 : ℝ) * Real.exp (-mu0 2 1 ε₁ ε₂ * x - mu1 1 1 ε₁ ε₂ * (1 - x))
/-- Smooth vertical factor `Y_S(y) = 1 + exp(-1 / √ε₁)` absorbing
  `exp(-y / √ε₁) exp(-(1 - y) / √ε₁) = exp(-1 / √ε₁)`. -/
def exampleYS (ε₁ : ℝ) : ℝ → ℝ := fun _ ↦ 1 + Real.exp (-1 / Real.sqrt ε₁)
/-- Bottom parabolic-layer vertical factor `Y_{20}(y) = -exp(-y / √ε₁)`. -/
def exampleY20 (ε₁ y : ℝ) : ℝ := -Real.exp (-y / Real.sqrt ε₁)
/-- Top parabolic-layer vertical factor `Y_{21}(y) = -exp(-(1 - y) / √ε₁)`. -/
def exampleY21 (ε₁ y : ℝ) : ℝ := -Real.exp (-(1 - y) / Real.sqrt ε₁)

/-- Explicit separable nine-component decomposition of `exampleExactSol ε₁ ε₂` into regular,
  exponential, parabolic, and corner layer products `X_* (x) Y_* (y)`. -/
def exampleDecomp (ε₁ ε₂ : ℝ) : NineTermDecomp where
  S := fun p ↦ exampleXS p.1 * exampleYS ε₁ p.2
  E10 := fun p ↦ exampleX10 ε₁ ε₂ p.1 * exampleYS ε₁ p.2
  E11 := fun p ↦ exampleX11 ε₁ ε₂ p.1 * exampleYS ε₁ p.2
  E20 := fun p ↦ exampleXS p.1 * exampleY20 ε₁ p.2
  E21 := fun p ↦ exampleXS p.1 * exampleY21 ε₁ p.2
  E31 := fun p ↦ exampleX10 ε₁ ε₂ p.1 * exampleY20 ε₁ p.2
  E32 := fun p ↦ exampleX11 ε₁ ε₂ p.1 * exampleY20 ε₁ p.2
  E33 := fun p ↦ exampleX11 ε₁ ε₂ p.1 * exampleY21 ε₁ p.2
  E34 := fun p ↦ exampleX10 ε₁ ε₂ p.1 * exampleY21 ε₁ p.2

theorem exampleXS_def : exampleXS = fun _ ↦ 1 / 4 := rfl
theorem exampleX10_def (ε₁ ε₂ x : ℝ) :
    exampleX10 ε₁ ε₂ x = -(1 / 4 : ℝ) * Real.exp (-mu0 2 1 ε₁ ε₂ * x) := rfl
theorem exampleX11_def (ε₁ ε₂ x : ℝ) :
    exampleX11 ε₁ ε₂ x = -(1 / 4 : ℝ) * Real.exp (-mu1 1 1 ε₁ ε₂ * (1 - x)) +
      (1 / 4 : ℝ) * Real.exp (-mu0 2 1 ε₁ ε₂ * x - mu1 1 1 ε₁ ε₂ * (1 - x)) := rfl
theorem exampleYS_def (ε₁ : ℝ) : exampleYS ε₁ = fun _ ↦ 1 + Real.exp (-1 / Real.sqrt ε₁) := rfl
theorem exampleY20_def (ε₁ y : ℝ) : exampleY20 ε₁ y = -Real.exp (-y / Real.sqrt ε₁) := rfl
theorem exampleY21_def (ε₁ y : ℝ) : exampleY21 ε₁ y = -Real.exp (-(1 - y) / Real.sqrt ε₁) := rfl
@[simp, grind =] theorem exampleXS_apply (x : ℝ) : exampleXS x = 1 / 4 := rfl
@[simp, grind =] theorem exampleYS_apply (ε₁ y : ℝ) :
    exampleYS ε₁ y = 1 + Real.exp (-1 / Real.sqrt ε₁) := rfl

private lemma sum_exampleX_eq (ε₁ ε₂ x : ℝ) :
    exampleXS x + exampleX10 ε₁ ε₂ x + exampleX11 ε₁ ε₂ x =
      (1 / 4 : ℝ) * (1 - Real.exp (-mu0 2 1 ε₁ ε₂ * x)) *
        (1 - Real.exp (-mu1 1 1 ε₁ ε₂ * (1 - x))) := by
  simp only [exampleXS_apply, exampleX10_def, exampleX11_def]
  have hexp : Real.exp (-mu0 2 1 ε₁ ε₂ * x - mu1 1 1 ε₁ ε₂ * (1 - x)) =
      Real.exp (-mu0 2 1 ε₁ ε₂ * x) * Real.exp (-mu1 1 1 ε₁ ε₂ * (1 - x)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma sum_exampleY_eq (ε₁ y : ℝ) :
    exampleYS ε₁ y + exampleY20 ε₁ y + exampleY21 ε₁ y =
      (1 - Real.exp (-y / Real.sqrt ε₁)) * (1 - Real.exp (-(1 - y) / Real.sqrt ε₁)) := by
  simp only [exampleYS_apply, exampleY20_def, exampleY21_def]
  have hexp : Real.exp (-1 / Real.sqrt ε₁) =
      Real.exp (-y / Real.sqrt ε₁) * Real.exp (-(1 - y) / Real.sqrt ε₁) := by
    rw [← Real.exp_add]; congr 1; rw [← add_div]; congr 1; ring
  rw [hexp]; ring

/-- Pointwise identity `exampleExactSol ε₁ ε₂ p = (exampleDecomp ε₁ ε₂).total p` across all of
  `ℝ × ℝ`. -/
theorem total_exampleDecomp_eq (ε₁ ε₂ : ℝ) (p : ℝ × ℝ) :
    (exampleDecomp ε₁ ε₂).total p = exampleExactSol ε₁ ε₂ p := by
  rw [NineTermDecomp.total_def, exampleExactSol_def]; dsimp only [exampleDecomp]
  have hfact :
      exampleXS p.1 * exampleYS ε₁ p.2 + exampleX10 ε₁ ε₂ p.1 * exampleYS ε₁ p.2 +
          exampleX11 ε₁ ε₂ p.1 * exampleYS ε₁ p.2 + exampleXS p.1 * exampleY20 ε₁ p.2 +
          exampleXS p.1 * exampleY21 ε₁ p.2 + exampleX10 ε₁ ε₂ p.1 * exampleY20 ε₁ p.2 +
          exampleX11 ε₁ ε₂ p.1 * exampleY20 ε₁ p.2 + exampleX11 ε₁ ε₂ p.1 * exampleY21 ε₁ p.2 +
          exampleX10 ε₁ ε₂ p.1 * exampleY21 ε₁ p.2 =
        (exampleXS p.1 + exampleX10 ε₁ ε₂ p.1 + exampleX11 ε₁ ε₂ p.1) *
          (exampleYS ε₁ p.2 + exampleY20 ε₁ p.2 + exampleY21 ε₁ p.2) := by ring
  rw [hfact, sum_exampleX_eq, sum_exampleY_eq]; ring

/-- Pointwise decomposition `(exampleDecomp ε₁ ε₂).DecomposesOnClosed (exampleExactSol ε₁ ε₂)`
  on `[0, 1]²`. -/
theorem decomposesOnClosed_exampleDecomp (ε₁ ε₂ : ℝ) :
    (exampleDecomp ε₁ ε₂).DecomposesOnClosed (exampleExactSol ε₁ ε₂) :=
  fun p _ ↦ (total_exampleDecomp_eq ε₁ ε₂ p).symm

private lemma contDiff_const_mul_exp_affine {n : WithTop ℕ∞} (c a b : ℝ) :
    ContDiff ℝ n (fun t : ℝ ↦ c * Real.exp (a * t + b)) :=
  contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).add contDiff_const))

private lemma contDiff_exampleXS {n : WithTop ℕ∞} : ContDiff ℝ n exampleXS := contDiff_const
private lemma contDiff_exampleYS {n : WithTop ℕ∞} (ε₁ : ℝ) :
    ContDiff ℝ n (exampleYS ε₁) := contDiff_const
private lemma contDiff_exampleX10 {n : WithTop ℕ∞} (ε₁ ε₂ : ℝ) :
    ContDiff ℝ n (exampleX10 ε₁ ε₂) := by
  have hfn : exampleX10 ε₁ ε₂ = fun t ↦ -(1 / 4 : ℝ) * Real.exp (-mu0 2 1 ε₁ ε₂ * t + 0) := by
    ext t; simp [exampleX10_def]
  rw [hfn]; exact contDiff_const_mul_exp_affine (-(1 / 4 : ℝ)) (-mu0 2 1 ε₁ ε₂) 0
private lemma contDiff_exampleX11 {n : WithTop ℕ∞} (ε₁ ε₂ : ℝ) :
    ContDiff ℝ n (exampleX11 ε₁ ε₂) :=
  (contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id)))).add
    (contDiff_const.mul (Real.contDiff_exp.comp
      ((contDiff_const.mul contDiff_id).sub
        (contDiff_const.mul (contDiff_const.sub contDiff_id)))))
private lemma contDiff_exampleY20 {n : WithTop ℕ∞} (ε₁ : ℝ) :
    ContDiff ℝ n (exampleY20 ε₁) := (Real.contDiff_exp.comp (contDiff_id.neg.div_const _)).neg
private lemma contDiff_exampleY21 {n : WithTop ℕ∞} (ε₁ : ℝ) :
    ContDiff ℝ n (exampleY21 ε₁) :=
  (Real.contDiff_exp.comp ((contDiff_const.sub contDiff_id).neg.div_const _)).neg

private lemma contDiff_sep {n : WithTop ℕ∞} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ f p.1 * g p.2) :=
  (hf.comp contDiff_fst).mul (hg.comp contDiff_snd)

/-- Componentwise `C^{k + 1}(ℝ²)` regularity of `exampleDecomp` for every polynomial degree `k`. -/
theorem smoothComponents_exampleDecomp (k : ℕ) (ε₁ ε₂ : ℝ) :
    (exampleDecomp ε₁ ε₂).SmoothComponents k :=
  ⟨contDiff_sep contDiff_exampleXS (contDiff_exampleYS ε₁),
    contDiff_sep (contDiff_exampleX10 ε₁ ε₂) (contDiff_exampleYS ε₁),
    contDiff_sep (contDiff_exampleX11 ε₁ ε₂) (contDiff_exampleYS ε₁),
    contDiff_sep contDiff_exampleXS (contDiff_exampleY20 ε₁),
    contDiff_sep contDiff_exampleXS (contDiff_exampleY21 ε₁),
    contDiff_sep (contDiff_exampleX10 ε₁ ε₂) (contDiff_exampleY20 ε₁),
    contDiff_sep (contDiff_exampleX11 ε₁ ε₂) (contDiff_exampleY20 ε₁),
    contDiff_sep (contDiff_exampleX11 ε₁ ε₂) (contDiff_exampleY21 ε₁),
    contDiff_sep (contDiff_exampleX10 ε₁ ε₂) (contDiff_exampleY21 ε₁)⟩

private lemma iteratedDeriv_const_mul_exp_affine (c a b : ℝ) (i : ℕ) :
    iteratedDeriv i (fun t ↦ c * Real.exp (a * t + b)) =
      fun t ↦ c * a ^ i * Real.exp (a * t + b) := by
  induction i with
  | zero => ext t; simp
  | succ i ih =>
    ext t; rw [iteratedDeriv_succ, ih]
    have hlin : HasDerivAt (fun s ↦ a * s + b) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).add_const b
    exact ((hlin.exp.const_mul (c * a ^ i)).congr_deriv
      (show c * a ^ i * (Real.exp (a * t + b) * a) = c * a ^ (i + 1) * Real.exp (a * t + b) by
        ring)).deriv

private lemma abs_iteratedDeriv_const_le (c : ℝ) {C : ℝ} (hc : |c| ≤ C) (i : ℕ) (x : ℝ) :
    |iteratedDeriv i (fun _ : ℝ ↦ c) x| ≤ C := by
  cases i with
  | zero => simpa using hc
  | succ i =>
    rw [iteratedDeriv_succ]
    have hcon : deriv (iteratedDeriv i (fun _ : ℝ ↦ c)) x = 0 := by
      induction i generalizing x with
      | zero => exact deriv_const x c
      | succ i ih =>
        rw [show iteratedDeriv (i + 1) (fun _ : ℝ ↦ c) = fun _ ↦ 0 from funext fun s ↦ by
          rw [iteratedDeriv_succ]; exact ih s]
        exact deriv_const x 0
    rw [hcon, abs_zero]; exact (abs_nonneg c).trans hc

private lemma bound_exampleXS (x : ℝ) (i : ℕ) :
    |iteratedDeriv i exampleXS x| ≤ 1 / 4 := abs_iteratedDeriv_const_le (1 / 4) (by norm_num) i x

private lemma bound_exampleYS {ε₁ : ℝ} (hε₁ : 0 < ε₁) (y : ℝ) (j : ℕ) :
    |iteratedDeriv j (exampleYS ε₁) y| ≤ 2 := by
  refine abs_iteratedDeriv_const_le (1 + Real.exp (-1 / Real.sqrt ε₁)) ?_ j y
  have hexp_le : Real.exp (-1 / Real.sqrt ε₁) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr hε₁)).le
  rw [abs_of_pos (by positivity)]; linarith

private lemma abs_const_mul_pow_exp_le {c a M e E : ℝ} (haM : |a| ≤ M) (he : e ≤ E) (i : ℕ) :
    |c * a ^ i * Real.exp e| ≤ |c| * M ^ i * Real.exp E := by
  rw [abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos e)]
  have hM : 0 ≤ M := (abs_nonneg a).trans haM
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg a) haM i)
    (abs_nonneg c)) (Real.exp_le_exp.mpr he) (Real.exp_pos e).le (by positivity)

private lemma bound_exampleX10 {ε₁ ε₂ pParam x : ℝ} (hε₁ : 0 < ε₁) (hp : pParam ≤ 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    |iteratedDeriv i (exampleX10 ε₁ ε₂) x| ≤
      (1 / 4 : ℝ) * (mu0 2 1 ε₁ ε₂) ^ i * Real.exp (-pParam * mu0 2 1 ε₁ ε₂ * x) := by
  set m₀ := mu0 2 1 ε₁ ε₂
  have hm₀ : 0 ≤ m₀ := (mu0_pos hε₁ zero_lt_one).le
  have hfn : exampleX10 ε₁ ε₂ = fun t ↦ -(1 / 4 : ℝ) * Real.exp ((-m₀) * t + 0) := by
    ext t; simp [exampleX10_def, m₀]
  rw [hfn, congrFun (iteratedDeriv_const_mul_exp_affine (-(1 / 4 : ℝ)) (-m₀) 0 i) x]
  have hprod : 0 ≤ (1 - pParam) * (m₀ * x) :=
    mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg hm₀ hx.1)
  have hring : (1 - pParam) * (m₀ * x) = m₀ * x - pParam * m₀ * x := by ring
  refine (abs_const_mul_pow_exp_le (M := m₀) (E := -pParam * m₀ * x)
    (by rw [abs_neg, abs_of_nonneg hm₀]) (by linarith) i).trans_eq ?_
  norm_num

private lemma bound_exampleX11 {ε₁ ε₂ pParam x : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    (hp : pParam ≤ 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    |iteratedDeriv i (exampleX11 ε₁ ε₂) x| ≤
      (1 / 2 : ℝ) * (mu1 1 1 ε₁ ε₂) ^ i * Real.exp (-pParam * mu1 1 1 ε₁ ε₂ * (1 - x)) := by
  set m₀ := mu0 2 1 ε₁ ε₂
  set m₁ := mu1 1 1 ε₁ ε₂
  have hm₀ : 0 ≤ m₀ := (mu0_pos hε₁ zero_lt_one).le
  have hm₀₁ : m₀ ≤ m₁ := mu0_le_mu1 hε₁ hε₂ zero_lt_one (by norm_num) zero_lt_one
  have hm₁ : 0 ≤ m₁ := hm₀.trans hm₀₁
  set f₁ : ℝ → ℝ := fun t ↦ -(1 / 4 : ℝ) * Real.exp (m₁ * t + (-m₁))
  set f₂ : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * Real.exp ((m₁ - m₀) * t + (-m₁))
  have hfn : exampleX11 ε₁ ε₂ = f₁ + f₂ := by
    ext t; simp only [exampleX11_def, Pi.add_apply, f₁, f₂, m₀, m₁]; congr 2 <;> congr 1 <;> ring
  rw [hfn, iteratedDeriv_add (contDiff_const_mul_exp_affine _ _ _).contDiffAt
      (contDiff_const_mul_exp_affine _ _ _).contDiffAt,
    congrFun (iteratedDeriv_const_mul_exp_affine (-(1 / 4 : ℝ)) m₁ (-m₁) i) x,
    congrFun (iteratedDeriv_const_mul_exp_affine (1 / 4 : ℝ) (m₁ - m₀) (-m₁) i) x]
  have hprod₁ : 0 ≤ (1 - pParam) * (m₁ * (1 - x)) :=
    mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg hm₁ (sub_nonneg.mpr hx.2))
  have hring₁ : (1 - pParam) * (m₁ * (1 - x)) = -pParam * m₁ * (1 - x) - (m₁ * x + -m₁) := by ring
  have hlin₁ : m₁ * x + -m₁ ≤ -pParam * m₁ * (1 - x) := by linarith
  have hring₂ : (m₁ - m₀) * x + -m₁ = (m₁ * x + -m₁) - m₀ * x := by ring
  have hb₁ : |-(1 / 4 : ℝ) * m₁ ^ i * Real.exp (m₁ * x + -m₁)| ≤
      (1 / 4 : ℝ) * m₁ ^ i * Real.exp (-pParam * m₁ * (1 - x)) :=
    (abs_const_mul_pow_exp_le (c := -(1 / 4 : ℝ)) (M := m₁) (E := -pParam * m₁ * (1 - x))
      (by rw [abs_of_nonneg hm₁]) hlin₁ i).trans_eq (by norm_num)
  have hb₂ : |(1 / 4 : ℝ) * (m₁ - m₀) ^ i * Real.exp ((m₁ - m₀) * x + -m₁)| ≤
      (1 / 4 : ℝ) * m₁ ^ i * Real.exp (-pParam * m₁ * (1 - x)) :=
    (abs_const_mul_pow_exp_le (c := (1 / 4 : ℝ)) (M := m₁) (E := -pParam * m₁ * (1 - x))
      (by rw [abs_of_nonneg (sub_nonneg.mpr hm₀₁)]; exact sub_le_self m₁ hm₀)
      (by linarith [mul_nonneg hm₀ hx.1]) i).trans_eq (by norm_num)
  linarith [abs_add_le (-(1 / 4 : ℝ) * m₁ ^ i * Real.exp (m₁ * x + -m₁))
    ((1 / 4 : ℝ) * (m₁ - m₀) ^ i * Real.exp ((m₁ - m₀) * x + -m₁))]

private lemma inv_sqrt_pow_eq_rpow_neg_half {ε₁ : ℝ} (hε₁ : 0 < ε₁) (j : ℕ) :
    ((Real.sqrt ε₁)⁻¹) ^ j = ε₁ ^ (-(j : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hε₁.le, ← Real.rpow_natCast, ← Real.rpow_mul hε₁.le]
  congr 1; ring

private lemma bound_exampleY20 {ε₁ delta y : ℝ} (hε₁ : 0 < ε₁) (hd : delta ≤ 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) :
    |iteratedDeriv j (exampleY20 ε₁) y| ≤
      1 * ε₁ ^ (-(j : ℝ) / 2) * Real.exp (-delta * y / Real.sqrt ε₁) := by
  have hs : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hε₁
  have hfn : exampleY20 ε₁ = fun t ↦ (-1 : ℝ) * Real.exp ((-(Real.sqrt ε₁)⁻¹) * t + 0) := by
    ext t; simp [exampleY20_def, div_eq_mul_inv, mul_comm]
  rw [hfn, congrFun (iteratedDeriv_const_mul_exp_affine (-1 : ℝ) (-(Real.sqrt ε₁)⁻¹) 0 j) y]
  have hring : (1 - delta) * y = y - delta * y := by ring
  have hlin : -(Real.sqrt ε₁)⁻¹ * y + 0 ≤ -delta * y / Real.sqrt ε₁ := by
    rw [add_zero, show -(Real.sqrt ε₁)⁻¹ * y = -y / Real.sqrt ε₁ by ring]
    exact div_le_div_of_nonneg_right (by linarith [mul_nonneg (sub_nonneg.mpr hd) hy.1]) hs.le
  refine (abs_const_mul_pow_exp_le (M := (Real.sqrt ε₁)⁻¹)
    (by rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr hs.le)]) hlin j).trans_eq ?_
  rw [abs_neg, abs_one, inv_sqrt_pow_eq_rpow_neg_half hε₁ j]

private lemma bound_exampleY21 {ε₁ delta y : ℝ} (hε₁ : 0 < ε₁) (hd : delta ≤ 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) :
    |iteratedDeriv j (exampleY21 ε₁) y| ≤
      1 * ε₁ ^ (-(j : ℝ) / 2) * Real.exp (-delta * (1 - y) / Real.sqrt ε₁) := by
  have hcomp : exampleY21 ε₁ = fun t ↦ exampleY20 ε₁ (1 - t) := rfl
  rw [hcomp, congrFun (iteratedDeriv_comp_const_sub j (exampleY20 ε₁) 1) y]
  simpa [smul_eq_mul, abs_mul] using
    bound_exampleY20 hε₁ hd ⟨sub_nonneg.mpr hy.2, sub_le_self 1 hy.1⟩ j

/-- Uniform Assumption 1 component derivative bounds for `exampleDecomp` with constant `C = 1`
  independent of `ε₁`, `ε₂`, and polynomial degree `k`, valid for all `p ∈ [0, 1]` and
  `δ ∈ [0, 1]` whenever `0 < ε₁` and `0 < ε₂`. -/
theorem hasComponentBounds_exampleDecomp (k : ℕ) {ε₁ ε₂ pParam delta : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hp : pParam ∈ Set.Icc (0 : ℝ) 1)
    (hdelta : delta ∈ Set.Icc (0 : ℝ) 1) :
    (exampleDecomp ε₁ ε₂).HasComponentBounds k pParam
      (mu0 2 1 ε₁ ε₂) (mu1 1 1 ε₁ ε₂) ε₁ delta 1 := by
  have hm₀ : 0 ≤ mu0 2 1 ε₁ ε₂ := (mu0_pos hε₁ zero_lt_one).le
  have hm₁ : 0 ≤ mu1 1 1 ε₁ ε₂ := (mu1_pos hε₁ zero_lt_one).le
  exact ⟨(isSmoothBounded_sepProd (fun x _ i _ ↦ bound_exampleXS x i)
      (fun y _ j _ ↦ bound_exampleYS hε₁ y j)).mono_const (by norm_num),
    (isExpLeftBounded_sepProd (fun x hx i _ ↦ bound_exampleX10 hε₁ hp.2 hx i)
      (fun y _ j _ ↦ bound_exampleYS hε₁ y j)).mono_const hm₀ (by norm_num),
    (isExpRightBounded_sepProd (fun x hx i _ ↦ bound_exampleX11 hε₁ hε₂.le hp.2 hx i)
      (fun y _ j _ ↦ bound_exampleYS hε₁ y j)).mono_const hm₁ (by norm_num),
    (isParabolicBottomBounded_sepProd (fun x _ i _ ↦ bound_exampleXS x i)
      (fun y hy j _ ↦ bound_exampleY20 hε₁ hdelta.2 hy j)).mono_const hε₁.le (by norm_num),
    (isParabolicTopBounded_sepProd (fun x _ i _ ↦ bound_exampleXS x i)
      (fun y hy j _ ↦ bound_exampleY21 hε₁ hdelta.2 hy j)).mono_const hε₁.le (by norm_num),
    (isCorner31Bounded_sepProd (fun x hx i _ ↦ bound_exampleX10 hε₁ hp.2 hx i)
      (fun y hy j _ ↦ bound_exampleY20 hε₁ hdelta.2 hy j)).mono_const hm₀ hε₁.le (by norm_num),
    (isCorner32Bounded_sepProd (fun x hx i _ ↦ bound_exampleX11 hε₁ hε₂.le hp.2 hx i)
      (fun y hy j _ ↦ bound_exampleY20 hε₁ hdelta.2 hy j)).mono_const hm₁ hε₁.le (by norm_num),
    (isCorner33Bounded_sepProd (fun x hx i _ ↦ bound_exampleX11 hε₁ hε₂.le hp.2 hx i)
      (fun y hy j _ ↦ bound_exampleY21 hε₁ hdelta.2 hy j)).mono_const hm₁ hε₁.le (by norm_num),
    (isCorner34Bounded_sepProd (fun x hx i _ ↦ bound_exampleX10 hε₁ hp.2 hx i)
      (fun y hy j _ ↦ bound_exampleY21 hε₁ hdelta.2 hy j)).mono_const hm₀ hε₁.le (by norm_num)⟩

/-- Complete Assumption 1 verification (`\label{eq:priori estimates of u}`) for the Section 6
  test problem (`p = 1/2`, `λ = 1`, `β = 1`, `δ = 1/4`, uniform constant `C = 1`) for every
  polynomial degree `k : ℕ` and all `ε₁, ε₂ > 0`. -/
theorem isAssumption1_exampleDecomp (k : ℕ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    (exampleDecomp ε₁ ε₂).IsAssumption1 exampleCoeffs (exampleExactSol ε₁ ε₂)
      k (1 / 2) 1 1 ε₁ ε₂ (1 / 4) 1 := by
  rw [NineTermDecomp.isAssumption1_iff, maxB_exampleCoeffs]
  exact ⟨decomposesOnClosed_exampleDecomp ε₁ ε₂, smoothComponents_exampleDecomp k ε₁ ε₂,
    hasComponentBounds_exampleDecomp k hε₁ hε₂ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩⟩

/-- Master Section 6 benchmark verification across `InExampleParamRange ε₁ ε₂`: simultaneously
  establishes coercivity, corner compatibility, classical BVP satisfaction, the Assumption 1
  parameter regime, and the nine-term layer decomposition with uniform constant `C = 1`. -/
theorem InExampleParamRange.full_benchmark_verification {ε₁ ε₂ : ℝ}
    (h : InExampleParamRange ε₁ ε₂) (k : ℕ) :
    exampleCoeffs.IsCoerciveCoeffs 1 1 1 ε₂ ∧
      IsZeroAtCorners (exampleRHS ε₁ ε₂) ∧
      exampleCoeffs.IsClassicalSolution ε₁ ε₂ (exampleRHS ε₁ ε₂) (exampleExactSol ε₁ ε₂) ∧
      IsAssumption1Regime exampleCoeffs (1 / 2) (1 / 4) 1 (1 / 4) ε₂ ∧
      (exampleDecomp ε₁ ε₂).IsAssumption1 exampleCoeffs (exampleExactSol ε₁ ε₂)
        k (1 / 2) 1 1 ε₁ ε₂ (1 / 4) 1 :=
  ⟨h.coercive_and_assumption1Regime.1, isZeroAtCorners_exampleRHS ε₁ ε₂,
    isClassicalSolution_exampleExactSol ε₁ ε₂, h.coercive_and_assumption1Regime.2,
    isAssumption1_exampleDecomp k h.eps1_pos h.eps2_pos⟩

end ExplicitDecomposition

/-! ### 4. Section 6 Energy Error and Empirical Convergence Rate -/

section EnergyErrorAndRate

/-- Energy-norm discretization error `e^N = ‖u - u^N‖_E` (`\label{eq:energy-test}`) for the
  Section 6 exact solution `exampleExactSol ε₁ ε₂`. -/
def exampleEnergyError (ε₁ ε₂ : ℝ) (uN : ℝ × ℝ → ℝ) : ℝ :=
  energyNorm ε₁ (exampleExactSol ε₁ ε₂ - uN)

theorem exampleEnergyError_def (ε₁ ε₂ : ℝ) (uN : ℝ × ℝ → ℝ) :
    exampleEnergyError ε₁ ε₂ uN = energyNorm ε₁ (exampleExactSol ε₁ ε₂ - uN) := rfl

/-- Nonnegativity `0 ≤ e^N` of the Section 6 energy error. -/
theorem exampleEnergyError_nonneg (ε₁ ε₂ : ℝ) (uN : ℝ × ℝ → ℝ) :
    0 ≤ exampleEnergyError ε₁ ε₂ uN := by
  rw [exampleEnergyError_def, energyNorm_def]; exact energyNormOn_nonneg ε₁ unitSquareOpen _

/-- Zero energy error when the numerical approximation coincides with `exampleExactSol`. -/
@[simp] theorem exampleEnergyError_self (ε₁ ε₂ : ℝ) :
    exampleEnergyError ε₁ ε₂ (exampleExactSol ε₁ ε₂) = 0 := by
  rw [exampleEnergyError_def, sub_self, energyNorm_def, energyNormOn_zero]

/-- Empirical dyadic convergence rate `p^N = (ln e^N - ln e^{2N}) / ln 2`
  (`\label{eq:convergence-test}`, line 2289). -/
def convergenceRate (eN e2N : ℝ) : ℝ := (Real.log eN - Real.log e2N) / Real.log 2

/-- Equal errors at `N` and `2N` yield empirical convergence rate `0`. -/
@[simp] theorem convergenceRate_self (e : ℝ) : convergenceRate e e = 0 := by
  simp [convergenceRate]

/-- Invariance of `convergenceRate` under positive rescaling `(c * e^N, c * e^{2N})`. -/
theorem convergenceRate_const_mul {c eN e2N : ℝ} (hc : 0 < c) (heN : 0 < eN) (he2N : 0 < e2N) :
    convergenceRate (c * eN) (c * e2N) = convergenceRate eN e2N := by
  unfold convergenceRate; rw [Real.log_mul hc.ne' heN.ne', Real.log_mul hc.ne' he2N.ne']; ring

/-- Exact recovery of convergence order `r` on algebraic power-law errors `e^N = c * N^{-r}` for
  `c > 0` and `N > 0`. -/
theorem convergenceRate_rpow {c r : ℝ} {N : ℕ} (hc : 0 < c) (hN : 0 < N) :
    convergenceRate (c * (N : ℝ) ^ (-r)) (c * (2 * (N : ℝ)) ^ (-r)) = r := by
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have h2x : 0 < 2 * (N : ℝ) := by positivity
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [convergenceRate_const_mul hc (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos h2x _)]
  unfold convergenceRate
  rw [Real.log_rpow hx, Real.log_rpow h2x, Real.log_mul two_ne_zero hx.ne',
    show -r * Real.log (N : ℝ) - -r * (Real.log 2 + Real.log (N : ℝ)) = r * Real.log 2 by ring,
    mul_div_cancel_right₀ r hlog2]

end EnergyErrorAndRate

end Papers.arxiv_2011_12718
end
