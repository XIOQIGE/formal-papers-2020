/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Holmes, Rajan Puri, "Non-uniqueness
   for the ab-family of equations", arXiv:2002.00399v1, https://arxiv.org/abs/2002.00399v1
   (published in Journal of Mathematical Analysis and Applications 493 (2021), 124563,
   https://doi.org/10.1016/j.jmaa.2020.124563). Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FilippovSignum
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Distribution.TemperedDistribution.LaplacianResolvent
public import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution

/-!
# Non-Uniqueness for the ab-Family of Equations: Definitions and Algebraic Reductions

This module formalizes the functional-analytic carriers, nonlocal PDE operator, weak and Sobolev
Cauchy solution predicates, multipeakon profiles, and `4 × 4` to `(q, h, w, z)` ODE reductions for
*Non-uniqueness for the ab-family of equations* by John Holmes and Rajan Puri
(`arXiv:2002.00399v1`).

## Main declarations

- `Papers.arxiv_2002_00399.memLpToDistr`, `Papers.arxiv_2002_00399.memLpToDistr_apply`,
  `Papers.arxiv_2002_00399.integrable_schwartz_mul_memLp`,
  `Papers.arxiv_2002_00399.hasWeakLineDerivOn_iff_lineDerivOp_memLpToDistr_eq`: canonical embedding
  of real `L^p(ℝ)` functions into `𝓢'(ℝ, ℂ)` and weak-derivative bridge.
- `Papers.arxiv_2002_00399.helmholtzInv`, `Papers.arxiv_2002_00399.schwartzHelmholtzInv`,
  `Papers.arxiv_2002_00399.schwartz_laplacian_eq_lineDerivOp_two`,
  `Papers.arxiv_2002_00399.helmholtzInv_apply_eq`,
  `Papers.arxiv_2002_00399.helmholtzInv_apply_sub_lineDerivOp_two`,
  `Papers.arxiv_2002_00399.helmholtzInv_lineDerivOp_apply_sub_lineDerivOp_two`: the 1D Helmholtz
  resolvent `D⁻² = (1 - ∂_x²)⁻¹ = (1 - Δ)⁻¹` on `𝓢'(ℝ, ℂ)` and `𝓢(ℝ, ℂ)`.
- `Papers.arxiv_2002_00399.memLp_one_sq_mul`, `Papers.arxiv_2002_00399.memLp_one_cube`,
  `Papers.arxiv_2002_00399.memLp_one_mul_sq`, `Papers.arxiv_2002_00399.abSpatialOp`,
  `Papers.arxiv_2002_00399.abSpatialOp_forq`, `Papers.arxiv_2002_00399.abSpatialOp_novikov`,
  `Papers.arxiv_2002_00399.abSpatialOp_apply_sub_lineDerivOp_two`: cubic `L¹(ℝ)` products for
  `u, u_x ∈ L³(ℝ)` and the nonlocal spatial operator of the `ab`-equation.
- `Papers.arxiv_2002_00399.IsABWeakSolution`, `Papers.arxiv_2002_00399.IsABCauchySolution`:
  space-time distributional weak solutions and the `H^s(ℝ)` Cauchy problem on `[0, T]`.
- `Papers.arxiv_2002_00399.peakonProfile`, `Papers.arxiv_2002_00399.twoPeakonProfile`,
  `Papers.arxiv_2002_00399.twoPeakonQ1RHS`, `Papers.arxiv_2002_00399.twoPeakonQ2RHS`,
  `Papers.arxiv_2002_00399.twoPeakonP1RHS`, `Papers.arxiv_2002_00399.twoPeakonP2RHS`,
  `Papers.arxiv_2002_00399.IsTwoPeakonODESol`: peakon profiles and the `4 × 4` two-peakon ODE
  system.
- `Papers.arxiv_2002_00399.abKernelFactor`, `Papers.arxiv_2002_00399.IsQHWZSol`,
  `Papers.arxiv_2002_00399.twoPeakon_q_deriv`, `Papers.arxiv_2002_00399.twoPeakon_h_deriv`,
  `Papers.arxiv_2002_00399.twoPeakon_w_deriv`, `Papers.arxiv_2002_00399.twoPeakon_z_deriv`,
  `Papers.arxiv_2002_00399.twoPeakon_p_diff_sq_deriv`,
  `Papers.arxiv_2002_00399.isQHWZSol_of_isTwoPeakonODESol`: the kernel factor `L_a(q)` and
  reduction from the ordered two-peakon ODE (`q₁ < q₂`) to the `(q, h, w, z)` system.

## Source correspondence

- `ab-family-illposedness_submitted.tex`:
  - Eqs. (1)–(2): `Papers.arxiv_2002_00399.memLpToDistr`, `Papers.arxiv_2002_00399.helmholtzInv`,
    `Papers.arxiv_2002_00399.schwartzHelmholtzInv`, `Papers.arxiv_2002_00399.abSpatialOp`,
    `Papers.arxiv_2002_00399.IsABWeakSolution`, `Papers.arxiv_2002_00399.IsABCauchySolution`.
  - Eqs. (5)–(6): `Papers.arxiv_2002_00399.abSpatialOp_forq`,
    `Papers.arxiv_2002_00399.abSpatialOp_novikov`.
  - Eq. (7): `Papers.arxiv_2002_00399.peakonProfile`, `Papers.arxiv_2002_00399.twoPeakonProfile`.
  - Eq. (8): `Papers.arxiv_2002_00399.twoPeakonQ1RHS`, `Papers.arxiv_2002_00399.twoPeakonQ2RHS`,
    `Papers.arxiv_2002_00399.twoPeakonP1RHS`, `Papers.arxiv_2002_00399.twoPeakonP2RHS`,
    `Papers.arxiv_2002_00399.IsTwoPeakonODESol`.
  - Eqs. (9)–(11): `Papers.arxiv_2002_00399.twoPeakon_q_deriv`,
    `Papers.arxiv_2002_00399.twoPeakon_h_deriv`, `Papers.arxiv_2002_00399.twoPeakon_w_deriv`.
  - Eq. (12): `Papers.arxiv_2002_00399.abKernelFactor`, `Papers.arxiv_2002_00399.IsQHWZSol`,
    `Papers.arxiv_2002_00399.twoPeakon_z_deriv`,
    `Papers.arxiv_2002_00399.isQHWZSol_of_isTwoPeakonODESol`.
  - Eqs. (16)–(17): `Papers.arxiv_2002_00399.abKernelFactor_eq_alt`,
    `Papers.arxiv_2002_00399.twoPeakon_p_diff_sq_deriv`.
-/

public noncomputable section

namespace Papers.arxiv_2002_00399

open MeasureTheory Filter TopologicalSpace
open scoped ContDiff ENNReal Topology SchwartzMap FourierTransform Laplacian LineDeriv Real
  InnerProductSpace BesselPotentialSpace

/-! ## 1. Real `L^p` Functions as Tempered Distributions and the 1D Helmholtz Resolvent -/

/-- The product of a complex Schwartz test function `φ` with a real `L^p(ℝ)` function `g` (`1 ≤ p`)
is Bochner integrable on `ℝ`. -/
theorem integrable_schwartz_mul_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℝ → ℝ}
    (hg : MemLp g p (volume : Measure ℝ)) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ φ x * (g x : ℂ)) volume := by
  have hconj : (1 - p⁻¹)⁻¹.HolderConjugate p :=
    (ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out).symm
  have hae : (Complex.ofRealCLM.compLp (hg.toLp g) : ℝ → ℂ) =ᵐ[volume] fun x ↦ (g x : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hg.toLp g), hg.coeFn_toLp] with x hx1 hx2
    simp [hx1, hx2]
  exact memLp_one_iff_integrable.mp ((φ.memLp (1 - p⁻¹)⁻¹ (μ := volume)).fun_mul
    ((Lp.memLp (Complex.ofRealCLM.compLp (hg.toLp g))).ae_eq hae))

/-- Canonical embedding of a real `L^p(ℝ)` function `g` (`1 ≤ p`) into `𝓢'(ℝ, ℂ)`. -/
def memLpToDistr {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℝ → ℝ}
    (hg : MemLp g p (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ) :=
  Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (hg.toLp g))

theorem memLpToDistr_def {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℝ → ℝ}
    (hg : MemLp g p (volume : Measure ℝ)) :
    memLpToDistr hg = Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (hg.toLp g)) := by rfl

/-- Almost-everywhere equal `L^p(ℝ)` functions induce the same tempered distribution. -/
theorem memLpToDistr_congr_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] {g₁ g₂ : ℝ → ℝ}
    (hg₁ : MemLp g₁ p (volume : Measure ℝ)) (hg₂ : MemLp g₂ p (volume : Measure ℝ))
    (h : g₁ =ᵐ[volume] g₂) : memLpToDistr hg₁ = memLpToDistr hg₂ := by
  rw [memLpToDistr_def, memLpToDistr_def, MemLp.toLp_congr hg₁ hg₂ h]

/-- Evaluating `Papers.arxiv_2002_00399.memLpToDistr hg` on `φ ∈ 𝓢(ℝ, ℂ)` integrates `φ * g`
over `ℝ`. -/
@[simp, grind =]
theorem memLpToDistr_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℝ → ℝ}
    (hg : MemLp g p (volume : Measure ℝ)) (φ : 𝓢(ℝ, ℂ)) :
    memLpToDistr hg φ = ∫ x : ℝ, φ x * (g x : ℂ) := by
  rw [memLpToDistr_def, Lp.toTemperedDistribution_ofRealCLM_compLp_apply]
  exact integral_congr_ae (hg.coeFn_toLp.mono fun _ hx ↦ by simp only [hx])

@[simp]
theorem memLpToDistr_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h0 : MemLp (0 : ℝ → ℝ) p (volume : Measure ℝ)) : memLpToDistr h0 = 0 := by ext φ; simp

/-- `Papers.arxiv_2002_00399.memLpToDistr` preserves pointwise addition of `L^p(ℝ)` functions. -/
theorem memLpToDistr_add {p : ℝ≥0∞} [Fact (1 ≤ p)] {g₁ g₂ : ℝ → ℝ}
    (hg₁ : MemLp g₁ p (volume : Measure ℝ)) (hg₂ : MemLp g₂ p (volume : Measure ℝ)) :
    memLpToDistr (hg₁.add hg₂) = memLpToDistr hg₁ + memLpToDistr hg₂ := by
  ext φ; rw [memLpToDistr_apply, add_apply, memLpToDistr_apply, memLpToDistr_apply,
    ← integral_add (integrable_schwartz_mul_memLp hg₁ φ) (integrable_schwartz_mul_memLp hg₂ φ)]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [mul_add])

/-- `Papers.arxiv_2002_00399.memLpToDistr` preserves pointwise negation of `L^p(ℝ)` functions. -/
theorem memLpToDistr_neg {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℝ → ℝ}
    (hg : MemLp g p (volume : Measure ℝ)) : memLpToDistr hg.neg = -memLpToDistr hg := by
  ext φ; rw [memLpToDistr_apply, neg_apply, memLpToDistr_apply, ← integral_neg]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp)

/-- `Papers.arxiv_2002_00399.memLpToDistr` preserves pointwise subtraction of `L^p(ℝ)` functions. -/
theorem memLpToDistr_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] {g₁ g₂ : ℝ → ℝ}
    (hg₁ : MemLp g₁ p (volume : Measure ℝ)) (hg₂ : MemLp g₂ p (volume : Measure ℝ)) :
    memLpToDistr (hg₁.sub hg₂) = memLpToDistr hg₁ - memLpToDistr hg₂ := by
  ext φ; rw [memLpToDistr_apply, sub_apply, memLpToDistr_apply, memLpToDistr_apply,
    ← integral_sub (integrable_schwartz_mul_memLp hg₁ φ) (integrable_schwartz_mul_memLp hg₂ φ)]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [mul_sub])

/-- `Papers.arxiv_2002_00399.memLpToDistr` sends real scalar multiples to complex scalar
multiples. -/
theorem memLpToDistr_const_mul {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℝ → ℝ}
    (hg : MemLp g p (volume : Measure ℝ)) (c : ℝ) :
    memLpToDistr (hg.const_mul c) = (c : ℂ) • memLpToDistr hg := by
  ext φ; rw [memLpToDistr_apply, smul_apply, smul_eq_mul, memLpToDistr_apply, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by push_cast; ring)

/-- Weak differentiation on `ℝ` in direction `1` for `L^p` and `L^q` functions coincides with
distributional differentiation of their associated complex tempered distributions. -/
theorem hasWeakLineDerivOn_iff_lineDerivOp_memLpToDistr_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] {u ux : ℝ → ℝ} (hu : MemLp u p (volume : Measure ℝ))
    (hux : MemLp ux q (volume : Measure ℝ)) :
    TauCeti.HasWeakLineDerivOn volume ⊤ u ux (1 : ℝ) ↔
      ∂_{(1 : ℝ)} (memLpToDistr hu) = memLpToDistr hux := by
  rw [memLpToDistr_def, memLpToDistr_def,
    ← TauCeti.hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq]
  have hu_ae : (hu.toLp u : ℝ → ℝ) =ᵐ[(volume : Measure ℝ).restrict (⊤ : Opens ℝ)] u := by
    rw [Opens.coe_top, Measure.restrict_univ]; exact hu.coeFn_toLp
  have hux_ae : (hux.toLp ux : ℝ → ℝ) =ᵐ[(volume : Measure ℝ).restrict (⊤ : Opens ℝ)] ux := by
    rw [Opens.coe_top, Measure.restrict_univ]; exact hux.coeFn_toLp
  exact ⟨fun h ↦ (h.congr_ae hu_ae.symm).congr_ae_deriv hux_ae.symm,
    fun h ↦ (h.congr_ae hu_ae).congr_ae_deriv hux_ae⟩

/-- The 1D Helmholtz resolvent `D⁻² = (1 - ∂_x²)⁻¹ = (1 - Δ)⁻¹` on `𝓢'(ℝ, ℂ)`, realized as the
Fourier multiplier with symbol `((2π)² ‖ξ‖² + 1)⁻¹`. -/
def helmholtzInv : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) :=
  TemperedDistribution.laplacianResolvent ℂ (1 : ℝ)

theorem helmholtzInv_def :
    helmholtzInv = TemperedDistribution.laplacianResolvent ℂ (1 : ℝ) := by rfl

/-- `Papers.arxiv_2002_00399.helmholtzInv` is a left inverse of `1 - Δ` on `𝓢'(ℝ, ℂ)`. -/
@[simp]
theorem helmholtzInv_neg_laplacian_add (T : 𝓢'(ℝ, ℂ)) : helmholtzInv (-Δ T + T) = T := by
  simpa [helmholtzInv_def] using
    TemperedDistribution.laplacianResolvent_neg_laplacian_add_smul (F := ℂ) zero_lt_one T

/-- `Papers.arxiv_2002_00399.helmholtzInv` is a right inverse of `1 - Δ` on `𝓢'(ℝ, ℂ)`. -/
@[simp]
theorem neg_laplacian_helmholtzInv_add (T : 𝓢'(ℝ, ℂ)) :
    -Δ (helmholtzInv T) + helmholtzInv T = T := by
  simpa [helmholtzInv_def] using
    TemperedDistribution.neg_laplacian_laplacianResolvent_add_smul (F := ℂ) zero_lt_one T

/-- On `𝓢(ℝ, ℂ)`, the Laplacian `Δ ψ` equals the second directional derivative `∂_1 (∂_1 ψ)`. -/
theorem schwartz_laplacian_eq_lineDerivOp_two (ψ : 𝓢(ℝ, ℂ)) :
    Δ ψ = ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) := by
  have h : (𝓕 (Δ ψ) : 𝓢(ℝ, ℂ)) = 𝓕 (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ)) := by
    ext ξ
    rw [SchwartzMap.fourier_laplacian_apply, SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply]
    congr 1; simp [Real.norm_eq_abs, sq]
  simpa using congrArg (𝓕⁻ · : 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ)) h

private lemma hasTemperateGrowth_helmholtzSymbol_real :
    (fun ξ : ℝ ↦ ((2 * π) ^ 2 * ‖ξ‖ ^ 2 + 1)⁻¹).HasTemperateGrowth :=
  TauCeti.hasTemperateGrowth_inv_mul_norm_sq_add (by positivity) zero_lt_one

private lemma hasTemperateGrowth_helmholtzSymbol :
    (fun ξ : ℝ ↦ ((((2 * π) ^ 2 * ‖ξ‖ ^ 2 + 1)⁻¹ : ℝ) : ℂ)).HasTemperateGrowth := by
  have h := hasTemperateGrowth_helmholtzSymbol_real; fun_prop

/-- The 1D Helmholtz resolvent `(1 - ∂_x²)⁻¹` on Schwartz functions `𝓢(ℝ, ℂ)`, defined as the
Fourier multiplier with symbol `((2π)² ‖ξ‖² + 1)⁻¹`. -/
def schwartzHelmholtzInv : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : ℝ ↦ ((((2 * π) ^ 2 * ‖ξ‖ ^ 2 + 1)⁻¹ : ℝ) : ℂ))

theorem schwartzHelmholtzInv_def :
    schwartzHelmholtzInv = SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ : ℝ ↦ ((((2 * π) ^ 2 * ‖ξ‖ ^ 2 + 1)⁻¹ : ℝ) : ℂ)) := by rfl

private lemma schwartzHelmholtzInv_apply_eq_realMultiplier (φ : 𝓢(ℝ, ℂ)) :
    schwartzHelmholtzInv φ =
      SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : ℝ ↦ ((2 * π) ^ 2 * ‖ξ‖ ^ 2 + 1)⁻¹) φ := by
  rw [schwartzHelmholtzInv_def]
  exact SchwartzMap.fourierMultiplierCLM_ofReal ℂ hasTemperateGrowth_helmholtzSymbol_real φ

/-- Applying `1 - ∂_x²` to `Papers.arxiv_2002_00399.schwartzHelmholtzInv φ` recovers `φ`. -/
@[simp]
theorem sub_lineDerivOp_two_schwartzHelmholtzInv (φ : 𝓢(ℝ, ℂ)) :
    schwartzHelmholtzInv φ - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (schwartzHelmholtzInv φ)) = φ := by
  rw [← schwartz_laplacian_eq_lineDerivOp_two, sub_eq_neg_add,
    schwartzHelmholtzInv_apply_eq_realMultiplier]
  simpa using SchwartzMap.neg_laplacian_fourierMultiplierCLM_add_smul zero_lt_one φ

/-- `Papers.arxiv_2002_00399.schwartzHelmholtzInv` is a left inverse of `1 - ∂_x²` on `𝓢(ℝ, ℂ)`. -/
@[simp]
theorem schwartzHelmholtzInv_sub_lineDerivOp_two (ψ : 𝓢(ℝ, ℂ)) :
    schwartzHelmholtzInv (ψ - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ)) = ψ := by
  have harg : ψ - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) = -Δ ψ + (1 : ℝ) • ψ := by
    rw [schwartz_laplacian_eq_lineDerivOp_two, one_smul, sub_eq_neg_add]
  rw [harg, schwartzHelmholtzInv_apply_eq_realMultiplier]
  exact SchwartzMap.fourierMultiplierCLM_neg_laplacian_add_smul zero_lt_one ψ

/-- Symmetry of the Helmholtz resolvent under distributional pairing. -/
@[simp]
theorem helmholtzInv_apply_eq (T : 𝓢'(ℝ, ℂ)) (φ : 𝓢(ℝ, ℂ)) :
    helmholtzInv T φ = T (schwartzHelmholtzInv φ) := by
  rw [helmholtzInv_def, TemperedDistribution.laplacianResolvent_eq_fourierMultiplierCLM,
    TemperedDistribution.fourierMultiplierCLM_apply_apply,
    SchwartzMap.fourier_smulLeftCLM_fourierInv_eq hasTemperateGrowth_helmholtzSymbol,
    schwartzHelmholtzInv_def]
  congr 2; ext ξ; simp [norm_neg]

/-- Evaluating `helmholtzInv T` against `(1 - ∂_x²) ψ` cancels the nonlocal inverse. -/
theorem helmholtzInv_apply_sub_lineDerivOp_two (T : 𝓢'(ℝ, ℂ)) (ψ : 𝓢(ℝ, ℂ)) :
    helmholtzInv T (ψ - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ)) = T ψ := by
  rw [helmholtzInv_apply_eq, schwartzHelmholtzInv_sub_lineDerivOp_two]

/-- Evaluating `helmholtzInv (∂_1 T)` against `(1 - ∂_x²) ψ` yields `-T (∂_1 ψ)`. -/
theorem helmholtzInv_lineDerivOp_apply_sub_lineDerivOp_two (T : 𝓢'(ℝ, ℂ)) (ψ : 𝓢(ℝ, ℂ)) :
    helmholtzInv (∂_{(1 : ℝ)} T) (ψ - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ)) = -T (∂_{(1 : ℝ)} ψ) := by
  rw [helmholtzInv_apply_sub_lineDerivOp_two, TemperedDistribution.lineDerivOp_apply_apply,
    map_neg]

/-! ## 2. Cubic Nonlinearities and Nonlocal Spatial Operator of the `ab`-Family -/

/-- `Fact` instance recording `1 ≤ 3` in `ℝ≥0∞` so `L³(ℝ)` functions embed into `𝓢'(ℝ, ℂ)`. -/
instance fact_one_le_three : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- If `u, ux ∈ L³(ℝ)`, then `x ↦ u(x)² ux(x)` belongs to `L¹(ℝ)`. -/
theorem memLp_one_sq_mul {u ux : ℝ → ℝ}
    (hu : MemLp u 3 (volume : Measure ℝ)) (hux : MemLp ux 3 (volume : Measure ℝ)) :
    MemLp (fun x ↦ u x ^ 2 * ux x) 1 (volume : Measure ℝ) := by
  have hinv32 : ((3 : ℝ≥0∞) / 2)⁻¹ = 2 / 3 :=
    ENNReal.inv_div (.inl (by norm_num)) (.inl (by norm_num))
  have htriple : ENNReal.HolderTriple 3 3 (3 / 2) := ⟨by
    rw [hinv32, ← one_div, ← ENNReal.add_div]; norm_num⟩
  have hconj : ENNReal.HolderTriple (3 / 2) 3 1 := ⟨by
    rw [hinv32, ← one_div (3 : ℝ≥0∞), ← ENNReal.add_div, inv_one]
    norm_num; exact ENNReal.div_self (by norm_num) (by norm_num)⟩
  have hu2 : MemLp (fun x ↦ u x ^ 2) (3 / 2) (volume : Measure ℝ) := by
    simpa only [sq] using hu.fun_mul hu
  exact hu2.fun_mul hux

/-- If `u ∈ L³(ℝ)`, then `x ↦ u(x)³` belongs to `L¹(ℝ)`. -/
theorem memLp_one_cube {u : ℝ → ℝ} (hu : MemLp u 3 (volume : Measure ℝ)) :
    MemLp (fun x ↦ u x ^ 3) 1 (volume : Measure ℝ) := by
  simpa only [← pow_succ] using memLp_one_sq_mul hu hu

/-- If `u, ux ∈ L³(ℝ)`, then `x ↦ u(x) ux(x)²` belongs to `L¹(ℝ)`. -/
theorem memLp_one_mul_sq {u ux : ℝ → ℝ}
    (hu : MemLp u 3 (volume : Measure ℝ)) (hux : MemLp ux 3 (volume : Measure ℝ)) :
    MemLp (fun x ↦ u x * ux x ^ 2) 1 (volume : Measure ℝ) := by
  simpa only [mul_comm] using memLp_one_sq_mul hux hu

/-- The nonlocal cubic spatial operator of the `ab`-equation in `𝓢'(ℝ, ℂ)` for `u, ux ∈ L³(ℝ)`:
`u² u_x - a u_x³ + D⁻² ∂_x [(b/3) u³ + ((6 - 6a - b)/2) u u_x²] + D⁻² [((2a + b - 2)/2) u_x³]`. -/
def abSpatialOp (a b : ℝ) {u ux : ℝ → ℝ}
    (hu : MemLp u 3 (volume : Measure ℝ)) (hux : MemLp ux 3 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ) :=
  memLpToDistr (memLp_one_sq_mul hu hux) - (a : ℂ) • memLpToDistr (memLp_one_cube hux) +
    helmholtzInv (∂_{(1 : ℝ)} (((b / 3 : ℝ) : ℂ) • memLpToDistr (memLp_one_cube hu) +
      (((6 - 6 * a - b) / 2 : ℝ) : ℂ) • memLpToDistr (memLp_one_mul_sq hu hux))) +
    helmholtzInv ((((2 * a + b - 2) / 2 : ℝ) : ℂ) • memLpToDistr (memLp_one_cube hux))

theorem abSpatialOp_def (a b : ℝ) {u ux : ℝ → ℝ}
    (hu : MemLp u 3 (volume : Measure ℝ)) (hux : MemLp ux 3 (volume : Measure ℝ)) :
    abSpatialOp a b hu hux =
      memLpToDistr (memLp_one_sq_mul hu hux) - (a : ℂ) • memLpToDistr (memLp_one_cube hux) +
        helmholtzInv (∂_{(1 : ℝ)} (((b / 3 : ℝ) : ℂ) • memLpToDistr (memLp_one_cube hu) +
          (((6 - 6 * a - b) / 2 : ℝ) : ℂ) • memLpToDistr (memLp_one_mul_sq hu hux))) +
        helmholtzInv
          ((((2 * a + b - 2) / 2 : ℝ) : ℂ) • memLpToDistr (memLp_one_cube hux)) := by rfl

/-- `Papers.arxiv_2002_00399.abSpatialOp` is invariant under almost-everywhere equality of `u`
and `ux`. -/
theorem abSpatialOp_congr_ae (a b : ℝ) {u₁ u₂ ux₁ ux₂ : ℝ → ℝ}
    (hu₁ : MemLp u₁ 3 (volume : Measure ℝ)) (hu₂ : MemLp u₂ 3 (volume : Measure ℝ))
    (hux₁ : MemLp ux₁ 3 (volume : Measure ℝ)) (hux₂ : MemLp ux₂ 3 (volume : Measure ℝ))
    (hu : u₁ =ᵐ[volume] u₂) (hux : ux₁ =ᵐ[volume] ux₂) :
    abSpatialOp a b hu₁ hux₁ = abSpatialOp a b hu₂ hux₂ := by
  rw [abSpatialOp_def, abSpatialOp_def,
    memLpToDistr_congr_ae (memLp_one_sq_mul hu₁ hux₁) (memLp_one_sq_mul hu₂ hux₂)
      (by filter_upwards [hu, hux] with x hx1 hx2; simp [hx1, hx2]),
    memLpToDistr_congr_ae (memLp_one_cube hux₁) (memLp_one_cube hux₂)
      (by filter_upwards [hux] with x hx; simp [hx]),
    memLpToDistr_congr_ae (memLp_one_cube hu₁) (memLp_one_cube hu₂)
      (by filter_upwards [hu] with x hx; simp [hx]),
    memLpToDistr_congr_ae (memLp_one_mul_sq hu₁ hux₁) (memLp_one_mul_sq hu₂ hux₂)
      (by filter_upwards [hu, hux] with x hx1 hx2; simp [hx1, hx2])]

@[simp]
theorem abSpatialOp_zero (a b : ℝ) (h0 : MemLp (0 : ℝ → ℝ) 3 (volume : Measure ℝ)) :
    abSpatialOp a b h0 h0 = 0 := by
  have h01 : MemLp (0 : ℝ → ℝ) 1 (volume : Measure ℝ) := MemLp.zero
  rw [abSpatialOp_def,
    memLpToDistr_congr_ae (memLp_one_sq_mul h0 h0) h01 (.of_forall fun _ ↦ by simp),
    memLpToDistr_congr_ae (memLp_one_cube h0) h01 (.of_forall fun _ ↦ by simp),
    memLpToDistr_congr_ae (memLp_one_mul_sq h0 h0) h01 (.of_forall fun _ ↦ by simp),
    memLpToDistr_zero]; simp

/-- Specialization of `Papers.arxiv_2002_00399.abSpatialOp` to FORQ (`a = 1 / 3`, `b = 2`). -/
theorem abSpatialOp_forq {u ux : ℝ → ℝ}
    (hu : MemLp u 3 (volume : Measure ℝ)) (hux : MemLp ux 3 (volume : Measure ℝ)) :
    abSpatialOp (1 / 3) 2 hu hux =
      memLpToDistr (memLp_one_sq_mul hu hux) -
        ((1 / 3 : ℝ) : ℂ) • memLpToDistr (memLp_one_cube hux) +
        helmholtzInv (∂_{(1 : ℝ)} (((2 / 3 : ℝ) : ℂ) • memLpToDistr (memLp_one_cube hu) +
          memLpToDistr (memLp_one_mul_sq hu hux))) +
        helmholtzInv (((1 / 3 : ℝ) : ℂ) • memLpToDistr (memLp_one_cube hux)) := by
  rw [abSpatialOp_def, show (((6 - 6 * (1 / 3) - 2) / 2 : ℝ) : ℂ) = 1 by push_cast; norm_num,
    show (((2 * (1 / 3) + 2 - 2) / 2 : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; norm_num,
    one_smul]

/-- Specialization of `Papers.arxiv_2002_00399.abSpatialOp` to the Novikov equation
(`a = 0`, `b = 3`). -/
theorem abSpatialOp_novikov {u ux : ℝ → ℝ}
    (hu : MemLp u 3 (volume : Measure ℝ)) (hux : MemLp ux 3 (volume : Measure ℝ)) :
    abSpatialOp 0 3 hu hux =
      memLpToDistr (memLp_one_sq_mul hu hux) +
        helmholtzInv (∂_{(1 : ℝ)} (memLpToDistr (memLp_one_cube hu) +
          ((3 / 2 : ℝ) : ℂ) • memLpToDistr (memLp_one_mul_sq hu hux))) +
        helmholtzInv (((1 / 2 : ℝ) : ℂ) • memLpToDistr (memLp_one_cube hux)) := by
  rw [abSpatialOp_def, Complex.ofReal_zero, zero_smul, sub_zero,
    show ((3 / 3 : ℝ) : ℂ) = 1 by push_cast; norm_num, one_smul,
    show (((6 - 6 * 0 - 3) / 2 : ℝ) : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; norm_num,
    show (((2 * 0 + 3 - 2) / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num]

/-- Evaluating `Papers.arxiv_2002_00399.abSpatialOp a b hu hux` on `(1 - ∂_x²) ψ` eliminates the
nonlocal Helmholtz resolvents and expresses the pairing as three explicit Bochner integrals over
`ℝ`. -/
theorem abSpatialOp_apply_sub_lineDerivOp_two (a b : ℝ) {u ux : ℝ → ℝ}
    (hu : MemLp u 3 (volume : Measure ℝ)) (hux : MemLp ux 3 (volume : Measure ℝ))
    (ψ : 𝓢(ℝ, ℂ)) :
    abSpatialOp a b hu hux (ψ - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ)) =
      (∫ x : ℝ, ((u x ^ 2 * ux x - a * ux x ^ 3 : ℝ) : ℂ) *
        (ψ x - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) x)) -
      (∫ x : ℝ, ((b / 3 * u x ^ 3 + (6 - 6 * a - b) / 2 * u x * ux x ^ 2 : ℝ) : ℂ) *
        ∂_{(1 : ℝ)} ψ x) +
      (∫ x : ℝ, (((2 * a + b - 2) / 2 * ux x ^ 3 : ℝ) : ℂ) * ψ x) := by
  rw [abSpatialOp_def, add_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
    helmholtzInv_lineDerivOp_apply_sub_lineDerivOp_two, helmholtzInv_apply_sub_lineDerivOp_two,
    add_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  set φ : 𝓢(ℝ, ℂ) := ψ - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ)
  simp_rw [memLpToDistr_apply]
  have hi1 := integrable_schwartz_mul_memLp (memLp_one_sq_mul hu hux) φ
  have hi2 := (integrable_schwartz_mul_memLp (memLp_one_cube hux) φ).const_mul (a : ℂ)
  have hi3 := (integrable_schwartz_mul_memLp (memLp_one_cube hu) (∂_{(1 : ℝ)} ψ)).const_mul
    ((b / 3 : ℝ) : ℂ)
  have hi4 := (integrable_schwartz_mul_memLp (memLp_one_mul_sq hu hux) (∂_{(1 : ℝ)} ψ)).const_mul
    (((6 - 6 * a - b) / 2 : ℝ) : ℂ)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hi1 hi2, ← integral_add hi3 hi4, ← sub_eq_add_neg]
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·)
    (integral_congr_ae (.of_forall fun _ ↦ by simp only [φ, sub_apply]; push_cast; ring))
    (integral_congr_ae (.of_forall fun _ ↦ by push_cast; ring)))
    (integral_congr_ae (.of_forall fun _ ↦ by push_cast; ring))

/-! ## 3. Weak Space-Time Solutions and the `H^s(ℝ)` Cauchy Problem -/

/-- Space-time distributional weak solution of the `ab`-equation on a time set `I ⊆ ℝ`: `u(·, t)`
and its spatial weak derivative `u_x(·, t)` belong to `L³(ℝ)` for each `t ∈ I`, and for every
`φ ∈ 𝓢(ℝ, ℂ)` and compactly supported smooth `η` with `tsupport η ⊆ I`, the weak time-evolution
identity holds with integrable time pairings. -/
def IsABWeakSolution (a b : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ ux : ℝ → ℝ → ℝ,
    (∀ t ∈ I, TauCeti.HasWeakLineDerivOn volume ⊤ (fun x ↦ u x t) (fun x ↦ ux x t) 1) ∧
    ∃ (hu : ∀ t ∈ I, MemLp (fun x ↦ u x t) 3 volume)
      (hux : ∀ t ∈ I, MemLp (fun x ↦ ux x t) 3 volume),
      ∀ (φ : 𝓢(ℝ, ℂ)) (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
        Integrable (fun t : ℝ ↦ -(@dite ℂ (t ∈ I) (Classical.propDecidable _)
          (fun ht ↦ memLpToDistr (hu t ht) φ) (fun _ ↦ 0)) * ((deriv η t : ℝ) : ℂ)) volume ∧
        Integrable (fun t : ℝ ↦ (@dite ℂ (t ∈ I) (Classical.propDecidable _)
          (fun ht ↦ abSpatialOp a b (hu t ht) (hux t ht) φ) (fun _ ↦ 0)) * (η t : ℂ)) volume ∧
        (∫ t : ℝ, (-(@dite ℂ (t ∈ I) (Classical.propDecidable _)
            (fun ht ↦ memLpToDistr (hu t ht) φ) (fun _ ↦ 0)) * ((deriv η t : ℝ) : ℂ) +
          (@dite ℂ (t ∈ I) (Classical.propDecidable _)
            (fun ht ↦ abSpatialOp a b (hu t ht) (hux t ht) φ) (fun _ ↦ 0)) * (η t : ℂ))) = 0

theorem isABWeakSolution_def (a b : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsABWeakSolution a b I u =
      (∃ ux : ℝ → ℝ → ℝ,
        (∀ t ∈ I, TauCeti.HasWeakLineDerivOn volume ⊤ (fun x ↦ u x t) (fun x ↦ ux x t) 1) ∧
        ∃ (hu : ∀ t ∈ I, MemLp (fun x ↦ u x t) 3 volume)
          (hux : ∀ t ∈ I, MemLp (fun x ↦ ux x t) 3 volume),
          ∀ (φ : 𝓢(ℝ, ℂ)) (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
            Integrable (fun t : ℝ ↦ -(@dite ℂ (t ∈ I) (Classical.propDecidable _)
              (fun ht ↦ memLpToDistr (hu t ht) φ) (fun _ ↦ 0)) * ((deriv η t : ℝ) : ℂ)) volume ∧
            Integrable (fun t : ℝ ↦ (@dite ℂ (t ∈ I) (Classical.propDecidable _)
              (fun ht ↦ abSpatialOp a b (hu t ht) (hux t ht) φ) (fun _ ↦ 0)) * (η t : ℂ)) volume ∧
            (∫ t : ℝ, (-(@dite ℂ (t ∈ I) (Classical.propDecidable _)
                (fun ht ↦ memLpToDistr (hu t ht) φ) (fun _ ↦ 0)) * ((deriv η t : ℝ) : ℂ) +
              (@dite ℂ (t ∈ I) (Classical.propDecidable _)
                (fun ht ↦ abSpatialOp a b (hu t ht) (hux t ht) φ) (fun _ ↦ 0)) * (η t : ℂ))) =
              0) := by rfl

@[simp, grind =]
theorem isABWeakSolution_iff {a b : ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ} :
    IsABWeakSolution a b I u ↔
      ∃ ux : ℝ → ℝ → ℝ,
        (∀ t ∈ I, TauCeti.HasWeakLineDerivOn volume ⊤ (fun x ↦ u x t) (fun x ↦ ux x t) 1) ∧
        ∃ (hu : ∀ t ∈ I, MemLp (fun x ↦ u x t) 3 volume)
          (hux : ∀ t ∈ I, MemLp (fun x ↦ ux x t) 3 volume),
          ∀ (φ : 𝓢(ℝ, ℂ)) (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
            Integrable (fun t : ℝ ↦ -(@dite ℂ (t ∈ I) (Classical.propDecidable _)
              (fun ht ↦ memLpToDistr (hu t ht) φ) (fun _ ↦ 0)) * ((deriv η t : ℝ) : ℂ)) volume ∧
            Integrable (fun t : ℝ ↦ (@dite ℂ (t ∈ I) (Classical.propDecidable _)
              (fun ht ↦ abSpatialOp a b (hu t ht) (hux t ht) φ) (fun _ ↦ 0)) * (η t : ℂ)) volume ∧
            (∫ t : ℝ, (-(@dite ℂ (t ∈ I) (Classical.propDecidable _)
                (fun ht ↦ memLpToDistr (hu t ht) φ) (fun _ ↦ 0)) * ((deriv η t : ℝ) : ℂ) +
              (@dite ℂ (t ∈ I) (Classical.propDecidable _)
                (fun ht ↦ abSpatialOp a b (hu t ht) (hux t ht) φ) (fun _ ↦ 0)) * (η t : ℂ))) =
              0 := by rfl

/-- Restricting a weak solution of the `ab`-equation from `I` to any subset `J ⊆ I`. -/
theorem IsABWeakSolution.mono {a b : ℝ} {I J : Set ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsABWeakSolution a b I u) (hJI : J ⊆ I) : IsABWeakSolution a b J u := by
  classical
  obtain ⟨ux, hw, hu, hux, hpair⟩ := h
  refine ⟨ux, fun t ht ↦ hw t (hJI ht), fun t ht ↦ hu t (hJI ht),
    fun t ht ↦ hux t (hJI ht), fun φ η hηs hηc hηJ ↦ ?_⟩
  obtain ⟨hi1, hi2, hint⟩ := hpair φ η hηs hηc (hηJ.trans hJI)
  have hf1 : (fun t : ℝ ↦
      -(if ht : t ∈ J then memLpToDistr (hu t (hJI ht)) φ else 0) * ((deriv η t : ℝ) : ℂ)) =
      (fun t : ℝ ↦
        -(if ht : t ∈ I then memLpToDistr (hu t ht) φ else 0) * ((deriv η t : ℝ) : ℂ)) := by
    ext t; by_cases htJ : t ∈ J
    · simp [htJ, hJI htJ]
    · simp [(notMem_tsupport_iff_eventuallyEq.mp fun hmem ↦ htJ (hηJ hmem)).deriv_eq]
  have hf2 : (fun t : ℝ ↦
      (if ht : t ∈ J then abSpatialOp a b (hu t (hJI ht)) (hux t (hJI ht)) φ else 0) * (η t : ℂ)) =
      (fun t : ℝ ↦
        (if ht : t ∈ I then abSpatialOp a b (hu t ht) (hux t ht) φ else 0) * (η t : ℂ)) := by
    ext t; by_cases htJ : t ∈ J
    · simp [htJ, hJI htJ]
    · simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ htJ (hηJ hmem)]
  rw [hf1, hf2]
  exact ⟨hi1, hi2, by rw [funext fun t ↦ congrArg₂ (· + ·) (congrFun hf1 t) (congrFun hf2 t), hint]⟩

/-- The identically zero space-time function is a weak solution of the `ab`-equation on `I`. -/
theorem isABWeakSolution_zero (a b : ℝ) (I : Set ℝ) :
    IsABWeakSolution a b I (fun _ _ ↦ 0) := by
  classical
  refine ⟨fun _ _ ↦ 0, fun _ _ ↦ TauCeti.hasWeakLineDerivOn_zero,
    fun _ _ ↦ MemLp.zero, fun _ _ ↦ MemLp.zero, fun _ _ _ _ _ ↦ ?_⟩
  have h0 : (0 : ℝ → ℝ) = fun _ ↦ 0 := rfl
  simp only [← h0, memLpToDistr_zero, abSpatialOp_zero, zero_apply, dite_eq_ite, ite_self,
    neg_zero, zero_mul, add_zero, integral_zero, and_true]
  exact ⟨integrable_zero _ _ _, integrable_zero _ _ _⟩

/-- Solution of the `H^s(ℝ)` Cauchy problem for the `ab`-equation on `[0, T]` with initial datum
`u₀ ∈ H^s(ℝ)`: `0 < T`, `U ∈ C([0, T]; H^s(ℝ))`, `U(0) = u₀`, and `U` is represented on `[0, T]`
by a space-time function `u` solving `IsABWeakSolution a b (0, T) u` with `u(·, t) ∈ L³(ℝ)` for all
`t ∈ [0, T]`. -/
def IsABCauchySolution (a b s : ℝ) (u₀ : H^{s}(ℝ)) (T : ℝ) (U : ℝ → H^{s}(ℝ)) : Prop :=
  0 < T ∧ ContinuousOn U (Set.Icc 0 T) ∧ U 0 = u₀ ∧
    ∃ u : ℝ → ℝ → ℝ, IsABWeakSolution a b (Set.Ioo 0 T) u ∧
      ∀ t ∈ Set.Icc 0 T, ∃ hu : MemLp (fun x ↦ u x t) 3 volume, (U t).toDistr = memLpToDistr hu

theorem isABCauchySolution_def (a b s : ℝ) (u₀ : H^{s}(ℝ)) (T : ℝ) (U : ℝ → H^{s}(ℝ)) :
    IsABCauchySolution a b s u₀ T U =
      (0 < T ∧ ContinuousOn U (Set.Icc 0 T) ∧ U 0 = u₀ ∧
        ∃ u : ℝ → ℝ → ℝ, IsABWeakSolution a b (Set.Ioo 0 T) u ∧
          ∀ t ∈ Set.Icc 0 T, ∃ hu : MemLp (fun x ↦ u x t) 3 volume,
            (U t).toDistr = memLpToDistr hu) := by rfl

@[simp, grind =]
theorem isABCauchySolution_iff {a b s : ℝ} {u₀ : H^{s}(ℝ)} {T : ℝ} {U : ℝ → H^{s}(ℝ)} :
    IsABCauchySolution a b s u₀ T U ↔
      0 < T ∧ ContinuousOn U (Set.Icc 0 T) ∧ U 0 = u₀ ∧
        ∃ u : ℝ → ℝ → ℝ, IsABWeakSolution a b (Set.Ioo 0 T) u ∧
          ∀ t ∈ Set.Icc 0 T, ∃ hu : MemLp (fun x ↦ u x t) 3 volume,
            (U t).toDistr = memLpToDistr hu := by rfl

/-- For every `T > 0`, `t ↦ 0` solves the `H^s(ℝ)` Cauchy problem with zero initial datum. -/
theorem isABCauchySolution_zero (a b s : ℝ) {T : ℝ} (hT : 0 < T) :
    IsABCauchySolution a b s 0 T (fun _ ↦ 0) := by
  refine ⟨hT, continuousOn_const, rfl, fun _ _ ↦ 0,
    isABWeakSolution_zero a b (Set.Ioo 0 T), fun _ _ ↦ ⟨MemLp.zero, ?_⟩⟩
  have h0 : (0 : ℝ → ℝ) = fun _ ↦ 0 := rfl
  simp only [BesselPotentialSpace.toDistr_zero, ← h0, memLpToDistr_zero]

/-! ## 4. Peakon Profiles, the `4 × 4` Peakon ODE, and the `(q, h, w, z)` System -/

/-- Spatial profile `x ↦ c exp(-|x - q|)` of a single peakon of amplitude `c` centered at `q`. -/
def peakonProfile (c q x : ℝ) : ℝ := c * Real.exp (-|x - q|)

theorem peakonProfile_def (c q x : ℝ) : peakonProfile c q x = c * Real.exp (-|x - q|) := by rfl

@[simp]
theorem peakonProfile_zero_left (q x : ℝ) : peakonProfile 0 q x = 0 := by simp [peakonProfile_def]

@[simp]
theorem peakonProfile_self (c q : ℝ) : peakonProfile c q q = c := by simp [peakonProfile_def]

/-- Spatial reflection symmetry `peakonProfile c q (-x) = peakonProfile c (-q) x`. -/
theorem peakonProfile_neg_x (c q x : ℝ) : peakonProfile c q (-x) = peakonProfile c (-q) x := by
  rw [peakonProfile_def, peakonProfile_def, show |-x - q| = |x - -q| by
    rw [← abs_neg (-x - q)]; congr 1; ring]

/-- Space-time two-peakon ansatz `u(x, t) = p₁(t) exp(-|x - q₁(t)|) + p₂(t) exp(-|x - q₂(t)|)`. -/
def twoPeakonProfile (q₁ q₂ p₁ p₂ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  peakonProfile (p₁ t) (q₁ t) x + peakonProfile (p₂ t) (q₂ t) x

theorem twoPeakonProfile_def (q₁ q₂ p₁ p₂ : ℝ → ℝ) (x t : ℝ) :
    twoPeakonProfile q₁ q₂ p₁ p₂ x t =
      peakonProfile (p₁ t) (q₁ t) x + peakonProfile (p₂ t) (q₂ t) x := by rfl

/-- Symmetry of `Papers.arxiv_2002_00399.twoPeakonProfile` under exchanging `(q₁, p₁)` and
`(q₂, p₂)`. -/
theorem twoPeakonProfile_comm (q₁ q₂ p₁ p₂ : ℝ → ℝ) (x t : ℝ) :
    twoPeakonProfile q₁ q₂ p₁ p₂ x t = twoPeakonProfile q₂ q₁ p₂ p₁ x t := add_comm _ _

/-- Right-hand side for `q₁'` in the `4 × 4` two-peakon ODE system of the `ab`-equation. -/
def twoPeakonQ1RHS (a q₁ q₂ p₁ p₂ : ℝ) : ℝ :=
  (1 - a) * p₁ ^ 2 + 2 * p₁ * p₂ * Real.exp (-|q₁ - q₂|) +
    (1 - 3 * a) * p₂ ^ 2 * Real.exp (-2 * |q₁ - q₂|)

theorem twoPeakonQ1RHS_def (a q₁ q₂ p₁ p₂ : ℝ) :
    twoPeakonQ1RHS a q₁ q₂ p₁ p₂ = (1 - a) * p₁ ^ 2 + 2 * p₁ * p₂ * Real.exp (-|q₁ - q₂|) +
      (1 - 3 * a) * p₂ ^ 2 * Real.exp (-2 * |q₁ - q₂|) := by rfl

/-- Right-hand side for `q₂'` in the `4 × 4` two-peakon ODE system of the `ab`-equation. -/
def twoPeakonQ2RHS (a q₁ q₂ p₁ p₂ : ℝ) : ℝ :=
  (1 - a) * p₂ ^ 2 + 2 * p₁ * p₂ * Real.exp (-|q₁ - q₂|) +
    (1 - 3 * a) * p₁ ^ 2 * Real.exp (-2 * |q₁ - q₂|)

theorem twoPeakonQ2RHS_def (a q₁ q₂ p₁ p₂ : ℝ) :
    twoPeakonQ2RHS a q₁ q₂ p₁ p₂ = (1 - a) * p₂ ^ 2 + 2 * p₁ * p₂ * Real.exp (-|q₁ - q₂|) +
      (1 - 3 * a) * p₁ ^ 2 * Real.exp (-2 * |q₁ - q₂|) := by rfl

/-- Right-hand side for `p₁'` in the `4 × 4` two-peakon ODE system of the `ab`-equation. -/
def twoPeakonP1RHS (b q₁ q₂ p₁ p₂ : ℝ) : ℝ :=
  (2 - b) * ODE.scalarSgn (q₂ - q₁) * p₁ * p₂ * Real.exp (-|q₁ - q₂|) *
    (p₁ + p₂ * Real.exp (-|q₁ - q₂|))

theorem twoPeakonP1RHS_def (b q₁ q₂ p₁ p₂ : ℝ) :
    twoPeakonP1RHS b q₁ q₂ p₁ p₂ =
      (2 - b) * ODE.scalarSgn (q₂ - q₁) * p₁ * p₂ * Real.exp (-|q₁ - q₂|) *
        (p₁ + p₂ * Real.exp (-|q₁ - q₂|)) := by rfl

/-- Right-hand side for `p₂'` in the `4 × 4` two-peakon ODE system of the `ab`-equation. -/
def twoPeakonP2RHS (b q₁ q₂ p₁ p₂ : ℝ) : ℝ :=
  (2 - b) * ODE.scalarSgn (q₁ - q₂) * p₁ * p₂ * Real.exp (-|q₁ - q₂|) *
    (p₁ * Real.exp (-|q₁ - q₂|) + p₂)

theorem twoPeakonP2RHS_def (b q₁ q₂ p₁ p₂ : ℝ) :
    twoPeakonP2RHS b q₁ q₂ p₁ p₂ =
      (2 - b) * ODE.scalarSgn (q₁ - q₂) * p₁ * p₂ * Real.exp (-|q₁ - q₂|) *
        (p₁ * Real.exp (-|q₁ - q₂|) + p₂) := by rfl

/-- Classical solution of the `4 × 4` two-peakon ODE system on `I ⊆ ℝ`. -/
def IsTwoPeakonODESol (a b : ℝ) (I : Set ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt q₁ (twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
    HasDerivAt q₂ (twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
    HasDerivAt p₁ (twoPeakonP1RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
    HasDerivAt p₂ (twoPeakonP2RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t

theorem isTwoPeakonODESol_def (a b : ℝ) (I : Set ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ) :
    IsTwoPeakonODESol a b I q₁ q₂ p₁ p₂ =
      (∀ t ∈ I, HasDerivAt q₁ (twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
        HasDerivAt q₂ (twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
        HasDerivAt p₁ (twoPeakonP1RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
        HasDerivAt p₂ (twoPeakonP2RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t) := by rfl

@[simp, grind =]
theorem isTwoPeakonODESol_iff {a b : ℝ} {I : Set ℝ} {q₁ q₂ p₁ p₂ : ℝ → ℝ} :
    IsTwoPeakonODESol a b I q₁ q₂ p₁ p₂ ↔
      ∀ t ∈ I, HasDerivAt q₁ (twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
        HasDerivAt q₂ (twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
        HasDerivAt p₁ (twoPeakonP1RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
        HasDerivAt p₂ (twoPeakonP2RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t := by rfl

/-- Restricting a solution of the two-peakon ODE system from `I` to `J ⊆ I`. -/
theorem IsTwoPeakonODESol.mono {a b : ℝ} {I J : Set ℝ} {q₁ q₂ p₁ p₂ : ℝ → ℝ}
    (h : IsTwoPeakonODESol a b I q₁ q₂ p₁ p₂) (hJI : J ⊆ I) :
    IsTwoPeakonODESol a b J q₁ q₂ p₁ p₂ := fun t ht ↦ h t (hJI ht)

/-- Exchanging `(q₁, p₁)` and `(q₂, p₂)` preserves solutions of the two-peakon ODE system. -/
theorem IsTwoPeakonODESol.symm {a b : ℝ} {I : Set ℝ} {q₁ q₂ p₁ p₂ : ℝ → ℝ}
    (h : IsTwoPeakonODESol a b I q₁ q₂ p₁ p₂) : IsTwoPeakonODESol a b I q₂ q₁ p₂ p₁ := by
  intro t ht
  obtain ⟨hq₁, hq₂, hp₁, hp₂⟩ := h t ht
  exact ⟨hq₂.congr_deriv (by rw [twoPeakonQ1RHS_def, twoPeakonQ2RHS_def, abs_sub_comm]; ring),
    hq₁.congr_deriv (by rw [twoPeakonQ1RHS_def, twoPeakonQ2RHS_def, abs_sub_comm]; ring),
    hp₂.congr_deriv (by rw [twoPeakonP1RHS_def, twoPeakonP2RHS_def, abs_sub_comm]; ring),
    hp₁.congr_deriv (by rw [twoPeakonP1RHS_def, twoPeakonP2RHS_def, abs_sub_comm]; ring)⟩

/-- Kernel factor `L_a(q) = 1 - a - (1 - 3a) exp(-2q)` governing relative peakon velocity `q'`. -/
def abKernelFactor (a q : ℝ) : ℝ := 1 - a - (1 - 3 * a) * Real.exp (-2 * q)

theorem abKernelFactor_def (a q : ℝ) :
    abKernelFactor a q = 1 - a - (1 - 3 * a) * Real.exp (-2 * q) := by rfl

@[simp]
theorem abKernelFactor_zero (a : ℝ) : abKernelFactor a 0 = 2 * a := by
  simp only [abKernelFactor_def, mul_zero, Real.exp_zero, mul_one]; ring

@[simp]
theorem abKernelFactor_inv_three (q : ℝ) : abKernelFactor (3 : ℝ)⁻¹ q = 2 / 3 := by
  rw [abKernelFactor_def]; ring

/-- At the critical parameter `a = 1 / 3` (including Camassa–Holm and FORQ), the kernel factor
`abKernelFactor (1 / 3) q` is identically `2 / 3`. -/
theorem abKernelFactor_one_third (q : ℝ) : abKernelFactor (1 / 3) q = 2 / 3 := by simp

/-- Equivalent regrouping `L_a(q) = (1 - exp(-2q)) + a (3 exp(-2q) - 1)`. -/
theorem abKernelFactor_eq_alt (a q : ℝ) :
    abKernelFactor a q = (1 - Real.exp (-2 * q)) + a * (3 * Real.exp (-2 * q) - 1) := by
  rw [abKernelFactor_def]; ring

/-- Solution of the reduced `(q, h, w, z)` initial value problem on `[0, T)`. -/
def IsQHWZSol (a b μ h₀ w₀ z₀ T : ℝ) (q h w z : ℝ → ℝ) : Prop :=
  0 < T ∧ q 0 = μ ∧ h 0 = h₀ ∧ w 0 = w₀ ∧ z 0 = z₀ ∧
    ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt q (h t * w t * abKernelFactor a (q t)) (Set.Ico 0 T) t ∧
      HasDerivWithinAt h (-(2 - b) * w t * z t * (1 + Real.exp (-q t)) * Real.exp (-q t))
        (Set.Ico 0 T) t ∧
      HasDerivWithinAt w (-(2 - b) * h t * z t * (1 - Real.exp (-q t)) * Real.exp (-q t))
        (Set.Ico 0 T) t ∧
      HasDerivWithinAt z ((2 - b) * h t * w t * z t * Real.exp (-2 * q t)) (Set.Ico 0 T) t

theorem isQHWZSol_def (a b μ h₀ w₀ z₀ T : ℝ) (q h w z : ℝ → ℝ) :
    IsQHWZSol a b μ h₀ w₀ z₀ T q h w z =
      (0 < T ∧ q 0 = μ ∧ h 0 = h₀ ∧ w 0 = w₀ ∧ z 0 = z₀ ∧
        ∀ t ∈ Set.Ico 0 T,
          HasDerivWithinAt q (h t * w t * abKernelFactor a (q t)) (Set.Ico 0 T) t ∧
          HasDerivWithinAt h (-(2 - b) * w t * z t * (1 + Real.exp (-q t)) * Real.exp (-q t))
            (Set.Ico 0 T) t ∧
          HasDerivWithinAt w (-(2 - b) * h t * z t * (1 - Real.exp (-q t)) * Real.exp (-q t))
            (Set.Ico 0 T) t ∧
          HasDerivWithinAt z ((2 - b) * h t * w t * z t * Real.exp (-2 * q t))
            (Set.Ico 0 T) t) := by rfl

@[simp, grind =]
theorem isQHWZSol_iff {a b μ h₀ w₀ z₀ T : ℝ} {q h w z : ℝ → ℝ} :
    IsQHWZSol a b μ h₀ w₀ z₀ T q h w z ↔
      0 < T ∧ q 0 = μ ∧ h 0 = h₀ ∧ w 0 = w₀ ∧ z 0 = z₀ ∧
        ∀ t ∈ Set.Ico 0 T,
          HasDerivWithinAt q (h t * w t * abKernelFactor a (q t)) (Set.Ico 0 T) t ∧
          HasDerivWithinAt h (-(2 - b) * w t * z t * (1 + Real.exp (-q t)) * Real.exp (-q t))
            (Set.Ico 0 T) t ∧
          HasDerivWithinAt w (-(2 - b) * h t * z t * (1 - Real.exp (-q t)) * Real.exp (-q t))
            (Set.Ico 0 T) t ∧
          HasDerivWithinAt z ((2 - b) * h t * w t * z t * Real.exp (-2 * q t))
            (Set.Ico 0 T) t := by rfl

/-- Algebraic identity factoring `q₂' - q₁'` as `(p₂ - p₁)(p₁ + p₂) L_a(|q₁ - q₂|)`. -/
theorem twoPeakon_q_deriv (a q₁ q₂ p₁ p₂ : ℝ) :
    twoPeakonQ2RHS a q₁ q₂ p₁ p₂ - twoPeakonQ1RHS a q₁ q₂ p₁ p₂ =
      (p₂ - p₁) * (p₁ + p₂) * abKernelFactor a |q₁ - q₂| := by
  rw [twoPeakonQ2RHS_def, twoPeakonQ1RHS_def, abKernelFactor_def]; ring

private lemma twoPeakonP1RHS_of_lt (b : ℝ) {q₁ q₂ : ℝ} (hq : q₁ < q₂) (p₁ p₂ : ℝ) :
    twoPeakonP1RHS b q₁ q₂ p₁ p₂ =
      (2 - b) * p₁ * p₂ * Real.exp (-(q₂ - q₁)) * (p₁ + p₂ * Real.exp (-(q₂ - q₁))) := by
  have habs : |q₁ - q₂| = q₂ - q₁ := by rw [abs_of_neg (sub_neg.mpr hq)]; ring
  rw [twoPeakonP1RHS_def, ODE.scalarSgn_of_pos (sub_pos.mpr hq), habs]; ring

private lemma twoPeakonP2RHS_of_lt (b : ℝ) {q₁ q₂ : ℝ} (hq : q₁ < q₂) (p₁ p₂ : ℝ) :
    twoPeakonP2RHS b q₁ q₂ p₁ p₂ =
      -(2 - b) * p₁ * p₂ * Real.exp (-(q₂ - q₁)) * (p₁ * Real.exp (-(q₂ - q₁)) + p₂) := by
  have habs : |q₁ - q₂| = q₂ - q₁ := by rw [abs_of_neg (sub_neg.mpr hq)]; ring
  rw [twoPeakonP2RHS_def, ODE.scalarSgn_of_neg (sub_neg.mpr hq), habs]; ring

private lemma exp_neg_sub_sq (q₁ q₂ : ℝ) :
    Real.exp (-(q₂ - q₁)) * Real.exp (-(q₂ - q₁)) = Real.exp (-2 * (q₂ - q₁)) := by
  rw [← Real.exp_add]; congr 1; ring

/-- For `q₁ < q₂`, `p₂' - p₁'` simplifies to
`-(2 - b) (p₁ p₂) (p₁ + p₂) (1 + exp(-(q₂ - q₁))) exp(-(q₂ - q₁))`. -/
theorem twoPeakon_h_deriv (b : ℝ) {q₁ q₂ : ℝ} (hq : q₁ < q₂) (p₁ p₂ : ℝ) :
    twoPeakonP2RHS b q₁ q₂ p₁ p₂ - twoPeakonP1RHS b q₁ q₂ p₁ p₂ =
      -(2 - b) * (p₁ * p₂) * (p₁ + p₂) * (1 + Real.exp (-(q₂ - q₁))) *
        Real.exp (-(q₂ - q₁)) := by
  rw [twoPeakonP2RHS_of_lt b hq, twoPeakonP1RHS_of_lt b hq]; ring

/-- For `q₁ < q₂`, `p₁' + p₂'` simplifies to
`-(2 - b) (p₂ - p₁) (p₁ p₂) (1 - exp(-(q₂ - q₁))) exp(-(q₂ - q₁))`. -/
theorem twoPeakon_w_deriv (b : ℝ) {q₁ q₂ : ℝ} (hq : q₁ < q₂) (p₁ p₂ : ℝ) :
    twoPeakonP1RHS b q₁ q₂ p₁ p₂ + twoPeakonP2RHS b q₁ q₂ p₁ p₂ =
      -(2 - b) * (p₂ - p₁) * (p₁ * p₂) * (1 - Real.exp (-(q₂ - q₁))) *
        Real.exp (-(q₂ - q₁)) := by
  rw [twoPeakonP1RHS_of_lt b hq, twoPeakonP2RHS_of_lt b hq]; ring

/-- For `q₁ < q₂`, `p₁' p₂ + p₁ p₂' = (2 - b) (p₂ - p₁) (p₁ + p₂) (p₁ p₂) exp(-2 (q₂ - q₁))`. -/
theorem twoPeakon_z_deriv (b : ℝ) {q₁ q₂ : ℝ} (hq : q₁ < q₂) (p₁ p₂ : ℝ) :
    twoPeakonP1RHS b q₁ q₂ p₁ p₂ * p₂ + p₁ * twoPeakonP2RHS b q₁ q₂ p₁ p₂ =
      (2 - b) * (p₂ - p₁) * (p₁ + p₂) * (p₁ * p₂) * Real.exp (-2 * (q₂ - q₁)) := by
  rw [twoPeakonP1RHS_of_lt b hq, twoPeakonP2RHS_of_lt b hq]
  linear_combination (2 - b) * (p₂ - p₁) * (p₁ + p₂) * (p₁ * p₂) * exp_neg_sub_sq q₁ q₂

/-- For `q₁ < q₂`, `2 p₂ p₂' - 2 p₁ p₁'` simplifies to
`2 (b - 2) p₁ p₂ ((p₁² + p₂²) exp(-(q₂ - q₁)) + 2 p₁ p₂ exp(-2 (q₂ - q₁)))`. -/
theorem twoPeakon_p_diff_sq_deriv (b : ℝ) {q₁ q₂ : ℝ} (hq : q₁ < q₂) (p₁ p₂ : ℝ) :
    2 * p₂ * twoPeakonP2RHS b q₁ q₂ p₁ p₂ - 2 * p₁ * twoPeakonP1RHS b q₁ q₂ p₁ p₂ =
      2 * (b - 2) * p₁ * p₂ *
        ((p₁ ^ 2 + p₂ ^ 2) * Real.exp (-(q₂ - q₁)) +
          2 * p₁ * p₂ * Real.exp (-2 * (q₂ - q₁))) := by
  rw [twoPeakonP2RHS_of_lt b hq, twoPeakonP1RHS_of_lt b hq]
  linear_combination 4 * (b - 2) * p₁ ^ 2 * p₂ ^ 2 * exp_neg_sub_sq q₁ q₂

/-- Any solution `(q₁, q₂, p₁, p₂)` of the `4 × 4` two-peakon ODE system on `[0, T)` satisfying
`q₁(t) < q₂(t)` on `[0, T)` induces a solution `(q₂ - q₁, p₂ - p₁, p₁ + p₂, p₁ p₂)` of the reduced
`(q, h, w, z)` initial value problem on `[0, T)`. -/
theorem isQHWZSol_of_isTwoPeakonODESol {a b T : ℝ} {q₁ q₂ p₁ p₂ : ℝ → ℝ}
    (hT : 0 < T) (hode : IsTwoPeakonODESol a b (Set.Ico 0 T) q₁ q₂ p₁ p₂)
    (hlt : ∀ t ∈ Set.Ico 0 T, q₁ t < q₂ t) :
    IsQHWZSol a b (q₂ 0 - q₁ 0) (p₂ 0 - p₁ 0) (p₁ 0 + p₂ 0) (p₁ 0 * p₂ 0) T
      (fun t ↦ q₂ t - q₁ t) (fun t ↦ p₂ t - p₁ t)
      (fun t ↦ p₁ t + p₂ t) (fun t ↦ p₁ t * p₂ t) := by
  refine ⟨hT, rfl, rfl, rfl, rfl, fun t ht ↦ ?_⟩
  obtain ⟨hdq₁, hdq₂, hdp₁, hdp₂⟩ := hode t ht
  have hqt : q₁ t < q₂ t := hlt t ht
  have habs : |q₁ t - q₂ t| = q₂ t - q₁ t := by rw [abs_of_neg (sub_neg.mpr hqt)]; ring
  exact ⟨(hdq₂.sub hdq₁).hasDerivWithinAt.congr_deriv (by rw [twoPeakon_q_deriv, habs]),
    (hdp₂.sub hdp₁).hasDerivWithinAt.congr_deriv (by rw [twoPeakon_h_deriv b hqt]; ring),
    (hdp₁.add hdp₂).hasDerivWithinAt.congr_deriv (by rw [twoPeakon_w_deriv b hqt]),
    (hdp₁.mul hdp₂).hasDerivWithinAt.congr_deriv (by rw [twoPeakon_z_deriv b hqt])⟩

end Papers.arxiv_2002_00399
