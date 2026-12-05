module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dong An, Di Fang, Lin Lin, "Time-dependent unbounded Hamiltonian simulation with vector norm
scaling", arXiv:2012.13105 (v1), https://arxiv.org/abs/2012.13105v1 (DOI:
10.22331/q-2021-05-26-459; Quantum 5, 459 (2021)). Original paper copyright (c) 2020-2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2012_13105.Preliminaries

import PaperLib.Analysis.ODE.UnitaryPropagator
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Control Hamiltonians and Time-Dependent Trotter Splitting Schemes

Formalization of the bilinear quantum control Hamiltonian generator, exact time-ordered evolution
propagator, first- and second-order standard and generalized Trotter splitting operators, unitarity,
variation of parameters on arbitrary compact intervals, and telescoping product estimates for
Dong An, Di Fang, and Lin Lin, *Time-dependent unbounded Hamiltonian simulation with vector norm
scaling* (`arXiv:2012.13105v1`), Section 3.1.

## Main declarations

- **Exact control evolution propagator**: `controlGenerator`,
  `controlGenerator_def`, `controlGenerator_apply`,
  `continuous_controlGenerator`, `exactPropagator`,
  `exactPropagator_def`, `exactPropagator_self`,
  `exactPropagator_comp`, `hasDerivAt_exactPropagator_left`,
  `hasDerivAt_exactPropagator_right`,
  `exactPropagator_sub_of_hasDerivAt`,
  `exactPropagator_apply_sub_of_hasDerivAt`.
- **First- and second-order Trotter splitting schemes**: `stdTrotter1`,
  `stdTrotter1_def`, `genTrotter1`,
  `genTrotter1_def`, `stdTrotter2`,
  `stdTrotter2_def`, `genTrotter2`,
  `genTrotter2_def`.
- **Unitarity and norm preservation**: `exactPropagator_mem_unitary`,
  `stdTrotter1_mem_unitary`, `genTrotter1_mem_unitary`,
  `stdTrotter2_mem_unitary`, `genTrotter2_mem_unitary`,
  `norm_exactPropagator_apply`,
  `rescaledNorm_exactPropagator_apply`.
- **Global $L$-step discrete propagators and telescoping estimates**:
  `discretePropagator`, `discretePropagator_def`,
  `discretePropagator_zero`, `discretePropagator_prefix_succ`,
  `discretePropagator_mem_unitary`,
  `discretePropagator_exactPropagator`,
  `norm_discretePropagator_sub_le`,
  `norm_discretePropagator_sub_le_of_forall`,
  `norm_discretePropagator_apply_sub_le`.
- **Time-shift invariance and constant-control propagator**:
  `exactPropagator_const`, `exactPropagator_shift`, `stdTrotter1_shift`,
  `genTrotter1_shift`, `stdTrotter2_shift`, `genTrotter2_shift`.

## Source correspondence

- `main.tex` (`arXiv:2012.13105v1`), Section 3.1:
  - Control Hamiltonian  and propagator :
    `controlGenerator`, `exactPropagator`.
  - First-order standard Trotter :
    `stdTrotter1`.
  - First-order generalized Trotter :
    `genTrotter1`.
  - Second-order standard Trotter :
    `stdTrotter2`.
  - Second-order generalized Trotter :
    `genTrotter2`.

## Formalization Notes

None.
-/

public section

open Set intervalIntegral

namespace Papers.arxiv_2012_13105

/-! ### Bilinear Control Generator and Exact Evolution Propagator -/

section ExactPropagator

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- The anti-Hermitian generator `-I * (f₁ t • H₁ + f₂ t • H₂)` associated with the bilinear
quantum control Hamiltonian `H(t) = f₁(t) H₁ + f₂(t) H₂`. -/
def controlGenerator (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (t : ℝ) : B :=
  -(Complex.I * (f₁ t : ℂ)) • H₁ - (Complex.I * (f₂ t : ℂ)) • H₂

/-- Function-level unfolding of `controlGenerator`. -/
theorem controlGenerator_def (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) :
    controlGenerator f₁ f₂ H₁ H₂ =
      fun t ↦ -(Complex.I * (f₁ t : ℂ)) • H₁ - (Complex.I * (f₂ t : ℂ)) • H₂ := by rfl

/-- Pointwise evaluation of `controlGenerator`. -/
@[simp, grind =]
theorem controlGenerator_apply (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (t : ℝ) :
    controlGenerator f₁ f₂ H₁ H₂ t =
      -(Complex.I * (f₁ t : ℂ)) • H₁ - (Complex.I * (f₂ t : ℂ)) • H₂ := by rfl

/-- Continuity of `controlGenerator` when `f₁` and `f₂` are continuous. -/
theorem continuous_controlGenerator {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (H₁ H₂ : B) : Continuous (controlGenerator f₁ f₂ H₁ H₂) := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  have hc₁ : Continuous fun t : ℝ ↦ -(Complex.I * (f₁ t : ℂ)) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hf₁)).neg
  have hc₂ : Continuous fun t : ℝ ↦ (Complex.I * (f₂ t : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp hf₂)
  exact (hc₁.smul continuous_const).sub (hc₂.smul continuous_const)

/-- The two-parameter time-ordered evolution propagator `U(t, s)` solving
`∂_t U(t, s) = -I * (f₁ t • H₁ + f₂ t • H₂) * U(t, s)` with `U(s, s) = 1`. -/
noncomputable def exactPropagator (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (t s : ℝ) : B :=
  TauCeti.linearPropagator (controlGenerator f₁ f₂ H₁ H₂) t s

/-- Definition unfolding of `exactPropagator`. -/
theorem exactPropagator_def (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (t s : ℝ) :
    exactPropagator f₁ f₂ H₁ H₂ t s =
      TauCeti.linearPropagator (controlGenerator f₁ f₂ H₁ H₂) t s := by rfl

variable [CompleteSpace B]

/-- Identity property `U(s, s) = 1` of `exactPropagator`. -/
@[simp]
theorem exactPropagator_self {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (H₁ H₂ : B) (s : ℝ) : exactPropagator f₁ f₂ H₁ H₂ s s = 1 := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  exact TauCeti.linearPropagator_self (continuous_controlGenerator hf₁ hf₂ H₁ H₂) s

/-- Semigroup composition property `U(t, u) * U(u, s) = U(t, s)` of
`exactPropagator`. -/
theorem exactPropagator_comp {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (H₁ H₂ : B) (t u s : ℝ) :
    exactPropagator f₁ f₂ H₁ H₂ t u * exactPropagator f₁ f₂ H₁ H₂ u s =
      exactPropagator f₁ f₂ H₁ H₂ t s := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  exact TauCeti.linearPropagator_mul_linearPropagator
    (continuous_controlGenerator hf₁ hf₂ H₁ H₂) t u s

/-- Forward derivative of `exactPropagator` in its target time `t`. -/
theorem hasDerivAt_exactPropagator_left {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (H₁ H₂ : B) (t s : ℝ) :
    HasDerivAt (fun τ ↦ exactPropagator f₁ f₂ H₁ H₂ τ s)
      (controlGenerator f₁ f₂ H₁ H₂ t * exactPropagator f₁ f₂ H₁ H₂ t s) t := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  exact TauCeti.hasDerivAt_linearPropagator_left (continuous_controlGenerator hf₁ hf₂ H₁ H₂) t s

/-- Backward derivative of `exactPropagator` in its initial time `s`. -/
theorem hasDerivAt_exactPropagator_right {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (H₁ H₂ : B) (t s : ℝ) :
    HasDerivAt (fun σ ↦ exactPropagator f₁ f₂ H₁ H₂ t σ)
      (-(exactPropagator f₁ f₂ H₁ H₂ t s * controlGenerator f₁ f₂ H₁ H₂ s)) s := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  exact TauCeti.hasDerivAt_linearPropagator_right (continuous_controlGenerator hf₁ hf₂ H₁ H₂) t s

/-- Duhamel error identity on `[a, b]` in a complex Banach algebra: if `U_tilde a = 1` and
`U_tilde' τ = controlGenerator f₁ f₂ H₁ H₂ τ * U_tilde τ + R τ` on `[a, b]`, then
`U_tilde b - exactPropagator f₁ f₂ H₁ H₂ b a = ∫ s in a..b, exactPropagator f₁ f₂ H₁ H₂ b s * R s`.
-/
theorem exactPropagator_sub_of_hasDerivAt {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (H₁ H₂ : B) {a b : ℝ} (hab : a ≤ b) {U_tilde R : ℝ → B}
    (hU₀ : U_tilde a = 1) (hR : ContinuousOn R (Set.Icc a b))
    (hU : ∀ τ ∈ Set.Icc a b,
      HasDerivAt U_tilde (controlGenerator f₁ f₂ H₁ H₂ τ * U_tilde τ + R τ) τ) :
    U_tilde b - exactPropagator f₁ f₂ H₁ H₂ b a =
      ∫ s in a..b, exactPropagator f₁ f₂ H₁ H₂ b s * R s := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  have hG := continuous_controlGenerator hf₁ hf₂ H₁ H₂
  let φ : ℝ → B := fun s ↦ exactPropagator f₁ f₂ H₁ H₂ b s * U_tilde s
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt φ (exactPropagator f₁ f₂ H₁ H₂ b s * R s) s := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    refine ((hasDerivAt_exactPropagator_right hf₁ hf₂ H₁ H₂ b s).mul (hU s hs)).congr_deriv ?_
    simp only [neg_mul, mul_add, mul_assoc, neg_add_cancel_left]
  have hint : IntervalIntegrable (fun s ↦ exactPropagator f₁ f₂ H₁ H₂ b s * R s)
      MeasureTheory.volume a b := by
    have hcont : ContinuousOn (fun s ↦ exactPropagator f₁ f₂ H₁ H₂ b s * R s) (Set.Icc a b) :=
      ((TauCeti.continuous_linearPropagator hG).comp
        (continuous_const.prodMk continuous_id)).continuousOn.mul hR
    exact hcont.intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hφa : φ a = exactPropagator f₁ f₂ H₁ H₂ b a := by simp [φ, hU₀]
  have hφb : φ b = U_tilde b := by simp [φ, exactPropagator_self hf₁ hf₂ H₁ H₂ b]
  rw [hφa, hφb] at hftc
  exact hftc.symm

end ExactPropagator

/-! ### Vector Duhamel Formula for the Exact Control Propagator -/

section ExactPropagatorVector

/-- Duhamel vector error identity on `[a, b]` in a complex Banach space `E`: if `u_tilde a = u₀`
and `u_tilde' τ = controlGenerator f₁ f₂ H₁ H₂ τ (u_tilde τ) + r τ` on `[a, b]`, then
`u_tilde b - exactPropagator f₁ f₂ H₁ H₂ b a u₀ =
  ∫ s in a..b, exactPropagator f₁ f₂ H₁ H₂ b s (r s)`. -/
theorem exactPropagator_apply_sub_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (H₁ H₂ : E →L[ℂ] E) {a b : ℝ} (hab : a ≤ b) {u_tilde r : ℝ → E}
    {u₀ : E} (hu₀ : u_tilde a = u₀) (hr : ContinuousOn r (Set.Icc a b))
    (hu : ∀ τ ∈ Set.Icc a b,
      HasDerivAt u_tilde (controlGenerator f₁ f₂ H₁ H₂ τ (u_tilde τ) + r τ) τ) :
    u_tilde b - exactPropagator f₁ f₂ H₁ H₂ b a u₀ =
      ∫ s in a..b, exactPropagator f₁ f₂ H₁ H₂ b s (r s) := by
  let : NormedAlgebra ℝ (E →L[ℂ] E) := .restrictScalars ℝ ℂ (E →L[ℂ] E)
  have hG := continuous_controlGenerator hf₁ hf₂ H₁ H₂
  let ψ : ℝ → E := fun s ↦ exactPropagator f₁ f₂ H₁ H₂ b s (u_tilde s)
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt ψ (exactPropagator f₁ f₂ H₁ H₂ b s (r s)) s := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    let toReal : (E →L[ℂ] E) →L[ℝ] (E →L[ℝ] E) :=
      (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).toContinuousLinearMap
    have hprop := toReal.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exactPropagator_right hf₁ hf₂ H₁ H₂ b s)
    refine (hprop.clm_apply (hu s hs)).congr_deriv ?_
    simp only [toReal, LinearIsometry.coe_toContinuousLinearMap,
      ContinuousLinearMap.coe_restrictScalarsIsometry, Function.comp_apply, map_add]
    change (-(exactPropagator f₁ f₂ H₁ H₂ b s * controlGenerator f₁ f₂ H₁ H₂ s)) (u_tilde s) +
        (exactPropagator f₁ f₂ H₁ H₂ b s (controlGenerator f₁ f₂ H₁ H₂ s (u_tilde s)) +
          exactPropagator f₁ f₂ H₁ H₂ b s (r s)) =
      exactPropagator f₁ f₂ H₁ H₂ b s (r s)
    simp only [neg_apply, mul_apply_eq_comp, neg_add_cancel_left]
  have hint : IntervalIntegrable (fun s ↦ exactPropagator f₁ f₂ H₁ H₂ b s (r s))
      MeasureTheory.volume a b := by
    have hcont : ContinuousOn (fun s ↦ exactPropagator f₁ f₂ H₁ H₂ b s (r s)) (Set.Icc a b) :=
      ((TauCeti.continuous_linearPropagator hG).comp
        (continuous_const.prodMk continuous_id)).continuousOn.clm_apply hr
    exact hcont.intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hψa : ψ a = exactPropagator f₁ f₂ H₁ H₂ b a u₀ := by simp [ψ, hu₀]
  have hψb : ψ b = u_tilde b := by simp [ψ, exactPropagator_self hf₁ hf₂ H₁ H₂ b]
  rw [hψa, hψb] at hftc
  exact hftc.symm

end ExactPropagatorVector

/-! ### First- and Second-Order Standard and Generalized Trotter Schemes -/

section TrotterDefinitions

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- First-order standard Trotter splitting operator on `[t₁, t₂]`:
`exp(-I * f₂ t₂ * (t₂ - t₁) • H₂) * exp(-I * f₁ t₂ * (t₂ - t₁) • H₁)`. -/
noncomputable def stdTrotter1 (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (t₂ t₁ : ℝ) : B :=
  let h := t₂ - t₁
  NormedSpace.exp (-(Complex.I * ((f₂ t₂ * h : ℝ) : ℂ)) • H₂) *
    NormedSpace.exp (-(Complex.I * ((f₁ t₂ * h : ℝ) : ℂ)) • H₁)

/-- Definition unfolding of `stdTrotter1`. -/
theorem stdTrotter1_def (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (t₂ t₁ : ℝ) :
    stdTrotter1 f₁ f₂ H₁ H₂ t₂ t₁ =
      NormedSpace.exp (-(Complex.I * ((f₂ t₂ * (t₂ - t₁) : ℝ) : ℂ)) • H₂) *
        NormedSpace.exp (-(Complex.I * ((f₁ t₂ * (t₂ - t₁) : ℝ) : ℂ)) • H₁) := by rfl

/-- First-order generalized Trotter splitting operator on `[t₁, t₂]`:
`exp(-I * (∫ s in t₁..t₂, f₂ s) • H₂) * exp(-I * (∫ s in t₁..t₂, f₁ s) • H₁)`. -/
noncomputable def genTrotter1 (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (t₂ t₁ : ℝ) : B :=
  NormedSpace.exp (-(Complex.I * ((∫ s in t₁..t₂, f₂ s : ℝ) : ℂ)) • H₂) *
    NormedSpace.exp (-(Complex.I * ((∫ s in t₁..t₂, f₁ s : ℝ) : ℂ)) • H₁)

/-- Definition unfolding of `genTrotter1`. -/
theorem genTrotter1_def (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (t₂ t₁ : ℝ) :
    genTrotter1 f₁ f₂ H₁ H₂ t₂ t₁ =
      NormedSpace.exp (-(Complex.I * ((∫ s in t₁..t₂, f₂ s : ℝ) : ℂ)) • H₂) *
        NormedSpace.exp (-(Complex.I * ((∫ s in t₁..t₂, f₁ s : ℝ) : ℂ)) • H₁) := by rfl

/-- Second-order standard Trotter splitting operator on `[t₁, t₂]` with midpoint `m = (t₁ + t₂)/2`
and step size `h = t₂ - t₁`:
`exp(-I * ((h/2) * f₁ m) • H₁) * exp(-I * (h * f₂ m) • H₂) * exp(-I * ((h/2) * f₁ m) • H₁)`. -/
noncomputable def stdTrotter2 (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (t₂ t₁ : ℝ) : B :=
  let h := t₂ - t₁
  let mid := (t₁ + t₂) / 2
  NormedSpace.exp (-(Complex.I * (((h / 2) * f₁ mid : ℝ) : ℂ)) • H₁) *
    NormedSpace.exp (-(Complex.I * ((h * f₂ mid : ℝ) : ℂ)) • H₂) *
    NormedSpace.exp (-(Complex.I * (((h / 2) * f₁ mid : ℝ) : ℂ)) • H₁)

/-- Definition unfolding of `stdTrotter2`. -/
theorem stdTrotter2_def (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (t₂ t₁ : ℝ) :
    stdTrotter2 f₁ f₂ H₁ H₂ t₂ t₁ =
      NormedSpace.exp
          (-(Complex.I * ((((t₂ - t₁) / 2) * f₁ ((t₁ + t₂) / 2) : ℝ) : ℂ)) • H₁) *
        NormedSpace.exp
          (-(Complex.I * (((t₂ - t₁) * f₂ ((t₁ + t₂) / 2) : ℝ) : ℂ)) • H₂) *
        NormedSpace.exp
          (-(Complex.I *
            ((((t₂ - t₁) / 2) * f₁ ((t₁ + t₂) / 2) : ℝ) : ℂ)) • H₁) := by
  rfl

/-- Second-order generalized Trotter splitting operator on `[t₁, t₂]` with midpoint
`m = (t₁ + t₂)/2`:
`exp(-I * (∫ s in m..t₂, f₁ s) • H₁) * exp(-I * (∫ s in t₁..t₂, f₂ s) • H₂) *
  exp(-I * (∫ s in t₁..m, f₁ s) • H₁)`. -/
noncomputable def genTrotter2 (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (t₂ t₁ : ℝ) : B :=
  let mid := (t₁ + t₂) / 2
  NormedSpace.exp (-(Complex.I * ((∫ s in mid..t₂, f₁ s : ℝ) : ℂ)) • H₁) *
    NormedSpace.exp (-(Complex.I * ((∫ s in t₁..t₂, f₂ s : ℝ) : ℂ)) • H₂) *
    NormedSpace.exp (-(Complex.I * ((∫ s in t₁..mid, f₁ s : ℝ) : ℂ)) • H₁)

/-- Definition unfolding of `genTrotter2`. -/
theorem genTrotter2_def (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (t₂ t₁ : ℝ) :
    genTrotter2 f₁ f₂ H₁ H₂ t₂ t₁ =
      NormedSpace.exp (-(Complex.I * ((∫ s in ((t₁ + t₂) / 2)..t₂, f₁ s : ℝ) : ℂ)) • H₁) *
        NormedSpace.exp (-(Complex.I * ((∫ s in t₁..t₂, f₂ s : ℝ) : ℂ)) • H₂) *
        NormedSpace.exp
          (-(Complex.I *
            ((∫ s in t₁..((t₁ + t₂) / 2), f₁ s : ℝ) : ℂ)) • H₁) := by rfl

end TrotterDefinitions

/-! ### Unitarity and Norm Preservation -/

section Unitarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma neg_smul_I_real_mem_unitary_exp {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (r : ℝ) :
    NormedSpace.exp (-(Complex.I * (r : ℂ)) • A) ∈ unitary (E →L[ℂ] E) := by
  let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_smul, hA.star_eq, star_neg, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I]
  simp only [neg_smul, mul_neg, neg_neg, mul_comm (r : ℂ) Complex.I]

private lemma controlGenerator_mem_skewAdjoint (f₁ f₂ : ℝ → ℝ) {H₁ H₂ : E →L[ℂ] E}
    (hH₁ : IsSelfAdjoint H₁) (hH₂ : IsSelfAdjoint H₂) (t : ℝ) :
    controlGenerator f₁ f₂ H₁ H₂ t ∈ skewAdjoint (E →L[ℂ] E) := by
  rw [controlGenerator_apply, skewAdjoint.mem_iff, star_sub, star_smul, star_smul,
    hH₁.star_eq, hH₂.star_eq, star_neg, star_mul, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  simp only [neg_smul, mul_neg, neg_neg, sub_neg_eq_add, mul_comm _ Complex.I]
  abel

/-- The exact evolution operator `exactPropagator f₁ f₂ H₁ H₂ t s` is unitary whenever `H₁, H₂` are
self-adjoint bounded operators and `f₁, f₂` are continuous. -/
theorem exactPropagator_mem_unitary {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) {H₁ H₂ : E →L[ℂ] E} (hH₁ : IsSelfAdjoint H₁)
    (hH₂ : IsSelfAdjoint H₂) (t s : ℝ) :
    exactPropagator f₁ f₂ H₁ H₂ t s ∈ unitary (E →L[ℂ] E) := by
  let : NormedAlgebra ℝ (E →L[ℂ] E) := .restrictScalars ℝ ℂ (E →L[ℂ] E)
  exact TauCeti.linearPropagator_mem_unitary (continuous_controlGenerator hf₁ hf₂ H₁ H₂)
    (fun τ ↦ controlGenerator_mem_skewAdjoint f₁ f₂ hH₁ hH₂ τ) t s

/-- First-order standard Trotter operator `stdTrotter1 f₁ f₂ H₁ H₂ t₂ t₁` is unitary when
`H₁, H₂` are self-adjoint. -/
theorem stdTrotter1_mem_unitary (f₁ f₂ : ℝ → ℝ) {H₁ H₂ : E →L[ℂ] E} (hH₁ : IsSelfAdjoint H₁)
    (hH₂ : IsSelfAdjoint H₂) (t₂ t₁ : ℝ) :
    stdTrotter1 f₁ f₂ H₁ H₂ t₂ t₁ ∈ unitary (E →L[ℂ] E) :=
  (unitary (E →L[ℂ] E)).mul_mem (neg_smul_I_real_mem_unitary_exp hH₂ _)
    (neg_smul_I_real_mem_unitary_exp hH₁ _)

/-- First-order generalized Trotter operator `genTrotter1 f₁ f₂ H₁ H₂ t₂ t₁` is unitary when
`H₁, H₂` are self-adjoint. -/
theorem genTrotter1_mem_unitary (f₁ f₂ : ℝ → ℝ) {H₁ H₂ : E →L[ℂ] E} (hH₁ : IsSelfAdjoint H₁)
    (hH₂ : IsSelfAdjoint H₂) (t₂ t₁ : ℝ) :
    genTrotter1 f₁ f₂ H₁ H₂ t₂ t₁ ∈ unitary (E →L[ℂ] E) :=
  (unitary (E →L[ℂ] E)).mul_mem (neg_smul_I_real_mem_unitary_exp hH₂ _)
    (neg_smul_I_real_mem_unitary_exp hH₁ _)

/-- Second-order standard Trotter operator `stdTrotter2 f₁ f₂ H₁ H₂ t₂ t₁` is unitary when
`H₁, H₂` are self-adjoint. -/
theorem stdTrotter2_mem_unitary (f₁ f₂ : ℝ → ℝ) {H₁ H₂ : E →L[ℂ] E} (hH₁ : IsSelfAdjoint H₁)
    (hH₂ : IsSelfAdjoint H₂) (t₂ t₁ : ℝ) :
    stdTrotter2 f₁ f₂ H₁ H₂ t₂ t₁ ∈ unitary (E →L[ℂ] E) :=
  (unitary (E →L[ℂ] E)).mul_mem
    ((unitary (E →L[ℂ] E)).mul_mem (neg_smul_I_real_mem_unitary_exp hH₁ _)
      (neg_smul_I_real_mem_unitary_exp hH₂ _))
    (neg_smul_I_real_mem_unitary_exp hH₁ _)

/-- Second-order generalized Trotter operator `genTrotter2 f₁ f₂ H₁ H₂ t₂ t₁` is unitary when
`H₁, H₂` are self-adjoint. -/
theorem genTrotter2_mem_unitary (f₁ f₂ : ℝ → ℝ) {H₁ H₂ : E →L[ℂ] E} (hH₁ : IsSelfAdjoint H₁)
    (hH₂ : IsSelfAdjoint H₂) (t₂ t₁ : ℝ) :
    genTrotter2 f₁ f₂ H₁ H₂ t₂ t₁ ∈ unitary (E →L[ℂ] E) :=
  (unitary (E →L[ℂ] E)).mul_mem
    ((unitary (E →L[ℂ] E)).mul_mem (neg_smul_I_real_mem_unitary_exp hH₁ _)
      (neg_smul_I_real_mem_unitary_exp hH₂ _))
    (neg_smul_I_real_mem_unitary_exp hH₁ _)

/-- Exact propagator preserves vector 2-norms for self-adjoint `H₁, H₂` and continuous `f₁, f₂`. -/
theorem norm_exactPropagator_apply {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) {H₁ H₂ : E →L[ℂ] E} (hH₁ : IsSelfAdjoint H₁)
    (hH₂ : IsSelfAdjoint H₂) (t s : ℝ) (ψ : E) :
    ‖exactPropagator f₁ f₂ H₁ H₂ t s ψ‖ = ‖ψ‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary
    (exactPropagator_mem_unitary hf₁ hf₂ hH₁ hH₂ t s) ψ

/-- Exact propagator preserves `rescaledNorm` on `EuclideanSpace ℂ ι`. -/
theorem rescaledNorm_exactPropagator_apply {ι : Type*} [Fintype ι] {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    {H₁ H₂ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} (hH₁ : IsSelfAdjoint H₁)
    (hH₂ : IsSelfAdjoint H₂) (t s : ℝ) (ψ : EuclideanSpace ℂ ι) :
    rescaledNorm (exactPropagator f₁ f₂ H₁ H₂ t s ψ) = rescaledNorm ψ := by
  simp only [rescaledNorm_apply, norm_exactPropagator_apply hf₁ hf₂ hH₁ hH₂ t s ψ]

end Unitarity

/-! ### Global L-Step Discrete Propagators and Telescoping Error Bounds -/

section DiscretePropagator

/-- Global `L`-step discrete propagator obtained by left-composing a two-time step operator
`stepOp` over the `L` uniform subintervals `[(l*T)/L, ((l+1)*T)/L]` for `l = 0, ..., L - 1`. -/
noncomputable def discretePropagator {B : Type*} [Monoid B]
    (stepOp : ℝ → ℝ → B) (L : ℕ) (T : ℝ) : B :=
  (List.range L).foldl
    (fun acc l ↦ stepOp (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) * acc) 1

/-- Definition unfolding of `discretePropagator`. -/
theorem discretePropagator_def {B : Type*} [Monoid B]
    (stepOp : ℝ → ℝ → B) (L : ℕ) (T : ℝ) :
    discretePropagator stepOp L T =
      (List.range L).foldl
        (fun acc l ↦ stepOp (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) * acc)
        1 := by rfl

/-- Zero-step discrete propagator equals `1`. -/
@[simp]
theorem discretePropagator_zero {B : Type*} [Monoid B] (stepOp : ℝ → ℝ → B) (T : ℝ) :
    discretePropagator stepOp 0 T = 1 := by
  rfl

private noncomputable def discretePropagatorPrefix {B : Type*} [Monoid B]
    (stepOp : ℝ → ℝ → B) (L : ℕ) (T : ℝ) : ℕ → B
  | 0 => 1
  | k + 1 =>
      stepOp (((k + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((k : ℝ) * T / (L : ℝ)) *
        discretePropagatorPrefix stepOp L T k

private lemma discretePropagator_eq_prefix {B : Type*} [Monoid B]
    (stepOp : ℝ → ℝ → B) (L : ℕ) (T : ℝ) (k : ℕ) :
    (List.range k).foldl
        (fun acc l ↦ stepOp (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) * acc)
        1 = discretePropagatorPrefix stepOp L T k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      rfl

/-- Recursion relation for `discretePropagator` across a uniform grid with
denominator `L`: decomposing the `k + 1`-step composition into the top step multiplied on the
`k`-step prefix. -/
theorem discretePropagator_prefix_succ {B : Type*} [Monoid B]
    (stepOp : ℝ → ℝ → B) (L : ℕ) (T : ℝ) (k : ℕ) :
    (List.range (k + 1)).foldl
        (fun acc l ↦ stepOp (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) * acc)
        1 =
      stepOp (((k + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((k : ℝ) * T / (L : ℝ)) *
        (List.range k).foldl
          (fun acc l ↦
            stepOp (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) * acc)
          1 := by
  rw [discretePropagator_eq_prefix, discretePropagator_eq_prefix]
  rfl

private lemma discretePropagatorPrefix_exactPropagator {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (H₁ H₂ : B) (L : ℕ) (T : ℝ) (k : ℕ) :
    discretePropagatorPrefix (exactPropagator f₁ f₂ H₁ H₂) L T k =
      exactPropagator f₁ f₂ H₁ H₂ ((k : ℝ) * T / (L : ℝ)) 0 := by
  induction k with
  | zero => simp [discretePropagatorPrefix, exactPropagator_self hf₁ hf₂ H₁ H₂]
  | succ k ih =>
      rw [discretePropagatorPrefix, ih,
        exactPropagator_comp hf₁ hf₂ H₁ H₂ _ ((k : ℝ) * T / (L : ℝ)) 0]

/-- Composing the exact propagator `exactPropagator` over `L` uniform time steps on `[0, T]`
recovers `exactPropagator f₁ f₂ H₁ H₂ T 0` for all `L ≥ 1`. -/
theorem discretePropagator_exactPropagator {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (H₁ H₂ : B) {L : ℕ} (hL : L ≠ 0) (T : ℝ) :
    discretePropagator (exactPropagator f₁ f₂ H₁ H₂) L T =
      exactPropagator f₁ f₂ H₁ H₂ T 0 := by
  rw [discretePropagator_def, discretePropagator_eq_prefix,
    discretePropagatorPrefix_exactPropagator hf₁ hf₂ H₁ H₂ L T L]
  have hLreal : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  rw [mul_div_cancel_left₀ T hLreal]

private lemma discretePropagatorPrefix_mem_unitary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {stepOp : ℝ → ℝ → E →L[ℂ] E} {L : ℕ} {T : ℝ}
    (hstep : ∀ l < L,
      stepOp (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) ∈
        unitary (E →L[ℂ] E))
    (k : ℕ) (hk : k ≤ L) :
    discretePropagatorPrefix stepOp L T k ∈ unitary (E →L[ℂ] E) := by
  induction k with
  | zero => simp [discretePropagatorPrefix, (unitary (E →L[ℂ] E)).one_mem]
  | succ k ih =>
      exact (unitary (E →L[ℂ] E)).mul_mem (hstep k hk) (ih (Nat.le_of_succ_le hk))

/-- Global `L`-step discrete propagator belongs to `unitary (E →L[ℂ] E)` whenever every step
operator belongs to `unitary (E →L[ℂ] E)`. -/
theorem discretePropagator_mem_unitary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {stepOp : ℝ → ℝ → E →L[ℂ] E} {L : ℕ} {T : ℝ}
    (hstep : ∀ l < L,
      stepOp (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) ∈
        unitary (E →L[ℂ] E)) :
    discretePropagator stepOp L T ∈ unitary (E →L[ℂ] E) := by
  rw [discretePropagator_def, discretePropagator_eq_prefix]
  exact discretePropagatorPrefix_mem_unitary hstep L le_rfl

private lemma norm_discretePropagatorPrefix_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {stepOp₁ stepOp₂ : ℝ → ℝ → E →L[ℂ] E}
    {L : ℕ} {T : ℝ}
    (hU₁ : ∀ l < L,
      stepOp₁ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) ∈
        unitary (E →L[ℂ] E))
    (hU₂ : ∀ l < L,
      stepOp₂ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) ∈
        unitary (E →L[ℂ] E))
    (k : ℕ) (hk : k ≤ L) :
    ‖discretePropagatorPrefix stepOp₁ L T k - discretePropagatorPrefix stepOp₂ L T k‖ ≤
      ∑ l ∈ Finset.range k,
        ‖stepOp₁ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) -
          stepOp₂ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ))‖ := by
  induction k with
  | zero => simp [discretePropagatorPrefix]
  | succ k ih =>
      set A₁ := stepOp₁ (((k + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((k : ℝ) * T / (L : ℝ))
      set A₂ := stepOp₂ (((k + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((k : ℝ) * T / (L : ℝ))
      set P₁ := discretePropagatorPrefix stepOp₁ L T k
      set P₂ := discretePropagatorPrefix stepOp₂ L T k
      have hsplit : A₁ * P₁ - A₂ * P₂ = A₁ * (P₁ - P₂) + (A₁ - A₂) * P₂ := by
        noncomm_ring
      have ht₁ : ‖A₁ * (P₁ - P₂)‖ ≤ ‖P₁ - P₂‖ := by
        rw [CStarRing.norm_mem_unitary_mul (P₁ - P₂) (hU₁ k hk)]
      have ht₂ : ‖(A₁ - A₂) * P₂‖ ≤ ‖A₁ - A₂‖ := by
        rw [CStarRing.norm_mul_mem_unitary (A₁ - A₂)
          (discretePropagatorPrefix_mem_unitary hU₂ k (Nat.le_of_succ_le hk))]
      have ih' := ih (Nat.le_of_succ_le hk)
      rw [Finset.sum_range_succ, add_comm _ ‖A₁ - A₂‖]
      calc ‖discretePropagatorPrefix stepOp₁ L T (k + 1) -
              discretePropagatorPrefix stepOp₂ L T (k + 1)‖
          = ‖A₁ * (P₁ - P₂) + (A₁ - A₂) * P₂‖ := by
              rw [discretePropagatorPrefix, discretePropagatorPrefix, hsplit]
        _ ≤ ‖A₁ * (P₁ - P₂)‖ + ‖(A₁ - A₂) * P₂‖ := norm_add_le _ _
        _ ≤ ‖P₁ - P₂‖ + ‖A₁ - A₂‖ := add_le_add ht₁ ht₂
        _ = ‖A₁ - A₂‖ + ‖P₁ - P₂‖ := add_comm _ _
        _ ≤ ‖A₁ - A₂‖ + ∑ l ∈ Finset.range k, _ := by gcongr

/-- Telescoping operator-norm error bound between two `L`-step unitary discrete propagators
on a complex Hilbert space `E`. -/
theorem norm_discretePropagator_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {stepOp₁ stepOp₂ : ℝ → ℝ → E →L[ℂ] E}
    {L : ℕ} {T : ℝ}
    (hU₁ : ∀ l < L,
      stepOp₁ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) ∈
        unitary (E →L[ℂ] E))
    (hU₂ : ∀ l < L,
      stepOp₂ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) ∈
        unitary (E →L[ℂ] E)) :
    ‖discretePropagator stepOp₁ L T - discretePropagator stepOp₂ L T‖ ≤
      ∑ l ∈ Finset.range L,
        ‖stepOp₁ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) -
          stepOp₂ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ))‖ := by
  rw [discretePropagator_def, discretePropagator_def,
    discretePropagator_eq_prefix, discretePropagator_eq_prefix]
  exact norm_discretePropagatorPrefix_sub_le hU₁ hU₂ L le_rfl

/-- Uniform per-step operator-norm error bound yields a linear `L * η` global error bound for
unitary discrete propagators. -/
theorem norm_discretePropagator_sub_le_of_forall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {stepOp₁ stepOp₂ : ℝ → ℝ → E →L[ℂ] E}
    {L : ℕ} {T η : ℝ}
    (hU₁ : ∀ l < L,
      stepOp₁ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) ∈
        unitary (E →L[ℂ] E))
    (hU₂ : ∀ l < L,
      stepOp₂ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) ∈
        unitary (E →L[ℂ] E))
    (hstep : ∀ l < L,
      ‖stepOp₁ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) -
        stepOp₂ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ))‖ ≤ η) :
    ‖discretePropagator stepOp₁ L T - discretePropagator stepOp₂ L T‖ ≤ (L : ℝ) * η := by
  calc ‖discretePropagator stepOp₁ L T - discretePropagator stepOp₂ L T‖
      ≤ ∑ l ∈ Finset.range L,
          ‖stepOp₁ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) -
            stepOp₂ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ))‖ :=
        norm_discretePropagator_sub_le hU₁ hU₂
    _ ≤ ∑ _l ∈ Finset.range L, η := Finset.sum_le_sum fun l hl ↦
        hstep l (Finset.mem_range.mp hl)
    _ = (L : ℝ) * η := by simp

private lemma norm_discretePropagatorPrefix_apply_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {stepOp₁ stepOp₂ : ℝ → ℝ → E →L[ℂ] E}
    {L : ℕ} {T : ℝ}
    (hU₁ : ∀ l < L,
      stepOp₁ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) ∈
        unitary (E →L[ℂ] E))
    (ψ₀ : E) (k : ℕ) (hk : k ≤ L) :
    ‖discretePropagatorPrefix stepOp₁ L T k ψ₀ - discretePropagatorPrefix stepOp₂ L T k ψ₀‖ ≤
      ∑ l ∈ Finset.range k,
        ‖(stepOp₁ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) -
          stepOp₂ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)))
          (discretePropagatorPrefix stepOp₂ L T l ψ₀)‖ := by
  induction k with
  | zero => simp [discretePropagatorPrefix]
  | succ k ih =>
      set A₁ := stepOp₁ (((k + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((k : ℝ) * T / (L : ℝ))
      set A₂ := stepOp₂ (((k + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((k : ℝ) * T / (L : ℝ))
      set P₁ := discretePropagatorPrefix stepOp₁ L T k
      set P₂ := discretePropagatorPrefix stepOp₂ L T k
      have hsplit : (A₁ * P₁) ψ₀ - (A₂ * P₂) ψ₀ =
          A₁ (P₁ ψ₀ - P₂ ψ₀) + (A₁ - A₂) (P₂ ψ₀) := by
        simp only [mul_apply_eq_comp, sub_apply, map_sub]
        abel
      have ht₁ : ‖A₁ (P₁ ψ₀ - P₂ ψ₀)‖ = ‖P₁ ψ₀ - P₂ ψ₀‖ :=
        ContinuousLinearMap.norm_map_of_mem_unitary (hU₁ k hk) (P₁ ψ₀ - P₂ ψ₀)
      have ih' := ih (Nat.le_of_succ_le hk)
      rw [Finset.sum_range_succ, add_comm _ ‖(A₁ - A₂) (P₂ ψ₀)‖]
      calc ‖discretePropagatorPrefix stepOp₁ L T (k + 1) ψ₀ -
              discretePropagatorPrefix stepOp₂ L T (k + 1) ψ₀‖
          = ‖A₁ (P₁ ψ₀ - P₂ ψ₀) + (A₁ - A₂) (P₂ ψ₀)‖ := by
              rw [discretePropagatorPrefix, discretePropagatorPrefix, hsplit]
        _ ≤ ‖A₁ (P₁ ψ₀ - P₂ ψ₀)‖ + ‖(A₁ - A₂) (P₂ ψ₀)‖ := norm_add_le _ _
        _ = ‖(A₁ - A₂) (P₂ ψ₀)‖ + ‖P₁ ψ₀ - P₂ ψ₀‖ := by rw [ht₁, add_comm]
        _ ≤ ‖(A₁ - A₂) (P₂ ψ₀)‖ + ∑ l ∈ Finset.range k, _ := by gcongr

/-- Telescoping vector-norm error bound between two `L`-step unitary discrete propagators applied
to an initial state `ψ₀ : E`, evaluating local step errors along the second propagator's trajectory
`discretePropagatorPrefix stepOp₂ L T l ψ₀`. -/
theorem norm_discretePropagator_apply_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {stepOp₁ stepOp₂ : ℝ → ℝ → E →L[ℂ] E}
    {L : ℕ} {T : ℝ}
    (hU₁ : ∀ l < L,
      stepOp₁ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) ∈
        unitary (E →L[ℂ] E))
    (ψ₀ : E) :
    ‖discretePropagator stepOp₁ L T ψ₀ - discretePropagator stepOp₂ L T ψ₀‖ ≤
      ∑ l ∈ Finset.range L,
        ‖(stepOp₁ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)) -
          stepOp₂ (((l + 1 : ℕ) : ℝ) * T / (L : ℝ)) ((l : ℝ) * T / (L : ℝ)))
          ((List.range l).foldl
            (fun acc j ↦ stepOp₂ (((j + 1 : ℕ) : ℝ) * T / (L : ℝ))
              ((j : ℝ) * T / (L : ℝ)) * acc) 1 ψ₀)‖ := by
  rw [discretePropagator_def, discretePropagator_def,
    discretePropagator_eq_prefix, discretePropagator_eq_prefix]
  refine (norm_discretePropagatorPrefix_apply_sub_le hU₁ ψ₀ L le_rfl).trans_eq
    (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [discretePropagator_eq_prefix]

end DiscretePropagator

/-! ### Time-Shift Invariance and Constant-Control Propagator -/

section TimeShift

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- Time-shift invariance of `stdTrotter1`. -/
theorem stdTrotter1_shift (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (a h : ℝ) :
    stdTrotter1 (fun τ ↦ f₁ (a + τ)) (fun τ ↦ f₂ (a + τ)) H₁ H₂ h 0 =
      stdTrotter1 f₁ f₂ H₁ H₂ (a + h) a := by
  simp only [stdTrotter1_def, sub_zero, add_sub_cancel_left]

/-- Time-shift invariance of `genTrotter1`. -/
theorem genTrotter1_shift (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (a h : ℝ) :
    genTrotter1 (fun τ ↦ f₁ (a + τ)) (fun τ ↦ f₂ (a + τ)) H₁ H₂ h 0 =
      genTrotter1 f₁ f₂ H₁ H₂ (a + h) a := by
  simp only [genTrotter1_def, intervalIntegral.integral_comp_add_left, add_zero]

/-- Time-shift invariance of `stdTrotter2`. -/
theorem stdTrotter2_shift (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (a h : ℝ) :
    stdTrotter2 (fun τ ↦ f₁ (a + τ)) (fun τ ↦ f₂ (a + τ)) H₁ H₂ h 0 =
      stdTrotter2 f₁ f₂ H₁ H₂ (a + h) a := by
  have hmid : a + (0 + h) / 2 = (a + (a + h)) / 2 := by ring
  simp only [stdTrotter2_def, sub_zero, add_sub_cancel_left, hmid]

/-- Time-shift invariance of `genTrotter2`. -/
theorem genTrotter2_shift (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (a h : ℝ) :
    genTrotter2 (fun τ ↦ f₁ (a + τ)) (fun τ ↦ f₂ (a + τ)) H₁ H₂ h 0 =
      genTrotter2 f₁ f₂ H₁ H₂ (a + h) a := by
  have hmid : a + (0 + h) / 2 = (a + (a + h)) / 2 := by ring
  simp only [genTrotter2_def, intervalIntegral.integral_comp_add_left, add_zero, hmid]

variable [CompleteSpace B]

/-- Exact propagator for constant controls `f₁ ≡ c₁`, `f₂ ≡ c₂` equals the matrix exponential
`exp (-I * h • (c₁ • H₁ + c₂ • H₂))`. -/
theorem exactPropagator_const (c₁ c₂ : ℝ) (H₁ H₂ : B) (t s : ℝ) :
    exactPropagator (fun _ ↦ c₁) (fun _ ↦ c₂) H₁ H₂ t s =
      NormedSpace.exp (-(Complex.I * ((t - s : ℝ) : ℂ)) •
        ((c₁ : ℂ) • H₁ + (c₂ : ℂ) • H₂)) := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  have hgen : controlGenerator (fun _ ↦ c₁) (fun _ ↦ c₂) H₁ H₂ =
      fun _ ↦ -(Complex.I * (c₁ : ℂ)) • H₁ - (Complex.I * (c₂ : ℂ)) • H₂ := rfl
  rw [exactPropagator_def, hgen, TauCeti.linearPropagator_const]
  congr 1
  rw [← Complex.coe_smul (t - s), smul_sub, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
    sub_eq_add_neg, ← neg_smul]
  congr 1 <;> (congr 1; ring)

/-- Time-shift invariance of `exactPropagator`: shifting `f₁, f₂` by `a` transforms
`exactPropagator f₁ f₂ H₁ H₂ (a + h) a` into
`exactPropagator (f₁ ∘ (a + ·)) (f₂ ∘ (a + ·)) H₁ H₂ h 0`. -/
theorem exactPropagator_shift {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (H₁ H₂ : B) (a : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    exactPropagator (fun τ ↦ f₁ (a + τ)) (fun τ ↦ f₂ (a + τ)) H₁ H₂ h 0 =
      exactPropagator f₁ f₂ H₁ H₂ (a + h) a := by
  have hf₁' : Continuous fun τ ↦ f₁ (a + τ) := hf₁.comp (continuous_const.add continuous_id)
  have hf₂' : Continuous fun τ ↦ f₂ (a + τ) := hf₂.comp (continuous_const.add continuous_id)
  let U_tilde : ℝ → B := fun τ ↦ exactPropagator f₁ f₂ H₁ H₂ (a + τ) a
  have hU₀ : U_tilde 0 = 1 := by
    simp [U_tilde, exactPropagator_self hf₁ hf₂ H₁ H₂]
  have hderiv : ∀ τ ∈ Set.Icc (0 : ℝ) h,
      HasDerivAt U_tilde
        (controlGenerator (fun s ↦ f₁ (a + s)) (fun s ↦ f₂ (a + s)) H₁ H₂ τ * U_tilde τ + 0) τ :=
    fun τ _ ↦ by
      have hadd : HasDerivAt (fun s : ℝ ↦ a + s) 1 τ := by
        simpa using (hasDerivAt_id τ).const_add a
      have hd := (hasDerivAt_exactPropagator_left hf₁ hf₂ H₁ H₂ (a + τ) a).scomp τ hadd
      simpa [U_tilde, Function.comp_def, controlGenerator_apply] using hd
  have hsub := exactPropagator_sub_of_hasDerivAt hf₁' hf₂' H₁ H₂ hh hU₀ continuousOn_const hderiv
  simp only [mul_zero, intervalIntegral.integral_zero] at hsub
  exact (sub_eq_zero.mp hsub).symm

end TimeShift

end Papers.arxiv_2012_13105
