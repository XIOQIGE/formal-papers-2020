

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Delabays, Melvyn Tyloo, "Network
   Inference using Sinusoidal Probing", arXiv:2002.00490v2, https://arxiv.org/abs/2002.00490, DOI:
   https://doi.org/10.1016/j.ifacol.2021.06.131. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2002_00490.CoupledNetwork
public import Papers.arxiv_2002_00490.LaplacianSpectrum

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.Inhomogeneous

/-!
# Forced Linearized Diffusive Dynamics, Sinusoidal Probing, and Perturbation Bridge

Formalization of the forced linearized diffusive dynamics, sinusoidal probing response, exact
eigenmode recombination, long-time low-frequency asymptotic trajectory with quantitative error
bounds, and the nonlinear-to-linear perturbation bound around an equilibrium from Sections 2, 3,
and 6 of Delabays and Tyloo, *Network Inference using Sinusoidal Probing* (`arXiv:2002.00490v2`).

## Main declarations

* `Papers.arxiv_2002_00490.IsLinearDiffusiveSol`,
  `Papers.arxiv_2002_00490.isLinearDiffusiveSol_add_const`,
  `Papers.arxiv_2002_00490.linearModeCoeff`, `Papers.arxiv_2002_00490.linearModeCoeffZero`,
  `Papers.arxiv_2002_00490.linearForcedSol`,
  `Papers.arxiv_2002_00490.existsUnique_isLinearDiffusiveSol`,
  `Papers.arxiv_2002_00490.hasDerivAt_linearModeCoeff`,
  `Papers.arxiv_2002_00490.linearForcedSol_zero`,
  `Papers.arxiv_2002_00490.isLinearDiffusiveSol_linearForcedSol`,
  `Papers.arxiv_2002_00490.eq_linearForcedSol_of_isLinearDiffusiveSol`,
  `Papers.arxiv_2002_00490.linearForcedSol_add_const`,
  `Papers.arxiv_2002_00490.norm_linearForcedSol_sub_zero_initial_le`,
  `Papers.arxiv_2002_00490.abs_linearForcedSol_sub_zero_initial_le`: forced linearized diffusive
  ODE, spectral mode-coefficient representation, global well-posedness, constant-shift
  equivariance, and exponential decay of non-consensus initial transients.
* `Papers.arxiv_2002_00490.sinusoidalProbing`,
  `Papers.arxiv_2002_00490.continuous_sinusoidalProbing`,
  `Papers.arxiv_2002_00490.probingModeKernel`, `Papers.arxiv_2002_00490.probingModeKernel_zero`,
  `Papers.arxiv_2002_00490.exp_mul_integral_exp_mul_sin`,
  `Papers.arxiv_2002_00490.probingResponse`, `Papers.arxiv_2002_00490.probingResponse_zero`,
  `Papers.arxiv_2002_00490.probingResponse_symm`,
  `Papers.arxiv_2002_00490.probingResponse_eq_linearForcedSol`,
  `Papers.arxiv_2002_00490.isLinearDiffusiveSol_probingResponse`,
  `Papers.arxiv_2002_00490.eq_probingResponse_of_isLinearDiffusiveSol`: single-node sinusoidal
  probing input, closed-form mode kernel, exact spectral recombination, reciprocity symmetry, and
  ODE uniqueness characterization.
* `Papers.arxiv_2002_00490.asymptoticProbingResponse`,
  `Papers.arxiv_2002_00490.asymptoticProbingResponse_symm`,
  `Papers.arxiv_2002_00490.probingResponse_eq_consensus_add_nonzero`,
  `Papers.arxiv_2002_00490.probingModeKernel_sub_inv`,
  `Papers.arxiv_2002_00490.abs_probingModeKernel_sub_inv_le`,
  `Papers.arxiv_2002_00490.abs_probingResponse_sub_asymptoticProbingResponse_le`,
  `Papers.arxiv_2002_00490.abs_probingResponse_sub_asymptoticProbingResponse_le_pow`,
  `Papers.arxiv_2002_00490.abs_probingResponse_sub_asymptoticProbingResponse_self_le`: zero-mode
  separation, asymptotic Moore–Penrose trajectory, quantitative finite-time / low-frequency error
  bounds, and the sharpened diagonal bound.
* `Papers.arxiv_2002_00490.linearizationResidual`,
  `Papers.arxiv_2002_00490.linearizationResidual_isLittleO`,
  `Papers.arxiv_2002_00490.hasDerivAt_sub_equilibrium_of_isDiffusiveSol`,
  `Papers.arxiv_2002_00490.norm_sub_equilibrium_sub_linear_le_of_residual_le`: Taylor linearization
  remainder, little-`o` vanishing at an equilibrium, perturbed trajectory ODE, and non-expansive
  `ℓ²` error bound under odd symmetric stable coupling.

## Source correspondence

* `ntw_inf.tex` (`arXiv:2002.00490v2`):
  * Section 2 (`Preliminaries`, lines 84–106): linearized system Eq. (2) and modal integral
    solution Eq. (4).
  * Section 3 (`Probing`, lines 125–169): sinusoidal probing signal Eq. (5), exact recombined
    response Eq. (6), asymptotic trajectory Eq. (7), and equilibrium perturbation Eq. (8).
  * Section 6 (`Network inference`, lines 226–248): symmetry of `x_j^i(t)` and constant-shift
    parallelism of trajectories under initial-condition perturbations.
-/

public section

open Filter
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2002_00490

/-! ### 1. Forced Linearized Diffusive Dynamics and Modal Decomposition -/

section LinearDiffusiveDynamics

variable {V : Type*}

/-- A trajectory `x : ℝ → V → ℝ` solves the forced linear diffusive ODE `x' = -L x + ξ` when
`HasDerivAt x (-L *ᵥ x t + ξ t) t` holds for all `t : ℝ`. -/
@[expose] def IsLinearDiffusiveSol [Fintype V] (L : Matrix V V ℝ) (ξ : ℝ → V → ℝ)
    (x : ℝ → V → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (-L *ᵥ x t + ξ t) t

theorem isLinearDiffusiveSol_def [Fintype V] (L : Matrix V V ℝ) (ξ : ℝ → V → ℝ)
    (x : ℝ → V → ℝ) :
    IsLinearDiffusiveSol L ξ x ↔ ∀ t : ℝ, HasDerivAt x (-L *ᵥ x t + ξ t) t := Iff.rfl

@[simp, grind =]
theorem isLinearDiffusiveSol_iff [Fintype V] (L : Matrix V V ℝ) (ξ : ℝ → V → ℝ)
    (x : ℝ → V → ℝ) :
    IsLinearDiffusiveSol L ξ x ↔ ∀ t : ℝ, HasDerivAt x (-L *ᵥ x t + ξ t) t := Iff.rfl

/-- Shifting a forced linear diffusive solution by a uniform constant vector `c` in `ker L`
yields another solution to the same forced system. -/
theorem isLinearDiffusiveSol_add_const [Fintype V] {L : Matrix V V ℝ} {ξ : ℝ → V → ℝ}
    {x : ℝ → V → ℝ} (c : ℝ) (hLc : L *ᵥ (fun _ ↦ c) = 0) (hx : IsLinearDiffusiveSol L ξ x) :
    IsLinearDiffusiveSol L ξ (fun t i ↦ x t i + c) := by
  intro t
  have hsum : HasDerivAt (fun s i ↦ x s i + c) (-L *ᵥ x t + ξ t + 0) t :=
    (hx t).add (hasDerivAt_const t (fun _ : V ↦ c))
  refine hsum.congr_deriv ?_
  have hmul : -L *ᵥ (fun i ↦ x t i + c) = -L *ᵥ x t := by
    change -L *ᵥ (x t + fun _ ↦ c) = -L *ᵥ x t
    rw [Matrix.neg_mulVec, Matrix.mulVec_add, hLc, add_zero, Matrix.neg_mulVec]
  rw [hmul, add_zero]

/-- Modal coordinate `c_k(t) = exp (-λ_k t) (⟨u_k, x₀⟩ + ∫₀ᵗ exp (λ_k s) ⟨u_k, ξ(s)⟩ ds)` in
the orthonormal eigenbasis of a real Hermitian matrix `L`. -/
noncomputable def linearModeCoeff [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (ξ : ℝ → V → ℝ) (x₀ : V → ℝ) (k : V) (t : ℝ) : ℝ :=
  Real.exp (-hL.eigenvalues k * t) *
    ((∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * x₀ m) +
      ∫ s in (0 : ℝ)..t, Real.exp (hL.eigenvalues k * s) *
        ∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * ξ s m)

theorem linearModeCoeff_def [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (ξ : ℝ → V → ℝ) (x₀ : V → ℝ) (k : V) (t : ℝ) :
    linearModeCoeff hL ξ x₀ k t =
      Real.exp (-hL.eigenvalues k * t) *
        ((∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * x₀ m) +
          ∫ s in (0 : ℝ)..t, Real.exp (hL.eigenvalues k * s) *
            ∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * ξ s m) := by rfl

theorem linearModeCoeff_apply [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (ξ : ℝ → V → ℝ) (x₀ : V → ℝ) (k : V) (t : ℝ) :
    linearModeCoeff hL ξ x₀ k t =
      Real.exp (-hL.eigenvalues k * t) *
        ((∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * x₀ m) +
          ∫ s in (0 : ℝ)..t, Real.exp (hL.eigenvalues k * s) *
            ∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * ξ s m) := by rfl

/-- Zero-initial-condition modal coordinate `c_k(t)` matching `x₀ = 0`. -/
noncomputable def linearModeCoeffZero [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (ξ : ℝ → V → ℝ) (k : V) (t : ℝ) : ℝ :=
  linearModeCoeff hL ξ 0 k t

theorem linearModeCoeffZero_def [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (ξ : ℝ → V → ℝ) (k : V) (t : ℝ) :
    linearModeCoeffZero hL ξ k t = linearModeCoeff hL ξ 0 k t := by rfl

theorem linearModeCoeffZero_apply [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (ξ : ℝ → V → ℝ) (k : V) (t : ℝ) :
    linearModeCoeffZero hL ξ k t =
      Real.exp (-hL.eigenvalues k * t) *
        ∫ s in (0 : ℝ)..t, Real.exp (hL.eigenvalues k * s) *
          ∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * ξ s m := by
  simp [linearModeCoeffZero_def, linearModeCoeff_def]

/-- Explicit eigenmode-recombined solution `t ↦ ∑ k, c_k(t) u_k` of `x' = -L x + ξ` with initial
value `x₀`. -/
noncomputable def linearForcedSol [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (ξ : ℝ → V → ℝ) (x₀ : V → ℝ) (t : ℝ) (j : V) : ℝ :=
  ∑ k : V, linearModeCoeff hL ξ x₀ k t * (hL.eigenvectorUnitary : Matrix V V ℝ) j k

theorem linearForcedSol_def [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (ξ : ℝ → V → ℝ) (x₀ : V → ℝ) :
    linearForcedSol hL ξ x₀ = fun t j ↦
      ∑ k : V, linearModeCoeff hL ξ x₀ k t * (hL.eigenvectorUnitary : Matrix V V ℝ) j k := by rfl

theorem linearForcedSol_apply [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (ξ : ℝ → V → ℝ) (x₀ : V → ℝ) (t : ℝ) (j : V) :
    linearForcedSol hL ξ x₀ t j =
      ∑ k : V, linearModeCoeff hL ξ x₀ k t * (hL.eigenvectorUnitary : Matrix V V ℝ) j k := by rfl

/-- Global existence and uniqueness for the forced linear diffusive ODE `x' = -L x + ξ` with
continuous forcing `ξ` and prescribed initial value `x₀` at `t = 0`. -/
theorem existsUnique_isLinearDiffusiveSol [Fintype V] (L : Matrix V V ℝ) {ξ : ℝ → V → ℝ}
    (hξ : Continuous ξ) (x₀ : V → ℝ) :
    ∃! x : ℝ → V → ℝ, x 0 = x₀ ∧ IsLinearDiffusiveSol L ξ x := by
  let B : (V → ℝ) →L[ℝ] (V → ℝ) := -(L.mulVecLin.toContinuousLinearMap)
  simpa only [B, neg_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, ← Matrix.neg_mulVec, isLinearDiffusiveSol_iff] using
    ContinuousLinearMap.existsUnique_hasDerivAt_add B hξ x₀ 0

/-- Derivative of each modal coordinate `linearModeCoeff hL ξ x₀ k` when `ξ` is continuous. -/
theorem hasDerivAt_linearModeCoeff [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) {ξ : ℝ → V → ℝ} (hξ : Continuous ξ) (x₀ : V → ℝ) (k : V) (t : ℝ) :
    HasDerivAt (fun s ↦ linearModeCoeff hL ξ x₀ k s)
      (-hL.eigenvalues k * linearModeCoeff hL ξ x₀ k t +
        ∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * ξ t m) t := by
  let g : ℝ → ℝ := fun s ↦
    Real.exp (hL.eigenvalues k * s) *
      ∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * ξ s m
  have hg_cont : Continuous g := by fun_prop
  have hint : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, g r) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hfac : HasDerivAt (fun s ↦ Real.exp (-hL.eigenvalues k * s))
      (-hL.eigenvalues k * Real.exp (-hL.eigenvalues k * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-hL.eigenvalues k)).exp
  have hsum := (hasDerivAt_const t
    (∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * x₀ m)).fun_add hint
  have hprod := hfac.mul hsum
  simp only [zero_add] at hprod
  refine hprod.congr_deriv ?_
  have hexp : Real.exp (-hL.eigenvalues k * t) * Real.exp (hL.eigenvalues k * t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  simp only [linearModeCoeff_apply, g]
  rw [← mul_assoc (Real.exp (-hL.eigenvalues k * t)), hexp, one_mul]
  ring

private lemma sum_eigenvectorUnitary_mul_sum [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (y : V → ℝ) (j : V) :
    ∑ k : V, (∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * y m) *
      (hL.eigenvectorUnitary : Matrix V V ℝ) j k = y j := by
  let U : Matrix V V ℝ := hL.eigenvectorUnitary
  have hmul : U * star U = 1 := Unitary.coe_mul_star_self hL.eigenvectorUnitary
  calc ∑ k : V, (∑ m : V, U m k * y m) * U j k
      = ∑ k : V, ∑ m : V, (U j k * (star U) k m) * y m := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ ↦ by simp only [Matrix.star_apply, star_trivial]; ring
    _ = ∑ m : V, (∑ k : V, U j k * (star U) k m) * y m := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [Finset.sum_mul]
    _ = ∑ m : V, (1 : Matrix V V ℝ) j m * y m :=
        Finset.sum_congr rfl fun m _ ↦ by rw [← Matrix.mul_apply, hmul]
    _ = y j := by simp [Matrix.one_apply]

private lemma sum_eigenvectorUnitary_mulVec_sq [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (c : V → ℝ) :
    ∑ j : V, (∑ k : V, c k * (hL.eigenvectorUnitary : Matrix V V ℝ) j k) ^ 2 =
      ∑ k : V, c k ^ 2 := by
  let U : Matrix V V ℝ := hL.eigenvectorUnitary
  have hsu : star U * U = 1 := Unitary.coe_star_mul_self hL.eigenvectorUnitary
  have hUs : Uᵀ = star U := by ext a b; simp [Matrix.star_apply]
  have hdot : (U *ᵥ c) ⬝ᵥ (U *ᵥ c) = c ⬝ᵥ c := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUs, Matrix.mulVec_mulVec, hsu,
      Matrix.one_mulVec]
  simpa only [Matrix.mulVec, dotProduct, sq, mul_comm] using hdot

private lemma sum_eigenvectorUnitary_transpose_mulVec_sq [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.IsHermitian) (y : V → ℝ) :
    ∑ k : V, (∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * y m) ^ 2 =
      ∑ m : V, y m ^ 2 := by
  let U : Matrix V V ℝ := hL.eigenvectorUnitary
  have hus : U * star U = 1 := Unitary.coe_mul_star_self hL.eigenvectorUnitary
  have hUs : (star U)ᵀ = U := by ext a b; simp [Matrix.star_apply]
  have hdot : (star U *ᵥ y) ⬝ᵥ (star U *ᵥ y) = y ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUs, Matrix.mulVec_mulVec, hus,
      Matrix.one_mulVec]
  simpa only [Matrix.mulVec, dotProduct, Matrix.star_apply, star_trivial, sq] using hdot

@[simp]
theorem linearForcedSol_zero [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (ξ : ℝ → V → ℝ) (x₀ : V → ℝ) :
    linearForcedSol hL ξ x₀ 0 = x₀ := by
  ext j
  simp only [linearForcedSol_apply, linearModeCoeff_apply, mul_zero, Real.exp_zero,
    intervalIntegral.integral_same, add_zero, one_mul]
  exact sum_eigenvectorUnitary_mul_sum hL x₀ j

/-- `linearForcedSol` solves the forced linear diffusive ODE whenever `ξ` is continuous. -/
theorem isLinearDiffusiveSol_linearForcedSol [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) {ξ : ℝ → V → ℝ} (hξ : Continuous ξ) (x₀ : V → ℝ) :
    IsLinearDiffusiveSol L ξ (linearForcedSol hL ξ x₀) := by
  intro t
  rw [hasDerivAt_pi]
  intro j
  have hsum : HasDerivAt (fun s ↦ linearForcedSol hL ξ x₀ s j)
      (∑ k : V, (-hL.eigenvalues k * linearModeCoeff hL ξ x₀ k t +
        ∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * ξ t m) *
          (hL.eigenvectorUnitary : Matrix V V ℝ) j k) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_linearModeCoeff hL hξ x₀ k t).mul_const _
  refine hsum.congr_deriv ?_
  have hcoord : (L *ᵥ linearForcedSol hL ξ x₀ t) j =
      ∑ k : V, (linearModeCoeff hL ξ x₀ k t * hL.eigenvalues k) *
        (hL.eigenvectorUnitary : Matrix V V ℝ) j k := by
    have hvec : linearForcedSol hL ξ x₀ t =
        ∑ k : V, linearModeCoeff hL ξ x₀ k t • ⇑(hL.eigenvectorBasis k) := by
      ext i
      simp only [linearForcedSol_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.IsHermitian.eigenvectorUnitary_apply]
    rw [hvec, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, hL.mulVec_eigenvectorBasis, smul_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.IsHermitian.eigenvectorUnitary_apply]
  have hξ_id := sum_eigenvectorUnitary_mul_sum hL (ξ t) j
  simp only [Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, hcoord]
  rw [← hξ_id]
  simp only [add_mul, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
  congr 2
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Any solution of `x' = -L x + ξ` with continuous `ξ` and `x 0 = x₀` equals
`linearForcedSol hL ξ x₀`. -/
theorem eq_linearForcedSol_of_isLinearDiffusiveSol [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.IsHermitian) {ξ : ℝ → V → ℝ} (hξ : Continuous ξ)
    {x₀ : V → ℝ} {x : ℝ → V → ℝ} (hx : IsLinearDiffusiveSol L ξ x) (hx₀ : x 0 = x₀) :
    x = linearForcedSol hL ξ x₀ :=
  (existsUnique_isLinearDiffusiveSol L hξ x₀).unique ⟨hx₀, hx⟩
    ⟨linearForcedSol_zero hL ξ x₀, isLinearDiffusiveSol_linearForcedSol hL hξ x₀⟩

/-- Adding a constant `c` in `ker L` to the initial condition `x₀` shifts `linearForcedSol` by
`c` at every time `t`. -/
theorem linearForcedSol_add_const [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (ξ : ℝ → V → ℝ) (x₀ : V → ℝ) (c : ℝ)
    (hLc : L *ᵥ (fun _ ↦ c) = 0) (t : ℝ) (j : V) :
    linearForcedSol hL ξ (fun i ↦ x₀ i + c) t j = linearForcedSol hL ξ x₀ t j + c := by
  have heig_const : ∀ k : V,
      hL.eigenvalues k * (∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * c) = 0 := by
    intro k
    let uk : V → ℝ := ⇑(hL.eigenvectorBasis k)
    calc hL.eigenvalues k * (∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * c)
        = (hL.eigenvalues k • uk) ⬝ᵥ (fun _ ↦ c) := by
          simp [dotProduct, uk, Finset.mul_sum, mul_assoc]
      _ = (L *ᵥ uk) ⬝ᵥ (fun _ ↦ c) := by rw [hL.mulVec_eigenvectorBasis k]
      _ = (L *ᵥ fun _ ↦ c) ⬝ᵥ uk := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hL.isSymm]
      _ = 0 := by rw [hLc, zero_dotProduct]
  have hmode : ∀ k : V,
      linearModeCoeff hL ξ (fun i ↦ x₀ i + c) k t =
        linearModeCoeff hL ξ x₀ k t +
          ∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * c := fun k ↦ by
    have hsplit :
        (∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * (x₀ m + c)) =
          (∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * x₀ m) +
            ∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * c := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hexp_c :
        Real.exp (-hL.eigenvalues k * t) *
            ∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * c =
          ∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * c := by
      rcases mul_eq_zero.mp (heig_const k) with h0 | hsum0
      · simp [h0]
      · simp only [hsum0, mul_zero]
    simp only [linearModeCoeff_apply, hsplit]
    rw [add_assoc, add_comm (∑ m, _ * c), ← add_assoc, mul_add, hexp_c]
  simp only [linearForcedSol_apply, hmode, add_mul, Finset.sum_add_distrib]
  rw [sum_eigenvectorUnitary_mul_sum hL (fun _ ↦ c) j]

/-- Exponential `ℓ²` decay of the non-consensus discrepancy between `linearForcedSol` started at
`x₀` and started at `0` on a connected resistor network. -/
theorem norm_linearForcedSol_sub_zero_initial_le [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected)
    (hcard : 2 ≤ Fintype.card V) (ξ : ℝ → V → ℝ) (x₀ : V → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖WithLp.toLp 2 (fun j ↦
      linearForcedSol N.isHermitian_laplacianMatrix ξ x₀ t j -
        linearForcedSol N.isHermitian_laplacianMatrix ξ 0 t j -
        (∑ i : V, x₀ i) / Fintype.card V)‖ ≤
      Real.exp (-spectralGap N hcard * t) *
        ‖WithLp.toLp 2 (fun i ↦ x₀ i - (∑ m : V, x₀ m) / Fintype.card V)‖ := by
  let hL := N.isHermitian_laplacianMatrix
  let c₀ : ℝ := (∑ i : V, x₀ i) / Fintype.card V
  let δ₀ : V → ℝ := fun i ↦ x₀ i - c₀
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsumδ : ∑ i : V, δ₀ i = 0 := by
    simp only [δ₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c₀]
    rw [mul_div_cancel₀ _ hne, sub_self]
  have hx₀_eq : (fun i ↦ δ₀ i + c₀) = x₀ := funext fun i ↦ sub_add_cancel (x₀ i) c₀
  have hshift : ∀ j, linearForcedSol hL ξ x₀ t j - linearForcedSol hL ξ 0 t j - c₀ =
      ∑ k : V, (Real.exp (-hL.eigenvalues k * t) *
        ∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * δ₀ m) *
          (hL.eigenvectorUnitary : Matrix V V ℝ) j k := fun j ↦ by
    have hadd := linearForcedSol_add_const hL ξ δ₀ c₀ (N.laplacianMatrix_mulVec_const c₀) t j
    rw [hx₀_eq] at hadd
    rw [hadd, add_sub_right_comm, add_sub_cancel_right]
    simp only [linearForcedSol_apply, ← Finset.sum_sub_distrib, ← sub_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [linearModeCoeff_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    ring
  have hzero_mode : ∀ k : V, hL.eigenvalues k = 0 →
      ∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * δ₀ m = 0 := fun k hk ↦ by
    have hLv : N.laplacianMatrix *ᵥ ⇑(hL.eigenvectorBasis k) = 0 := by
      rw [hL.mulVec_eigenvectorBasis k, hk, zero_smul]
    obtain ⟨c, hc⟩ := (N.laplacianMatrix_mulVec_eq_zero_iff_const_of_connected hconn _).mp hLv
    calc ∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * δ₀ m
        = ∑ m : V, c * δ₀ m := Finset.sum_congr rfl fun m _ ↦ by
            rw [Matrix.IsHermitian.eigenvectorUnitary_apply, hc m]
      _ = 0 := by rw [← Finset.mul_sum, hsumδ, mul_zero]
  have hsq :
      ‖WithLp.toLp 2 (fun j ↦ linearForcedSol hL ξ x₀ t j - linearForcedSol hL ξ 0 t j - c₀)‖ ^
          2 ≤
        (Real.exp (-spectralGap N hcard * t) * ‖WithLp.toLp 2 δ₀‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, hshift]
    rw [sum_eigenvectorUnitary_mulVec_sq hL, ← sum_eigenvectorUnitary_transpose_mulVec_sq hL δ₀,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : hL.eigenvalues k = 0
    · simp only [hzero_mode k hk, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      positivity
    · have hexp : Real.exp (-hL.eigenvalues k * t) ≤ Real.exp (-spectralGap N hcard * t) :=
        Real.exp_le_exp.mpr (by nlinarith [spectralGap_le_eigenvalue_of_ne_zero hconn hcard hk])
      rw [mul_pow]
      gcongr
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

/-- Entrywise exponential decay of the non-consensus discrepancy between `linearForcedSol`
started at `x₀` and started at `0` on a connected resistor network. -/
theorem abs_linearForcedSol_sub_zero_initial_le [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected)
    (hcard : 2 ≤ Fintype.card V) (ξ : ℝ → V → ℝ) (x₀ : V → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (j : V) :
    |linearForcedSol N.isHermitian_laplacianMatrix ξ x₀ t j -
        linearForcedSol N.isHermitian_laplacianMatrix ξ 0 t j -
        (∑ i : V, x₀ i) / Fintype.card V| ≤
      Real.exp (-spectralGap N hcard * t) *
        ‖WithLp.toLp 2 (fun i ↦ x₀ i - (∑ m : V, x₀ m) / Fintype.card V)‖ := by
  have hj := PiLp.norm_apply_le (WithLp.toLp 2 (fun m ↦
    linearForcedSol N.isHermitian_laplacianMatrix ξ x₀ t m -
      linearForcedSol N.isHermitian_laplacianMatrix ξ 0 t m -
      (∑ i : V, x₀ i) / Fintype.card V)) j
  simpa only [Real.norm_eq_abs] using
    hj.trans (norm_linearForcedSol_sub_zero_initial_le hconn hcard ξ x₀ ht)

end LinearDiffusiveDynamics

/-! ### 2. Sinusoidal Probing and Exact Spectral Recombination -/

section Probing

variable {V : Type*}

/-- Single-node sinusoidal probing input `ξ_i(t) = a₀ sin (ω₀ t)` injected at node `i` and zero
at all other nodes. -/
noncomputable def sinusoidalProbing [DecidableEq V] (a₀ ω₀ : ℝ) (i : V) (t : ℝ) : V → ℝ :=
  (a₀ * Real.sin (ω₀ * t)) • Pi.single i (1 : ℝ)

theorem sinusoidalProbing_def [DecidableEq V] (a₀ ω₀ : ℝ) (i : V) :
    sinusoidalProbing a₀ ω₀ i = fun t ↦ (a₀ * Real.sin (ω₀ * t)) • Pi.single i (1 : ℝ) := by rfl

@[simp, grind =]
theorem sinusoidalProbing_apply [DecidableEq V] (a₀ ω₀ : ℝ) (i : V) (t : ℝ) (j : V) :
    sinusoidalProbing a₀ ω₀ i t j = if j = i then a₀ * Real.sin (ω₀ * t) else 0 := by
  simp only [sinusoidalProbing_def, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
    mul_zero]

/-- The sinusoidal probing signal `t ↦ sinusoidalProbing a₀ ω₀ i t` is continuous. -/
theorem continuous_sinusoidalProbing [DecidableEq V] (a₀ ω₀ : ℝ) (i : V) :
    Continuous (sinusoidalProbing a₀ ω₀ i) := by
  rw [sinusoidalProbing_def]
  exact (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).smul
    continuous_const

/-- Scalar response kernel `(λ sin (ω₀ t) + ω₀ exp (-λ t) - ω₀ cos (ω₀ t)) / (λ² + ω₀²)`
arising from integrating a mode of eigenvalue `λ` against `sin (ω₀ s)`. -/
noncomputable def probingModeKernel (lam ω₀ t : ℝ) : ℝ :=
  (lam * Real.sin (ω₀ * t) + ω₀ * Real.exp (-lam * t) - ω₀ * Real.cos (ω₀ * t)) /
    (lam ^ 2 + ω₀ ^ 2)

theorem probingModeKernel_def :
    probingModeKernel = fun lam ω₀ t ↦
      (lam * Real.sin (ω₀ * t) + ω₀ * Real.exp (-lam * t) - ω₀ * Real.cos (ω₀ * t)) /
        (lam ^ 2 + ω₀ ^ 2) := by rfl

@[simp, grind =]
theorem probingModeKernel_apply (lam ω₀ t : ℝ) :
    probingModeKernel lam ω₀ t =
      (lam * Real.sin (ω₀ * t) + ω₀ * Real.exp (-lam * t) - ω₀ * Real.cos (ω₀ * t)) /
        (lam ^ 2 + ω₀ ^ 2) := by rfl

/-- Zero-eigenvalue evaluation of `probingModeKernel` for nonzero probing frequency `ω₀ ≠ 0`. -/
theorem probingModeKernel_zero {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (t : ℝ) :
    probingModeKernel 0 ω₀ t = (1 - Real.cos (ω₀ * t)) / ω₀ := by
  rw [probingModeKernel_apply]
  simp only [zero_mul, zero_add, neg_zero, Real.exp_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  field_simp [hω₀]

/-- Exact evaluation of `exp (-λ t) ∫₀ᵗ exp (λ s) sin (ω₀ s) ds` as `probingModeKernel λ ω₀ t`
whenever `λ² + ω₀² ≠ 0`. -/
theorem exp_mul_integral_exp_mul_sin {lam ω₀ : ℝ} (hdenom : lam ^ 2 + ω₀ ^ 2 ≠ 0) (t : ℝ) :
    Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * Real.sin (ω₀ * s) =
      probingModeKernel lam ω₀ t := by
  let F : ℝ → ℝ := fun s ↦
    Real.exp (lam * s) * (lam * Real.sin (ω₀ * s) - ω₀ * Real.cos (ω₀ * s)) / (lam ^ 2 + ω₀ ^ 2)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt F (Real.exp (lam * s) * Real.sin (ω₀ * s)) s := fun s _ ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (lam * r)) (lam * Real.exp (lam * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul lam).exp
    have hsin : HasDerivAt (fun r ↦ Real.sin (ω₀ * r)) (ω₀ * Real.cos (ω₀ * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul ω₀).sin
    have hcos : HasDerivAt (fun r ↦ Real.cos (ω₀ * r)) (-ω₀ * Real.sin (ω₀ * s)) s := by
      simpa [mul_comm, neg_mul] using ((hasDerivAt_id s).const_mul ω₀).cos
    refine ((hexp.mul ((hsin.const_mul lam).fun_sub (hcos.const_mul ω₀))).div_const
      (lam ^ 2 + ω₀ ^ 2)).congr_deriv ?_
    field_simp [hdenom]
    ring
  have hcont : Continuous fun s : ℝ ↦ Real.exp (lam * s) * Real.sin (ω₀ * s) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t),
    probingModeKernel_apply]
  have hexp : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  dsimp only [F]
  simp only [mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_sub, one_mul]
  have h1 :
      Real.exp (-lam * t) *
          (Real.exp (lam * t) * (lam * Real.sin (ω₀ * t) - ω₀ * Real.cos (ω₀ * t)) /
              (lam ^ 2 + ω₀ ^ 2) - -ω₀ / (lam ^ 2 + ω₀ ^ 2)) =
        (Real.exp (-lam * t) * Real.exp (lam * t) *
            (lam * Real.sin (ω₀ * t) - ω₀ * Real.cos (ω₀ * t)) +
          ω₀ * Real.exp (-lam * t)) / (lam ^ 2 + ω₀ ^ 2) := by ring
  rw [h1, hexp, one_mul]
  ring

private lemma exp_mul_integral_exp_mul_sin_eq (lam ω₀ t : ℝ) :
    Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * Real.sin (ω₀ * s) =
      probingModeKernel lam ω₀ t := by
  by_cases hω₀ : ω₀ = 0
  · subst hω₀; simp [probingModeKernel_apply]
  · exact exp_mul_integral_exp_mul_sin
      (add_pos_of_nonneg_of_pos (sq_nonneg lam) (sq_pos_of_ne_zero hω₀)).ne' t

/-- Exact eigenmode-recombined response `x_j^i(t)` at node `j` to sinusoidal probing at node `i`
from zero initial state. -/
noncomputable def probingResponse [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (a₀ ω₀ : ℝ) (i : V) (t : ℝ) (j : V) : ℝ :=
  ∑ k : V, (hL.eigenvectorUnitary : Matrix V V ℝ) i k *
    (hL.eigenvectorUnitary : Matrix V V ℝ) j k * a₀ *
      probingModeKernel (hL.eigenvalues k) ω₀ t

theorem probingResponse_def [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (a₀ ω₀ : ℝ) (i : V) :
    probingResponse hL a₀ ω₀ i = fun t j ↦
      ∑ k : V, (hL.eigenvectorUnitary : Matrix V V ℝ) i k *
        (hL.eigenvectorUnitary : Matrix V V ℝ) j k * a₀ *
          probingModeKernel (hL.eigenvalues k) ω₀ t := by rfl

theorem probingResponse_apply [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (a₀ ω₀ : ℝ) (i : V) (t : ℝ) (j : V) :
    probingResponse hL a₀ ω₀ i t j =
      ∑ k : V, (hL.eigenvectorUnitary : Matrix V V ℝ) i k *
        (hL.eigenvectorUnitary : Matrix V V ℝ) j k * a₀ *
          probingModeKernel (hL.eigenvalues k) ω₀ t := by rfl

@[simp]
theorem probingResponse_zero [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (a₀ ω₀ : ℝ) (i : V) :
    probingResponse hL a₀ ω₀ i 0 = 0 := by
  ext j
  simp [probingResponse_apply, probingModeKernel_apply]

/-- Reciprocity symmetry of the probing response: probing at `i` and measuring at `j` equals
probing at `j` and measuring at `i`. -/
theorem probingResponse_symm [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (a₀ ω₀ : ℝ) (i : V) (t : ℝ) (j : V) :
    probingResponse hL a₀ ω₀ i t j = probingResponse hL a₀ ω₀ j t i := by
  simp only [probingResponse_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- `probingResponse` coincides with the zero-initial-condition forced linear diffusive solution
under `sinusoidalProbing`. -/
theorem probingResponse_eq_linearForcedSol [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (a₀ ω₀ : ℝ) (i : V) (t : ℝ) (j : V) :
    probingResponse hL a₀ ω₀ i t j =
      linearForcedSol hL (sinusoidalProbing a₀ ω₀ i) 0 t j := by
  change _ = ∑ k : V, linearModeCoeffZero hL (sinusoidalProbing a₀ ω₀ i) k t *
    (hL.eigenvectorUnitary : Matrix V V ℝ) j k
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : ∀ s : ℝ,
      (∑ m : V, (hL.eigenvectorUnitary : Matrix V V ℝ) m k * sinusoidalProbing a₀ ω₀ i s m) =
        (hL.eigenvectorUnitary : Matrix V V ℝ) i k * a₀ * Real.sin (ω₀ * s) := fun s ↦ by
    simp only [sinusoidalProbing_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, mul_assoc]
  rw [linearModeCoeffZero_apply]
  simp_rw [hinner]
  have hint_const :
      (∫ s in (0 : ℝ)..t, Real.exp (hL.eigenvalues k * s) *
          ((hL.eigenvectorUnitary : Matrix V V ℝ) i k * a₀ * Real.sin (ω₀ * s))) =
        ((hL.eigenvectorUnitary : Matrix V V ℝ) i k * a₀) *
          ∫ s in (0 : ℝ)..t, Real.exp (hL.eigenvalues k * s) * Real.sin (ω₀ * s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hint_const, ← exp_mul_integral_exp_mul_sin_eq (hL.eigenvalues k) ω₀ t]
  ring

/-- `probingResponse` solves the forced linear diffusive ODE with `sinusoidalProbing` forcing. -/
theorem isLinearDiffusiveSol_probingResponse [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (a₀ ω₀ : ℝ) (i : V) :
    IsLinearDiffusiveSol L (sinusoidalProbing a₀ ω₀ i) (probingResponse hL a₀ ω₀ i) := by
  have heq : probingResponse hL a₀ ω₀ i = linearForcedSol hL (sinusoidalProbing a₀ ω₀ i) 0 := by
    ext t j; exact probingResponse_eq_linearForcedSol hL a₀ ω₀ i t j
  rw [heq]
  exact isLinearDiffusiveSol_linearForcedSol hL (continuous_sinusoidalProbing a₀ ω₀ i) 0

/-- Any solution of the forced linear diffusive ODE driven by `sinusoidalProbing` from zero
initial condition equals `probingResponse`. -/
theorem eq_probingResponse_of_isLinearDiffusiveSol [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.IsHermitian) (a₀ ω₀ : ℝ) (i : V) {x : ℝ → V → ℝ}
    (hx : IsLinearDiffusiveSol L (sinusoidalProbing a₀ ω₀ i) x) (hx₀ : x 0 = 0) :
    x = probingResponse hL a₀ ω₀ i := by
  have heq : linearForcedSol hL (sinusoidalProbing a₀ ω₀ i) 0 = probingResponse hL a₀ ω₀ i := by
    ext t j; exact (probingResponse_eq_linearForcedSol hL a₀ ω₀ i t j).symm
  rw [← heq]
  exact eq_linearForcedSol_of_isLinearDiffusiveSol hL (continuous_sinusoidalProbing a₀ ω₀ i) hx hx₀

end Probing

/-! ### 3. Zero-Mode Separation, Asymptotic Trajectory, and Quantitative Error Bounds -/

section AsymptoticAndErrorBounds

variable {V : Type*}

/-- Asymptotic long-time low-frequency probing trajectory
`L_N⁺_{ij} a₀ sin (ω₀ t) + (a₀ / (|V| ω₀)) (1 - cos (ω₀ t))`. -/
noncomputable def asymptoticProbingResponse [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) (a₀ ω₀ : ℝ) (i j : V) (t : ℝ) : ℝ :=
  N.laplacianMatrix.pinv i j * a₀ * Real.sin (ω₀ * t) +
    (a₀ / ((Fintype.card V : ℝ) * ω₀)) * (1 - Real.cos (ω₀ * t))

theorem asymptoticProbingResponse_def [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) (a₀ ω₀ : ℝ) (i j : V) (t : ℝ) :
    asymptoticProbingResponse N a₀ ω₀ i j t =
      N.laplacianMatrix.pinv i j * a₀ * Real.sin (ω₀ * t) +
        (a₀ / ((Fintype.card V : ℝ) * ω₀)) * (1 - Real.cos (ω₀ * t)) := by rfl

@[simp, grind =]
theorem asymptoticProbingResponse_apply [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) (a₀ ω₀ : ℝ) (i j : V) (t : ℝ) :
    asymptoticProbingResponse N a₀ ω₀ i j t =
      N.laplacianMatrix.pinv i j * a₀ * Real.sin (ω₀ * t) +
        (a₀ / ((Fintype.card V : ℝ) * ω₀)) * (1 - Real.cos (ω₀ * t)) := by rfl

/-- Reciprocity symmetry of the asymptotic probing response in `i` and `j`. -/
theorem asymptoticProbingResponse_symm [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) (a₀ ω₀ : ℝ) (i j : V) (t : ℝ) :
    asymptoticProbingResponse N a₀ ω₀ i j t = asymptoticProbingResponse N a₀ ω₀ j i t := by
  have hpinv : N.laplacianMatrix.pinv i j = N.laplacianMatrix.pinv j i := by
    rw [pinv_apply_eq_sum_eigenvalues N.isHermitian_laplacianMatrix,
      pinv_apply_eq_sum_eigenvalues N.isHermitian_laplacianMatrix]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [asymptoticProbingResponse_apply, hpinv]

/-- On a connected resistor network with `ω₀ ≠ 0`, `probingResponse` separates into the exact
consensus zero-mode shift `(a₀ / (|V| ω₀)) (1 - cos (ω₀ t))` plus the sum over nonzero Laplacian
eigenmodes. -/
theorem probingResponse_eq_consensus_add_nonzero [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected)
    (a₀ : ℝ) {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (i : V) (t : ℝ) (j : V) :
    probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t j =
      (a₀ / ((Fintype.card V : ℝ) * ω₀)) * (1 - Real.cos (ω₀ * t)) +
        ∑ k ∈ Finset.univ.filter (fun k ↦ N.isHermitian_laplacianMatrix.eigenvalues k ≠ 0),
          (N.isHermitian_laplacianMatrix.eigenvectorUnitary : Matrix V V ℝ) i k *
            (N.isHermitian_laplacianMatrix.eigenvectorUnitary : Matrix V V ℝ) j k *
            a₀ * probingModeKernel (N.isHermitian_laplacianMatrix.eigenvalues k) ω₀ t := by
  let hL := N.isHermitian_laplacianMatrix
  rw [probingResponse_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k ↦ hL.eigenvalues k = 0)]
  congr 1
  have hzero :
      ∑ k ∈ Finset.univ.filter (fun k ↦ hL.eigenvalues k = 0),
          (hL.eigenvectorUnitary : Matrix V V ℝ) i k *
            (hL.eigenvectorUnitary : Matrix V V ℝ) j k * a₀ *
            probingModeKernel (hL.eigenvalues k) ω₀ t =
        (∑ k ∈ Finset.univ.filter (fun k ↦ hL.eigenvalues k = 0),
          (hL.eigenvectorUnitary : Matrix V V ℝ) i k *
            (hL.eigenvectorUnitary : Matrix V V ℝ) j k) *
            (a₀ * ((1 - Real.cos (ω₀ * t)) / ω₀)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(Finset.mem_filter.mp hk).2, probingModeKernel_zero hω₀]
    ring
  rw [hzero, sum_filter_eigenvalues_zero_eigenvectorUnitary_mul hconn i j]
  ring

/-- Exact deviation of `probingModeKernel lam ω₀ t` from its low-frequency / long-time limit
`lam⁻¹ sin (ω₀ t)` for `lam ≠ 0`. -/
theorem probingModeKernel_sub_inv {lam : ℝ} (hlam : lam ≠ 0) (ω₀ t : ℝ) :
    probingModeKernel lam ω₀ t - lam⁻¹ * Real.sin (ω₀ * t) =
      -(ω₀ ^ 2 * Real.sin (ω₀ * t)) / (lam * (lam ^ 2 + ω₀ ^ 2)) +
        ω₀ * (Real.exp (-lam * t) - Real.cos (ω₀ * t)) / (lam ^ 2 + ω₀ ^ 2) := by
  have hden : lam ^ 2 + ω₀ ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hlam) (sq_nonneg ω₀)).ne'
  rw [probingModeKernel_apply]
  field_simp [hlam, hden]
  ring

/-- Quantitative bound on `|probingModeKernel lam ω₀ t - lam⁻¹ sin (ω₀ t)|` for
`0 < lam₂ ≤ lam`, `0 ≤ ω₀`, and `0 ≤ t`. -/
theorem abs_probingModeKernel_sub_inv_le {lam₂ lam ω₀ t : ℝ} (hlam₂_pos : 0 < lam₂)
    (hlam₂ : lam₂ ≤ lam) (hω₀ : 0 ≤ ω₀) (ht : 0 ≤ t) :
    |probingModeKernel lam ω₀ t - lam⁻¹ * Real.sin (ω₀ * t)| ≤
      ω₀ ^ 2 / (lam₂ * (lam₂ ^ 2 + ω₀ ^ 2)) +
        ω₀ * (Real.exp (-lam₂ * t) + 1) / (lam₂ ^ 2 + ω₀ ^ 2) := by
  have hlam_pos : 0 < lam := hlam₂_pos.trans_le hlam₂
  have hden_lam : 0 < lam ^ 2 + ω₀ ^ 2 := by positivity
  have hden_lam₂ : 0 < lam₂ ^ 2 + ω₀ ^ 2 := by positivity
  have hsq_le : lam₂ ^ 2 + ω₀ ^ 2 ≤ lam ^ 2 + ω₀ ^ 2 := by nlinarith
  have hprod_le : lam₂ * (lam₂ ^ 2 + ω₀ ^ 2) ≤ lam * (lam ^ 2 + ω₀ ^ 2) :=
    mul_le_mul hlam₂ hsq_le hden_lam₂.le hlam_pos.le
  have hterm1 : |-(ω₀ ^ 2 * Real.sin (ω₀ * t)) / (lam * (lam ^ 2 + ω₀ ^ 2))| ≤
      ω₀ ^ 2 / (lam₂ * (lam₂ ^ 2 + ω₀ ^ 2)) := by
    rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ω₀),
      abs_of_pos (mul_pos hlam_pos hden_lam)]
    have hnum : ω₀ ^ 2 * |Real.sin (ω₀ * t)| ≤ ω₀ ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg ω₀) (Real.abs_sin_le_one _)
    exact (div_le_div_of_nonneg_right hnum (mul_pos hlam_pos hden_lam).le).trans
      (div_le_div_of_nonneg_left (sq_nonneg ω₀) (mul_pos hlam₂_pos hden_lam₂) hprod_le)
  have hterm2 : |ω₀ * (Real.exp (-lam * t) - Real.cos (ω₀ * t)) / (lam ^ 2 + ω₀ ^ 2)| ≤
      ω₀ * (Real.exp (-lam₂ * t) + 1) / (lam₂ ^ 2 + ω₀ ^ 2) := by
    rw [abs_div, abs_mul, abs_of_nonneg hω₀, abs_of_pos hden_lam]
    have hsub_le : |Real.exp (-lam * t) - Real.cos (ω₀ * t)| ≤ Real.exp (-lam₂ * t) + 1 := by
      calc |Real.exp (-lam * t) - Real.cos (ω₀ * t)|
          ≤ |Real.exp (-lam * t)| + |Real.cos (ω₀ * t)| := abs_sub _ _
        _ = Real.exp (-lam * t) + |Real.cos (ω₀ * t)| := by rw [Real.abs_exp]
        _ ≤ Real.exp (-lam₂ * t) + 1 :=
            add_le_add (Real.exp_le_exp.mpr (by nlinarith)) (Real.abs_cos_le_one _)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_le hω₀)
      hden_lam.le).trans (div_le_div_of_nonneg_left (mul_nonneg hω₀ (by positivity))
        hden_lam₂ hsq_le)
  rw [probingModeKernel_sub_inv hlam_pos.ne']
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

private lemma abs_probingResponse_sub_asymptotic_sum_le [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected)
    (hcard : 2 ≤ Fintype.card V) (a₀ : ℝ) {ω₀ t : ℝ} (hω₀ : 0 < ω₀) (ht : 0 ≤ t) (i j : V) :
    |probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t j -
        asymptoticProbingResponse N a₀ ω₀ i j t| ≤
      (∑ k ∈ Finset.univ.filter (fun k ↦ N.isHermitian_laplacianMatrix.eigenvalues k ≠ 0),
        |(N.isHermitian_laplacianMatrix.eigenvectorUnitary : Matrix V V ℝ) i k *
          (N.isHermitian_laplacianMatrix.eigenvectorUnitary : Matrix V V ℝ) j k|) *
        (|a₀| * (ω₀ ^ 2 / (spectralGap N hcard * (spectralGap N hcard ^ 2 + ω₀ ^ 2)) +
          ω₀ * (Real.exp (-spectralGap N hcard * t) + 1) /
            (spectralGap N hcard ^ 2 + ω₀ ^ 2))) := by
  let hL := N.isHermitian_laplacianMatrix
  let U : Matrix V V ℝ := hL.eigenvectorUnitary
  let S := Finset.univ.filter (fun k ↦ hL.eigenvalues k ≠ 0)
  let B : ℝ := ω₀ ^ 2 / (spectralGap N hcard * (spectralGap N hcard ^ 2 + ω₀ ^ 2)) +
    ω₀ * (Real.exp (-spectralGap N hcard * t) + 1) / (spectralGap N hcard ^ 2 + ω₀ ^ 2)
  have hdiff :
      probingResponse hL a₀ ω₀ i t j - asymptoticProbingResponse N a₀ ω₀ i j t =
        ∑ k ∈ S, U i k * U j k * a₀ *
          (probingModeKernel (hL.eigenvalues k) ω₀ t -
            (hL.eigenvalues k)⁻¹ * Real.sin (ω₀ * t)) := by
    rw [probingResponse_eq_consensus_add_nonzero hconn a₀ hω₀.ne' i t j,
      asymptoticProbingResponse_apply, pinv_apply_eq_sum_filter_ne_zero hL]
    rw [Finset.sum_mul, Finset.sum_mul]
    have hpinv :
        (∑ k ∈ S, (hL.eigenvalues k)⁻¹ * U i k * U j k * a₀ * Real.sin (ω₀ * t)) =
          ∑ k ∈ S, U i k * U j k * a₀ * ((hL.eigenvalues k)⁻¹ * Real.sin (ω₀ * t)) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    change _ + (∑ k ∈ S, U i k * U j k * a₀ * probingModeKernel (hL.eigenvalues k) ω₀ t) -
      (_ + _) = _
    rw [hpinv, add_comm ((a₀ / ((Fintype.card V : ℝ) * ω₀)) * (1 - Real.cos (ω₀ * t))),
      add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiff]
  have hgap_pos : 0 < spectralGap N hcard := spectralGap_pos hconn hcard
  calc |∑ k ∈ S, U i k * U j k * a₀ *
          (probingModeKernel (hL.eigenvalues k) ω₀ t - (hL.eigenvalues k)⁻¹ * Real.sin (ω₀ * t))|
      ≤ ∑ k ∈ S, |U i k * U j k * a₀ *
          (probingModeKernel (hL.eigenvalues k) ω₀ t -
            (hL.eigenvalues k)⁻¹ * Real.sin (ω₀ * t))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ S, |U i k * U j k| * (|a₀| * B) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hgap_le :=
          spectralGap_le_eigenvalue_of_ne_zero hconn hcard (Finset.mem_filter.mp hk).2
        have hk_bound := abs_probingModeKernel_sub_inv_le hgap_pos hgap_le hω₀.le ht
        rw [abs_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hk_bound (abs_nonneg a₀)) (abs_nonneg _)
    _ = (∑ k ∈ S, |U i k * U j k|) * (|a₀| * B) := by rw [← Finset.sum_mul]

/-- Quantitative finite-time and low-frequency error bound between `probingResponse` and
`asymptoticProbingResponse` on a connected resistor network. -/
theorem abs_probingResponse_sub_asymptoticProbingResponse_le [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected)
    (hcard : 2 ≤ Fintype.card V) (a₀ : ℝ) {ω₀ t : ℝ} (hω₀ : 0 < ω₀) (ht : 0 ≤ t) (i j : V) :
    |probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t j -
        asymptoticProbingResponse N a₀ ω₀ i j t| ≤
      |a₀| * (ω₀ ^ 2 / (spectralGap N hcard * (spectralGap N hcard ^ 2 + ω₀ ^ 2)) +
        ω₀ * (Real.exp (-spectralGap N hcard * t) + 1) / (spectralGap N hcard ^ 2 + ω₀ ^ 2)) := by
  let hL := N.isHermitian_laplacianMatrix
  have hsum_le :
      (∑ k ∈ Finset.univ.filter (fun k ↦ hL.eigenvalues k ≠ 0),
        |(hL.eigenvectorUnitary : Matrix V V ℝ) i k *
          (hL.eigenvectorUnitary : Matrix V V ℝ) j k|) ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun k ↦ abs_nonneg _).trans
      (sum_abs_eigenvectorUnitary_mul_le_one hL i j)
  have hgap_pos : 0 < spectralGap N hcard := spectralGap_pos hconn hcard
  exact (abs_probingResponse_sub_asymptotic_sum_le hconn hcard a₀ hω₀ ht i j).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hsum_le (by positivity))

/-- Simplified `λ₂³` / `λ₂²` finite-time and low-frequency error bound between `probingResponse`
and `asymptoticProbingResponse` on a connected resistor network. -/
theorem abs_probingResponse_sub_asymptoticProbingResponse_le_pow [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected)
    (hcard : 2 ≤ Fintype.card V) (a₀ : ℝ) {ω₀ t : ℝ} (hω₀ : 0 < ω₀) (ht : 0 ≤ t) (i j : V) :
    |probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t j -
        asymptoticProbingResponse N a₀ ω₀ i j t| ≤
      |a₀| * (ω₀ ^ 2 / spectralGap N hcard ^ 3 +
        ω₀ * (Real.exp (-spectralGap N hcard * t) + 1) / spectralGap N hcard ^ 2) := by
  have hgap_pos : 0 < spectralGap N hcard := spectralGap_pos hconn hcard
  have h1 : ω₀ ^ 2 / (spectralGap N hcard * (spectralGap N hcard ^ 2 + ω₀ ^ 2)) ≤
      ω₀ ^ 2 / spectralGap N hcard ^ 3 :=
    div_le_div_of_nonneg_left (sq_nonneg ω₀) (by positivity) (by nlinarith [sq_nonneg ω₀])
  have h2 : ω₀ * (Real.exp (-spectralGap N hcard * t) + 1) / (spectralGap N hcard ^ 2 + ω₀ ^ 2) ≤
      ω₀ * (Real.exp (-spectralGap N hcard * t) + 1) / spectralGap N hcard ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [sq_nonneg ω₀])
  exact (abs_probingResponse_sub_asymptoticProbingResponse_le hconn hcard a₀ hω₀ ht i j).trans
    (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (abs_nonneg a₀))

/-- Sharpened diagonal (`i = j`) error bound with factor `1 - |V|⁻¹` obtained by removing the
zero-eigenvalue mode contribution `(U i k₀)² = |V|⁻¹`. -/
theorem abs_probingResponse_sub_asymptoticProbingResponse_self_le [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected)
    (hcard : 2 ≤ Fintype.card V) (a₀ : ℝ) {ω₀ t : ℝ} (hω₀ : 0 < ω₀) (ht : 0 ≤ t) (i : V) :
    |probingResponse N.isHermitian_laplacianMatrix a₀ ω₀ i t i -
        asymptoticProbingResponse N a₀ ω₀ i i t| ≤
      (1 - (Fintype.card V : ℝ)⁻¹) * (|a₀| *
        (ω₀ ^ 2 / (spectralGap N hcard * (spectralGap N hcard ^ 2 + ω₀ ^ 2)) +
          ω₀ * (Real.exp (-spectralGap N hcard * t) + 1) /
            (spectralGap N hcard ^ 2 + ω₀ ^ 2))) := by
  let hL := N.isHermitian_laplacianMatrix
  let U : Matrix V V ℝ := hL.eigenvectorUnitary
  have hrow : ∑ k : V, U i k * U i k = 1 := by
    have hus : (U * star U) i i = 1 := by
      dsimp only [U]
      rw [← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_apply_eq]
    simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial] using hus
  have hsum_eq :
      ∑ k ∈ Finset.univ.filter (fun k ↦ hL.eigenvalues k ≠ 0), |U i k * U i k| =
        1 - (Fintype.card V : ℝ)⁻¹ := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k ↦ hL.eigenvalues k = 0) (f := fun k ↦ U i k * U i k)
    rw [sum_filter_eigenvalues_zero_eigenvectorUnitary_mul hconn i i, hrow] at hsplit
    have habs :
        ∑ k ∈ Finset.univ.filter (fun k ↦ hL.eigenvalues k ≠ 0), |U i k * U i k| =
          ∑ k ∈ Finset.univ.filter (fun k ↦ ¬hL.eigenvalues k = 0), U i k * U i k :=
      Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (mul_self_nonneg _)
    linarith
  exact (abs_probingResponse_sub_asymptotic_sum_le hconn hcard a₀ hω₀ ht i i).trans_eq
    (by rw [hsum_eq])

end AsymptoticAndErrorBounds

/-! ### 4. Nonlinear-to-Linear Perturbation Bridge -/

section NonlinearBridge

variable {V : Type*}

/-- Taylor linearization remainder
`diffusiveDrift G ω f (yStar + h) + couplingLaplacian G f yStar *ᵥ h`. -/
noncomputable def linearizationResidual [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (f : V → V → ℝ → ℝ) (yStar h : V → ℝ) : V → ℝ :=
  diffusiveDrift G ω f (yStar + h) + couplingLaplacian G f yStar *ᵥ h

theorem linearizationResidual_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (f : V → V → ℝ → ℝ) (yStar h : V → ℝ) :
    linearizationResidual G ω f yStar h =
      diffusiveDrift G ω f (yStar + h) + couplingLaplacian G f yStar *ᵥ h := by rfl

@[simp, grind =]
theorem linearizationResidual_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (f : V → V → ℝ → ℝ) (yStar h : V → ℝ) (i : V) :
    linearizationResidual G ω f yStar h i =
      diffusiveDrift G ω f (yStar + h) i + (couplingLaplacian G f yStar *ᵥ h) i := by rfl

/-- At an equilibrium `yStar`, the Taylor linearization remainder
`linearizationResidual G ω f yStar` is `o(h)` as `h → 0` whenever every coupling function `f_{ij}`
is differentiable. -/
theorem linearizationResidual_isLittleO [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ω : V → ℝ} {f : V → V → ℝ → ℝ} {yStar : V → ℝ}
    (heq : IsEquilibrium G ω f yStar) (hdiff : ∀ i j, Differentiable ℝ (f i j)) :
    linearizationResidual G ω f yStar =o[𝓝 (0 : V → ℝ)] id := by
  have hfd := hasFDerivAt_diffusiveDrift G hdiff ω yStar
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hfd
  refine hfd.congr_left fun h ↦ ?_
  rw [isEquilibrium_iff] at heq
  simp only [linearizationResidual_def, heq, sub_zero, neg_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, sub_neg_eq_add]

/-- Along any forced nonlinear diffusive trajectory `y`, the displacement `t ↦ y t - yStar`
satisfies the linearized ODE perturbed by `linearizationResidual G ω f yStar (y t - yStar)`. -/
theorem hasDerivAt_sub_equilibrium_of_isDiffusiveSol [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ω : V → ℝ} {f : V → V → ℝ → ℝ}
    {ξ : ℝ → V → ℝ} {y : ℝ → V → ℝ} (hy : IsDiffusiveSol G ω f ξ y) (yStar : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ y s - yStar)
      (-couplingLaplacian G f yStar *ᵥ (y t - yStar) + ξ t +
        linearizationResidual G ω f yStar (y t - yStar)) t := by
  have hderiv : HasDerivAt (fun s ↦ y s - yStar) (diffusiveDrift G ω f (y t) + ξ t) t := by
    have ht := (isDiffusiveSol_iff G ω f ξ y).mp hy t
    simpa only [sub_zero] using ht.fun_sub (hasDerivAt_const t yStar)
  refine hderiv.congr_deriv ?_
  simp only [linearizationResidual_def, add_sub_cancel, Matrix.neg_mulVec]
  abel

/-- Non-expansive `ℓ²` deviation bound between a forced nonlinear trajectory displacement
`y t - yStar` and the forced linearized trajectory `x_lin t` starting from the same initial
displacement `y 0 - yStar = x_lin 0`, under odd symmetric stable coupling. -/
theorem norm_sub_equilibrium_sub_linear_le_of_residual_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ω : V → ℝ} {f : V → V → ℝ → ℝ}
    {ξ : ℝ → V → ℝ} {yStar : V → ℝ} {y x_lin : ℝ → V → ℝ}
    (hy : IsDiffusiveSol G ω f ξ y)
    (hx_lin : IsLinearDiffusiveSol (couplingLaplacian G f yStar) ξ x_lin)
    (hodd : IsOddSymmetricCoupling f) (hstab : IsStableAt G f yStar)
    (hinit : y 0 - yStar = x_lin 0) {t ε : ℝ} (ht : 0 ≤ t)
    (hres : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖WithLp.toLp 2 (linearizationResidual G ω f yStar (y s - yStar))‖ ≤ ε) :
    ‖WithLp.toLp 2 (y t - yStar - x_lin t)‖ ≤ ε * t := by
  let J := couplingLaplacian G f yStar
  have hJ_psd : J.PosSemidef := posSemidef_couplingLaplacian hodd hstab
  have hε_nn : 0 ≤ ε := (norm_nonneg _).trans (hres 0 ⟨le_rfl, ht⟩)
  let e : (V → ℝ) →L[ℝ] EuclideanSpace ℝ V := (EuclideanSpace.equiv V ℝ).symm.toContinuousLinearMap
  let z : ℝ → EuclideanSpace ℝ V := fun s ↦ WithLp.toLp 2 (y s - yStar - x_lin s)
  let r : ℝ → EuclideanSpace ℝ V :=
    fun s ↦ WithLp.toLp 2 (linearizationResidual G ω f yStar (y s - yStar))
  have hz0 : z 0 = 0 := by
    dsimp only [z]
    rw [hinit, sub_self, WithLp.toLp_zero]
  have hz_deriv : ∀ s : ℝ,
      HasDerivAt z (WithLp.toLp 2 (-J *ᵥ (y s - yStar - x_lin s)) + r s) s := fun s ↦ by
    have hdiff_sub :=
      (hasDerivAt_sub_equilibrium_of_isDiffusiveSol G hy yStar s).sub
        ((isLinearDiffusiveSol_iff _ _ _).mp hx_lin s)
    refine (e.hasFDerivAt.comp_hasDerivAt s hdiff_sub).congr_deriv ?_
    have hlin :
        (-J *ᵥ (y s - yStar) + ξ s + linearizationResidual G ω f yStar (y s - yStar)) -
            (-J *ᵥ x_lin s + ξ s) =
          -J *ᵥ (y s - yStar - x_lin s) + linearizationResidual G ω f yStar (y s - yStar) := by
      simp only [Matrix.neg_mulVec, Matrix.mulVec_sub]
      abel
    change e _ = _
    rw [hlin]
    rfl
  have hinner_le : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ⟪z s, WithLp.toLp 2 (-J *ᵥ (y s - yStar - x_lin s)) + r s⟫_ℝ ≤ ε * ‖z s‖ := fun s hs ↦ by
    have hquad : 0 ≤ ⟪z s, WithLp.toLp 2 (J *ᵥ (y s - yStar - x_lin s))⟫_ℝ := by
      have hdot : ⟪z s, WithLp.toLp 2 (J *ᵥ (y s - yStar - x_lin s))⟫_ℝ =
          star (y s - yStar - x_lin s) ⬝ᵥ J *ᵥ (y s - yStar - x_lin s) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial, star_trivial, dotProduct, z]
      rw [hdot]
      exact hJ_psd.dotProduct_mulVec_nonneg (y s - yStar - x_lin s)
    have hneg_quad :
        ⟪z s, WithLp.toLp 2 (-J *ᵥ (y s - yStar - x_lin s))⟫_ℝ =
          -⟪z s, WithLp.toLp 2 (J *ᵥ (y s - yStar - x_lin s))⟫_ℝ := by
      rw [Matrix.neg_mulVec, WithLp.toLp_neg, inner_neg_right]
    rw [inner_add_right, hneg_quad]
    have hrs : ⟪z s, r s⟫_ℝ ≤ ‖z s‖ * ε :=
      (real_inner_le_norm (z s) (r s)).trans (mul_le_mul_of_nonneg_left (hres s hs) (norm_nonneg _))
    linarith
  have hδ_bound : ∀ δ : ℝ, 0 < δ → ‖z t‖ ≤ δ + ε * t := fun δ hδ ↦ by
    let φ : ℝ → ℝ := fun s ↦ Real.sqrt (‖z s‖ ^ 2 + δ ^ 2)
    have hφ_pos : ∀ s : ℝ, 0 < φ s := fun s ↦ Real.sqrt_pos.mpr (by positivity)
    have hz_le_φ : ∀ s : ℝ, ‖z s‖ ≤ φ s := fun s ↦ by
      rw [← Real.sqrt_sq (norm_nonneg (z s))]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
    have hφ_deriv : ∀ s : ℝ,
        HasDerivAt φ (⟪z s, WithLp.toLp 2 (-J *ᵥ (y s - yStar - x_lin s)) + r s⟫_ℝ / φ s) s :=
      fun s ↦ by
        have hsq_pos : ‖z s‖ ^ 2 + δ ^ 2 ≠ 0 := by positivity
        have hd := ((hz_deriv s).norm_sq.add_const (δ ^ 2)).sqrt hsq_pos
        refine hd.congr_deriv ?_
        simp only [φ]
        field_simp [(hφ_pos s).ne']
    have hcont : Continuous fun s ↦ ε * s - φ s :=
      (continuous_const.mul continuous_id).sub
        (continuous_iff_continuousAt.mpr fun s ↦ (hφ_deriv s).continuousAt)
    have hmono : MonotoneOn (fun s ↦ ε * s - φ s) (Set.Icc (0 : ℝ) t) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hcont.continuousOn
      · intro s _
        exact (((hasDerivAt_id s).const_mul ε).sub (hφ_deriv s)).hasDerivWithinAt
      · intro s hs
        have hle1 : ⟪z s, WithLp.toLp 2 (-J *ᵥ (y s - yStar - x_lin s)) + r s⟫_ℝ / φ s ≤ ε := by
          rw [div_le_iff₀ (hφ_pos s)]
          exact (hinner_le s (interior_subset hs)).trans
            (mul_le_mul_of_nonneg_left (hz_le_φ s) hε_nn)
        simpa using sub_nonneg.mpr hle1
    have h0t := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    dsimp only at h0t
    have hφ0 : φ 0 = δ := by simp [φ, hz0, Real.sqrt_sq hδ.le]
    rw [mul_zero, zero_sub, hφ0] at h0t
    exact (hz_le_φ t).trans (by linarith)
  by_contra hnot
  push Not at hnot
  have hδ : 0 < (‖z t‖ - ε * t) / 2 := by linarith
  have hbad := hδ_bound _ hδ
  linarith

end NonlinearBridge

end Papers.arxiv_2002_00490
