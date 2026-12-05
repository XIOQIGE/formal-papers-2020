module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuxin Lin, Ning Hong, Baochang Shi, and Zhenhua Chai, "A multiple-relaxation-time lattice
Boltzmann model based four-level finite-difference scheme for one-dimensional diffusion equation",
arXiv:2012.10678 (v1), https://arxiv.org/abs/2012.10678v1, DOI: 10.1103/PhysRevE.104.015312.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.GridError
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2012_10678.SixthOrderParams
public import Papers.arxiv_2012_10678.Stability

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Benchmark, Error Metrics, and Parameter Tables

This file formalizes the analytical benchmark initial-boundary value problem, discrete
root-mean-square error (`RMSE`), empirical convergence rate (`C_R`), certified Table 1 sixth-order
parameter brackets, and exact rational parameter families for Tables 3 and 4 of Yuxin Lin, Ning
Hong, Baochang Shi, and Zhenhua Chai, *A multiple-relaxation-time lattice Boltzmann model based
four-level finite-difference scheme for one-dimensional diffusion equation* (`arXiv:2012.10678v1`):

1. **Analytical benchmark problem**: `benchmarkSolution`, joint $C^\infty$ regularity, initial and
   homogeneous Dirichlet boundary conditions, PDE verification,
   `benchmarkSolution_isDiffusionPDESolution`, and higher-order spatial derivatives.
2. **Error metrics and convergence rate**: `rmse` (bridged directly to
   `NumericalAnalysis.rootMeanSquareError`), `convergenceRate`, exact power-law recovery, and
   asymptotic convergence rate convergence.
3. **Table 1 sixth-order parameter brackets**: certified existence of physical sixth-order
   parameters $(\omega_0, s_1, s_2) \in (0, 1) \times (0, 2) \times (0, 2)$ within $10^{-13}$ of
   each Table 1 decimal row, together with unconditional stability and $O(\Delta x^6)$ truncation
   error on `benchmarkSolution`.
4. **Tables 3 and 4 fourth-order and second-order parameter families**: exact verification using
   `meshFourier`, `fourthOrderResidual`, and `sixthOrderResidual`, together with unconditional
   stability and $O(\Delta x^4)$ / $O(\Delta x^2)$ truncation error on `benchmarkSolution`.

## Main declarations

- `Papers.arxiv_2012_10678.benchmarkSolution`,
  `Papers.arxiv_2012_10678.benchmarkSolution_contDiff`,
  `Papers.arxiv_2012_10678.benchmarkSolution_initial`,
  `Papers.arxiv_2012_10678.benchmarkSolution_left`,
  `Papers.arxiv_2012_10678.benchmarkSolution_right`,
  `Papers.arxiv_2012_10678.benchmarkSolution_pde`,
  `Papers.arxiv_2012_10678.benchmarkSolution_isDiffusionPDESolution`,
  `Papers.arxiv_2012_10678.benchmarkSolution_iteratedDeriv_four`,
  `Papers.arxiv_2012_10678.benchmarkSolution_iteratedDeriv_six`,
  `Papers.arxiv_2012_10678.benchmarkSolution_half_pos`.
- `Papers.arxiv_2012_10678.rmse`,
  `Papers.arxiv_2012_10678.rmse_eq_rootMeanSquareError`,
  `Papers.arxiv_2012_10678.rmse_nonneg`, `Papers.arxiv_2012_10678.rmse_symm`,
  `Papers.arxiv_2012_10678.rmse_eq_zero_of_eq`, `Papers.arxiv_2012_10678.rmse_pos_of_ne`,
  `Papers.arxiv_2012_10678.rmse_le_of_abs_le`.
- `Papers.arxiv_2012_10678.convergenceRate`,
  `Papers.arxiv_2012_10678.convergenceRate_pow_exact`,
  `Papers.arxiv_2012_10678.tendsto_convergenceRate_of_isEquivalent`.
- `Papers.arxiv_2012_10678.IsSixthOrderTableRow`,
  `Papers.arxiv_2012_10678.table1_row_one`–`Papers.arxiv_2012_10678.table1_row_five`,
  `Papers.arxiv_2012_10678.IsSixthOrderTableRow.ampCharPoly_root_norm_le_one`,
  `Papers.arxiv_2012_10678.IsSixthOrderTableRow.benchmark_truncationError_isBigO_pow_six`.
- `Papers.arxiv_2012_10678.fourthOrderFamilyW0`,
  `Papers.arxiv_2012_10678.fourthOrderFamilyS2`,
  `Papers.arxiv_2012_10678.fourthOrderFamily_sixth_order_residual`,
  `Papers.arxiv_2012_10678.fourthOrderFamily_sixth_order_neg`,
  `Papers.arxiv_2012_10678.IsFourthOrderParamRow`,
  `Papers.arxiv_2012_10678.table3_row_one`–`Papers.arxiv_2012_10678.table3_row_five`,
  `Papers.arxiv_2012_10678.IsFourthOrderParamRow.ampCharPoly_root_norm_le_one`,
  `Papers.arxiv_2012_10678.IsFourthOrderParamRow.benchmark_truncationError_isBigO_pow_four`.
- `Papers.arxiv_2012_10678.secondOrderFamily_fourier`,
  `Papers.arxiv_2012_10678.secondOrderFamily_fourth_order_residual`,
  `Papers.arxiv_2012_10678.secondOrderFamily_fourth_order_eq_zero_iff`,
  `Papers.arxiv_2012_10678.IsSecondOrderParamRow`,
  `Papers.arxiv_2012_10678.table4_row_one`–`Papers.arxiv_2012_10678.table4_row_five`,
  `Papers.arxiv_2012_10678.IsSecondOrderParamRow.ampCharPoly_root_norm_le_one`,
  `Papers.arxiv_2012_10678.IsSecondOrderParamRow.benchmark_truncationError_isBigO_sq`.

## Source correspondence

Formalizes Section 5 of `arXiv:2012.10678v1`:
- : `benchmarkSolution_initial`, `benchmarkSolution_left`,
  `benchmarkSolution_right`.
- : `benchmarkSolution`, `benchmarkSolution_contDiff`,
  `benchmarkSolution_iteratedDeriv_two`, `benchmarkSolution_pde`,
  `benchmarkSolution_isDiffusionPDESolution`, `benchmarkSolution_iteratedDeriv_four`,
  `benchmarkSolution_iteratedDeriv_six`, `benchmarkSolution_half_pos`.
- : `rmse`, `rmse_def`, `rmse_eq_rootMeanSquareError`, `rmse_nonneg`, `rmse_symm`,
  `rmse_eq_zero_of_eq`, `rmse_pos_of_ne`, `rmse_le_of_abs_le`.
- : `convergenceRate`, `convergenceRate_def`, `convergenceRate_pow_exact`,
  `tendsto_convergenceRate_of_isEquivalent`.
- , : `IsSixthOrderTableRow`, `table1_row_one`–`table1_row_five`,
  `IsSixthOrderTableRow.ampCharPoly_root_norm_le_one`,
  `IsSixthOrderTableRow.benchmark_truncationError_isBigO_pow_six`.
- : `fourthOrderFamilyW0`, `fourthOrderFamilyS2`,
  `fourthOrderFamily_mem_unit_interval`, `fourthOrderFamily_s2_bounds`,
  `fourthOrderFamily_fourier`, `fourthOrderFamily_fourth_order`,
  `fourthOrderFamily_sixth_order_residual`, `fourthOrderFamily_sixth_order_neg`,
  `fourthOrderFamily_sixth_order_ne_zero`, `IsFourthOrderParamRow`, `table3_row_one`,
  `table3_row_two`, `table3_row_three`, `table3_row_four`, `table3_row_five`,
  `IsFourthOrderParamRow.ampCharPoly_root_norm_le_one`,
  `IsFourthOrderParamRow.benchmark_truncationError_isBigO_pow_four`.
- : `secondOrderFamily_fourier`, `secondOrderFamily_fourth_order_residual`,
  `secondOrderFamily_fourth_order_eq_zero_iff`, `secondOrderFamily_sixth_order_residual`,
  `IsSecondOrderParamRow`, `table4_row_one`, `table4_row_two`, `table4_row_three`,
  `table4_row_four`, `table4_row_five`, `IsSecondOrderParamRow.ampCharPoly_root_norm_le_one`,
  `IsSecondOrderParamRow.benchmark_truncationError_isBigO_sq`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2012_10678

open Asymptotics Filter NumericalAnalysis Topology
open scoped Topology

@[expose] public section

/-! ### Analytical benchmark problem -/

/-- Analytical solution $\phi(x, t) = \sin(\pi x) e^{-\kappa \pi^2 t}$ of the one-dimensional
homogeneous Dirichlet diffusion initial-boundary value problem on $[0, 1] \times [0, \infty)$. -/
noncomputable def benchmarkSolution (κ x t : ℝ) : ℝ :=
  Real.sin (Real.pi * x) * Real.exp (-κ * Real.pi ^ 2 * t)

/-- Definitional unfolding of `benchmarkSolution`. -/
theorem benchmarkSolution_def (κ x t : ℝ) :
    benchmarkSolution κ x t = Real.sin (Real.pi * x) * Real.exp (-κ * Real.pi ^ 2 * t) :=
  rfl

/-- The analytical benchmark solution is jointly $C^\infty$ in $(x, t)$. -/
theorem benchmarkSolution_contDiff (κ : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (benchmarkSolution κ)) := by
  have h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.sin (Real.pi * p.1)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
  have h2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.exp (-κ * Real.pi ^ 2 * p.2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
  exact h1.mul h2

/-- Initial condition $\phi(x, 0) = \sin(\pi x)$ for the analytical benchmark solution. -/
@[simp, grind =]
theorem benchmarkSolution_initial (κ x : ℝ) :
    benchmarkSolution κ x 0 = Real.sin (Real.pi * x) := by
  simp [benchmarkSolution]

/-- Left homogeneous Dirichlet boundary condition $\phi(0, t) = 0$. -/
@[simp, grind =]
theorem benchmarkSolution_left (κ t : ℝ) :
    benchmarkSolution κ 0 t = 0 := by
  simp [benchmarkSolution]

/-- Right homogeneous Dirichlet boundary condition $\phi(1, t) = 0$. -/
@[simp, grind =]
theorem benchmarkSolution_right (κ t : ℝ) :
    benchmarkSolution κ 1 t = 0 := by
  simp [benchmarkSolution]

private theorem hasDerivAt_benchmarkSolution_time (κ x t : ℝ) :
    HasDerivAt (fun τ ↦ benchmarkSolution κ x τ)
      (-κ * Real.pi ^ 2 * benchmarkSolution κ x t) t := by
  have hlin : HasDerivAt (fun τ ↦ -κ * Real.pi ^ 2 * τ) (-κ * Real.pi ^ 2) t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-κ * Real.pi ^ 2)
  have hexp : HasDerivAt (fun τ ↦ Real.exp (-κ * Real.pi ^ 2 * τ))
      (Real.exp (-κ * Real.pi ^ 2 * t) * (-κ * Real.pi ^ 2)) t :=
    hlin.exp
  have hmul : HasDerivAt (fun τ ↦ benchmarkSolution κ x τ)
      (Real.sin (Real.pi * x) * (Real.exp (-κ * Real.pi ^ 2 * t) * (-κ * Real.pi ^ 2))) t :=
    hexp.const_mul (Real.sin (Real.pi * x))
  have heq :
      Real.sin (Real.pi * x) * (Real.exp (-κ * Real.pi ^ 2 * t) * (-κ * Real.pi ^ 2)) =
        -κ * Real.pi ^ 2 * benchmarkSolution κ x t := by
    rw [benchmarkSolution_def]
    ring
  rwa [heq] at hmul

private theorem deriv_benchmarkSolution_space (κ t : ℝ) :
    deriv (fun u ↦ benchmarkSolution κ u t) =
      fun u ↦ Real.pi * Real.cos (Real.pi * u) * Real.exp (-κ * Real.pi ^ 2 * t) := by
  ext u
  have hlin : HasDerivAt (fun v ↦ Real.pi * v) Real.pi u := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul Real.pi
  have hsin : HasDerivAt (fun v ↦ Real.sin (Real.pi * v))
      (Real.cos (Real.pi * u) * Real.pi) u :=
    hlin.sin
  have hmul : HasDerivAt (fun v ↦ benchmarkSolution κ v t)
      (Real.cos (Real.pi * u) * Real.pi * Real.exp (-κ * Real.pi ^ 2 * t)) u :=
    hsin.mul_const (Real.exp (-κ * Real.pi ^ 2 * t))
  rw [hmul.deriv]
  ring

private theorem deriv_cos_mul_exp_space (κ t : ℝ) :
    deriv (fun u ↦ Real.pi * Real.cos (Real.pi * u) * Real.exp (-κ * Real.pi ^ 2 * t)) =
      fun u ↦ -(Real.pi ^ 2) * benchmarkSolution κ u t := by
  ext u
  have hlin : HasDerivAt (fun v ↦ Real.pi * v) Real.pi u := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul Real.pi
  have hcos : HasDerivAt (fun v ↦ Real.cos (Real.pi * v))
      (-Real.sin (Real.pi * u) * Real.pi) u :=
    hlin.cos
  have hmul := (hcos.const_mul Real.pi).mul_const (Real.exp (-κ * Real.pi ^ 2 * t))
  rw [hmul.deriv, benchmarkSolution_def]
  ring

/-- Second spatial derivative of `benchmarkSolution`:
$\partial_x^2 \phi(x, t) = -\pi^2 \phi(x, t)$. -/
theorem benchmarkSolution_iteratedDeriv_two (κ x t : ℝ) :
    iteratedDeriv 2 (fun u ↦ benchmarkSolution κ u t) x =
      -(Real.pi ^ 2) * benchmarkSolution κ x t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_benchmarkSolution_space,
    deriv_cos_mul_exp_space]

/-- The analytical benchmark solution satisfies the homogeneous one-dimensional diffusion equation
$\partial_t \phi = \kappa \partial_x^2 \phi$. -/
theorem benchmarkSolution_pde (κ x t : ℝ) :
    deriv (fun τ ↦ benchmarkSolution κ x τ) t =
      κ * iteratedDeriv 2 (fun u ↦ benchmarkSolution κ u t) x := by
  rw [(hasDerivAt_benchmarkSolution_time κ x t).deriv,
    benchmarkSolution_iteratedDeriv_two]
  ring

/-- The analytical benchmark solution satisfies `IsDiffusionPDESolution κ 0`. -/
theorem benchmarkSolution_isDiffusionPDESolution (κ : ℝ) :
    IsDiffusionPDESolution κ 0 (benchmarkSolution κ) :=
  isDiffusionPDESolution_sin_exp κ

private theorem iteratedDeriv_two_step (n : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv (n + 2) f = iteratedDeriv 2 (iteratedDeriv n f) := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]

/-- Fourth spatial derivative of `benchmarkSolution`:
$\partial_x^4 \phi(x, t) = \pi^4 \phi(x, t)$. -/
theorem benchmarkSolution_iteratedDeriv_four (κ x t : ℝ) :
    iteratedDeriv 4 (fun u ↦ benchmarkSolution κ u t) x =
      Real.pi ^ 4 * benchmarkSolution κ x t := by
  have h2 : iteratedDeriv 2 (fun u ↦ benchmarkSolution κ u t) =
      fun u ↦ -(Real.pi ^ 2) * benchmarkSolution κ u t := by
    ext u
    exact benchmarkSolution_iteratedDeriv_two κ u t
  change iteratedDeriv (2 + 2) (fun u ↦ benchmarkSolution κ u t) x = _
  rw [iteratedDeriv_two_step, h2, iteratedDeriv_const_mul_field,
    benchmarkSolution_iteratedDeriv_two]
  ring

/-- Sixth spatial derivative of `benchmarkSolution`:
$\partial_x^6 \phi(x, t) = -\pi^6 \phi(x, t)$. -/
theorem benchmarkSolution_iteratedDeriv_six (κ x t : ℝ) :
    iteratedDeriv 6 (fun u ↦ benchmarkSolution κ u t) x =
      -(Real.pi ^ 6) * benchmarkSolution κ x t := by
  have h4 : iteratedDeriv 4 (fun u ↦ benchmarkSolution κ u t) =
      fun u ↦ Real.pi ^ 4 * benchmarkSolution κ u t := by
    ext u
    exact benchmarkSolution_iteratedDeriv_four κ u t
  change iteratedDeriv (4 + 2) (fun u ↦ benchmarkSolution κ u t) x = _
  rw [iteratedDeriv_two_step, h4, iteratedDeriv_const_mul_field,
    benchmarkSolution_iteratedDeriv_two]
  ring

/-- Non-degeneracy witness: the analytical benchmark solution is strictly positive at the
midpoint $x = 1/2$ for every diffusivity $\kappa$ and time $t$. -/
theorem benchmarkSolution_half_pos (κ t : ℝ) :
    0 < benchmarkSolution κ (1 / 2) t := by
  rw [benchmarkSolution_def]
  have hsin : Real.sin (Real.pi * (1 / 2)) = 1 := by
    rw [mul_one_div, Real.sin_pi_div_two]
  rw [hsin, one_mul]
  exact Real.exp_pos _

/-! ### Discrete root-mean-square error and convergence rate -/

/-- Discrete root-mean-square error (`RMSE`) between numerical values `φ` and reference values
`φExact` over the $N$ grid indices $j \in \{1, \dots, N\}$. -/
noncomputable def rmse (N : ℕ) (φ φExact : ℤ → ℝ) : ℝ :=
  Real.sqrt ((∑ j ∈ Finset.Icc (1 : ℤ) (N : ℤ), (φ j - φExact j) ^ 2) / (N : ℝ))

/-- Definitional unfolding of `rmse`. -/
theorem rmse_def (N : ℕ) (φ φExact : ℤ → ℝ) :
    rmse N φ φExact =
      Real.sqrt ((∑ j ∈ Finset.Icc (1 : ℤ) (N : ℤ), (φ j - φExact j) ^ 2) / (N : ℝ)) :=
  rfl

/-- Bridges `rmse N φ φExact` to the reusable `NumericalAnalysis.rootMeanSquareError` over
`Fin N` (reindexing $k \in \{0, \dots, N - 1\}$ to $j = k + 1 \in \{1, \dots, N\}$). -/
theorem rmse_eq_rootMeanSquareError (N : ℕ) (φ φExact : ℤ → ℝ) :
    rmse N φ φExact =
      rootMeanSquareError (fun k : Fin N ↦ φ ((k : ℤ) + 1))
        (fun k : Fin N ↦ φExact ((k : ℤ) + 1)) := by
  rw [rmse_def, rootMeanSquareError_def, Fintype.card_fin]
  congr 2
  refine (Finset.sum_bij (fun (k : Fin N) _ ↦ ((k : ℤ) + 1)) ?_ ?_ ?_ ?_).symm
  · intro k _
    rw [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ hk
    exact Fin.ext (by omega)
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨⟨(j - 1).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  · intro k _
    rfl

/-- The discrete root-mean-square error is nonnegative. -/
theorem rmse_nonneg (N : ℕ) (φ φExact : ℤ → ℝ) :
    0 ≤ rmse N φ φExact :=
  Real.sqrt_nonneg _

/-- The discrete root-mean-square error is symmetric in its two grid functions. -/
theorem rmse_symm (N : ℕ) (φ φExact : ℤ → ℝ) :
    rmse N φ φExact = rmse N φExact φ := by
  rw [rmse_eq_rootMeanSquareError, rmse_eq_rootMeanSquareError, rootMeanSquareError_comm]

/-- The discrete root-mean-square error vanishes when the numerical and exact solutions agree on
all grid indices $j \in \{1, \dots, N\}$. -/
theorem rmse_eq_zero_of_eq (N : ℕ) (φ φExact : ℤ → ℝ)
    (h : ∀ j ∈ Finset.Icc (1 : ℤ) (N : ℤ), φ j = φExact j) :
    rmse N φ φExact = 0 := by
  rw [rmse_eq_rootMeanSquareError]
  have hfun : (fun k : Fin N ↦ φ ((k : ℤ) + 1)) = (fun k : Fin N ↦ φExact ((k : ℤ) + 1)) := by
    ext k
    exact h ((k : ℤ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [hfun, rootMeanSquareError_self]

/-- The discrete root-mean-square error is strictly positive when $N > 0$ and the two grid
functions disagree at some index $j \in \{1, \dots, N\}$. -/
theorem rmse_pos_of_ne (N : ℕ) (φ φExact : ℤ → ℝ) (hN : 0 < N)
    (j : ℤ) (hj : j ∈ Finset.Icc (1 : ℤ) (N : ℤ)) (hne : φ j ≠ φExact j) :
    0 < rmse N φ φExact := by
  rw [rmse_def, Real.sqrt_pos]
  have hterm : 0 < (φ j - φExact j) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hsum : 0 < ∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ), (φ k - φExact k) ^ 2 :=
    lt_of_lt_of_le hterm
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg (φ k - φExact k)) hj)
  exact div_pos hsum (Nat.cast_pos.mpr hN)

/-- Uniform pointwise error bound: if $|\phi_j - \phi_j^*| \le M$ for all
$j \in \{1, \dots, N\}$ with $M \ge 0$ and $N > 0$, then `rmse N φ φExact ≤ M`. -/
theorem rmse_le_of_abs_le (N : ℕ) (φ φExact : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hN : 0 < N)
    (h : ∀ j ∈ Finset.Icc (1 : ℤ) (N : ℤ), |φ j - φExact j| ≤ M) :
    rmse N φ φExact ≤ M := by
  rw [rmse_eq_rootMeanSquareError]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine rootMeanSquareError_le_of_forall_abs_sub_le hM fun k ↦ ?_
  exact h ((k : ℤ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Empirical grid-halving convergence rate $C_R = \log(e_{\Delta x} / e_{\Delta x / 2}) / \log 2$
computed from errors at spacing $\Delta x$ and $\Delta x / 2$. -/
noncomputable def convergenceRate (eCoarse eFine : ℝ) : ℝ :=
  Real.log (eCoarse / eFine) / Real.log 2

/-- Definitional unfolding of `convergenceRate`. -/
theorem convergenceRate_def (eCoarse eFine : ℝ) :
    convergenceRate eCoarse eFine = Real.log (eCoarse / eFine) / Real.log 2 :=
  rfl

/-- Exact recovery of convergence order $p$: if $e_{\Delta x} = C \Delta x^p$ and
$e_{\Delta x / 2} = C (\Delta x / 2)^p$ with $C > 0$ and $\Delta x > 0$, then
`convergenceRate eCoarse eFine = p`. -/
theorem convergenceRate_pow_exact {C dx p eCoarse eFine : ℝ}
    (hC : 0 < C) (hdx : 0 < dx)
    (hCoarse : eCoarse = C * dx ^ p) (hFine : eFine = C * (dx / 2) ^ p) :
    convergenceRate eCoarse eFine = p := by
  rw [convergenceRate_def, hCoarse, hFine]
  have hratio : C * dx ^ p / (C * (dx / 2) ^ p) = (2 : ℝ) ^ p := by
    rw [Real.div_rpow hdx.le (by positivity : (0 : ℝ) ≤ 2)]
    have hdxp : dx ^ p ≠ 0 := (Real.rpow_pos_of_pos hdx p).ne'
    have h2p : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
    have hCne : C ≠ 0 := hC.ne'
    field_simp
  rw [hratio, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  field_simp

/-- Asymptotic convergence rate: if an error function $e(\Delta x)$ satisfies
$e(\Delta x) / \Delta x^p \to C > 0$ as $\Delta x \to 0^+$, then the grid-halving convergence
rate $C_R(\Delta x) = \log(e(\Delta x) / e(\Delta x / 2)) / \log 2$ converges to $p$ as
$\Delta x \to 0^+$. -/
theorem tendsto_convergenceRate_of_isEquivalent {e : ℝ → ℝ} {C p : ℝ} (hC : 0 < C)
    (he : Tendsto (fun dx ↦ e dx / dx ^ p) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun dx ↦ convergenceRate (e dx) (e (dx / 2))) (𝓝[>] 0) (𝓝 p) := by
  have hhalf_map : Tendsto (fun dx : ℝ ↦ dx / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun dx : ℝ ↦ dx / 2) (𝓝 0) (𝓝 (0 / 2)) :=
        (continuous_id.div_const 2).tendsto 0
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with dx hdx
      exact half_pos hdx
  have heHalf : Tendsto (fun dx ↦ e (dx / 2) / (dx / 2) ^ p) (𝓝[>] 0) (𝓝 C) :=
    he.comp hhalf_map
  have hdivC : Tendsto (fun dx ↦ (e dx / dx ^ p) / (e (dx / 2) / (dx / 2) ^ p))
      (𝓝[>] 0) (𝓝 (C / C)) :=
    he.div heHalf hC.ne'
  rw [div_self hC.ne'] at hdivC
  have hratio : Tendsto (fun dx ↦ e dx / e (dx / 2)) (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ p)) := by
    have hmul : Tendsto
        (fun dx ↦ (2 : ℝ) ^ p * ((e dx / dx ^ p) / (e (dx / 2) / (dx / 2) ^ p)))
        (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ p * 1)) :=
      hdivC.const_mul ((2 : ℝ) ^ p)
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with dx hdx
    have hdx_pos : 0 < dx := hdx
    have hdxp : dx ^ p ≠ 0 := (Real.rpow_pos_of_pos hdx_pos p).ne'
    have h2p : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
    rw [Real.div_rpow hdx_pos.le (by positivity : (0 : ℝ) ≤ 2)]
    field_simp
  have hlog : Tendsto (fun dx ↦ Real.log (e dx / e (dx / 2)))
      (𝓝[>] 0) (𝓝 (Real.log ((2 : ℝ) ^ p))) :=
    (Real.continuousAt_log (Real.rpow_pos_of_pos (by norm_num) p).ne').tendsto.comp hratio
  have hrate : Tendsto (fun dx ↦ Real.log (e dx / e (dx / 2)) / Real.log 2)
      (𝓝[>] 0) (𝓝 (Real.log ((2 : ℝ) ^ p) / Real.log 2)) :=
    hlog.div_const (Real.log 2)
  have htarget : Real.log ((2 : ℝ) ^ p) / Real.log 2 = p := by
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    field_simp
  simpa [convergenceRate, htarget] using hrate

/-! ### Certified sixth-order parameter brackets for Tables 1 and 2 -/

/-- Existence of an exact physical sixth-order solution `(ω₀, s₁, s₂) ∈ (0, 1) × (0, 2) × (0, 2)`
at mesh Fourier number `ε` lying within tolerance `tol` of the tabulated values
`(w0Approx, s1Approx, s2Approx)`. -/
def IsSixthOrderTableRow (ε w0Approx s1Approx s2Approx tol : ℝ) : Prop :=
  ∃ ω₀ s₁ s₂ : ℝ,
    0 < ω₀ ∧ ω₀ < 1 ∧ 0 < s₁ ∧ s₁ < 2 ∧ 0 < s₂ ∧ s₂ < 2 ∧
    meshFourier ω₀ s₁ = ε ∧
    fourthOrderResidual ω₀ s₁ s₂ ε = 0 ∧
    sixthOrderResidual ω₀ s₁ s₂ ε = 0 ∧
    |ω₀ - w0Approx| < tol ∧ |s₁ - s1Approx| < tol ∧ |s₂ - s2Approx| < tol

/-- Every certified sixth-order row admits physical parameters whose amplification polynomial
`ampCharPoly` is unconditionally stable across all spatial wavenumbers `θ : ℝ`. -/
theorem IsSixthOrderTableRow.ampCharPoly_root_norm_le_one
    {ε w0Approx s1Approx s2Approx tol : ℝ}
    (h : IsSixthOrderTableRow ε w0Approx s1Approx s2Approx tol) :
    ∃ ω₀ s₁ s₂ : ℝ,
      0 < ω₀ ∧ ω₀ < 1 ∧ 0 < s₁ ∧ s₁ < 2 ∧ 0 < s₂ ∧ s₂ < 2 ∧
      meshFourier ω₀ s₁ = ε ∧
      fourthOrderResidual ω₀ s₁ s₂ ε = 0 ∧
      sixthOrderResidual ω₀ s₁ s₂ ε = 0 ∧
      ∀ θ : ℝ, ∀ μ : ℂ, Polynomial.aeval μ (ampCharPoly ω₀ s₁ s₂ θ) = 0 → ‖μ‖ ≤ 1 := by
  obtain ⟨ω₀, s₁, s₂, hω₀, hω₀', hs₁, hs₁', hs₂, hs₂', hε, h4, h6, _⟩ := h
  exact ⟨ω₀, s₁, s₂, hω₀, hω₀', hs₁, hs₁', hs₂, hs₂', hε, h4, h6,
    fun θ μ hμ ↦ Papers.arxiv_2012_10678.ampCharPoly_root_norm_le_one
      hω₀ hω₀' hs₁ hs₁' hs₂ hs₂' θ hμ⟩

/-- Every certified sixth-order row achieves sixth-order spatial local truncation error `O(dx^6)`
on the Section 5 analytical benchmark solution `benchmarkSolution κ` for `κ > 0`. -/
theorem IsSixthOrderTableRow.benchmark_truncationError_isBigO_pow_six
    {ε w0Approx s1Approx s2Approx tol κ : ℝ} (hκ : 0 < κ)
    (h : IsSixthOrderTableRow ε w0Approx s1Approx s2Approx tol) :
    ∃ ω₀ s₁ s₂ : ℝ,
      0 < ω₀ ∧ ω₀ < 1 ∧ 0 < s₁ ∧ s₁ < 2 ∧ 0 < s₂ ∧ s₂ < 2 ∧
      meshFourier ω₀ s₁ = ε ∧
      ∀ x t : ℝ,
        (fun dx : ℝ ↦ truncationError ω₀ s₁ s₂ 0 (benchmarkSolution κ) x t dx (ε * dx ^ 2 / κ))
          =O[𝓝 0] (fun dx : ℝ ↦ dx ^ 6) := by
  obtain ⟨ω₀, s₁, s₂, hω₀, hω₀', hs₁, hs₁', hs₂, hs₂', hε, h4, h6, _⟩ := h
  exact ⟨ω₀, s₁, s₂, hω₀, hω₀', hs₁, hs₁', hs₂, hs₂', hε, fun x t ↦
    truncationError_isBigO_pow_six hκ hω₀' hs₁ hs₁' hs₂ hε.symm h4 h6
      (benchmarkSolution_isDiffusionPDESolution κ) x t⟩

private lemma sixthOrder_of_cubic_eq_table {ε s₁ : ℝ} (hs₁_pos : 0 < s₁) (hs₁_lt : s₁ < 2)
    (hden : (1 + 10 * ε) ^ 2 * s₁ - 20 * ε * (1 + 6 * ε) ≠ 0)
    (hcub : sixthOrderCubic ε s₁ = 0) :
    let ω₀ := 1 - 2 * s₁ * ε / (2 - s₁)
    let s₂ := (20 * ε * (1 + 6 * ε) * s₁ - 240 * ε ^ 2) /
      ((1 + 10 * ε) ^ 2 * s₁ - 20 * ε * (1 + 6 * ε))
    meshFourier ω₀ s₁ = ε ∧
    fourthOrderResidual ω₀ s₁ s₂ ε = 0 ∧
    sixthOrderResidual ω₀ s₁ s₂ ε = 0 := by
  dsimp only
  set ω₀ : ℝ := 1 - 2 * s₁ * ε / (2 - s₁)
  set num_s₂ : ℝ := 20 * ε * (1 + 6 * ε) * s₁ - 240 * ε ^ 2
  set den_s₂ : ℝ := (1 + 10 * ε) ^ 2 * s₁ - 20 * ε * (1 + 6 * ε)
  set s₂ : ℝ := num_s₂ / den_s₂
  have h2s₁ : 2 - s₁ ≠ 0 := sub_ne_zero.mpr hs₁_lt.ne'
  have hm : meshFourier ω₀ s₁ = ε := by
    rw [meshFourier_def]; simp only [ω₀]; field_simp [hs₁_pos.ne', h2s₁]; ring
  have hr4 : fourthOrderResidual ω₀ s₁ s₂ ε = 0 := by
    have h4 : 12 * (2 - s₁) * fourthOrderResidual ω₀ s₁ s₂ ε =
        ((2 - s₁) * s₁ - 6 * (2 - s₁ - 2 * s₁ * ε) + (2 - s₁) * (6 * s₁ - 12) * ε) * s₂ +
          (2 - s₁) * (12 - 6 * s₁ - 12 * s₁ * ε) := by
      rw [fourthOrderResidual_def]; simp only [ω₀]; field_simp [h2s₁]; ring
    have hlin : 12 * (2 - s₁) * den_s₂ * fourthOrderResidual ω₀ s₁ s₂ ε = sixthOrderCubic ε s₁ := by
      rw [mul_assoc, mul_comm den_s₂, ← mul_assoc, h4, sixthOrderCubic_def]
      change (((2 - s₁) * s₁ - 6 * (2 - s₁ - 2 * s₁ * ε) + (2 - s₁) * (6 * s₁ - 12) * ε) *
          (num_s₂ / den_s₂) + (2 - s₁) * (12 - 6 * s₁ - 12 * s₁ * ε)) * den_s₂ = _
      field_simp [hden]; ring
    rw [hcub] at hlin
    exact (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) h2s₁) hden)
  have hr6 : sixthOrderResidual ω₀ s₁ s₂ ε = 0 := by
    have hcomb :
        240 * sixthOrderResidual ω₀ s₁ s₂ ε + 20 * (6 * ε - 1) * fourthOrderResidual ω₀ s₁ s₂ ε =
          num_s₂ - den_s₂ * s₂ := by
      rw [sixthOrderResidual_def, fourthOrderResidual_def]; simp only [num_s₂, den_s₂]; ring
    rw [hr4, mul_zero, add_zero] at hcomb
    have hnum_zero : num_s₂ - den_s₂ * s₂ = 0 := by simp only [s₂, mul_div_cancel₀ _ hden, sub_self]
    rw [hnum_zero] at hcomb; linarith
  exact ⟨hm, hr4, hr6⟩

private lemma linear_strict_bounds_on_Ioo {f : ℝ → ℝ} (hlin : ∀ x y t : ℝ, x < y → f t =
    ((y - t) * f x + (t - x) * f y) / (y - x))
    {lo hi t A B : ℝ} (hlo : lo < t) (ht : t < hi)
    (hloA : A < f lo) (hhiA : A < f hi) (hloB : f lo < B) (hhiB : f hi < B) :
    A < f t ∧ f t < B := by
  have h1 : 0 < hi - t := sub_pos.mpr ht
  have h2 : 0 < t - lo := sub_pos.mpr hlo
  have hdiff : 0 < hi - lo := sub_pos.mpr (hlo.trans ht)
  rw [hlin lo hi t (hlo.trans ht)]
  constructor
  · rw [lt_div_iff₀ hdiff]
    have hcomb : A * (hi - lo) = (hi - t) * A + (t - lo) * A := by ring
    rw [hcomb]
    exact add_lt_add (mul_lt_mul_of_pos_left hloA h1) (mul_lt_mul_of_pos_left hhiA h2)
  · rw [div_lt_iff₀ hdiff]
    have hcomb : B * (hi - lo) = (hi - t) * B + (t - lo) * B := by ring
    rw [hcomb]
    exact add_lt_add (mul_lt_mul_of_pos_left hloB h1) (mul_lt_mul_of_pos_left hhiB h2)

private lemma table1_row_pos_den {ε w0A s1A s2A lo hi tol : ℝ}
    (hlo_pos : 0 < lo) (hlo_hi : lo ≤ hi) (hhi_lt : hi < 2)
    (hc_lo : sixthOrderCubic ε lo < 0) (hc_hi : 0 < sixthOrderCubic ε hi)
    (hden_lo : 0 < (1 + 10 * ε) ^ 2 * lo - 20 * ε * (1 + 6 * ε))
    (hs1_lo : s1A - tol < lo) (hs1_hi : hi < s1A + tol)
    (hw_lo_lo : -tol * (2 - hi) < (1 - w0A) * (2 - lo) - 2 * lo * ε)
    (hw_hi_lo : -tol * (2 - hi) < (1 - w0A) * (2 - hi) - 2 * hi * ε)
    (hw_lo_hi : (1 - w0A) * (2 - lo) - 2 * lo * ε < tol * (2 - hi))
    (hw_hi_hi : (1 - w0A) * (2 - hi) - 2 * hi * ε < tol * (2 - hi))
    (hs2_lo_lo : ((20 * ε * (1 + 6 * ε) - (1 + 10 * ε) ^ 2 * s2A) * lo +
      (20 * ε * (1 + 6 * ε) * s2A - 240 * ε ^ 2)) >
      -tol * ((1 + 10 * ε) ^ 2 * lo - 20 * ε * (1 + 6 * ε)))
    (hs2_hi_lo : ((20 * ε * (1 + 6 * ε) - (1 + 10 * ε) ^ 2 * s2A) * hi +
      (20 * ε * (1 + 6 * ε) * s2A - 240 * ε ^ 2)) >
      -tol * ((1 + 10 * ε) ^ 2 * lo - 20 * ε * (1 + 6 * ε)))
    (hs2_lo_hi : ((20 * ε * (1 + 6 * ε) - (1 + 10 * ε) ^ 2 * s2A) * lo +
      (20 * ε * (1 + 6 * ε) * s2A - 240 * ε ^ 2)) <
      tol * ((1 + 10 * ε) ^ 2 * lo - 20 * ε * (1 + 6 * ε)))
    (hs2_hi_hi : ((20 * ε * (1 + 6 * ε) - (1 + 10 * ε) ^ 2 * s2A) * hi +
      (20 * ε * (1 + 6 * ε) * s2A - 240 * ε ^ 2)) <
      tol * ((1 + 10 * ε) ^ 2 * lo - 20 * ε * (1 + 6 * ε)))
    (hwA0 : 0 < w0A - tol) (hwA1 : w0A + tol < 1)
    (hs2A0 : 0 < s2A - tol) (hs2A2 : s2A + tol < 2) :
    IsSixthOrderTableRow ε w0A s1A s2A tol := by
  have hcont : Continuous (fun s₁ : ℝ ↦ sixthOrderCubic ε s₁) := by
    simp_rw [sixthOrderCubic_def]; fun_prop
  obtain ⟨s₁, hs₁_mem, hcub⟩ := intermediate_value_Ioo hlo_hi hcont.continuousOn ⟨hc_lo, hc_hi⟩
  have hs₁_pos : 0 < s₁ := hlo_pos.trans hs₁_mem.1
  have hs₁_lt : s₁ < 2 := hs₁_mem.2.trans hhi_lt
  have hden_pos : 0 < (1 + 10 * ε) ^ 2 * s₁ - 20 * ε * (1 + 6 * ε) := by
    have hc_nonneg : 0 ≤ (1 + 10 * ε) ^ 2 := sq_nonneg _
    have hmul : (1 + 10 * ε) ^ 2 * lo ≤ (1 + 10 * ε) ^ 2 * s₁ :=
      mul_le_mul_of_nonneg_left hs₁_mem.1.le hc_nonneg
    linarith
  have h2s₁ : 0 < 2 - s₁ := sub_pos.mpr hs₁_lt
  have htol_pos : 0 < tol := by linarith [hs₁_mem.1, hs₁_mem.2]
  set ω₀ : ℝ := 1 - 2 * s₁ * ε / (2 - s₁)
  set num_s₂ : ℝ := 20 * ε * (1 + 6 * ε) * s₁ - 240 * ε ^ 2
  set den_s₂ : ℝ := (1 + 10 * ε) ^ 2 * s₁ - 20 * ε * (1 + 6 * ε)
  set s₂ : ℝ := num_s₂ / den_s₂
  set W : ℝ → ℝ := fun t ↦ (1 - w0A) * (2 - t) - 2 * t * ε
  have hW_lin : ∀ x y t : ℝ, x < y → W t = ((y - t) * W x + (t - x) * W y) / (y - x) := by
    intro x y t hxy
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
    dsimp only [W]; field_simp [hne]; ring
  have hW_bounds := linear_strict_bounds_on_Ioo hW_lin hs₁_mem.1 hs₁_mem.2
    hw_lo_lo hw_hi_lo hw_lo_hi hw_hi_hi
  have hw_abs : |ω₀ - w0A| < tol := by
    have hw_diff : ω₀ - w0A = W s₁ / (2 - s₁) := by
      simp only [ω₀, W]; field_simp [h2s₁.ne']; ring
    have h2le : tol * (2 - hi) ≤ tol * (2 - s₁) :=
      mul_le_mul_of_nonneg_left (by linarith [hs₁_mem.2]) htol_pos.le
    rw [hw_diff, abs_div, abs_of_pos h2s₁, div_lt_iff₀ h2s₁, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hs1_abs : |s₁ - s1A| < tol := abs_lt.mpr ⟨by linarith [hs₁_mem.1], by linarith [hs₁_mem.2]⟩
  set L : ℝ → ℝ := fun t ↦
    (20 * ε * (1 + 6 * ε) - (1 + 10 * ε) ^ 2 * s2A) * t +
      (20 * ε * (1 + 6 * ε) * s2A - 240 * ε ^ 2)
  have hL_lin : ∀ x y t : ℝ, x < y → L t = ((y - t) * L x + (t - x) * L y) / (y - x) := by
    intro x y t hxy
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
    dsimp only [L]; field_simp [hne]; ring
  have hL_bounds := linear_strict_bounds_on_Ioo hL_lin hs₁_mem.1 hs₁_mem.2
    hs2_lo_lo hs2_hi_lo hs2_lo_hi hs2_hi_hi
  have hs2_abs : |s₂ - s2A| < tol := by
    have hs2_diff : s₂ - s2A = L s₁ / den_s₂ := by
      rw [eq_div_iff hden_pos.ne', sub_mul]
      change (num_s₂ / den_s₂) * den_s₂ - s2A * den_s₂ = L s₁
      rw [div_mul_cancel₀ _ hden_pos.ne']
      dsimp only [num_s₂, den_s₂, L]; ring
    have hden_le : (1 + 10 * ε) ^ 2 * lo - 20 * ε * (1 + 6 * ε) ≤ den_s₂ := by
      have hc_nonneg : 0 ≤ (1 + 10 * ε) ^ 2 := sq_nonneg _
      have hmul : (1 + 10 * ε) ^ 2 * lo ≤ (1 + 10 * ε) ^ 2 * s₁ :=
        mul_le_mul_of_nonneg_left hs₁_mem.1.le hc_nonneg
      dsimp only [den_s₂]; linarith
    have htol_den : tol * ((1 + 10 * ε) ^ 2 * lo - 20 * ε * (1 + 6 * ε)) ≤ tol * den_s₂ :=
      mul_le_mul_of_nonneg_left hden_le htol_pos.le
    rw [hs2_diff, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos, abs_lt]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hm, hr4, hr6⟩ := sixthOrder_of_cubic_eq_table hs₁_pos hs₁_lt hden_pos.ne' hcub
  refine ⟨ω₀, s₁, s₂, ?_, ?_, hs₁_pos, hs₁_lt, ?_, ?_, hm, hr4, hr6, hw_abs, hs1_abs, hs2_abs⟩
  · linarith [(abs_lt.mp hw_abs).1]
  · linarith [(abs_lt.mp hw_abs).2]
  · linarith [(abs_lt.mp hs2_abs).1]
  · linarith [(abs_lt.mp hs2_abs).2]

private lemma table1_row_neg_den {ε w0A s1A s2A lo hi tol : ℝ}
    (hlo_pos : 0 < lo) (hlo_hi : lo ≤ hi) (hhi_lt : hi < 2)
    (hc_lo : sixthOrderCubic ε lo < 0) (hc_hi : 0 < sixthOrderCubic ε hi)
    (hden_hi : (1 + 10 * ε) ^ 2 * hi - 20 * ε * (1 + 6 * ε) < 0)
    (hs1_lo : s1A - tol < lo) (hs1_hi : hi < s1A + tol)
    (hw_lo_lo : -tol * (2 - hi) < (1 - w0A) * (2 - lo) - 2 * lo * ε)
    (hw_hi_lo : -tol * (2 - hi) < (1 - w0A) * (2 - hi) - 2 * hi * ε)
    (hw_lo_hi : (1 - w0A) * (2 - lo) - 2 * lo * ε < tol * (2 - hi))
    (hw_hi_hi : (1 - w0A) * (2 - hi) - 2 * hi * ε < tol * (2 - hi))
    (hs2_lo_lo : ((20 * ε * (1 + 6 * ε) - (1 + 10 * ε) ^ 2 * s2A) * lo +
      (20 * ε * (1 + 6 * ε) * s2A - 240 * ε ^ 2)) >
      tol * ((1 + 10 * ε) ^ 2 * hi - 20 * ε * (1 + 6 * ε)))
    (hs2_hi_lo : ((20 * ε * (1 + 6 * ε) - (1 + 10 * ε) ^ 2 * s2A) * hi +
      (20 * ε * (1 + 6 * ε) * s2A - 240 * ε ^ 2)) >
      tol * ((1 + 10 * ε) ^ 2 * hi - 20 * ε * (1 + 6 * ε)))
    (hs2_lo_hi : ((20 * ε * (1 + 6 * ε) - (1 + 10 * ε) ^ 2 * s2A) * lo +
      (20 * ε * (1 + 6 * ε) * s2A - 240 * ε ^ 2)) <
      -tol * ((1 + 10 * ε) ^ 2 * hi - 20 * ε * (1 + 6 * ε)))
    (hs2_hi_hi : ((20 * ε * (1 + 6 * ε) - (1 + 10 * ε) ^ 2 * s2A) * hi +
      (20 * ε * (1 + 6 * ε) * s2A - 240 * ε ^ 2)) <
      -tol * ((1 + 10 * ε) ^ 2 * hi - 20 * ε * (1 + 6 * ε)))
    (hwA0 : 0 < w0A - tol) (hwA1 : w0A + tol < 1)
    (hs2A0 : 0 < s2A - tol) (hs2A2 : s2A + tol < 2) :
    IsSixthOrderTableRow ε w0A s1A s2A tol := by
  have hcont : Continuous (fun s₁ : ℝ ↦ sixthOrderCubic ε s₁) := by
    simp_rw [sixthOrderCubic_def]; fun_prop
  obtain ⟨s₁, hs₁_mem, hcub⟩ := intermediate_value_Ioo hlo_hi hcont.continuousOn ⟨hc_lo, hc_hi⟩
  have hs₁_pos : 0 < s₁ := hlo_pos.trans hs₁_mem.1
  have hs₁_lt : s₁ < 2 := hs₁_mem.2.trans hhi_lt
  have hden_neg : (1 + 10 * ε) ^ 2 * s₁ - 20 * ε * (1 + 6 * ε) < 0 := by
    have hc_nonneg : 0 ≤ (1 + 10 * ε) ^ 2 := sq_nonneg _
    have hmul : (1 + 10 * ε) ^ 2 * s₁ ≤ (1 + 10 * ε) ^ 2 * hi :=
      mul_le_mul_of_nonneg_left hs₁_mem.2.le hc_nonneg
    linarith
  have h2s₁ : 0 < 2 - s₁ := sub_pos.mpr hs₁_lt
  have htol_pos : 0 < tol := by linarith [hs₁_mem.1, hs₁_mem.2]
  set ω₀ : ℝ := 1 - 2 * s₁ * ε / (2 - s₁)
  set num_s₂ : ℝ := 20 * ε * (1 + 6 * ε) * s₁ - 240 * ε ^ 2
  set den_s₂ : ℝ := (1 + 10 * ε) ^ 2 * s₁ - 20 * ε * (1 + 6 * ε)
  set s₂ : ℝ := num_s₂ / den_s₂
  set W : ℝ → ℝ := fun t ↦ (1 - w0A) * (2 - t) - 2 * t * ε
  have hW_lin : ∀ x y t : ℝ, x < y → W t = ((y - t) * W x + (t - x) * W y) / (y - x) := by
    intro x y t hxy
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
    dsimp only [W]; field_simp [hne]; ring
  have hW_bounds := linear_strict_bounds_on_Ioo hW_lin hs₁_mem.1 hs₁_mem.2
    hw_lo_lo hw_hi_lo hw_lo_hi hw_hi_hi
  have hw_abs : |ω₀ - w0A| < tol := by
    have hw_diff : ω₀ - w0A = W s₁ / (2 - s₁) := by
      simp only [ω₀, W]; field_simp [h2s₁.ne']; ring
    have h2le : tol * (2 - hi) ≤ tol * (2 - s₁) :=
      mul_le_mul_of_nonneg_left (by linarith [hs₁_mem.2]) htol_pos.le
    rw [hw_diff, abs_div, abs_of_pos h2s₁, div_lt_iff₀ h2s₁, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hs1_abs : |s₁ - s1A| < tol := abs_lt.mpr ⟨by linarith [hs₁_mem.1], by linarith [hs₁_mem.2]⟩
  set L : ℝ → ℝ := fun t ↦
    (20 * ε * (1 + 6 * ε) - (1 + 10 * ε) ^ 2 * s2A) * t +
      (20 * ε * (1 + 6 * ε) * s2A - 240 * ε ^ 2)
  have hL_lin : ∀ x y t : ℝ, x < y → L t = ((y - t) * L x + (t - x) * L y) / (y - x) := by
    intro x y t hxy
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
    dsimp only [L]; field_simp [hne]; ring
  have hL_bounds := linear_strict_bounds_on_Ioo hL_lin hs₁_mem.1 hs₁_mem.2
    hs2_lo_lo hs2_hi_lo hs2_lo_hi hs2_hi_hi
  have hs2_abs : |s₂ - s2A| < tol := by
    have hs2_diff : s₂ - s2A = L s₁ / den_s₂ := by
      rw [eq_div_iff hden_neg.ne, sub_mul]
      change (num_s₂ / den_s₂) * den_s₂ - s2A * den_s₂ = L s₁
      rw [div_mul_cancel₀ _ hden_neg.ne]
      dsimp only [num_s₂, den_s₂, L]; ring
    have hden_ge : den_s₂ ≤ (1 + 10 * ε) ^ 2 * hi - 20 * ε * (1 + 6 * ε) := by
      have hc_nonneg : 0 ≤ (1 + 10 * ε) ^ 2 := sq_nonneg _
      have hmul : (1 + 10 * ε) ^ 2 * s₁ ≤ (1 + 10 * ε) ^ 2 * hi :=
        mul_le_mul_of_nonneg_left hs₁_mem.2.le hc_nonneg
      dsimp only [den_s₂]; linarith
    have hneg_pos : 0 < -den_s₂ := neg_pos.mpr hden_neg
    have htol_den : tol * (-((1 + 10 * ε) ^ 2 * hi - 20 * ε * (1 + 6 * ε))) ≤ tol * (-den_s₂) :=
      mul_le_mul_of_nonneg_left (by linarith) htol_pos.le
    rw [hs2_diff, abs_div, abs_of_neg hden_neg, div_lt_iff₀ hneg_pos, abs_lt]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hm, hr4, hr6⟩ := sixthOrder_of_cubic_eq_table hs₁_pos hs₁_lt hden_neg.ne hcub
  refine ⟨ω₀, s₁, s₂, ?_, ?_, hs₁_pos, hs₁_lt, ?_, ?_, hm, hr4, hr6, hw_abs, hs1_abs, hs2_abs⟩
  · linarith [(abs_lt.mp hw_abs).1]
  · linarith [(abs_lt.mp hw_abs).2]
  · linarith [(abs_lt.mp hs2_abs).1]
  · linarith [(abs_lt.mp hs2_abs).2]

/-- Certified sixth-order parameter existence for Row 1 of Table 1 (`ε = 0.1`): there exists a
physical solution `(ω₀, s₁, s₂)` within `10⁻¹³` of `(0.8310204592587027, 0.9159290534201945,
1.1450386147380731)`. -/
theorem table1_row_one :
    IsSixthOrderTableRow (1 / 10)
      (8310204592587027 / 10000000000000000)
      (1831858106840389 / 2000000000000000)
      (11450386147380731 / 10000000000000000)
      (1 / 10000000000000) := by
  refine table1_row_pos_den
    (lo := 1831858106840389 / 2000000000000000 - 1 / 100000000000000)
    (hi := 1831858106840389 / 2000000000000000 + 1 / 100000000000000)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [sixthOrderCubic_def]; norm_num
  · rw [sixthOrderCubic_def]; norm_num

/-- Certified sixth-order parameter existence for Row 2 of Table 1 (`ε = 0.15`): within `10⁻¹³`
of `(0.8101626131270389, 0.775103705680168, 1.1476236168426883)`. -/
theorem table1_row_two :
    IsSixthOrderTableRow (3 / 20)
      (8101626131270389 / 10000000000000000)
      (96887963210021 / 125000000000000)
      (11476236168426883 / 10000000000000000)
      (1 / 10000000000000) := by
  refine table1_row_neg_den
    (lo := 96887963210021 / 125000000000000 - 1 / 100000000000000)
    (hi := 96887963210021 / 125000000000000 + 1 / 100000000000000)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [sixthOrderCubic_def]; norm_num
  · rw [sixthOrderCubic_def]; norm_num

/-- Certified sixth-order parameter existence for Row 3 of Table 1 (`ε = 0.175`): within `10⁻¹³`
of `(0.8370678725639358, 0.6352970255557769, 1.1776696173022918)`. -/
theorem table1_row_three :
    IsSixthOrderTableRow (7 / 40)
      (4185339362819679 / 5000000000000000)
      (6352970255557769 / 10000000000000000)
      (5888348086511459 / 5000000000000000)
      (1 / 10000000000000) := by
  refine table1_row_neg_den
    (lo := 6352970255557769 / 10000000000000000 - 1 / 100000000000000)
    (hi := 6352970255557769 / 10000000000000000 + 1 / 100000000000000)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [sixthOrderCubic_def]; norm_num
  · rw [sixthOrderCubic_def]; norm_num

/-- Certified sixth-order parameter existence for Row 4 of Table 1 (`ε = 0.2`): within `10⁻¹³`
of `(0.870066309422671, 0.49037716562528605, 1.2047312964902426)`. -/
theorem table1_row_four :
    IsSixthOrderTableRow (1 / 5)
      (870066309422671 / 1000000000000000)
      (9807543312505721 / 20000000000000000)
      (6023656482451213 / 5000000000000000)
      (1 / 10000000000000) := by
  refine table1_row_neg_den
    (lo := 9807543312505721 / 20000000000000000 - 1 / 100000000000000)
    (hi := 9807543312505721 / 20000000000000000 + 1 / 100000000000000)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [sixthOrderCubic_def]; norm_num
  · rw [sixthOrderCubic_def]; norm_num

/-- Certified sixth-order parameter existence for Row 5 of Table 1 (`ε = 0.24`): within `10⁻¹³`
of `(0.9274277013170459, 0.2626707812024917, 1.2388413217086902)`. -/
theorem table1_row_five :
    IsSixthOrderTableRow (6 / 25)
      (9274277013170459 / 10000000000000000)
      (2626707812024917 / 10000000000000000)
      (6194206608543451 / 5000000000000000)
      (1 / 10000000000000) := by
  refine table1_row_neg_den
    (lo := 2626707812024917 / 10000000000000000 - 1 / 100000000000000)
    (hi := 2626707812024917 / 10000000000000000 + 1 / 100000000000000)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [sixthOrderCubic_def]; norm_num
  · rw [sixthOrderCubic_def]; norm_num

/-! ### Exact parameter families for the fourth-order and second-order tables -/

/-- Rest-particle weight $\omega_0(\epsilon) = 1 - 2\epsilon$ for the $s_1 = 1$ parameter family
used in the fourth-order and second-order numerical test tables. -/
def fourthOrderFamilyW0 (ε : ℝ) : ℝ :=
  1 - 2 * ε

/-- Definitional unfolding of `fourthOrderFamilyW0`. -/
theorem fourthOrderFamilyW0_def (ε : ℝ) :
    fourthOrderFamilyW0 ε = 1 - 2 * ε :=
  rfl

/-- Second-moment relaxation parameter $s_2(\epsilon) = 6(1 - 2\epsilon)/(5 - 6\epsilon)$ for
the exact fourth-order $s_1 = 1$ parameter family. -/
noncomputable def fourthOrderFamilyS2 (ε : ℝ) : ℝ :=
  6 * (1 - 2 * ε) / (5 - 6 * ε)

/-- Definitional unfolding of `fourthOrderFamilyS2`. -/
theorem fourthOrderFamilyS2_def (ε : ℝ) :
    fourthOrderFamilyS2 ε = 6 * (1 - 2 * ε) / (5 - 6 * ε) :=
  rfl

/-- For every mesh Fourier number $\epsilon \in (0, 1/2)$, the weight $\omega_0(\epsilon) =
1 - 2\epsilon$ lies strictly in $(0, 1)$. -/
theorem fourthOrderFamily_mem_unit_interval {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    0 < fourthOrderFamilyW0 ε ∧ fourthOrderFamilyW0 ε < 1 := by
  rw [fourthOrderFamilyW0_def]
  constructor <;> linarith

/-- For every mesh Fourier number $\epsilon \in (0, 1/2)$, the relaxation parameter
$s_2(\epsilon) = 6(1 - 2\epsilon)/(5 - 6\epsilon)$ lies strictly in $(0, 2)$. -/
theorem fourthOrderFamily_s2_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    0 < fourthOrderFamilyS2 ε ∧ fourthOrderFamilyS2 ε < 2 := by
  rw [fourthOrderFamilyS2_def]
  have hden : 0 < 5 - 6 * ε := by linarith
  constructor
  · exact div_pos (by linarith) hden
  · rw [div_lt_iff₀ hden]
    linarith

/-- The $s_1 = 1$ family satisfies `meshFourier (fourthOrderFamilyW0 ε) 1 = ε`. -/
@[simp, grind =]
theorem fourthOrderFamily_fourier (ε : ℝ) :
    meshFourier (fourthOrderFamilyW0 ε) 1 = ε := by
  rw [meshFourier_def, fourthOrderFamilyW0_def]
  ring

/-- For every $\epsilon < 1/2$, the fourth-order parameter family
$(\omega_0(\epsilon), 1, s_2(\epsilon))$ satisfies `fourthOrderResidual = 0`. -/
theorem fourthOrderFamily_fourth_order {ε : ℝ} (hε1 : ε < 1 / 2) :
    fourthOrderResidual (fourthOrderFamilyW0 ε) 1 (fourthOrderFamilyS2 ε) ε = 0 := by
  rw [fourthOrderResidual_def, fourthOrderFamilyW0_def, fourthOrderFamilyS2_def]
  have hden : (5 : ℝ) - 6 * ε ≠ 0 := by linarith
  field_simp
  ring

/-- Exact closed form of the sixth-order accuracy residual on the fourth-order $s_1 = 1$
parameter family: for $\epsilon < 1/2$, the residual equals
$(240\epsilon^3 - 300\epsilon^2 + 56\epsilon - 3) / (120(5 - 6\epsilon))$. -/
theorem fourthOrderFamily_sixth_order_residual {ε : ℝ} (hε1 : ε < 1 / 2) :
    sixthOrderResidual (fourthOrderFamilyW0 ε) 1 (fourthOrderFamilyS2 ε) ε =
      (240 * ε ^ 3 - 300 * ε ^ 2 + 56 * ε - 3) / (120 * (5 - 6 * ε)) := by
  rw [sixthOrderResidual_def, fourthOrderFamilyW0_def, fourthOrderFamilyS2_def]
  have hden : (5 : ℝ) - 6 * ε ≠ 0 := by linarith
  field_simp
  ring

/-- For every $\epsilon < 1/2$, the sixth-order accuracy residual on the fourth-order $s_1 = 1$
parameter family is strictly negative, so this family never attains sixth-order spatial
accuracy. -/
theorem fourthOrderFamily_sixth_order_neg {ε : ℝ} (hε1 : ε < 1 / 2) :
    sixthOrderResidual (fourthOrderFamilyW0 ε) 1 (fourthOrderFamilyS2 ε) ε < 0 := by
  rw [fourthOrderFamily_sixth_order_residual hε1]
  have hden : 0 < 120 * (5 - 6 * ε) := by linarith
  refine div_neg_of_neg_of_pos ?_ hden
  have hpoly : 240 * ε ^ 3 - 300 * ε ^ 2 + 56 * ε - 3 =
      -240 * (ε - 1 / 10) ^ 2 * (1 / 2 - ε) - 132 * (ε - 37 / 330) ^ 2 - 116 / 825 := by
    ring
  rw [hpoly]
  have h1 : 0 ≤ 240 * (ε - 1 / 10) ^ 2 * (1 / 2 - ε) := by positivity
  have h2 : 0 ≤ 132 * (ε - 37 / 330) ^ 2 := by positivity
  linarith

/-- For every $\epsilon < 1/2$, the sixth-order accuracy residual on the fourth-order $s_1 = 1$
parameter family is nonzero. -/
theorem fourthOrderFamily_sixth_order_ne_zero {ε : ℝ} (hε1 : ε < 1 / 2) :
    sixthOrderResidual (fourthOrderFamilyW0 ε) 1 (fourthOrderFamilyS2 ε) ε ≠ 0 :=
  (fourthOrderFamily_sixth_order_neg hε1).ne

/-- Admissibility and fourth-order (non-sixth-order) verification predicate for a parameter
tuple $(\epsilon, \omega_0, 1, s_2)$ in the numerical test tables. -/
def IsFourthOrderParamRow (ε w0 s2 : ℝ) : Prop :=
  (0 < w0 ∧ w0 < 1) ∧ (0 < s2 ∧ s2 < 2) ∧
    meshFourier w0 1 = ε ∧
    fourthOrderResidual w0 1 s2 ε = 0 ∧
    sixthOrderResidual w0 1 s2 ε < 0

/-- Definitional unfolding of `IsFourthOrderParamRow`. -/
@[simp, grind =]
theorem isFourthOrderParamRow_iff (ε w0 s2 : ℝ) :
    IsFourthOrderParamRow ε w0 s2 ↔
      (0 < w0 ∧ w0 < 1) ∧ (0 < s2 ∧ s2 < 2) ∧
        meshFourier w0 1 = ε ∧
        fourthOrderResidual w0 1 s2 ε = 0 ∧
        sixthOrderResidual w0 1 s2 ε < 0 :=
  Iff.rfl

/-- Unconditional von Neumann stability for every fourth-order parameter row. -/
theorem IsFourthOrderParamRow.ampCharPoly_root_norm_le_one {ε w0 s2 : ℝ}
    (h : IsFourthOrderParamRow ε w0 s2) (θ : ℝ) {μ : ℂ}
    (hμ : Polynomial.aeval μ (ampCharPoly w0 1 s2 θ) = 0) : ‖μ‖ ≤ 1 := by
  rcases h with ⟨⟨hw0, hw1⟩, ⟨hs2_0, hs2_2⟩, _⟩
  exact Papers.arxiv_2012_10678.ampCharPoly_root_norm_le_one
    hw0 hw1 one_pos one_lt_two hs2_0 hs2_2 θ hμ

/-- Every fourth-order parameter row achieves `O(dx^4)` local truncation error on the Section 5
benchmark solution `benchmarkSolution κ` for `κ > 0`. -/
theorem IsFourthOrderParamRow.benchmark_truncationError_isBigO_pow_four {ε w0 s2 κ : ℝ}
    (hκ : 0 < κ) (h : IsFourthOrderParamRow ε w0 s2) (x t : ℝ) :
    (fun dx : ℝ ↦ truncationError w0 1 s2 0 (benchmarkSolution κ) x t dx (ε * dx ^ 2 / κ))
      =O[𝓝 0] (fun dx : ℝ ↦ dx ^ 4) := by
  rcases h with ⟨⟨_, hw1⟩, ⟨hs2_0, _⟩, hε, h4, _⟩
  exact truncationError_isBigO_pow_four hκ hw1 one_pos one_lt_two hs2_0 hε.symm h4
    (benchmarkSolution_isDiffusionPDESolution κ) x t

private theorem table3_row_spec {ε w0 s2 : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hw0 : fourthOrderFamilyW0 ε = w0) (hs2 : fourthOrderFamilyS2 ε = s2) :
    IsFourthOrderParamRow ε w0 s2 := by
  subst hw0 hs2
  exact ⟨fourthOrderFamily_mem_unit_interval hε0 hε1,
    fourthOrderFamily_s2_bounds hε0 hε1,
    fourthOrderFamily_fourier ε,
    fourthOrderFamily_fourth_order hε1,
    fourthOrderFamily_sixth_order_neg hε1⟩

/-- Exact verification of the first parameter row $(\epsilon, \omega_0, s_1, s_2) =
(1/10, 4/5, 1, 12/11)$ of the fourth-order test table: admissibility bounds, mesh Fourier
relation, fourth-order condition, and strict negativity of the sixth-order residual. -/
theorem table3_row_one : IsFourthOrderParamRow (1 / 10) (4 / 5) (12 / 11) :=
  table3_row_spec (by norm_num) (by norm_num)
    (by rw [fourthOrderFamilyW0_def]; norm_num)
    (by rw [fourthOrderFamilyS2_def]; norm_num)

/-- Exact verification of the second parameter row $(\epsilon, \omega_0, s_1, s_2) =
(3/20, 7/10, 1, 42/41)$ of the fourth-order test table. -/
theorem table3_row_two : IsFourthOrderParamRow (3 / 20) (7 / 10) (42 / 41) :=
  table3_row_spec (by norm_num) (by norm_num)
    (by rw [fourthOrderFamilyW0_def]; norm_num)
    (by rw [fourthOrderFamilyS2_def]; norm_num)

/-- Exact verification of the third parameter row $(\epsilon, \omega_0, s_1, s_2) =
(7/40, 13/20, 1, 78/79)$ of the fourth-order test table. -/
theorem table3_row_three : IsFourthOrderParamRow (7 / 40) (13 / 20) (78 / 79) :=
  table3_row_spec (by norm_num) (by norm_num)
    (by rw [fourthOrderFamilyW0_def]; norm_num)
    (by rw [fourthOrderFamilyS2_def]; norm_num)

/-- Exact verification of the fourth parameter row $(\epsilon, \omega_0, s_1, s_2) =
(1/5, 3/5, 1, 18/19)$ of the fourth-order test table. -/
theorem table3_row_four : IsFourthOrderParamRow (1 / 5) (3 / 5) (18 / 19) :=
  table3_row_spec (by norm_num) (by norm_num)
    (by rw [fourthOrderFamilyW0_def]; norm_num)
    (by rw [fourthOrderFamilyS2_def]; norm_num)

/-- Exact verification of the fifth parameter row $(\epsilon, \omega_0, s_1, s_2) =
(6/25, 13/25, 1, 78/89)$ of the fourth-order test table. -/
theorem table3_row_five : IsFourthOrderParamRow (6 / 25) (13 / 25) (78 / 89) :=
  table3_row_spec (by norm_num) (by norm_num)
    (by rw [fourthOrderFamilyW0_def]; norm_num)
    (by rw [fourthOrderFamilyS2_def]; norm_num)

/-! ### Exact second-order $s_1 = s_2 = 1$ family and table rows -/

/-- The second-order family $(\omega_0, s_1, s_2) = (1 - 2\epsilon, 1, 1)$ satisfies the mesh
Fourier number relation `meshFourier (fourthOrderFamilyW0 ε) 1 = ε`. -/
theorem secondOrderFamily_fourier (ε : ℝ) :
    meshFourier (fourthOrderFamilyW0 ε) 1 = ε :=
  fourthOrderFamily_fourier ε

/-- Exact fourth-order accuracy residual on the $s_1 = s_2 = 1$ family with
$\omega_0 = 1 - 2\epsilon$: it equals $1/12 - \epsilon/2$. -/
theorem secondOrderFamily_fourth_order_residual (ε : ℝ) :
    fourthOrderResidual (fourthOrderFamilyW0 ε) 1 1 ε = 1 / 12 - ε / 2 := by
  rw [fourthOrderResidual_def, fourthOrderFamilyW0_def]
  ring

/-- The fourth-order accuracy condition on the $s_1 = s_2 = 1$, $\omega_0 = 1 - 2\epsilon$ family
vanishes if and only if $\epsilon = 1/6$. -/
theorem secondOrderFamily_fourth_order_eq_zero_iff (ε : ℝ) :
    fourthOrderResidual (fourthOrderFamilyW0 ε) 1 1 ε = 0 ↔ ε = 1 / 6 := by
  rw [secondOrderFamily_fourth_order_residual]
  constructor <;> intro h <;> linarith

/-- Exact sixth-order accuracy residual on the $s_1 = s_2 = 1$ family with
$\omega_0 = 1 - 2\epsilon$: it equals $1/360 - \epsilon^2 / 6$. -/
theorem secondOrderFamily_sixth_order_residual (ε : ℝ) :
    sixthOrderResidual (fourthOrderFamilyW0 ε) 1 1 ε = 1 / 360 - ε ^ 2 / 6 := by
  rw [sixthOrderResidual_def, fourthOrderFamilyW0_def]
  ring

/-- Admissibility and strictly second-order verification predicate for a parameter tuple
$(\epsilon, \omega_0, 1, 1)$ in the second-order numerical test table. -/
def IsSecondOrderParamRow (ε w0 : ℝ) : Prop :=
  (0 < w0 ∧ w0 < 1) ∧
    meshFourier w0 1 = ε ∧
    fourthOrderResidual w0 1 1 ε ≠ 0

/-- Definitional unfolding of `IsSecondOrderParamRow`. -/
@[simp, grind =]
theorem isSecondOrderParamRow_iff (ε w0 : ℝ) :
    IsSecondOrderParamRow ε w0 ↔
      (0 < w0 ∧ w0 < 1) ∧
        meshFourier w0 1 = ε ∧
        fourthOrderResidual w0 1 1 ε ≠ 0 :=
  Iff.rfl

/-- Unconditional von Neumann stability for every second-order parameter row. -/
theorem IsSecondOrderParamRow.ampCharPoly_root_norm_le_one {ε w0 : ℝ}
    (h : IsSecondOrderParamRow ε w0) (θ : ℝ) {μ : ℂ}
    (hμ : Polynomial.aeval μ (ampCharPoly w0 1 1 θ) = 0) : ‖μ‖ ≤ 1 := by
  rcases h with ⟨⟨hw0, hw1⟩, _⟩
  exact Papers.arxiv_2012_10678.ampCharPoly_root_norm_le_one
    hw0 hw1 one_pos one_lt_two one_pos one_lt_two θ hμ

/-- Every second-order parameter row achieves `O(dx^2)` local truncation error on the Section 5
benchmark solution `benchmarkSolution κ` for `κ > 0`. -/
theorem IsSecondOrderParamRow.benchmark_truncationError_isBigO_sq {ε w0 κ : ℝ}
    (hκ : 0 < κ) (h : IsSecondOrderParamRow ε w0) (x t : ℝ) :
    (fun dx : ℝ ↦ truncationError w0 1 1 0 (benchmarkSolution κ) x t dx (ε * dx ^ 2 / κ))
      =O[𝓝 0] (fun dx : ℝ ↦ dx ^ 2) := by
  rcases h with ⟨⟨_, hw1⟩, hε, _⟩
  exact truncationError_isBigO_sq hκ hw1 one_pos one_lt_two one_pos hε.symm
    (benchmarkSolution_isDiffusionPDESolution κ) x t

private theorem table4_row_spec {ε w0 : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hw0 : fourthOrderFamilyW0 ε = w0) (hεne : ε ≠ 1 / 6) :
    IsSecondOrderParamRow ε w0 := by
  subst hw0
  refine ⟨fourthOrderFamily_mem_unit_interval hε0 hε1,
    secondOrderFamily_fourier ε, ?_⟩
  rw [secondOrderFamily_fourth_order_residual]
  intro h
  apply hεne
  linarith

/-- Exact verification of the first parameter row $(\epsilon, \omega_0, s_1, s_2) =
(1/10, 4/5, 1, 1)$ of the second-order test table: admissibility bounds, mesh Fourier relation,
and non-vanishing of the fourth-order accuracy residual. -/
theorem table4_row_one : IsSecondOrderParamRow (1 / 10) (4 / 5) :=
  table4_row_spec (by norm_num) (by norm_num)
    (by rw [fourthOrderFamilyW0_def]; norm_num) (by norm_num)

/-- Exact verification of the second parameter row $(\epsilon, \omega_0, s_1, s_2) =
(3/20, 7/10, 1, 1)$ of the second-order test table. -/
theorem table4_row_two : IsSecondOrderParamRow (3 / 20) (7 / 10) :=
  table4_row_spec (by norm_num) (by norm_num)
    (by rw [fourthOrderFamilyW0_def]; norm_num) (by norm_num)

/-- Exact verification of the third parameter row $(\epsilon, \omega_0, s_1, s_2) =
(7/40, 13/20, 1, 1)$ of the second-order test table. -/
theorem table4_row_three : IsSecondOrderParamRow (7 / 40) (13 / 20) :=
  table4_row_spec (by norm_num) (by norm_num)
    (by rw [fourthOrderFamilyW0_def]; norm_num) (by norm_num)

/-- Exact verification of the fourth parameter row $(\epsilon, \omega_0, s_1, s_2) =
(1/5, 3/5, 1, 1)$ of the second-order test table. -/
theorem table4_row_four : IsSecondOrderParamRow (1 / 5) (3 / 5) :=
  table4_row_spec (by norm_num) (by norm_num)
    (by rw [fourthOrderFamilyW0_def]; norm_num) (by norm_num)

/-- Exact verification of the fifth parameter row $(\epsilon, \omega_0, s_1, s_2) =
(6/25, 13/25, 1, 1)$ of the second-order test table. -/
theorem table4_row_five : IsSecondOrderParamRow (6 / 25) (13 / 25) :=
  table4_row_spec (by norm_num) (by norm_num)
    (by rw [fourthOrderFamilyW0_def]; norm_num) (by norm_num)

end

end Papers.arxiv_2012_10678
