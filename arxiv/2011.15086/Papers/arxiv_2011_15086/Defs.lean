module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "A randomised trapezoidal
   quadrature", arXiv:2011.15086, https://arxiv.org/abs/2011.15086. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Uniform.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions for Randomised Trapezoidal Quadrature

This module formalizes the foundational definitions and analytic-probabilistic API for Yue Wu,
*A randomised trapezoidal quadrature* (`arXiv:2011.15086v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_15086.gridStep`, `gridNode`, `gridMidpoint`: uniform step size
  $h_N = T / N$, grid nodes $t_j = j h_N$, and subinterval midpoints
  $t_{i+1/2} = (t_i + t_{i+1}) / 2$ on $[0, T]$.
* `Papers.arxiv_2011_15086.exactIntegral`, `partialIntegral`, `stepPartialIntegral`:
  exact integral $I[g] = \int_0^T g(t)\,dt$ and partial integrals $I^n[g] = \int_0^{t_n} g(t)\,dt$
  in $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`).
* `Papers.arxiv_2011_15086.classicalTrapezoidal`, `randomisedTrapezoidal`,
  `stepRandomisedTrapezoidal`: classical trapezoidal rule $Q_h[g]$ and randomised trapezoidal
  rule $RQ_h^{\tau,n}[g]$ along with its step-parameterized form.
* `Papers.arxiv_2011_15086.IsIIDUniformUnit`: predicate asserting that $(\tau_i)_{i=0}^{N-1}$
  is an independent family of $\mathcal{U}(0, 1)$ random variables.
* `Papers.arxiv_2011_15086.HasFracSobolevReg`, `fracSobolevNorm`: fractional Sobolev regularity
  $g \in W^{\sigma,p}(0, T; \mathbb{R}^d)$ for $\sigma \in [1, 2)$ and $p \in [2, \infty)$,
  together with restriction, `sum_mul_le_rpow_mul_rpow`, and `norm_intervalIntegral_le_rpow`.

## Source correspondence

* Grid partition `\label{eqn:partition}` (`main_v3.tex`, Section 1): `gridStep`, `gridNode`,
  `gridMidpoint`.
* Classical trapezoidal quadrature `\label{eqn:trapezoidal}` (`main_v3.tex`, Section 1):
  `classicalTrapezoidal`.
* Fractional Sobolev–Slobodeckij norm (`main_v3.tex`, Section 1, displayed equation for
  $\|g\|_{W^{\sigma,p}(0,T)}$): `HasFracSobolevReg` and `fracSobolevNorm`.
* Randomised trapezoidal quadrature `\label{eqn:random trap}` (`main_v3.tex`, Section 1):
  `randomisedTrapezoidal` and `stepRandomisedTrapezoidal`.

## Formalization Notes

* In `main_v3.tex` (Section 1), the Sobolev–Slobodeckij norm is written for $\sigma \in (1, 2)$
  while Theorems 3.1 and 3.2 include the boundary case $\sigma = 1$ ($W^{1,p}(0, T)$), where the
  Slobodeckij double-integral seminorm is omitted; `HasFracSobolevReg` and `fracSobolevNorm`
  handle both $\sigma = 1$ and $\sigma \in (1, 2)$ uniformly via `if 1 < σ then ... else 0`.
* In `main_v3.tex` (Section 3.2, Theorem 3.3 / `\label{eq4:errRie4}`), the almost-sure convergence
  rate is written with exponent $\frac{1}{2} + \gamma - \epsilon$ (a typographical slip for the
  Sobolev regularity order $\sigma$), and the clause "such that for all $\omega \in A$ and
  $m \ge m_0(\omega)$" is duplicated in the statement.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2011_15086

/-! ### Uniform grid partition on `[0, T]` -/

/-- The uniform mesh step size $h_N = T / N$ on $[0, T]$. -/
@[expose] def gridStep (T : ℝ) (N : ℕ) : ℝ := T / (N : ℝ)

/-- The $i$-th grid node $t_i = i h_N$ of the equidistant partition of $[0, T]$. -/
@[expose] def gridNode (T : ℝ) (N i : ℕ) : ℝ := (i : ℝ) * gridStep T N

/-- The midpoint $t_{i+1/2} = (t_i + t_{i+1}) / 2$ of the $i$-th grid subinterval. -/
@[expose] def gridMidpoint (T : ℝ) (N i : ℕ) : ℝ :=
  (gridNode T N i + gridNode T N (i + 1)) / 2

section GridAPI

variable (T : ℝ) (N i : ℕ)

theorem gridStep_def : gridStep = fun (T : ℝ) (N : ℕ) ↦ T / (N : ℝ) := rfl
theorem gridStep_apply : gridStep T N = T / (N : ℝ) := rfl
theorem gridNode_def : gridNode = fun (T : ℝ) (N i : ℕ) ↦ (i : ℝ) * gridStep T N := rfl
theorem gridNode_apply : gridNode T N i = (i : ℝ) * gridStep T N := rfl

theorem gridMidpoint_def :
    gridMidpoint = fun (T : ℝ) (N i : ℕ) ↦ (gridNode T N i + gridNode T N (i + 1)) / 2 := rfl

theorem gridMidpoint_apply :
    gridMidpoint T N i = (gridNode T N i + gridNode T N (i + 1)) / 2 := rfl

@[simp] theorem gridStep_zero : gridStep 0 N = 0 := by simp [gridStep_apply]

theorem gridStep_nonneg {T : ℝ} (hT : 0 ≤ T) (N : ℕ) : 0 ≤ gridStep T N := by
  rw [gridStep_apply]; positivity

theorem gridStep_pos {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) : 0 < gridStep T N := by
  rw [gridStep_apply]; positivity

theorem mul_gridStep_self {N : ℕ} (hN : N ≠ 0) : (N : ℝ) * gridStep T N = T := by
  rw [gridStep_apply]; exact mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN)

@[simp] theorem gridNode_zero : gridNode T N 0 = 0 := by simp [gridNode_apply]

@[simp] theorem gridNode_self {N : ℕ} (hN : N ≠ 0) : gridNode T N N = T := by
  rw [gridNode_apply]; exact mul_gridStep_self T hN

@[simp] theorem gridNode_succ_sub :
    gridNode T N (i + 1) - gridNode T N i = gridStep T N := by
  simp only [gridNode_apply, Nat.cast_add, Nat.cast_one]; ring

theorem gridNode_le_succ {T : ℝ} (hT : 0 ≤ T) (N i : ℕ) :
    gridNode T N i ≤ gridNode T N (i + 1) := by
  linarith [gridNode_succ_sub T N i, gridStep_nonneg hT N]

theorem gridNode_mono {T : ℝ} (hT : 0 ≤ T) (N : ℕ) {i j : ℕ} (hij : i ≤ j) :
    gridNode T N i ≤ gridNode T N j := by
  simp only [gridNode_apply]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (gridStep_nonneg hT N)

theorem gridNode_strictMono {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {i j : ℕ} (hij : i < j) :
    gridNode T N i < gridNode T N j := by
  simp only [gridNode_apply]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (gridStep_pos hT hN)

theorem gridNode_mem_Icc {T : ℝ} (hT : 0 ≤ T) {N i : ℕ} (hN : N ≠ 0) (hi : i ≤ N) :
    gridNode T N i ∈ Set.Icc 0 T := by
  refine ⟨?_, ?_⟩
  · simpa using gridNode_mono hT N (Nat.zero_le i)
  · calc gridNode T N i ≤ gridNode T N N := gridNode_mono hT N hi
      _ = T := gridNode_self T hN

theorem gridMidpoint_eq_add_half_step :
    gridMidpoint T N i = gridNode T N i + gridStep T N / 2 := by
  have h := gridNode_succ_sub T N i; rw [gridMidpoint_apply]; linarith

@[simp] theorem gridMidpoint_sub_left :
    gridMidpoint T N i - gridNode T N i = gridStep T N / 2 := by
  rw [gridMidpoint_eq_add_half_step]; ring

@[simp] theorem gridMidpoint_sub_right :
    gridNode T N (i + 1) - gridMidpoint T N i = gridStep T N / 2 := by
  have h := gridNode_succ_sub T N i; rw [gridMidpoint_eq_add_half_step]; linarith

theorem gridMidpoint_mem_Icc_subinterval {T : ℝ} (hT : 0 ≤ T) (N i : ℕ) :
    gridMidpoint T N i ∈ Set.Icc (gridNode T N i) (gridNode T N (i + 1)) := by
  have hh : 0 ≤ gridStep T N / 2 := div_nonneg (gridStep_nonneg hT N) zero_le_two
  exact ⟨by linarith [gridMidpoint_sub_left T N i], by linarith [gridMidpoint_sub_right T N i]⟩

theorem gridMidpoint_mem_Icc {T : ℝ} (hT : 0 ≤ T) {N i : ℕ} (hN : N ≠ 0) (hi : i < N) :
    gridMidpoint T N i ∈ Set.Icc 0 T := by
  have hm := gridMidpoint_mem_Icc_subinterval hT N i
  have h0 := (gridNode_mem_Icc hT hN (Nat.zero_le N)).1.trans (gridNode_mono hT N (Nat.zero_le i))
  have h1 := (gridNode_mem_Icc hT hN (Nat.succ_le_of_lt hi)).2
  exact ⟨h0.trans hm.1, hm.2.trans h1⟩

theorem gridNode_add_step_mul_mem_Icc {T : ℝ} (hT : 0 ≤ T) (N i : ℕ) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) :
    gridNode T N i + u * gridStep T N ∈ Set.Icc (gridNode T N i) (gridNode T N (i + 1)) := by
  have hh := gridStep_nonneg hT N
  have hstep := gridNode_succ_sub T N i
  exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩

theorem gridNode_add_step_mul_mem_Icc_interval {T : ℝ} (hT : 0 ≤ T) {N i : ℕ} (hN : N ≠ 0)
    (hi : i < N) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    gridNode T N i + u * gridStep T N ∈ Set.Icc 0 T := by
  have hm := gridNode_add_step_mul_mem_Icc hT N i hu
  have h0 := (gridNode_mem_Icc hT hN (Nat.zero_le N)).1.trans (gridNode_mono hT N (Nat.zero_le i))
  have h1 := (gridNode_mem_Icc hT hN (Nat.succ_le_of_lt hi)).2
  exact ⟨h0.trans hm.1, hm.2.trans h1⟩

end GridAPI

/-! ### Exact integrals and trapezoidal quadratures in `ℝ^d` -/

/-- The exact definite integral $I[g] = \int_0^T g(t)\,dt$ in $\mathbb{R}^d$. -/
@[expose] def exactIntegral {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ t in (0 : ℝ)..T, g t

/-- The partial integral $I^n[g] = \int_0^{t_n} g(t)\,dt$ on the uniform grid of $[0, T]$. -/
@[expose] def partialIntegral {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (N n : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ t in (0 : ℝ)..gridNode T N n, g t

/-- The partial integral $\int_0^{n h} g(t)\,dt$ parameterized directly by step size $h$. -/
@[expose] def stepPartialIntegral {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d)) (h : ℝ) (n : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ t in (0 : ℝ)..((n : ℝ) * h), g t

/-- The classical composite trapezoidal quadrature
$Q_h[g] = \frac{h}{2} \sum_{i=0}^{N-1} (g(t_i) + g(t_{i+1}))$. -/
@[expose] def classicalTrapezoidal {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (N : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (gridStep T N / 2) • ∑ i ∈ Finset.range N, (g (gridNode T N i) + g (gridNode T N (i + 1)))

/-- The partial randomised trapezoidal quadrature
$RQ_h^{\tau,n}[g](\omega) = \frac{h}{2} \sum_{i=0}^{n-1}
  \bigl(g(t_i + \tau_i(\omega) h) + g(t_i + (1 - \tau_i(\omega)) h)\bigr)$. -/
@[expose] def randomisedTrapezoidal {d : ℕ} {Ω : Type*} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (N : ℕ) (τ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (gridStep T N / 2) • ∑ i ∈ Finset.range n,
    (g (gridNode T N i + τ i ω * gridStep T N) +
      g (gridNode T N i + (1 - τ i ω) * gridStep T N))

/-- The partial randomised trapezoidal quadrature parameterized directly by step size $h$. -/
@[expose] def stepRandomisedTrapezoidal {d : ℕ} {Ω : Type*} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (τ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (h / 2) • ∑ i ∈ Finset.range n,
    (g ((i : ℝ) * h + τ i ω * h) + g ((i : ℝ) * h + (1 - τ i ω) * h))

section QuadratureAPI

variable {d : ℕ} {Ω : Type*} (g : ℝ → EuclideanSpace ℝ (Fin d)) (T h : ℝ) (N n : ℕ)
  (τ : ℕ → Ω → ℝ) (ω : Ω)

theorem exactIntegral_def :
    exactIntegral (d := d) = fun (g : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) ↦
      ∫ t in (0 : ℝ)..T, g t := rfl

theorem exactIntegral_apply : exactIntegral g T = ∫ t in (0 : ℝ)..T, g t := rfl

theorem partialIntegral_def :
    partialIntegral (d := d) = fun (g : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (N n : ℕ) ↦
      ∫ t in (0 : ℝ)..gridNode T N n, g t := rfl

theorem partialIntegral_apply : partialIntegral g T N n = ∫ t in (0 : ℝ)..gridNode T N n, g t := rfl

theorem stepPartialIntegral_def :
    stepPartialIntegral (d := d) = fun (g : ℝ → EuclideanSpace ℝ (Fin d)) (h : ℝ) (n : ℕ) ↦
      ∫ t in (0 : ℝ)..((n : ℝ) * h), g t := rfl

theorem stepPartialIntegral_apply :
    stepPartialIntegral g h n = ∫ t in (0 : ℝ)..((n : ℝ) * h), g t := rfl

theorem classicalTrapezoidal_def :
    classicalTrapezoidal (d := d) = fun (g : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (N : ℕ) ↦
      (gridStep T N / 2) • ∑ i ∈ Finset.range N, (g (gridNode T N i) + g (gridNode T N (i + 1))) :=
  rfl

theorem classicalTrapezoidal_apply :
    classicalTrapezoidal g T N =
      (gridStep T N / 2) • ∑ i ∈ Finset.range N, (g (gridNode T N i) + g (gridNode T N (i + 1))) :=
  rfl

theorem randomisedTrapezoidal_def :
    randomisedTrapezoidal (d := d) (Ω := Ω) =
      fun (g : ℝ → EuclideanSpace ℝ (Fin d)) (T : ℝ) (N : ℕ) (τ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) ↦
        (gridStep T N / 2) • ∑ i ∈ Finset.range n,
          (g (gridNode T N i + τ i ω * gridStep T N) +
            g (gridNode T N i + (1 - τ i ω) * gridStep T N)) := rfl

theorem randomisedTrapezoidal_apply :
    randomisedTrapezoidal g T N τ n ω =
      (gridStep T N / 2) • ∑ i ∈ Finset.range n,
        (g (gridNode T N i + τ i ω * gridStep T N) +
          g (gridNode T N i + (1 - τ i ω) * gridStep T N)) := rfl

theorem stepRandomisedTrapezoidal_def :
    stepRandomisedTrapezoidal (d := d) (Ω := Ω) =
      fun (g : ℝ → EuclideanSpace ℝ (Fin d)) (h : ℝ) (τ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) ↦
        (h / 2) • ∑ i ∈ Finset.range n,
          (g ((i : ℝ) * h + τ i ω * h) + g ((i : ℝ) * h + (1 - τ i ω) * h)) := rfl

theorem stepRandomisedTrapezoidal_apply :
    stepRandomisedTrapezoidal g h τ n ω =
      (h / 2) • ∑ i ∈ Finset.range n,
        (g ((i : ℝ) * h + τ i ω * h) + g ((i : ℝ) * h + (1 - τ i ω) * h)) := rfl

@[simp] theorem exactIntegral_zero : exactIntegral g 0 = 0 := by simp [exactIntegral_apply]

@[simp] theorem partialIntegral_zero : partialIntegral g T N 0 = 0 := by
  simp [partialIntegral_apply]

@[simp] theorem partialIntegral_self {N : ℕ} (hN : N ≠ 0) :
    partialIntegral g T N N = exactIntegral g T := by
  rw [partialIntegral_apply, gridNode_self T hN, exactIntegral_apply]

theorem partialIntegral_eq_stepPartialIntegral :
    partialIntegral g T N n = stepPartialIntegral g (gridStep T N) n := by
  rw [partialIntegral_apply, gridNode_apply, stepPartialIntegral_apply]

@[simp] theorem stepPartialIntegral_zero : stepPartialIntegral g h 0 = 0 := by
  simp [stepPartialIntegral_apply]

theorem partialIntegral_succ {g : ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ} {N n : ℕ}
    (h1 : IntervalIntegrable g volume 0 (gridNode T N n))
    (h2 : IntervalIntegrable g volume (gridNode T N n) (gridNode T N (n + 1))) :
    partialIntegral g T N (n + 1) =
      partialIntegral g T N n + ∫ t in gridNode T N n..gridNode T N (n + 1), g t := by
  simp only [partialIntegral_apply]
  exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm

@[simp] theorem classicalTrapezoidal_zero : classicalTrapezoidal g T 0 = 0 := by
  simp [classicalTrapezoidal_apply]

@[simp] theorem randomisedTrapezoidal_zero : randomisedTrapezoidal g T N τ 0 ω = 0 := by
  simp [randomisedTrapezoidal_apply]

theorem randomisedTrapezoidal_succ :
    randomisedTrapezoidal g T N τ (n + 1) ω =
      randomisedTrapezoidal g T N τ n ω +
        (gridStep T N / 2) •
          (g (gridNode T N n + τ n ω * gridStep T N) +
            g (gridNode T N n + (1 - τ n ω) * gridStep T N)) := by
  simp only [randomisedTrapezoidal_apply, Finset.sum_range_succ, smul_add]

@[simp] theorem stepRandomisedTrapezoidal_zero : stepRandomisedTrapezoidal g h τ 0 ω = 0 := by
  simp [stepRandomisedTrapezoidal_apply]

theorem stepRandomisedTrapezoidal_succ :
    stepRandomisedTrapezoidal g h τ (n + 1) ω =
      stepRandomisedTrapezoidal g h τ n ω +
        (h / 2) • (g ((n : ℝ) * h + τ n ω * h) + g ((n : ℝ) * h + (1 - τ n ω) * h)) := by
  simp only [stepRandomisedTrapezoidal_apply, Finset.sum_range_succ, smul_add]

theorem randomisedTrapezoidal_eq_stepRandomisedTrapezoidal :
    randomisedTrapezoidal g T N τ n ω = stepRandomisedTrapezoidal g (gridStep T N) τ n ω := by
  simp only [randomisedTrapezoidal_apply, stepRandomisedTrapezoidal_apply, gridNode_apply]

end QuadratureAPI

/-! ### I.i.d. standard uniform random variables -/

/-- Predicate expressing that $(\tau_i)_{i=0}^{N-1}$ is an independent family of standard uniform
random variables on `(0, 1]` (`TauCeti.Probability.uniformMeasure 0 1`). -/
@[expose] def IsIIDUniformUnit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ)
    (τ : ℕ → Ω → ℝ) : Prop :=
  (∀ i < N, Measurable (τ i)) ∧
    (∀ i < N, Measure.map (τ i) P = TauCeti.Probability.uniformMeasure 0 1) ∧
    ProbabilityTheory.iIndepFun (fun i : Fin N ↦ τ i.1) P

section UniformAPI

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {τ : ℕ → Ω → ℝ}

theorem isIIDUniformUnit_def :
    IsIIDUniformUnit (Ω := Ω) = fun (P : Measure Ω) (N : ℕ) (τ : ℕ → Ω → ℝ) ↦
      (∀ i < N, Measurable (τ i)) ∧
        (∀ i < N, Measure.map (τ i) P = TauCeti.Probability.uniformMeasure 0 1) ∧
        ProbabilityTheory.iIndepFun (fun i : Fin N ↦ τ i.1) P := rfl

@[simp] theorem isIIDUniformUnit_iff :
    IsIIDUniformUnit P N τ ↔
      (∀ i < N, Measurable (τ i)) ∧
        (∀ i < N, Measure.map (τ i) P = TauCeti.Probability.uniformMeasure 0 1) ∧
        ProbabilityTheory.iIndepFun (fun i : Fin N ↦ τ i.1) P := Iff.rfl

theorem IsIIDUniformUnit.measurable (hτ : IsIIDUniformUnit P N τ) {i : ℕ} (hi : i < N) :
    Measurable (τ i) := hτ.1 i hi

theorem IsIIDUniformUnit.map_eq (hτ : IsIIDUniformUnit P N τ) {i : ℕ} (hi : i < N) :
    Measure.map (τ i) P = TauCeti.Probability.uniformMeasure 0 1 := hτ.2.1 i hi

theorem IsIIDUniformUnit.iIndepFun (hτ : IsIIDUniformUnit P N τ) :
    ProbabilityTheory.iIndepFun (fun i : Fin N ↦ τ i.1) P := hτ.2.2

theorem IsIIDUniformUnit.ae_mem_Ioc (hτ : IsIIDUniformUnit P N τ) {i : ℕ} (hi : i < N) :
    ∀ᵐ ω ∂P, τ i ω ∈ Set.Ioc 0 1 := by
  have hunif : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure 0 1, x ∈ Set.Ioc 0 1 :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  rw [← hτ.map_eq hi] at hunif
  exact ae_of_ae_map (hτ.measurable hi).aemeasurable hunif

theorem IsIIDUniformUnit.ae_mem_Icc (hτ : IsIIDUniformUnit P N τ) {i : ℕ} (hi : i < N) :
    ∀ᵐ ω ∂P, τ i ω ∈ Set.Icc 0 1 :=
  (hτ.ae_mem_Ioc hi).mono fun _ hx ↦ Set.Ioc_subset_Icc_self hx

theorem IsIIDUniformUnit.ae_one_sub_mem_Icc (hτ : IsIIDUniformUnit P N τ) {i : ℕ} (hi : i < N) :
    ∀ᵐ ω ∂P, 1 - τ i ω ∈ Set.Icc 0 1 := by
  refine (hτ.ae_mem_Icc hi).mono fun _ hx ↦ ⟨?_, ?_⟩ <;> linarith [hx.1, hx.2]

theorem IsIIDUniformUnit.ae_all_mem_Icc (hτ : IsIIDUniformUnit P N τ) :
    ∀ᵐ ω ∂P, ∀ i < N, τ i ω ∈ Set.Icc 0 1 := by
  rw [ae_all_iff]
  intro i
  by_cases hi : i < N
  · exact (hτ.ae_mem_Icc hi).mono fun _ hx _ ↦ hx
  · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (hi h)

end UniformAPI

/-! ### Fractional Sobolev space `W^{σ,p}(0, T; ℝ^d)` -/

/-- Fractional Sobolev regularity $g \in W^{\sigma,p}(0, T; \mathbb{R}^d)$ with weak derivative
$g' = \dot{g}$, for $0 < T$, $\sigma \in [1, 2)$, and $p \in [2, \infty)$. -/
@[expose] def HasFracSobolevReg {d : ℕ} (g g' : ℝ → EuclideanSpace ℝ (Fin d))
    (T σ p : ℝ) : Prop :=
  0 < T ∧ 1 ≤ σ ∧ σ < 2 ∧ 2 ≤ p ∧
    ContinuousOn g (Set.Icc 0 T) ∧ IntervalIntegrable g' volume 0 T ∧
    (∀ a b, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → g b - g a = ∫ t in a..b, g' t) ∧
    IntegrableOn (fun t ↦ ‖g t‖ ^ p) (Set.Ioo 0 T) volume ∧
    IntegrableOn (fun t ↦ ‖g' t‖ ^ p) (Set.Ioo 0 T) volume ∧
    (1 < σ → IntegrableOn
      (fun q : ℝ × ℝ ↦ ‖g' q.1 - g' q.2‖ ^ p / |q.1 - q.2| ^ (1 + (σ - 1) * p))
      (Set.Ioo 0 T ×ˢ Set.Ioo 0 T) (volume.prod volume))

/-- The fractional Sobolev–Slobodeckij norm $\|g\|_{W^{\sigma,p}(0, T; \mathbb{R}^d)}$ for
$\sigma \in [1, 2)$ and $p \in [2, \infty)$. -/
@[expose] def fracSobolevNorm {d : ℕ} (g g' : ℝ → EuclideanSpace ℝ (Fin d))
    (T σ p : ℝ) : ℝ :=
  ((∫ t in Set.Ioo 0 T, ‖g t‖ ^ p) + (∫ t in Set.Ioo 0 T, ‖g' t‖ ^ p) +
    if 1 < σ then ∫ q in Set.Ioo 0 T ×ˢ Set.Ioo 0 T,
      ‖g' q.1 - g' q.2‖ ^ p / |q.1 - q.2| ^ (1 + (σ - 1) * p) else 0) ^ (1 / p)

section SobolevAPI

variable {d : ℕ} {g g' : ℝ → EuclideanSpace ℝ (Fin d)} {T σ p : ℝ}

theorem hasFracSobolevReg_def :
    HasFracSobolevReg (d := d) = fun (g g' : ℝ → EuclideanSpace ℝ (Fin d)) (T σ p : ℝ) ↦
      0 < T ∧ 1 ≤ σ ∧ σ < 2 ∧ 2 ≤ p ∧
        ContinuousOn g (Set.Icc 0 T) ∧ IntervalIntegrable g' volume 0 T ∧
        (∀ a b, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → g b - g a = ∫ t in a..b, g' t) ∧
        IntegrableOn (fun t ↦ ‖g t‖ ^ p) (Set.Ioo 0 T) volume ∧
        IntegrableOn (fun t ↦ ‖g' t‖ ^ p) (Set.Ioo 0 T) volume ∧
        (1 < σ → IntegrableOn
          (fun q : ℝ × ℝ ↦ ‖g' q.1 - g' q.2‖ ^ p / |q.1 - q.2| ^ (1 + (σ - 1) * p))
          (Set.Ioo 0 T ×ˢ Set.Ioo 0 T) (volume.prod volume)) := rfl

@[simp] theorem hasFracSobolevReg_iff :
    HasFracSobolevReg g g' T σ p ↔
      0 < T ∧ 1 ≤ σ ∧ σ < 2 ∧ 2 ≤ p ∧
        ContinuousOn g (Set.Icc 0 T) ∧ IntervalIntegrable g' volume 0 T ∧
        (∀ a b, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → g b - g a = ∫ t in a..b, g' t) ∧
        IntegrableOn (fun t ↦ ‖g t‖ ^ p) (Set.Ioo 0 T) volume ∧
        IntegrableOn (fun t ↦ ‖g' t‖ ^ p) (Set.Ioo 0 T) volume ∧
        (1 < σ → IntegrableOn
          (fun q : ℝ × ℝ ↦ ‖g' q.1 - g' q.2‖ ^ p / |q.1 - q.2| ^ (1 + (σ - 1) * p))
          (Set.Ioo 0 T ×ˢ Set.Ioo 0 T) (volume.prod volume)) := Iff.rfl

theorem fracSobolevNorm_def :
    fracSobolevNorm (d := d) = fun (g g' : ℝ → EuclideanSpace ℝ (Fin d)) (T σ p : ℝ) ↦
      ((∫ t in Set.Ioo 0 T, ‖g t‖ ^ p) + (∫ t in Set.Ioo 0 T, ‖g' t‖ ^ p) +
        if 1 < σ then ∫ q in Set.Ioo 0 T ×ˢ Set.Ioo 0 T,
          ‖g' q.1 - g' q.2‖ ^ p / |q.1 - q.2| ^ (1 + (σ - 1) * p) else 0) ^ (1 / p) := rfl

theorem fracSobolevNorm_apply (g g' : ℝ → EuclideanSpace ℝ (Fin d)) (T σ p : ℝ) :
    fracSobolevNorm g g' T σ p =
      ((∫ t in Set.Ioo 0 T, ‖g t‖ ^ p) + (∫ t in Set.Ioo 0 T, ‖g' t‖ ^ p) +
        if 1 < σ then ∫ q in Set.Ioo 0 T ×ˢ Set.Ioo 0 T,
          ‖g' q.1 - g' q.2‖ ^ p / |q.1 - q.2| ^ (1 + (σ - 1) * p) else 0) ^ (1 / p) := rfl

theorem HasFracSobolevReg.T_pos (hreg : HasFracSobolevReg g g' T σ p) : 0 < T := hreg.1
theorem HasFracSobolevReg.one_le_sigma (hreg : HasFracSobolevReg g g' T σ p) : 1 ≤ σ := hreg.2.1
theorem HasFracSobolevReg.sigma_lt_two (hreg : HasFracSobolevReg g g' T σ p) : σ < 2 := hreg.2.2.1
theorem HasFracSobolevReg.two_le_p (hreg : HasFracSobolevReg g g' T σ p) : 2 ≤ p := hreg.2.2.2.1

theorem HasFracSobolevReg.p_pos (hreg : HasFracSobolevReg g g' T σ p) : 0 < p := by
  linarith [hreg.two_le_p]

theorem HasFracSobolevReg.continuousOn (hreg : HasFracSobolevReg g g' T σ p) :
    ContinuousOn g (Set.Icc 0 T) := hreg.2.2.2.2.1

theorem HasFracSobolevReg.intervalIntegrable_deriv (hreg : HasFracSobolevReg g g' T σ p) :
    IntervalIntegrable g' volume 0 T := hreg.2.2.2.2.2.1

theorem HasFracSobolevReg.fundamental_thm (hreg : HasFracSobolevReg g g' T σ p) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) : g b - g a = ∫ t in a..b, g' t :=
  hreg.2.2.2.2.2.2.1 a b ha hb

theorem HasFracSobolevReg.integrableOn_rpow (hreg : HasFracSobolevReg g g' T σ p) :
    IntegrableOn (fun t ↦ ‖g t‖ ^ p) (Set.Ioo 0 T) volume := hreg.2.2.2.2.2.2.2.1

theorem HasFracSobolevReg.integrableOn_deriv_rpow (hreg : HasFracSobolevReg g g' T σ p) :
    IntegrableOn (fun t ↦ ‖g' t‖ ^ p) (Set.Ioo 0 T) volume := hreg.2.2.2.2.2.2.2.2.1

theorem HasFracSobolevReg.integrableOn_slobodeckij (hreg : HasFracSobolevReg g g' T σ p)
    (hσ : 1 < σ) :
    IntegrableOn (fun q : ℝ × ℝ ↦ ‖g' q.1 - g' q.2‖ ^ p / |q.1 - q.2| ^ (1 + (σ - 1) * p))
      (Set.Ioo 0 T ×ˢ Set.Ioo 0 T) (volume.prod volume) := hreg.2.2.2.2.2.2.2.2.2 hσ

private theorem slobodeckij_term_nonneg (g' : ℝ → EuclideanSpace ℝ (Fin d)) (T σ p : ℝ) :
    0 ≤ if 1 < σ then ∫ q in Set.Ioo 0 T ×ˢ Set.Ioo 0 T,
      ‖g' q.1 - g' q.2‖ ^ p / |q.1 - q.2| ^ (1 + (σ - 1) * p) else 0 := by
  split_ifs
  · exact MeasureTheory.integral_nonneg fun _ ↦
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) _)
  · exact le_rfl

private theorem fracSobolevNorm_base_nonneg (g g' : ℝ → EuclideanSpace ℝ (Fin d)) (T σ p : ℝ) :
    0 ≤ (∫ t in Set.Ioo 0 T, ‖g t‖ ^ p) + (∫ t in Set.Ioo 0 T, ‖g' t‖ ^ p) +
      if 1 < σ then ∫ q in Set.Ioo 0 T ×ˢ Set.Ioo 0 T,
        ‖g' q.1 - g' q.2‖ ^ p / |q.1 - q.2| ^ (1 + (σ - 1) * p) else 0 :=
  add_nonneg
    (add_nonneg (MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
    (slobodeckij_term_nonneg g' T σ p)

theorem fracSobolevNorm_nonneg (g g' : ℝ → EuclideanSpace ℝ (Fin d)) (T σ p : ℝ) :
    0 ≤ fracSobolevNorm g g' T σ p := by
  rw [fracSobolevNorm_apply]
  exact Real.rpow_nonneg (fracSobolevNorm_base_nonneg g g' T σ p) (1 / p)

theorem fracSobolevNorm_rpow_p (g g' : ℝ → EuclideanSpace ℝ (Fin d)) (T σ : ℝ)
    {p : ℝ} (hp : 0 < p) :
    fracSobolevNorm g g' T σ p ^ p =
      (∫ t in Set.Ioo 0 T, ‖g t‖ ^ p) + (∫ t in Set.Ioo 0 T, ‖g' t‖ ^ p) +
        if 1 < σ then ∫ q in Set.Ioo 0 T ×ˢ Set.Ioo 0 T,
          ‖g' q.1 - g' q.2‖ ^ p / |q.1 - q.2| ^ (1 + (σ - 1) * p) else 0 := by
  rw [fracSobolevNorm_apply, one_div]
  exact Real.rpow_inv_rpow (fracSobolevNorm_base_nonneg g g' T σ p) hp.ne'

theorem HasFracSobolevReg.rpow_deriv_le_fracSobolevNorm_rpow (hreg : HasFracSobolevReg g g' T σ p) :
    ∫ t in Set.Ioo 0 T, ‖g' t‖ ^ p ≤ fracSobolevNorm g g' T σ p ^ p := by
  rw [fracSobolevNorm_rpow_p g g' T σ hreg.p_pos]
  have h1 : 0 ≤ ∫ t in Set.Ioo 0 T, ‖g t‖ ^ p :=
    MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  linarith [slobodeckij_term_nonneg g' T σ p]

theorem HasFracSobolevReg.slobodeckij_le_fracSobolevNorm_rpow (hreg : HasFracSobolevReg g g' T σ p)
    (hσ : 1 < σ) :
    ∫ q in Set.Ioo 0 T ×ˢ Set.Ioo 0 T,
      ‖g' q.1 - g' q.2‖ ^ p / |q.1 - q.2| ^ (1 + (σ - 1) * p) ≤
      fracSobolevNorm g g' T σ p ^ p := by
  rw [fracSobolevNorm_rpow_p g g' T σ hreg.p_pos, ite_eq_left_iff.mpr fun h ↦ absurd hσ h]
  have h1 : 0 ≤ ∫ t in Set.Ioo 0 T, ‖g t‖ ^ p :=
    MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have h2 : 0 ≤ ∫ t in Set.Ioo 0 T, ‖g' t‖ ^ p :=
    MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  linarith

theorem HasFracSobolevReg.restrict (hreg : HasFracSobolevReg g g' T σ p) {T' : ℝ}
    (hT'0 : 0 < T') (hT'T : T' ≤ T) :
    HasFracSobolevReg g g' T' σ p ∧ fracSobolevNorm g g' T' σ p ≤ fracSobolevNorm g g' T σ p := by
  have hIcc : Set.Icc 0 T' ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hT'T
  have hIoo : Set.Ioo 0 T' ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo_right hT'T
  have hProd : Set.Ioo 0 T' ×ˢ Set.Ioo 0 T' ⊆ Set.Ioo 0 T ×ˢ Set.Ioo 0 T :=
    Set.prod_mono hIoo hIoo
  refine ⟨⟨hT'0, hreg.one_le_sigma, hreg.sigma_lt_two, hreg.two_le_p,
      hreg.continuousOn.mono hIcc, ?_, fun a b ha hb ↦ hreg.fundamental_thm (hIcc ha) (hIcc hb),
      hreg.integrableOn_rpow.mono_set hIoo, hreg.integrableOn_deriv_rpow.mono_set hIoo,
      fun hσ ↦ (hreg.integrableOn_slobodeckij hσ).mono_set hProd⟩, ?_⟩
  · refine hreg.intervalIntegrable_deriv.mono_set ?_
    rw [Set.uIcc_of_le hT'0.le, Set.uIcc_of_le hreg.T_pos.le]; exact hIcc
  · have hm1 : ∫ t in Set.Ioo 0 T', ‖g t‖ ^ p ≤ ∫ t in Set.Ioo 0 T, ‖g t‖ ^ p :=
      MeasureTheory.setIntegral_mono_set hreg.integrableOn_rpow
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (Filter.Eventually.of_forall hIoo)
    have hm2 : ∫ t in Set.Ioo 0 T', ‖g' t‖ ^ p ≤ ∫ t in Set.Ioo 0 T, ‖g' t‖ ^ p :=
      MeasureTheory.setIntegral_mono_set hreg.integrableOn_deriv_rpow
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (Filter.Eventually.of_forall hIoo)
    have hm3 :
        (if 1 < σ then ∫ q in Set.Ioo 0 T' ×ˢ Set.Ioo 0 T',
          ‖g' q.1 - g' q.2‖ ^ p / |q.1 - q.2| ^ (1 + (σ - 1) * p) else 0) ≤
        if 1 < σ then ∫ q in Set.Ioo 0 T ×ˢ Set.Ioo 0 T,
          ‖g' q.1 - g' q.2‖ ^ p / |q.1 - q.2| ^ (1 + (σ - 1) * p) else 0 := by
      split_ifs with hσ
      · exact MeasureTheory.setIntegral_mono_set (hreg.integrableOn_slobodeckij hσ)
          (Filter.Eventually.of_forall fun _ ↦
            div_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) _))
          (Filter.Eventually.of_forall hProd)
      · exact le_rfl
    have hp_pos := hreg.p_pos
    simp only [fracSobolevNorm_apply]
    exact Real.rpow_le_rpow (fracSobolevNorm_base_nonneg g g' T' σ p)
      (add_le_add (add_le_add hm1 hm2) hm3) (by positivity)

end SobolevAPI

/-! ### Discrete and interval Hölder inequalities -/

/-- Discrete Hölder inequality on a finite index set for nonnegative real sequences. -/
theorem sum_mul_le_rpow_mul_rpow {ι : Type*} (s : Finset ι) {a b : ι → ℝ} {p q : ℝ}
    (hp : 1 < p) (hpq : 1 / p + 1 / q = 1)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, a i * b i ≤
      (∑ i ∈ s, a i ^ p) ^ (1 / p) * (∑ i ∈ s, b i ^ q) ^ (1 / q) :=
  Real.inner_le_Lp_mul_Lq_of_nonneg (s := s) (f := a) (g := b)
    (Real.holderConjugate_iff.mpr ⟨hp, by simpa only [one_div] using hpq⟩) ha hb

/-- Discrete Hölder inequality bounding $\sum_{i \in s} a_i$ in terms of the $\ell^p$ sum. -/
theorem sum_le_card_rpow_mul_rpow {ι : Type*} (s : Finset ι) {a : ι → ℝ} {p q : ℝ}
    (hp : 1 < p) (hpq : 1 / p + 1 / q = 1) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ≤ (s.card : ℝ) ^ (1 / q) * (∑ i ∈ s, a i ^ p) ^ (1 / p) := by
  have h := sum_mul_le_rpow_mul_rpow s hp hpq ha (fun _ _ ↦ zero_le_one)
  simp only [mul_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at h
  linarith [mul_comm ((∑ i ∈ s, a i ^ p) ^ (1 / p)) ((s.card : ℝ) ^ (1 / q))]

private theorem memLp_of_nonneg_integrable_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {p : ℝ} (hp : 0 < p) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_meas : AEStronglyMeasurable f μ) (hf_int : Integrable (fun x ↦ f x ^ p) μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  have hnorm : (fun x ↦ ‖f x‖ ^ p) = (fun x ↦ f x ^ p) :=
    funext fun x ↦ by rw [Real.norm_of_nonneg (hf_nonneg x)]
  exact (integrable_norm_rpow_iff hf_meas (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top).mp (by rwa [ENNReal.toReal_ofReal hp.le, hnorm])

private theorem isFiniteMeasure_prod_Ioo (a b : ℝ) :
    IsFiniteMeasure ((volume.prod volume).restrict (Set.Ioo a b ×ˢ Set.Ioo a b)) := ⟨by
  rw [Measure.restrict_apply_univ, Measure.prod_prod, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

/-- Finite-measure Hölder inequality for a nonnegative measurable function in $L^p(\mu)$. -/
theorem integral_le_measure_rpow_mul_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {p q : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / q = 1)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun x ↦ f x ^ p) μ) :
    ∫ x, f x ∂μ ≤ μ.real Set.univ ^ (1 / q) * (∫ x, f x ^ p ∂μ) ^ (1 / p) := by
  have hpq' : p.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨hp, by simpa only [one_div] using hpq⟩
  have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq'
    (Filter.Eventually.of_forall hf_nonneg) (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
    (memLp_of_nonneg_integrable_rpow hpq'.pos hf_nonneg hf_meas hf_int) (memLp_const (1 : ℝ))
  simp only [mul_one, Real.one_rpow, MeasureTheory.integral_const, smul_eq_mul] at h
  linarith [mul_comm ((∫ x, f x ^ p ∂μ) ^ (1 / p)) (μ.real Set.univ ^ (1 / q))]

/-- Interval Hölder inequality bounding $\|\int_a^b f(t)\,dt\|$ by $(b - a)^{1/q}$ times the
$L^p(a, b)$ norm of $\|f\|$. -/
theorem norm_intervalIntegral_le_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b p q : ℝ} (hab : a ≤ b) (hp : 1 < p) (hpq : 1 / p + 1 / q = 1)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
    (hf_int : IntegrableOn (fun t ↦ ‖f t‖ ^ p) (Set.Ioc a b) volume) :
    ‖∫ t in a..b, f t‖ ≤ (b - a) ^ (1 / q) * (∫ t in a..b, ‖f t‖ ^ p) ^ (1 / p) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have huniv : (volume.restrict (Set.Ioc a b)).real Set.univ = b - a := by
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  calc ‖∫ t in a..b, f t‖ ≤ ∫ t in a..b, ‖f t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ = ∫ t in Set.Ioc a b, ‖f t‖ := intervalIntegral.integral_of_le hab
    _ ≤ (volume.restrict (Set.Ioc a b)).real Set.univ ^ (1 / q) *
          (∫ t in Set.Ioc a b, ‖f t‖ ^ p) ^ (1 / p) :=
        integral_le_measure_rpow_mul_rpow hp hpq (fun _ ↦ norm_nonneg _) hf_meas.norm hf_int
    _ = (b - a) ^ (1 / q) * (∫ t in a..b, ‖f t‖ ^ p) ^ (1 / p) := by
        rw [huniv, intervalIntegral.integral_of_le hab]

/-- Product-interval Hölder inequality on $(a, b) \times (a, b)$ with factor $(b - a)^{2/q}$. -/
theorem integral_prod_Ioo_le_rpow {F : ℝ × ℝ → ℝ} {a b p q : ℝ}
    (hab : a ≤ b) (hp : 1 < p) (hpq : 1 / p + 1 / q = 1) (hF_nonneg : ∀ x, 0 ≤ F x)
    (hF_meas : AEStronglyMeasurable F
      ((volume.prod volume).restrict (Set.Ioo a b ×ˢ Set.Ioo a b)))
    (hF_int : IntegrableOn (fun x ↦ F x ^ p)
      (Set.Ioo a b ×ˢ Set.Ioo a b) (volume.prod volume)) :
    ∫ x in Set.Ioo a b ×ˢ Set.Ioo a b, F x ∂(volume.prod volume) ≤
      (b - a) ^ (2 / q) *
        (∫ x in Set.Ioo a b ×ˢ Set.Ioo a b, F x ^ p ∂(volume.prod volume)) ^ (1 / p) := by
  have hfin := isFiniteMeasure_prod_Ioo a b
  have huniv : ((volume.prod volume).restrict (Set.Ioo a b ×ˢ Set.Ioo a b)).real Set.univ =
      (b - a) ^ 2 := by
    rw [Measure.real, Measure.restrict_apply_univ, Measure.prod_prod, Real.volume_Ioo,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), sq]
  have hpow : ((b - a) ^ 2) ^ (1 / q) = (b - a) ^ (2 / q) := by
    rw [← Real.rpow_natCast (b - a) 2, ← Real.rpow_mul (sub_nonneg.mpr hab)]
    norm_num [div_eq_mul_inv]
  calc ∫ x in Set.Ioo a b ×ˢ Set.Ioo a b, F x ∂(volume.prod volume) ≤
        ((volume.prod volume).restrict (Set.Ioo a b ×ˢ Set.Ioo a b)).real Set.univ ^ (1 / q) *
          (∫ x in Set.Ioo a b ×ˢ Set.Ioo a b, F x ^ p ∂(volume.prod volume)) ^ (1 / p) :=
      integral_le_measure_rpow_mul_rpow hp hpq hF_nonneg hF_meas hF_int
    _ = (b - a) ^ (2 / q) *
          (∫ x in Set.Ioo a b ×ˢ Set.Ioo a b, F x ^ p ∂(volume.prod volume)) ^ (1 / p) := by
      rw [huniv, hpow]

/-- Iterated interval-integral Hölder inequality on $[a, b] \times [a, b]$ reducing directly to
the product integral over $(a, b) \times (a, b)$. -/
theorem intervalIntegral_prod_le_rpow {F : ℝ → ℝ → ℝ} {a b p q : ℝ}
    (hab : a ≤ b) (hp : 1 < p) (hpq : 1 / p + 1 / q = 1) (hF_nonneg : ∀ r s, 0 ≤ F r s)
    (hF_meas : AEStronglyMeasurable (fun x : ℝ × ℝ ↦ F x.1 x.2)
      ((volume.prod volume).restrict (Set.Ioo a b ×ˢ Set.Ioo a b)))
    (hF_int : IntegrableOn (fun x : ℝ × ℝ ↦ F x.1 x.2 ^ p)
      (Set.Ioo a b ×ˢ Set.Ioo a b) (volume.prod volume)) :
    ∫ r in a..b, ∫ s in a..b, F r s ≤
      (b - a) ^ (2 / q) *
        (∫ x in Set.Ioo a b ×ˢ Set.Ioo a b, F x.1 x.2 ^ p ∂(volume.prod volume)) ^ (1 / p) := by
  have hfin := isFiniteMeasure_prod_Ioo a b
  have hprod_int : IntegrableOn (fun x : ℝ × ℝ ↦ F x.1 x.2)
      (Set.Ioo a b ×ˢ Set.Ioo a b) (volume.prod volume) :=
    (memLp_of_nonneg_integrable_rpow (zero_lt_one.trans hp) (fun x : ℝ × ℝ ↦ hF_nonneg x.1 x.2)
      hF_meas hF_int).integrable (ENNReal.one_le_ofReal.mpr hp.le)
  have h1 : ∀ r : ℝ, ∫ s in a..b, F r s = ∫ s in Set.Ioo a b, F r s := fun r ↦ by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  simp_rw [h1]
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.setIntegral_prod (fun x : ℝ × ℝ ↦ F x.1 x.2) hprod_int]
  exact integral_prod_Ioo_le_rpow hab hp hpq (fun x ↦ hF_nonneg x.1 x.2) hF_meas hF_int

end Papers.arxiv_2011_15086
