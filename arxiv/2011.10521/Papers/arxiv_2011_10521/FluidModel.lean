module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weina Wang, Qiaomin Xie, Mor
   Harchol-Balter, "Zero Queueing for Multi-Server Jobs", arXiv:2011.10521 (v2),
   https://arxiv.org/abs/2011.10521. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Fluid ODE Model, Integral Gronwall Lemma, and Claim 1 Core (`arXiv:2011.10521v2`)

This file formalizes the deterministic fluid ODE model of Wang--Xie--Harchol-Balter
("Zero Queueing for Multi-Server Jobs", `arXiv:2011.10521v2`), together with the measurable
integral Gronwall inequality via Picard iteration and the algebraic/ODE core of Claim 1.

## Main declarations

* `Papers.arxiv_2011_10521.le_mul_exp_of_le_add_mul_intervalIntegral`: integral Gronwall
  inequality via Picard iteration for interval-integrable bounded functions on `[0, T]`.
* `Papers.arxiv_2011_10521.fluidDrift`, `fluidVecDrift`, `fluidSolution`, `fluidVecSolution`:
  the piecewise-linear fluid ODE drift `1 - min (μ * x) (1 / ρ)`, global Lipschitz proofs,
  and global solutions via `ODE.globalSolution`.
* `Papers.arxiv_2011_10521.fluidSolutionClosedForm`, `fluidSolution_eq_closedForm`,
  `tendsto_fluidSolution_atTop`: the explicit closed-form solution on `[0, ∞)` when
  `y₀ ≤ 1 / (μ * ρ)` and its convergence to the equilibrium `1 / μ`.
* `Papers.arxiv_2011_10521.claimAlpha`, `claimDelta`, `claimAlpha_lt_one`, `claimDelta_pos`,
  `sum_mul_fluidSolution_le_claimAlpha`, `sum_mul_le_one_of_abs_sub_fluidSolution_le`:
  the algebraic/ODE saturation margin and trajectory bound.

## Source correspondence

* Section 4 (`results.tex`: Eq. (7), Theorem 4.3), Section 6.1 (`process-level.tex`: Eqs.
  (15)--(16)), and Appendix A (`proof_process_level.tex`: Claim 1, Eq. (25), and Gronwall
  application in Step 1).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2011_10521

/-! ### Measurable Integral Gronwall Lemma -/

private lemma mul_integral_pow_div_factorial (μ t : ℝ) (m : ℕ) :
    μ * ∫ s in (0 : ℝ)..t, (μ * s) ^ m / (m.factorial : ℝ) =
      (μ * t) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hpow : ∀ s : ℝ, (μ * s) ^ m / (m.factorial : ℝ) =
      (μ ^ m / (m.factorial : ℝ)) * s ^ m := by
    intro s
    rw [mul_pow, div_mul_eq_mul_div]
  simp_rw [hpow]
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  rw [mul_pow, pow_succ' μ m]
  field_simp [hm, hm1]

private lemma picard_iterate_bound {T μ A M : ℝ} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hμ : 0 ≤ μ) (hu_int : IntervalIntegrable u volume 0 T)
    (hu_bdd : ∀ t ∈ Set.Icc 0 T, u t ≤ M)
    (hu_le : ∀ t ∈ Set.Icc 0 T, u t ≤ A + μ * ∫ s in (0 : ℝ)..t, u s) :
    ∀ k : ℕ, ∀ t ∈ Set.Icc 0 T,
      u t ≤ A * (∑ j ∈ Finset.range k, (μ * t) ^ j / (j.factorial : ℝ)) +
        M * ((μ * t) ^ k / (k.factorial : ℝ)) := by
  intro k
  induction k with
  | zero =>
      intro t ht
      simpa using hu_bdd t ht
  | succ k ih =>
      intro t ht
      let g : ℝ → ℝ := fun s ↦
        A * (∑ j ∈ Finset.range k, (μ * s) ^ j / (j.factorial : ℝ)) +
          M * ((μ * s) ^ k / (k.factorial : ℝ))
      have hu_t : IntervalIntegrable u volume 0 t := by
        refine hu_int.mono_set ?_
        rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]
        exact Set.Icc_subset_Icc_right ht.2
      have hg_cont : Continuous g := by
        dsimp [g]
        fun_prop
      have hg_t : IntervalIntegrable g volume 0 t := hg_cont.intervalIntegrable 0 t
      have h_le : ∀ s ∈ Set.Icc 0 t, u s ≤ g s :=
        fun s hs ↦ ih s ⟨hs.1, hs.2.trans ht.2⟩
      have hint_mono : ∫ s in (0 : ℝ)..t, u s ≤ ∫ s in (0 : ℝ)..t, g s :=
        intervalIntegral.integral_mono_on ht.1 hu_t hg_t h_le
      have hterm_int : ∀ j ∈ Finset.range k,
          IntervalIntegrable (fun s ↦ (μ * s) ^ j / (j.factorial : ℝ)) volume 0 t := by
        intro j _
        exact (Continuous.div_const (Continuous.pow (continuous_const.mul continuous_id) j) _
          ).intervalIntegrable 0 t
      have hg_sum : IntervalIntegrable
          (fun s ↦ A * ∑ j ∈ Finset.range k, (μ * s) ^ j / (j.factorial : ℝ)) volume 0 t :=
        (by fun_prop : Continuous fun s ↦
          A * ∑ j ∈ Finset.range k, (μ * s) ^ j / (j.factorial : ℝ)).intervalIntegrable 0 t
      have hg_tail : IntervalIntegrable
          (fun s ↦ M * ((μ * s) ^ k / (k.factorial : ℝ))) volume 0 t :=
        (by fun_prop : Continuous fun s ↦
          M * ((μ * s) ^ k / (k.factorial : ℝ))).intervalIntegrable 0 t
      have hcalc : A + μ * ∫ s in (0 : ℝ)..t, g s =
          A * (∑ j ∈ Finset.range (k + 1), (μ * t) ^ j / (j.factorial : ℝ)) +
            M * ((μ * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
        dsimp [g]
        rw [intervalIntegral.integral_add hg_sum hg_tail]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_finsetSum hterm_int]
        rw [mul_add, ← mul_assoc μ A, mul_comm μ A, mul_assoc A μ]
        rw [Finset.mul_sum]
        simp_rw [mul_integral_pow_div_factorial]
        rw [← mul_assoc μ M, mul_comm μ M, mul_assoc M μ, mul_integral_pow_div_factorial]
        rw [← add_assoc, ← mul_one_add A]
        have hsum : 1 + ∑ j ∈ Finset.range k, (μ * t) ^ (j + 1) / ((j + 1).factorial : ℝ) =
            ∑ j ∈ Finset.range (k + 1), (μ * t) ^ j / (j.factorial : ℝ) := by
          rw [Finset.sum_range_succ']
          simp [add_comm]
        rw [hsum]
      calc
        u t ≤ A + μ * ∫ s in (0 : ℝ)..t, u s := hu_le t ht
        _ ≤ A + μ * ∫ s in (0 : ℝ)..t, g s := by gcongr
        _ = A * (∑ j ∈ Finset.range (k + 1), (μ * t) ^ j / (j.factorial : ℝ)) +
              M * ((μ * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) := hcalc

/-- **Measurable integral Gronwall inequality** on `[0, T]`: if `u` is interval-integrable
and bounded above on `[0, T]` with `u t ≤ A + μ * ∫ s in 0..t, u s` for all `t ∈ [0, T]`,
then `u t ≤ A * exp (μ * t)` for all `t ∈ [0, T]`. -/
theorem le_mul_exp_of_le_add_mul_intervalIntegral {T μ A M : ℝ} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hμ : 0 ≤ μ) (hA : 0 ≤ A)
    (hu_int : IntervalIntegrable u volume 0 T)
    (hu_bdd : ∀ t ∈ Set.Icc 0 T, u t ≤ M)
    (hu_le : ∀ t ∈ Set.Icc 0 T, u t ≤ A + μ * ∫ s in (0 : ℝ)..t, u s) :
    ∀ t ∈ Set.Icc 0 T, u t ≤ A * Real.exp (μ * t) := by
  intro t ht
  have hpic := picard_iterate_bound hT hμ hu_int hu_bdd hu_le
  have h_upper : ∀ k : ℕ, u t ≤ A * Real.exp (μ * t) +
      M * ((μ * t) ^ k / (k.factorial : ℝ)) := by
    intro k
    have hsum : ∑ j ∈ Finset.range k, (μ * t) ^ j / (j.factorial : ℝ) ≤
        Real.exp (μ * t) :=
      Real.sum_le_exp_of_nonneg (mul_nonneg hμ ht.1) k
    have h1 := hpic k t ht
    have h2 : A * (∑ j ∈ Finset.range k, (μ * t) ^ j / (j.factorial : ℝ)) ≤
        A * Real.exp (μ * t) :=
      mul_le_mul_of_nonneg_left hsum hA
    linarith
  have htend : Tendsto
      (fun k : ℕ ↦ A * Real.exp (μ * t) + M * ((μ * t) ^ k / (k.factorial : ℝ)))
      atTop (𝓝 (A * Real.exp (μ * t))) := by
    have h0 : Tendsto (fun k : ℕ ↦ (μ * t) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) :=
      FloorSemiring.tendsto_pow_div_factorial_atTop (μ * t)
    simpa using tendsto_const_nhds.add (h0.const_mul M)
  exact ge_of_tendsto htend (Eventually.of_forall h_upper)

/-- Uniform endpoint form of the integral Gronwall inequality on `[0, T]`. -/
theorem le_mul_exp_end_of_le_add_mul_intervalIntegral {T μ A M : ℝ} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hμ : 0 ≤ μ) (hA : 0 ≤ A)
    (hu_int : IntervalIntegrable u volume 0 T)
    (hu_bdd : ∀ t ∈ Set.Icc 0 T, u t ≤ M)
    (hu_le : ∀ t ∈ Set.Icc 0 T, u t ≤ A + μ * ∫ s in (0 : ℝ)..t, u s) :
    ∀ t ∈ Set.Icc 0 T, u t ≤ A * Real.exp (μ * T) := by
  intro t ht
  have h1 := le_mul_exp_of_le_add_mul_intervalIntegral hT hμ hA hu_int hu_bdd hu_le t ht
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by gcongr; exact ht.2)) hA)

/-! ### Fluid ODE Vector Field and Global Solutions -/

/-- One-dimensional fluid ODE drift `1 - min (μ * x) (1 / ρ)`. -/
noncomputable def fluidDrift (μ ρ x : ℝ) : ℝ :=
  1 - min (μ * x) (1 / ρ)

/-- Function-level unfolding equation for `fluidDrift`. -/
theorem fluidDrift_def (μ ρ : ℝ) :
    fluidDrift μ ρ = fun x ↦ 1 - min (μ * x) (1 / ρ) := by
  rfl

/-- Pointwise evaluation of `fluidDrift`. -/
@[simp]
theorem fluidDrift_apply (μ ρ x : ℝ) :
    fluidDrift μ ρ x = 1 - min (μ * x) (1 / ρ) := by
  rfl

/-- On the unsaturated region `μ * x ≤ 1 / ρ`, `fluidDrift μ ρ x` simplifies to `1 - μ * x`. -/
theorem fluidDrift_eq_of_le {μ ρ x : ℝ} (h : μ * x ≤ 1 / ρ) :
    fluidDrift μ ρ x = 1 - μ * x := by
  rw [fluidDrift_apply, min_eq_left h]

/-- `fluidDrift μ ρ` is globally `μ`-Lipschitz whenever `0 ≤ μ`. -/
theorem lipschitzWith_fluidDrift {μ ρ : ℝ} (hμ : 0 ≤ μ) :
    LipschitzWith ⟨μ, hμ⟩ (fluidDrift μ ρ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, fluidDrift_apply, fluidDrift_apply]
  have hsub : (1 - min (μ * x) (1 / ρ)) - (1 - min (μ * y) (1 / ρ)) =
      min (μ * y) (1 / ρ) - min (μ * x) (1 / ρ) := by ring
  rw [hsub]
  have hmin : |min (μ * y) (1 / ρ) - min (μ * x) (1 / ρ)| ≤ |μ * x - μ * y| := by
    rcases le_total (μ * x) (1 / ρ) with hx | hx <;>
      rcases le_total (μ * y) (1 / ρ) with hy | hy
    · rw [min_eq_left hx, min_eq_left hy, abs_sub_comm]
    · rw [min_eq_left hx, min_eq_right hy, abs_le]
      constructor <;> linarith [neg_abs_le (μ * x - μ * y), le_abs_self (μ * x - μ * y)]
    · rw [min_eq_right hx, min_eq_left hy, abs_le]
      constructor <;> linarith [neg_abs_le (μ * x - μ * y), le_abs_self (μ * x - μ * y)]
    · rw [min_eq_right hx, min_eq_right hy, sub_self, abs_zero]
      exact abs_nonneg _
  refine hmin.trans_eq ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg hμ]
  rfl

/-- Coupled `K`-class fluid ODE drift vector field on `Fin K → ℝ`. -/
noncomputable def fluidVecDrift {K : ℕ} (μ ρ : Fin K → ℝ) (y : Fin K → ℝ) (i : Fin K) : ℝ :=
  fluidDrift (μ i) (ρ i) (y i)

/-- Function-level unfolding equation for `fluidVecDrift`. -/
theorem fluidVecDrift_def {K : ℕ} (μ ρ : Fin K → ℝ) :
    fluidVecDrift μ ρ = fun y i ↦ fluidDrift (μ i) (ρ i) (y i) := by
  rfl

/-- Pointwise evaluation of `fluidVecDrift`. -/
@[simp]
theorem fluidVecDrift_apply {K : ℕ} (μ ρ y : Fin K → ℝ) (i : Fin K) :
    fluidVecDrift μ ρ y i = 1 - min (μ i * y i) (1 / ρ i) := by
  rfl

/-- Relation between `fluidVecDrift` and `fluidDrift`. -/
theorem fluidVecDrift_eq_fluidDrift {K : ℕ} (μ ρ y : Fin K → ℝ) (i : Fin K) :
    fluidVecDrift μ ρ y i = fluidDrift (μ i) (ρ i) (y i) := by
  rfl

/-- `fluidVecDrift μ ρ` is globally Lipschitz on `Fin K → ℝ` with constant `sup_i μ_i`. -/
theorem lipschitzWith_fluidVecDrift {K : ℕ} {μ ρ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i) :
    LipschitzWith (Finset.univ.sup fun i ↦ (⟨μ i, hμ i⟩ : ℝ≥0)) (fluidVecDrift μ ρ) := by
  intro x y
  rw [edist_pi_le_iff]
  intro i
  let f : Fin K → ℝ≥0 := fun j ↦ ⟨μ j, hμ j⟩
  have hcoord : edist (fluidDrift (μ i) (ρ i) (x i)) (fluidDrift (μ i) (ρ i) (y i)) ≤
      (f i : ℝ≥0∞) * edist (x i) (y i) :=
    lipschitzWith_fluidDrift (hμ i) (x i) (y i)
  have hsup : f i ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ i)
  have hed : edist (x i) (y i) ≤ edist x y := edist_le_pi_edist x y i
  change edist (fluidDrift (μ i) (ρ i) (x i)) (fluidDrift (μ i) (ρ i) (y i)) ≤
    ((Finset.univ.sup f : ℝ≥0) : ℝ≥0∞) * edist x y
  exact hcoord.trans (mul_le_mul (ENNReal.coe_le_coe.mpr hsup) hed (by simp) (by simp))

/-- Global solution of the scalar fluid ODE with parameter `(μ, ρ)` and initial value `y₀`. -/
noncomputable def fluidSolution {μ ρ : ℝ} (hμ : 0 ≤ μ) (y₀ t : ℝ) : ℝ :=
  ODE.globalSolution (fluidDrift μ ρ) (lipschitzWith_fluidDrift hμ) y₀ t

/-- Function-level unfolding equation for `fluidSolution`. -/
theorem fluidSolution_def {μ ρ : ℝ} (hμ : 0 ≤ μ) (y₀ : ℝ) :
    fluidSolution (ρ := ρ) hμ y₀ =
      ODE.globalSolution (fluidDrift μ ρ) (lipschitzWith_fluidDrift hμ) y₀ := by
  rfl

/-- Pointwise evaluation of `fluidSolution`. -/
@[simp]
theorem fluidSolution_apply {μ ρ : ℝ} (hμ : 0 ≤ μ) (y₀ t : ℝ) :
    fluidSolution (ρ := ρ) hμ y₀ t =
      ODE.globalSolution (fluidDrift μ ρ) (lipschitzWith_fluidDrift hμ) y₀ t := by
  rfl

/-- `fluidSolution` starts at `y₀` at `t = 0`. -/
theorem fluidSolution_zero {μ ρ : ℝ} (hμ : 0 ≤ μ) (y₀ : ℝ) :
    fluidSolution (ρ := ρ) hμ y₀ 0 = y₀ := by
  unfold fluidSolution
  exact ODE.globalSolution_zero _ _ _

/-- `fluidSolution` is continuous on `ℝ`. -/
theorem continuous_fluidSolution {μ ρ : ℝ} (hμ : 0 ≤ μ) (y₀ : ℝ) :
    Continuous (fluidSolution (ρ := ρ) hμ y₀) := by
  unfold fluidSolution
  exact ODE.continuous_globalSolution_apply _ _ _

/-- `fluidSolution` satisfies the fluid ODE at every time `t : ℝ`. -/
theorem hasDerivAt_fluidSolution {μ ρ : ℝ} (hμ : 0 ≤ μ) (y₀ t : ℝ) :
    HasDerivAt (fluidSolution (ρ := ρ) hμ y₀)
      (fluidDrift μ ρ (fluidSolution (ρ := ρ) hμ y₀ t)) t := by
  unfold fluidSolution
  exact ODE.hasDerivAt_globalSolution _ _ _ _

/-- Integral equation for `fluidSolution`. -/
theorem fluidSolution_eq_integral {μ ρ : ℝ} (hμ : 0 ≤ μ) (y₀ t : ℝ) :
    fluidSolution (ρ := ρ) hμ y₀ t =
      y₀ + ∫ s in (0 : ℝ)..t, fluidDrift μ ρ (fluidSolution (ρ := ρ) hμ y₀ s) := by
  unfold fluidSolution
  exact ODE.globalSolution_eq_integral _ _ _ _

/-- Global solution of the `K`-class fluid ODE system on `Fin K → ℝ`. -/
noncomputable def fluidVecSolution {K : ℕ} {μ ρ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (y₀ : Fin K → ℝ) (t : ℝ) : Fin K → ℝ :=
  ODE.globalSolution (fluidVecDrift μ ρ) (lipschitzWith_fluidVecDrift (ρ := ρ) hμ) y₀ t

/-- Function-level unfolding equation for `fluidVecSolution`. -/
theorem fluidVecSolution_def {K : ℕ} {μ ρ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (y₀ : Fin K → ℝ) :
    fluidVecSolution (ρ := ρ) hμ y₀ =
      ODE.globalSolution (fluidVecDrift μ ρ) (lipschitzWith_fluidVecDrift (ρ := ρ) hμ) y₀ := by
  rfl

/-- Pointwise evaluation of `fluidVecSolution`. -/
@[simp]
theorem fluidVecSolution_apply {K : ℕ} {μ ρ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (y₀ : Fin K → ℝ) (t : ℝ) :
    fluidVecSolution (ρ := ρ) hμ y₀ t =
      ODE.globalSolution (fluidVecDrift μ ρ)
        (lipschitzWith_fluidVecDrift (ρ := ρ) hμ) y₀ t := by
  rfl

/-- Each coordinate of `fluidVecSolution` equals the scalar `fluidSolution` for that class. -/
theorem fluidVecSolution_apply_eq {K : ℕ} {μ ρ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (y₀ : Fin K → ℝ) (t : ℝ) (i : Fin K) :
    fluidVecSolution (ρ := ρ) hμ y₀ t i = fluidSolution (ρ := ρ i) (hμ i) (y₀ i) t := by
  let γ : ℝ → Fin K → ℝ := fun s j ↦ fluidSolution (ρ := ρ j) (hμ j) (y₀ j) s
  have hγ : ∀ s, HasDerivAt γ (fluidVecDrift μ ρ (γ s)) s := by
    intro s
    rw [hasDerivAt_pi]
    intro j
    exact hasDerivAt_fluidSolution (hμ j) (y₀ j) s
  have heq := ODE.eq_globalSolution (fluidVecDrift μ ρ)
    (lipschitzWith_fluidVecDrift (ρ := ρ) hμ) hγ
  have h0 : γ 0 = y₀ := by
    funext j
    exact fluidSolution_zero (hμ j) (y₀ j)
  rw [h0] at heq
  exact congrFun (congrFun heq.symm t) i

/-! ### Closed-Form Solution, Nonnegativity, and Equilibrium Convergence -/

/-- Closed-form exponential curve `(y₀ - 1 / μ) * exp (-μ * t) + 1 / μ` solving the linear
regime `1 - μ * y` of the fluid ODE. -/
noncomputable def fluidSolutionClosedForm (μ y₀ t : ℝ) : ℝ :=
  (y₀ - 1 / μ) * Real.exp (-μ * t) + 1 / μ

/-- Function-level unfolding equation for `fluidSolutionClosedForm`. -/
theorem fluidSolutionClosedForm_def (μ y₀ : ℝ) :
    fluidSolutionClosedForm μ y₀ = fun t ↦ (y₀ - 1 / μ) * Real.exp (-μ * t) + 1 / μ := by
  rfl

/-- Pointwise evaluation of `fluidSolutionClosedForm`. -/
@[simp]
theorem fluidSolutionClosedForm_apply (μ y₀ t : ℝ) :
    fluidSolutionClosedForm μ y₀ t = (y₀ - 1 / μ) * Real.exp (-μ * t) + 1 / μ := by
  rfl

/-- At `t = 0`, `fluidSolutionClosedForm μ y₀ 0 = y₀`. -/
theorem fluidSolutionClosedForm_zero (μ y₀ : ℝ) :
    fluidSolutionClosedForm μ y₀ 0 = y₀ := by
  simp

/-- When `y₀ ≤ 1 / μ`, `fluidSolutionClosedForm` stays bounded by `1 / μ` for all `t`. -/
theorem fluidSolutionClosedForm_le_one_div_of_le {μ y₀ t : ℝ} (hy₀ : y₀ ≤ 1 / μ) :
    fluidSolutionClosedForm μ y₀ t ≤ 1 / μ := by
  rw [fluidSolutionClosedForm_apply]
  have hsub : y₀ - 1 / μ ≤ 0 := sub_nonpos.mpr hy₀
  have hexp : 0 ≤ Real.exp (-μ * t) := (Real.exp_pos _).le
  linarith [mul_nonpos_of_nonpos_of_nonneg hsub hexp]

/-- When `1 / μ ≤ y₀`, `fluidSolutionClosedForm` stays bounded by `y₀` for all `t ≥ 0`. -/
theorem fluidSolutionClosedForm_le_self_of_ge {μ y₀ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t)
    (hy₀ : 1 / μ ≤ y₀) :
    fluidSolutionClosedForm μ y₀ t ≤ y₀ := by
  rw [fluidSolutionClosedForm_apply]
  have hsub : 0 ≤ y₀ - 1 / μ := sub_nonneg.mpr hy₀
  have hexp : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith

/-- If `y₀ ≤ 1 / (μ * ρ)` with `0 < μ`, `0 < ρ ≤ 1`, then `fluidSolutionClosedForm` remains
in `(-∞, 1 / (μ * ρ)]` for all `t ≥ 0`. -/
theorem fluidSolutionClosedForm_le_bound {μ ρ y₀ t : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hy₀ : y₀ ≤ 1 / (μ * ρ)) (ht : 0 ≤ t) :
    fluidSolutionClosedForm μ y₀ t ≤ 1 / (μ * ρ) := by
  rcases le_or_gt y₀ (1 / μ) with h | h
  · have h1 : fluidSolutionClosedForm μ y₀ t ≤ 1 / μ :=
      fluidSolutionClosedForm_le_one_div_of_le h
    have h2 : 1 / μ ≤ 1 / (μ * ρ) := by
      refine one_div_le_one_div_of_le (mul_pos hμ hρ) ?_
      nlinarith
    exact h1.trans h2
  · exact (fluidSolutionClosedForm_le_self_of_ge hμ ht h.le).trans hy₀

/-- Nonnegativity of `fluidSolutionClosedForm` for `0 < μ`, `0 ≤ y₀`, and `0 ≤ t`. -/
theorem fluidSolutionClosedForm_nonneg {μ y₀ t : ℝ} (hμ : 0 < μ) (hy₀ : 0 ≤ y₀)
    (ht : 0 ≤ t) :
    0 ≤ fluidSolutionClosedForm μ y₀ t := by
  rw [fluidSolutionClosedForm_apply]
  have hexp0 : 0 ≤ Real.exp (-μ * t) := (Real.exp_pos _).le
  have hexp1 : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : 0 ≤ y₀ * Real.exp (-μ * t) := mul_nonneg hy₀ hexp0
  have h2 : 0 ≤ (1 / μ) * (1 - Real.exp (-μ * t)) :=
    mul_nonneg (one_div_nonneg.mpr hμ.le) (sub_nonneg.mpr hexp1)
  linarith

/-- `fluidSolutionClosedForm` satisfies `HasDerivAt` with the fluid ODE drift on `[0, ∞)`. -/
theorem hasDerivAt_fluidSolutionClosedForm {μ ρ y₀ t : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hy₀ : y₀ ≤ 1 / (μ * ρ)) (ht : 0 ≤ t) :
    HasDerivAt (fluidSolutionClosedForm μ y₀)
      (fluidDrift μ ρ (fluidSolutionClosedForm μ y₀ t)) t := by
  have hlin : HasDerivAt (fun s ↦ -μ * s) (-μ) t := by
    simpa using (hasDerivAt_id t).const_mul (-μ)
  have hfull : HasDerivAt (fluidSolutionClosedForm μ y₀)
      ((y₀ - 1 / μ) * (Real.exp (-μ * t) * (-μ))) t := by
    have hexp := hlin.exp.const_mul (y₀ - 1 / μ)
    simpa [fluidSolutionClosedForm_def] using hexp.add_const (1 / μ)
  have hbound : fluidSolutionClosedForm μ y₀ t ≤ 1 / (μ * ρ) :=
    fluidSolutionClosedForm_le_bound hμ hρ hρ1 hy₀ ht
  have hmul : μ * fluidSolutionClosedForm μ y₀ t ≤ 1 / ρ := by
    calc
      μ * fluidSolutionClosedForm μ y₀ t ≤ μ * (1 / (μ * ρ)) :=
        mul_le_mul_of_nonneg_left hbound hμ.le
      _ = 1 / ρ := by
        field_simp [hμ.ne', hρ.ne']
  have hdrift : fluidDrift μ ρ (fluidSolutionClosedForm μ y₀ t) =
      (y₀ - 1 / μ) * (Real.exp (-μ * t) * (-μ)) := by
    rw [fluidDrift_eq_of_le hmul, fluidSolutionClosedForm_apply]
    field_simp [hμ.ne']
    ring
  rwa [← hdrift] at hfull

/-- Uniqueness on `[0, ∞)` via the integral Gronwall inequality: when `0 < μ`, `0 < ρ ≤ 1`,
and `y₀ ≤ 1 / (μ * ρ)`, `fluidSolution` coincides with `fluidSolutionClosedForm` for `t ≥ 0`. -/
theorem fluidSolution_eq_closedForm {μ ρ y₀ t : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hy₀ : y₀ ≤ 1 / (μ * ρ)) (ht : 0 ≤ t) :
    fluidSolution (ρ := ρ) hμ.le y₀ t = fluidSolutionClosedForm μ y₀ t := by
  let y := fluidSolution (ρ := ρ) hμ.le y₀
  let z := fluidSolutionClosedForm μ y₀
  let u : ℝ → ℝ := fun s ↦ |y s - z s|
  have hz_intEq : ∀ s ∈ Set.Icc 0 t,
      z s = y₀ + ∫ r in (0 : ℝ)..s, fluidDrift μ ρ (z r) := by
    intro s hs
    have hz_cont : Continuous z := by
      dsimp [z]
      rw [fluidSolutionClosedForm_def]
      fun_prop
    have hdrift_cont : Continuous fun r ↦ fluidDrift μ ρ (z r) :=
      (lipschitzWith_fluidDrift hμ.le).continuous.comp hz_cont
    have hftc : ∫ r in (0 : ℝ)..s, fluidDrift μ ρ (z r) = z s - z 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
        (hdrift_cont.intervalIntegrable 0 s)
      intro r hr
      rw [Set.uIcc_of_le hs.1] at hr
      exact hasDerivAt_fluidSolutionClosedForm hμ hρ hρ1 hy₀ hr.1
    rw [hftc, show z 0 = y₀ from fluidSolutionClosedForm_zero μ y₀]
    ring
  have hy_cont : Continuous y := continuous_fluidSolution hμ.le y₀
  have hz_cont : Continuous z := by
    dsimp [z]
    rw [fluidSolutionClosedForm_def]
    fun_prop
  have hu_cont : Continuous u := (hy_cont.sub hz_cont).abs
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont.continuousOn
  have hu_bdd : ∀ s ∈ Set.Icc 0 t, u s ≤ M := fun s hs ↦ by
    have := hM s hs
    rwa [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] at this
  have hu_le : ∀ s ∈ Set.Icc 0 t, u s ≤ 0 + μ * ∫ r in (0 : ℝ)..s, u r := by
    intro s hs
    have hy_s : y s = y₀ + ∫ r in (0 : ℝ)..s, fluidDrift μ ρ (y r) :=
      fluidSolution_eq_integral hμ.le y₀ s
    have hz_s : z s = y₀ + ∫ r in (0 : ℝ)..s, fluidDrift μ ρ (z r) := hz_intEq s hs
    have hy_drift_cont : Continuous fun r ↦ fluidDrift μ ρ (y r) :=
      (lipschitzWith_fluidDrift hμ.le).continuous.comp hy_cont
    have hz_drift_cont : Continuous fun r ↦ fluidDrift μ ρ (z r) :=
      (lipschitzWith_fluidDrift hμ.le).continuous.comp hz_cont
    have hsub : y s - z s =
        ∫ r in (0 : ℝ)..s, (fluidDrift μ ρ (y r) - fluidDrift μ ρ (z r)) := by
      rw [hy_s, hz_s]
      rw [intervalIntegral.integral_sub (hy_drift_cont.intervalIntegrable 0 s)
        (hz_drift_cont.intervalIntegrable 0 s)]
      ring
    have habs_int : |∫ r in (0 : ℝ)..s, (fluidDrift μ ρ (y r) - fluidDrift μ ρ (z r))| ≤
        ∫ r in (0 : ℝ)..s, |fluidDrift μ ρ (y r) - fluidDrift μ ρ (z r)| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun r ↦ fluidDrift μ ρ (y r) - fluidDrift μ ρ (z r)) hs.1
    have hmono : ∫ r in (0 : ℝ)..s, |fluidDrift μ ρ (y r) - fluidDrift μ ρ (z r)| ≤
        ∫ r in (0 : ℝ)..s, μ * u r := by
      refine intervalIntegral.integral_mono_on hs.1
        ((hy_drift_cont.sub hz_drift_cont).abs.intervalIntegrable 0 s)
        ((continuous_const.mul hu_cont).intervalIntegrable 0 s) fun r _ ↦ ?_
      have hdist := (lipschitzWith_fluidDrift (ρ := ρ) hμ.le).dist_le_mul (y r) (z r)
      rw [Real.dist_eq, Real.dist_eq] at hdist
      exact hdist.trans_eq rfl
    calc
      u s = |y s - z s| := rfl
      _ = |∫ r in (0 : ℝ)..s, (fluidDrift μ ρ (y r) - fluidDrift μ ρ (z r))| := by
        rw [hsub]
      _ ≤ ∫ r in (0 : ℝ)..s, |fluidDrift μ ρ (y r) - fluidDrift μ ρ (z r)| := habs_int
      _ ≤ ∫ r in (0 : ℝ)..s, μ * u r := hmono
      _ = 0 + μ * ∫ r in (0 : ℝ)..s, u r := by
        rw [intervalIntegral.integral_const_mul, zero_add]
  have hgron := le_mul_exp_of_le_add_mul_intervalIntegral ht hμ.le le_rfl
    (hu_cont.intervalIntegrable 0 t) hu_bdd hu_le t ⟨ht, le_rfl⟩
  rw [zero_mul] at hgron
  have hzero : u t = 0 := le_antisymm hgron (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

/-- Nonnegativity of `fluidSolution` on `[0, ∞)` for any `0 ≤ μ`, `ρ : ℝ`, and `0 ≤ y₀`. -/
theorem fluidSolution_nonneg {μ ρ y₀ t : ℝ} (hμ : 0 ≤ μ) (hy₀ : 0 ≤ y₀) (ht : 0 ≤ t) :
    0 ≤ fluidSolution (ρ := ρ) hμ y₀ t := by
  by_contra! hneg
  let y := fluidSolution (ρ := ρ) hμ y₀
  let S : Set ℝ := Set.Icc 0 t ∩ y ⁻¹' Set.Ici 0
  have hy_cont : Continuous y := continuous_fluidSolution hμ y₀
  have hS_compact : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage hy_cont)
  have h0_mem : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, ht⟩, ?_⟩
    change 0 ≤ fluidSolution (ρ := ρ) hμ y₀ 0
    rw [fluidSolution_zero]
    exact hy₀
  have hs₀_mem : sSup S ∈ S := hS_compact.sSup_mem ⟨0, h0_mem⟩
  set s₀ := sSup S
  have hs₀_le : s₀ ≤ t := hs₀_mem.1.2
  have hys₀ : 0 ≤ y s₀ := hs₀_mem.2
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_le fun heq ↦ by
    rw [heq] at hys₀
    exact hneg.not_ge hys₀
  have hmvt : ∃ c ∈ Set.Ioo s₀ t,
      fluidDrift μ ρ (y c) = (y t - y s₀) / (t - s₀) := by
    refine exists_hasDerivAt_eq_slope y (fun r ↦ fluidDrift μ ρ (y r)) hs₀_lt
      hy_cont.continuousOn fun r _ ↦ hasDerivAt_fluidSolution hμ y₀ r
  rcases hmvt with ⟨c, hc, hslope⟩
  have hcs₀ : s₀ < c := hc.1
  have hct : c ≤ t := hc.2.le
  have hc_not : c ∉ S := fun hmem ↦ hcs₀.not_ge (le_csSup hS_compact.bddAbove hmem)
  have hc_icc : c ∈ Set.Icc 0 t := ⟨hs₀_mem.1.1.trans hcs₀.le, hct⟩
  have hyc_neg : y c < 0 := by
    by_contra! hyc
    exact hc_not ⟨hc_icc, hyc⟩
  have hdrift_ge : 1 ≤ fluidDrift μ ρ (y c) := by
    rw [fluidDrift_apply]
    have hmin : min (μ * y c) (1 / ρ) ≤ 0 :=
      min_le_of_left_le (mul_nonpos_of_nonneg_of_nonpos hμ hyc_neg.le)
    linarith
  have hslope_neg : (y t - y s₀) / (t - s₀) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr (hneg.trans_le hys₀)) (sub_pos.mpr hs₀_lt)
  linarith

/-- Equilibrium convergence: when `0 < μ`, `0 < ρ ≤ 1`, and `y₀ ≤ 1 / (μ * ρ)`,
`fluidSolution hμ.le y₀ t → 1 / μ` as `t → ∞`. -/
theorem tendsto_fluidSolution_atTop {μ ρ y₀ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hy₀ : y₀ ≤ 1 / (μ * ρ)) :
    Tendsto (fluidSolution (ρ := ρ) hμ.le y₀) atTop (𝓝 (1 / μ)) := by
  have hclosed : Tendsto (fluidSolutionClosedForm μ y₀) atTop (𝓝 (1 / μ)) := by
    have hmul : Tendsto (fun t : ℝ ↦ -μ * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ)
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-μ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa [fluidSolutionClosedForm_def] using (hexp.const_mul (y₀ - 1 / μ)).add_const (1 / μ)
  refine hclosed.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (fluidSolution_eq_closedForm hμ hρ hρ1 hy₀ ht).symm

/-- Vector equilibrium convergence: `fluidVecSolution` converges to `fun i ↦ 1 / μ i`. -/
theorem tendsto_fluidVecSolution_atTop {K : ℕ} {μ ρ y₀ : Fin K → ℝ}
    (hμ : ∀ i, 0 < μ i) (hρ : ∀ i, 0 < ρ i) (hρ1 : ∀ i, ρ i ≤ 1)
    (hy₀ : ∀ i, y₀ i ≤ 1 / (μ i * ρ i)) :
    Tendsto (fluidVecSolution (ρ := ρ) (fun i ↦ (hμ i).le) y₀) atTop (𝓝 fun i ↦ 1 / μ i) := by
  rw [tendsto_pi_nhds]
  intro i
  have hcoord : Tendsto (fun t ↦ fluidSolution (ρ := ρ i) (hμ i).le (y₀ i) t)
      atTop (𝓝 (1 / μ i)) :=
    tendsto_fluidSolution_atTop (hμ i) (hρ i) (hρ1 i) (hy₀ i)
  refine hcoord.congr fun t ↦ ?_
  exact (fluidVecSolution_apply_eq (ρ := ρ) (fun j ↦ (hμ j).le) y₀ t i).symm

/-! ### Claim 1 Algebraic and Fluid Core -/

/-- Weighted saturation bound `∑ i, (if 1 / μ i ≤ y₀ i then ρ i * μ i * y₀ i else ρ i)`
controlling the fluid load along `[0, ∞)`. -/
noncomputable def claimAlpha {K : ℕ} (μ ρ y₀ : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, by classical exact if 1 / μ i ≤ y₀ i then ρ i * μ i * y₀ i else ρ i

/-- Unfolding lemma for `claimAlpha`. -/
theorem claimAlpha_def {K : ℕ} (μ ρ y₀ : Fin K → ℝ) :
    claimAlpha μ ρ y₀ =
      ∑ i : Fin K, by classical exact if 1 / μ i ≤ y₀ i then ρ i * μ i * y₀ i else ρ i := by
  rfl

/-- Positive uniform coordinate slack `(1 - claimAlpha μ ρ y₀) / (max_i μ_i * ∑ i, ρ_i)`
preserving the total load bound `≤ 1`. -/
noncomputable def claimDelta {K : ℕ} [NeZero K] (μ ρ y₀ : Fin K → ℝ) : ℝ :=
  (1 - claimAlpha μ ρ y₀) / ((Finset.univ.sup' Finset.univ_nonempty μ) * ∑ i : Fin K, ρ i)

/-- Unfolding lemma for `claimDelta`. -/
theorem claimDelta_def {K : ℕ} [NeZero K] (μ ρ y₀ : Fin K → ℝ) :
    claimDelta μ ρ y₀ =
      (1 - claimAlpha μ ρ y₀) /
        ((Finset.univ.sup' Finset.univ_nonempty μ) * ∑ i : Fin K, ρ i) := by
  rfl

/-- Under `∑ i, ρ i < 1` and `y₀ i < 1 / ((∑ j, ρ j) * μ i)`, we have `claimAlpha < 1`. -/
theorem claimAlpha_lt_one {K : ℕ} [NeZero K] {μ ρ y₀ : Fin K → ℝ}
    (hμ : ∀ i, 0 < μ i) (hρ : ∀ i, 0 < ρ i) (hρ_tot : ∑ i : Fin K, ρ i < 1)
    (hy₀ : ∀ i, y₀ i < 1 / ((∑ j : Fin K, ρ j) * μ i)) :
    claimAlpha μ ρ y₀ < 1 := by
  classical
  let ρTot : ℝ := ∑ j : Fin K, ρ j
  obtain ⟨i₀, hi₀⟩ := Finset.univ_nonempty (α := Fin K)
  have hρ_pos : 0 < ρTot :=
    (hρ i₀).trans_le (Finset.single_le_sum (fun j _ ↦ (hρ j).le) hi₀)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin K)),
      (if 1 / μ i ≤ y₀ i then ρ i * μ i * y₀ i else ρ i) < ρ i / ρTot := by
    intro i _
    split_ifs with h
    · have hmul_pos : 0 < ρ i * μ i := mul_pos (hρ i) (hμ i)
      calc
        ρ i * μ i * y₀ i < ρ i * μ i * (1 / (ρTot * μ i)) :=
          mul_lt_mul_of_pos_left (hy₀ i) hmul_pos
        _ = ρ i / ρTot := by
          field_simp [hρ_pos.ne', (hμ i).ne']
    · exact (lt_div_iff₀ hρ_pos).mpr (mul_lt_of_lt_one_right (hρ i) hρ_tot)
  calc
    claimAlpha μ ρ y₀ =
        ∑ i : Fin K, if 1 / μ i ≤ y₀ i then ρ i * μ i * y₀ i else ρ i := by
      rw [claimAlpha_def]
    _ < ∑ i : Fin K, ρ i / ρTot :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hterm
    _ = (∑ i : Fin K, ρ i) / ρTot := by rw [← Finset.sum_div]
    _ = 1 := div_self hρ_pos.ne'

/-- Positivity of the coordinate slack `claimDelta`. -/
theorem claimDelta_pos {K : ℕ} [NeZero K] {μ ρ y₀ : Fin K → ℝ}
    (hμ : ∀ i, 0 < μ i) (hρ : ∀ i, 0 < ρ i) (hρ_tot : ∑ i : Fin K, ρ i < 1)
    (hy₀ : ∀ i, y₀ i < 1 / ((∑ j : Fin K, ρ j) * μ i)) :
    0 < claimDelta μ ρ y₀ := by
  rw [claimDelta_def]
  obtain ⟨i₀, hi₀⟩ := Finset.univ_nonempty (α := Fin K)
  have hμMax_pos : 0 < Finset.univ.sup' Finset.univ_nonempty μ :=
    (hμ i₀).trans_le (Finset.le_sup' μ hi₀)
  have hρTot_pos : 0 < ∑ i : Fin K, ρ i :=
    (hρ i₀).trans_le (Finset.single_le_sum (fun j _ ↦ (hρ j).le) hi₀)
  have halpha := claimAlpha_lt_one hμ hρ hρ_tot hy₀
  exact div_pos (sub_pos.mpr halpha) (mul_pos hμMax_pos hρTot_pos)

/-- For all `t ≥ 0`, the weighted fluid trajectory satisfies
`∑ i, ρ i * μ i * y_i(t) ≤ claimAlpha μ ρ y₀`. -/
theorem sum_mul_fluidSolution_le_claimAlpha {K : ℕ} {μ ρ y₀ : Fin K → ℝ}
    (hμ : ∀ i, 0 < μ i) (hρ : ∀ i, 0 < ρ i) (hρ_tot : ∑ i : Fin K, ρ i < 1)
    (hy₀ : ∀ i, y₀ i < 1 / ((∑ j : Fin K, ρ j) * μ i)) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i : Fin K, ρ i * μ i * fluidSolution (ρ := ρ i) (hμ i).le (y₀ i) t ≤
      claimAlpha μ ρ y₀ := by
  classical
  rw [claimAlpha_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hρi_le_tot : ρ i ≤ ∑ j : Fin K, ρ j :=
    Finset.single_le_sum (fun j _ ↦ (hρ j).le) (Finset.mem_univ i)
  have hρi_le_one : ρ i ≤ 1 := (hρi_le_tot.trans_lt hρ_tot).le
  have hy₀i_le : y₀ i ≤ 1 / (μ i * ρ i) := by
    have hden : μ i * ρ i ≤ (∑ j : Fin K, ρ j) * μ i := by
      rw [mul_comm (μ i) (ρ i)]
      exact mul_le_mul_of_nonneg_right hρi_le_tot (hμ i).le
    exact (hy₀ i).le.trans (one_div_le_one_div_of_le (mul_pos (hμ i) (hρ i)) hden)
  rw [fluidSolution_eq_closedForm (hμ i) (hρ i) hρi_le_one hy₀i_le ht]
  have hmul_nn : 0 ≤ ρ i * μ i := mul_nonneg (hρ i).le (hμ i).le
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left
      (fluidSolutionClosedForm_le_self_of_ge (hμ i) ht h) hmul_nn
  · have hle : fluidSolutionClosedForm (μ i) (y₀ i) t ≤ 1 / μ i :=
      fluidSolutionClosedForm_le_one_div_of_le (le_of_not_ge h)
    calc
      ρ i * μ i * fluidSolutionClosedForm (μ i) (y₀ i) t ≤ ρ i * μ i * (1 / μ i) :=
        mul_le_mul_of_nonneg_left hle hmul_nn
      _ = ρ i := by field_simp [(hμ i).ne']

/-- If `|x i - y_i(t)| ≤ claimDelta μ ρ y₀` for every coordinate `i`, then
`∑ i, ρ i * μ i * x i ≤ 1`. -/
theorem sum_mul_le_one_of_abs_sub_fluidSolution_le {K : ℕ} [NeZero K] {μ ρ y₀ : Fin K → ℝ}
    (hμ : ∀ i, 0 < μ i) (hρ : ∀ i, 0 < ρ i) (hρ_tot : ∑ i : Fin K, ρ i < 1)
    (hy₀ : ∀ i, y₀ i < 1 / ((∑ j : Fin K, ρ j) * μ i)) {t : ℝ} (ht : 0 ≤ t)
    {x : Fin K → ℝ}
    (hx : ∀ i : Fin K, |x i - fluidSolution (ρ := ρ i) (hμ i).le (y₀ i) t| ≤ claimDelta μ ρ y₀) :
    ∑ i : Fin K, ρ i * μ i * x i ≤ 1 := by
  let μMax : ℝ := Finset.univ.sup' Finset.univ_nonempty μ
  let ρTot : ℝ := ∑ i : Fin K, ρ i
  obtain ⟨i₀, hi₀⟩ := Finset.univ_nonempty (α := Fin K)
  have hμMax_pos : 0 < μMax := (hμ i₀).trans_le (Finset.le_sup' μ hi₀)
  have hρTot_pos : 0 < ρTot :=
    (hρ i₀).trans_le (Finset.single_le_sum (fun j _ ↦ (hρ j).le) hi₀)
  have hδ_pos : 0 < claimDelta μ ρ y₀ := claimDelta_pos hμ hρ hρ_tot hy₀
  have hcoord : ∀ i : Fin K, ρ i * μ i * x i ≤
      ρ i * μ i * fluidSolution (ρ := ρ i) (hμ i).le (y₀ i) t +
        ρ i * μMax * claimDelta μ ρ y₀ := by
    intro i
    have hxi : x i ≤ fluidSolution (ρ := ρ i) (hμ i).le (y₀ i) t + claimDelta μ ρ y₀ := by
      linarith [(abs_sub_le_iff.mp (hx i)).1]
    have h1 : ρ i * μ i * x i ≤
        ρ i * μ i * (fluidSolution (ρ := ρ i) (hμ i).le (y₀ i) t + claimDelta μ ρ y₀) :=
      mul_le_mul_of_nonneg_left hxi (mul_nonneg (hρ i).le (hμ i).le)
    have hμ_le : μ i ≤ μMax := Finset.le_sup' μ (Finset.mem_univ i)
    have h2 : ρ i * μ i * claimDelta μ ρ y₀ ≤ ρ i * μMax * claimDelta μ ρ y₀ := by
      refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
      exact mul_le_mul_of_nonneg_left hμ_le (hρ i).le
    linarith
  have hsum_delta : ∑ i : Fin K, ρ i * μMax * claimDelta μ ρ y₀ = 1 - claimAlpha μ ρ y₀ := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    rw [claimDelta_def]
    change ρTot * μMax * ((1 - claimAlpha μ ρ y₀) / (μMax * ρTot)) = 1 - claimAlpha μ ρ y₀
    field_simp [hμMax_pos.ne', hρTot_pos.ne']
  calc
    ∑ i : Fin K, ρ i * μ i * x i ≤
        ∑ i : Fin K, (ρ i * μ i * fluidSolution (ρ := ρ i) (hμ i).le (y₀ i) t +
          ρ i * μMax * claimDelta μ ρ y₀) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (∑ i : Fin K, ρ i * μ i * fluidSolution (ρ := ρ i) (hμ i).le (y₀ i) t) +
          ∑ i : Fin K, ρ i * μMax * claimDelta μ ρ y₀ := Finset.sum_add_distrib
    _ ≤ claimAlpha μ ρ y₀ + (1 - claimAlpha μ ρ y₀) := by
      rw [hsum_delta]
      gcongr
      exact sum_mul_fluidSolution_le_claimAlpha hμ hρ hρ_tot hy₀ ht
    _ = 1 := by ring

/-- Vector-norm version of the uniform coordinate slack load bound via `fluidVecSolution`. -/
theorem sum_mul_le_one_of_dist_fluidVecSolution_le {K : ℕ} [NeZero K] {μ ρ y₀ : Fin K → ℝ}
    (hμ : ∀ i, 0 < μ i) (hρ : ∀ i, 0 < ρ i) (hρ_tot : ∑ i : Fin K, ρ i < 1)
    (hy₀ : ∀ i, y₀ i < 1 / ((∑ j : Fin K, ρ j) * μ i)) {t : ℝ} (ht : 0 ≤ t)
    {x : Fin K → ℝ}
    (hx : dist x (fluidVecSolution (ρ := ρ) (fun i ↦ (hμ i).le) y₀ t) ≤ claimDelta μ ρ y₀) :
    ∑ i : Fin K, ρ i * μ i * x i ≤ 1 := by
  refine sum_mul_le_one_of_abs_sub_fluidSolution_le hμ hρ hρ_tot hy₀ ht fun i ↦ ?_
  have hδ_pos := claimDelta_pos hμ hρ hρ_tot hy₀
  have hcoord := (dist_pi_le_iff hδ_pos.le).mp hx i
  rwa [fluidVecSolution_apply_eq, Real.dist_eq] at hcoord

/-! ### Concrete Three-Class Witness -/

/-- Non-vacuity witness on `K = 3` with `μ = ![0.25, 0.5, 1]`, verifying the explicit
equilibrium `(4, 2, 1)`, positive `claimDelta`, and the weighted-load bound for all `t ≥ 0`. -/
theorem fluidModel_threeClass_witness :
    let μ : Fin 3 → ℝ := ![0.25, 0.5, 1]
    let ρ : Fin 3 → ℝ := ![0.2, 0.25, 0.3]
    let y₀ : Fin 3 → ℝ := ![2, 2.5, 0.5]
    have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ by fin_cases i <;> simp [μ] <;> norm_num
    (fun i : Fin 3 ↦ 1 / μ i) = ![4, 2, 1] ∧
      0 < claimDelta μ ρ y₀ ∧
      Tendsto (fluidVecSolution (ρ := ρ) hμ_nn y₀) atTop (𝓝 ![4, 2, 1]) ∧
      (∀ t : ℝ, 0 ≤ t →
        ∑ i : Fin 3, ρ i * μ i * fluidSolution (ρ := ρ i) (hμ_nn i) (y₀ i) t ≤
          claimAlpha μ ρ y₀) := by
  intro μ ρ y₀ hμ_nn
  have hμ : ∀ i : Fin 3, 0 < μ i := fun i ↦ by
    fin_cases i <;> simp [μ] <;> norm_num
  have hρ : ∀ i : Fin 3, 0 < ρ i := fun i ↦ by
    fin_cases i <;> simp [ρ] <;> norm_num
  have hρ_tot : ∑ i : Fin 3, ρ i < 1 := by
    simp [Fin.sum_univ_three, ρ]
    norm_num
  have hρ1 : ∀ i : Fin 3, ρ i ≤ 1 := fun i ↦ by
    fin_cases i <;> simp [ρ] <;> norm_num
  have hsum : ∑ j : Fin 3, ρ j = 0.75 := by
    simp [Fin.sum_univ_three, ρ]
    norm_num
  have hy₀ : ∀ i : Fin 3, y₀ i < 1 / ((∑ j : Fin 3, ρ j) * μ i) := by
    intro i
    rw [hsum]
    fin_cases i <;> simp [y₀, μ] <;> norm_num
  have hy₀' : ∀ i : Fin 3, y₀ i ≤ 1 / (μ i * ρ i) := fun i ↦ by
    have hρi_le : ρ i ≤ ∑ j : Fin 3, ρ j :=
      Finset.single_le_sum (fun j _ ↦ (hρ j).le) (Finset.mem_univ i)
    have hden : μ i * ρ i ≤ (∑ j : Fin 3, ρ j) * μ i := by
      rw [mul_comm (μ i) (ρ i)]
      exact mul_le_mul_of_nonneg_right hρi_le (hμ i).le
    exact (hy₀ i).le.trans (one_div_le_one_div_of_le (mul_pos (hμ i) (hρ i)) hden)
  have heq : (fun i : Fin 3 ↦ 1 / μ i) = ![4, 2, 1] := by
    funext i
    fin_cases i <;> simp [μ] <;> norm_num
  refine ⟨heq, claimDelta_pos hμ hρ hρ_tot hy₀, ?_, fun t ht ↦ ?_⟩
  · have hlim := tendsto_fluidVecSolution_atTop hμ hρ hρ1 hy₀'
    rw [heq] at hlim
    refine hlim.congr fun t ↦ ?_
    rfl
  · exact sum_mul_fluidSolution_le_claimAlpha hμ hρ hρ_tot hy₀ ht

end Papers.arxiv_2011_10521
