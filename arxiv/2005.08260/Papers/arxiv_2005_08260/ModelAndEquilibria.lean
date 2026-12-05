module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina V. Gromova, Anna V. Tur, Polina
   I. Barsuk, "A Pollution Control Problem for the Aluminum Production in Eastern Siberia:
   Differential Game Approach", arXiv:2005.08260, https://arxiv.org/abs/2005.08260. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Differential Game Model and Open-Loop Equilibria for Pollution Control

This module formalizes Section 2, Section 2.1, and Section 2.2 of Gromova, Tur, and Barsuk
(`arXiv:2005.08260v1`), studying an $n$-player open-loop differential game of pollution control
with linear self-cleaning stock dynamics and quadratic instantaneous net revenues:

- **Differential game model** (Section 2): quadratic net revenue $R_i(u_i) = u_i(b_i - u_i/2)$,
  admissible open-loop controls $u_i \in C([t_0, T], [0, b_i])$, linear pollution stock dynamics
  $\dot{x}(t) = \sum_{i=1}^n u_i(t) - \delta x(t)$ with $x(t_0) = x_0$, individual payoffs
  $K_i$, and joint payoff $\sum_{i=1}^n K_i$.
- **Open-loop Nash equilibrium** (Section 2.1): adjoint variables $\psi_i$, interior and
  boundary-switched open-loop Nash strategies $u_i^{\mathrm{NE}}$, switching-time upper bound
  $\overline{t}_i \le T - b_i / d_i$ (repairing the paper's reversed inequality sign), closed-form
  equilibrium trajectory $x^{\mathrm{NE}}(t)$, and global verification of
  `GameTheory.IsNashEquilibriumOn` via Pontryagin Hamiltonian maximization.
- **Cooperative solution** (Section 2.2): interior and boundary-switched socially optimal
  controls $u_i^*$, switching-time upper bound $\widetilde{t}_i \le T - b_i / d_N$, closed-form
  cooperative trajectory $x^*(t)$, global maximization of the joint payoff, and strict
  comparison of total emissions and pollution stocks between Nash and cooperative regimes.

## Main declarations

- `Papers.arxiv_2005_08260.revenue`, `admissibleControlSet`, `stateTrajectory`,
  `playerPayoff`, `jointPayoff`, `jointPayoff_eq_integral`: model definitions and ODE uniqueness.
- `Papers.arxiv_2005_08260.nashAdjoint`, `nashControl`, `switchedNashControl`,
  `nashSwitchingTime`, `nashTrajectory`, `isNashEquilibriumOn_switchedNashControl`,
  `isNashEquilibriumOn_nashControl`, `isNashEquilibriumOn_nashControl_of_mul_le`,
  `isNashEquilibriumOn_nashControl_of_T_le`: open-loop Nash equilibrium characterization.
- `Papers.arxiv_2005_08260.coopControl`, `switchedCoopControl`, `coopSwitchingTime`,
  `coopTrajectory`, `jointPayoff_le_switchedCoopControl`, `jointPayoff_le_coopControl`,
  `jointPayoff_le_coopControl_of_mul_le`, `jointPayoff_le_coopControl_of_T_le`,
  `sum_coopControl_lt_sum_nashControl`, `coopTrajectory_lt_nashTrajectory`: cooperative solution
  and Nash-vs.-cooperative comparisons.

## Source correspondence

- `Gromova_Tur_Barsuk.tex`, Section 2 eqs. (1)–(2) (lines
  183–211), Section 2.1 eqs. (3)–(6) (lines 214–267), and Section 2.2 eqs. (7)–(10) (lines
  270–332), `arXiv:2005.08260v1`.

## Formalization notes

- Reversed switching-time inequality signs in Section 2.1 (line 264) and Section 2.2 (line 329),
  repaired in `nashSwitchingTime_le` and `coopSwitchingTime_le` and disproved in
  `Papers.arxiv_2005_08260.ErrataCounterexamples`; see `README.md` (`## Formalization Notes`).

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2005_08260

open GameTheory

section Helpers

private lemma continuousOn_sum {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {S : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hrest : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) MeasureTheory.volume a b := by
      convert IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) using 1
      ext x
      simp [Finset.sum_apply]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hrest,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

end Helpers

section Model

variable {ι : Type*}

/-- Instantaneous net revenue $R_i(u) = u (b_i - u / 2)$ of player $i$ at emission rate $u$. -/
@[expose] noncomputable def revenue (b : ι → ℝ) (i : ι) (u : ℝ) : ℝ :=
  u * (b i - u / 2)

/-- Evaluation lemma for `revenue`. -/
@[simp, grind =]
theorem revenue_apply (b : ι → ℝ) (i : ι) (u : ℝ) :
    revenue b i u = u * (b i - u / 2) :=
  rfl

/-- Set of admissible open-loop controls for player $i$ on $[t_0, T]$: continuous functions taking
values in $[0, b_i]$. -/
@[expose] def admissibleControlSet (b : ι → ℝ) (t₀ T : ℝ) (i : ι) : Set (ℝ → ℝ) :=
  {u | ContinuousOn u (Set.Icc t₀ T) ∧ ∀ t ∈ Set.Icc t₀ T, u t ∈ Set.Icc 0 (b i)}

/-- Membership characterization for `admissibleControlSet`. -/
@[simp, grind =]
theorem mem_admissibleControlSet_iff {b : ι → ℝ} {t₀ T : ℝ} {i : ι} {u : ℝ → ℝ} :
    u ∈ admissibleControlSet b t₀ T i ↔
      ContinuousOn u (Set.Icc t₀ T) ∧ ∀ t ∈ Set.Icc t₀ T, u t ∈ Set.Icc 0 (b i) :=
  Iff.rfl

/-- Pollution stock trajectory $x(t)$ solving $\dot{x}(t) = \sum_i u_i(t) - \delta x(t)$ with
initial condition $x(t_0) = x_0$ via variation of constants. -/
@[expose] noncomputable def stateTrajectory [Fintype ι] (t₀ x₀ δ : ℝ)
    (u : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  x₀ * Real.exp (-δ * (t - t₀)) +
    ∫ s in t₀..t, Real.exp (-δ * (t - s)) * ∑ i : ι, u i s

/-- Evaluation lemma for `stateTrajectory`. -/
theorem stateTrajectory_apply [Fintype ι] (t₀ x₀ δ : ℝ) (u : ι → ℝ → ℝ) (t : ℝ) :
    stateTrajectory t₀ x₀ δ u t =
      x₀ * Real.exp (-δ * (t - t₀)) +
        ∫ s in t₀..t, Real.exp (-δ * (t - s)) * ∑ i : ι, u i s :=
  rfl

/-- Initial condition $x(t_0) = x_0$ for `stateTrajectory`. -/
@[simp]
theorem stateTrajectory_at_t₀ [Fintype ι] (t₀ x₀ δ : ℝ) (u : ι → ℝ → ℝ) :
    stateTrajectory t₀ x₀ δ u t₀ = x₀ := by
  simp [stateTrajectory_apply]

private theorem stateTrajectory_eq_mul_exp [Fintype ι] (t₀ x₀ δ : ℝ) (u : ι → ℝ → ℝ) (t : ℝ) :
    stateTrajectory t₀ x₀ δ u t =
      Real.exp (-δ * t) *
        (x₀ * Real.exp (δ * t₀) + ∫ s in t₀..t, Real.exp (δ * s) * ∑ i : ι, u i s) := by
  rw [stateTrajectory_apply]
  have h1 : x₀ * Real.exp (-δ * (t - t₀)) = Real.exp (-δ * t) * (x₀ * Real.exp (δ * t₀)) := by
    have hexp : -δ * (t - t₀) = -δ * t + δ * t₀ := by ring
    rw [hexp, Real.exp_add]
    ring
  have h2 :
      (∫ s in t₀..t, Real.exp (-δ * (t - s)) * ∑ i : ι, u i s) =
        Real.exp (-δ * t) * ∫ s in t₀..t, Real.exp (δ * s) * ∑ i : ι, u i s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hexp : -δ * (t - s) = -δ * t + δ * s := by ring
    rw [hexp, Real.exp_add]
    ring
  rw [h1, h2, mul_add]

private theorem continuousOn_stateTrajectory [Fintype ι] {t₀ T x₀ δ : ℝ} {u : ι → ℝ → ℝ}
    (ht₀ : t₀ ≤ T) (hu : ∀ i, ContinuousOn (u i) (Set.Icc t₀ T)) :
    ContinuousOn (stateTrajectory t₀ x₀ δ u) (Set.Icc t₀ T) := by
  have heq :
      stateTrajectory t₀ x₀ δ u =
        fun r ↦ Real.exp (-δ * r) *
          (x₀ * Real.exp (δ * t₀) + ∫ s in t₀..r, Real.exp (δ * s) * ∑ i : ι, u i s) :=
    funext (stateTrajectory_eq_mul_exp t₀ x₀ δ u)
  rw [heq]
  have hint_uIcc :
      MeasureTheory.IntegrableOn (fun s ↦ Real.exp (δ * s) * ∑ i : ι, u i s)
        (Set.uIcc t₀ T) MeasureTheory.volume := by
    rw [Set.uIcc_of_le ht₀]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_sum Finset.univ fun i _ ↦ hu i)).integrableOn_Icc
  refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
    (continuousOn_const.add
      ((intervalIntegral.continuousOn_primitive_interval hint_uIcc).mono Set.Icc_subset_uIcc))

private theorem hasDerivAt_stateTrajectory_of_continuousOn [Fintype ι] (t₀ T x₀ δ : ℝ)
    {u : ι → ℝ → ℝ} (hu : ∀ i, ContinuousOn (u i) (Set.Icc t₀ T)) {t : ℝ}
    (ht : t ∈ Set.Ioo t₀ T) :
    HasDerivAt (stateTrajectory t₀ x₀ δ u)
      (∑ i : ι, u i t - δ * stateTrajectory t₀ x₀ δ u t) t := by
  have hsum_cont : ContinuousOn (fun s ↦ Real.exp (δ * s) * ∑ i : ι, u i s) (Set.Icc t₀ T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_sum Finset.univ fun i _ ↦ hu i)
  have ht₀T : t₀ ≤ T := ht.1.le.trans ht.2.le
  have hint :
      IntervalIntegrable (fun s ↦ Real.exp (δ * s) * ∑ i : ι, u i s) MeasureTheory.volume t₀ T :=
    hsum_cont.intervalIntegrable_of_Icc ht₀T
  have hmeas :
      StronglyMeasurableAtFilter
        (fun s ↦ Real.exp (δ * s) * ∑ i : ι, u i s) (nhds t) MeasureTheory.volume :=
    ContinuousOn.stronglyMeasurableAtFilter (s := Set.Ioo t₀ T) isOpen_Ioo
      (hsum_cont.mono Set.Ioo_subset_Icc_self) t ht
  have hIcc_nhds : Set.Icc t₀ T ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  have hcat : ContinuousAt (fun s ↦ Real.exp (δ * s) * ∑ i : ι, u i s) t :=
    hsum_cont.continuousAt hIcc_nhds
  have ht_uIcc : t ∈ Set.uIcc t₀ T := Set.Icc_subset_uIcc (Set.mem_Icc_of_Ioo ht)
  have hint_deriv :
      HasDerivAt (fun r ↦ ∫ s in t₀..r, Real.exp (δ * s) * ∑ i : ι, u i s)
        (Real.exp (δ * t) * ∑ i : ι, u i t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hint.mono_set (Set.uIcc_subset_uIcc_left ht_uIcc)) hmeas hcat
  have hexp_deriv : HasDerivAt (fun r ↦ Real.exp (-δ * r)) (-δ * Real.exp (-δ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-δ)).exp
  have hprod := hexp_deriv.mul (hint_deriv.const_add (x₀ * Real.exp (δ * t₀)))
  have heq :
      stateTrajectory t₀ x₀ δ u =
        fun r ↦ Real.exp (-δ * r) *
          (x₀ * Real.exp (δ * t₀) + ∫ s in t₀..r, Real.exp (δ * s) * ∑ i : ι, u i s) :=
    funext (stateTrajectory_eq_mul_exp t₀ x₀ δ u)
  rw [heq]
  convert hprod using 1
  dsimp only
  have hcancel : Real.exp (-δ * t) * Real.exp (δ * t) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    ∑ i : ι, u i t -
        δ * (Real.exp (-δ * t) *
          (x₀ * Real.exp (δ * t₀) + ∫ s in t₀..t, Real.exp (δ * s) * ∑ i : ι, u i s))
      = (-δ * Real.exp (-δ * t)) *
          (x₀ * Real.exp (δ * t₀) + ∫ s in t₀..t, Real.exp (δ * s) * ∑ i : ι, u i s) +
        (Real.exp (-δ * t) * Real.exp (δ * t)) * ∑ i : ι, u i t := by
          rw [hcancel]
          ring
    _ = (-δ * Real.exp (-δ * t)) *
          (x₀ * Real.exp (δ * t₀) + ∫ s in t₀..t, Real.exp (δ * s) * ∑ i : ι, u i s) +
        Real.exp (-δ * t) * (Real.exp (δ * t) * ∑ i : ι, u i t) := by ring

/-- Differentiability of `stateTrajectory` when every control $u_i$ is continuous. -/
theorem hasDerivAt_stateTrajectory [Fintype ι] {t₀ x₀ δ : ℝ} {u : ι → ℝ → ℝ}
    (hu : ∀ i, Continuous (u i)) (t : ℝ) :
    HasDerivAt (stateTrajectory t₀ x₀ δ u)
      (∑ i : ι, u i t - δ * stateTrajectory t₀ x₀ δ u t) t := by
  have hsum_cont : Continuous (fun s ↦ Real.exp (δ * s) * ∑ i : ι, u i s) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_sum Finset.univ fun i _ ↦ hu i)
  have hint_deriv :
      HasDerivAt (fun r ↦ ∫ s in t₀..r, Real.exp (δ * s) * ∑ i : ι, u i s)
        (Real.exp (δ * t) * ∑ i : ι, u i t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hsum_cont.intervalIntegrable t₀ t)
      (hsum_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
      hsum_cont.continuousAt
  have hexp_deriv : HasDerivAt (fun r ↦ Real.exp (-δ * r)) (-δ * Real.exp (-δ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-δ)).exp
  have hprod := hexp_deriv.mul (hint_deriv.const_add (x₀ * Real.exp (δ * t₀)))
  have heq :
      stateTrajectory t₀ x₀ δ u =
        fun r ↦ Real.exp (-δ * r) *
          (x₀ * Real.exp (δ * t₀) + ∫ s in t₀..r, Real.exp (δ * s) * ∑ i : ι, u i s) :=
    funext (stateTrajectory_eq_mul_exp t₀ x₀ δ u)
  rw [heq]
  convert hprod using 1
  dsimp only
  have hcancel : Real.exp (-δ * t) * Real.exp (δ * t) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    ∑ i : ι, u i t -
        δ * (Real.exp (-δ * t) *
          (x₀ * Real.exp (δ * t₀) + ∫ s in t₀..t, Real.exp (δ * s) * ∑ i : ι, u i s))
      = (-δ * Real.exp (-δ * t)) *
          (x₀ * Real.exp (δ * t₀) + ∫ s in t₀..t, Real.exp (δ * s) * ∑ i : ι, u i s) +
        (Real.exp (-δ * t) * Real.exp (δ * t)) * ∑ i : ι, u i t := by
          rw [hcancel]
          ring
    _ = (-δ * Real.exp (-δ * t)) *
          (x₀ * Real.exp (δ * t₀) + ∫ s in t₀..t, Real.exp (δ * s) * ∑ i : ι, u i s) +
        Real.exp (-δ * t) * (Real.exp (δ * t) * ∑ i : ι, u i t) := by ring

/-- Derivative identity $\dot{x}(t) = \sum_{i=1}^n u_i(t) - \delta x(t)$ for `stateTrajectory`. -/
theorem deriv_stateTrajectory [Fintype ι] {t₀ x₀ δ : ℝ} {u : ι → ℝ → ℝ}
    (hu : ∀ i, Continuous (u i)) (t : ℝ) :
    deriv (stateTrajectory t₀ x₀ δ u) t =
      ∑ i : ι, u i t - δ * stateTrajectory t₀ x₀ δ u t :=
  (hasDerivAt_stateTrajectory hu t).deriv

/-- Uniqueness of solutions to the linear stock ODE $\dot{x}(t) = \sum_i u_i(t) - \delta x(t)$
with $x(t_0) = x_0$. -/
theorem eq_stateTrajectory_of_hasDerivAt [Fintype ι] {t₀ x₀ δ : ℝ} {u : ι → ℝ → ℝ} {x : ℝ → ℝ}
    (hu : ∀ i, Continuous (u i)) (hx₀ : x t₀ = x₀)
    (hx : ∀ t, HasDerivAt x (∑ i : ι, u i t - δ * x t) t) (t : ℝ) :
    x t = stateTrajectory t₀ x₀ δ u t := by
  have hg_deriv :
      ∀ s, HasDerivAt (fun r ↦ Real.exp (δ * r) * x r) (Real.exp (δ * s) * ∑ i : ι, u i s) s := by
    intro s
    have hexp : HasDerivAt (fun r ↦ Real.exp (δ * r)) (δ * Real.exp (δ * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul δ).exp
    convert hexp.mul (hx s) using 1
    ring
  have hg_int :
      IntervalIntegrable (fun s ↦ Real.exp (δ * s) * ∑ i : ι, u i s) MeasureTheory.volume t₀ t :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_sum Finset.univ fun i _ ↦ hu i)).intervalIntegrable t₀ t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s) hg_int
  rw [hx₀] at hftc
  rw [stateTrajectory_eq_mul_exp, hftc]
  have hcancel : Real.exp (-δ * t) * Real.exp (δ * t) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    x t = (Real.exp (-δ * t) * Real.exp (δ * t)) * x t := by rw [hcancel, one_mul]
    _ = Real.exp (-δ * t) *
          (x₀ * Real.exp (δ * t₀) + (Real.exp (δ * t) * x t - Real.exp (δ * t₀) * x₀)) := by
          ring

/-- Payoff functional $K_i(x_0, T - t_0, u) = \int_{t_0}^T (R_i(u_i(s)) - d_i x(s))\,ds$ of
player $i$. -/
@[expose] noncomputable def playerPayoff [Fintype ι] (b d : ι → ℝ) (t₀ T x₀ δ : ℝ)
    (u : ι → ℝ → ℝ) (i : ι) : ℝ :=
  ∫ s in t₀..T, (revenue b i (u i s) - d i * stateTrajectory t₀ x₀ δ u s)

/-- Evaluation lemma for `playerPayoff`. -/
theorem playerPayoff_apply [Fintype ι] (b d : ι → ℝ) (t₀ T x₀ δ : ℝ)
    (u : ι → ℝ → ℝ) (i : ι) :
    playerPayoff b d t₀ T x₀ δ u i =
      ∫ s in t₀..T, (revenue b i (u i s) - d i * stateTrajectory t₀ x₀ δ u s) :=
  rfl

/-- Joint payoff $\sum_{i=1}^n K_i(x_0, T - t_0, u)$ of all players. -/
@[expose] noncomputable def jointPayoff [Fintype ι] (b d : ι → ℝ) (t₀ T x₀ δ : ℝ)
    (u : ι → ℝ → ℝ) : ℝ :=
  ∑ i : ι, playerPayoff b d t₀ T x₀ δ u i

/-- Evaluation lemma for `jointPayoff`. -/
theorem jointPayoff_apply [Fintype ι] (b d : ι → ℝ) (t₀ T x₀ δ : ℝ)
    (u : ι → ℝ → ℝ) :
    jointPayoff b d t₀ T x₀ δ u = ∑ i : ι, playerPayoff b d t₀ T x₀ δ u i :=
  rfl

/-- Single-integral representation $\int_{t_0}^T (\sum_i R_i(u_i(s)) - d_N x(s))\,ds$ of the
joint payoff on $[t_0, T]$ ($t_0 \le T$). -/
theorem jointPayoff_eq_integral [Fintype ι] {b d : ι → ℝ} {t₀ T x₀ δ : ℝ} (ht₀ : t₀ ≤ T)
    {u : ι → ℝ → ℝ} (hu : ∀ i, ContinuousOn (u i) (Set.Icc t₀ T)) :
    jointPayoff b d t₀ T x₀ δ u =
      ∫ s in t₀..T, (∑ i : ι, revenue b i (u i s) -
        (∑ i : ι, d i) * stateTrajectory t₀ x₀ δ u s) := by
  have hx_cont := continuousOn_stateTrajectory (x₀ := x₀) (δ := δ) ht₀ hu
  have hint_i :
      ∀ i ∈ (Finset.univ : Finset ι),
        IntervalIntegrable (fun s ↦ revenue b i (u i s) - d i * stateTrajectory t₀ x₀ δ u s)
          MeasureTheory.volume t₀ T := by
    intro i _
    have hrev : ContinuousOn (fun s ↦ revenue b i (u i s)) (Set.Icc t₀ T) :=
      (hu i).mul (continuousOn_const.sub ((hu i).div_const 2))
    exact (hrev.sub (continuousOn_const.mul hx_cont)).intervalIntegrable_of_Icc ht₀
  rw [jointPayoff]
  simp only [playerPayoff]
  rw [← integral_sum Finset.univ hint_i]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp [Finset.sum_sub_distrib, Finset.sum_mul]

end Model

section NashEquilibrium

variable {ι : Type*}

/-- Costate (adjoint) variable $\psi_i(t) = \frac{d_i}{\delta}(e^{\delta(t - T)} - 1)$ for
player $i$ in the open-loop Nash equilibrium. -/
@[expose] noncomputable def nashAdjoint (d : ι → ℝ) (δ T : ℝ) (i : ι) (t : ℝ) : ℝ :=
  (d i / δ) * (Real.exp (δ * (t - T)) - 1)

/-- Transversality condition $\psi_i(T) = 0$. -/
@[simp]
theorem nashAdjoint_at_T (d : ι → ℝ) (δ T : ℝ) (i : ι) :
    nashAdjoint d δ T i T = 0 := by
  rw [nashAdjoint, sub_self, mul_zero, Real.exp_zero, sub_self, mul_zero]

/-- Adjoint differential equation $\dot{\psi}_i(t) = d_i + \delta \psi_i(t)$ for $\delta \ne 0$. -/
theorem hasDerivAt_nashAdjoint (d : ι → ℝ) {δ : ℝ} (hδ : δ ≠ 0) (T : ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (nashAdjoint d δ T i) (d i + δ * nashAdjoint d δ T i t) t := by
  have hexp :
      HasDerivAt (fun r ↦ Real.exp (δ * (r - T))) (δ * Real.exp (δ * (t - T))) t := by
    have hlin : HasDerivAt (fun r ↦ δ * (r - T)) δ t := by
      simpa using ((hasDerivAt_id t).sub_const T).const_mul δ
    simpa [mul_comm] using hlin.exp
  have hfull := (hexp.sub_const 1).const_mul (d i / δ)
  have heq : (d i / δ) * (δ * Real.exp (δ * (t - T))) = d i + δ * nashAdjoint d δ T i t := by
    simp only [nashAdjoint]
    field_simp [hδ]
    ring
  rw [heq] at hfull
  exact hfull

/-- Interior open-loop Nash control $u_i^{\mathrm{NE}}(t) = b_i - \frac{d_i}{\delta} +
\frac{d_i}{\delta} e^{\delta(t - T)}$ of player $i$. -/
@[expose] noncomputable def nashControl (b d : ι → ℝ) (δ T : ℝ) (i : ι) (t : ℝ) : ℝ :=
  b i - d i / δ + (d i / δ) * Real.exp (δ * (t - T))

/-- Evaluation lemma for `nashControl`. -/
theorem nashControl_apply (b d : ι → ℝ) (δ T : ℝ) (i : ι) (t : ℝ) :
    nashControl b d δ T i t = b i - d i / δ + (d i / δ) * Real.exp (δ * (t - T)) :=
  rfl

/-- Relation $u_i^{\mathrm{NE}}(t) = b_i + \psi_i(t)$ between Nash control and adjoint variable. -/
theorem nashControl_eq_add_nashAdjoint (b d : ι → ℝ) (δ T : ℝ) (i : ι) (t : ℝ) :
    nashControl b d δ T i t = b i + nashAdjoint d δ T i t := by
  simp only [nashControl, nashAdjoint]
  ring

/-- Continuity of `nashControl`. -/
theorem continuous_nashControl (b d : ι → ℝ) (δ T : ℝ) (i : ι) :
    Continuous (nashControl b d δ T i) := by
  unfold nashControl
  fun_prop

/-- Boundary-clamped open-loop Nash control $\max(0, u_i^{\mathrm{NE}}(t))$ handling the corner
regime $\delta < d_i / b_i$. -/
@[expose] noncomputable def switchedNashControl (b d : ι → ℝ) (δ T : ℝ) (i : ι) (t : ℝ) : ℝ :=
  max 0 (nashControl b d δ T i t)

/-- Continuity of `switchedNashControl`. -/
theorem continuous_switchedNashControl (b d : ι → ℝ) (δ T : ℝ) (i : ι) :
    Continuous (switchedNashControl b d δ T i) :=
  continuous_const.max (continuous_nashControl b d δ T i)

/-- Switching time $\overline{t}_i = T + \frac{1}{\delta} \ln(1 - b_i \delta / d_i)$ at which
$u_i^{\mathrm{NE}}(\overline{t}_i) = 0$. -/
@[expose] noncomputable def nashSwitchingTime (b d : ι → ℝ) (δ T : ℝ) (i : ι) : ℝ :=
  T + (1 / δ) * Real.log (1 - b i * δ / d i)

/-- Under the interior condition $d_i / b_i \le \delta$, $u_i^{\mathrm{NE}}(t) \in [0, b_i]$
for every $t \le T$. -/
theorem nashControl_mem_Icc_of_le_delta {b d : ι → ℝ} {δ T t : ℝ} {i : ι}
    (hδ : 0 < δ) (hb : 0 < b i) (hd : 0 ≤ d i) (hdelta : d i / b i ≤ δ) (ht : t ≤ T) :
    nashControl b d δ T i t ∈ Set.Icc 0 (b i) := by
  have hd_le : d i / δ ≤ b i := by
    rw [div_le_iff₀ hδ]
    have := (div_le_iff₀ hb).mp hdelta
    linarith
  have hnonneg_coeff : 0 ≤ d i / δ := div_nonneg hd hδ.le
  have hexp_pos : 0 < Real.exp (δ * (t - T)) := Real.exp_pos _
  have hexp_le : Real.exp (δ * (t - T)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  refine ⟨?_, ?_⟩
  · unfold nashControl
    nlinarith
  · unfold nashControl
    nlinarith

/-- Admissibility of `nashControl` on $[t_0, T]$ under $d_i / b_i \le \delta$. -/
theorem nashControl_mem_admissibleControlSet {b d : ι → ℝ} {δ t₀ T : ℝ} {i : ι}
    (hδ : 0 < δ) (hb : 0 < b i) (hd : 0 ≤ d i) (hdelta : d i / b i ≤ δ) :
    nashControl b d δ T i ∈ admissibleControlSet b t₀ T i :=
  ⟨(continuous_nashControl b d δ T i).continuousOn,
    fun _ ht ↦ nashControl_mem_Icc_of_le_delta hδ hb hd hdelta ht.2⟩

/-- Admissibility of `switchedNashControl` on $[t_0, T]$ for all parameters $\delta > 0$,
$b_i \ge 0$, $d_i \ge 0$. -/
theorem switchedNashControl_mem_admissibleControlSet {b d : ι → ℝ} {δ t₀ T : ℝ} {i : ι}
    (hδ : 0 < δ) (hb : 0 ≤ b i) (hd : 0 ≤ d i) :
    switchedNashControl b d δ T i ∈ admissibleControlSet b t₀ T i := by
  refine ⟨(continuous_switchedNashControl b d δ T i).continuousOn, fun t ht ↦ ⟨le_max_left _ _, ?_⟩⟩
  refine max_le hb ?_
  have hnonneg_coeff : 0 ≤ d i / δ := div_nonneg hd hδ.le
  have hexp_le : Real.exp (δ * (t - T)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [ht.2]
  unfold nashControl
  nlinarith

private lemma switching_arg_pos {b d δ : ℝ} (hδ : 0 < δ) (hb : 0 < b) (hdelta : δ < d / b) :
    0 < d ∧ 0 < 1 - b * δ / d := by
  have hbd : b * δ < d := by
    have := (lt_div_iff₀ hb).mp hdelta
    linarith
  have hd_pos : 0 < d := lt_trans (mul_pos hb hδ) hbd
  refine ⟨hd_pos, ?_⟩
  rw [sub_pos, div_lt_one hd_pos]
  exact hbd

/-- Sign characterization of $u_i^{\mathrm{NE}}(t)$ relative to $\overline{t}_i$ when
$\delta < d_i / b_i$. -/
theorem nashControl_le_zero_iff_le_nashSwitchingTime {b d : ι → ℝ} {δ T t : ℝ} {i : ι}
    (hδ : 0 < δ) (hb : 0 < b i) (hdelta : δ < d i / b i) :
    nashControl b d δ T i t ≤ 0 ↔ t ≤ nashSwitchingTime b d δ T i := by
  obtain ⟨hd_pos, harg_pos⟩ := switching_arg_pos hδ hb hdelta
  unfold nashControl nashSwitchingTime
  constructor
  · intro hle
    have hexp : Real.exp (δ * (t - T)) ≤ 1 - b i * δ / d i := by
      have hmul : (d i / δ) * Real.exp (δ * (t - T)) ≤ (d i / δ) * (1 - b i * δ / d i) := by
        have hid : (d i / δ) * (1 - b i * δ / d i) = d i / δ - b i := by
          field_simp [hδ.ne', hd_pos.ne']
        linarith
      exact le_of_mul_le_mul_left hmul (div_pos hd_pos hδ)
    have hlog : δ * (t - T) ≤ Real.log (1 - b i * δ / d i) :=
      (Real.le_log_iff_exp_le harg_pos).mpr hexp
    have hdiv : t - T ≤ (1 / δ) * Real.log (1 - b i * δ / d i) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]
      linarith
    linarith
  · intro hle
    have hdiv : t - T ≤ (1 / δ) * Real.log (1 - b i * δ / d i) := by linarith
    have hlog : δ * (t - T) ≤ Real.log (1 - b i * δ / d i) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ] at hdiv
      linarith
    have hexp : Real.exp (δ * (t - T)) ≤ 1 - b i * δ / d i :=
      (Real.le_log_iff_exp_le harg_pos).mp hlog
    have hmul : (d i / δ) * Real.exp (δ * (t - T)) ≤ (d i / δ) * (1 - b i * δ / d i) :=
      mul_le_mul_of_nonneg_left hexp (div_nonneg hd_pos.le hδ.le)
    have hid : (d i / δ) * (1 - b i * δ / d i) = d i / δ - b i := by
      field_simp [hδ.ne', hd_pos.ne']
    linarith

/-- Piecewise representation of the switched Nash control around $\overline{t}_i$. -/
theorem switchedNashControl_eq_piecewise {b d : ι → ℝ} {δ T t : ℝ} {i : ι}
    (hδ : 0 < δ) (hb : 0 < b i) (hdelta : δ < d i / b i) :
    (t ≤ nashSwitchingTime b d δ T i → switchedNashControl b d δ T i t = 0) ∧
      (nashSwitchingTime b d δ T i ≤ t →
        switchedNashControl b d δ T i t = nashControl b d δ T i t) := by
  refine ⟨fun hle ↦ max_eq_left
    ((nashControl_le_zero_iff_le_nashSwitchingTime hδ hb hdelta).mpr hle), fun hge ↦ ?_⟩
  refine max_eq_right ?_
  by_contra hlt
  push Not at hlt
  have hle := (nashControl_le_zero_iff_le_nashSwitchingTime hδ hb hdelta).mp hlt.le
  have heq : t = nashSwitchingTime b d δ T i := le_antisymm hle hge
  subst heq
  have hzero : nashControl b d δ T i (nashSwitchingTime b d δ T i) = 0 := by
    obtain ⟨hd_pos, harg_pos⟩ := switching_arg_pos hδ hb hdelta
    unfold nashControl nashSwitchingTime
    have harg :
        δ * (T + 1 / δ * Real.log (1 - b i * δ / d i) - T) = Real.log (1 - b i * δ / d i) := by
      field_simp [hδ.ne']
      ring
    rw [harg, Real.exp_log harg_pos]
    field_simp [hδ.ne', hd_pos.ne']
    ring
  linarith

/-- Upper bound $\overline{t}_i \le T - b_i / d_i$ on the Nash switching time (repairing the
paper's reversed inequality direction). -/
theorem nashSwitchingTime_le {b d : ι → ℝ} {δ T : ℝ} {i : ι}
    (hδ : 0 < δ) (hb : 0 < b i) (hdelta : δ < d i / b i) :
    nashSwitchingTime b d δ T i ≤ T - b i / d i := by
  obtain ⟨hd_pos, harg_pos⟩ := switching_arg_pos hδ hb hdelta
  have hlog : Real.log (1 - b i * δ / d i) ≤ -(b i * δ / d i) := by
    linarith [Real.log_le_sub_one_of_pos harg_pos]
  unfold nashSwitchingTime
  have hmul : (1 / δ) * Real.log (1 - b i * δ / d i) ≤ -(b i / d i) := by
    calc
      (1 / δ) * Real.log (1 - b i * δ / d i) ≤ (1 / δ) * (-(b i * δ / d i)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = -(b i / d i) := by
        field_simp [hδ.ne', hd_pos.ne']
  linarith

/-- Division-free no-switching lower bound: if $0 \le d_i$ and $d_i (T - t_0) \le b_i$, then
$u_i^{\mathrm{NE}}(t) \ge 0$ throughout $[t_0, T]$. -/
theorem nashControl_nonneg_of_mul_le {b d : ι → ℝ} {δ t₀ T t : ℝ} {i : ι}
    (hδ : 0 < δ) (hb : 0 < b i) (hd : 0 ≤ d i) (hT : d i * (T - t₀) ≤ b i)
    (ht : t ∈ Set.Icc t₀ T) :
    0 ≤ nashControl b d δ T i t := by
  rcases eq_or_lt_of_le hd with hd0 | hd_pos
  · simp [nashControl, ← hd0, hb.le]
  · by_cases hdelta : d i / b i ≤ δ
    · exact (nashControl_mem_Icc_of_le_delta hδ hb hd hdelta ht.2).1
    · push Not at hdelta
      have hdiv : T - t₀ ≤ b i / d i := (le_div_iff₀' hd_pos).mpr hT
      have hsw : nashSwitchingTime b d δ T i ≤ t := by
        linarith [nashSwitchingTime_le (T := T) hδ hb hdelta, ht.1]
      have hpiece := (switchedNashControl_eq_piecewise hδ hb hdelta).2 hsw
      rw [← hpiece]
      exact le_max_left _ _

/-- If $d_i > 0$ and $T \le t_0 + b_i / d_i$, then $u_i^{\mathrm{NE}}(t) \ge 0$ throughout
$[t_0, T]$, so no switching occurs. -/
theorem nashControl_nonneg_of_T_le {b d : ι → ℝ} {δ t₀ T t : ℝ} {i : ι}
    (hδ : 0 < δ) (hb : 0 < b i) (hd : 0 < d i) (hT : T ≤ t₀ + b i / d i)
    (ht : t ∈ Set.Icc t₀ T) :
    0 ≤ nashControl b d δ T i t :=
  nashControl_nonneg_of_mul_le hδ hb hd.le ((le_div_iff₀' hd).mp (by linarith)) ht

/-- Closed-form pollution stock trajectory $x^{\mathrm{NE}}(t)$ under the interior open-loop
Nash controls. -/
@[expose] noncomputable def nashTrajectory [Fintype ι] (b d : ι → ℝ) (t₀ T x₀ δ t : ℝ) : ℝ :=
  let bN := ∑ i : ι, b i
  let dN := ∑ i : ι, d i
  let c₁ := Real.exp (δ * t₀) *
    (x₀ - bN / δ + dN / δ ^ 2 - (dN / (2 * δ ^ 2)) * Real.exp (δ * (t₀ - T)))
  c₁ * Real.exp (-δ * t) + (dN / (2 * δ ^ 2)) * Real.exp (δ * (t - T)) +
    bN / δ - dN / δ ^ 2

/-- Evaluation lemma for `nashTrajectory`. -/
theorem nashTrajectory_apply [Fintype ι] (b d : ι → ℝ) (t₀ T x₀ δ t : ℝ) :
    nashTrajectory b d t₀ T x₀ δ t =
      (Real.exp (δ * t₀) *
        (x₀ - (∑ i : ι, b i) / δ + (∑ i : ι, d i) / δ ^ 2 -
          ((∑ i : ι, d i) / (2 * δ ^ 2)) * Real.exp (δ * (t₀ - T)))) *
        Real.exp (-δ * t) +
        ((∑ i : ι, d i) / (2 * δ ^ 2)) * Real.exp (δ * (t - T)) +
        (∑ i : ι, b i) / δ - (∑ i : ι, d i) / δ ^ 2 :=
  rfl

/-- Closed-form verification `stateTrajectory t₀ x₀ δ (nashControl b d δ T) = nashTrajectory`. -/
theorem stateTrajectory_nashControl_eq_nashTrajectory [Fintype ι] {b d : ι → ℝ}
    {t₀ T x₀ δ : ℝ} (hδ : δ ≠ 0) (t : ℝ) :
    stateTrajectory t₀ x₀ δ (nashControl b d δ T) t = nashTrajectory b d t₀ T x₀ δ t := by
  symm
  refine eq_stateTrajectory_of_hasDerivAt (fun i ↦ continuous_nashControl b d δ T i) ?_ ?_ t
  · simp only [nashTrajectory]
    have hcancel : Real.exp (δ * t₀) * Real.exp (-δ * t₀) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      Real.exp (δ * t₀) *
          (x₀ - (∑ i, b i) / δ + (∑ i, d i) / δ ^ 2 -
            ((∑ i, d i) / (2 * δ ^ 2)) * Real.exp (δ * (t₀ - T))) *
          Real.exp (-δ * t₀) +
        ((∑ i, d i) / (2 * δ ^ 2)) * Real.exp (δ * (t₀ - T)) +
        (∑ i, b i) / δ - (∑ i, d i) / δ ^ 2
        = (Real.exp (δ * t₀) * Real.exp (-δ * t₀)) *
            (x₀ - (∑ i, b i) / δ + (∑ i, d i) / δ ^ 2 -
              ((∑ i, d i) / (2 * δ ^ 2)) * Real.exp (δ * (t₀ - T))) +
          ((∑ i, d i) / (2 * δ ^ 2)) * Real.exp (δ * (t₀ - T)) +
          (∑ i, b i) / δ - (∑ i, d i) / δ ^ 2 := by ring
      _ = x₀ := by rw [hcancel]; ring
  · intro s
    set bN := ∑ i : ι, b i
    set dN := ∑ i : ι, d i
    set c₁ := Real.exp (δ * t₀) *
      (x₀ - bN / δ + dN / δ ^ 2 - (dN / (2 * δ ^ 2)) * Real.exp (δ * (t₀ - T)))
    have h1 :
        HasDerivAt (fun r ↦ c₁ * Real.exp (-δ * r)) (c₁ * (-δ * Real.exp (-δ * s))) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).const_mul (-δ)).exp).const_mul c₁
    have h2 :
        HasDerivAt (fun r ↦ (dN / (2 * δ ^ 2)) * Real.exp (δ * (r - T)))
          ((dN / (2 * δ ^ 2)) * (δ * Real.exp (δ * (s - T)))) s := by
      have hlin : HasDerivAt (fun r ↦ δ * (r - T)) δ s := by
        simpa using ((hasDerivAt_id s).sub_const T).const_mul δ
      convert (hlin.exp).const_mul (dN / (2 * δ ^ 2)) using 1
      ring
    have hsum :
        (∑ i : ι, nashControl b d δ T i s) =
          bN - dN / δ + (dN / δ) * Real.exp (δ * (s - T)) := by
      simp only [nashControl, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
        ← Finset.sum_mul, bN, dN]
    have hfull := (h1.add h2).add_const (bN / δ - dN / δ ^ 2)
    have hrhs :
        c₁ * (-δ * Real.exp (-δ * s)) + (dN / (2 * δ ^ 2)) * (δ * Real.exp (δ * (s - T))) =
          (∑ i : ι, nashControl b d δ T i s) - δ * nashTrajectory b d t₀ T x₀ δ s := by
      dsimp only [c₁]
      simp only [nashTrajectory, hsum, bN, dN]
      field_simp [hδ]
      ring
    have hfn :
        nashTrajectory b d t₀ T x₀ δ =
          fun r ↦ c₁ * Real.exp (-δ * r) + (dN / (2 * δ ^ 2)) * Real.exp (δ * (r - T)) +
            (bN / δ - dN / δ ^ 2) := by
      ext r
      simp only [nashTrajectory, c₁, bN, dN]
      ring
    have hrhs' :
        c₁ * (-δ * Real.exp (-δ * s)) + (dN / (2 * δ ^ 2)) * (δ * Real.exp (δ * (s - T))) =
          (∑ i : ι, nashControl b d δ T i s) -
            δ * (c₁ * Real.exp (-δ * s) + (dN / (2 * δ ^ 2)) * Real.exp (δ * (s - T)) +
              (bN / δ - dN / δ ^ 2)) := by
      rw [hrhs]
      congr 2
      exact congrFun hfn s
    rw [hrhs'] at hfull
    rw [hfn]
    simpa only [Pi.add_apply] using hfull

private lemma clamped_quadratic_ineq {b c ustar w : ℝ} (hustar : ustar = max 0 c) (hw : 0 ≤ w) :
    w * (b - w / 2) - ustar * (b - ustar / 2) + (c - b) * (w - ustar) ≤ 0 := by
  have hid :
      w * (b - w / 2) - ustar * (b - ustar / 2) + (c - b) * (w - ustar) =
        (c - ustar) * (w - ustar) - (w - ustar) ^ 2 / 2 := by ring
  rw [hid]
  have h1 : (c - ustar) * (w - ustar) ≤ 0 := by
    rw [hustar]
    rcases le_total 0 c with hc | hc
    · simp [max_eq_right hc]
    · simp only [max_eq_left hc, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hc hw
  have h2 : 0 ≤ (w - ustar) ^ 2 / 2 := by positivity
  linarith

private lemma adjoint_duality_integral [Fintype ι] (t₀ T x₀ δ : ℝ) (ht₀ : t₀ ≤ T)
    (hδ : δ ≠ 0) {u ustar : ι → ℝ → ℝ}
    (hu : ∀ i, ContinuousOn (u i) (Set.Icc t₀ T))
    (hustar : ∀ i, ContinuousOn (ustar i) (Set.Icc t₀ T)) (dCoeff : ℝ) :
    let ψ : ℝ → ℝ := fun t ↦ (dCoeff / δ) * (Real.exp (δ * (t - T)) - 1)
    ∫ t in t₀..T,
      (-dCoeff * stateTrajectory t₀ x₀ δ u t + dCoeff * stateTrajectory t₀ x₀ δ ustar t) =
        ∫ t in t₀..T, ψ t * (∑ i : ι, (u i t - ustar i t)) := by
  intro ψ
  let x := stateTrajectory t₀ x₀ δ u
  let xstar := stateTrajectory t₀ x₀ δ ustar
  have hx_cont : ContinuousOn x (Set.Icc t₀ T) :=
    continuousOn_stateTrajectory (x₀ := x₀) (δ := δ) ht₀ hu
  have hxstar_cont : ContinuousOn xstar (Set.Icc t₀ T) :=
    continuousOn_stateTrajectory (x₀ := x₀) (δ := δ) ht₀ hustar
  have hψ_cont : Continuous ψ := by
    unfold ψ
    fun_prop
  have hψ_deriv : ∀ t, HasDerivAt ψ (dCoeff + δ * ψ t) t := by
    intro t
    have hexp :
        HasDerivAt (fun r ↦ Real.exp (δ * (r - T))) (δ * Real.exp (δ * (t - T))) t := by
      have hlin : HasDerivAt (fun r ↦ δ * (r - T)) δ t := by
        simpa using ((hasDerivAt_id t).sub_const T).const_mul δ
      simpa [mul_comm] using hlin.exp
    convert (hexp.sub_const 1).const_mul (dCoeff / δ) using 1
    simp only [ψ]
    field_simp [hδ]
    ring
  have hW_deriv :
      ∀ t ∈ Set.Ioo t₀ T,
        HasDerivAt (fun r ↦ ψ r * (x r - xstar r))
          (dCoeff * (x t - xstar t) + ψ t * (∑ i : ι, (u i t - ustar i t))) t := by
    intro t ht
    have hdx := hasDerivAt_stateTrajectory_of_continuousOn t₀ T x₀ δ hu ht
    have hdxstar := hasDerivAt_stateTrajectory_of_continuousOn t₀ T x₀ δ hustar ht
    have hprod := (hψ_deriv t).mul (hdx.sub hdxstar)
    simp only [Pi.sub_apply] at hprod
    have hrhs :
        (dCoeff + δ * ψ t) * (x t - xstar t) +
          ψ t * ((∑ i : ι, u i t - δ * x t) - (∑ i : ι, ustar i t - δ * xstar t)) =
          dCoeff * (x t - xstar t) + ψ t * (∑ i : ι, (u i t - ustar i t)) := by
      simp only [Finset.sum_sub_distrib]
      ring
    rw [hrhs] at hprod
    exact hprod
  have hW_int :
      IntervalIntegrable
        (fun t ↦ dCoeff * (x t - xstar t) + ψ t * (∑ i : ι, (u i t - ustar i t)))
        MeasureTheory.volume t₀ T := by
    have hsum_cont : ContinuousOn (fun t ↦ ∑ i : ι, (u i t - ustar i t)) (Set.Icc t₀ T) :=
      continuousOn_sum Finset.univ fun i _ ↦ (hu i).sub (hustar i)
    exact ((continuousOn_const.mul (hx_cont.sub hxstar_cont)).add
      (hψ_cont.continuousOn.mul hsum_cont)).intervalIntegrable_of_Icc ht₀
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀
      (hψ_cont.continuousOn.mul (hx_cont.sub hxstar_cont)) hW_deriv hW_int
  simp only [Pi.mul_apply, Pi.sub_apply] at hftc
  have hT : ψ T = 0 := by simp [ψ]
  have ht₀_eq : x t₀ - xstar t₀ = 0 := by simp [x, xstar]
  rw [hT, ht₀_eq, zero_mul, mul_zero, sub_zero] at hftc
  have hint_split :
      (∫ t in t₀..T,
        (dCoeff * (x t - xstar t) + ψ t * (∑ i : ι, (u i t - ustar i t)))) =
      (∫ t in t₀..T, dCoeff * (x t - xstar t)) +
        ∫ t in t₀..T, ψ t * (∑ i : ι, (u i t - ustar i t)) := by
    refine intervalIntegral.integral_add
      ((continuousOn_const.mul (hx_cont.sub hxstar_cont)).intervalIntegrable_of_Icc ht₀)
      ((hψ_cont.continuousOn.mul
        (continuousOn_sum Finset.univ fun i _ ↦
          (hu i).sub (hustar i))).intervalIntegrable_of_Icc ht₀)
  rw [hint_split] at hftc
  have hneg :
      (∫ t in t₀..T, (-dCoeff * x t + dCoeff * xstar t)) =
        -(∫ t in t₀..T, dCoeff * (x t - xstar t)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hneg]
  linarith

/-- Global open-loop Nash equilibrium theorem: the boundary-switched profile
$u^{\mathrm{NE}}_i(t) = \max(0, b_i - \frac{d_i}{\delta} + \frac{d_i}{\delta} e^{\delta(t-T)})$
is a constrained Nash equilibrium on `admissibleControlSet` for all parameters $t_0 \le T$,
$\delta > 0$, $b_i > 0$, $d_i \ge 0$. -/
theorem isNashEquilibriumOn_switchedNashControl [Fintype ι] [DecidableEq ι]
    {b d : ι → ℝ} {t₀ T x₀ δ : ℝ} (ht₀ : t₀ ≤ T) (hδ : 0 < δ)
    (hb : ∀ i, 0 < b i) (hd : ∀ i, 0 ≤ d i) :
    IsNashEquilibriumOn (admissibleControlSet b t₀ T)
      (fun i u ↦ playerPayoff b d t₀ T x₀ δ u i) (switchedNashControl b d δ T) := by
  rw [isNashEquilibriumOn_iff]
  refine ⟨fun i ↦ switchedNashControl_mem_admissibleControlSet hδ (hb i).le (hd i), ?_⟩
  intro i v hv
  let ustar := switchedNashControl b d δ T
  let u := Function.update ustar i v
  have hustar_cont : ∀ j, ContinuousOn (ustar j) (Set.Icc t₀ T) :=
    fun j ↦ (continuous_switchedNashControl b d δ T j).continuousOn
  have hu_cont : ∀ j, ContinuousOn (u j) (Set.Icc t₀ T) := by
    intro j
    by_cases hji : j = i
    · subst hji; simpa [u] using hv.1
    · simpa [u, hji] using hustar_cont j
  have hdual :=
    adjoint_duality_integral t₀ T x₀ δ ht₀ hδ.ne'
      (u := fun _ : Unit ↦ fun s ↦ ∑ j, u j s)
      (ustar := fun _ : Unit ↦ fun s ↦ ∑ j, ustar j s)
      (fun _ ↦ continuousOn_sum Finset.univ fun j _ ↦ hu_cont j)
      (fun _ ↦ continuousOn_sum Finset.univ fun j _ ↦ hustar_cont j) (d i)
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hdual
  have hx_eq :
      stateTrajectory t₀ x₀ δ (fun _ : Unit ↦ fun s ↦ ∑ j, u j s) = stateTrajectory t₀ x₀ δ u := by
    ext t; simp [stateTrajectory_apply]
  have hxstar_eq :
      stateTrajectory t₀ x₀ δ (fun _ : Unit ↦ fun s ↦ ∑ j, ustar j s) =
        stateTrajectory t₀ x₀ δ ustar := by
    ext t; simp [stateTrajectory_apply]
  rw [hx_eq, hxstar_eq] at hdual
  have hsum_diff :
      ∀ t, (∑ j, u j t) - (∑ j, ustar j t) = v t - ustar i t := by
    intro t
    rw [← Finset.sum_sub_distrib]
    have hsingle :=
      Finset.sum_eq_single (f := fun j ↦ u j t - ustar j t) i
        (fun j _ hji ↦ by simp [u, hji]) (fun hi ↦ absurd (Finset.mem_univ i) hi)
    rw [hsingle]
    simp [u]
  have hpay_diff :
      playerPayoff b d t₀ T x₀ δ u i - playerPayoff b d t₀ T x₀ δ ustar i =
        ∫ t in t₀..T,
          (revenue b i (v t) - revenue b i (ustar i t) +
            nashAdjoint d δ T i t * (v t - ustar i t)) := by
    have hx_c := continuousOn_stateTrajectory (x₀ := x₀) (δ := δ) ht₀ hu_cont
    have hxstar_c := continuousOn_stateTrajectory (x₀ := x₀) (δ := δ) ht₀ hustar_cont
    have h1 :
        IntervalIntegrable
          (fun s ↦ revenue b i (u i s) - d i * stateTrajectory t₀ x₀ δ u s)
          MeasureTheory.volume t₀ T :=
      (((hu_cont i).mul (continuousOn_const.sub ((hu_cont i).div_const 2))).sub
        (continuousOn_const.mul hx_c)).intervalIntegrable_of_Icc ht₀
    have h2 :
        IntervalIntegrable
          (fun s ↦ revenue b i (ustar i s) - d i * stateTrajectory t₀ x₀ δ ustar s)
          MeasureTheory.volume t₀ T :=
      (((hustar_cont i).mul (continuousOn_const.sub ((hustar_cont i).div_const 2))).sub
        (continuousOn_const.mul hxstar_c)).intervalIntegrable_of_Icc ht₀
    rw [playerPayoff, playerPayoff, ← intervalIntegral.integral_sub h1 h2]
    have hi1 :
        IntervalIntegrable (fun s ↦ revenue b i (v s) - revenue b i (ustar i s))
          MeasureTheory.volume t₀ T :=
      (((hv.1.mul (continuousOn_const.sub (hv.1.div_const 2))).sub
        ((hustar_cont i).mul
          (continuousOn_const.sub ((hustar_cont i).div_const 2))))).intervalIntegrable_of_Icc ht₀
    have hi2 :
        IntervalIntegrable
          (fun s ↦ -d i * stateTrajectory t₀ x₀ δ u s + d i * stateTrajectory t₀ x₀ δ ustar s)
          MeasureTheory.volume t₀ T := by
      have hsub :
          (fun s ↦ -d i * stateTrajectory t₀ x₀ δ u s + d i * stateTrajectory t₀ x₀ δ ustar s) =
            fun s ↦
              ((revenue b i (u i s) - d i * stateTrajectory t₀ x₀ δ u s) -
                (revenue b i (ustar i s) - d i * stateTrajectory t₀ x₀ δ ustar s)) -
              (revenue b i (v s) - revenue b i (ustar i s)) := by
        ext s; simp [u]; ring
      rw [hsub]
      exact (h1.sub h2).sub hi1
    have hsplit :
        (∫ s in t₀..T,
          ((revenue b i (u i s) - d i * stateTrajectory t₀ x₀ δ u s) -
            (revenue b i (ustar i s) - d i * stateTrajectory t₀ x₀ δ ustar s))) =
        (∫ s in t₀..T, (revenue b i (v s) - revenue b i (ustar i s))) +
          ∫ s in t₀..T,
            (-d i * stateTrajectory t₀ x₀ δ u s + d i * stateTrajectory t₀ x₀ δ ustar s) := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [u]
      ring
    rw [hsplit, hdual]
    have hi3 :
        IntervalIntegrable (fun s ↦ nashAdjoint d δ T i s * (v s - ustar i s))
          MeasureTheory.volume t₀ T := by
      have hψ_c : Continuous (nashAdjoint d δ T i) := by
        unfold nashAdjoint; fun_prop
      exact (hψ_c.continuousOn.mul (hv.1.sub (hustar_cont i))).intervalIntegrable_of_Icc ht₀
    have hdual_rew :
        (∫ t in t₀..T,
          d i / δ * (Real.exp (δ * (t - T)) - 1) * ((∑ k, u k t) - (∑ k, ustar k t))) =
        ∫ t in t₀..T, nashAdjoint d δ T i t * (v t - ustar i t) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [hsum_diff t]
      simp [nashAdjoint]
    rw [hdual_rew, ← intervalIntegral.integral_add hi1 hi3]
  have hnonpos :
      ∫ t in t₀..T,
        (revenue b i (v t) - revenue b i (ustar i t) +
          nashAdjoint d δ T i t * (v t - ustar i t)) ≤ 0 := by
    have hint_lhs :
        IntervalIntegrable
          (fun t ↦
            revenue b i (v t) - revenue b i (ustar i t) +
              nashAdjoint d δ T i t * (v t - ustar i t))
          MeasureTheory.volume t₀ T := by
      have hψ_c : Continuous (nashAdjoint d δ T i) := by
        unfold nashAdjoint; fun_prop
      exact (((hv.1.mul (continuousOn_const.sub (hv.1.div_const 2))).sub
        ((hustar_cont i).mul (continuousOn_const.sub ((hustar_cont i).div_const 2)))).add
        (hψ_c.continuousOn.mul (hv.1.sub (hustar_cont i)))).intervalIntegrable_of_Icc ht₀
    rw [← intervalIntegral.integral_zero (a := t₀) (b := T) (μ := MeasureTheory.volume)]
    refine intervalIntegral.integral_mono_on ht₀ hint_lhs intervalIntegrable_const fun t ht ↦ ?_
    have hrew :
        revenue b i (v t) - revenue b i (ustar i t) +
          nashAdjoint d δ T i t * (v t - ustar i t) =
        v t * (b i - v t / 2) - ustar i t * (b i - ustar i t / 2) +
          (nashControl b d δ T i t - b i) * (v t - ustar i t) := by
      rw [nashControl_eq_add_nashAdjoint]
      simp [revenue_apply]
    rw [hrew]
    exact clamped_quadratic_ineq rfl (hv.2 t ht).1
  linarith

private lemma playerPayoff_eq_of_eqOn [Fintype ι] {b d : ι → ℝ} {t₀ T x₀ δ : ℝ} (ht₀ : t₀ ≤ T)
    {u₁ u₂ : ι → ℝ → ℝ} (heq : ∀ j, ∀ t ∈ Set.Icc t₀ T, u₁ j t = u₂ j t) (i : ι) :
    playerPayoff b d t₀ T x₀ δ u₁ i = playerPayoff b d t₀ T x₀ δ u₂ i := by
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht₀] at hs
  have htraj : stateTrajectory t₀ x₀ δ u₁ s = stateTrajectory t₀ x₀ δ u₂ s := by
    simp only [stateTrajectory_apply]
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hs.1] at hr
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ heq j r ⟨hr.1, hr.2.trans hs.2⟩
  rw [heq i s hs, htraj]

/-- Interior open-loop Nash equilibrium theorem: when $d_i / b_i \le \delta$ for all
$i$, the smooth profile $u_i^{\mathrm{NE}}(t) = b_i - \frac{d_i}{\delta} +
\frac{d_i}{\delta} e^{\delta(t - T)}$ is a global constrained Nash equilibrium. -/
theorem isNashEquilibriumOn_nashControl [Fintype ι] [DecidableEq ι]
    {b d : ι → ℝ} {t₀ T x₀ δ : ℝ} (ht₀ : t₀ ≤ T) (hδ : 0 < δ)
    (hb : ∀ i, 0 < b i) (hd : ∀ i, 0 ≤ d i) (hdelta : ∀ i, d i / b i ≤ δ) :
    IsNashEquilibriumOn (admissibleControlSet b t₀ T)
      (fun i u ↦ playerPayoff b d t₀ T x₀ δ u i) (nashControl b d δ T) := by
  have hbase := isNashEquilibriumOn_switchedNashControl (x₀ := x₀) ht₀ hδ hb hd
  rw [isNashEquilibriumOn_iff] at hbase ⊢
  have heq_on :
      ∀ i, ∀ t ∈ Set.Icc t₀ T, switchedNashControl b d δ T i t = nashControl b d δ T i t :=
    fun i t ht ↦ max_eq_right (nashControl_mem_Icc_of_le_delta hδ (hb i) (hd i) (hdelta i) ht.2).1
  refine ⟨fun i ↦ nashControl_mem_admissibleControlSet hδ (hb i) (hd i) (hdelta i), ?_⟩
  intro i v hv
  have h1 := hbase.2 i v hv
  have h2 :=
    playerPayoff_eq_of_eqOn (b := b) (d := d) (x₀ := x₀) (δ := δ) ht₀
      (u₁ := Function.update (nashControl b d δ T) i v)
      (u₂ := Function.update (switchedNashControl b d δ T) i v)
      (fun j t ht ↦ by
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, heq_on j t ht]) i
  have h3 :=
    playerPayoff_eq_of_eqOn (b := b) (d := d) (x₀ := x₀) (δ := δ) ht₀
      (u₁ := nashControl b d δ T) (u₂ := switchedNashControl b d δ T)
      (fun j t ht ↦ (heq_on j t ht).symm) i
  linarith

/-- Division-free interior open-loop Nash equilibrium theorem: when $0 \le d_i$ and
$d_i (T - t_0) \le b_i$ for all $i$, `nashControl` is a global constrained Nash equilibrium. -/
theorem isNashEquilibriumOn_nashControl_of_mul_le [Fintype ι] [DecidableEq ι]
    {b d : ι → ℝ} {t₀ T x₀ δ : ℝ} (ht₀ : t₀ ≤ T) (hδ : 0 < δ)
    (hb : ∀ i, 0 < b i) (hd : ∀ i, 0 ≤ d i) (hT : ∀ i, d i * (T - t₀) ≤ b i) :
    IsNashEquilibriumOn (admissibleControlSet b t₀ T)
      (fun i u ↦ playerPayoff b d t₀ T x₀ δ u i) (nashControl b d δ T) := by
  have hbase := isNashEquilibriumOn_switchedNashControl (x₀ := x₀) ht₀ hδ hb hd
  rw [isNashEquilibriumOn_iff] at hbase ⊢
  have heq_on :
      ∀ i, ∀ t ∈ Set.Icc t₀ T, switchedNashControl b d δ T i t = nashControl b d δ T i t :=
    fun i t ht ↦ max_eq_right (nashControl_nonneg_of_mul_le hδ (hb i) (hd i) (hT i) ht)
  refine ⟨fun i ↦ ⟨(continuous_nashControl b d δ T i).continuousOn, fun t ht ↦ ?_⟩, ?_⟩
  · rw [← heq_on i t ht]
    exact (hbase.1 i).2 t ht
  · intro i v hv
    have h1 := hbase.2 i v hv
    have h2 :=
      playerPayoff_eq_of_eqOn (b := b) (d := d) (x₀ := x₀) (δ := δ) ht₀
        (u₁ := Function.update (nashControl b d δ T) i v)
        (u₂ := Function.update (switchedNashControl b d δ T) i v)
        (fun j t ht ↦ by
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji, heq_on j t ht]) i
    have h3 :=
      playerPayoff_eq_of_eqOn (b := b) (d := d) (x₀ := x₀) (δ := δ) ht₀
        (u₁ := nashControl b d δ T) (u₂ := switchedNashControl b d δ T)
        (fun j t ht ↦ (heq_on j t ht).symm) i
    linarith

/-- Interior open-loop Nash equilibrium theorem under the no-switching horizon bound
$T \le t_0 + b_i / d_i$ with $d_i > 0$ for all $i$. -/
theorem isNashEquilibriumOn_nashControl_of_T_le [Fintype ι] [DecidableEq ι]
    {b d : ι → ℝ} {t₀ T x₀ δ : ℝ} (ht₀ : t₀ ≤ T) (hδ : 0 < δ)
    (hb : ∀ i, 0 < b i) (hd : ∀ i, 0 < d i) (hT : ∀ i, T ≤ t₀ + b i / d i) :
    IsNashEquilibriumOn (admissibleControlSet b t₀ T)
      (fun i u ↦ playerPayoff b d t₀ T x₀ δ u i) (nashControl b d δ T) :=
  isNashEquilibriumOn_nashControl_of_mul_le ht₀ hδ hb (fun i ↦ (hd i).le)
    (fun i ↦ (le_div_iff₀' (hd i)).mp (by linarith [hT i]))

end NashEquilibrium

section CooperativeSolution

variable {ι : Type*}

/-- Interior cooperative control $u_i^*(t) = b_i - \frac{d_N}{\delta} +
\frac{d_N}{\delta} e^{\delta(t - T)}$ maximizing the joint payoff of all players. -/
@[expose] noncomputable def coopControl [Fintype ι] (b d : ι → ℝ) (δ T : ℝ)
    (i : ι) (t : ℝ) : ℝ :=
  b i - (∑ j : ι, d j) / δ + ((∑ j : ι, d j) / δ) * Real.exp (δ * (t - T))

/-- Evaluation lemma for `coopControl`. -/
theorem coopControl_apply [Fintype ι] (b d : ι → ℝ) (δ T : ℝ) (i : ι) (t : ℝ) :
    coopControl b d δ T i t =
      b i - (∑ j : ι, d j) / δ + ((∑ j : ι, d j) / δ) * Real.exp (δ * (t - T)) :=
  rfl

/-- Continuity of `coopControl`. -/
theorem continuous_coopControl [Fintype ι] (b d : ι → ℝ) (δ T : ℝ) (i : ι) :
    Continuous (coopControl b d δ T i) := by
  unfold coopControl
  fun_prop

/-- Boundary-clamped cooperative control $\max(0, u_i^*(t))$. -/
@[expose] noncomputable def switchedCoopControl [Fintype ι] (b d : ι → ℝ) (δ T : ℝ)
    (i : ι) (t : ℝ) : ℝ :=
  max 0 (coopControl b d δ T i t)

/-- Continuity of `switchedCoopControl`. -/
theorem continuous_switchedCoopControl [Fintype ι] (b d : ι → ℝ) (δ T : ℝ) (i : ι) :
    Continuous (switchedCoopControl b d δ T i) :=
  continuous_const.max (continuous_coopControl b d δ T i)

/-- Switching time $\widetilde{t}_i = T + \frac{1}{\delta}\ln(1 - b_i \delta / d_N)$ for
player $i$'s cooperative control. -/
@[expose] noncomputable def coopSwitchingTime [Fintype ι] (b d : ι → ℝ) (δ T : ℝ) (i : ι) : ℝ :=
  T + (1 / δ) * Real.log (1 - b i * δ / ∑ j : ι, d j)

/-- Under $d_N / b_i \le \delta$, $u_i^*(t) \in [0, b_i]$ for all $t \le T$. -/
theorem coopControl_mem_Icc_of_le_delta [Fintype ι] {b d : ι → ℝ} {δ T t : ℝ} {i : ι}
    (hδ : 0 < δ) (hb : 0 < b i) (hd : 0 ≤ ∑ j : ι, d j)
    (hdelta : (∑ j : ι, d j) / b i ≤ δ) (ht : t ≤ T) :
    coopControl b d δ T i t ∈ Set.Icc 0 (b i) :=
  nashControl_mem_Icc_of_le_delta (b := b) (d := fun _ : ι ↦ ∑ j : ι, d j) hδ hb hd hdelta ht

/-- Admissibility of `switchedCoopControl` on $[t_0, T]$. -/
theorem switchedCoopControl_mem_admissibleControlSet [Fintype ι] {b d : ι → ℝ} {δ t₀ T : ℝ}
    {i : ι} (hδ : 0 < δ) (hb : 0 ≤ b i) (hd : 0 ≤ ∑ j : ι, d j) :
    switchedCoopControl b d δ T i ∈ admissibleControlSet b t₀ T i :=
  switchedNashControl_mem_admissibleControlSet
    (b := b) (d := fun _ : ι ↦ ∑ j : ι, d j) (t₀ := t₀) (T := T) (i := i) hδ hb hd

/-- Piecewise characterization of `switchedCoopControl` around $\widetilde{t}_i$. -/
theorem switchedCoopControl_eq_piecewise [Fintype ι] {b d : ι → ℝ} {δ T t : ℝ} {i : ι}
    (hδ : 0 < δ) (hb : 0 < b i) (hdelta : δ < (∑ j : ι, d j) / b i) :
    (t ≤ coopSwitchingTime b d δ T i → switchedCoopControl b d δ T i t = 0) ∧
      (coopSwitchingTime b d δ T i ≤ t →
        switchedCoopControl b d δ T i t = coopControl b d δ T i t) :=
  switchedNashControl_eq_piecewise
    (b := b) (d := fun _ : ι ↦ ∑ j : ι, d j) hδ hb hdelta

/-- Upper bound $\widetilde{t}_i \le T - b_i / d_N$ on the cooperative switching time (repairing
the paper's reversed inequality direction). -/
theorem coopSwitchingTime_le [Fintype ι] {b d : ι → ℝ} {δ T : ℝ} {i : ι}
    (hδ : 0 < δ) (hb : 0 < b i) (hdelta : δ < (∑ j : ι, d j) / b i) :
    coopSwitchingTime b d δ T i ≤ T - b i / ∑ j : ι, d j :=
  nashSwitchingTime_le (b := b) (d := fun _ : ι ↦ ∑ j : ι, d j) hδ hb hdelta

/-- Division-free no-switching lower bound: if $0 \le d_N$ and $d_N (T - t_0) \le b_i$, then
$u_i^*(t) \ge 0$ on $[t_0, T]$. -/
theorem coopControl_nonneg_of_mul_le [Fintype ι] {b d : ι → ℝ} {δ t₀ T t : ℝ} {i : ι}
    (hδ : 0 < δ) (hb : 0 < b i) (hd : 0 ≤ ∑ j : ι, d j)
    (hT : (∑ j : ι, d j) * (T - t₀) ≤ b i) (ht : t ∈ Set.Icc t₀ T) :
    0 ≤ coopControl b d δ T i t :=
  nashControl_nonneg_of_mul_le (b := b) (d := fun _ : ι ↦ ∑ j : ι, d j) hδ hb hd hT ht

/-- If $d_N > 0$ and $T \le t_0 + b_i / d_N$, then $u_i^*(t) \ge 0$ on $[t_0, T]$ (no switching
points). -/
theorem coopControl_nonneg_of_T_le [Fintype ι] {b d : ι → ℝ} {δ t₀ T t : ℝ} {i : ι}
    (hδ : 0 < δ) (hb : 0 < b i) (hd : 0 < ∑ j : ι, d j)
    (hT : T ≤ t₀ + b i / ∑ j : ι, d j) (ht : t ∈ Set.Icc t₀ T) :
    0 ≤ coopControl b d δ T i t :=
  coopControl_nonneg_of_mul_le hδ hb hd.le ((le_div_iff₀' hd).mp (by linarith)) ht

/-- Closed-form cooperative stock trajectory $x^*(t)$. -/
@[expose] noncomputable def coopTrajectory [Fintype ι] (b d : ι → ℝ) (t₀ T x₀ δ t : ℝ) : ℝ :=
  let n : ℝ := Fintype.card ι
  let bN := ∑ i : ι, b i
  let dN := ∑ i : ι, d i
  let c₂ := Real.exp (δ * t₀) *
    (x₀ - bN / δ + n * dN / δ ^ 2 - (n * dN / (2 * δ ^ 2)) * Real.exp (δ * (t₀ - T)))
  c₂ * Real.exp (-δ * t) + (n * dN / (2 * δ ^ 2)) * Real.exp (δ * (t - T)) +
    bN / δ - n * dN / δ ^ 2

/-- Evaluation lemma for `coopTrajectory`. -/
theorem coopTrajectory_apply [Fintype ι] (b d : ι → ℝ) (t₀ T x₀ δ t : ℝ) :
    coopTrajectory b d t₀ T x₀ δ t =
      (Real.exp (δ * t₀) *
        (x₀ - (∑ i : ι, b i) / δ + (Fintype.card ι : ℝ) * (∑ i : ι, d i) / δ ^ 2 -
          ((Fintype.card ι : ℝ) * (∑ i : ι, d i) / (2 * δ ^ 2)) * Real.exp (δ * (t₀ - T)))) *
        Real.exp (-δ * t) +
        ((Fintype.card ι : ℝ) * (∑ i : ι, d i) / (2 * δ ^ 2)) * Real.exp (δ * (t - T)) +
        (∑ i : ι, b i) / δ - (Fintype.card ι : ℝ) * (∑ i : ι, d i) / δ ^ 2 :=
  rfl

/-- Closed-form verification `stateTrajectory t₀ x₀ δ (coopControl b d δ T) = coopTrajectory`. -/
theorem stateTrajectory_coopControl_eq_coopTrajectory [Fintype ι] {b d : ι → ℝ}
    {t₀ T x₀ δ : ℝ} (hδ : δ ≠ 0) (t : ℝ) :
    stateTrajectory t₀ x₀ δ (coopControl b d δ T) t = coopTrajectory b d t₀ T x₀ δ t := by
  have h :=
    stateTrajectory_nashControl_eq_nashTrajectory
      (b := b) (d := fun _ : ι ↦ ∑ j : ι, d j) (t₀ := t₀) (T := T) (x₀ := x₀) hδ t
  change stateTrajectory t₀ x₀ δ (nashControl b (fun _ : ι ↦ ∑ j : ι, d j) δ T) t = _
  rw [h]
  simp [coopTrajectory, nashTrajectory, Finset.sum_const, nsmul_eq_mul]

/-- Global joint-payoff optimality of `switchedCoopControl` over all admissible open-loop
control profiles. -/
theorem jointPayoff_le_switchedCoopControl [Fintype ι] {b d : ι → ℝ} {t₀ T x₀ δ : ℝ}
    (ht₀ : t₀ ≤ T) (hδ : 0 < δ) {u : ι → ℝ → ℝ}
    (hu : u ∈ Set.pi Set.univ (admissibleControlSet b t₀ T)) :
    jointPayoff b d t₀ T x₀ δ u ≤
      jointPayoff b d t₀ T x₀ δ (switchedCoopControl b d δ T) := by
  let ustar := switchedCoopControl b d δ T
  have hu_mem : ∀ i, u i ∈ admissibleControlSet b t₀ T i := fun i ↦ hu i (Set.mem_univ i)
  have hustar_cont : ∀ i, ContinuousOn (ustar i) (Set.Icc t₀ T) :=
    fun i ↦ (continuous_switchedCoopControl b d δ T i).continuousOn
  have hdual :=
    adjoint_duality_integral t₀ T x₀ δ ht₀ hδ.ne' (u := u) (ustar := ustar)
      (fun i ↦ (hu_mem i).1) hustar_cont (∑ i : ι, d i)
  rw [jointPayoff_eq_integral ht₀ (fun i ↦ (hu_mem i).1),
    jointPayoff_eq_integral ht₀ hustar_cont]
  have hx_c := continuousOn_stateTrajectory (x₀ := x₀) (δ := δ) ht₀ (fun i ↦ (hu_mem i).1)
  have hxstar_c := continuousOn_stateTrajectory (x₀ := x₀) (δ := δ) ht₀ hustar_cont
  have h1 :
      IntervalIntegrable
        (fun s ↦ ∑ i : ι, revenue b i (u i s) - (∑ i : ι, d i) * stateTrajectory t₀ x₀ δ u s)
        MeasureTheory.volume t₀ T :=
    ((continuousOn_sum Finset.univ fun i _ ↦
      (hu_mem i).1.mul (continuousOn_const.sub ((hu_mem i).1.div_const 2))).sub
      (continuousOn_const.mul hx_c)).intervalIntegrable_of_Icc ht₀
  have h2 :
      IntervalIntegrable
        (fun s ↦
          ∑ i : ι, revenue b i (ustar i s) - (∑ i : ι, d i) * stateTrajectory t₀ x₀ δ ustar s)
        MeasureTheory.volume t₀ T :=
    ((continuousOn_sum Finset.univ fun i _ ↦
      (hustar_cont i).mul (continuousOn_const.sub ((hustar_cont i).div_const 2))).sub
      (continuousOn_const.mul hxstar_c)).intervalIntegrable_of_Icc ht₀
  have hdiff :
      (∫ s in t₀..T,
        (∑ i : ι, revenue b i (u i s) - (∑ i : ι, d i) * stateTrajectory t₀ x₀ δ u s)) -
      (∫ s in t₀..T,
        (∑ i : ι, revenue b i (ustar i s) - (∑ i : ι, d i) * stateTrajectory t₀ x₀ δ ustar s)) =
      ∫ t in t₀..T,
        ∑ i : ι,
          (revenue b i (u i t) - revenue b i (ustar i t) +
            ((∑ j : ι, d j) / δ) * (Real.exp (δ * (t - T)) - 1) * (u i t - ustar i t)) := by
    rw [← intervalIntegral.integral_sub h1 h2]
    have hi1 :
        IntervalIntegrable
          (fun s ↦ ∑ i : ι, (revenue b i (u i s) - revenue b i (ustar i s)))
          MeasureTheory.volume t₀ T :=
      (continuousOn_sum Finset.univ fun i _ ↦
        ((hu_mem i).1.mul (continuousOn_const.sub ((hu_mem i).1.div_const 2))).sub
          ((hustar_cont i).mul
            (continuousOn_const.sub ((hustar_cont i).div_const 2)))).intervalIntegrable_of_Icc ht₀
    have hi2 :
        IntervalIntegrable
          (fun s ↦
            -(∑ i : ι, d i) * stateTrajectory t₀ x₀ δ u s +
              (∑ i : ι, d i) * stateTrajectory t₀ x₀ δ ustar s)
          MeasureTheory.volume t₀ T := by
      have hsub :
          (fun s ↦
            -(∑ i : ι, d i) * stateTrajectory t₀ x₀ δ u s +
              (∑ i : ι, d i) * stateTrajectory t₀ x₀ δ ustar s) =
            fun s ↦
              ((∑ i : ι, revenue b i (u i s) - (∑ i : ι, d i) * stateTrajectory t₀ x₀ δ u s) -
                (∑ i : ι, revenue b i (ustar i s) -
                  (∑ i : ι, d i) * stateTrajectory t₀ x₀ δ ustar s)) -
              (∑ i : ι, (revenue b i (u i s) - revenue b i (ustar i s))) := by
        ext s
        simp [Finset.sum_sub_distrib]
        ring
      rw [hsub]
      exact (h1.sub h2).sub hi1
    have hsplit :
        (∫ s in t₀..T,
          ((∑ i : ι, revenue b i (u i s) - (∑ i : ι, d i) * stateTrajectory t₀ x₀ δ u s) -
            (∑ i : ι, revenue b i (ustar i s) -
              (∑ i : ι, d i) * stateTrajectory t₀ x₀ δ ustar s))) =
        (∫ s in t₀..T, ∑ i : ι, (revenue b i (u i s) - revenue b i (ustar i s))) +
          ∫ s in t₀..T,
            (-(∑ i : ι, d i) * stateTrajectory t₀ x₀ δ u s +
              (∑ i : ι, d i) * stateTrajectory t₀ x₀ δ ustar s) := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [Finset.sum_sub_distrib]
      ring
    rw [hsplit, hdual]
    have hi3 :
        IntervalIntegrable
          (fun t ↦
            ((∑ j : ι, d j) / δ) * (Real.exp (δ * (t - T)) - 1) *
              (∑ i : ι, (u i t - ustar i t)))
          MeasureTheory.volume t₀ T := by
      have hψ_c : Continuous (fun t ↦ ((∑ j : ι, d j) / δ) * (Real.exp (δ * (t - T)) - 1)) := by
        fun_prop
      exact (hψ_c.continuousOn.mul
        (continuousOn_sum Finset.univ fun i _ ↦
          (hu_mem i).1.sub (hustar_cont i))).intervalIntegrable_of_Icc ht₀
    rw [← intervalIntegral.integral_add hi1 hi3]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hnonpos :
      ∫ t in t₀..T,
        ∑ i : ι,
          (revenue b i (u i t) - revenue b i (ustar i t) +
            ((∑ j : ι, d j) / δ) * (Real.exp (δ * (t - T)) - 1) * (u i t - ustar i t)) ≤ 0 := by
    have hint_lhs :
        IntervalIntegrable
          (fun t ↦
            ∑ i : ι,
              (revenue b i (u i t) - revenue b i (ustar i t) +
                ((∑ j : ι, d j) / δ) * (Real.exp (δ * (t - T)) - 1) * (u i t - ustar i t)))
          MeasureTheory.volume t₀ T := by
      refine (continuousOn_sum Finset.univ fun i _ ↦ ?_).intervalIntegrable_of_Icc ht₀
      have hψ_c : Continuous (fun t ↦ ((∑ j : ι, d j) / δ) * (Real.exp (δ * (t - T)) - 1)) := by
        fun_prop
      exact (((hu_mem i).1.mul (continuousOn_const.sub ((hu_mem i).1.div_const 2))).sub
        ((hustar_cont i).mul (continuousOn_const.sub ((hustar_cont i).div_const 2)))).add
        (hψ_c.continuousOn.mul ((hu_mem i).1.sub (hustar_cont i)))
    rw [← intervalIntegral.integral_zero (a := t₀) (b := T) (μ := MeasureTheory.volume)]
    refine intervalIntegral.integral_mono_on ht₀ hint_lhs intervalIntegrable_const fun t ht ↦ ?_
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hrew :
        revenue b i (u i t) - revenue b i (ustar i t) +
          ((∑ j : ι, d j) / δ) * (Real.exp (δ * (t - T)) - 1) * (u i t - ustar i t) =
        u i t * (b i - u i t / 2) - ustar i t * (b i - ustar i t / 2) +
          (coopControl b d δ T i t - b i) * (u i t - ustar i t) := by
      simp only [revenue_apply, coopControl]
      ring
    rw [hrew]
    exact clamped_quadratic_ineq rfl ((hu_mem i).2 t ht).1
  linarith

/-- Global joint-payoff optimality of the interior cooperative controls `coopControl` under
$d_N / b_i \le \delta$ for all $i$. -/
theorem jointPayoff_le_coopControl [Fintype ι] {b d : ι → ℝ} {t₀ T x₀ δ : ℝ}
    (ht₀ : t₀ ≤ T) (hδ : 0 < δ) (hb : ∀ i, 0 < b i) (hd : 0 ≤ ∑ j : ι, d j)
    (hdelta : ∀ i, (∑ j : ι, d j) / b i ≤ δ) {u : ι → ℝ → ℝ}
    (hu : u ∈ Set.pi Set.univ (admissibleControlSet b t₀ T)) :
    jointPayoff b d t₀ T x₀ δ u ≤
      jointPayoff b d t₀ T x₀ δ (coopControl b d δ T) := by
  have hopt := jointPayoff_le_switchedCoopControl (b := b) (d := d) (x₀ := x₀) ht₀ hδ hu
  have heq :
      jointPayoff b d t₀ T x₀ δ (coopControl b d δ T) =
        jointPayoff b d t₀ T x₀ δ (switchedCoopControl b d δ T) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact playerPayoff_eq_of_eqOn (b := b) (d := d) (x₀ := x₀) (δ := δ) ht₀
      (fun j t ht ↦
        (max_eq_right (coopControl_mem_Icc_of_le_delta hδ (hb j) hd (hdelta j) ht.2).1).symm) i
  linarith

/-- Division-free global joint-payoff optimality of the interior cooperative controls `coopControl`
when $0 \le d_N$ and $d_N (T - t_0) \le b_i$ for all $i$. -/
theorem jointPayoff_le_coopControl_of_mul_le [Fintype ι] {b d : ι → ℝ} {t₀ T x₀ δ : ℝ}
    (ht₀ : t₀ ≤ T) (hδ : 0 < δ) (hb : ∀ i, 0 < b i) (hd : 0 ≤ ∑ j : ι, d j)
    (hT : ∀ i, (∑ j : ι, d j) * (T - t₀) ≤ b i) {u : ι → ℝ → ℝ}
    (hu : u ∈ Set.pi Set.univ (admissibleControlSet b t₀ T)) :
    jointPayoff b d t₀ T x₀ δ u ≤
      jointPayoff b d t₀ T x₀ δ (coopControl b d δ T) := by
  have hopt := jointPayoff_le_switchedCoopControl (b := b) (d := d) (x₀ := x₀) ht₀ hδ hu
  have heq :
      jointPayoff b d t₀ T x₀ δ (coopControl b d δ T) =
        jointPayoff b d t₀ T x₀ δ (switchedCoopControl b d δ T) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact playerPayoff_eq_of_eqOn (b := b) (d := d) (x₀ := x₀) (δ := δ) ht₀
      (fun j t ht ↦
        (max_eq_right (coopControl_nonneg_of_mul_le hδ (hb j) hd (hT j) ht)).symm) i
  linarith

/-- Global joint-payoff optimality of the interior cooperative controls `coopControl` under
$d_N > 0$ and the no-switching horizon bound $T \le t_0 + b_i / d_N$ for all $i$. -/
theorem jointPayoff_le_coopControl_of_T_le [Fintype ι] {b d : ι → ℝ} {t₀ T x₀ δ : ℝ}
    (ht₀ : t₀ ≤ T) (hδ : 0 < δ) (hb : ∀ i, 0 < b i) (hd : 0 < ∑ j : ι, d j)
    (hT : ∀ i, T ≤ t₀ + b i / ∑ j : ι, d j) {u : ι → ℝ → ℝ}
    (hu : u ∈ Set.pi Set.univ (admissibleControlSet b t₀ T)) :
    jointPayoff b d t₀ T x₀ δ u ≤
      jointPayoff b d t₀ T x₀ δ (coopControl b d δ T) :=
  jointPayoff_le_coopControl_of_mul_le ht₀ hδ hb hd.le
    (fun i ↦ (le_div_iff₀' hd).mp (by linarith [hT i])) hu

/-- Terminal equality $\sum_{i=1}^n u_i^*(T) = \sum_{i=1}^n u_i^{\mathrm{NE}}(T)$ at $t = T$. -/
theorem sum_coopControl_at_T [Fintype ι] (b d : ι → ℝ) (δ T : ℝ) :
    ∑ i : ι, coopControl b d δ T i T = ∑ i : ι, nashControl b d δ T i T := by
  simp [coopControl, nashControl]

/-- Exact difference between total cooperative emissions and total Nash equilibrium emissions:
$\sum_i u_i^*(t) - \sum_i u_i^{\mathrm{NE}}(t) = \frac{d_N(n - 1)}{\delta}(e^{\delta(t - T)} - 1)$
for $\delta \ne 0$. -/
theorem sum_coopControl_sub_sum_nashControl [Fintype ι] (b d : ι → ℝ) {δ : ℝ} (hδ : δ ≠ 0)
    (T t : ℝ) :
    ∑ i : ι, coopControl b d δ T i t - ∑ i : ι, nashControl b d δ T i t =
      ((∑ j : ι, d j) * ((Fintype.card ι : ℝ) - 1) / δ) * (Real.exp (δ * (t - T)) - 1) := by
  simp only [coopControl, nashControl, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, ← Finset.sum_mul]
  field_simp [hδ]
  ring

/-- Strictly lower instantaneous total emissions under cooperation for $n \ge 2$, $\delta > 0$,
$d_N > 0$, and $t < T$. -/
theorem sum_coopControl_lt_sum_nashControl [Fintype ι] {b d : ι → ℝ} {δ T t : ℝ}
    (hn : 2 ≤ Fintype.card ι) (hδ : 0 < δ) (hd : 0 < ∑ j : ι, d j) (ht : t < T) :
    ∑ i : ι, coopControl b d δ T i t < ∑ i : ι, nashControl b d δ T i t := by
  rw [← sub_neg, sum_coopControl_sub_sum_nashControl b d hδ.ne']
  have hn' : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have hcoeff : 0 < (∑ j : ι, d j) * ((Fintype.card ι : ℝ) - 1) / δ :=
    div_pos (mul_pos hd (by linarith)) hδ
  have hexp : Real.exp (δ * (t - T)) - 1 < 0 := by
    have : Real.exp (δ * (t - T)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  exact mul_neg_of_pos_of_neg hcoeff hexp

/-- Strictly lower accumulated pollution stock $x^*(t) < x^{\mathrm{NE}}(t)$ under cooperation
for all $t \in (t_0, T]$ when $n \ge 2$, $\delta > 0$, and $d_N > 0$. -/
theorem coopTrajectory_lt_nashTrajectory [Fintype ι] {b d : ι → ℝ} {t₀ T x₀ δ t : ℝ}
    (hn : 2 ≤ Fintype.card ι) (hδ : 0 < δ) (hd : 0 < ∑ j : ι, d j)
    (ht₀ : t₀ < t) (ht : t ≤ T) :
    coopTrajectory b d t₀ T x₀ δ t < nashTrajectory b d t₀ T x₀ δ t := by
  rw [← stateTrajectory_coopControl_eq_coopTrajectory hδ.ne',
    ← stateTrajectory_nashControl_eq_nashTrajectory hδ.ne', ← sub_neg]
  have hdiff :
      stateTrajectory t₀ x₀ δ (coopControl b d δ T) t -
        stateTrajectory t₀ x₀ δ (nashControl b d δ T) t =
      -(∫ s in t₀..t,
        Real.exp (-δ * (t - s)) *
          (∑ i : ι, nashControl b d δ T i s - ∑ i : ι, coopControl b d δ T i s)) := by
    have hi1 :
        IntervalIntegrable
          (fun s ↦ Real.exp (-δ * (t - s)) * ∑ i : ι, coopControl b d δ T i s)
          MeasureTheory.volume t₀ t :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        (continuous_sum Finset.univ fun i _ ↦
          continuous_coopControl b d δ T i)).intervalIntegrable t₀ t
    have hi2 :
        IntervalIntegrable
          (fun s ↦ Real.exp (-δ * (t - s)) * ∑ i : ι, nashControl b d δ T i s)
          MeasureTheory.volume t₀ t :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        (continuous_sum Finset.univ fun i _ ↦
          continuous_nashControl b d δ T i)).intervalIntegrable t₀ t
    simp only [stateTrajectory_apply]
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hdiff, neg_lt_zero]
  refine intervalIntegral.integral_pos ht₀ ?_ ?_ ?_
  · exact ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).mul
      ((continuous_sum Finset.univ fun i _ ↦ continuous_nashControl b d δ T i).sub
        (continuous_sum Finset.univ fun i _ ↦
          continuous_coopControl b d δ T i))).continuousOn
  · intro s hs
    have hsT : s ≤ T := hs.2.trans ht
    refine mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ?_)
    rcases eq_or_lt_of_le hsT with hsEq | hlt
    · rw [hsEq]
      exact (sum_coopControl_at_T b d δ T).le
    · exact (sum_coopControl_lt_sum_nashControl hn hδ hd hlt).le
  · refine ⟨(t₀ + t) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    exact mul_pos (Real.exp_pos _)
      (sub_pos.mpr (sum_coopControl_lt_sum_nashControl hn hδ hd (by linarith)))

end CooperativeSolution

end Papers.arxiv_2005_08260
