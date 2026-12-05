/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Thai Luan, "Efficient exponential
   Runge--Kutta methods of high order: construction and implementation", arXiv:2009.12714v1,
   https://arxiv.org/abs/2009.12714. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialRosenbrock.OrderFive

import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic

/-!
# Explicit Exponential Runge–Kutta Tableaux, Evolution Maps, and Stiff Order Conditions

Core definitions for Vu Thai Luan, *"Efficient exponential Runge--Kutta methods of high order:
construction and implementation"* (`arXiv:2009.12714v1`, BIT Numer. Math. 61 (2021),
DOI `10.1007/s10543-020-00834-z`):

1. Explicit $s$-stage exponential Runge–Kutta tableaux `ExpRKTableau` on canonical `PhiWeight`
   weights, with 0-based `Fin s` indexing (`0` = classical stage $1$, $c_0 = 0$, $U_{n,0} = u_n$).
2. Bounded-operator evolution (`stage`, `stageDefect`, `step`, `trajectory`) matching
   `(1.2)`–`(1.4)`, and its exact variation-of-constants quadrature reformulation.
3. Unbounded $C_0$-semigroup evaluation (`evalPhiWeight`, `semigroupStage`, `semigroupStep`,
   `semigroupTrajectory`), with uniform growth-bound operator estimates and exact agreement with
   `stage`/`step` on `StronglyContinuousSemigroup.ofBounded`.
4. The simultaneous $\varphi$-combination operator `phipmComb` (`L_{\rho_i, V}` in `(2.1)`–`(2.2)`
   and `(5.2)`) built directly on `NumericalAnalysis.phiCombTraj`.
5. Stage and quadrature defect weights `psi` and `psiStage` (`(3.3a)`–`(3.3b)`), the sixteen stiff
   order conditions of Table 3.1 (`Cond1`–`Cond16`), their weakened forms (`WeakCond`,
   `WeakCond5`–`WeakCond16`), and the Theorem 3.1 order-condition hypothesis
   `SatisfiesThm31OrderConditions`.
-/

public section

open MeasureTheory NormedSpace NumericalAnalysis TauCeti.Semigroups
open scoped BigOperators Topology

namespace Papers.arxiv_2009_12714

/-! ### 1. General Explicit $s$-Stage ExpRK Tableaux -/

/-- An $s$-stage explicit exponential Runge–Kutta tableau `(c, a, b)` indexed 0-based by `Fin s`,
where index `0` represents classical stage `1` with node $c_1 = 0$ and stage $U_{n,1} = u_n$. -/
@[ext]
structure ExpRKTableau (s : ℕ) where
  /-- Stage nodes $c_i \in \mathbb{R}$. -/
  c : Fin s → ℝ
  /-- Internal stage $\varphi$-weights $a_{ij}(Z)$. -/
  a : Fin s → Fin s → PhiWeight
  /-- Step quadrature $\varphi$-weights $b_i(Z)$. -/
  b : Fin s → PhiWeight

namespace ExpRKTableau

/-- Strict lower-triangularity and initial node $c_0 = 0$ for an explicit expRK tableau. -/
def IsExplicit {s : ℕ} (T : ExpRKTableau s) : Prop :=
  (∀ i j : Fin s, (i : ℕ) ≤ (j : ℕ) → T.a i j = 0) ∧ (∀ hs : 0 < s, T.c ⟨0, hs⟩ = 0)

/-- Definitional unfolding of `ExpRKTableau.IsExplicit`. -/
theorem isExplicit_def {s : ℕ} (T : ExpRKTableau s) :
    T.IsExplicit =
      ((∀ i j : Fin s, (i : ℕ) ≤ (j : ℕ) → T.a i j = 0) ∧ (∀ hs : 0 < s, T.c ⟨0, hs⟩ = 0)) := by
  unfold IsExplicit
  rfl

/-- Characterization of `ExpRKTableau.IsExplicit`. -/
@[simp]
theorem isExplicit_iff {s : ℕ} {T : ExpRKTableau s} :
    T.IsExplicit ↔
      (∀ i j : Fin s, (i : ℕ) ≤ (j : ℕ) → T.a i j = 0) ∧ (∀ hs : 0 < s, T.c ⟨0, hs⟩ = 0) := by
  rw [isExplicit_def]

/-- Every internal and quadrature weight in `T` uses only nonnegative argument scales. -/
def HasNonnegScales {s : ℕ} (T : ExpRKTableau s) : Prop :=
  (∀ i j : Fin s, (T.a i j).HasNonnegScales) ∧ (∀ i : Fin s, (T.b i).HasNonnegScales)

/-- Definitional unfolding of `ExpRKTableau.HasNonnegScales`. -/
theorem hasNonnegScales_def {s : ℕ} (T : ExpRKTableau s) :
    T.HasNonnegScales =
      ((∀ i j : Fin s, (T.a i j).HasNonnegScales) ∧ (∀ i : Fin s, (T.b i).HasNonnegScales)) := by
  unfold HasNonnegScales
  rfl

/-- Characterization of `ExpRKTableau.HasNonnegScales`. -/
@[simp]
theorem hasNonnegScales_iff {s : ℕ} {T : ExpRKTableau s} :
    T.HasNonnegScales ↔
      (∀ i j : Fin s, (T.a i j).HasNonnegScales) ∧ (∀ i : Fin s, (T.b i).HasNonnegScales) := by
  rw [hasNonnegScales_def]

/-- All stage nodes lie in $[0, 1]$. -/
def HasUnitNodes {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ i : Fin s, 0 ≤ T.c i ∧ T.c i ≤ 1

/-- Definitional unfolding of `ExpRKTableau.HasUnitNodes`. -/
theorem hasUnitNodes_def {s : ℕ} (T : ExpRKTableau s) :
    T.HasUnitNodes = ∀ i : Fin s, 0 ≤ T.c i ∧ T.c i ≤ 1 := by
  unfold HasUnitNodes
  rfl

/-- Characterization of `ExpRKTableau.HasUnitNodes`. -/
@[simp]
theorem hasUnitNodes_iff {s : ℕ} {T : ExpRKTableau s} :
    T.HasUnitNodes ↔ ∀ i : Fin s, 0 ≤ T.c i ∧ T.c i ≤ 1 := by
  rw [hasUnitNodes_def]

/-! ### 2. Bounded-Operator ExpRK Stage, Defect, Step, and Quadrature Formulas -/

section BoundedEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Internal stage $U_{n,i}$ of an explicit expRK method applied to $u'(t) = A u(t) + g(t, u(t))$
with bounded operator $A \in \mathcal{L}(E)$ (equations `(1.2a)` and `(1.3)`). -/
noncomputable def stage {s : ℕ} (T : ExpRKTableau s) (A : E →L[ℝ] E) (g : ℝ → E → E)
    (tₙ h : ℝ) (uₙ : E) (i : Fin s) : E :=
  uₙ + (T.c i * h) • phiSeries 1 ((T.c i * h) • A) (A uₙ + g tₙ uₙ) +
    h • ∑ j : Fin s, if _hji : (j : ℕ) < (i : ℕ) then
      ((T.a i j).eval (h • A))
        (g (tₙ + T.c j * h) (T.stage A g tₙ h uₙ j) - g tₙ uₙ)
    else 0
termination_by (i : ℕ)

/-- Stage defect $D_{n,i} = g(t_n + c_i h, U_{n,i}) - g(t_n, u_n)$ (equation `(1.3)`). -/
noncomputable def stageDefect {s : ℕ} (T : ExpRKTableau s) (A : E →L[ℝ] E) (g : ℝ → E → E)
    (tₙ h : ℝ) (uₙ : E) (i : Fin s) : E :=
  g (tₙ + T.c i * h) (T.stage A g tₙ h uₙ i) - g tₙ uₙ

/-- Definitional unfolding of `ExpRKTableau.stageDefect`. -/
theorem stageDefect_def {s : ℕ} (T : ExpRKTableau s) (A : E →L[ℝ] E) (g : ℝ → E → E)
    (tₙ h : ℝ) (uₙ : E) (i : Fin s) :
    T.stageDefect A g tₙ h uₙ i =
      g (tₙ + T.c i * h) (T.stage A g tₙ h uₙ i) - g tₙ uₙ := by
  unfold stageDefect
  rfl

/-- Explicit stage recurrence formula matching `(1.2a)`. -/
theorem stage_eq {s : ℕ} (T : ExpRKTableau s) (A : E →L[ℝ] E) (g : ℝ → E → E)
    (tₙ h : ℝ) (uₙ : E) (i : Fin s) :
    T.stage A g tₙ h uₙ i =
      uₙ + (T.c i * h) • phiSeries 1 ((T.c i * h) • A) (A uₙ + g tₙ uₙ) +
        h • ∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
          ((T.a i j).eval (h • A)) (T.stageDefect A g tₙ h uₙ j)
        else 0 := by
  rw [stage]
  rfl

/-- Under `T.IsExplicit`, upper-triangular stage sums collapse to full `Fin s` sums. -/
theorem stage_eq_sum_univ {s : ℕ} {T : ExpRKTableau s} (hT : T.IsExplicit)
    (A : E →L[ℝ] E) (g : ℝ → E → E) (tₙ h : ℝ) (uₙ : E) (i : Fin s) :
    T.stage A g tₙ h uₙ i =
      uₙ + (T.c i * h) • phiSeries 1 ((T.c i * h) • A) (A uₙ + g tₙ uₙ) +
        h • ∑ j : Fin s, ((T.a i j).eval (h • A)) (T.stageDefect A g tₙ h uₙ j) := by
  rw [stage_eq]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hlt
  · rfl
  · rw [hT.1 i j (le_of_not_gt hlt), PhiWeight.eval_zero, zero_apply]

/-- Classical stage `1` (index `0`) satisfies $U_{n,0} = u_n$ when `T.IsExplicit`. -/
theorem stage_zero {s : ℕ} {T : ExpRKTableau s} (hT : T.IsExplicit)
    (A : E →L[ℝ] E) (g : ℝ → E → E) (tₙ h : ℝ) (uₙ : E) (hs : 0 < s) :
    T.stage A g tₙ h uₙ ⟨0, hs⟩ = uₙ := by
  rw [stage_eq]
  simp [hT.2 hs]

/-- Stage defect at index `0` vanishes identically when `T.IsExplicit`. -/
theorem stageDefect_zero {s : ℕ} {T : ExpRKTableau s} (hT : T.IsExplicit)
    (A : E →L[ℝ] E) (g : ℝ → E → E) (tₙ h : ℝ) (uₙ : E) (hs : 0 < s) :
    T.stageDefect A g tₙ h uₙ ⟨0, hs⟩ = 0 := by
  simp [stageDefect_def, hT.2 hs, stage_zero hT]

/-- At step size $h = 0$, every internal stage equals $u_n$. -/
@[simp]
theorem stage_zero_step {s : ℕ} (T : ExpRKTableau s) (A : E →L[ℝ] E) (g : ℝ → E → E)
    (tₙ : ℝ) (uₙ : E) (i : Fin s) :
    T.stage A g tₙ 0 uₙ i = uₙ := by
  rw [stage_eq]
  simp

/-- One-step update $u_{n+1}$ of an explicit expRK method (equation `(1.2b)`). -/
noncomputable def step {s : ℕ} (T : ExpRKTableau s) (A : E →L[ℝ] E) (g : ℝ → E → E)
    (tₙ h : ℝ) (uₙ : E) : E :=
  uₙ + h • phiSeries 1 (h • A) (A uₙ + g tₙ uₙ) +
    h • ∑ i : Fin s, ((T.b i).eval (h • A)) (T.stageDefect A g tₙ h uₙ i)

/-- Definitional unfolding of `ExpRKTableau.step`. -/
theorem step_def {s : ℕ} (T : ExpRKTableau s) (A : E →L[ℝ] E) (g : ℝ → E → E)
    (tₙ h : ℝ) (uₙ : E) :
    T.step A g tₙ h uₙ =
      uₙ + h • phiSeries 1 (h • A) (A uₙ + g tₙ uₙ) +
        h • ∑ i : Fin s, ((T.b i).eval (h • A)) (T.stageDefect A g tₙ h uₙ i) := by
  unfold step
  rfl

/-- At step size $h = 0$, the step map returns $u_n$. -/
@[simp]
theorem step_zero_step {s : ℕ} (T : ExpRKTableau s) (A : E →L[ℝ] E) (g : ℝ → E → E)
    (tₙ : ℝ) (uₙ : E) :
    T.step A g tₙ 0 uₙ = uₙ := by
  simp [step_def]

/-- Discrete trajectory generated by `T.step` starting from `(t₀, u₀)`. -/
noncomputable def trajectory {s : ℕ} (T : ExpRKTableau s) (A : E →L[ℝ] E) (g : ℝ → E → E)
    (t₀ h : ℝ) (u₀ : E) : ℕ → E
  | 0 => u₀
  | n + 1 => T.step A g (t₀ + (n : ℝ) * h) h (T.trajectory A g t₀ h u₀ n)

/-- Initial iterate of `ExpRKTableau.trajectory`. -/
@[simp]
theorem trajectory_zero {s : ℕ} (T : ExpRKTableau s) (A : E →L[ℝ] E) (g : ℝ → E → E)
    (t₀ h : ℝ) (u₀ : E) :
    T.trajectory A g t₀ h u₀ 0 = u₀ := by
  unfold trajectory
  rfl

/-- Recursive step of `ExpRKTableau.trajectory`. -/
@[simp]
theorem trajectory_succ {s : ℕ} (T : ExpRKTableau s) (A : E →L[ℝ] E) (g : ℝ → E → E)
    (t₀ h : ℝ) (u₀ : E) (n : ℕ) :
    T.trajectory A g t₀ h u₀ (n + 1) =
      T.step A g (t₀ + (n : ℝ) * h) h (T.trajectory A g t₀ h u₀ n) := by
  conv_lhs => unfold trajectory

end BoundedEvolution

section BoundedQuadrature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Fundamental $\varphi_1$ variation-of-constants identity for a bounded operator $A$:
$u + \tau \varphi_1(\tau A) (A u + v) = \exp(\tau A) u + \tau \varphi_1(\tau A) v$. -/
theorem add_smul_phiSeries_one_eq_exp_add (A : E →L[ℝ] E) (τ : ℝ) (u v : E) :
    u + τ • phiSeries 1 (τ • A) (A u + v) =
      NormedSpace.exp (τ • A) u + τ • phiSeries 1 (τ • A) v := by
  have h1 := phiSeries_succ_apply_smul A 0 τ u
  rw [phiSeries_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, map_smul] at h1
  rw [map_add, smul_add, h1]
  abel

/-- Quadrature reformulation of `ExpRKTableau.stage` in terms of $\exp(c_i h A)$. -/
theorem stage_eq_quadrature {s : ℕ} (T : ExpRKTableau s) (A : E →L[ℝ] E) (g : ℝ → E → E)
    (tₙ h : ℝ) (uₙ : E) (i : Fin s) :
    T.stage A g tₙ h uₙ i =
      NormedSpace.exp ((T.c i * h) • A) uₙ +
        (T.c i * h) • phiSeries 1 ((T.c i * h) • A) (g tₙ uₙ) +
        h • ∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
          ((T.a i j).eval (h • A)) (T.stageDefect A g tₙ h uₙ j)
        else 0 := by
  rw [stage_eq, add_smul_phiSeries_one_eq_exp_add]

/-- Quadrature reformulation of `ExpRKTableau.step` in terms of $\exp(h A)$. -/
theorem step_eq_quadrature {s : ℕ} (T : ExpRKTableau s) (A : E →L[ℝ] E) (g : ℝ → E → E)
    (tₙ h : ℝ) (uₙ : E) :
    T.step A g tₙ h uₙ =
      NormedSpace.exp (h • A) uₙ + h • phiSeries 1 (h • A) (g tₙ uₙ) +
        h • ∑ i : Fin s, ((T.b i).eval (h • A)) (T.stageDefect A g tₙ h uₙ i) := by
  rw [step_def, add_smul_phiSeries_one_eq_exp_add]

end BoundedQuadrature

end ExpRKTableau

/-! ### 3. Unbounded $C_0$-Semigroup Evaluation and Exact Equivalence -/

section SemigroupPhiWeight

private theorem hasNonnegScales_neg_of {w : PhiWeight} (hw : w.HasNonnegScales) :
    (-w).HasNonnegScales := fun _ ht ↦ by
  rw [PhiWeight.neg_terms, List.mem_map] at ht
  rcases ht with ⟨s, hs, rfl⟩
  exact hw s hs

private theorem hasNonnegScales_sub_of {w₁ w₂ : PhiWeight}
    (h₁ : w₁.HasNonnegScales) (h₂ : w₂.HasNonnegScales) : (w₁ - w₂).HasNonnegScales :=
  PhiWeight.hasNonnegScales_add h₁ (hasNonnegScales_neg_of h₂)

private theorem hasNonnegScales_smul_of {c : ℝ} {w : PhiWeight} (hw : w.HasNonnegScales) :
    (c • w).HasNonnegScales := fun _ ht ↦ by
  rw [PhiWeight.smul_terms, List.mem_map] at ht
  rcases ht with ⟨s, hs, rfl⟩
  exact hw s hs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Evaluation of a `PhiWeight` on a strongly continuous semigroup `S` at step size `h`:
$w(h; S) = \sum_m \alpha_m \varphi_{k_m}(\gamma_m h A) \in \mathcal{L}(X)$. -/
noncomputable def evalPhiWeight (w : PhiWeight) (S : StronglyContinuousSemigroup X) (h : ℝ) :
    X →L[ℝ] X :=
  (w.terms.map fun t ↦ t.1 • S.phiOperator t.2.1 (t.2.2 * h)).sum

/-- Definitional unfolding of `evalPhiWeight`. -/
theorem evalPhiWeight_def (w : PhiWeight) (S : StronglyContinuousSemigroup X) (h : ℝ) :
    evalPhiWeight w S h =
      (w.terms.map fun t ↦ t.1 • S.phiOperator t.2.1 (t.2.2 * h)).sum := by
  unfold evalPhiWeight
  rfl

@[simp]
theorem evalPhiWeight_zero (S : StronglyContinuousSemigroup X) (h : ℝ) :
    evalPhiWeight 0 S h = 0 := by
  rw [evalPhiWeight_def]
  simp

@[simp]
theorem evalPhiWeight_phi (c : ℝ) (k : ℕ) (s : ℝ) (S : StronglyContinuousSemigroup X) (h : ℝ) :
    evalPhiWeight (PhiWeight.phi c k s) S h = c • S.phiOperator k (s * h) := by
  simp [evalPhiWeight_def]

@[simp]
theorem evalPhiWeight_add (w₁ w₂ : PhiWeight) (S : StronglyContinuousSemigroup X) (h : ℝ) :
    evalPhiWeight (w₁ + w₂) S h = evalPhiWeight w₁ S h + evalPhiWeight w₂ S h := by
  simp [evalPhiWeight_def]

@[simp]
theorem evalPhiWeight_neg (w : PhiWeight) (S : StronglyContinuousSemigroup X) (h : ℝ) :
    evalPhiWeight (-w) S h = -evalPhiWeight w S h := by
  rw [evalPhiWeight_def, evalPhiWeight_def, PhiWeight.neg_terms]
  induction w.terms with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, neg_smul, ih, neg_add]

@[simp]
theorem evalPhiWeight_sub (w₁ w₂ : PhiWeight) (S : StronglyContinuousSemigroup X) (h : ℝ) :
    evalPhiWeight (w₁ - w₂) S h = evalPhiWeight w₁ S h - evalPhiWeight w₂ S h := by
  change evalPhiWeight (w₁ + (-w₂)) S h = _
  rw [evalPhiWeight_add, evalPhiWeight_neg, sub_eq_add_neg]

@[simp]
theorem evalPhiWeight_smul (c : ℝ) (w : PhiWeight) (S : StronglyContinuousSemigroup X) (h : ℝ) :
    evalPhiWeight (c • w) S h = c • evalPhiWeight w S h := by
  rw [evalPhiWeight_def, evalPhiWeight_def, PhiWeight.smul_terms]
  induction w.terms with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, mul_smul, ih, smul_add]

/-- Zero-step evaluation of `evalPhiWeight` reduces to `w.scalarZero • id`. -/
@[simp]
theorem evalPhiWeight_zero_step (w : PhiWeight) (S : StronglyContinuousSemigroup X) :
    evalPhiWeight w S 0 = w.scalarZero • (1 : X →L[ℝ] X) := by
  rw [evalPhiWeight_def, PhiWeight.scalarZero_def]
  induction w.terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [mul_zero, S.phiOperator_zero_step, ← ContinuousLinearMap.one_def, smul_smul,
      ← add_smul]

/-- Exact bridge from `evalPhiWeight` on `StronglyContinuousSemigroup.ofBounded A` to
`PhiWeight.eval (h • A)` when `w` has nonnegative scales and $h \ge 0$. -/
theorem evalPhiWeight_ofBounded (w : PhiWeight) (hw : w.HasNonnegScales)
    (A : X →L[ℝ] X) {h : ℝ} (hh : 0 ≤ h) :
    evalPhiWeight w (StronglyContinuousSemigroup.ofBounded A) h = w.eval (h • A) := by
  rw [evalPhiWeight_def, PhiWeight.eval_def]
  have haux : ∀ l : List (ℝ × ℕ × ℝ), (∀ t ∈ l, 0 ≤ t.2.2) →
      (l.map fun t ↦ t.1 • (StronglyContinuousSemigroup.ofBounded A).phiOperator
        t.2.1 (t.2.2 * h)).sum =
      (l.map fun t ↦ t.1 • phiSeries t.2.1 (t.2.2 • (h • A))).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons t ts ih =>
      have ht0 : 0 ≤ t.2.2 := hl t (by simp)
      have hts : ∀ s ∈ ts, 0 ≤ s.2.2 := fun s hs ↦ hl s (by simp [hs])
      simp only [List.map_cons, List.sum_cons]
      rw [ih hts, ofBounded_phiOperator_eq_phiSeries A t.2.1 (mul_nonneg ht0 hh), smul_smul]
  exact haux w.terms hw

/-- Operator-norm bound on `S.phiOperator k t` for $t \ge 0$ under a growth bound `(ω, M)`. -/
theorem norm_phiOperator_le_of_hasGrowthBound (S : StronglyContinuousSemigroup X)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.phiOperator k t‖ ≤ M * Real.exp (max ω 0 * t) / (k.factorial : ℝ) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hb.one_le
  cases k with
  | zero =>
    rw [S.phiOperator_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact hb.norm_le_mul_exp_max_zero_mul_of_le ht le_rfl
  | succ j =>
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [S.phiOperator_succ_apply]
    set B : ℝ := M * Real.exp (max ω 0 * t) * ‖v‖
    have hgi : IntervalIntegrable (fun θ : ℝ ↦ (θ ^ j / (j.factorial : ℝ)) * B)
        volume 0 1 :=
      (((continuous_pow j).div_const _).mul continuous_const).intervalIntegrable 0 1
    have hle : ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
        ‖(θ ^ j / (j.factorial : ℝ)) • S.realOperator ((1 - θ) * t) v‖ ≤
          (θ ^ j / (j.factorial : ℝ)) * B := by
      rintro θ ⟨hθ0, hθ1⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsub : 0 ≤ (1 - θ) * t := mul_nonneg (sub_nonneg.mpr hθ1) ht
      have hsub_le : (1 - θ) * t ≤ t := by nlinarith
      exact (S.realOperator _).le_opNorm v |>.trans
        (mul_le_mul_of_nonneg_right (hb.norm_le_mul_exp_max_zero_mul_of_le hsub hsub_le)
          (norm_nonneg v))
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall hle) hgi).trans_eq ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_pow,
      zero_pow (Nat.succ_ne_zero j), sub_zero, one_pow]
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    dsimp only [B]
    field_simp

/-- Semigroup-uniform operator norm bound for `evalPhiWeight w S h`:
$\|w(h; S)\| \le M e^{\max(\omega, 0) w.\mathrm{maxScale} \cdot h} \cdot w.\mathrm{coeffBound}$. -/
theorem norm_evalPhiWeight_le (w : PhiWeight) (hw : w.HasNonnegScales)
    (S : StronglyContinuousSemigroup X) {ω M h : ℝ} (hb : S.HasGrowthBound ω M) (hh : 0 ≤ h) :
    ‖evalPhiWeight w S h‖ ≤ M * Real.exp (max ω 0 * (w.maxScale * h)) * w.coeffBound := by
  have hM0 : 0 ≤ M := zero_le_one.trans hb.one_le
  rw [evalPhiWeight_def, PhiWeight.coeffBound_def]
  have hterm : ∀ t ∈ w.terms,
      ‖t.1 • S.phiOperator t.2.1 (t.2.2 * h)‖ ≤
        M * Real.exp (max ω 0 * (w.maxScale * h)) * (|t.1| / (t.2.1.factorial : ℝ)) := by
    intro t ht
    have ht0 : 0 ≤ t.2.2 := hw t ht
    have htle : t.2.2 ≤ w.maxScale := PhiWeight.scale_le_maxScale ht
    have hth0 : 0 ≤ t.2.2 * h := mul_nonneg ht0 hh
    have hthle : t.2.2 * h ≤ w.maxScale * h := mul_le_mul_of_nonneg_right htle hh
    have hphi := norm_phiOperator_le_of_hasGrowthBound S hb t.2.1 hth0
    rw [norm_smul, Real.norm_eq_abs]
    calc |t.1| * ‖S.phiOperator t.2.1 (t.2.2 * h)‖
        ≤ |t.1| * (M * Real.exp (max ω 0 * (t.2.2 * h)) / (t.2.1.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hphi (abs_nonneg _)
      _ ≤ |t.1| * (M * Real.exp (max ω 0 * (w.maxScale * h)) / (t.2.1.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          refine mul_le_mul_of_nonneg_left ?_ hM0
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hthle (le_max_right ω 0))
      _ = M * Real.exp (max ω 0 * (w.maxScale * h)) * (|t.1| / (t.2.1.factorial : ℝ)) := by
          ring
  have haux : ∀ l : List (ℝ × ℕ × ℝ),
      (∀ t ∈ l, ‖t.1 • S.phiOperator t.2.1 (t.2.2 * h)‖ ≤
        M * Real.exp (max ω 0 * (w.maxScale * h)) * (|t.1| / (t.2.1.factorial : ℝ))) →
      ‖(l.map fun t ↦ t.1 • S.phiOperator t.2.1 (t.2.2 * h)).sum‖ ≤
        M * Real.exp (max ω 0 * (w.maxScale * h)) *
          (l.map fun t ↦ |t.1| / (t.2.1.factorial : ℝ)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      exact (norm_add_le _ _).trans
        (add_le_add (hl t List.mem_cons_self) (ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)))
  exact haux w.terms hterm

namespace ExpRKTableau

/-- Internal stage $U_{n,i}$ of an explicit expRK tableau evaluated on a $C_0$-semigroup `S`
(generalizing `(1.2a)` to possibly unbounded generators via the Duhamel variation-of-constants
formulation). -/
noncomputable def semigroupStage {s : ℕ} (T : ExpRKTableau s) (S : StronglyContinuousSemigroup X)
    (g : ℝ → X → X) (tₙ h : ℝ) (uₙ : X) (i : Fin s) : X :=
  S.realOperator (T.c i * h) uₙ + (T.c i * h) • S.phiOperator 1 (T.c i * h) (g tₙ uₙ) +
    h • ∑ j : Fin s, if _hji : (j : ℕ) < (i : ℕ) then
      evalPhiWeight (T.a i j) S h
        (g (tₙ + T.c j * h) (T.semigroupStage S g tₙ h uₙ j) - g tₙ uₙ)
    else 0
termination_by (i : ℕ)

/-- Stage defect $D_{n,i}$ in the $C_0$-semigroup formulation. -/
noncomputable def semigroupStageDefect {s : ℕ} (T : ExpRKTableau s)
    (S : StronglyContinuousSemigroup X) (g : ℝ → X → X) (tₙ h : ℝ) (uₙ : X) (i : Fin s) : X :=
  g (tₙ + T.c i * h) (T.semigroupStage S g tₙ h uₙ i) - g tₙ uₙ

/-- Definitional unfolding of `ExpRKTableau.semigroupStageDefect`. -/
theorem semigroupStageDefect_def {s : ℕ} (T : ExpRKTableau s) (S : StronglyContinuousSemigroup X)
    (g : ℝ → X → X) (tₙ h : ℝ) (uₙ : X) (i : Fin s) :
    T.semigroupStageDefect S g tₙ h uₙ i =
      g (tₙ + T.c i * h) (T.semigroupStage S g tₙ h uₙ i) - g tₙ uₙ := by
  unfold semigroupStageDefect
  rfl

/-- Explicit stage recurrence formula for `ExpRKTableau.semigroupStage`. -/
theorem semigroupStage_eq {s : ℕ} (T : ExpRKTableau s) (S : StronglyContinuousSemigroup X)
    (g : ℝ → X → X) (tₙ h : ℝ) (uₙ : X) (i : Fin s) :
    T.semigroupStage S g tₙ h uₙ i =
      S.realOperator (T.c i * h) uₙ + (T.c i * h) • S.phiOperator 1 (T.c i * h) (g tₙ uₙ) +
        h • ∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
          evalPhiWeight (T.a i j) S h (T.semigroupStageDefect S g tₙ h uₙ j)
        else 0 := by
  rw [semigroupStage]
  rfl

/-- Under `T.IsExplicit`, upper-triangular semigroup stage sums collapse to full `Fin s` sums. -/
theorem semigroupStage_eq_sum_univ {s : ℕ} {T : ExpRKTableau s} (hT : T.IsExplicit)
    (S : StronglyContinuousSemigroup X) (g : ℝ → X → X) (tₙ h : ℝ) (uₙ : X) (i : Fin s) :
    T.semigroupStage S g tₙ h uₙ i =
      S.realOperator (T.c i * h) uₙ + (T.c i * h) • S.phiOperator 1 (T.c i * h) (g tₙ uₙ) +
        h • ∑ j : Fin s, evalPhiWeight (T.a i j) S h (T.semigroupStageDefect S g tₙ h uₙ j) := by
  rw [semigroupStage_eq]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hlt
  · rfl
  · rw [hT.1 i j (le_of_not_gt hlt), evalPhiWeight_zero, zero_apply]

/-- Classical stage `1` (index `0`) satisfies $U_{n,0} = u_n$ in `semigroupStage`. -/
theorem semigroupStage_zero {s : ℕ} {T : ExpRKTableau s} (hT : T.IsExplicit)
    (S : StronglyContinuousSemigroup X) (g : ℝ → X → X) (tₙ h : ℝ) (uₙ : X) (hs : 0 < s) :
    T.semigroupStage S g tₙ h uₙ ⟨0, hs⟩ = uₙ := by
  rw [semigroupStage_eq]
  simp [hT.2 hs]

/-- Semigroup stage defect at index `0` vanishes identically when `T.IsExplicit`. -/
theorem semigroupStageDefect_zero {s : ℕ} {T : ExpRKTableau s} (hT : T.IsExplicit)
    (S : StronglyContinuousSemigroup X) (g : ℝ → X → X) (tₙ h : ℝ) (uₙ : X) (hs : 0 < s) :
    T.semigroupStageDefect S g tₙ h uₙ ⟨0, hs⟩ = 0 := by
  simp [semigroupStageDefect_def, hT.2 hs, semigroupStage_zero hT]

/-- At step size $h = 0$, `semigroupStage` returns $u_n$. -/
@[simp]
theorem semigroupStage_zero_step {s : ℕ} (T : ExpRKTableau s) (S : StronglyContinuousSemigroup X)
    (g : ℝ → X → X) (tₙ : ℝ) (uₙ : X) (i : Fin s) :
    T.semigroupStage S g tₙ 0 uₙ i = uₙ := by
  rw [semigroupStage_eq]
  simp

/-- One-step update $u_{n+1}$ of an explicit expRK tableau evaluated on a $C_0$-semigroup `S`. -/
noncomputable def semigroupStep {s : ℕ} (T : ExpRKTableau s) (S : StronglyContinuousSemigroup X)
    (g : ℝ → X → X) (tₙ h : ℝ) (uₙ : X) : X :=
  S.realOperator h uₙ + h • S.phiOperator 1 h (g tₙ uₙ) +
    h • ∑ i : Fin s, evalPhiWeight (T.b i) S h (T.semigroupStageDefect S g tₙ h uₙ i)

/-- Definitional unfolding of `ExpRKTableau.semigroupStep`. -/
theorem semigroupStep_def {s : ℕ} (T : ExpRKTableau s) (S : StronglyContinuousSemigroup X)
    (g : ℝ → X → X) (tₙ h : ℝ) (uₙ : X) :
    T.semigroupStep S g tₙ h uₙ =
      S.realOperator h uₙ + h • S.phiOperator 1 h (g tₙ uₙ) +
        h • ∑ i : Fin s, evalPhiWeight (T.b i) S h (T.semigroupStageDefect S g tₙ h uₙ i) := by
  unfold semigroupStep
  rfl

/-- At step size $h = 0$, `semigroupStep` returns $u_n$. -/
@[simp]
theorem semigroupStep_zero_step {s : ℕ} (T : ExpRKTableau s) (S : StronglyContinuousSemigroup X)
    (g : ℝ → X → X) (tₙ : ℝ) (uₙ : X) :
    T.semigroupStep S g tₙ 0 uₙ = uₙ := by
  simp [semigroupStep_def]

/-- Discrete trajectory generated by `T.semigroupStep` starting from `(t₀, u₀)`. -/
noncomputable def semigroupTrajectory {s : ℕ} (T : ExpRKTableau s)
    (S : StronglyContinuousSemigroup X) (g : ℝ → X → X) (t₀ h : ℝ) (u₀ : X) : ℕ → X
  | 0 => u₀
  | n + 1 => T.semigroupStep S g (t₀ + (n : ℝ) * h) h (T.semigroupTrajectory S g t₀ h u₀ n)

/-- Initial iterate of `ExpRKTableau.semigroupTrajectory`. -/
@[simp]
theorem semigroupTrajectory_zero {s : ℕ} (T : ExpRKTableau s) (S : StronglyContinuousSemigroup X)
    (g : ℝ → X → X) (t₀ h : ℝ) (u₀ : X) :
    T.semigroupTrajectory S g t₀ h u₀ 0 = u₀ := by
  unfold semigroupTrajectory
  rfl

/-- Recursive step of `ExpRKTableau.semigroupTrajectory`. -/
@[simp]
theorem semigroupTrajectory_succ {s : ℕ} (T : ExpRKTableau s) (S : StronglyContinuousSemigroup X)
    (g : ℝ → X → X) (t₀ h : ℝ) (u₀ : X) (n : ℕ) :
    T.semigroupTrajectory S g t₀ h u₀ (n + 1) =
      T.semigroupStep S g (t₀ + (n : ℝ) * h) h (T.semigroupTrajectory S g t₀ h u₀ n) := by
  conv_lhs => unfold semigroupTrajectory

/-- Agreement of `semigroupStage` on `ofBounded A` with `stage A` for $h \ge 0$ and $c_i \ge 0$. -/
theorem semigroupStage_ofBounded {s : ℕ} (T : ExpRKTableau s) (hT_sc : T.HasNonnegScales)
    (hc : ∀ i : Fin s, 0 ≤ T.c i) (A : X →L[ℝ] X) (g : ℝ → X → X) (tₙ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (uₙ : X) (i : Fin s) :
    T.semigroupStage (StronglyContinuousSemigroup.ofBounded A) g tₙ h uₙ i =
      T.stage A g tₙ h uₙ i := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (i : ℕ) = k := ⟨i, rfl⟩
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    subst hk
    rw [semigroupStage_eq, stage_eq_quadrature]
    have hci : 0 ≤ T.c i * h := mul_nonneg (hc i) hh
    rw [StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg A hci,
      ofBounded_phiOperator_eq_phiSeries A 1 hci]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hlt
    · have ihj := ih (j : ℕ) hlt j rfl
      rw [evalPhiWeight_ofBounded _ (hT_sc.1 i j) A hh, stageDefect_def,
        semigroupStageDefect_def, ihj]
    · rfl

/-- Agreement of `semigroupStep` on `ofBounded A` with `step A` for $h \ge 0$ and $c_i \ge 0$. -/
theorem semigroupStep_ofBounded {s : ℕ} (T : ExpRKTableau s) (hT_sc : T.HasNonnegScales)
    (hc : ∀ i : Fin s, 0 ≤ T.c i) (A : X →L[ℝ] X) (g : ℝ → X → X) (tₙ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (uₙ : X) :
    T.semigroupStep (StronglyContinuousSemigroup.ofBounded A) g tₙ h uₙ =
      T.step A g tₙ h uₙ := by
  rw [semigroupStep_def, step_eq_quadrature,
    StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg A hh,
    ofBounded_phiOperator_eq_phiSeries A 1 hh]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [evalPhiWeight_ofBounded _ (hT_sc.2 i) A hh, semigroupStageDefect_def, stageDefect_def,
    semigroupStage_ofBounded T hT_sc hc A g tₙ hh uₙ i]

end ExpRKTableau

end SemigroupPhiWeight

/-! ### 4. Simultaneous $\varphi$-Combination Operator $L_{\rho_i, V}$ (`phipm_simul_iom`) -/

section PhipmComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Simultaneous $\varphi$-combination operator
$L_{\rho, V} = \sum_{l=0}^q \rho^l \varphi_l(\rho M) v_l$ appearing in `(2.1)`–`(2.2)` and
`(5.2)` (`phipm_simul_iom`), realized via `NumericalAnalysis.phiCombTraj`. -/
noncomputable def phipmComb (M : E →L[ℝ] E) {q : ℕ} (ρ : ℝ) (v : Fin (q + 1) → E) : E :=
  phiCombTraj M v ρ

/-- Definitional unfolding of `phipmComb`. -/
theorem phipmComb_def (M : E →L[ℝ] E) {q : ℕ} (ρ : ℝ) (v : Fin (q + 1) → E) :
    phipmComb M ρ v = phiCombTraj M v ρ := by
  unfold phipmComb
  rfl

/-- Explicit power-series sum formula for `phipmComb` matching `(2.1)` and `(5.2)`. -/
theorem phipmComb_eq_sum (M : E →L[ℝ] E) {q : ℕ} (ρ : ℝ) (v : Fin (q + 1) → E) :
    phipmComb M ρ v = ∑ l : Fin (q + 1), (ρ ^ (l : ℕ)) • phiSeries (l : ℕ) (ρ • M) (v l) := by
  rw [phipmComb_def, phiCombTraj_def]

/-- Rescaled matrix form $M = h A$ matching `(5.2)`–`(5.3)`. -/
theorem phipmComb_smul (A : E →L[ℝ] E) {q : ℕ} (h ρ : ℝ) (v : Fin (q + 1) → E) :
    phipmComb (h • A) ρ v =
      ∑ l : Fin (q + 1), (ρ ^ (l : ℕ)) • phiSeries (l : ℕ) ((ρ * h) • A) (v l) := by
  simp only [phipmComb_eq_sum, smul_smul]

end PhipmComb

/-! ### 5. Defect Weights and Table 3.1 Stiff Order Conditions -/

namespace ExpRKTableau

/-- Quadrature defect weight
$\psi_j(Z) = \sum_{i=2}^s b_i(Z) \frac{c_i^{j-1}}{(j-1)!} - \varphi_j(Z)$ (equation `(3.3a)`).
Under `T.IsExplicit` and $j \ge 2$, `c 0 = 0` drops the stage-0 term. -/
noncomputable def psi {s : ℕ} (T : ExpRKTableau s) (j : ℕ) : PhiWeight :=
  ((List.finRange s).foldr
    (fun (i : Fin s) acc ↦ ((T.c i ^ (j - 1) / ((j - 1).factorial : ℝ)) • T.b i) + acc) 0) -
    PhiWeight.phi 1 j 1

/-- Definitional unfolding of `ExpRKTableau.psi`. -/
theorem psi_def {s : ℕ} (T : ExpRKTableau s) (j : ℕ) :
    T.psi j =
      ((List.finRange s).foldr
        (fun (i : Fin s) acc ↦ ((T.c i ^ (j - 1) / ((j - 1).factorial : ℝ)) • T.b i) + acc) 0) -
        PhiWeight.phi 1 j 1 := by
  unfold psi
  rfl

private theorem foldr_finRange_phiWeight_eval {s : ℕ} (f : Fin s → PhiWeight)
    {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (Z : 𝔸) :
    ((List.finRange s).foldr (fun i acc ↦ f i + acc) 0).eval Z =
      ∑ i : Fin s, (f i).eval Z := by
  have haux : ∀ l : List (Fin s),
      (l.foldr (fun i acc ↦ f i + acc) 0).eval Z = (l.map fun i ↦ (f i).eval Z).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.foldr_cons, PhiWeight.eval_add, ih, List.map_cons,
        List.sum_cons]
  rw [haux (List.finRange s), ← Fin.sum_univ_def]

private theorem foldr_finRange_phiWeight_evalSemigroup {s : ℕ} (f : Fin s → PhiWeight)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (h : ℝ) :
    evalPhiWeight ((List.finRange s).foldr (fun i acc ↦ f i + acc) 0) S h =
      ∑ i : Fin s, evalPhiWeight (f i) S h := by
  have haux : ∀ l : List (Fin s),
      evalPhiWeight (l.foldr (fun i acc ↦ f i + acc) 0) S h =
        (l.map fun i ↦ evalPhiWeight (f i) S h).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons, evalPhiWeight_add, ih, List.map_cons, List.sum_cons]
  rw [haux (List.finRange s), ← Fin.sum_univ_def]

/-- Evaluation of $\psi_j(Z)$ in any topological $\mathbb{R}$-algebra `𝔸`. -/
theorem psi_eval {s : ℕ} (T : ExpRKTableau s) (j : ℕ)
    {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (Z : 𝔸) :
    (T.psi j).eval Z =
      (∑ i : Fin s, (T.c i ^ (j - 1) / ((j - 1).factorial : ℝ)) • (T.b i).eval Z) -
        phiSeries j Z := by
  rw [psi_def, PhiWeight.eval_sub, foldr_finRange_phiWeight_eval]
  simp only [PhiWeight.eval_smul, PhiWeight.eval_phi, one_smul]

/-- Evaluation of $\psi_j$ on a $C_0$-semigroup `S` at step size `h`. -/
theorem psi_evalSemigroup {s : ℕ} (T : ExpRKTableau s) (j : ℕ)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (h : ℝ) :
    evalPhiWeight (T.psi j) S h =
      (∑ i : Fin s, (T.c i ^ (j - 1) / ((j - 1).factorial : ℝ)) • evalPhiWeight (T.b i) S h) -
        S.phiOperator j h := by
  rw [psi_def, evalPhiWeight_sub, foldr_finRange_phiWeight_evalSemigroup]
  simp only [evalPhiWeight_smul, evalPhiWeight_phi, one_smul, one_mul]

/-- Scalar value $\psi_j(0) = \sum_{i} \frac{c_i^{j-1}}{(j-1)!} b_i(0) - \frac{1}{j!}$. -/
theorem psi_scalarZero {s : ℕ} (T : ExpRKTableau s) (j : ℕ) :
    (T.psi j).scalarZero =
      (∑ i : Fin s, (T.c i ^ (j - 1) / ((j - 1).factorial : ℝ)) * (T.b i).scalarZero) -
        (j.factorial : ℝ)⁻¹ := by
  have h := congrArg (fun z : ℝ ↦ z) (T.psi_eval j (0 : ℝ))
  simp only [PhiWeight.eval_at_zero_real, smul_eq_mul, phiSeries_apply_zero_field] at h
  exact h

/-- `HasNonnegScales` is preserved by `ExpRKTableau.psi`. -/
theorem hasNonnegScales_psi {s : ℕ} {T : ExpRKTableau s} (hT : T.HasNonnegScales) (j : ℕ) :
    (T.psi j).HasNonnegScales := by
  rw [psi_def]
  refine hasNonnegScales_sub_of ?_ (PhiWeight.hasNonnegScales_phi zero_le_one)
  induction List.finRange s with
  | nil => exact PhiWeight.hasNonnegScales_zero
  | cons i is ih =>
    exact PhiWeight.hasNonnegScales_add (hasNonnegScales_smul_of (hT.2 i)) ih

/-- Internal stage defect weight
$\psi_{j,i}(Z) = \sum_{k=2}^{i-1} a_{ik}(Z) \frac{c_k^{j-1}}{(j-1)!} - c_i^j \varphi_j(c_i Z)$
(equation `(3.3b)`). -/
noncomputable def psiStage {s : ℕ} (T : ExpRKTableau s) (j : ℕ) (i : Fin s) : PhiWeight :=
  ((List.finRange s).foldr (fun (k : Fin s) acc ↦
    (if (k : ℕ) < (i : ℕ) then
      (T.c k ^ (j - 1) / ((j - 1).factorial : ℝ)) • T.a i k else 0) + acc) 0) -
    PhiWeight.phi (T.c i ^ j) j (T.c i)

/-- Definitional unfolding of `ExpRKTableau.psiStage`. -/
theorem psiStage_def {s : ℕ} (T : ExpRKTableau s) (j : ℕ) (i : Fin s) :
    T.psiStage j i =
      ((List.finRange s).foldr (fun (k : Fin s) acc ↦
        (if (k : ℕ) < (i : ℕ) then
          (T.c k ^ (j - 1) / ((j - 1).factorial : ℝ)) • T.a i k else 0) + acc) 0) -
        PhiWeight.phi (T.c i ^ j) j (T.c i) := by
  unfold psiStage
  rfl

/-- Evaluation of $\psi_{j,i}(Z)$ in any topological $\mathbb{R}$-algebra `𝔸`. -/
theorem psiStage_eval {s : ℕ} (T : ExpRKTableau s) (j : ℕ) (i : Fin s)
    {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (Z : 𝔸) :
    (T.psiStage j i).eval Z =
      (∑ k : Fin s, if (k : ℕ) < (i : ℕ) then
        (T.c k ^ (j - 1) / ((j - 1).factorial : ℝ)) • (T.a i k).eval Z else 0) -
        (T.c i ^ j) • phiSeries j (T.c i • Z) := by
  rw [psiStage_def, PhiWeight.eval_sub, foldr_finRange_phiWeight_eval]
  simp only [PhiWeight.eval_phi]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- Evaluation of $\psi_{j,i}$ on a $C_0$-semigroup `S` at step size `h`. -/
theorem psiStage_evalSemigroup {s : ℕ} (T : ExpRKTableau s) (j : ℕ) (i : Fin s)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (h : ℝ) :
    evalPhiWeight (T.psiStage j i) S h =
      (∑ k : Fin s, if (k : ℕ) < (i : ℕ) then
        (T.c k ^ (j - 1) / ((j - 1).factorial : ℝ)) • evalPhiWeight (T.a i k) S h else 0) -
        (T.c i ^ j) • S.phiOperator j (T.c i * h) := by
  rw [psiStage_def, evalPhiWeight_sub, foldr_finRange_phiWeight_evalSemigroup]
  simp only [evalPhiWeight_phi]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- Under `T.IsExplicit`, the sum in `psiStage_eval` runs over all `k : Fin s`. -/
theorem psiStage_eval_of_isExplicit {s : ℕ} {T : ExpRKTableau s} (hT : T.IsExplicit)
    (j : ℕ) (i : Fin s) {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (Z : 𝔸) :
    (T.psiStage j i).eval Z =
      (∑ k : Fin s, (T.c k ^ (j - 1) / ((j - 1).factorial : ℝ)) • (T.a i k).eval Z) -
        (T.c i ^ j) • phiSeries j (T.c i • Z) := by
  rw [psiStage_eval]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hlt
  · rfl
  · rw [hT.1 i k (le_of_not_gt hlt), PhiWeight.eval_zero, smul_zero]

/-- At stage index `0`, $\psi_{j,0}(Z) = 0$ for `j ≥ 1` whenever `T.IsExplicit`. -/
theorem psiStage_eval_zero {s : ℕ} {T : ExpRKTableau s} (hT : T.IsExplicit)
    {j : ℕ} (hj : 1 ≤ j) (hs : 0 < s)
    {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (Z : 𝔸) :
    (T.psiStage j ⟨0, hs⟩).eval Z = 0 := by
  rw [psiStage_eval]
  simp [hT.2 hs, Nat.ne_of_gt hj]

/-- `HasNonnegScales` is preserved by `ExpRKTableau.psiStage` when `0 ≤ T.c i`. -/
theorem hasNonnegScales_psiStage {s : ℕ} {T : ExpRKTableau s} (hT : T.HasNonnegScales)
    (j : ℕ) {i : Fin s} (hci : 0 ≤ T.c i) :
    (T.psiStage j i).HasNonnegScales := by
  rw [psiStage_def]
  refine hasNonnegScales_sub_of ?_ (PhiWeight.hasNonnegScales_phi hci)
  induction List.finRange s with
  | nil => exact PhiWeight.hasNonnegScales_zero
  | cons k ks ih =>
    simp only [List.foldr_cons]
    refine PhiWeight.hasNonnegScales_add ?_ ih
    split_ifs
    · exact hasNonnegScales_smul_of (hT.1 i k)
    · exact PhiWeight.hasNonnegScales_zero

/-! #### Table 3.1 Stiff Order Conditions (1–16) and Weakened Counterparts -/

section Table1Conditions

/-- Table 3.1 Condition 1 (order 2): $\psi_2(Z) = 0$. -/
def Cond1.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
    (T.psi 2).eval Z = 0

/-- Table 3.1 Condition 2 (order 3): $\psi_3(Z) = 0$. -/
def Cond2.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
    (T.psi 3).eval Z = 0

/-- Table 3.1 Condition 3 (order 3): $\sum_i b_i(Z) J \psi_{2,i}(Z) = 0$. -/
def Cond3.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z J : 𝔸),
    ∑ i : Fin s, (T.b i).eval Z * J * (T.psiStage 2 i).eval Z = 0

/-- Table 3.1 Condition 4 (order 4): $\psi_4(Z) = 0$. -/
def Cond4.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
    (T.psi 4).eval Z = 0

/-- Table 3.1 Condition 5 (order 4): $\sum_i b_i(Z) J \psi_{3,i}(Z) = 0$. -/
def Cond5.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z J : 𝔸),
    ∑ i : Fin s, (T.b i).eval Z * J * (T.psiStage 3 i).eval Z = 0

/-- Table 3.1 Condition 6 (order 4):
$\sum_i b_i(Z) J \sum_{j < i} a_{ij}(Z) J \psi_{2,j}(Z) = 0$. -/
def Cond6.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z J : 𝔸),
    ∑ i : Fin s, (T.b i).eval Z * J *
      (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
        (T.a i j).eval Z * J * (T.psiStage 2 j).eval Z else 0) = 0

/-- Table 3.1 Condition 7 (order 4): $\sum_i b_i(Z) c_i K \psi_{2,i}(Z) = 0$. -/
def Cond7.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z K : 𝔸),
    ∑ i : Fin s, (T.c i) • ((T.b i).eval Z * K * (T.psiStage 2 i).eval Z) = 0

/-- Table 3.1 Condition 8 (order 5): $\psi_5(Z) = 0$. -/
def Cond8.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
    (T.psi 5).eval Z = 0

/-- Table 3.1 Condition 9 (order 5): $\sum_i b_i(Z) J \psi_{4,i}(Z) = 0$. -/
def Cond9.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z J : 𝔸),
    ∑ i : Fin s, (T.b i).eval Z * J * (T.psiStage 4 i).eval Z = 0

/-- Table 3.1 Condition 10 (order 5):
$\sum_i b_i(Z) J \sum_{j < i} a_{ij}(Z) J \psi_{3,j}(Z) = 0$. -/
def Cond10.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z J : 𝔸),
    ∑ i : Fin s, (T.b i).eval Z * J *
      (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
        (T.a i j).eval Z * J * (T.psiStage 3 j).eval Z else 0) = 0

/-- Table 3.1 Condition 11 (order 5):
$\sum_i b_i(Z) J \sum_{j < i} a_{ij}(Z) J \sum_{k < j} a_{jk}(Z) J \psi_{2,k}(Z) = 0$. -/
def Cond11.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z J : 𝔸),
    ∑ i : Fin s, (T.b i).eval Z * J *
      (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
        (T.a i j).eval Z * J *
          (∑ k : Fin s, if (k : ℕ) < (j : ℕ) then
            (T.a j k).eval Z * J * (T.psiStage 2 k).eval Z else 0)
      else 0) = 0

/-- Table 3.1 Condition 12 (order 5):
$\sum_i b_i(Z) J \sum_{j < i} a_{ij}(Z) c_j K \psi_{2,j}(Z) = 0$. -/
def Cond12.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z J K : 𝔸),
    ∑ i : Fin s, (T.b i).eval Z * J *
      (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
        (T.c j) • ((T.a i j).eval Z * K * (T.psiStage 2 j).eval Z) else 0) = 0

/-- Table 3.1 Condition 13 (order 5): $\sum_i b_i(Z) c_i K \psi_{3,i}(Z) = 0$. -/
def Cond13.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z K : 𝔸),
    ∑ i : Fin s, (T.c i) • ((T.b i).eval Z * K * (T.psiStage 3 i).eval Z) = 0

/-- Table 3.1 Condition 14 (order 5):
$\sum_i b_i(Z) c_i K \sum_{j < i} a_{ij}(Z) J \psi_{2,j}(Z) = 0$. -/
def Cond14.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z J K : 𝔸),
    ∑ i : Fin s, (T.c i) • ((T.b i).eval Z * K *
      (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
        (T.a i j).eval Z * J * (T.psiStage 2 j).eval Z else 0)) = 0

/-- Table 3.1 Condition 15 (order 5): $\sum_i b_i(Z) B(\psi_{2,i}(Z) v, \psi_{2,i}(Z) v) = 0$. -/
def Cond15.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Z : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E) (v : E),
    ∑ i : Fin s, (T.b i).eval Z
      (B ((T.psiStage 2 i).eval Z v) ((T.psiStage 2 i).eval Z v)) = 0

/-- Table 3.1 Condition 16 (order 5): $\sum_i b_i(Z) c_i^2 L \psi_{2,i}(Z) = 0$. -/
def Cond16.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z L : 𝔸),
    ∑ i : Fin s, (T.c i ^ 2) • ((T.b i).eval Z * L * (T.psiStage 2 i).eval Z) = 0

/-- Weakened scalar quadrature condition $\psi_m(0) = 0$. -/
def WeakCond {s : ℕ} (T : ExpRKTableau s) (m : ℕ) : Prop :=
  (T.psi m).scalarZero = 0

/-- Definitional unfolding of `ExpRKTableau.WeakCond`. -/
theorem weakCond_def {s : ℕ} (T : ExpRKTableau s) (m : ℕ) :
    T.WeakCond m = ((T.psi m).scalarZero = 0) := by
  unfold WeakCond
  rfl

/-- Characterization of `ExpRKTableau.WeakCond`. -/
@[simp]
theorem weakCond_iff {s : ℕ} {T : ExpRKTableau s} {m : ℕ} :
    T.WeakCond m ↔ (T.psi m).scalarZero = 0 := Iff.rfl

/-- Weakened Table 3.1 Condition 5 (`b_i(0)` in place of `b_i(Z)`). -/
def WeakCond5.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
    ∑ i : Fin s, (T.b i).scalarZero • (T.psiStage 3 i).eval Z = 0

/-- Weakened Table 3.1 Condition 6 (`b_i(0)` in place of `b_i(Z)`). -/
def WeakCond6.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z J : 𝔸),
    ∑ i : Fin s, (T.b i).scalarZero •
      (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
        (T.a i j).eval Z * J * (T.psiStage 2 j).eval Z else 0) = 0

/-- Weakened Table 3.1 Condition 7 (`b_i(0)` in place of `b_i(Z)`). -/
def WeakCond7.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
    ∑ i : Fin s, (T.c i * (T.b i).scalarZero) • (T.psiStage 2 i).eval Z = 0

/-- Weakened Table 3.1 Condition 9 (`b_i(0)` in place of `b_i(Z)`). -/
def WeakCond9.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
    ∑ i : Fin s, (T.b i).scalarZero • (T.psiStage 4 i).eval Z = 0

/-- Weakened Table 3.1 Condition 10 (`b_i(0)` in place of `b_i(Z)`). -/
def WeakCond10.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z J : 𝔸),
    ∑ i : Fin s, (T.b i).scalarZero •
      (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
        (T.a i j).eval Z * J * (T.psiStage 3 j).eval Z else 0) = 0

/-- Weakened Table 3.1 Condition 11 (`b_i(0)` in place of `b_i(Z)`). -/
def WeakCond11.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z J : 𝔸),
    ∑ i : Fin s, (T.b i).scalarZero •
      (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
        (T.a i j).eval Z * J *
          (∑ k : Fin s, if (k : ℕ) < (j : ℕ) then
            (T.a j k).eval Z * J * (T.psiStage 2 k).eval Z else 0)
      else 0) = 0

/-- Weakened Table 3.1 Condition 12 (`b_i(0)` in place of `b_i(Z)`). -/
def WeakCond12.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z K : 𝔸),
    ∑ i : Fin s, (T.b i).scalarZero •
      (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
        (T.c j) • ((T.a i j).eval Z * K * (T.psiStage 2 j).eval Z) else 0) = 0

/-- Weakened Table 3.1 Condition 13 (`b_i(0)` in place of `b_i(Z)`). -/
def WeakCond13.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
    ∑ i : Fin s, (T.c i * (T.b i).scalarZero) • (T.psiStage 3 i).eval Z = 0

/-- Weakened Table 3.1 Condition 14 (`b_i(0)` in place of `b_i(Z)`). -/
def WeakCond14.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z J : 𝔸),
    ∑ i : Fin s, (T.c i * (T.b i).scalarZero) •
      (∑ j : Fin s, if (j : ℕ) < (i : ℕ) then
        (T.a i j).eval Z * J * (T.psiStage 2 j).eval Z else 0) = 0

/-- Weakened Table 3.1 Condition 15 (`b_i(0)` in place of `b_i(Z)`). -/
def WeakCond15.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Z : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E) (v : E),
    ∑ i : Fin s, (T.b i).scalarZero •
      B ((T.psiStage 2 i).eval Z v) ((T.psiStage 2 i).eval Z v) = 0

/-- Weakened Table 3.1 Condition 16 (`b_i(0)` in place of `b_i(Z)`). -/
def WeakCond16.{u} {s : ℕ} (T : ExpRKTableau s) : Prop :=
  ∀ {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
    ∑ i : Fin s, (T.c i ^ 2 * (T.b i).scalarZero) • (T.psiStage 2 i).eval Z = 0

/-- Exact hypothesis of Theorem 3.1 (`th3.1`) for order $p \in \{2, 3, 4, 5\}$: all Table 3.1
conditions up to order `p` hold in the strong form except $\psi_p(0) = 0$ in the weakened form. -/
def SatisfiesThm31OrderConditions.{u} {s : ℕ} (T : ExpRKTableau s) (p : ℕ) : Prop :=
  2 ≤ p ∧ p ≤ 5 ∧
    (p = 2 → T.WeakCond 2) ∧
    (p = 3 → Cond1.{u} T ∧ Cond3.{u} T ∧ T.WeakCond 3) ∧
    (p = 4 → Cond1.{u} T ∧ Cond2.{u} T ∧ Cond3.{u} T ∧
      Cond5.{u} T ∧ Cond6.{u} T ∧ Cond7.{u} T ∧ T.WeakCond 4) ∧
    (p = 5 → Cond1.{u} T ∧ Cond2.{u} T ∧ Cond3.{u} T ∧ Cond4.{u} T ∧
      Cond5.{u} T ∧ Cond6.{u} T ∧ Cond7.{u} T ∧
      Cond9.{u} T ∧ Cond10.{u} T ∧ Cond11.{u} T ∧ Cond12.{u} T ∧
      Cond13.{u} T ∧ Cond14.{u} T ∧ Cond15.{u} T ∧ Cond16.{u} T ∧ T.WeakCond 5)

end Table1Conditions

end ExpRKTableau

end Papers.arxiv_2009_12714
