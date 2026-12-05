module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juancho A. Collera, "Numerical Continuation
   and Bifurcation Analysis in a Harvested Predator-Prey Model with Time Delay using
   DDE-Biftool", arXiv:2009.12666v2, https://arxiv.org/abs/2009.12666, DOI:
   https://doi.org/10.1007/978-981-32-9832-3_12. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Harvested Predator-Prey Model with Time Delay: Equilibria and Linearization

This module formalizes the delayed harvested predator-prey system, its algebraic equilibrium
equations, its Jacobian linearization matrices $\mathbf{A}$ and $\mathbf{B}$, and its
characteristic quasipolynomial from Section 2.1 and the first part of Section 2.2 of
Juancho A. Collera, *Numerical Continuation and Bifurcation Analysis in a Harvested Predator-Prey
Model with Time Delay using DDE-Biftool* (`arXiv:2009.12666v2`).

## Main declarations

- `HarvestedPredatorPrey`: positive parameter tuple $(r, a, b, c, d, h, k) \in \mathbb{R}_{>0}^7$.
- `rhsF`, `rhsG`, `IsDDESolution`: right-hand side components $f(x, y, \bar{x}, \bar{y})$ and
  $g(x, y, \bar{x}, \bar{y})$ with delayed state variables $\bar{x}(t) = x(t - \tau)$ and
  $\bar{y}(t) = y(t - \tau)$, and the delay differential equation predicate.
- `IsEquilibrium`, `IsPositiveEquilibrium`: equilibrium predicates and algebraic reformulations
  (`isDDESolution_const_iff`, `equilibrium_ne_zero`, `positiveEquilibrium_necessary`,
  `exists_necessary_without_positiveEquilibrium`, `positiveEquilibrium_iff_cubic`).
- `matA`, `matB`: $2 \times 2$ Jacobian matrices at $(x^*, y^*)$, verified equal to all eight
  partial derivatives of `rhsF` and `rhsG` (`hasDerivAt_rhsF_x`, `hasDerivAt_rhsF_y`,
  `hasDerivAt_rhsF_xBar`, `hasDerivAt_rhsF_yBar`, `hasDerivAt_rhsG_x`, `hasDerivAt_rhsG_y`,
  `hasDerivAt_rhsG_xBar`, `hasDerivAt_rhsG_yBar`).
- `charDet`, `charPoly`, `charDet_eq_charPoly`: equivalence between
  $\det(\lambda \mathbf{I} - \mathbf{A} - \mathbf{B} e^{-\lambda \tau})$ and
  $(\lambda^2 + a_1 \lambda + a_2) + (a_3 \lambda + a_4) e^{-\lambda \tau}$.

## Source correspondence

- `Collera_SEAMS_2018_revised_19_Jan_2019.tex`: Section 2.1 (Eqs. (1)–(2)) and Section 2.2
  (Eqs. (5)–(10)).
-/

@[expose] public section

namespace Papers.arxiv_2009_12666

/-- Positive biological and harvesting parameters $(r, a, b, c, d, h, k)$ of the delayed
harvested predator-prey system. -/
@[ext]
structure HarvestedPredatorPrey where
  /-- Intrinsic growth rate $r > 0$ of the prey population. -/
  r : ℝ
  /-- Intraspecific competition coefficient $a = r/K > 0$ of the prey population. -/
  a : ℝ
  /-- Predation consumption rate $b > 0$. -/
  b : ℝ
  /-- Predator conversion efficiency $c > 0$. -/
  c : ℝ
  /-- Predator natural mortality rate $d > 0$. -/
  d : ℝ
  /-- Constant prey harvesting rate $h > 0$. -/
  h : ℝ
  /-- Constant predator harvesting rate $k > 0$. -/
  k : ℝ
  /-- Positivity of prey intrinsic growth rate $r$. -/
  hr : 0 < r
  /-- Positivity of prey competition rate $a$. -/
  ha : 0 < a
  /-- Positivity of predation rate $b$. -/
  hb : 0 < b
  /-- Positivity of predator conversion rate $c$. -/
  hc : 0 < c
  /-- Positivity of predator mortality rate $d$. -/
  hd : 0 < d
  /-- Positivity of prey harvesting rate $h$. -/
  hh : 0 < h
  /-- Positivity of predator harvesting rate $k$. -/
  hk : 0 < k

namespace HarvestedPredatorPrey

variable (sys : HarvestedPredatorPrey)

/-- First component $f(x, y, \bar{x}, \bar{y}) = r x - a x \bar{x} - b x y - h$ of the vector
field for the delayed harvested predator-prey system. -/
def rhsF (x y xBar _yBar : ℝ) : ℝ :=
  sys.r * x - sys.a * x * xBar - sys.b * x * y - sys.h

/-- Second component $g(x, y, \bar{x}, \bar{y}) = c x y - d y - k$ of the vector field for
the delayed harvested predator-prey system. -/
def rhsG (x y _xBar _yBar : ℝ) : ℝ :=
  sys.c * x * y - sys.d * y - sys.k

lemma rhsF_def (x y xBar yBar : ℝ) :
    sys.rhsF x y xBar yBar = sys.r * x - sys.a * x * xBar - sys.b * x * y - sys.h := rfl

lemma rhsG_def (x y xBar yBar : ℝ) :
    sys.rhsG x y xBar yBar = sys.c * x * y - sys.d * y - sys.k := rfl

/-- Predicate that differentiable functions $x, y : \mathbb{R} \to \mathbb{R}$ solve the delay
differential system $\dot{x}(t) = f(x(t), y(t), x(t - \tau), y(t - \tau))$,
$\dot{y}(t) = g(x(t), y(t), x(t - \tau), y(t - \tau))$ for all $t \in \mathbb{R}$. -/
def IsDDESolution (τ : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt x (sys.rhsF (x t) (y t) (x (t - τ)) (y (t - τ))) t ∧
      HasDerivAt y (sys.rhsG (x t) (y t) (x (t - τ)) (y (t - τ))) t

lemma isDDESolution_iff (τ : ℝ) (x y : ℝ → ℝ) :
    sys.IsDDESolution τ x y ↔
      ∀ t : ℝ,
        HasDerivAt x (sys.rhsF (x t) (y t) (x (t - τ)) (y (t - τ))) t ∧
          HasDerivAt y (sys.rhsG (x t) (y t) (x (t - τ)) (y (t - τ))) t :=
  Iff.rfl

/-- Predicate that $(x, y) \in \mathbb{R}^2$ is an equilibrium solution of the harvested
predator-prey system, satisfying $r x - a x^2 - b x y - h = 0$ and $c x y - d y - k = 0$. -/
def IsEquilibrium (x y : ℝ) : Prop :=
  sys.r * x - sys.a * x ^ 2 - sys.b * x * y - sys.h = 0 ∧
    sys.c * x * y - sys.d * y - sys.k = 0

lemma isEquilibrium_iff (x y : ℝ) :
    sys.IsEquilibrium x y ↔
      sys.r * x - sys.a * x ^ 2 - sys.b * x * y - sys.h = 0 ∧
        sys.c * x * y - sys.d * y - sys.k = 0 := Iff.rfl

lemma isEquilibrium_iff_rhs (x y : ℝ) :
    sys.IsEquilibrium x y ↔ sys.rhsF x y x y = 0 ∧ sys.rhsG x y x y = 0 := by
  simp only [isEquilibrium_iff, rhsF, rhsG, sq]
  ring_nf

/-- A constant trajectory $t \mapsto (x, y)$ solves the delayed system for delay $\tau$ if and
only if $(x, y)$ satisfies the equilibrium equations. -/
theorem isDDESolution_const_iff (τ x y : ℝ) :
    sys.IsDDESolution τ (fun _ ↦ x) (fun _ ↦ y) ↔ sys.IsEquilibrium x y := by
  rw [sys.isDDESolution_iff, sys.isEquilibrium_iff_rhs]
  constructor
  · intro h
    obtain ⟨hx, hy⟩ := h 0
    exact ⟨hx.unique (hasDerivAt_const 0 x), hy.unique (hasDerivAt_const 0 y)⟩
  · rintro ⟨hf, hg⟩ t
    rw [hf, hg]
    exact ⟨hasDerivAt_const t x, hasDerivAt_const t y⟩

/-- Predicate that $(x, y)$ is a strictly positive (coexistence) equilibrium, with $x > 0$
and $y > 0$. -/
def IsPositiveEquilibrium (x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ sys.IsEquilibrium x y

lemma isPositiveEquilibrium_iff (x y : ℝ) :
    sys.IsPositiveEquilibrium x y ↔ 0 < x ∧ 0 < y ∧ sys.IsEquilibrium x y := Iff.rfl

/-- Because $h > 0$ and $k > 0$, neither coordinate of an equilibrium $(x, y)$ can vanish. -/
theorem equilibrium_ne_zero {x y : ℝ} (heq : sys.IsEquilibrium x y) :
    x ≠ 0 ∧ y ≠ 0 := by
  rcases heq with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · intro hx
    subst hx
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      zero_sub] at h1
    linarith [sys.hh]
  · intro hy
    subst hy
    simp only [mul_zero, sub_zero, zero_sub] at h2
    linarith [sys.hk]

/-- First nullcline relation $y = (r x - a x^2 - h) / (b x)$ at any equilibrium $(x, y)$. -/
theorem equilibrium_y_eq_prey {x y : ℝ} (heq : sys.IsEquilibrium x y) :
    y = (sys.r * x - sys.a * x ^ 2 - sys.h) / (sys.b * x) := by
  have hx : x ≠ 0 := (sys.equilibrium_ne_zero heq).1
  have hbx : sys.b * x ≠ 0 := mul_ne_zero (ne_of_gt sys.hb) hx
  rw [eq_div_iff hbx]
  linarith [heq.1]

/-- At any equilibrium $(x, y)$, $c x - d \neq 0$ and $y = k / (c x - d)$. -/
theorem equilibrium_y_eq_predator {x y : ℝ} (heq : sys.IsEquilibrium x y) :
    sys.c * x - sys.d ≠ 0 ∧ y = sys.k / (sys.c * x - sys.d) := by
  have hmul : (sys.c * x - sys.d) * y = sys.k := by linarith [heq.2]
  have hcxd : sys.c * x - sys.d ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    linarith [sys.hk]
  refine ⟨hcxd, ?_⟩
  rw [eq_div_iff hcxd]
  linarith

/-- Necessary conditions $r^2 - 4 a h > 0$ and $c x - d > 0$ for the existence of a positive
equilibrium $(x, y)$. -/
theorem positiveEquilibrium_necessary {x y : ℝ} (hpos : sys.IsPositiveEquilibrium x y) :
    0 < sys.r ^ 2 - 4 * sys.a * sys.h ∧ 0 < sys.c * x - sys.d := by
  rcases hpos with ⟨hx, hy, heq⟩
  have hcxd_eq : (sys.c * x - sys.d) * y = sys.k := by linarith [heq.2]
  have hcxd : 0 < sys.c * x - sys.d := by
    by_contra hle
    push Not at hle
    have hnonpos : (sys.c * x - sys.d) * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hy)
    linarith [sys.hk]
  have hquad : sys.r * x - sys.a * x ^ 2 - sys.h > 0 := by
    have hbxy : 0 < sys.b * x * y := mul_pos (mul_pos sys.hb hx) hy
    linarith [heq.1]
  have hdisc : 0 < sys.r ^ 2 - 4 * sys.a * sys.h := by
    have ha : 0 < sys.a := sys.ha
    have hsq : 0 ≤ (2 * sys.a * x - sys.r) ^ 2 := sq_nonneg _
    nlinarith
  exact ⟨hdisc, hcxd⟩

/-- Algebraic characterization of positive equilibria: $(x, y)$ is a positive equilibrium if and
only if $x > 0$, $c x - d > 0$, $y = k / (c x - d)$, and
$(r x - a x^2 - h)(c x - d) = b k x$. -/
theorem positiveEquilibrium_iff_cubic (x y : ℝ) :
    sys.IsPositiveEquilibrium x y ↔
      0 < x ∧ 0 < sys.c * x - sys.d ∧ y = sys.k / (sys.c * x - sys.d) ∧
        (sys.r * x - sys.a * x ^ 2 - sys.h) * (sys.c * x - sys.d) = sys.b * sys.k * x := by
  constructor
  · intro hpos
    rcases hpos with ⟨hx, hy, heq⟩
    have hcxd : 0 < sys.c * x - sys.d := (sys.positiveEquilibrium_necessary ⟨hx, hy, heq⟩).2
    have hy_eq : y = sys.k / (sys.c * x - sys.d) := (sys.equilibrium_y_eq_predator heq).2
    have h1 : sys.r * x - sys.a * x ^ 2 - sys.h = sys.b * x * y := by linarith [heq.1]
    have hne : sys.c * x - sys.d ≠ 0 := ne_of_gt hcxd
    refine ⟨hx, hcxd, hy_eq, ?_⟩
    rw [h1, hy_eq]
    calc
      sys.b * x * (sys.k / (sys.c * x - sys.d)) * (sys.c * x - sys.d)
          = sys.b * x * (sys.k / (sys.c * x - sys.d) * (sys.c * x - sys.d)) := by ring
      _ = sys.b * x * sys.k := by rw [div_mul_cancel₀ _ hne]
      _ = sys.b * sys.k * x := by ring
  · rintro ⟨hx, hcxd, hy_eq, hcubic⟩
    have hy : 0 < y := by
      rw [hy_eq]
      exact div_pos sys.hk hcxd
    have hne : sys.c * x - sys.d ≠ 0 := ne_of_gt hcxd
    refine ⟨hx, hy, ?_, ?_⟩
    · have hmul : (sys.r * x - sys.a * x ^ 2 - sys.b * x * y - sys.h) *
          (sys.c * x - sys.d) = 0 := by
        rw [hy_eq]
        have hdiv : sys.b * x * (sys.k / (sys.c * x - sys.d)) * (sys.c * x - sys.d) =
            sys.b * x * sys.k := by
          calc
            sys.b * x * (sys.k / (sys.c * x - sys.d)) * (sys.c * x - sys.d)
                = sys.b * x * (sys.k / (sys.c * x - sys.d) * (sys.c * x - sys.d)) := by ring
            _ = sys.b * x * sys.k := by rw [div_mul_cancel₀ _ hne]
        linarith
      exact (mul_eq_zero.mp hmul).resolve_right hne
    · rw [hy_eq]
      have hsub : sys.c * x * (sys.k / (sys.c * x - sys.d)) -
          sys.d * (sys.k / (sys.c * x - sys.d)) =
          (sys.c * x - sys.d) * (sys.k / (sys.c * x - sys.d)) := by ring
      rw [hsub, mul_div_cancel₀ _ hne, sub_self]

/-- Instantaneous Jacobian matrix $\mathbf{A}$ of the linearized system at $(x^*, y^*)$. -/
def matA (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![sys.r - sys.a * x - sys.b * y, -sys.b * x;
     sys.c * y, sys.c * x - sys.d]

/-- Delayed Jacobian matrix $\mathbf{B}$ of the linearized system at $(x^*, y^*)$. -/
def matB (x _y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-sys.a * x, 0;
     0, 0]

/-- Partial derivative $\partial f / \partial x$ at $(x^*, y^*, x^*, y^*)$ equals
$\mathbf{A}_{0,0}$. -/
theorem hasDerivAt_rhsF_x (x y : ℝ) :
    HasDerivAt (fun u ↦ sys.rhsF u y x y) (sys.matA x y 0 0) x := by
  have h1 : HasDerivAt (fun u ↦ sys.r * u) sys.r x := by
    simpa using (hasDerivAt_id x).const_mul sys.r
  have h2 : HasDerivAt (fun u ↦ sys.a * u * x) (sys.a * x) x := by
    have := ((hasDerivAt_id x).const_mul sys.a).mul_const x
    simpa [mul_assoc] using this
  have h3 : HasDerivAt (fun u ↦ sys.b * u * y) (sys.b * y) x := by
    have := ((hasDerivAt_id x).const_mul sys.b).mul_const y
    simpa [mul_assoc] using this
  have h4 : HasDerivAt (fun _ : ℝ ↦ sys.h) 0 x := hasDerivAt_const x sys.h
  have htot := ((h1.sub h2).sub h3).sub h4
  have hfn : (fun u ↦ sys.rhsF u y x y) =
      (((fun u ↦ sys.r * u) - fun u ↦ sys.a * u * x) - fun u ↦ sys.b * u * y) -
        fun _ : ℝ ↦ sys.h := by
    ext u
    simp [rhsF]
  rw [hfn]
  convert htot using 1
  simp only [matA, Matrix.of_apply, Matrix.cons_val_zero]
  ring

/-- Partial derivative $\partial f / \partial y$ at $(x^*, y^*, x^*, y^*)$ equals
$\mathbf{A}_{0,1}$. -/
theorem hasDerivAt_rhsF_y (x y : ℝ) :
    HasDerivAt (fun v ↦ sys.rhsF x v x y) (sys.matA x y 0 1) y := by
  have h1 : HasDerivAt (fun _ : ℝ ↦ sys.r * x - sys.a * x * x) 0 y := hasDerivAt_const y _
  have h2 : HasDerivAt (fun v ↦ sys.b * x * v) (sys.b * x) y := by
    simpa using (hasDerivAt_id y).const_mul (sys.b * x)
  have h3 : HasDerivAt (fun _ : ℝ ↦ sys.h) 0 y := hasDerivAt_const y sys.h
  have htot := (h1.sub h2).sub h3
  have hfn : (fun v ↦ sys.rhsF x v x y) =
      ((fun _ : ℝ ↦ sys.r * x - sys.a * x * x) - fun v ↦ sys.b * x * v) -
        fun _ : ℝ ↦ sys.h := by
    ext v
    simp [rhsF]
  rw [hfn]
  convert htot using 1
  simp only [matA, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Partial derivative $\partial f / \partial \bar{x}$ at $(x^*, y^*, x^*, y^*)$ equals
$\mathbf{B}_{0,0}$. -/
theorem hasDerivAt_rhsF_xBar (x y : ℝ) :
    HasDerivAt (fun uBar ↦ sys.rhsF x y uBar y) (sys.matB x y 0 0) x := by
  have h1 : HasDerivAt (fun _ : ℝ ↦ sys.r * x) 0 x := hasDerivAt_const x _
  have h2 : HasDerivAt (fun uBar ↦ sys.a * x * uBar) (sys.a * x) x := by
    simpa using (hasDerivAt_id x).const_mul (sys.a * x)
  have h3 : HasDerivAt (fun _ : ℝ ↦ sys.b * x * y + sys.h) 0 x := hasDerivAt_const x _
  have htot := (h1.sub h2).sub h3
  convert htot using 1
  · ext uBar
    simp only [rhsF, Pi.sub_apply]
    ring
  · simp [matB]

/-- Partial derivative $\partial g / \partial x$ at $(x^*, y^*, x^*, y^*)$ equals
$\mathbf{A}_{1,0}$. -/
theorem hasDerivAt_rhsG_x (x y : ℝ) :
    HasDerivAt (fun u ↦ sys.rhsG u y x y) (sys.matA x y 1 0) x := by
  have h1 : HasDerivAt (fun u ↦ sys.c * u * y) (sys.c * y) x := by
    have := ((hasDerivAt_id x).const_mul sys.c).mul_const y
    simpa [mul_assoc] using this
  have h2 : HasDerivAt (fun _ : ℝ ↦ sys.d * y + sys.k) 0 x := hasDerivAt_const x _
  have htot := h1.sub h2
  convert htot using 1
  · ext u
    simp only [rhsG, Pi.sub_apply]
    ring
  · simp [matA]

/-- Partial derivative $\partial g / \partial y$ at $(x^*, y^*, x^*, y^*)$ equals
$\mathbf{A}_{1,1}$. -/
theorem hasDerivAt_rhsG_y (x y : ℝ) :
    HasDerivAt (fun v ↦ sys.rhsG x v x y) (sys.matA x y 1 1) y := by
  have h1 : HasDerivAt (fun v ↦ sys.c * x * v) (sys.c * x) y := by
    simpa using (hasDerivAt_id y).const_mul (sys.c * x)
  have h2 : HasDerivAt (fun v ↦ sys.d * v) sys.d y := by
    simpa using (hasDerivAt_id y).const_mul sys.d
  have h3 : HasDerivAt (fun _ : ℝ ↦ sys.k) 0 y := hasDerivAt_const y sys.k
  have htot := (h1.sub h2).sub h3
  have hfn : (fun v ↦ sys.rhsG x v x y) =
      ((fun v ↦ sys.c * x * v) - fun v ↦ sys.d * v) - fun _ : ℝ ↦ sys.k := by
    ext v
    simp [rhsG]
  rw [hfn]
  convert htot using 1
  simp only [matA, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Partial derivative $\partial f / \partial \bar{y}$ at $(x^*, y^*, x^*, y^*)$ equals
$\mathbf{B}_{0,1} = 0$. -/
theorem hasDerivAt_rhsF_yBar (x y : ℝ) :
    HasDerivAt (fun vBar ↦ sys.rhsF x y x vBar) (sys.matB x y 0 1) y := by
  have hconst : (fun _ : ℝ ↦ sys.rhsF x y x y) = fun vBar ↦ sys.rhsF x y x vBar := rfl
  rw [← hconst]
  convert hasDerivAt_const y (sys.rhsF x y x y) using 1
  simp [matB]

/-- Partial derivative $\partial g / \partial \bar{x}$ at $(x^*, y^*, x^*, y^*)$ equals
$\mathbf{B}_{1,0} = 0$. -/
theorem hasDerivAt_rhsG_xBar (x y : ℝ) :
    HasDerivAt (fun uBar ↦ sys.rhsG x y uBar y) (sys.matB x y 1 0) x := by
  have hconst : (fun _ : ℝ ↦ sys.rhsG x y x y) = fun uBar ↦ sys.rhsG x y uBar y := rfl
  rw [← hconst]
  convert hasDerivAt_const x (sys.rhsG x y x y) using 1
  simp [matB]

/-- Partial derivative $\partial g / \partial \bar{y}$ at $(x^*, y^*, x^*, y^*)$ equals
$\mathbf{B}_{1,1} = 0$. -/
theorem hasDerivAt_rhsG_yBar (x y : ℝ) :
    HasDerivAt (fun vBar ↦ sys.rhsG x y x vBar) (sys.matB x y 1 1) y := by
  have hconst : (fun _ : ℝ ↦ sys.rhsG x y x y) = fun vBar ↦ sys.rhsG x y x vBar := rfl
  rw [← hconst]
  convert hasDerivAt_const y (sys.rhsG x y x y) using 1
  simp [matB]

/-- Characteristic coefficient $a_1 = -(r - a x^* - b y^*) - (c x^* - d)$. -/
def coeffA1 (x y : ℝ) : ℝ :=
  -(sys.r - sys.a * x - sys.b * y) - (sys.c * x - sys.d)

/-- Characteristic coefficient $a_2 = (r - a x^* - b y^*)(c x^* - d) + b c x^* y^*$. -/
def coeffA2 (x y : ℝ) : ℝ :=
  (sys.r - sys.a * x - sys.b * y) * (sys.c * x - sys.d) + sys.b * sys.c * x * y

/-- Characteristic coefficient $a_3 = a x^*$. -/
def coeffA3 (x _y : ℝ) : ℝ :=
  sys.a * x

/-- Characteristic coefficient $a_4 = -a x^* (c x^* - d)$. -/
def coeffA4 (x _y : ℝ) : ℝ :=
  -sys.a * x * (sys.c * x - sys.d)

lemma coeffA1_def (x y : ℝ) :
    sys.coeffA1 x y = -(sys.r - sys.a * x - sys.b * y) - (sys.c * x - sys.d) := rfl

lemma coeffA2_def (x y : ℝ) :
    sys.coeffA2 x y =
      (sys.r - sys.a * x - sys.b * y) * (sys.c * x - sys.d) + sys.b * sys.c * x * y := rfl

lemma coeffA3_def (x y : ℝ) : sys.coeffA3 x y = sys.a * x := rfl

lemma coeffA4_def (x y : ℝ) : sys.coeffA4 x y = -sys.a * x * (sys.c * x - sys.d) := rfl

/-- Complex characteristic matrix
$\lambda \mathbf{I} - \mathbf{A} - \mathbf{B} e^{-\lambda \tau}$. -/
noncomputable def charMatrix (x y τ : ℝ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (sys.matA x y).map Complex.ofReal -
    Complex.exp (-lam * (τ : ℂ)) • (sys.matB x y).map Complex.ofReal

/-- Characteristic determinant
$\det(\lambda \mathbf{I} - \mathbf{A} - \mathbf{B} e^{-\lambda \tau})$. -/
noncomputable def charDet (x y τ : ℝ) (lam : ℂ) : ℂ :=
  (sys.charMatrix x y τ lam).det

/-- Expanded characteristic quasipolynomial
$(\lambda^2 + a_1 \lambda + a_2) + (a_3 \lambda + a_4) e^{-\lambda \tau}$. -/
noncomputable def charPoly (x y τ : ℝ) (lam : ℂ) : ℂ :=
  (lam ^ 2 + (sys.coeffA1 x y : ℂ) * lam + (sys.coeffA2 x y : ℂ)) +
    ((sys.coeffA3 x y : ℂ) * lam + (sys.coeffA4 x y : ℂ)) * Complex.exp (-lam * (τ : ℂ))

lemma charPoly_def (x y τ : ℝ) (lam : ℂ) :
    sys.charPoly x y τ lam =
      (lam ^ 2 + (sys.coeffA1 x y : ℂ) * lam + (sys.coeffA2 x y : ℂ)) +
        ((sys.coeffA3 x y : ℂ) * lam + (sys.coeffA4 x y : ℂ)) * Complex.exp (-lam * (τ : ℂ)) :=
  rfl

/-- Expansion of the characteristic determinant into the quasipolynomial
$(\lambda^2 + a_1 \lambda + a_2) + (a_3 \lambda + a_4) e^{-\lambda \tau}$. -/
theorem charDet_eq_charPoly (x y τ : ℝ) (lam : ℂ) :
    sys.charDet x y τ lam = sys.charPoly x y τ lam := by
  simp only [charDet, charMatrix, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.map_apply, matA, matB, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_eq_mul, charPoly, coeffA1, coeffA2, coeffA3, coeffA4]
  push_cast
  ring

end HarvestedPredatorPrey

/-- The necessary conditions $r^2 - 4 a h > 0$ and $c x - d > 0$ of
`HarvestedPredatorPrey.positiveEquilibrium_necessary` are not by themselves sufficient for the
existence of a positive equilibrium: there exists a parameter tuple with $r^2 - 4 a h > 0$ and a
point $x > 0$ with $c x - d > 0$ that admits no positive equilibrium. -/
theorem HarvestedPredatorPrey.exists_necessary_without_positiveEquilibrium :
    ∃ sys : HarvestedPredatorPrey,
      0 < sys.r ^ 2 - 4 * sys.a * sys.h ∧
      (∃ x : ℝ, 0 < x ∧ 0 < sys.c * x - sys.d) ∧
      ∀ x y : ℝ, ¬ sys.IsPositiveEquilibrium x y := by
  let sys : HarvestedPredatorPrey :=
    { r := 3, a := 1, b := 1, c := 1, d := 10, h := 1, k := 1
      hr := by norm_num, ha := by norm_num, hb := by norm_num, hc := by norm_num
      hd := by norm_num, hh := by norm_num, hk := by norm_num }
  refine ⟨sys, by norm_num [sys], ⟨11, by norm_num, by norm_num [sys]⟩, ?_⟩
  intro x y hpos
  rcases (sys.positiveEquilibrium_iff_cubic x y).mp hpos with ⟨hx, hcxd, -, hcubic⟩
  simp only [sys] at hcxd hcubic
  have hquad : 3 * x - 1 * x ^ 2 - 1 < 0 := by nlinarith
  nlinarith

end Papers.arxiv_2009_12666
