module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Fazio, Salvatore Iacono, "A
   Non-Iterative Transformation Method for a Class of Free Boundary Value Problems Governed by
   ODEs", arXiv:2003.05485 (v1), https://arxiv.org/abs/2003.05485. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Analysis.ODE.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The Non-Iterative Transformation Method for Autonomous Second-Order Free BVPs

This module formalizes Section 2 of Riccardo Fazio and Salvatore Iacono, *"A Non-Iterative
Transformation Method for a Class of Free Boundary Value Problems Governed by ODEs"*
(`arXiv:2003.05485v1`), under standard Lean axioms.

We formalize the class of second-order autonomous free boundary value problems on an unknown
positive interval `(0, s)`:
$$\frac{\mathrm{d}^2 u}{\mathrm{d}x^2} = \Omega\!\left(u, \frac{\mathrm{d}u}{\mathrm{d}x}\right),
\quad A_1 u(0) + A_2 \frac{\mathrm{d}u}{\mathrm{d}x}(0) = A_3,
\quad u(s) = B, \quad \frac{\mathrm{d}u}{\mathrm{d}x}(s) = C,$$
its invariance under the one-parameter translation group $x^* = x + \mu$, $s^* = s + \mu$,
$u^*(x^*) = u(x)$, the exact equivalence between solving the free boundary value problem and
integrating the auxiliary backward initial value problem from an arbitrary terminal abscissa $s^*$
down to an event-location point $x_0^*$, the closed-interval phase-space integral-curve bridge to
autonomous forward ODE theory, and the uniqueness and $s^*$-independence of the reconstructed free
boundary and solution profile when $\Omega$ is locally Lipschitz.

## Main declarations

* **Boundary functional, translation group action, and interval-derivative shift APIs**:
  `leftBoundaryEval`, `translateCoord`, `translateCoordEquiv`, `translateProfile`,
  `translateProfileEquiv`, `hasDerivAt_translateProfile_iff`, `deriv_translateProfile`,
  `differentiableOn_Icc_translateProfile_iff`, `derivWithin_Icc_translateProfile`,
  `derivWithin_Icc_eq_deriv_of_mem_Ioo`, `derivWithin_Icc_eq_deriv_of_differentiableAt`,
  `derivWithin_Icc_subset`.
* **Autonomous right-boundary ODE solutions and translation invariance**:
  `IsRightFreeBoundaryODESol`, `IsRightFreeBoundaryODESol.restrict_Icc`,
  `IsRightFreeBoundaryODESol.mono_left`, `isRightFreeBoundaryODESol_of_hasDerivWithinAt`,
  `isRightFreeBoundaryODESol_of_hasDerivAt`, `IsRightFreeBoundaryODESol.translate`,
  `isRightFreeBoundaryODESol_translateProfile_iff`.
* **Second-order free BVP, auxiliary backward IVP, and non-iterative TM equivalence**:
  `IsSecondOrderFreeBVPSol`, `isSecondOrderFreeBVPSol_iff_rightODESol`,
  `isSecondOrderFreeBVPSol_of_hasDerivAt_Icc`, `isSecondOrderFreeBVPSol_of_hasDerivAt`,
  `IsAuxBackwardIVPSol`, `IsAuxBackwardIVPSol.mono_left`, `ntmSimilarityParam`, `ntmFreeBoundary`,
  `ntmReconstructProfile`, `ntmFreeBoundary_pos_iff`, `isSecondOrderFreeBVPSol_ntmReconstruct`,
  `ntmReconstruct_spec`, `isAuxBackwardIVPSol_of_isSecondOrderFreeBVPSol`,
  `exists_isSecondOrderFreeBVPSol_iff_exists_auxBackwardIVPSol`.
* **Phase-space integral curves, backward Cauchy–Lipschitz uniqueness, and $s^*$-independence**:
  `secondOrderPhaseField`, `backwardPhaseField`, `locallyLipschitz_secondOrderPhaseField`,
  `locallyLipschitz_backwardPhaseField`, `isIntegralCurveOn_phase_of_isRightFreeBoundaryODESol`,
  `isLocalForwardODESol_backward_of_isRightFreeBoundaryODESol`,
  `isRightFreeBoundaryODESol_of_isLocalForwardODESol_backward`,
  `derivWithin_of_isLocalForwardODESol_backward`, `auxBackwardIVPSol_shift_eq`,
  `ntmReconstruct_independent_of_sStar`.
* **Intended-domain sanity witnesses**:
  `constAccelOmega`, `constAccelAuxProfile`, `isAuxBackwardIVPSol_constAccel`,
  `isSecondOrderFreeBVPSol_constAccel`, `not_isSecondOrderFreeBVPSol_constAccel_wrong_root`.

## Source correspondence

* `FazioNTMFree2019.tex`, Section 2 (lines 98–137):
  * `\label{gov-t1}`, `\label{l-bound-t1}`, `\label{r-bound-t1}`: `leftBoundaryEval`,
    `IsRightFreeBoundaryODESol`, `IsSecondOrderFreeBVPSol`.
  * `\label{t1}`: `translateCoord`, `translateCoordEquiv`, `translateProfile`,
    `translateProfileEquiv`, `IsRightFreeBoundaryODESol.translate`,
    `isRightFreeBoundaryODESol_translateProfile_iff`.
  * `\label{eq:IVP}`, `\label{eq:evloc}`: `IsAuxBackwardIVPSol`, `secondOrderPhaseField`,
    `backwardPhaseField`, `isLocalForwardODESol_backward_of_isRightFreeBoundaryODESol`,
    `isRightFreeBoundaryODESol_of_isLocalForwardODESol_backward`.
  * `\label{eq:mu}`, `\label{eq:freeb}`, `\label{eq:mics}`: `ntmSimilarityParam`,
    `ntmFreeBoundary`, `ntmReconstructProfile`, `isSecondOrderFreeBVPSol_ntmReconstruct`,
    `ntmReconstruct_spec`, `isAuxBackwardIVPSol_of_isSecondOrderFreeBVPSol`,
    `exists_isSecondOrderFreeBVPSol_iff_exists_auxBackwardIVPSol`,
    `auxBackwardIVPSol_shift_eq`, `ntmReconstruct_independent_of_sStar`.
-/

@[expose] public section

open Filter Function Metric Set
open scoped NNReal Pointwise Topology

namespace Papers.arxiv_2003_05485

/-! ## 1. Boundary Functional, Translation Group Action, and Derivative Shift APIs -/

/-- Linear left-boundary differential functional $(u, v) \mapsto A_1 u + A_2 v$ evaluating the left
boundary condition $A_1 u(0) + A_2 u'(0) = A_3$ and the backward event-locator condition
$A_1 u^*(x_0^*) + A_2 \frac{\mathrm{d}u^*}{\mathrm{d}x^*}(x_0^*) = A_3$. -/
def leftBoundaryEval (A₁ A₂ u v : ℝ) : ℝ :=
  A₁ * u + A₂ * v

/-- Defining equation for `leftBoundaryEval`. -/
theorem leftBoundaryEval_def (A₁ A₂ u v : ℝ) :
    leftBoundaryEval A₁ A₂ u v = A₁ * u + A₂ * v :=
  rfl

@[simp, grind =]
lemma leftBoundaryEval_apply (A₁ A₂ u v : ℝ) :
    leftBoundaryEval A₁ A₂ u v = A₁ * u + A₂ * v :=
  rfl

/-- One-parameter spatial translation $x \mapsto x + \mu$ mapping original coordinates $(x, s)$ to
transformed coordinates $(x^*, s^*) = (x + \mu, s + \mu)$. -/
def translateCoord (μ x : ℝ) : ℝ :=
  x + μ

/-- Defining equation for `translateCoord`. -/
theorem translateCoord_def (μ x : ℝ) :
    translateCoord μ x = x + μ :=
  rfl

@[simp, grind =]
lemma translateCoord_apply (μ x : ℝ) :
    translateCoord μ x = x + μ :=
  rfl

lemma translateCoord_zero (x : ℝ) :
    translateCoord 0 x = x :=
  add_zero x

lemma translateCoord_add (μ₁ μ₂ x : ℝ) :
    translateCoord (μ₁ + μ₂) x = translateCoord μ₁ (translateCoord μ₂ x) := by
  simp [add_assoc, add_comm μ₁ μ₂]

lemma translateCoord_sub (μ₁ μ₂ x : ℝ) :
    translateCoord (μ₁ - μ₂) x = translateCoord (-μ₂) (translateCoord μ₁ x) := by
  simp [sub_eq_add_neg, add_assoc]

/-- Coordinate translation $x \mapsto x + \mu$ bundled as a bijection `ℝ ≃ ℝ`. -/
def translateCoordEquiv (μ : ℝ) : ℝ ≃ ℝ :=
  Equiv.addRight μ

/-- Defining equation for `translateCoordEquiv`. -/
theorem translateCoordEquiv_def (μ : ℝ) :
    translateCoordEquiv μ = Equiv.addRight μ :=
  rfl

@[simp, grind =]
lemma translateCoordEquiv_apply (μ x : ℝ) :
    translateCoordEquiv μ x = translateCoord μ x :=
  rfl

@[simp, grind =]
lemma translateCoordEquiv_symm_apply (μ xStar : ℝ) :
    (translateCoordEquiv μ).symm xStar = xStar - μ :=
  rfl

/-- Pushforward of a scalar profile $u : \mathbb{R} \to \mathbb{R}$ along the translation
$x^* = x + \mu$, defined by $u^*(x^*) = u(x^* - \mu)$ so that $u^*(x + \mu) = u(x)$. -/
def translateProfile (μ : ℝ) (u : ℝ → ℝ) (xStar : ℝ) : ℝ :=
  u (xStar - μ)

/-- Defining equation for `translateProfile`. -/
theorem translateProfile_def (μ : ℝ) (u : ℝ → ℝ) (xStar : ℝ) :
    translateProfile μ u xStar = u (xStar - μ) :=
  rfl

@[simp, grind =]
lemma translateProfile_apply (μ : ℝ) (u : ℝ → ℝ) (xStar : ℝ) :
    translateProfile μ u xStar = u (xStar - μ) :=
  rfl

@[simp]
lemma translateProfile_zero (u : ℝ → ℝ) :
    translateProfile 0 u = u := by
  ext x
  simp

/-- Additive group action law for `translateProfile`. -/
theorem translateProfile_add (μ₁ μ₂ : ℝ) (u : ℝ → ℝ) :
    translateProfile (μ₁ + μ₂) u = translateProfile μ₁ (translateProfile μ₂ u) := by
  ext x
  simp [sub_sub, add_comm μ₁ μ₂]

/-- Translating a profile by `μ` and then by `-μ` recovers the original profile. -/
theorem translateProfile_neg_cancel (μ : ℝ) (u : ℝ → ℝ) :
    translateProfile (-μ) (translateProfile μ u) = u := by
  rw [← translateProfile_add, neg_add_cancel, translateProfile_zero]

/-- Translating a profile by `-μ` and then by `μ` recovers the original profile. -/
theorem translateProfile_cancel_neg (μ : ℝ) (u : ℝ → ℝ) :
    translateProfile μ (translateProfile (-μ) u) = u := by
  rw [← translateProfile_add, add_neg_cancel, translateProfile_zero]

/-- Profile translation bundled as an additive group equivalence `(ℝ → ℝ) ≃+ (ℝ → ℝ)`. -/
def translateProfileEquiv (μ : ℝ) : (ℝ → ℝ) ≃+ (ℝ → ℝ) where
  toFun := translateProfile μ
  invFun := translateProfile (-μ)
  left_inv := translateProfile_neg_cancel μ
  right_inv := translateProfile_cancel_neg μ
  map_add' u v := by
    ext x
    simp

/-- Defining equation for `translateProfileEquiv`. -/
theorem translateProfileEquiv_def (μ : ℝ) :
    (translateProfileEquiv μ : (ℝ → ℝ) → (ℝ → ℝ)) = translateProfile μ :=
  rfl

@[simp, grind =]
lemma translateProfileEquiv_apply (μ : ℝ) (u : ℝ → ℝ) :
    translateProfileEquiv μ u = translateProfile μ u :=
  rfl

@[simp, grind =]
lemma translateProfileEquiv_symm_apply (μ : ℝ) (u : ℝ → ℝ) :
    (translateProfileEquiv μ).symm u = translateProfile (-μ) u :=
  rfl

private lemma neg_vadd_Icc_add (a b μ : ℝ) :
    (-μ) +ᵥ Icc (a + μ) (b + μ) = Icc a b := by
  ext y
  simp only [Set.mem_vadd_set, mem_Icc, vadd_eq_add]
  constructor
  · rintro ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hy₁, hy₂⟩
    exact ⟨y + μ, ⟨by linarith, by linarith⟩, by ring⟩

/-- Pointwise `HasDerivAt` equivalence under `translateProfile`. -/
theorem hasDerivAt_translateProfile_iff {μ : ℝ} {u : ℝ → ℝ} {d xStar : ℝ} :
    HasDerivAt (translateProfile μ u) d xStar ↔ HasDerivAt u d (xStar - μ) := by
  simp only [hasDerivAt_iff_hasFDerivAt]
  exact hasFDerivAt_comp_sub μ

/-- Pointwise `DifferentiableAt` equivalence under `translateProfile`. -/
theorem differentiableAt_translateProfile_iff {μ : ℝ} {u : ℝ → ℝ} {xStar : ℝ} :
    DifferentiableAt ℝ (translateProfile μ u) xStar ↔ DifferentiableAt ℝ u (xStar - μ) :=
  differentiableAt_comp_sub μ

/-- Pointwise derivative shift identity $\frac{\mathrm{d}u^*}{\mathrm{d}x^*}(x^*) = u'(x^* - \mu)$
for `translateProfile`. -/
@[simp]
theorem deriv_translateProfile (μ : ℝ) (u : ℝ → ℝ) (xStar : ℝ) :
    deriv (translateProfile μ u) xStar = deriv u (xStar - μ) := by
  simp only [deriv]
  exact congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (fderiv_comp_sub μ)

/-- Closed-interval `HasDerivWithinAt` equivalence under `translateProfile`. -/
theorem hasDerivWithinAt_Icc_translateProfile_iff {μ a b xStar d : ℝ} {u : ℝ → ℝ} :
    HasDerivWithinAt (translateProfile μ u) d (Icc (a + μ) (b + μ)) xStar ↔
      HasDerivWithinAt u d (Icc a b) (xStar - μ) := by
  simp only [hasDerivWithinAt_iff_hasFDerivWithinAt]
  rw [ ← neg_vadd_Icc_add a b μ]
  exact hasFDerivWithinAt_comp_sub μ

/-- Closed-interval `DifferentiableOn` equivalence under `translateProfile`. -/
theorem differentiableOn_Icc_translateProfile_iff {μ a b : ℝ} {u : ℝ → ℝ} :
    DifferentiableOn ℝ (translateProfile μ u) (Icc (a + μ) (b + μ)) ↔
      DifferentiableOn ℝ u (Icc a b) := by
  constructor
  · intro h x hx
    have hxStar : x + μ ∈ Icc (a + μ) (b + μ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hd := (differentiableWithinAt_comp_sub (𝕜 := ℝ) (f := u) (s := Icc (a + μ) (b + μ))
      (x := x + μ) μ).mp (h (x + μ) hxStar)
    rwa [neg_vadd_Icc_add, add_sub_cancel_right] at hd
  · intro h xStar hxStar
    have hx : xStar - μ ∈ Icc a b := ⟨by linarith [hxStar.1], by linarith [hxStar.2]⟩
    refine (differentiableWithinAt_comp_sub (𝕜 := ℝ) (f := u) (s := Icc (a + μ) (b + μ))
      (x := xStar) μ).mpr ?_
    rw [neg_vadd_Icc_add]
    exact h (xStar - μ) hx

/-- Closed-interval `derivWithin` shift identity evaluated at a general shifted coordinate `xStar`.
-/
theorem derivWithin_Icc_translateProfile_sub (μ a b xStar : ℝ) (u : ℝ → ℝ) :
    derivWithin (translateProfile μ u) (Icc (a + μ) (b + μ)) xStar =
      derivWithin u (Icc a b) (xStar - μ) := by
  simp only [derivWithin]
  rw [← neg_vadd_Icc_add a b μ]
  exact congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (fderivWithin_comp_sub μ)

/-- Closed-interval `derivWithin` shift identity at $x^* = x + \mu$ on $[a + \mu, b + \mu]$. -/
theorem derivWithin_Icc_translateProfile (μ a b x : ℝ) (u : ℝ → ℝ) :
    derivWithin (translateProfile μ u) (Icc (a + μ) (b + μ)) (x + μ) =
      derivWithin u (Icc a b) x := by
  rw [derivWithin_Icc_translateProfile_sub, add_sub_cancel_right]

/-- At any interior point $x \in (a, b)$, `derivWithin` on $[a, b]$ coincides with `deriv`. -/
theorem derivWithin_Icc_eq_deriv_of_mem_Ioo {a b x : ℝ} (u : ℝ → ℝ) (hx : x ∈ Ioo a b) :
    derivWithin u (Icc a b) x = deriv u x :=
  derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)

/-- On a non-degenerate closed interval $[a, b]$ ($a < b$), `derivWithin` agrees with `deriv` at
any point $x \in [a, b]$ where $u$ is differentiable. -/
theorem derivWithin_Icc_eq_deriv_of_differentiableAt {a b x : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hx : x ∈ Icc a b) (hu : DifferentiableAt ℝ u x) :
    derivWithin u (Icc a b) x = deriv u x :=
  hu.derivWithin (uniqueDiffOn_Icc hab x hx)

/-- Restricting a function differentiable on $[a, b]$ to a non-degenerate subinterval
$[a', b'] \subseteq [a, b]$ ($a' < b'$) preserves `derivWithin` at every point of $[a', b']$. -/
theorem derivWithin_Icc_subset {a b a' b' x : ℝ} {u : ℝ → ℝ}
    (ha'b' : a' < b') (haa' : a ≤ a') (hb'b : b' ≤ b)
    (hu : DifferentiableOn ℝ u (Icc a b)) (hx : x ∈ Icc a' b') :
    derivWithin u (Icc a' b') x = derivWithin u (Icc a b) x :=
  derivWithin_subset (Icc_subset_Icc haa' hb'b) (uniqueDiffOn_Icc ha'b' x hx)
    (hu x (Icc_subset_Icc haa' hb'b hx))

/-! ## 2. Autonomous Right-Boundary ODE Solutions and Translation Invariance -/

/-- Solution predicate on a non-degenerate closed interval $[a, b]$ ($a < b$) for the autonomous
second-order ODE $u''(x) = \Omega(u(x), u'(x))$ on $(a, b)$ with right-endpoint Cauchy data
$u(b) = B$ and $u'(b) = C$ (`derivWithin` on $[a, b]$ continuous up to both endpoints). -/
def IsRightFreeBoundaryODESol (Ω : ℝ → ℝ → ℝ) (B C a b : ℝ) (u : ℝ → ℝ) : Prop :=
  a < b ∧ DifferentiableOn ℝ u (Icc a b) ∧
    ContinuousOn (derivWithin u (Icc a b)) (Icc a b) ∧
    (∀ x ∈ Ioo a b, HasDerivAt (deriv u) (Ω (u x) (deriv u x)) x) ∧
    u b = B ∧ derivWithin u (Icc a b) b = C

/-- Defining equation for `IsRightFreeBoundaryODESol`. -/
theorem isRightFreeBoundaryODESol_def (Ω : ℝ → ℝ → ℝ) (B C a b : ℝ) (u : ℝ → ℝ) :
    IsRightFreeBoundaryODESol Ω B C a b u =
      (a < b ∧ DifferentiableOn ℝ u (Icc a b) ∧
        ContinuousOn (derivWithin u (Icc a b)) (Icc a b) ∧
        (∀ x ∈ Ioo a b, HasDerivAt (deriv u) (Ω (u x) (deriv u x)) x) ∧
        u b = B ∧ derivWithin u (Icc a b) b = C) :=
  rfl

@[simp, grind =]
theorem isRightFreeBoundaryODESol_iff {Ω : ℝ → ℝ → ℝ} {B C a b : ℝ} {u : ℝ → ℝ} :
    IsRightFreeBoundaryODESol Ω B C a b u ↔
      a < b ∧ DifferentiableOn ℝ u (Icc a b) ∧
        ContinuousOn (derivWithin u (Icc a b)) (Icc a b) ∧
        (∀ x ∈ Ioo a b, HasDerivAt (deriv u) (Ω (u x) (deriv u x)) x) ∧
        u b = B ∧ derivWithin u (Icc a b) b = C :=
  Iff.rfl

namespace IsRightFreeBoundaryODESol

variable {Ω : ℝ → ℝ → ℝ} {B C a b : ℝ} {u : ℝ → ℝ}

theorem lt (h : IsRightFreeBoundaryODESol Ω B C a b u) : a < b :=
  h.1

theorem differentiableOn (h : IsRightFreeBoundaryODESol Ω B C a b u) :
    DifferentiableOn ℝ u (Icc a b) :=
  h.2.1

theorem continuousOn (h : IsRightFreeBoundaryODESol Ω B C a b u) :
    ContinuousOn u (Icc a b) :=
  h.differentiableOn.continuousOn

theorem continuousOn_derivWithin (h : IsRightFreeBoundaryODESol Ω B C a b u) :
    ContinuousOn (derivWithin u (Icc a b)) (Icc a b) :=
  h.2.2.1

theorem hasDerivAt_deriv (h : IsRightFreeBoundaryODESol Ω B C a b u)
    {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (deriv u) (Ω (u x) (deriv u x)) x :=
  h.2.2.2.1 x hx

theorem eval_right (h : IsRightFreeBoundaryODESol Ω B C a b u) :
    u b = B :=
  h.2.2.2.2.1

theorem derivWithin_right (h : IsRightFreeBoundaryODESol Ω B C a b u) :
    derivWithin u (Icc a b) b = C :=
  h.2.2.2.2.2

theorem hasDerivWithinAt (h : IsRightFreeBoundaryODESol Ω B C a b u)
    {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt u (derivWithin u (Icc a b) x) (Icc a b) x :=
  (h.differentiableOn x hx).hasDerivWithinAt

theorem differentiableAt (h : IsRightFreeBoundaryODESol Ω B C a b u)
    {x : ℝ} (hx : x ∈ Ioo a b) :
    DifferentiableAt ℝ u x :=
  (h.differentiableOn x (Ioo_subset_Icc_self hx)).differentiableAt (Icc_mem_nhds hx.1 hx.2)

theorem hasDerivAt (h : IsRightFreeBoundaryODESol Ω B C a b u)
    {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt u (deriv u x) x :=
  (h.differentiableAt hx).hasDerivAt

/-- Restriction of a solution on $[a, b]$ to any non-degenerate subinterval
$[a', b'] \subseteq [a, b]$ ($a' < b'$), taking the induced Cauchy data at the new right endpoint
$b'$. -/
theorem restrict_Icc (h : IsRightFreeBoundaryODESol Ω B C a b u)
    {a' b' : ℝ} (haa' : a ≤ a') (ha'b' : a' < b') (hb'b : b' ≤ b) :
    IsRightFreeBoundaryODESol Ω (u b') (derivWithin u (Icc a b) b') a' b' u := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc haa' hb'b
  have hd_eq : EqOn (derivWithin u (Icc a' b')) (derivWithin u (Icc a b)) (Icc a' b') :=
    fun x hx ↦ derivWithin_Icc_subset ha'b' haa' hb'b h.differentiableOn hx
  refine ⟨ha'b', h.differentiableOn.mono hsub,
    (h.continuousOn_derivWithin.mono hsub).congr hd_eq,
    fun x hx ↦ h.hasDerivAt_deriv ⟨haa'.trans_lt hx.1, hx.2.trans_le hb'b⟩, rfl,
    hd_eq ⟨ha'b'.le, le_rfl⟩⟩

/-- Restriction of a solution on $[a, b]$ to $[a', b]$ ($a \le a' < b$) keeping the right-endpoint
Cauchy data $(B, C)$ at $b$ unchanged. -/
theorem mono_left (h : IsRightFreeBoundaryODESol Ω B C a b u)
    {a' : ℝ} (haa' : a ≤ a') (ha'b : a' < b) :
    IsRightFreeBoundaryODESol Ω B C a' b u := by
  simpa only [h.eval_right, h.derivWithin_right] using h.restrict_Icc haa' ha'b le_rfl

/-- **Translation invariance** (forward direction): translating a right-boundary ODE solution $u$
on $[a, b]$ by $\mu \in \mathbb{R}$ yields a right-boundary ODE solution $u^*$ on
$[a + \mu, b + \mu]$ with the same right-boundary values $(B, C)$. -/
theorem translate (h : IsRightFreeBoundaryODESol Ω B C a b u) (μ : ℝ) :
    IsRightFreeBoundaryODESol Ω B C (a + μ) (b + μ) (translateProfile μ u) := by
  refine ⟨by linarith [h.lt],
    differentiableOn_Icc_translateProfile_iff.mpr h.differentiableOn, ?_, ?_, ?_, ?_⟩
  · have heq : derivWithin (translateProfile μ u) (Icc (a + μ) (b + μ)) =
        fun xStar ↦ derivWithin u (Icc a b) (xStar - μ) :=
      funext fun xStar ↦ derivWithin_Icc_translateProfile_sub μ a b xStar u
    rw [heq]
    exact h.continuousOn_derivWithin.comp (continuous_id.sub continuous_const).continuousOn
      fun xStar hxStar ↦ ⟨by linarith [hxStar.1], by linarith [hxStar.2]⟩
  · intro xStar hxStar
    have hx : xStar - μ ∈ Ioo a b := ⟨by linarith [hxStar.1], by linarith [hxStar.2]⟩
    have hderiv_eq : deriv (translateProfile μ u) = translateProfile μ (deriv u) :=
      funext (deriv_translateProfile μ u)
    rw [hderiv_eq, translateProfile_apply, translateProfile_apply]
    exact hasDerivAt_translateProfile_iff.mpr (h.hasDerivAt_deriv hx)
  · simp [h.eval_right]
  · rw [derivWithin_Icc_translateProfile, h.derivWithin_right]

end IsRightFreeBoundaryODESol

/-- Constructor for `IsRightFreeBoundaryODESol` from an explicit first-derivative profile $u'$
satisfying `HasDerivWithinAt` on $[a, b]$, continuity on $[a, b]$, and `HasDerivAt` on $(a, b)$. -/
theorem isRightFreeBoundaryODESol_of_hasDerivWithinAt {Ω : ℝ → ℝ → ℝ} {B C a b : ℝ}
    {u u' : ℝ → ℝ} (hab : a < b)
    (hu : ∀ x ∈ Icc a b, HasDerivWithinAt u (u' x) (Icc a b) x)
    (hu'_cont : ContinuousOn u' (Icc a b))
    (hu'' : ∀ x ∈ Ioo a b, HasDerivAt u' (Ω (u x) (u' x)) x)
    (hB : u b = B) (hC : u' b = C) :
    IsRightFreeBoundaryODESol Ω B C a b u := by
  have hd_eq : EqOn (derivWithin u (Icc a b)) u' (Icc a b) :=
    fun x hx ↦ (hu x hx).derivWithin (uniqueDiffOn_Icc hab x hx)
  have hd_int : ∀ y ∈ Ioo a b, deriv u y = u' y := fun y hy ↦
    ((hu y (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)).deriv
  refine ⟨hab, fun x hx ↦ (hu x hx).differentiableWithinAt,
    hu'_cont.congr hd_eq, fun x hx ↦ ?_, hB, (hd_eq ⟨hab.le, le_rfl⟩).trans hC⟩
  rw [hd_int x hx]
  exact (hu'' x hx).congr_of_eventuallyEq
    (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ hd_int y hy)

/-- Constructor for `IsRightFreeBoundaryODESol` from an explicit first-derivative profile $u'$
satisfying pointwise `HasDerivAt` on $[a, b]$, continuity on $[a, b]$, and `HasDerivAt` on
$(a, b)$. -/
theorem isRightFreeBoundaryODESol_of_hasDerivAt {Ω : ℝ → ℝ → ℝ} {B C a b : ℝ}
    {u u' : ℝ → ℝ} (hab : a < b)
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (u' x) x)
    (hu'_cont : ContinuousOn u' (Icc a b))
    (hu'' : ∀ x ∈ Ioo a b, HasDerivAt u' (Ω (u x) (u' x)) x)
    (hB : u b = B) (hC : u' b = C) :
    IsRightFreeBoundaryODESol Ω B C a b u :=
  isRightFreeBoundaryODESol_of_hasDerivWithinAt hab (fun x hx ↦ (hu x hx).hasDerivWithinAt)
    hu'_cont hu'' hB hC

/-- **Translation invariance equivalence**: $u^*$ solves the autonomous right-boundary ODE problem
on $[a + \mu, b + \mu]$ if and only if $u$ solves it on $[a, b]$. -/
theorem isRightFreeBoundaryODESol_translateProfile_iff
    {Ω : ℝ → ℝ → ℝ} {B C a b μ : ℝ} {u : ℝ → ℝ} :
    IsRightFreeBoundaryODESol Ω B C (a + μ) (b + μ) (translateProfile μ u) ↔
      IsRightFreeBoundaryODESol Ω B C a b u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.translate μ⟩
  have hback := h.translate (-μ)
  rwa [add_neg_cancel_right, add_neg_cancel_right, translateProfile_neg_cancel] at hback

/-! ## 3. Second-Order Free BVP, Auxiliary Backward IVP, and Non-Iterative TM Equivalence -/

/-- Solution predicate for the autonomous second-order free boundary value problem on $(0, s)$:
$s > 0$, $u''(x) = \Omega(u(x), u'(x))$ on $(0, s)$, $A_1 u(0) + A_2 u'(0) = A_3$, $u(s) = B$,
and $u'(s) = C$. -/
def IsSecondOrderFreeBVPSol (Ω : ℝ → ℝ → ℝ) (A₁ A₂ A₃ B C s : ℝ) (u : ℝ → ℝ) : Prop :=
  0 < s ∧ DifferentiableOn ℝ u (Icc 0 s) ∧
    ContinuousOn (derivWithin u (Icc 0 s)) (Icc 0 s) ∧
    (∀ x ∈ Ioo 0 s, HasDerivAt (deriv u) (Ω (u x) (deriv u x)) x) ∧
    leftBoundaryEval A₁ A₂ (u 0) (derivWithin u (Icc 0 s) 0) = A₃ ∧
    u s = B ∧ derivWithin u (Icc 0 s) s = C

/-- Defining equation for `IsSecondOrderFreeBVPSol`. -/
theorem isSecondOrderFreeBVPSol_def (Ω : ℝ → ℝ → ℝ) (A₁ A₂ A₃ B C s : ℝ) (u : ℝ → ℝ) :
    IsSecondOrderFreeBVPSol Ω A₁ A₂ A₃ B C s u =
      (0 < s ∧ DifferentiableOn ℝ u (Icc 0 s) ∧
        ContinuousOn (derivWithin u (Icc 0 s)) (Icc 0 s) ∧
        (∀ x ∈ Ioo 0 s, HasDerivAt (deriv u) (Ω (u x) (deriv u x)) x) ∧
        leftBoundaryEval A₁ A₂ (u 0) (derivWithin u (Icc 0 s) 0) = A₃ ∧
        u s = B ∧ derivWithin u (Icc 0 s) s = C) :=
  rfl

@[simp, grind =]
theorem isSecondOrderFreeBVPSol_iff
    {Ω : ℝ → ℝ → ℝ} {A₁ A₂ A₃ B C s : ℝ} {u : ℝ → ℝ} :
    IsSecondOrderFreeBVPSol Ω A₁ A₂ A₃ B C s u ↔
      0 < s ∧ DifferentiableOn ℝ u (Icc 0 s) ∧
        ContinuousOn (derivWithin u (Icc 0 s)) (Icc 0 s) ∧
        (∀ x ∈ Ioo 0 s, HasDerivAt (deriv u) (Ω (u x) (deriv u x)) x) ∧
        leftBoundaryEval A₁ A₂ (u 0) (derivWithin u (Icc 0 s) 0) = A₃ ∧
        u s = B ∧ derivWithin u (Icc 0 s) s = C :=
  Iff.rfl

/-- Characterization of `IsSecondOrderFreeBVPSol` as a right-boundary ODE solution on $[0, s]$
satisfying the linear left-boundary condition at $x = 0$. -/
theorem isSecondOrderFreeBVPSol_iff_rightODESol
    {Ω : ℝ → ℝ → ℝ} {A₁ A₂ A₃ B C s : ℝ} {u : ℝ → ℝ} :
    IsSecondOrderFreeBVPSol Ω A₁ A₂ A₃ B C s u ↔
      IsRightFreeBoundaryODESol Ω B C 0 s u ∧
        leftBoundaryEval A₁ A₂ (u 0) (derivWithin u (Icc 0 s) 0) = A₃ := by
  simp only [isSecondOrderFreeBVPSol_iff, isRightFreeBoundaryODESol_iff]
  tauto

namespace IsSecondOrderFreeBVPSol

variable {Ω : ℝ → ℝ → ℝ} {A₁ A₂ A₃ B C s : ℝ} {u : ℝ → ℝ}

theorem pos (h : IsSecondOrderFreeBVPSol Ω A₁ A₂ A₃ B C s u) : 0 < s :=
  h.1

theorem to_isRightFreeBoundaryODESol (h : IsSecondOrderFreeBVPSol Ω A₁ A₂ A₃ B C s u) :
    IsRightFreeBoundaryODESol Ω B C 0 s u :=
  (isSecondOrderFreeBVPSol_iff_rightODESol.mp h).1

theorem left_boundary (h : IsSecondOrderFreeBVPSol Ω A₁ A₂ A₃ B C s u) :
    leftBoundaryEval A₁ A₂ (u 0) (derivWithin u (Icc 0 s) 0) = A₃ :=
  (isSecondOrderFreeBVPSol_iff_rightODESol.mp h).2

theorem eval_right (h : IsSecondOrderFreeBVPSol Ω A₁ A₂ A₃ B C s u) :
    u s = B :=
  h.to_isRightFreeBoundaryODESol.eval_right

theorem derivWithin_right (h : IsSecondOrderFreeBVPSol Ω A₁ A₂ A₃ B C s u) :
    derivWithin u (Icc 0 s) s = C :=
  h.to_isRightFreeBoundaryODESol.derivWithin_right

end IsSecondOrderFreeBVPSol

/-- Closed-interval constructor for `IsSecondOrderFreeBVPSol` from pointwise `HasDerivAt` of $u$ on
$[0, s]$, continuity of $u'$ on $[0, s]$, and `HasDerivAt` of $u'$ on $(0, s)$. -/
theorem isSecondOrderFreeBVPSol_of_hasDerivAt_Icc
    {Ω : ℝ → ℝ → ℝ} {A₁ A₂ A₃ B C s : ℝ} {u u' : ℝ → ℝ} (hs : 0 < s)
    (hu : ∀ x ∈ Icc 0 s, HasDerivAt u (u' x) x)
    (hu'_cont : ContinuousOn u' (Icc 0 s))
    (hu'' : ∀ x ∈ Ioo 0 s, HasDerivAt u' (Ω (u x) (u' x)) x)
    (hleft : leftBoundaryEval A₁ A₂ (u 0) (u' 0) = A₃)
    (hB : u s = B) (hC : u' s = C) :
    IsSecondOrderFreeBVPSol Ω A₁ A₂ A₃ B C s u := by
  rw [isSecondOrderFreeBVPSol_iff_rightODESol]
  refine ⟨isRightFreeBoundaryODESol_of_hasDerivAt hs hu hu'_cont hu'' hB hC, ?_⟩
  have hd0 : derivWithin u (Icc 0 s) 0 = u' 0 :=
    ((hu 0 ⟨le_rfl, hs.le⟩).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hs 0 ⟨le_rfl, hs.le⟩)
  rwa [hd0]

/-- Global smooth-profile constructor for `IsSecondOrderFreeBVPSol` when $u$ and $u'$ satisfy
`HasDerivAt` everywhere on $\mathbb{R}$. -/
theorem isSecondOrderFreeBVPSol_of_hasDerivAt
    {Ω : ℝ → ℝ → ℝ} {A₁ A₂ A₃ B C s : ℝ} {u u' : ℝ → ℝ} (hs : 0 < s)
    (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu'' : ∀ x, HasDerivAt u' (Ω (u x) (u' x)) x)
    (hleft : A₁ * u 0 + A₂ * u' 0 = A₃)
    (hB : u s = B) (hC : u' s = C) :
    IsSecondOrderFreeBVPSol Ω A₁ A₂ A₃ B C s u :=
  isSecondOrderFreeBVPSol_of_hasDerivAt_Icc hs (fun x _ ↦ hu x)
    (fun x _ ↦ (hu'' x).continuousAt.continuousWithinAt) (fun x _ ↦ hu'' x) hleft hB hC

/-- Solution predicate for the auxiliary backward initial value problem integrated from a freely
chosen terminal abscissa $s^*$ backwards to an event point $x_0^* < s^*$ with terminal Cauchy data
$u^*(s^*) = B$ and $\frac{\mathrm{d}u^*}{\mathrm{d}x^*}(s^*) = C$. -/
def IsAuxBackwardIVPSol (Ω : ℝ → ℝ → ℝ) (B C sStar x0Star : ℝ) (uStar : ℝ → ℝ) : Prop :=
  IsRightFreeBoundaryODESol Ω B C x0Star sStar uStar

/-- Defining equation for `IsAuxBackwardIVPSol`. -/
theorem isAuxBackwardIVPSol_def (Ω : ℝ → ℝ → ℝ) (B C sStar x0Star : ℝ) (uStar : ℝ → ℝ) :
    IsAuxBackwardIVPSol Ω B C sStar x0Star uStar =
      IsRightFreeBoundaryODESol Ω B C x0Star sStar uStar :=
  rfl

@[simp, grind =]
theorem isAuxBackwardIVPSol_iff
    {Ω : ℝ → ℝ → ℝ} {B C sStar x0Star : ℝ} {uStar : ℝ → ℝ} :
    IsAuxBackwardIVPSol Ω B C sStar x0Star uStar ↔
      IsRightFreeBoundaryODESol Ω B C x0Star sStar uStar :=
  Iff.rfl

/-- Restricting an auxiliary backward IVP solution on $[x_0^*, s^*]$ to a shorter backward interval
$[x_1^*, s^*]$ ($x_0^* \le x_1^* < s^*$) preserves all ODE and terminal conditions at $s^*$. -/
theorem IsAuxBackwardIVPSol.mono_left
    {Ω : ℝ → ℝ → ℝ} {B C sStar x0Star x1Star : ℝ} {uStar : ℝ → ℝ}
    (h : IsAuxBackwardIVPSol Ω B C sStar x0Star uStar)
    (hx0 : x0Star ≤ x1Star) (hx1 : x1Star < sStar) :
    IsAuxBackwardIVPSol Ω B C sStar x1Star uStar :=
  IsRightFreeBoundaryODESol.mono_left h hx0 hx1

/-- Non-iterative TM similarity parameter $\mu = x_0^*$ recovered from the backward event point
$x_0^*$. -/
def ntmSimilarityParam (x0Star : ℝ) : ℝ :=
  x0Star

/-- Defining equation for `ntmSimilarityParam`. -/
theorem ntmSimilarityParam_def (x0Star : ℝ) :
    ntmSimilarityParam x0Star = x0Star :=
  rfl

@[simp, grind =]
lemma ntmSimilarityParam_apply (x0Star : ℝ) :
    ntmSimilarityParam x0Star = x0Star :=
  rfl

/-- Non-iterative TM free boundary $s = s^* - x_0^* = s^* - \mu$ recovered from the chosen terminal
abscissa $s^*$ and backward event point $x_0^*$. -/
def ntmFreeBoundary (sStar x0Star : ℝ) : ℝ :=
  sStar - x0Star

/-- Defining equation for `ntmFreeBoundary`. -/
theorem ntmFreeBoundary_def (sStar x0Star : ℝ) :
    ntmFreeBoundary sStar x0Star = sStar - x0Star :=
  rfl

@[simp, grind =]
lemma ntmFreeBoundary_apply (sStar x0Star : ℝ) :
    ntmFreeBoundary sStar x0Star = sStar - x0Star :=
  rfl

lemma ntmFreeBoundary_eq_sub_similarityParam (sStar x0Star : ℝ) :
    ntmFreeBoundary sStar x0Star = sStar - ntmSimilarityParam x0Star :=
  rfl

/-- Positivity of the reconstructed free boundary $s = s^* - x_0^*$ is equivalent to $x_0^* < s^*$.
-/
theorem ntmFreeBoundary_pos_iff {sStar x0Star : ℝ} :
    0 < ntmFreeBoundary sStar x0Star ↔ x0Star < sStar :=
  sub_pos

/-- Non-iterative TM reconstructed solution profile $u(x) = u^*(x + x_0^*)$ obtained by translating
the auxiliary IVP profile $u^*$ by $-\mu = -x_0^*$. -/
def ntmReconstructProfile (x0Star : ℝ) (uStar : ℝ → ℝ) : ℝ → ℝ :=
  translateProfile (-x0Star) uStar

/-- Defining equation for `ntmReconstructProfile`. -/
theorem ntmReconstructProfile_def (x0Star : ℝ) (uStar : ℝ → ℝ) :
    ntmReconstructProfile x0Star uStar = translateProfile (-x0Star) uStar :=
  rfl

@[simp, grind =]
lemma ntmReconstructProfile_apply (x0Star : ℝ) (uStar : ℝ → ℝ) (x : ℝ) :
    ntmReconstructProfile x0Star uStar x = uStar (x + x0Star) := by
  simp [ntmReconstructProfile_def, sub_neg_eq_add]

/-- Missing initial value formula $u(0) = u^*(x_0^*)$ for the reconstructed profile. -/
theorem ntmReconstructProfile_zero (x0Star : ℝ) (uStar : ℝ → ℝ) :
    ntmReconstructProfile x0Star uStar 0 = uStar x0Star := by
  simp

/-- Missing initial slope formula
$\frac{\mathrm{d}u}{\mathrm{d}x}(0) = \frac{\mathrm{d}u^*}{\mathrm{d}x^*}(x_0^*)$ for the
reconstructed profile on $[0, s^* - x_0^*]$. -/
theorem derivWithin_ntmReconstructProfile_zero (sStar x0Star : ℝ) (uStar : ℝ → ℝ) :
    derivWithin (ntmReconstructProfile x0Star uStar)
        (Icc 0 (ntmFreeBoundary sStar x0Star)) 0 =
      derivWithin uStar (Icc x0Star sStar) x0Star := by
  have hshift := derivWithin_Icc_translateProfile (-x0Star) x0Star sStar x0Star uStar
  simpa only [ntmReconstructProfile_def, ntmFreeBoundary_apply, add_neg_cancel,
    sub_eq_add_neg] using hshift

/-- **Main Non-Iterative TM Reconstruction Theorem**: if $u^*$ solves the auxiliary backward IVP on
$[x_0^*, s^*]$ and satisfies the event-locator condition
$A_1 u^*(x_0^*) + A_2 \frac{\mathrm{d}u^*}{\mathrm{d}x^*}(x_0^*) = A_3$, then
$s = s^* - x_0^* > 0$ and $u(x) = u^*(x + x_0^*)$ solves the second-order free BVP on $[0, s]$. -/
theorem isSecondOrderFreeBVPSol_ntmReconstruct
    {Ω : ℝ → ℝ → ℝ} {A₁ A₂ A₃ B C sStar x0Star : ℝ} {uStar : ℝ → ℝ}
    (haux : IsAuxBackwardIVPSol Ω B C sStar x0Star uStar)
    (hev : leftBoundaryEval A₁ A₂ (uStar x0Star)
      (derivWithin uStar (Icc x0Star sStar) x0Star) = A₃) :
    IsSecondOrderFreeBVPSol Ω A₁ A₂ A₃ B C
      (ntmFreeBoundary sStar x0Star) (ntmReconstructProfile x0Star uStar) := by
  rw [isSecondOrderFreeBVPSol_iff_rightODESol]
  refine ⟨?_, ?_⟩
  · have htr := (isAuxBackwardIVPSol_iff.mp haux).translate (-x0Star)
    simpa only [ntmReconstructProfile_def, ntmFreeBoundary_apply, add_neg_cancel,
      sub_eq_add_neg] using htr
  · rwa [ntmReconstructProfile_zero, derivWithin_ntmReconstructProfile_zero]

/-- Bundled reconstruction package combining positivity of the free boundary, the free BVP solution
property, and both missing initial conditions at $x = 0$. -/
theorem ntmReconstruct_spec
    {Ω : ℝ → ℝ → ℝ} {A₁ A₂ A₃ B C sStar x0Star : ℝ} {uStar : ℝ → ℝ}
    (haux : IsAuxBackwardIVPSol Ω B C sStar x0Star uStar)
    (hev : leftBoundaryEval A₁ A₂ (uStar x0Star)
      (derivWithin uStar (Icc x0Star sStar) x0Star) = A₃) :
    0 < ntmFreeBoundary sStar x0Star ∧
      IsSecondOrderFreeBVPSol Ω A₁ A₂ A₃ B C
        (ntmFreeBoundary sStar x0Star) (ntmReconstructProfile x0Star uStar) ∧
      ntmReconstructProfile x0Star uStar 0 = uStar x0Star ∧
      derivWithin (ntmReconstructProfile x0Star uStar)
          (Icc 0 (ntmFreeBoundary sStar x0Star)) 0 =
        derivWithin uStar (Icc x0Star sStar) x0Star :=
  ⟨ntmFreeBoundary_pos_iff.mpr (isAuxBackwardIVPSol_iff.mp haux).lt,
    isSecondOrderFreeBVPSol_ntmReconstruct haux hev,
    ntmReconstructProfile_zero x0Star uStar,
    derivWithin_ntmReconstructProfile_zero sStar x0Star uStar⟩

/-- **Converse Non-Iterative TM Reduction**: for any $s^* \in \mathbb{R}$ and any solution $(s, u)$
of the second-order free BVP, setting $x_0^* = s^* - s$ and $u^* = \mathrm{translateProfile}\;
(s^* - s)\; u$ yields a valid auxiliary backward IVP solution on $[x_0^*, s^*]$ satisfying the
event-locator condition at $x_0^*$ whose reconstruction recovers $(s, u)$ identically. -/
theorem isAuxBackwardIVPSol_of_isSecondOrderFreeBVPSol
    {Ω : ℝ → ℝ → ℝ} {A₁ A₂ A₃ B C s : ℝ} {u : ℝ → ℝ}
    (hsol : IsSecondOrderFreeBVPSol Ω A₁ A₂ A₃ B C s u) (sStar : ℝ) :
    sStar - s < sStar ∧
      IsAuxBackwardIVPSol Ω B C sStar (sStar - s) (translateProfile (sStar - s) u) ∧
      leftBoundaryEval A₁ A₂ (translateProfile (sStar - s) u (sStar - s))
        (derivWithin (translateProfile (sStar - s) u) (Icc (sStar - s) sStar)
          (sStar - s)) = A₃ ∧
      ntmFreeBoundary sStar (sStar - s) = s ∧
      ntmReconstructProfile (sStar - s) (translateProfile (sStar - s) u) = u := by
  have hright := hsol.to_isRightFreeBoundaryODESol
  have htr := hright.translate (sStar - s)
  rw [zero_add, add_sub_cancel] at htr
  refine ⟨sub_lt_self sStar hsol.pos, isAuxBackwardIVPSol_iff.mpr htr, ?_, by simp, ?_⟩
  · have hd0 := derivWithin_Icc_translateProfile (sStar - s) 0 s 0 u
    rw [zero_add, add_sub_cancel] at hd0
    rw [translateProfile_apply, sub_self, hd0]
    exact hsol.left_boundary
  · rw [ntmReconstructProfile_def, translateProfile_neg_cancel]

/-- **Exact Existence Equivalence**: for every fixed terminal abscissa $s^* \in \mathbb{R}$, the
second-order free BVP admits a solution $(s, u)$ if and only if the auxiliary backward IVP from
$s^*$ admits a solution $(x_0^*, u^*)$ reaching the event locus at $x_0^*$. -/
theorem exists_isSecondOrderFreeBVPSol_iff_exists_auxBackwardIVPSol
    (Ω : ℝ → ℝ → ℝ) (A₁ A₂ A₃ B C sStar : ℝ) :
    (∃ s u, IsSecondOrderFreeBVPSol Ω A₁ A₂ A₃ B C s u) ↔
      ∃ x0Star uStar, IsAuxBackwardIVPSol Ω B C sStar x0Star uStar ∧
        leftBoundaryEval A₁ A₂ (uStar x0Star)
          (derivWithin uStar (Icc x0Star sStar) x0Star) = A₃ := by
  constructor
  · rintro ⟨s, u, hsol⟩
    obtain ⟨_, haux, hev, _, _⟩ := isAuxBackwardIVPSol_of_isSecondOrderFreeBVPSol hsol sStar
    exact ⟨sStar - s, translateProfile (sStar - s) u, haux, hev⟩
  · rintro ⟨x0Star, uStar, haux, hev⟩
    exact ⟨ntmFreeBoundary sStar x0Star, ntmReconstructProfile x0Star uStar,
      isSecondOrderFreeBVPSol_ntmReconstruct haux hev⟩

/-! ## 4. Phase-Space Integral Curves, Backward Uniqueness, and Independence of `s*` -/

/-- Forward first-order phase-space vector field $(u, v) \mapsto (v, \Omega(u, v))$ associated with
the second-order autonomous ODE $u'' = \Omega(u, u')$. -/
def secondOrderPhaseField (Ω : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, Ω p.1 p.2)

/-- Defining equation for `secondOrderPhaseField`. -/
theorem secondOrderPhaseField_def (Ω : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    secondOrderPhaseField Ω p = (p.2, Ω p.1 p.2) :=
  rfl

@[simp, grind =]
lemma secondOrderPhaseField_apply (Ω : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    secondOrderPhaseField Ω p = (p.2, Ω p.1 p.2) :=
  rfl

/-- Backward first-order phase-space vector field $(y_1, y_2) \mapsto (y_2, \Omega(y_1, -y_2))$
governing backward integration $t = b - x$ with state $y_1(t) = u(b - t)$ and
$y_2(t) = -u'(b - t)$. -/
def backwardPhaseField (Ω : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, Ω p.1 (-p.2))

/-- Defining equation for `backwardPhaseField`. -/
theorem backwardPhaseField_def (Ω : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    backwardPhaseField Ω p = (p.2, Ω p.1 (-p.2)) :=
  rfl

@[simp, grind =]
lemma backwardPhaseField_apply (Ω : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    backwardPhaseField Ω p = (p.2, Ω p.1 (-p.2)) :=
  rfl

/-- Ball-wise Lipschitz characterization of `LocallyLipschitz (Function.uncurry Ω)` on
$\mathbb{R} \times \mathbb{R}$. -/
theorem locallyLipschitz_uncurry_iff {Ω : ℝ → ℝ → ℝ} :
    LocallyLipschitz (Function.uncurry Ω) ↔
      ∀ p : ℝ × ℝ, ∃ r > 0, ∃ K, LipschitzOnWith K (Function.uncurry Ω) (Metric.ball p r) := by
  constructor
  · intro h p
    obtain ⟨K, t, ht, hlip⟩ := h p
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp ht
    exact ⟨r, hr, K, hlip.mono hsub⟩
  · intro h p
    obtain ⟨r, hr, K, hlip⟩ := h p
    exact ⟨K, Metric.ball p r, Metric.ball_mem_nhds p hr, hlip⟩

/-- Local Lipschitz regularity of `secondOrderPhaseField Ω` from ball-wise local Lipschitz
regularity of `Function.uncurry Ω`. -/
theorem locallyLipschitz_secondOrderPhaseField {Ω : ℝ → ℝ → ℝ}
    (hΩ : ∀ p : ℝ × ℝ, ∃ r > 0, ∃ K, LipschitzOnWith K (Function.uncurry Ω) (Metric.ball p r)) :
    LocallyLipschitz (secondOrderPhaseField Ω) :=
  LipschitzWith.prod_snd.locallyLipschitz.prodMk (locallyLipschitz_uncurry_iff.mpr hΩ)

/-- Local Lipschitz regularity of `backwardPhaseField Ω` from ball-wise local Lipschitz regularity
of `Function.uncurry Ω`. -/
theorem locallyLipschitz_backwardPhaseField {Ω : ℝ → ℝ → ℝ}
    (hΩ : ∀ p : ℝ × ℝ, ∃ r > 0, ∃ K, LipschitzOnWith K (Function.uncurry Ω) (Metric.ball p r)) :
    LocallyLipschitz (backwardPhaseField Ω) := by
  have hneg : LipschitzWith 1 (fun p : ℝ × ℝ ↦ -p.2) :=
    LipschitzWith.of_dist_le_mul fun p q ↦ by simp [dist_neg_neg, Prod.dist_eq]
  have hflip : LocallyLipschitz (fun p : ℝ × ℝ ↦ (p.1, -p.2)) :=
    LipschitzWith.prod_fst.locallyLipschitz.prodMk hneg.locallyLipschitz
  exact LipschitzWith.prod_snd.locallyLipschitz.prodMk
    ((locallyLipschitz_uncurry_iff.mpr hΩ).comp hflip)

/-- **Closed-Interval Phase Integral Curve Upgrade**: when $\Omega$ is continuous on
$\mathbb{R} \times \mathbb{R}$, any solution $u$ of `IsRightFreeBoundaryODESol Ω B C a b u` lifts to
a $C^1$ integral curve $x \mapsto (u(x), u'(x))$ of `secondOrderPhaseField Ω` on the entire closed
interval $[a, b]$, including one-sided second derivatives at both endpoints $a$ and $b$. -/
theorem isIntegralCurveOn_phase_of_isRightFreeBoundaryODESol
    {Ω : ℝ → ℝ → ℝ} {B C a b : ℝ} {u : ℝ → ℝ}
    (hΩ : Continuous (Function.uncurry Ω))
    (h : IsRightFreeBoundaryODESol Ω B C a b u) :
    IsIntegralCurveOn (fun x ↦ (u x, derivWithin u (Icc a b) x))
      (fun _ ↦ secondOrderPhaseField Ω) (Icc a b) := by
  let v : ℝ → ℝ := derivWithin u (Icc a b)
  have hv_eq_int : ∀ y ∈ Ioo a b, v y = deriv u y :=
    fun y hy ↦ derivWithin_Icc_eq_deriv_of_mem_Ioo u hy
  have hv_int : ∀ y ∈ Ioo a b, HasDerivAt v (Ω (u y) (v y)) y := fun y hy ↦ by
    rw [hv_eq_int y hy]
    exact (h.hasDerivAt_deriv hy).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy) fun z hz ↦ hv_eq_int z hz)
  have hv_diff_int : DifferentiableOn ℝ v (Ioo a b) :=
    fun y hy ↦ (hv_int y hy).differentiableAt.differentiableWithinAt
  have hΩ_cont : ContinuousOn (fun y ↦ Ω (u y) (v y)) (Icc a b) :=
    hΩ.comp_continuousOn (h.continuousOn.prodMk h.continuousOn_derivWithin)
  intro x hx
  refine HasDerivWithinAt.prodMk (h.hasDerivWithinAt hx) ?_
  rcases eq_or_lt_of_le hx.1 with hax_eq | hax
  · rw [← hax_eq]
    have hIoo_gt : Ioo a b ∈ 𝓝[>] a :=
      mem_of_superset (inter_mem_nhdsWithin (Ioi a) (Iio_mem_nhds h.lt))
        fun y hy ↦ ⟨hy.1, hy.2⟩
    have hIcc_gt : Icc a b ∈ 𝓝[>] a := mem_of_superset hIoo_gt Ioo_subset_Icc_self
    have hlim_Ω : Tendsto (fun y ↦ Ω (u y) (v y)) (𝓝[>] a) (𝓝 (Ω (u a) (v a))) :=
      (hΩ_cont a ⟨le_rfl, h.lt.le⟩).mono_of_mem_nhdsWithin hIcc_gt
    have hlim_deriv : Tendsto (fun y ↦ deriv v y) (𝓝[>] a) (𝓝 (Ω (u a) (v a))) :=
      hlim_Ω.congr' (mem_of_superset hIoo_gt fun y hy ↦ ((hv_int y hy).deriv).symm)
    exact (hasDerivWithinAt_Ici_of_tendsto_deriv hv_diff_int
      ((h.continuousOn_derivWithin a ⟨le_rfl, h.lt.le⟩).mono Ioo_subset_Icc_self)
      hIoo_gt hlim_deriv).mono Icc_subset_Ici_self
  · rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
    · rw [hxb_eq]
      have hIoo_lt : Ioo a b ∈ 𝓝[<] b :=
        mem_of_superset (inter_mem_nhdsWithin (Iio b) (Ioi_mem_nhds h.lt))
          fun y hy ↦ ⟨hy.2, hy.1⟩
      have hIcc_lt : Icc a b ∈ 𝓝[<] b := mem_of_superset hIoo_lt Ioo_subset_Icc_self
      have hlim_Ω : Tendsto (fun y ↦ Ω (u y) (v y)) (𝓝[<] b) (𝓝 (Ω (u b) (v b))) :=
        (hΩ_cont b ⟨h.lt.le, le_rfl⟩).mono_of_mem_nhdsWithin hIcc_lt
      have hlim_deriv : Tendsto (fun y ↦ deriv v y) (𝓝[<] b) (𝓝 (Ω (u b) (v b))) :=
        hlim_Ω.congr' (mem_of_superset hIoo_lt fun y hy ↦ ((hv_int y hy).deriv).symm)
      exact (hasDerivWithinAt_Iic_of_tendsto_deriv hv_diff_int
        ((h.continuousOn_derivWithin b ⟨h.lt.le, le_rfl⟩).mono Ioo_subset_Icc_self)
        hIoo_lt hlim_deriv).mono Icc_subset_Iic_self
    · exact (hv_int x ⟨hax, hxb⟩).hasDerivWithinAt

/-- **Forward-Time Reduction of Backward Solutions**: when $\Omega$ is continuous on
$\mathbb{R} \times \mathbb{R}$, reversing time via $t = b - x$ maps any
`IsRightFreeBoundaryODESol Ω B C a b u` to a local forward ODE solution
$t \mapsto (u(b - t), -u'(b - t))$ of `backwardPhaseField Ω` on $[0, b - a]$ starting at
$(B, -C)$. -/
theorem isLocalForwardODESol_backward_of_isRightFreeBoundaryODESol
    {Ω : ℝ → ℝ → ℝ} {B C a b : ℝ} {u : ℝ → ℝ}
    (hΩ : Continuous (Function.uncurry Ω))
    (h : IsRightFreeBoundaryODESol Ω B C a b u) :
    ODE.IsLocalForwardODESol (backwardPhaseField Ω) univ (B, -C) (b - a)
      (fun t ↦ (u (b - t), -derivWithin u (Icc a b) (b - t))) := by
  have hint := isIntegralCurveOn_phase_of_isRightFreeBoundaryODESol hΩ h
  have hmaps : MapsTo (fun τ : ℝ ↦ b - τ) (Icc 0 (b - a)) (Icc a b) :=
    fun τ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  refine ⟨sub_nonneg.mpr h.lt.le, ?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
  · simp [h.eval_right, h.derivWithin_right]
  · have hphase := hint (b - t) (hmaps ht)
    have hu_d : HasDerivWithinAt u (derivWithin u (Icc a b) (b - t)) (Icc a b) (b - t) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt (b - t) hphase
    have hv_d : HasDerivWithinAt (derivWithin u (Icc a b))
        (Ω (u (b - t)) (derivWithin u (Icc a b) (b - t))) (Icc a b) (b - t) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt (b - t) hphase
    have hsub_d : HasDerivWithinAt (fun τ : ℝ ↦ b - τ) (-1) (Icc 0 (b - a)) t := by
      simpa using ((hasDerivAt_id t).const_sub b).hasDerivWithinAt
    have h1 : HasDerivWithinAt (fun τ ↦ u (b - τ))
        (-derivWithin u (Icc a b) (b - t)) (Icc 0 (b - a)) t := by
      simpa [Function.comp_def] using hu_d.comp t hsub_d hmaps
    have h2 : HasDerivWithinAt (fun τ ↦ -derivWithin u (Icc a b) (b - τ))
        (Ω (u (b - t)) (- -derivWithin u (Icc a b) (b - t))) (Icc 0 (b - a)) t := by
      have h2' := (hv_d.comp t hsub_d hmaps).fun_neg
      simpa [Function.comp_def] using h2'
    exact HasDerivWithinAt.prodMk h1 h2

/-- Pointwise closed-interval derivative formula for the spatial profile $x^* \mapsto \gamma(s^* -
x^*)_1$ induced by a local forward solution $\gamma$ of `backwardPhaseField Ω` on $[0, T]$
($T > 0$). -/
theorem derivWithin_of_isLocalForwardODESol_backward
    {Ω : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {B C T sStar xStar : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsLocalForwardODESol (backwardPhaseField Ω) U (B, -C) T γ)
    (hT : 0 < T) (hx : xStar ∈ Icc (sStar - T) sStar) :
    derivWithin (fun y ↦ (γ (sStar - y)).1) (Icc (sStar - T) sStar) xStar =
      -(γ (sStar - xStar)).2 := by
  have hmaps : MapsTo (fun y : ℝ ↦ sStar - y) (Icc (sStar - T) sStar) (Icc 0 T) :=
    fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h1 : HasDerivWithinAt (fun τ ↦ (γ τ).1) (γ (sStar - xStar)).2 (Icc 0 T)
      (sStar - xStar) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt (sStar - xStar)
      (hγ.hasDerivWithinAt (hmaps hx))
  have hsub_d : HasDerivWithinAt (fun y : ℝ ↦ sStar - y) (-1) (Icc (sStar - T) sStar) xStar := by
    simpa using ((hasDerivAt_id xStar).const_sub sStar).hasDerivWithinAt
  have hd : HasDerivWithinAt (fun y ↦ (γ (sStar - y)).1) (-(γ (sStar - xStar)).2)
      (Icc (sStar - T) sStar) xStar := by
    simpa [Function.comp_def] using h1.comp xStar hsub_d hmaps
  exact hd.derivWithin (uniqueDiffOn_Icc (sub_lt_self sStar hT) xStar hx)

/-- **Backward-to-Spatial ODE Solution Bridge**: any local forward solution $\gamma$ of
`backwardPhaseField Ω` on $[0, T]$ ($T > 0$) with initial state $(B, -C)$ produces a spatial
solution $x^* \mapsto \gamma(s^* - x^*)_1$ of `IsRightFreeBoundaryODESol` on $[s^* - T, s^*]$ for
every terminal abscissa $s^* \in \mathbb{R}$. -/
theorem isRightFreeBoundaryODESol_of_isLocalForwardODESol_backward
    {Ω : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {B C T sStar : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsLocalForwardODESol (backwardPhaseField Ω) U (B, -C) T γ)
    (hT : 0 < T) :
    IsRightFreeBoundaryODESol Ω B C (sStar - T) sStar (fun xStar ↦ (γ (sStar - xStar)).1) := by
  have hmaps : MapsTo (fun y : ℝ ↦ sStar - y) (Icc (sStar - T) sStar) (Icc 0 T) :=
    fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
  refine isRightFreeBoundaryODESol_of_hasDerivWithinAt (u' := fun y ↦ -(γ (sStar - y)).2)
    (sub_lt_self sStar hT) (fun xStar hx ↦ ?_) ?_ (fun xStar hx ↦ ?_) ?_ ?_
  · have h1 : HasDerivWithinAt (fun τ ↦ (γ τ).1) (γ (sStar - xStar)).2 (Icc 0 T)
        (sStar - xStar) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt (sStar - xStar)
        (hγ.hasDerivWithinAt (hmaps hx))
    have hsub_d : HasDerivWithinAt (fun y : ℝ ↦ sStar - y) (-1) (Icc (sStar - T) sStar) xStar := by
      simpa using ((hasDerivAt_id xStar).const_sub sStar).hasDerivWithinAt
    simpa [Function.comp_def] using h1.comp xStar hsub_d hmaps
  · exact (continuous_snd.comp_continuousOn (hγ.continuousOn.comp
      (continuous_const.sub continuous_id).continuousOn hmaps)).neg
  · have ht : sStar - xStar ∈ Ioo 0 T := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h2 : HasDerivAt (fun τ ↦ (γ τ).2)
        (Ω (γ (sStar - xStar)).1 (-(γ (sStar - xStar)).2)) (sStar - xStar) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (sStar - xStar)
        (hγ.hasDerivAt ht)
    have hsub_d : HasDerivAt (fun y : ℝ ↦ sStar - y) (-1) xStar := by
      simpa using (hasDerivAt_id xStar).const_sub sStar
    simpa [Function.comp_def] using (h2.comp xStar hsub_d).fun_neg
  · simp [hγ.apply_zero]
  · simp [hγ.apply_zero]

/-- **Backward Shift Uniqueness**: when `Function.uncurry Ω` is locally Lipschitz on
$\mathbb{R} \times \mathbb{R}$, any two auxiliary backward IVP solutions from $s_1^*$ and $s_2^*$
with the same terminal Cauchy data $(B, C)$ agree in value and derivative at equal backward
distances $t \in [0, \min(s_1^* - x_{0,1}^*, s_2^* - x_{0,2}^*)]$. -/
theorem auxBackwardIVPSol_shift_eq
    {Ω : ℝ → ℝ → ℝ} {B C sStar₁ x0Star₁ sStar₂ x0Star₂ t : ℝ} {uStar₁ uStar₂ : ℝ → ℝ}
    (hΩ : ∀ p : ℝ × ℝ, ∃ r > 0, ∃ K, LipschitzOnWith K (Function.uncurry Ω) (Metric.ball p r))
    (h₁ : IsAuxBackwardIVPSol Ω B C sStar₁ x0Star₁ uStar₁)
    (h₂ : IsAuxBackwardIVPSol Ω B C sStar₂ x0Star₂ uStar₂)
    (ht : t ∈ Icc 0 (min (sStar₁ - x0Star₁) (sStar₂ - x0Star₂))) :
    uStar₁ (sStar₁ - t) = uStar₂ (sStar₂ - t) ∧
      derivWithin uStar₁ (Icc x0Star₁ sStar₁) (sStar₁ - t) =
        derivWithin uStar₂ (Icc x0Star₂ sStar₂) (sStar₂ - t) := by
  have hΩ_cont : Continuous (Function.uncurry Ω) :=
    (locallyLipschitz_uncurry_iff.mpr hΩ).continuous
  have hlip : LocallyLipschitzOn univ (backwardPhaseField Ω) :=
    (locallyLipschitz_backwardPhaseField hΩ).locallyLipschitzOn
  have hsol₁ := isLocalForwardODESol_backward_of_isRightFreeBoundaryODESol hΩ_cont
    (isAuxBackwardIVPSol_iff.mp h₁)
  have hsol₂ := isLocalForwardODESol_backward_of_isRightFreeBoundaryODESol hΩ_cont
    (isAuxBackwardIVPSol_iff.mp h₂)
  have heq := ODE.eqOn_Icc_min_of_locallyLipschitzOn hlip hsol₁ hsol₂ ht
  exact ⟨congr_arg Prod.fst heq, neg_inj.mp (congr_arg Prod.snd heq)⟩

/-- **Independence of the Chosen Terminal Abscissa $s^*$**: when `Function.uncurry Ω` is locally
Lipschitz on $\mathbb{R} \times \mathbb{R}$ and $x_{0,1}^*$, $x_{0,2}^*$ are the first backward
event-locator roots from $s_1^*$ and $s_2^*$, the reconstructed free boundaries $s = s_i^* -
x_{0,i}^*$ are identical and the reconstructed profiles coincide on $[0, s]$. -/
theorem ntmReconstruct_independent_of_sStar
    {Ω : ℝ → ℝ → ℝ} {A₁ A₂ A₃ B C sStar₁ x0Star₁ sStar₂ x0Star₂ : ℝ}
    {uStar₁ uStar₂ : ℝ → ℝ}
    (hΩ : ∀ p : ℝ × ℝ, ∃ r > 0, ∃ K, LipschitzOnWith K (Function.uncurry Ω) (Metric.ball p r))
    (h₁ : IsAuxBackwardIVPSol Ω B C sStar₁ x0Star₁ uStar₁)
    (h₂ : IsAuxBackwardIVPSol Ω B C sStar₂ x0Star₂ uStar₂)
    (hev₁ : leftBoundaryEval A₁ A₂ (uStar₁ x0Star₁)
      (derivWithin uStar₁ (Icc x0Star₁ sStar₁) x0Star₁) = A₃)
    (hfirst₁ : ∀ x ∈ Ioc x0Star₁ sStar₁,
      leftBoundaryEval A₁ A₂ (uStar₁ x) (derivWithin uStar₁ (Icc x0Star₁ sStar₁) x) ≠ A₃)
    (hev₂ : leftBoundaryEval A₁ A₂ (uStar₂ x0Star₂)
      (derivWithin uStar₂ (Icc x0Star₂ sStar₂) x0Star₂) = A₃)
    (hfirst₂ : ∀ x ∈ Ioc x0Star₂ sStar₂,
      leftBoundaryEval A₁ A₂ (uStar₂ x) (derivWithin uStar₂ (Icc x0Star₂ sStar₂) x) ≠ A₃) :
    ntmFreeBoundary sStar₁ x0Star₁ = ntmFreeBoundary sStar₂ x0Star₂ ∧
      EqOn (ntmReconstructProfile x0Star₁ uStar₁) (ntmReconstructProfile x0Star₂ uStar₂)
        (Icc 0 (ntmFreeBoundary sStar₁ x0Star₁)) := by
  have hT₁ : 0 < sStar₁ - x0Star₁ := sub_pos.mpr (isAuxBackwardIVPSol_iff.mp h₁).lt
  have hT₂ : 0 < sStar₂ - x0Star₂ := sub_pos.mpr (isAuxBackwardIVPSol_iff.mp h₂).lt
  have hT_eq : sStar₁ - x0Star₁ = sStar₂ - x0Star₂ := by
    rcases lt_trichotomy (sStar₁ - x0Star₁) (sStar₂ - x0Star₂) with hlt | heq | hgt
    · exfalso
      have ht : sStar₁ - x0Star₁ ∈ Icc 0 (min (sStar₁ - x0Star₁) (sStar₂ - x0Star₂)) :=
        ⟨hT₁.le, le_min le_rfl hlt.le⟩
      obtain ⟨hu_eq, hd_eq⟩ := auxBackwardIVPSol_shift_eq hΩ h₁ h₂ ht
      rw [sub_sub_cancel] at hu_eq hd_eq
      have hx₂ : sStar₂ - (sStar₁ - x0Star₁) ∈ Ioc x0Star₂ sStar₂ :=
        ⟨by linarith, by linarith⟩
      apply hfirst₂ (sStar₂ - (sStar₁ - x0Star₁)) hx₂
      rw [← hu_eq, ← hd_eq, hev₁]
    · exact heq
    · exfalso
      have ht : sStar₂ - x0Star₂ ∈ Icc 0 (min (sStar₁ - x0Star₁) (sStar₂ - x0Star₂)) :=
        ⟨hT₂.le, le_min hgt.le le_rfl⟩
      obtain ⟨hu_eq, hd_eq⟩ := auxBackwardIVPSol_shift_eq hΩ h₁ h₂ ht
      rw [sub_sub_cancel] at hu_eq hd_eq
      have hx₁ : sStar₁ - (sStar₂ - x0Star₂) ∈ Ioc x0Star₁ sStar₁ :=
        ⟨by linarith, by linarith⟩
      apply hfirst₁ (sStar₁ - (sStar₂ - x0Star₂)) hx₁
      rw [hu_eq, hd_eq, hev₂]
  refine ⟨hT_eq, fun x hx ↦ ?_⟩
  rw [ntmFreeBoundary_apply] at hx
  have ht : sStar₁ - x0Star₁ - x ∈ Icc 0 (min (sStar₁ - x0Star₁) (sStar₂ - x0Star₂)) :=
    ⟨by linarith [hx.2], le_min (by linarith [hx.1]) (by linarith [hx.1, hT_eq])⟩
  obtain ⟨hu_eq, _⟩ := auxBackwardIVPSol_shift_eq hΩ h₁ h₂ ht
  have hs₁ : sStar₁ - (sStar₁ - x0Star₁ - x) = x + x0Star₁ := by ring
  have hs₂ : sStar₂ - (sStar₁ - x0Star₁ - x) = x + x0Star₂ := by linarith
  rw [ntmReconstructProfile_apply, ntmReconstructProfile_apply, ← hs₁, ← hs₂]
  exact hu_eq

/-! ## 5. Concrete Intended-Domain Sanity Witnesses -/

/-- Constant-acceleration right-hand side $\Omega(u, v) = 2$ used as an explicit closed-form
benchmark for the non-iterative transformation method. -/
def constAccelOmega : ℝ → ℝ → ℝ :=
  fun _ _ ↦ 2

@[simp, grind =]
lemma constAccelOmega_apply (u v : ℝ) :
    constAccelOmega u v = 2 :=
  rfl

/-- Closed-form auxiliary IVP profile $u^*(x^*) = (x^* - s^*)^2$ satisfying $u'' = 2$ with
$u^*(s^*) = 0$ and $\frac{\mathrm{d}u^*}{\mathrm{d}x^*}(s^*) = 0$. -/
def constAccelAuxProfile (sStar xStar : ℝ) : ℝ :=
  (xStar - sStar) ^ 2

@[simp, grind =]
lemma constAccelAuxProfile_apply (sStar xStar : ℝ) :
    constAccelAuxProfile sStar xStar = (xStar - sStar) ^ 2 :=
  rfl

/-- For every terminal abscissa $s^* \in \mathbb{R}$, $u^*(x^*) = (x^* - s^*)^2$ solves the
auxiliary backward IVP on $[s^* - 1, s^*]$ with $B = C = 0$ and hits the Dirichlet left-boundary
event $u^*(s^* - 1) = 1$ as the unique first backward root on $(s^* - 1, s^*]$. -/
theorem isAuxBackwardIVPSol_constAccel (sStar : ℝ) :
    IsAuxBackwardIVPSol constAccelOmega 0 0 sStar (sStar - 1) (constAccelAuxProfile sStar) ∧
      leftBoundaryEval 1 0 (constAccelAuxProfile sStar (sStar - 1))
        (derivWithin (constAccelAuxProfile sStar) (Icc (sStar - 1) sStar) (sStar - 1)) = 1 ∧
      ∀ x ∈ Ioc (sStar - 1) sStar,
        leftBoundaryEval 1 0 (constAccelAuxProfile sStar x)
          (derivWithin (constAccelAuxProfile sStar) (Icc (sStar - 1) sStar) x) ≠ 1 := by
  have hu : ∀ x : ℝ, HasDerivAt (constAccelAuxProfile sStar) (2 * (x - sStar)) x := fun x ↦ by
    rw [funext (constAccelAuxProfile_apply sStar)]
    simpa [pow_one] using ((hasDerivAt_id x).sub_const sStar).fun_pow 2
  have hu'' : ∀ x : ℝ, HasDerivAt (fun y ↦ 2 * (y - sStar)) 2 x := fun x ↦ by
    simpa using ((hasDerivAt_id x).sub_const sStar).const_mul 2
  refine ⟨isAuxBackwardIVPSol_iff.mpr
    (isRightFreeBoundaryODESol_of_hasDerivAt (by linarith) (fun x _ ↦ hu x)
      ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn)
      (fun x _ ↦ hu'' x) (by simp) (by simp)), ?_, ?_⟩
  · simp [constAccelAuxProfile_apply]
  · intro x hx heq
    simp only [leftBoundaryEval_apply, one_mul, zero_mul, add_zero,
      constAccelAuxProfile_apply] at heq
    have hlt : x - sStar > -1 := by linarith [hx.1]
    have hle : x - sStar ≤ 0 := by linarith [hx.2]
    nlinarith

/-- Non-vacuous end-to-end verification: reconstructing from `constAccelAuxProfile sStar` at any
$s^* \in \mathbb{R}$ yields free boundary $s = 1$, profile $u(x) = (x - 1)^2$ solving
`IsSecondOrderFreeBVPSol constAccelOmega 1 0 1 0 0 1`, initial slope $u'(0) = -2$, and full
$s^*$-independence across arbitrary terminal abscissae $s_1^*, s_2^* \in \mathbb{R}$. -/
theorem isSecondOrderFreeBVPSol_constAccel (sStar₁ sStar₂ : ℝ) :
    ntmFreeBoundary sStar₁ (sStar₁ - 1) = 1 ∧
      IsSecondOrderFreeBVPSol constAccelOmega 1 0 1 0 0 1 (fun x ↦ (x - 1) ^ 2) ∧
      derivWithin (ntmReconstructProfile (sStar₁ - 1) (constAccelAuxProfile sStar₁))
        (Icc 0 1) 0 = -2 ∧
      EqOn (ntmReconstructProfile (sStar₁ - 1) (constAccelAuxProfile sStar₁))
        (ntmReconstructProfile (sStar₂ - 1) (constAccelAuxProfile sStar₂)) (Icc 0 1) := by
  obtain ⟨haux₁, hev₁, hfirst₁⟩ := isAuxBackwardIVPSol_constAccel sStar₁
  obtain ⟨haux₂, hev₂, hfirst₂⟩ := isAuxBackwardIVPSol_constAccel sStar₂
  have hfb₁ : ntmFreeBoundary sStar₁ (sStar₁ - 1) = 1 := by simp
  have hprof₁ : ntmReconstructProfile (sStar₁ - 1) (constAccelAuxProfile sStar₁) =
      fun x ↦ (x - 1) ^ 2 := by
    ext x
    simp only [ntmReconstructProfile_apply, constAccelAuxProfile_apply]
    ring
  have hsol : IsSecondOrderFreeBVPSol constAccelOmega 1 0 1 0 0 1 (fun x ↦ (x - 1) ^ 2) := by
    have hrec := isSecondOrderFreeBVPSol_ntmReconstruct haux₁ hev₁
    rwa [hfb₁, hprof₁] at hrec
  have hslope : derivWithin (fun x : ℝ ↦ (x - 1) ^ 2) (Icc 0 1) 0 = -2 := by
    have hd : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2) (2 * ((0 : ℝ) - 1)) 0 := by
      simpa [pow_one] using ((hasDerivAt_id (0 : ℝ)).sub_const 1).fun_pow 2
    rw [derivWithin_Icc_eq_deriv_of_differentiableAt zero_lt_one ⟨le_rfl, zero_le_one⟩
      hd.differentiableAt, hd.deriv]
    ring
  have hΩ_lip : ∀ p : ℝ × ℝ, ∃ r > 0, ∃ K,
      LipschitzOnWith K (Function.uncurry constAccelOmega) (Metric.ball p r) :=
    fun p ↦ ⟨1, zero_lt_one, 0,
      (LipschitzWith.const (2 : ℝ)).lipschitzOnWith⟩
  obtain ⟨_, hindep⟩ := ntmReconstruct_independent_of_sStar hΩ_lip haux₁ haux₂
    hev₁ hfirst₁ hev₂ hfirst₂
  rw [hfb₁] at hindep
  exact ⟨hfb₁, hsol, hprof₁ ▸ hslope, hindep⟩

/-- Sharpness witness: stopping backward integration at $x_0^* = s^* - 2$ (where $u^*(x_0^*) = 4 \ne
1$) violates the left boundary condition, so the reconstructed profile does not solve
`IsSecondOrderFreeBVPSol constAccelOmega 1 0 1 0 0 2`. -/
theorem not_isSecondOrderFreeBVPSol_constAccel_wrong_root (sStar : ℝ) :
    ¬ IsSecondOrderFreeBVPSol constAccelOmega 1 0 1 0 0
      (ntmFreeBoundary sStar (sStar - 2))
      (ntmReconstructProfile (sStar - 2) (constAccelAuxProfile sStar)) := by
  intro hsol
  have hleft := hsol.left_boundary
  simp only [leftBoundaryEval_apply, one_mul, zero_mul, add_zero,
    ntmReconstructProfile_apply, constAccelAuxProfile_apply] at hleft
  norm_num at hleft

end Papers.arxiv_2003_05485
