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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2003_05485.TransformationMethod

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Linear-Interpolation Event Locator and Quadratic Secant Error Bounds

This module formalizes the secant event locator of Section 2 of Riccardo Fazio and Salvatore Iacono,
*"A Non-Iterative Transformation Method for a Class of Free Boundary Value Problems Governed by
ODEs"* (`arXiv:2003.05485v1`), under standard Lean axioms.

When integrating the auxiliary backward initial value problem from $s^*$ with constant step size
$\Delta x^* < 0$ across mesh points $x_k^* = s^* + k \Delta x^*$, a sign change of the boundary
residual $E(x^*) - A_3 = A_1 u^*(x^*) + A_2 \frac{\mathrm{d}u^*}{\mathrm{d}x^*}(x^*) - A_3$
between $x_{k-1}^*$ and $x_k^*$ triggers a single reduced final step
$$\Delta x_0^* = \Delta x^* \frac{A_3 - E(x_{k-1}^*)}{E(x_k^*) - E(x_{k-1}^*)}$$
repeated from $x_{k-1}^*$. We prove strict step-size reduction $|\Delta x_0^*| < |\Delta x^*|$ in
both crossing cases, reconcile signed versus positive-magnitude step conventions, and establish
sharp quadratic $O(|\Delta x^*|^2)$ secant error bounds on $C^2$ trajectories. For the coupled
autonomous RK4 + event-locator convergence theorem, see
`Papers.arxiv_2003_05485.RK4EventLocatorConvergence`. For notes on the sign and subscript
convention in the prose event-locator abscissa (`eventLiteralSubPoint_counterexample`), see
`README.md`.

## Main declarations

* **Linear-interpolation event locator, strict bracketing, and step reduction**:
  `eventStepFraction`, `eventLastStep`, `strictBracket_iff_mul_neg`, `ne_of_strictBracket`,
  `eventStepFraction_mem_Ioo_of_lt_lt`, `eventStepFraction_mem_Ioo_of_gt_gt`,
  `eventStepFraction_mem_Ioo_of_strictBracket`, `eventStepFraction_mem_Icc_of_bracket`,
  `abs_eventLastStep_lt_abs`, `abs_eventLastStep_le_abs`, `eventLastStep_mem_Ioo_of_neg`,
  `eventLastStep_mem_Icc_of_nonpos`.
* **Uniform backward mesh, secant interpolation, and sign-convention reconciliation**:
  `eventMeshPoint`, `eventLocatedPoint`, `eventLiteralSubPoint`, `secantInterpolant`,
  `secantInterpolant_eventLocatedPoint`, `affine_eval_eventLocatedPoint`,
  `eventLocatedPoint_mem_Ioo_of_neg`, `eventLocatedPoint_neg_step_eq_sub`,
  `eventLiteralSubPoint_pos_step_lt_xCurr`, `eventLiteralSubPoint_signed_eq_reflected`,
  `eventLiteralSubPoint_counterexample`.
* **Quadratic $O(|\Delta x^*|^2)$ secant event-locator error along $C^2$ profiles**:
  `abs_sub_secantInterpolant_le`, `abs_eval_eventLocatedPoint_sub_le`,
  `abs_eventLocatedPoint_sub_root_le`, `contDiffOn_two_secant_eventLocator_error`.

## Source correspondence

* `FazioNTMFree2019.tex`, Section 2 (lines 140–168) and
  `TAB1.tex`–`TAB3.tex`:
  * `\label{eq:evloc1}`, `\label{eq:evloc2}`, `\label{eq:evloc3}`, `\label{eq:evloc4}`:
    `eventStepFraction`, `eventLastStep`, `eventStepFraction_mem_Ioo_of_lt_lt`,
    `eventStepFraction_mem_Ioo_of_gt_gt`, `abs_eventLastStep_lt_abs`,
    `eventLastStep_mem_Ioo_of_neg`.
  * Lines 154–157 linear-interpolation abscissa and secant error:
    `eventMeshPoint`, `eventLocatedPoint`, `abs_eval_eventLocatedPoint_sub_le`,
    `abs_eventLocatedPoint_sub_root_le`, `contDiffOn_two_secant_eventLocator_error`.
-/

@[expose] public section

open Function Set
open scoped ContDiff

namespace Papers.arxiv_2003_05485

/-! ## 1. Secant Event-Locator Step, Strict Bracketing, and Sign-Convention Analysis -/

/-- Secant interpolation fraction $\theta = \frac{A_3 - e_{\mathrm{prev}}}{e_{\mathrm{curr}} -
e_{\mathrm{prev}}}$ determining the relative position of $A_3$ between $e_{\mathrm{prev}}$ and
$e_{\mathrm{curr}}$. -/
noncomputable def eventStepFraction (A₃ ePrev eCurr : ℝ) : ℝ :=
  (A₃ - ePrev) / (eCurr - ePrev)

/-- Defining equation for `eventStepFraction`. -/
theorem eventStepFraction_def (A₃ ePrev eCurr : ℝ) :
    eventStepFraction A₃ ePrev eCurr = (A₃ - ePrev) / (eCurr - ePrev) := rfl

@[simp, grind =]
lemma eventStepFraction_apply (A₃ ePrev eCurr : ℝ) :
    eventStepFraction A₃ ePrev eCurr = (A₃ - ePrev) / (eCurr - ePrev) := rfl

/-- Explicit expansion of `eventStepFraction` applied to `leftBoundaryEval`. -/
theorem eventStepFraction_leftBoundaryEval (A₁ A₂ A₃ uPrev vPrev uCurr vCurr : ℝ) :
    eventStepFraction A₃ (leftBoundaryEval A₁ A₂ uPrev vPrev)
        (leftBoundaryEval A₁ A₂ uCurr vCurr) =
      (A₃ - A₁ * uPrev - A₂ * vPrev) /
        (A₁ * uCurr + A₂ * vCurr - A₁ * uPrev - A₂ * vPrev) := by
  simp only [eventStepFraction_apply, leftBoundaryEval_apply]; ring_nf

/-- Simultaneously negating $A_3$, $e_{\mathrm{prev}}$, and $e_{\mathrm{curr}}$ leaves
`eventStepFraction` unchanged. -/
theorem eventStepFraction_neg (A₃ ePrev eCurr : ℝ) :
    eventStepFraction (-A₃) (-ePrev) (-eCurr) = eventStepFraction A₃ ePrev eCurr := by
  simp only [eventStepFraction_apply]
  rw [show -A₃ - -ePrev = -(A₃ - ePrev) by ring,
    show -eCurr - -ePrev = -(eCurr - ePrev) by ring, neg_div_neg_eq]

/-- Reduced final step size $\Delta x_0^* = \Delta x^* \cdot \theta$ obtained by scaling the nominal
step $\Delta x^*$ by `eventStepFraction`. -/
noncomputable def eventLastStep (dxStar A₃ ePrev eCurr : ℝ) : ℝ :=
  dxStar * eventStepFraction A₃ ePrev eCurr

/-- Defining equation for `eventLastStep`. -/
theorem eventLastStep_def (dxStar A₃ ePrev eCurr : ℝ) :
    eventLastStep dxStar A₃ ePrev eCurr = dxStar * eventStepFraction A₃ ePrev eCurr := rfl

@[simp, grind =]
lemma eventLastStep_apply (dxStar A₃ ePrev eCurr : ℝ) :
    eventLastStep dxStar A₃ ePrev eCurr = dxStar * eventStepFraction A₃ ePrev eCurr := rfl

/-- Negating $(A_3, e_{\mathrm{prev}}, e_{\mathrm{curr}})$ preserves `eventLastStep`. -/
theorem eventLastStep_neg (dxStar A₃ ePrev eCurr : ℝ) :
    eventLastStep dxStar (-A₃) (-ePrev) (-eCurr) = eventLastStep dxStar A₃ ePrev eCurr := by
  rw [eventLastStep_def, eventLastStep_def, eventStepFraction_neg]

/-- Equivalence between strict two-sided bracketing of $A_3$ by
$(e_{\mathrm{prev}}, e_{\mathrm{curr}})$ and $(e_{\mathrm{prev}} - A_3)(e_{\mathrm{curr}} - A_3) <
0$. -/
theorem strictBracket_iff_mul_neg {A₃ ePrev eCurr : ℝ} :
    ((ePrev < A₃ ∧ A₃ < eCurr) ∨ (eCurr < A₃ ∧ A₃ < ePrev)) ↔
      (ePrev - A₃) * (eCurr - A₃) < 0 := by
  rw [mul_neg_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by linarith, by linarith⟩)
      (fun ⟨h1, h2⟩ ↦ Or.inl ⟨by linarith, by linarith⟩),
    fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by linarith, by linarith⟩)
      (fun ⟨h1, h2⟩ ↦ Or.inl ⟨by linarith, by linarith⟩)⟩

/-- Any strict sign bracket around $A_3$ guarantees $e_{\mathrm{prev}} \ne e_{\mathrm{curr}}$. -/
theorem ne_of_strictBracket {A₃ ePrev eCurr : ℝ}
    (hbr : (ePrev < A₃ ∧ A₃ < eCurr) ∨ (eCurr < A₃ ∧ A₃ < ePrev)) :
    ePrev ≠ eCurr := by
  rcases hbr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

/-- Upward-crossing strict bound: if $e_{\mathrm{prev}} < A_3 < e_{\mathrm{curr}}$, then
`eventStepFraction A₃ ePrev eCurr ∈ (0, 1)`. -/
theorem eventStepFraction_mem_Ioo_of_lt_lt {A₃ ePrev eCurr : ℝ}
    (hPrev : ePrev < A₃) (hCurr : A₃ < eCurr) :
    eventStepFraction A₃ ePrev eCurr ∈ Ioo 0 1 := by
  rw [eventStepFraction_apply, mem_Ioo]
  have hden : 0 < eCurr - ePrev := by linarith
  exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Downward-crossing strict bound: if $e_{\mathrm{curr}} < A_3 < e_{\mathrm{prev}}$, then
`eventStepFraction A₃ ePrev eCurr ∈ (0, 1)`. -/
theorem eventStepFraction_mem_Ioo_of_gt_gt {A₃ ePrev eCurr : ℝ}
    (hCurr : eCurr < A₃) (hPrev : A₃ < ePrev) :
    eventStepFraction A₃ ePrev eCurr ∈ Ioo 0 1 := by
  rw [← eventStepFraction_neg]
  exact eventStepFraction_mem_Ioo_of_lt_lt (neg_lt_neg hPrev) (neg_lt_neg hCurr)

/-- Unified strict-bracket bound: in either strict sign-change case around $A_3$,
`eventStepFraction A₃ ePrev eCurr ∈ (0, 1)`. -/
theorem eventStepFraction_mem_Ioo_of_strictBracket {A₃ ePrev eCurr : ℝ}
    (hbr : (ePrev < A₃ ∧ A₃ < eCurr) ∨ (eCurr < A₃ ∧ A₃ < ePrev)) :
    eventStepFraction A₃ ePrev eCurr ∈ Ioo 0 1 :=
  hbr.elim (fun ⟨h1, h2⟩ ↦ eventStepFraction_mem_Ioo_of_lt_lt h1 h2)
    (fun ⟨h1, h2⟩ ↦ eventStepFraction_mem_Ioo_of_gt_gt h1 h2)

/-- Non-strict bracket bound: if $e_{\mathrm{prev}} \ne e_{\mathrm{curr}}$ and $A_3$ lies between
$e_{\mathrm{prev}}$ and $e_{\mathrm{curr}}$, then `eventStepFraction A₃ ePrev eCurr ∈ [0, 1]`. -/
theorem eventStepFraction_mem_Icc_of_bracket {A₃ ePrev eCurr : ℝ}
    (hne : ePrev ≠ eCurr)
    (hbr : (ePrev ≤ A₃ ∧ A₃ ≤ eCurr) ∨ (eCurr ≤ A₃ ∧ A₃ ≤ ePrev)) :
    eventStepFraction A₃ ePrev eCurr ∈ Icc 0 1 := by
  rcases hbr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hden : 0 < eCurr - ePrev := sub_pos.mpr (lt_of_le_of_ne (h1.trans h2) hne)
    rw [eventStepFraction_apply, mem_Icc]
    exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
  · have hden : 0 < ePrev - eCurr := sub_pos.mpr (lt_of_le_of_ne (h1.trans h2) hne.symm)
    rw [eventStepFraction_apply, ← neg_sub ePrev A₃, ← neg_sub ePrev eCurr, neg_div_neg_eq, mem_Icc]
    exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- **Strict Step-Size Reduction**: for every $\Delta x^* \ne 0$, in both upward and downward strict
crossing cases the reduced final step satisfies $|\Delta x_0^*| < |\Delta x^*|$. -/
theorem abs_eventLastStep_lt_abs {dxStar A₃ ePrev eCurr : ℝ}
    (hdx : dxStar ≠ 0)
    (hbr : (ePrev < A₃ ∧ A₃ < eCurr) ∨ (eCurr < A₃ ∧ A₃ < ePrev)) :
    |eventLastStep dxStar A₃ ePrev eCurr| < |dxStar| := by
  obtain ⟨h0, h1⟩ := eventStepFraction_mem_Ioo_of_strictBracket hbr
  rw [eventLastStep_apply, abs_mul, abs_of_pos h0]
  exact mul_lt_of_lt_one_right (abs_pos.mpr hdx) h1

/-- Non-strict step-size bound $|\Delta x_0^*| \le |\Delta x^*|$ under non-strict bracketing with
$e_{\mathrm{prev}} \ne e_{\mathrm{curr}}$. -/
theorem abs_eventLastStep_le_abs {dxStar A₃ ePrev eCurr : ℝ}
    (hne : ePrev ≠ eCurr)
    (hbr : (ePrev ≤ A₃ ∧ A₃ ≤ eCurr) ∨ (eCurr ≤ A₃ ∧ A₃ ≤ ePrev)) :
    |eventLastStep dxStar A₃ ePrev eCurr| ≤ |dxStar| := by
  obtain ⟨h0, h1⟩ := eventStepFraction_mem_Icc_of_bracket hne hbr
  rw [eventLastStep_apply, abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg dxStar) h1

/-- Signed backward step-size bound: when $\Delta x^* < 0$ and a strict crossing occurs,
$\Delta x^* < \Delta x_0^* < 0$. -/
theorem eventLastStep_mem_Ioo_of_neg {dxStar A₃ ePrev eCurr : ℝ}
    (hdx : dxStar < 0)
    (hbr : (ePrev < A₃ ∧ A₃ < eCurr) ∨ (eCurr < A₃ ∧ A₃ < ePrev)) :
    eventLastStep dxStar A₃ ePrev eCurr ∈ Ioo dxStar 0 := by
  obtain ⟨h0, h1⟩ := eventStepFraction_mem_Ioo_of_strictBracket hbr
  rw [eventLastStep_apply, mem_Ioo]
  exact ⟨by nlinarith, mul_neg_of_neg_of_pos hdx h0⟩

/-- Non-strict signed backward step-size bound: when $\Delta x^* \le 0$, $e_{\mathrm{prev}} \ne
e_{\mathrm{curr}}$, and non-strict bracketing holds, $\Delta x_0^* \in [\Delta x^*, 0]$. -/
theorem eventLastStep_mem_Icc_of_nonpos {dxStar A₃ ePrev eCurr : ℝ}
    (hdx : dxStar ≤ 0) (hne : ePrev ≠ eCurr)
    (hbr : (ePrev ≤ A₃ ∧ A₃ ≤ eCurr) ∨ (eCurr ≤ A₃ ∧ A₃ ≤ ePrev)) :
    eventLastStep dxStar A₃ ePrev eCurr ∈ Icc dxStar 0 := by
  obtain ⟨h0, h1⟩ := eventStepFraction_mem_Icc_of_bracket hne hbr
  rw [eventLastStep_apply, mem_Icc]
  exact ⟨by nlinarith, mul_nonpos_of_nonpos_of_nonneg hdx h0⟩

/-- Uniform backward mesh point $x_k^* = s^* + k \Delta x^*$ at step index $k \in \mathbb{N}$. -/
def eventMeshPoint (sStar dxStar : ℝ) (k : ℕ) : ℝ :=
  sStar + (k : ℝ) * dxStar

/-- Defining equation for `eventMeshPoint`. -/
theorem eventMeshPoint_def (sStar dxStar : ℝ) (k : ℕ) :
    eventMeshPoint sStar dxStar k = sStar + (k : ℝ) * dxStar := rfl

@[simp, grind =]
lemma eventMeshPoint_apply (sStar dxStar : ℝ) (k : ℕ) :
    eventMeshPoint sStar dxStar k = sStar + (k : ℝ) * dxStar := rfl

/-- At step index $k = 0$, `eventMeshPoint` equals $s^*$. -/
theorem eventMeshPoint_zero (sStar dxStar : ℝ) :
    eventMeshPoint sStar dxStar 0 = sStar := by simp

/-- One-step recurrence $x_{k+1}^* = x_k^* + \Delta x^*$ for `eventMeshPoint`. -/
theorem eventMeshPoint_succ (sStar dxStar : ℝ) (k : ℕ) :
    eventMeshPoint sStar dxStar (k + 1) = eventMeshPoint sStar dxStar k + dxStar := by
  simp only [eventMeshPoint_apply, Nat.cast_add, Nat.cast_one]; ring

/-- Linear-interpolation event abscissa $x_{\mathrm{prev}} + \Delta x_0^*$ obtained by advancing
from $x_{\mathrm{prev}} = x_{k-1}^*$ by `eventLastStep dxStar A₃ ePrev eCurr`. -/
noncomputable def eventLocatedPoint (xPrev dxStar A₃ ePrev eCurr : ℝ) : ℝ :=
  xPrev + eventLastStep dxStar A₃ ePrev eCurr

/-- Defining equation for `eventLocatedPoint`. -/
theorem eventLocatedPoint_def (xPrev dxStar A₃ ePrev eCurr : ℝ) :
    eventLocatedPoint xPrev dxStar A₃ ePrev eCurr =
      xPrev + eventLastStep dxStar A₃ ePrev eCurr := rfl

@[simp, grind =]
lemma eventLocatedPoint_apply (xPrev dxStar A₃ ePrev eCurr : ℝ) :
    eventLocatedPoint xPrev dxStar A₃ ePrev eCurr =
      xPrev + dxStar * ((A₃ - ePrev) / (eCurr - ePrev)) := rfl

/-- Negating $(A_3, e_{\mathrm{prev}}, e_{\mathrm{curr}})$ leaves `eventLocatedPoint` invariant. -/
theorem eventLocatedPoint_neg (xPrev dxStar A₃ ePrev eCurr : ℝ) :
    eventLocatedPoint xPrev dxStar (-A₃) (-ePrev) (-eCurr) =
      eventLocatedPoint xPrev dxStar A₃ ePrev eCurr := by
  rw [eventLocatedPoint_def, eventLocatedPoint_def, eventLastStep_neg]

/-- Literal difference expression $x_{\mathrm{curr}} - \Delta x_0^*$ subtracting `eventLastStep`
from the post-crossing mesh point $x_{\mathrm{curr}} = x_k^*$. -/
noncomputable def eventLiteralSubPoint (xCurr dxStar A₃ ePrev eCurr : ℝ) : ℝ :=
  xCurr - eventLastStep dxStar A₃ ePrev eCurr

/-- Defining equation for `eventLiteralSubPoint`. -/
theorem eventLiteralSubPoint_def (xCurr dxStar A₃ ePrev eCurr : ℝ) :
    eventLiteralSubPoint xCurr dxStar A₃ ePrev eCurr =
      xCurr - eventLastStep dxStar A₃ ePrev eCurr := rfl

@[simp, grind =]
lemma eventLiteralSubPoint_apply (xCurr dxStar A₃ ePrev eCurr : ℝ) :
    eventLiteralSubPoint xCurr dxStar A₃ ePrev eCurr =
      xCurr - dxStar * ((A₃ - ePrev) / (eCurr - ePrev)) := rfl

/-- Unique affine secant interpolant passing through $(x_{\mathrm{prev}}, e_{\mathrm{prev}})$ and
$(x_{\mathrm{prev}} + \Delta x^*, e_{\mathrm{curr}})$ when $\Delta x^* \ne 0$. -/
noncomputable def secantInterpolant (xPrev dxStar ePrev eCurr x : ℝ) : ℝ :=
  ePrev + ((x - xPrev) / dxStar) * (eCurr - ePrev)

/-- Defining equation for `secantInterpolant`. -/
theorem secantInterpolant_def (xPrev dxStar ePrev eCurr x : ℝ) :
    secantInterpolant xPrev dxStar ePrev eCurr x =
      ePrev + ((x - xPrev) / dxStar) * (eCurr - ePrev) := rfl

@[simp, grind =]
lemma secantInterpolant_apply (xPrev dxStar ePrev eCurr x : ℝ) :
    secantInterpolant xPrev dxStar ePrev eCurr x =
      ePrev + ((x - xPrev) / dxStar) * (eCurr - ePrev) := rfl

/-- `secantInterpolant` evaluates to $e_{\mathrm{prev}}$ at $x_{\mathrm{prev}}$. -/
theorem secantInterpolant_xPrev (xPrev dxStar ePrev eCurr : ℝ) :
    secantInterpolant xPrev dxStar ePrev eCurr xPrev = ePrev := by simp

/-- `secantInterpolant` evaluates to $e_{\mathrm{curr}}$ at $x_{\mathrm{prev}} + \Delta x^*$ when
$\Delta x^* \ne 0$. -/
theorem secantInterpolant_xCurr {xPrev dxStar ePrev eCurr : ℝ} (hdx : dxStar ≠ 0) :
    secantInterpolant xPrev dxStar ePrev eCurr (xPrev + dxStar) = eCurr := by
  simp only [secantInterpolant_apply, add_sub_cancel_left, div_self hdx, one_mul]; ring

/-- **Exact Secant Root Property**: for $\Delta x^* \ne 0$ and $e_{\mathrm{prev}} \ne
e_{\mathrm{curr}}$, `secantInterpolant` evaluated at `eventLocatedPoint` equals $A_3$ identically.
-/
theorem secantInterpolant_eventLocatedPoint {xPrev dxStar A₃ ePrev eCurr : ℝ}
    (hdx : dxStar ≠ 0) (hne : ePrev ≠ eCurr) :
    secantInterpolant xPrev dxStar ePrev eCurr
        (eventLocatedPoint xPrev dxStar A₃ ePrev eCurr) = A₃ := by
  have hden : eCurr - ePrev ≠ 0 := sub_ne_zero.mpr hne.symm
  simp only [secantInterpolant_apply, eventLocatedPoint_apply, add_sub_cancel_left]
  rw [mul_div_cancel_left₀ _ hdx, div_mul_cancel₀ _ hden]; ring

/-- **Exactness on Affine Boundary Functionals**: for every non-constant affine function
$E(x) = m x + c$ ($m \ne 0$) and $\Delta x^* \ne 0$, `eventLocatedPoint` recovers the exact root. -/
theorem affine_eval_eventLocatedPoint {m c xPrev dxStar A₃ : ℝ}
    (hm : m ≠ 0) (hdx : dxStar ≠ 0) :
    m * eventLocatedPoint xPrev dxStar A₃ (m * xPrev + c) (m * (xPrev + dxStar) + c) + c = A₃ := by
  have hdiff : (m * (xPrev + dxStar) + c) - (m * xPrev + c) = m * dxStar := by ring
  have hmd : m * dxStar ≠ 0 := mul_ne_zero hm hdx
  rw [eventLocatedPoint_apply, hdiff]
  field_simp [hm, hdx, hmd]; ring

/-- For $\Delta x^* < 0$ and strict crossing, `eventLocatedPoint` lies strictly inside
$(x_{\mathrm{prev}} + \Delta x^*, x_{\mathrm{prev}})$. -/
theorem eventLocatedPoint_mem_Ioo_of_neg {xPrev dxStar A₃ ePrev eCurr : ℝ}
    (hdx : dxStar < 0)
    (hbr : (ePrev < A₃ ∧ A₃ < eCurr) ∨ (eCurr < A₃ ∧ A₃ < ePrev)) :
    eventLocatedPoint xPrev dxStar A₃ ePrev eCurr ∈ Ioo (xPrev + dxStar) xPrev := by
  obtain ⟨h1, h2⟩ := eventLastStep_mem_Ioo_of_neg hdx hbr
  rw [eventLocatedPoint_def, mem_Ioo]; exact ⟨by linarith, by linarith⟩

/-- For $\Delta x^* \le 0$, $e_{\mathrm{prev}} \ne e_{\mathrm{curr}}$, and non-strict bracketing,
`eventLocatedPoint` lies in $[x_{\mathrm{prev}} + \Delta x^*, x_{\mathrm{prev}}]$. -/
theorem eventLocatedPoint_mem_Icc_of_nonpos {xPrev dxStar A₃ ePrev eCurr : ℝ}
    (hdx : dxStar ≤ 0) (hne : ePrev ≠ eCurr)
    (hbr : (ePrev ≤ A₃ ∧ A₃ ≤ eCurr) ∨ (eCurr ≤ A₃ ∧ A₃ ≤ ePrev)) :
    eventLocatedPoint xPrev dxStar A₃ ePrev eCurr ∈ Icc (xPrev + dxStar) xPrev := by
  obtain ⟨h1, h2⟩ := eventLastStep_mem_Icc_of_nonpos hdx hne hbr
  rw [eventLocatedPoint_def, mem_Icc]; exact ⟨by linarith, by linarith⟩

/-- **Sign-Convention Reconciliation (Positive Step Magnitude)**: for positive step magnitude
$h > 0$ ($\Delta x^* = -h$), stepping backward from $x_{\mathrm{prev}}$ via
$x_{\mathrm{prev}} - \mathrm{eventLastStep}\;h\;A_3\;e_{\mathrm{prev}}\;e_{\mathrm{curr}}$ equals
`eventLocatedPoint xPrev (-h) A₃ ePrev eCurr`. -/
theorem eventLocatedPoint_neg_step_eq_sub (xPrev h A₃ ePrev eCurr : ℝ) :
    xPrev - eventLastStep h A₃ ePrev eCurr =
      eventLocatedPoint xPrev (-h) A₃ ePrev eCurr := by
  simp only [eventLastStep_apply, eventLocatedPoint_apply, eventStepFraction_apply]; ring

/-- Under positive step magnitude $h > 0$ with $x_k^* = x_{k-1}^* - h$, subtracting the reduced
magnitude from $x_k^*$ (`eventLiteralSubPoint (xPrev - h) h ...`) strictly overshoots below $x_k^*$
whenever a strict crossing occurs. -/
theorem eventLiteralSubPoint_pos_step_lt_xCurr {xPrev h A₃ ePrev eCurr : ℝ}
    (hh : 0 < h)
    (hbr : (ePrev < A₃ ∧ A₃ < eCurr) ∨ (eCurr < A₃ ∧ A₃ < ePrev)) :
    eventLiteralSubPoint (xPrev - h) h A₃ ePrev eCurr < xPrev - h := by
  obtain ⟨h0, _⟩ := eventStepFraction_mem_Ioo_of_strictBracket hbr
  rw [eventLiteralSubPoint_def, eventLastStep_apply]; linarith [mul_pos hh h0]

/-- Under signed negative steps $x_k^* = x_{k-1}^* + \Delta x^*$ ($\Delta x^* < 0$),
`eventLiteralSubPoint (xPrev + dxStar) dxStar A₃ ePrev eCurr` reflects $\theta$ to $1 - \theta$
across the midpoint of $[x_k^*, x_{k-1}^*]$, differing from `eventLocatedPoint` iff $\theta \ne
\frac{1}{2}$. -/
theorem eventLiteralSubPoint_signed_eq_reflected (xPrev dxStar A₃ ePrev eCurr : ℝ) :
    eventLiteralSubPoint (xPrev + dxStar) dxStar A₃ ePrev eCurr =
      xPrev + dxStar * (1 - eventStepFraction A₃ ePrev eCurr) ∧
    (dxStar ≠ 0 →
      (eventLiteralSubPoint (xPrev + dxStar) dxStar A₃ ePrev eCurr =
          eventLocatedPoint xPrev dxStar A₃ ePrev eCurr ↔
        eventStepFraction A₃ ePrev eCurr = 1 / 2)) := by
  refine ⟨by simp only [eventLiteralSubPoint_apply, eventStepFraction_apply]; ring, fun hdx ↦ ?_⟩
  simp only [eventLiteralSubPoint_def, eventLocatedPoint_def, eventLastStep_apply]
  refine ⟨fun heq ↦ ?_, fun hθ ↦ by rw [hθ]; ring⟩
  rcases mul_eq_zero.mp (show dxStar * (1 - 2 * eventStepFraction A₃ ePrev eCurr) = 0 by
      linarith) with h0 | hθ
  · exact absurd h0 hdx
  · linarith

/-- **Source Discrepancy Counterexample**: on $u'' = 0$ ($\Omega = 0$) with $s^* = 1$, $B = 0$,
$C = -1$, $u^*(x^*) = 1 - x^*$ on $[0, 1]$, Dirichlet condition $u(0) = \frac{3}{4}$, and step
$\Delta x^* = -1$: `eventLocatedPoint` recovers the exact root $x_0^* = \frac{1}{4}$ and free
boundary $s = \frac{3}{4}$ solving `IsSecondOrderFreeBVPSol`, whereas `eventLiteralSubPoint` yields
$\frac{3}{4} \ne \frac{1}{4}$ under signed steps and $-\frac{3}{4} \notin [0, 1]$ under positive
step magnitude $h = 1$. -/
theorem eventLiteralSubPoint_counterexample :
    let uStar : ℝ → ℝ := fun x ↦ 1 - x
    IsAuxBackwardIVPSol (fun _ _ ↦ 0) 0 (-1) 1 0 uStar ∧
      leftBoundaryEval 1 0 (uStar 1) (derivWithin uStar (Icc 0 1) 1) < 3 / 4 ∧
      3 / 4 < leftBoundaryEval 1 0 (uStar 0) (derivWithin uStar (Icc 0 1) 0) ∧
      eventLocatedPoint 1 (-1) (3 / 4) 0 1 = 1 / 4 ∧
      ntmFreeBoundary 1 (eventLocatedPoint 1 (-1) (3 / 4) 0 1) = 3 / 4 ∧
      IsSecondOrderFreeBVPSol (fun _ _ ↦ 0) 1 0 (3 / 4) 0 (-1) (3 / 4)
        (ntmReconstructProfile (1 / 4) uStar) ∧
      eventLiteralSubPoint 0 (-1) (3 / 4) 0 1 = 3 / 4 ∧
      eventLiteralSubPoint 0 (-1) (3 / 4) 0 1 ≠ 1 / 4 ∧
      leftBoundaryEval 1 0 (uStar (eventLiteralSubPoint 0 (-1) (3 / 4) 0 1))
        (derivWithin uStar (Icc 0 1) (eventLiteralSubPoint 0 (-1) (3 / 4) 0 1)) ≠ 3 / 4 ∧
      eventLiteralSubPoint 0 1 (3 / 4) 0 1 ∉ Icc (0 : ℝ) 1 := by
  intro uStar
  have hu : ∀ x : ℝ, HasDerivAt uStar (-1) x := fun x ↦ by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hu'' : ∀ x : ℝ, HasDerivAt (fun _ : ℝ ↦ (-1 : ℝ)) 0 x := fun x ↦ hasDerivAt_const x (-1)
  have haux : IsAuxBackwardIVPSol (fun _ _ ↦ 0) 0 (-1) 1 0 uStar :=
    isAuxBackwardIVPSol_iff.mpr (isRightFreeBoundaryODESol_of_hasDerivAt zero_lt_one
      (fun x _ ↦ hu x) continuousOn_const (fun x _ ↦ hu'' x) (by simp [uStar]) rfl)
  have hsol : IsSecondOrderFreeBVPSol (fun _ _ ↦ 0) 1 0 (3 / 4) 0 (-1) (3 / 4)
      (ntmReconstructProfile (1 / 4) uStar) := by
    have hrec := isSecondOrderFreeBVPSol_ntmReconstruct (A₁ := 1) (A₂ := 0) (A₃ := 3 / 4)
      (x0Star := 1 / 4) (haux.mono_left (by norm_num) (by norm_num))
      (by simp only [leftBoundaryEval_apply, uStar]; norm_num)
    rwa [show ntmFreeBoundary 1 (1 / 4) = 3 / 4 by rw [ntmFreeBoundary_apply]; norm_num] at hrec
  refine ⟨haux, ?_, ?_, ?_, ?_, hsol, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [leftBoundaryEval_apply, eventLocatedPoint_apply, eventLiteralSubPoint_apply,
        ntmFreeBoundary_apply, mem_Icc, uStar]
      norm_num

/-! ## 2. Exact-Trajectory Secant Event-Locator Quadratic Convergence -/

/-- **Cauchy–Lagrange Secant Interpolation Error Bound**: if $E$ is continuous on $[c, d]$ ($c < d$)
and twice differentiable on $(c, d)$ with $|E''(x)| \le M_2$, then for every $x \in [c, d]$ the
linear secant interpolant $L(x) = \mathrm{secantInterpolant}\;d\;(c - d)\;(E(d))\;(E(c))\;x$
satisfies $|E(x) - L(x)| \le \frac{M_2}{2} (x - c)(d - x) \le \frac{M_2}{8} (d - c)^2$. -/
theorem abs_sub_secantInterpolant_le {E E' E'' : ℝ → ℝ} {c d x M₂ : ℝ}
    (hcd : c < d) (hE_cont : ContinuousOn E (Icc c d))
    (hE' : ∀ t ∈ Ioo c d, HasDerivAt E (E' t) t)
    (hE'' : ∀ t ∈ Ioo c d, HasDerivAt E' (E'' t) t)
    (hM₂ : ∀ t ∈ Ioo c d, |E'' t| ≤ M₂)
    (hx : x ∈ Icc c d) :
    |E x - secantInterpolant d (c - d) (E d) (E c) x| ≤
        (M₂ / 2) * ((x - c) * (d - x)) ∧
      |E x - secantInterpolant d (c - d) (E d) (E c) x| ≤
        (M₂ / 8) * (d - c) ^ 2 := by
  have hM₂_nonneg : 0 ≤ M₂ :=
    (abs_nonneg _).trans (hM₂ ((c + d) / 2) ⟨by linarith, by linarith⟩)
  have hquad : (x - c) * (d - x) ≤ (d - c) ^ 2 / 4 := by nlinarith [sq_nonneg (2 * x - c - d)]
  have hfirst : |E x - secantInterpolant d (c - d) (E d) (E c) x| ≤
      (M₂ / 2) * ((x - c) * (d - x)) := by
    have hdx : c - d ≠ 0 := sub_ne_zero.mpr hcd.ne
    rcases eq_or_lt_of_le hx.1 with rfl | hcx
    · have hLc : secantInterpolant d (c - d) (E d) (E c) c = E c := by
        simpa [add_sub_cancel] using
          secantInterpolant_xCurr (xPrev := d) (ePrev := E d) (eCurr := E c) hdx
      rw [hLc]; simp
    · rcases eq_or_lt_of_le hx.2 with rfl | hxd
      · rw [secantInterpolant_xPrev]; simp
      · let L : ℝ → ℝ := secantInterpolant d (c - d) (E d) (E c)
        let s : ℝ := (E c - E d) / (c - d)
        have hL_eq : ∀ t, L t = E d + (t - d) * s := fun t ↦ by
          simp only [L, s, secantInterpolant_apply]; ring
        have hLc : L c = E c := by
          simpa [L, add_sub_cancel] using
            secantInterpolant_xCurr (xPrev := d) (ePrev := E d) (eCurr := E c) hdx
        have hLd : L d = E d := secantInterpolant_xPrev d (c - d) (E d) (E c)
        let w : ℝ → ℝ := fun t ↦ (t - c) * (t - d)
        have hwx : w x ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hcx.ne') (sub_ne_zero.mpr hxd.ne)
        let K : ℝ := (E x - L x) / w x
        let g : ℝ → ℝ := fun t ↦ E t - L t - K * w t
        let g' : ℝ → ℝ := fun t ↦ E' t - s - K * (2 * t - c - d)
        have hg_cont : ContinuousOn g (Icc c d) := by
          have hL_cont : Continuous L := by
            rw [funext hL_eq]
            exact continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
          have hw_cont : Continuous w :=
            (continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)
          exact (hE_cont.sub hL_cont.continuousOn).sub
            (continuous_const.mul hw_cont).continuousOn
        have hg_deriv : ∀ t ∈ Ioo c d, HasDerivAt g (g' t) t := fun t ht ↦ by
          have hL_d : HasDerivAt L s t := by
            rw [funext hL_eq]
            simpa using (((hasDerivAt_id t).sub_const d).mul_const s).const_add (E d)
          have hw_d : HasDerivAt w (2 * t - c - d) t := by
            have h1 := HasDerivAt.fun_mul ((hasDerivAt_id t).sub_const c)
              ((hasDerivAt_id t).sub_const d)
            simpa only [id_eq, show 1 * (t - d) + (t - c) * 1 = 2 * t - c - d by ring] using h1
          exact ((hE' t ht).sub hL_d).sub (hw_d.const_mul K)
        have hgc : g c = 0 := by simp [g, w, hLc]
        have hgd : g d = 0 := by simp [g, w, hLd]
        have hgx : g x = 0 := by simp [g, K, div_mul_cancel₀ _ hwx]
        obtain ⟨ξ₁, hξ₁, hξ₁_zero⟩ := exists_hasDerivAt_eq_zero hcx
          (hg_cont.mono (Icc_subset_Icc_right hxd.le)) (hgc.trans hgx.symm)
          (fun t ht ↦ hg_deriv t ⟨ht.1, ht.2.trans hxd⟩)
        obtain ⟨ξ₂, hξ₂, hξ₂_zero⟩ := exists_hasDerivAt_eq_zero hxd
          (hg_cont.mono (Icc_subset_Icc_left hcx.le)) (hgx.trans hgd.symm)
          (fun t ht ↦ hg_deriv t ⟨hcx.trans ht.1, ht.2⟩)
        have hg'_deriv : ∀ t ∈ Ioo c d, HasDerivAt g' (E'' t - 2 * K) t := fun t ht ↦ by
          have h2u : HasDerivAt (fun u : ℝ ↦ 2 * u - c - d) 2 t := by
            simpa using (((hasDerivAt_id t).const_mul 2).sub_const c).sub_const d
          exact ((hE'' t ht).sub_const s).sub (by simpa [mul_comm] using h2u.const_mul K)
        have hg'_cont : ContinuousOn g' (Icc ξ₁ ξ₂) := fun t ht ↦
          (hg'_deriv t ⟨hξ₁.1.trans_le ht.1, ht.2.trans_lt hξ₂.2⟩).continuousAt.continuousWithinAt
        obtain ⟨η, hη, hη_zero⟩ := exists_hasDerivAt_eq_zero (hξ₁.2.trans hξ₂.1) hg'_cont
          (hξ₁_zero.trans hξ₂_zero.symm)
          (fun t ht ↦ hg'_deriv t ⟨hξ₁.1.trans ht.1, ht.2.trans hξ₂.2⟩)
        have hK_eq : K = E'' η / 2 := by linarith
        have herr_eq : E x - L x = (E'' η / 2) * ((x - c) * (x - d)) := by
          calc E x - L x = K * w x := by simp [K, div_mul_cancel₀ _ hwx]
            _ = (E'' η / 2) * ((x - c) * (x - d)) := by rw [hK_eq]
        have hw_abs : |(x - c) * (x - d)| = (x - c) * (d - x) := by
          rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))]; ring
        change |E x - L x| ≤ (M₂ / 2) * ((x - c) * (d - x))
        rw [herr_eq, abs_mul, abs_div, abs_two, hw_abs]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (hM₂ η ⟨hξ₁.1.trans hη.1, hη.2.trans hξ₂.2⟩) (by positivity))
          (mul_nonneg (by linarith) (by linarith))
  exact ⟨hfirst, (hfirst.trans (mul_le_mul_of_nonneg_left hquad
    (div_nonneg hM₂_nonneg (by positivity)))).trans (le_of_eq (by ring))⟩

/-- **Quadratic Residual Convergence of the Secant Event Locator**: on any backward mesh step from
$x_{\mathrm{prev}}$ to $x_{\mathrm{curr}} = x_{\mathrm{prev}} + \Delta x^*$ ($\Delta x^* < 0$)
across which $E$ brackets $A_3$ with $E(x_{\mathrm{prev}}) \ne E(x_{\mathrm{curr}})$, if
$|E''| \le M_2$ on $(x_{\mathrm{curr}}, x_{\mathrm{prev}})$, then
$|E(\hat{x}) - A_3| \le \frac{M_2}{8} (\Delta x^*)^2$. -/
theorem abs_eval_eventLocatedPoint_sub_le {E E' E'' : ℝ → ℝ}
    {xPrev dxStar A₃ M₂ : ℝ}
    (hdx : dxStar < 0)
    (hE_cont : ContinuousOn E (Icc (xPrev + dxStar) xPrev))
    (hE' : ∀ t ∈ Ioo (xPrev + dxStar) xPrev, HasDerivAt E (E' t) t)
    (hE'' : ∀ t ∈ Ioo (xPrev + dxStar) xPrev, HasDerivAt E' (E'' t) t)
    (hM₂ : ∀ t ∈ Ioo (xPrev + dxStar) xPrev, |E'' t| ≤ M₂)
    (hne : E xPrev ≠ E (xPrev + dxStar))
    (hbr : (E xPrev ≤ A₃ ∧ A₃ ≤ E (xPrev + dxStar)) ∨
      (E (xPrev + dxStar) ≤ A₃ ∧ A₃ ≤ E xPrev)) :
    |E (eventLocatedPoint xPrev dxStar A₃ (E xPrev) (E (xPrev + dxStar))) - A₃| ≤
      (M₂ / 8) * dxStar ^ 2 := by
  let xHat := eventLocatedPoint xPrev dxStar A₃ (E xPrev) (E (xPrev + dxStar))
  have hxHat : xHat ∈ Icc (xPrev + dxStar) xPrev :=
    eventLocatedPoint_mem_Icc_of_nonpos hdx.le hne hbr
  have hL_eq : secantInterpolant xPrev ((xPrev + dxStar) - xPrev) (E xPrev)
      (E (xPrev + dxStar)) xHat = A₃ := by
    rw [show (xPrev + dxStar) - xPrev = dxStar by ring]
    exact secantInterpolant_eventLocatedPoint hdx.ne hne
  obtain ⟨_, hbound⟩ := abs_sub_secantInterpolant_le (by linarith : xPrev + dxStar < xPrev)
    hE_cont hE' hE'' hM₂ hxHat
  rw [hL_eq] at hbound
  exact hbound.trans (le_of_eq (by ring))

/-- **Quadratic Root-Location Error Bound of the Secant Event Locator**: if in addition $x_0 \in
[x_{\mathrm{prev}} + \Delta x^*, x_{\mathrm{prev}}]$ satisfies $E(x_0) = A_3$ and
$|E'(t)| \ge m > 0$ on $(x_{\mathrm{prev}} + \Delta x^*, x_{\mathrm{prev}})$, then
$|\hat{x} - x_0| \le \frac{M_2}{8 m} (\Delta x^*)^2$. -/
theorem abs_eventLocatedPoint_sub_root_le {E E' E'' : ℝ → ℝ}
    {xPrev dxStar A₃ x₀ m M₂ : ℝ}
    (hdx : dxStar < 0) (hm : 0 < m)
    (hE_cont : ContinuousOn E (Icc (xPrev + dxStar) xPrev))
    (hE' : ∀ t ∈ Ioo (xPrev + dxStar) xPrev, HasDerivAt E (E' t) t)
    (hE'' : ∀ t ∈ Ioo (xPrev + dxStar) xPrev, HasDerivAt E' (E'' t) t)
    (hm_le : ∀ t ∈ Ioo (xPrev + dxStar) xPrev, m ≤ |E' t|)
    (hM₂ : ∀ t ∈ Ioo (xPrev + dxStar) xPrev, |E'' t| ≤ M₂)
    (hx₀ : x₀ ∈ Icc (xPrev + dxStar) xPrev) (hEx₀ : E x₀ = A₃)
    (hbr : (E xPrev ≤ A₃ ∧ A₃ ≤ E (xPrev + dxStar)) ∨
      (E (xPrev + dxStar) ≤ A₃ ∧ A₃ ≤ E xPrev)) :
    |eventLocatedPoint xPrev dxStar A₃ (E xPrev) (E (xPrev + dxStar)) - x₀| ≤
      (M₂ / (8 * m)) * dxStar ^ 2 := by
  have hne : E xPrev ≠ E (xPrev + dxStar) := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope E E'
      (by linarith : xPrev + dxStar < xPrev) hE_cont hE'
    intro heq; have hle := hm_le ξ hξ
    rw [hslope, heq, sub_self, zero_div, abs_zero] at hle; linarith
  have hres := abs_eval_eventLocatedPoint_sub_le hdx hE_cont hE' hE'' hM₂ hne hbr
  let xHat := eventLocatedPoint xPrev dxStar A₃ (E xPrev) (E (xPrev + dxStar))
  change |xHat - x₀| ≤ (M₂ / (8 * m)) * dxStar ^ 2
  have hxHat : xHat ∈ Icc (xPrev + dxStar) xPrev :=
    eventLocatedPoint_mem_Icc_of_nonpos hdx.le hne hbr
  have hM₂_nonneg : 0 ≤ M₂ :=
    (abs_nonneg _).trans (hM₂ (xPrev + dxStar / 2) ⟨by linarith, by linarith⟩)
  rcases eq_or_ne xHat x₀ with rfl | hne_x
  · rw [sub_self, abs_zero]; positivity
  · have huv : min xHat x₀ < max xHat x₀ := min_lt_max.mpr hne_x
    have hu_ge : xPrev + dxStar ≤ min xHat x₀ := le_min hxHat.1 hx₀.1
    have hv_le : max xHat x₀ ≤ xPrev := max_le hxHat.2 hx₀.2
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope E E' huv
      (hE_cont.mono (Icc_subset_Icc hu_ge hv_le))
      (fun t ht ↦ hE' t ⟨hu_ge.trans_lt ht.1, ht.2.trans_le hv_le⟩)
    have hξ_in : ξ ∈ Ioo (xPrev + dxStar) xPrev := ⟨hu_ge.trans_lt hξ.1, hξ.2.trans_le hv_le⟩
    have hv_sub_u : max xHat x₀ - min xHat x₀ = |xHat - x₀| := by
      rcases lt_or_gt_of_ne hne_x with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le, abs_of_neg (sub_neg.mpr hlt)]; ring
      · rw [min_eq_right hgt.le, max_eq_left hgt.le, abs_of_pos (sub_pos.mpr hgt)]
    have hEv_sub_Eu : |E (max xHat x₀) - E (min xHat x₀)| = |E xHat - A₃| := by
      rcases lt_or_gt_of_ne hne_x with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le, hEx₀, abs_sub_comm]
      · rw [min_eq_right hgt.le, max_eq_left hgt.le, hEx₀]
    have hmul_le : m * |xHat - x₀| ≤ (M₂ / 8) * dxStar ^ 2 := by
      have h1 : m * |xHat - x₀| ≤ |E xHat - A₃| := by
        calc m * |xHat - x₀| = m * (max xHat x₀ - min xHat x₀) := by rw [hv_sub_u]
          _ ≤ |E' ξ| * (max xHat x₀ - min xHat x₀) :=
              mul_le_mul_of_nonneg_right (hm_le ξ hξ_in) (sub_pos.mpr huv).le
          _ = |E (max xHat x₀) - E (min xHat x₀)| := by
              rw [hslope, abs_div, abs_of_pos (sub_pos.mpr huv),
                div_mul_cancel₀ _ (sub_pos.mpr huv).ne']
          _ = |E xHat - A₃| := hEv_sub_Eu
      exact h1.trans hres
    have hdiv : |xHat - x₀| ≤ ((M₂ / 8) * dxStar ^ 2) / m :=
      (le_div_iff₀ hm).mpr (by linarith)
    exact hdiv.trans (le_of_eq (by ring))

/-- **$C^2$-Interval Secant Event-Locator Error Theorem**: if `ContDiffOn ℝ 2 E (Icc a b)`,
$x_0 \in [x_{\mathrm{prev}} + \Delta x^*, x_{\mathrm{prev}}] \subseteq [a, b]$ ($\Delta x^* < 0$)
satisfies $E(x_0) = A_3$, $|E'(t)| \ge m > 0$, and $|E''(t)| \le M_2$ on $(a, b)$, then any
bracketing step across $x_0$ achieves $|E(\hat{x}) - A_3| \le \frac{M_2}{8} (\Delta x^*)^2$ and
$|\hat{x} - x_0| \le \frac{M_2}{8 m} (\Delta x^*)^2$. -/
theorem contDiffOn_two_secant_eventLocator_error {E : ℝ → ℝ}
    {a b xPrev dxStar A₃ x₀ m M₂ : ℝ}
    (hE : ContDiffOn ℝ 2 E (Icc a b))
    (ha : a ≤ xPrev + dxStar) (hb : xPrev ≤ b) (hdx : dxStar < 0) (hm : 0 < m)
    (hm_le : ∀ t ∈ Ioo a b, m ≤ |deriv E t|)
    (hM₂ : ∀ t ∈ Ioo a b, |deriv (deriv E) t| ≤ M₂)
    (hx₀ : x₀ ∈ Icc (xPrev + dxStar) xPrev) (hEx₀ : E x₀ = A₃)
    (hbr : (E xPrev ≤ A₃ ∧ A₃ ≤ E (xPrev + dxStar)) ∨
      (E (xPrev + dxStar) ≤ A₃ ∧ A₃ ≤ E xPrev)) :
    |E (eventLocatedPoint xPrev dxStar A₃ (E xPrev) (E (xPrev + dxStar))) - A₃| ≤
        (M₂ / 8) * dxStar ^ 2 ∧
      |eventLocatedPoint xPrev dxStar A₃ (E xPrev) (E (xPrev + dxStar)) - x₀| ≤
        (M₂ / (8 * m)) * dxStar ^ 2 := by
  have hsub : Icc (xPrev + dxStar) xPrev ⊆ Icc a b := Icc_subset_Icc ha hb
  have hsub_oo : Ioo (xPrev + dxStar) xPrev ⊆ Ioo a b := Ioo_subset_Ioo ha hb
  have hE_open : ContDiffOn ℝ 2 E (Ioo a b) := hE.mono Ioo_subset_Icc_self
  have hE' : ∀ t ∈ Ioo (xPrev + dxStar) xPrev, HasDerivAt E (deriv E t) t := fun t ht ↦
    ((hE_open.differentiableOn (by decide) t (hsub_oo ht)).differentiableAt
      (isOpen_Ioo.mem_nhds (hsub_oo ht))).hasDerivAt
  have hE'_c1 : ContDiffOn ℝ 1 (deriv E) (Ioo a b) :=
    hE_open.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hE'' : ∀ t ∈ Ioo (xPrev + dxStar) xPrev, HasDerivAt (deriv E) (deriv (deriv E) t) t :=
    fun t ht ↦ ((hE'_c1.differentiableOn one_ne_zero t (hsub_oo ht)).differentiableAt
      (isOpen_Ioo.mem_nhds (hsub_oo ht))).hasDerivAt
  have hne : E xPrev ≠ E (xPrev + dxStar) := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope E (deriv E)
      (by linarith : xPrev + dxStar < xPrev) (hE.continuousOn.mono hsub) hE'
    intro heq; have hle := hm_le ξ (hsub_oo hξ)
    rw [hslope, heq, sub_self, zero_div, abs_zero] at hle; linarith
  exact ⟨abs_eval_eventLocatedPoint_sub_le hdx (hE.continuousOn.mono hsub) hE' hE''
      (fun t ht ↦ hM₂ t (hsub_oo ht)) hne hbr,
    abs_eventLocatedPoint_sub_root_le hdx hm (hE.continuousOn.mono hsub) hE' hE''
      (fun t ht ↦ hm_le t (hsub_oo ht)) (fun t ht ↦ hM₂ t (hsub_oo ht)) hx₀ hEx₀ hbr⟩

end Papers.arxiv_2003_05485
