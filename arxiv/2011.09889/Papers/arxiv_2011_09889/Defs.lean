module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald E. Mickens, Isom H. Herron,
   "Dynamically Consistent Approximate Rational Solutions to the Thomas-Fermi Equation",
   arXiv:2011.09889, https://arxiv.org/abs/2011.09889. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Definitions for Dynamically Consistent Approximate Rational Solutions to the Thomas-Fermi Equation

This module defines the mathematical objects appearing across Sections 1–5 of
Ronald E. Mickens and Isom H. Herron, *"Dynamically Consistent Approximate Rational Solutions
to the Thomas-Fermi Equation"* (`arXiv:2011.09889v1`):

* **Section 1 (Eqs. 1.1–1.2)**: The Thomas-Fermi nonlinear second-order differential equation
  $y''(x) = y(x)^{3/2} / x^{1/2}$ on $(0, \infty)$ and its neutral-atom boundary conditions
  $y(0) = 1$, $\lim_{x \to \infty} y(x) = 0$.
* **Section 2 (Eqs. 2.1–2.24)**: The exact singular solution $y_s(x) = 144 / x^3$ (Eq. 2.1),
  Sommerfeld large-$x$ asymptotic property $\lim_{x \to \infty} x^3 y(x) = 144$ (Eq. 2.2),
  the initial slope parameter $B = -y'(0)$ (Eqs. 2.7–2.8), the Baker small-$x$ series expansion
  (Eq. 2.9), the four integral sum-rules (Eqs. 2.10–2.13), and the Picard-type small-$x$
  iteration scheme (Eqs. 2.16–2.24).
* **Section 3 (Eqs. 3.1–3.4)**: The general concept of dynamic consistency between two systems
  with respect to a shared property, together with the five Thomas-Fermi dynamic consistency
  conditions (i)–(v).
* **Section 4 (Eqs. 4.1–4.4)**: The two rational approximate solutions $y_a^{(1)}(x)$ (rational
  in $x$, Eq. 4.1) and $y_a^{(2)}(x)$ (rational in $\sqrt{x}$, Eqs. 4.2–4.3 with $C = B^2/2$),
  and their unique positive crossing point $x_0 = (4/(3C))^2 = 64/(9B^4)$ (Eq. 4.4).
* **Section 5**: Kinetic and potential energy densities in the energy sum-rule functional
  (Eq. 2.12) and the fractional percentage error metric $E_i = ((B - B_i)/B) \cdot 100$.
-/

@[expose] public section

namespace Papers.arxiv_2011_09889

open Set Filter Topology MeasureTheory Asymptotics
open scoped Polynomial

/-! ## Section 1: The Thomas-Fermi Equation and Boundary Conditions -/

/-- The right-hand side $\frac{y(x)^{3/2}}{x^{1/2}}$ of the Thomas-Fermi equation (Eq. 1.1). -/
noncomputable def thomasFermiRHS (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  y x ^ ((3 : ℝ) / 2) / x ^ ((1 : ℝ) / 2)

@[simp]
theorem thomasFermiRHS_apply (y : ℝ → ℝ) (x : ℝ) :
    thomasFermiRHS y x = y x ^ ((3 : ℝ) / 2) / x ^ ((1 : ℝ) / 2) :=
  rfl

/-- Expressing the denominator $x^{1/2}$ of `thomasFermiRHS` via `Real.sqrt x`. -/
theorem thomasFermiRHS_eq_div_sqrt (y : ℝ → ℝ) (x : ℝ) :
    thomasFermiRHS y x = y x ^ ((3 : ℝ) / 2) / Real.sqrt x := by
  rw [thomasFermiRHS_apply, Real.sqrt_eq_rpow]

/-- A function $y : \mathbb{R} \to \mathbb{R}$ is a classical solution to the Thomas-Fermi
differential equation (Eq. 1.1) on a set $s \subseteq \mathbb{R}$ if $y$ and $y'$ are
differentiable at every $x \in s$ and $y''(x) = \frac{y(x)^{3/2}}{x^{1/2}}$ holds on $s$. -/
def IsThomasFermiSolutionOn (y : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, DifferentiableAt ℝ y x ∧ DifferentiableAt ℝ (deriv y) x ∧
    iteratedDeriv 2 y x = thomasFermiRHS y x

/-- A classical solution to the Thomas-Fermi equation (Eq. 1.1) on the positive half-line
$(0, \infty)$. -/
def IsThomasFermiSolution (y : ℝ → ℝ) : Prop :=
  IsThomasFermiSolutionOn y (Ioi 0)

/-- The boundary conditions $y(0) = 1$ and $\lim_{x \to \infty} y(x) = 0$ (Eq. 1.2). -/
def SatisfiesThomasFermiBoundaryConditions (y : ℝ → ℝ) : Prop :=
  y 0 = 1 ∧ Tendsto y atTop (𝓝 0)

/-- A positive bounded solution to the Thomas-Fermi boundary-value problem (Eqs. 1.1–1.2,
2.3–2.4): $y$ is continuous on $[0, \infty)$, differentiable on $[0, \infty)$ with continuous
derivative at $0^+$, satisfies the Thomas-Fermi equation (Eq. 1.1) with $y(x) > 0$ on $(0, \infty)$,
and obeys the boundary conditions $y(0) = 1$ and $\lim_{x \to \infty} y(x) = 0$ (Eq. 1.2). -/
structure IsThomasFermiBVPSolution (y : ℝ → ℝ) : Prop where
  continuousOn_Ici : ContinuousOn y (Ici 0)
  continuousWithinAt_deriv_zero : ContinuousWithinAt (deriv y) (Ici 0) 0
  hasDerivWithinAt_zero : HasDerivWithinAt y (deriv y 0) (Ici 0) 0
  isSolution : IsThomasFermiSolution y
  pos_on_Ioi : ∀ x > 0, 0 < y x
  boundary : SatisfiesThomasFermiBoundaryConditions y

/-! ## Section 2: Exact Singular Solution, Parameters, and Picard/Baker Expansions -/

/-- The exact singular solution $y_s(x) = \frac{144}{x^3}$ to the Thomas-Fermi equation
(Eq. 2.1). -/
noncomputable def singularSolution (x : ℝ) : ℝ :=
  144 / x ^ 3

@[simp]
theorem singularSolution_apply (x : ℝ) :
    singularSolution x = 144 / x ^ 3 :=
  rfl

/-- The large-$x$ asymptotic relation $\lim_{x \to \infty} (x^3 y(x)) = 144$
(Eq. 2.2 and Section 3 condition (iii), Eq. 3.3). -/
def HasSommerfeldAsymptotics (y : ℝ → ℝ) : Prop :=
  Tendsto (fun x => x ^ 3 * y x) atTop (𝓝 144)

/-- The 16-significant-digit numerical value of the initial-slope constant
$B = -y'(0) = 1.588071022611375$ cited from Fernández in Section 2(e), Eq. (2.8). -/
noncomputable def B_highPrec : ℝ :=
  (1588071022611375 : ℝ) / 1000000000000000

/-- The 7-significant-digit value $B = 1.588071$ used for the rational approximations in
Section 4 (line 372) and Section 5 (line 503). -/
noncomputable def B_paper : ℝ :=
  (1588071 : ℝ) / 1000000

/-- The quadratic denominator coefficient $C = \frac{B^2}{2}$ in the second rational
approximation $y_a^{(2)}(x)$ (Eq. 4.3). -/
noncomputable def C_param (B : ℝ) : ℝ :=
  B ^ 2 / 2

@[simp]
theorem C_param_apply (B : ℝ) :
    C_param B = B ^ 2 / 2 :=
  rfl

/-- The rounded value $C = 1.260985$ reported in Section 4 (line 372) for $B = 1.588071$. -/
noncomputable def C_paper_rounded : ℝ :=
  (1260985 : ℝ) / 1000000

/-- The zeroth iterate $y_0(x) = 1$ in the small-$x$ iteration scheme (Eq. 2.20). -/
def picardIterate0 (_x : ℝ) : ℝ :=
  1

@[simp]
theorem picardIterate0_apply (x : ℝ) :
    picardIterate0 x = 1 :=
  rfl

/-- The first small-$x$ iterate $y_1(x) = 1 - Bx + \frac{4}{3} x^{3/2}$ obtained by integrating
$y_1''(x) = 1/\sqrt{x}$ twice with $y_1(0) = 1$, $y_1'(0) = -B$ (Eq. 2.17). -/
noncomputable def picardIterate1 (B x : ℝ) : ℝ :=
  1 - B * x + (4 / 3 : ℝ) * x ^ ((3 : ℝ) / 2)

@[simp]
theorem picardIterate1_apply (B x : ℝ) :
    picardIterate1 B x = 1 - B * x + (4 / 3 : ℝ) * x ^ ((3 : ℝ) / 2) :=
  rfl

/-- The truncated second small-$x$ iterate
$y_2(x) = 1 - Bx + \frac{4}{3} x^{3/2} - \frac{2B}{5} x^{5/2}$ obtained by integrating
$y_2''(x) = \frac{1}{\sqrt{x}} - \frac{3B}{2}\sqrt{x}$ twice with $y_2(0) = 1$, $y_2'(0) = -B$
(Eqs. 2.23–2.24). -/
noncomputable def picardIterate2 (B x : ℝ) : ℝ :=
  1 - B * x + (4 / 3 : ℝ) * x ^ ((3 : ℝ) / 2) - (2 * B / 5 : ℝ) * x ^ ((5 : ℝ) / 2)

@[simp]
theorem picardIterate2_apply (B x : ℝ) :
    picardIterate2 B x =
      1 - B * x + (4 / 3 : ℝ) * x ^ ((3 : ℝ) / 2) - (2 * B / 5 : ℝ) * x ^ ((5 : ℝ) / 2) :=
  rfl

/-- A single step of the small-$x$ Picard iteration scheme (Eqs. 2.18–2.19):
$y_{N+1}''(x) = \frac{y_N(x)^{3/2}}{\sqrt{x}}$ on $(0, \infty)$ with initial conditions
$y_{N+1}(0) = 1$ and $y_{N+1}'(0) = -B$. -/
def IsPicardIterateStep (B : ℝ) (y_prev y_next : ℝ → ℝ) : Prop :=
  y_next 0 = 1 ∧ deriv y_next 0 = -B ∧
    ∀ x > 0, DifferentiableAt ℝ y_next x ∧ DifferentiableAt ℝ (deriv y_next) x ∧
      iteratedDeriv 2 y_next x = thomasFermiRHS y_prev x

/-- The 8-term small-$x$ Baker representation (Eq. 2.9) for $y(0) = 1$ and $y'(0) = -B$:
$$y(x) = \left[1 - Bx + \frac{1}{3} x^3 - \frac{2B}{15} x^4\right]
  + x^{3/2}\left[\frac{4}{3} - \frac{2B}{5} x + \frac{3B^2}{70} x^2
  + \left(\frac{2}{27} + \frac{B^3}{252}\right) x^3\right].$$ -/
noncomputable def bakerExpansion (B x : ℝ) : ℝ :=
  (1 - B * x + (1 / 3 : ℝ) * x ^ 3 - (2 * B / 15 : ℝ) * x ^ 4) +
    x ^ ((3 : ℝ) / 2) *
      ((4 / 3 : ℝ) - (2 * B / 5 : ℝ) * x + (3 * B ^ 2 / 70 : ℝ) * x ^ 2 +
        ((2 / 27 : ℝ) + B ^ 3 / 252) * x ^ 3)

@[simp]
theorem bakerExpansion_apply (B x : ℝ) :
    bakerExpansion B x =
      (1 - B * x + (1 / 3 : ℝ) * x ^ 3 - (2 * B / 15 : ℝ) * x ^ 4) +
        x ^ ((3 : ℝ) / 2) *
          ((4 / 3 : ℝ) - (2 * B / 5 : ℝ) * x + (3 * B ^ 2 / 70 : ℝ) * x ^ 2 +
            ((2 / 27 : ℝ) + B ^ 3 / 252) * x ^ 3) :=
  rfl

/-! ## Section 3: Dynamic Consistency and Conditions (i)–(v) -/

/-- General heterogeneous definition of dynamic consistency (Section 3, lines 305–319):
given a system $A$ of type $\alpha$ with property $P_\alpha$ and a system $B$ of type $\beta$
with corresponding property $P_\beta$, $B$ is dynamically consistent with $A$ if both $P_\alpha(A)$
and $P_\beta(B)$ hold. -/
def IsDynamicallyConsistent {α β : Type*} (Pα : α → Prop) (Pβ : β → Prop)
    (A : α) (B : β) : Prop :=
  Pα A ∧ Pβ B

/-- Homogeneous dynamic consistency of two systems $A, B : \alpha$ with respect to a property
$P : \alpha \to \mathrm{Prop}$ (Section 3, lines 305–307). -/
def IsDynamicallyConsistentWith {α : Type*} (P : α → Prop) (A B : α) : Prop :=
  P A ∧ P B

/-- Condition (i) of Section 3 (Eq. 3.1): $y(0) = 1$ and $y'(0) = -B$. -/
def SatisfiesInitialConditions (B : ℝ) (y : ℝ → ℝ) : Prop :=
  y 0 = 1 ∧ deriv y 0 = -B

/-- Condition (ii) of Section 3 (Eq. 3.2, cf. Eq. 2.5): for all $x \in [0, \infty)$,
$0 < y(x) \le 1$ and $-B \le y'(x) < 0$. -/
def SatisfiesMonotonicityBounds (B : ℝ) (y : ℝ → ℝ) : Prop :=
  (∀ x ≥ 0, 0 < y x ∧ y x ≤ 1) ∧ (∀ x ≥ 0, -B ≤ deriv y x ∧ deriv y x < 0)

/-- Condition (iv)(a) of Section 3 (lines 339–340): $y_a(x)$ is a rational function of $x$ on
$[0, \infty)$ with nowhere-vanishing denominator on $[0, \infty)$. -/
def IsRationalInX (y : ℝ → ℝ) : Prop :=
  ∃ P Q : ℝ[X], ∀ x ≥ 0, Q.eval x ≠ 0 ∧ y x = P.eval x / Q.eval x

/-- Condition (iv)(b) of Section 3 (lines 339–340): $y_a(x)$ is a rational function of $\sqrt{x}$
on $[0, \infty)$ with nowhere-vanishing denominator on $[0, \infty)$. -/
def IsRationalInSqrtX (y : ℝ → ℝ) : Prop :=
  ∃ P Q : ℝ[X], ∀ x ≥ 0,
    Q.eval (Real.sqrt x) ≠ 0 ∧ y x = P.eval (Real.sqrt x) / Q.eval (Real.sqrt x)

/-- Condition (v)(a) of Section 3 (Eq. 3.4, first branch): small-$x$ asymptotic expansion
$y_a(x) = 1 - Bx + O(x^2)$ as $x \to 0^+$. -/
def HasSmallXLinearForm (B : ℝ) (y : ℝ → ℝ) : Prop :=
  (fun x => y x - (1 - B * x)) =O[𝓝[≥] (0 : ℝ)] (fun x => x ^ 2)

/-- Condition (v)(b) of Section 3 (Eq. 3.4, second branch): small-$x$ asymptotic expansion
$y_a(x) = 1 - Bx + \frac{4}{3} x^{3/2} + O(x^2)$ as $x \to 0^+$. -/
def HasSmallXFractionalForm (B : ℝ) (y : ℝ → ℝ) : Prop :=
  (fun x => y x - picardIterate1 B x) =O[𝓝[≥] (0 : ℝ)] (fun x => x ^ 2)

/-- Complete bundle of the five Section 3 dynamic consistency requirements for a rational-in-$x$
approximation to the Thomas-Fermi solution (Eqs. 3.1–3.4). -/
structure IsDynamicallyConsistentApprox1 (B : ℝ) (y : ℝ → ℝ) : Prop where
  initial : SatisfiesInitialConditions B y
  bounds : SatisfiesMonotonicityBounds B y
  asymptotics : HasSommerfeldAsymptotics y
  rational : IsRationalInX y
  smallX : HasSmallXLinearForm B y

/-- Complete bundle of the five Section 3 dynamic consistency requirements for a
rational-in-$\sqrt{x}$ approximation to the Thomas-Fermi solution (Eqs. 3.1–3.4). -/
structure IsDynamicallyConsistentApprox2 (B : ℝ) (y : ℝ → ℝ) : Prop where
  initial : SatisfiesInitialConditions B y
  bounds : SatisfiesMonotonicityBounds B y
  asymptotics : HasSommerfeldAsymptotics y
  rational : IsRationalInSqrtX y
  smallX : HasSmallXFractionalForm B y

/-! ## Section 4: The Two Rational Approximate Solutions $y_a^{(1)}$ and $y_a^{(2)}$ -/

/-- The cubic denominator $D_1(B, x) = 1 + Bx + \frac{1}{144} x^3$ of the first rational
approximation $y_a^{(1)}(x)$ (Eq. 4.1). -/
noncomputable def denom1 (B x : ℝ) : ℝ :=
  1 + B * x + (1 / 144 : ℝ) * x ^ 3

theorem denom1_apply (B x : ℝ) :
    denom1 B x = 1 + B * x + (1 / 144 : ℝ) * x ^ 3 :=
  rfl

@[simp]
theorem denom1_zero (B : ℝ) :
    denom1 B 0 = 1 := by
  simp [denom1]

/-- The first rational approximate solution
$y_a^{(1)}(x) = \frac{1}{1 + Bx + \frac{1}{144} x^3}$ (Eq. 4.1). -/
noncomputable def approxSol1 (B x : ℝ) : ℝ :=
  1 / denom1 B x

theorem approxSol1_apply (B x : ℝ) :
    approxSol1 B x = 1 / (1 + B * x + (1 / 144 : ℝ) * x ^ 3) :=
  rfl

@[simp]
theorem approxSol1_zero (B : ℝ) :
    approxSol1 B 0 = 1 := by
  simp [approxSol1]

/-- The denominator
$D_2(B, x) = 1 + Bx - \frac{4}{3} x^{3/2} + C x^2 + \frac{1}{144} x^3$ with $C = B^2/2$
of the second rational approximation $y_a^{(2)}(x)$ (Eqs. 4.2–4.3). -/
noncomputable def denom2 (B x : ℝ) : ℝ :=
  1 + B * x - (4 / 3 : ℝ) * x ^ ((3 : ℝ) / 2) + C_param B * x ^ 2 + (1 / 144 : ℝ) * x ^ 3

theorem denom2_apply (B x : ℝ) :
    denom2 B x =
      1 + B * x - (4 / 3 : ℝ) * x ^ ((3 : ℝ) / 2) + C_param B * x ^ 2 + (1 / 144 : ℝ) * x ^ 3 :=
  rfl

@[simp]
theorem denom2_zero (B : ℝ) :
    denom2 B 0 = 1 := by
  simp [denom2]

/-- The second rational approximate solution
$y_a^{(2)}(x) = \frac{1}{1 + Bx - \frac{4}{3} x^{3/2} + Cx^2 + \frac{1}{144} x^3}$
with $C = \frac{B^2}{2}$ (Eqs. 4.2–4.3). -/
noncomputable def approxSol2 (B x : ℝ) : ℝ :=
  1 / denom2 B x

theorem approxSol2_apply (B x : ℝ) :
    approxSol2 B x =
      1 / (1 + B * x - (4 / 3 : ℝ) * x ^ ((3 : ℝ) / 2) +
        C_param B * x ^ 2 + (1 / 144 : ℝ) * x ^ 3) :=
  rfl

@[simp]
theorem approxSol2_zero (B : ℝ) :
    approxSol2 B 0 = 1 := by
  simp [approxSol2]

/-- The unique positive crossing point $x_0 = \left(\frac{4}{3C}\right)^2 = \frac{64}{9 B^4}$
where $y_a^{(1)}(x_0) = y_a^{(2)}(x_0)$ (Eq. 4.4). -/
noncomputable def crossingPoint (B : ℝ) : ℝ :=
  (4 / (3 * C_param B)) ^ 2

@[simp]
theorem crossingPoint_apply (B : ℝ) :
    crossingPoint B = (4 / (3 * C_param B)) ^ 2 :=
  rfl

theorem crossingPoint_eq (B : ℝ) :
    crossingPoint B = 64 / (9 * B ^ 4) := by
  rw [crossingPoint_apply, C_param_apply]
  ring

/-! ## Section 5: Energy Sum-Rule Functional and Fractional Percentage Error -/

/-- The kinetic-energy density term $\left(\frac{dy}{dx}\right)^2$ in the energy sum-rule
integral (Eq. 2.12 and Section 5, line 489). -/
noncomputable def kineticEnergyDensity (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (deriv y x) ^ 2

@[simp]
theorem kineticEnergyDensity_apply (y : ℝ → ℝ) (x : ℝ) :
    kineticEnergyDensity y x = (deriv y x) ^ 2 :=
  rfl

/-- The potential-energy density term $\frac{y(x)^{5/2}}{\sqrt{x}}$ in the energy sum-rule
integral (Eq. 2.12 and Section 5, line 492). -/
noncomputable def potentialEnergyDensity (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  y x ^ ((5 : ℝ) / 2) / Real.sqrt x

@[simp]
theorem potentialEnergyDensity_apply (y : ℝ → ℝ) (x : ℝ) :
    potentialEnergyDensity y x = y x ^ ((5 : ℝ) / 2) / Real.sqrt x :=
  rfl

/-- The total energy integrand $\left(\frac{dy}{dx}\right)^2 + \frac{y(x)^{5/2}}{\sqrt{x}}$
of the sum-rule in Eq. (2.12). -/
noncomputable def energySumRuleIntegrand (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  kineticEnergyDensity y x + potentialEnergyDensity y x

@[simp]
theorem energySumRuleIntegrand_apply (y : ℝ → ℝ) (x : ℝ) :
    energySumRuleIntegrand y x = (deriv y x) ^ 2 + y x ^ ((5 : ℝ) / 2) / Real.sqrt x :=
  rfl

/-- The energy sum-rule integral
$\int_0^\infty \left[\left(\frac{dy}{dx}\right)^2 + \frac{y(x)^{5/2}}{\sqrt{x}}\right] dx$
(Eq. 2.12 and Section 5, lines 484–500). -/
noncomputable def energySumRuleIntegral (y : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi 0, energySumRuleIntegrand y x

/-- The numerical energy sum-rule value $B_1 = 1.584744$ reported for $y_a^{(1)}$ in Section 5
(line 499). -/
noncomputable def B1_numerical : ℝ :=
  (1584744 : ℝ) / 1000000

/-- The numerical energy sum-rule value $B_2 = 1.592931$ reported for $y_a^{(2)}$ in Section 5
(line 499). -/
noncomputable def B2_numerical : ℝ :=
  (1592931 : ℝ) / 1000000

/-- The fractional percentage error $E_i = \left(\frac{B - B_i}{B}\right) \cdot 100$ defined in
Section 5 (line 507). -/
noncomputable def fractionalPercentageError (B B_approx : ℝ) : ℝ :=
  ((B - B_approx) / B) * 100

@[simp]
theorem fractionalPercentageError_apply (B B_approx : ℝ) :
    fractionalPercentageError B B_approx = ((B - B_approx) / B) * 100 :=
  rfl

end Papers.arxiv_2011_09889
