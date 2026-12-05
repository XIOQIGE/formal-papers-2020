module

public import Papers.arxiv_2011_09889.ExactResults
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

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
# Integral Sum-Rules for the Thomas-Fermi Equation

This module formalizes Section 2(g) (Eqs. 2.10–2.15) and the exact energy sum-rule identity of
Section 5 of Ronald E. Mickens and Isom H. Herron, *"Dynamically Consistent Approximate Rational
Solutions to the Thomas-Fermi Equation"* (`arXiv:2011.09889v1`), using compiled LaTeX equation
numbers in documentation (note that declaration suffixes such as `sum_rule_2_9`–`sum_rule_2_12`
and `integration_by_parts_2_14` preserve the author's source keys corresponding to compiled
Eqs. 2.10–2.15):

* **Pointwise differential and antiderivative identities (Eq. 2.14)**:
  For any solution $y$ of the Thomas-Fermi equation $y''(x) = y(x)^{3/2} / x^{1/2}$ on $(0, \infty)$
  with $y(x) \ge 0$, multiplication by $y(x)$ gives
  $y(x) y''(x) = y(x)^{5/2} / \sqrt{x}$ (Eq. 2.14), and hence
  $\frac{d}{dx}(y(x) y'(x)) = (y'(x))^2 + \frac{y(x)^{5/2}}{\sqrt{x}}$.
  Similarly, we establish the antiderivative identities underlying Eqs. (2.10), (2.11), and (2.13).
* **Integration by parts (Eq. 2.15) and the Energy Sum-Rule (Eq. 2.12 & Section 5)**:
  Both on finite intervals $[0, R]$ and on the half-line $(0, \infty)$, integrating
  $\frac{d}{dx}(y(x) y'(x))$ yields Eq. (2.15) and the energy sum-rule
  $\int_0^\infty \left[(y'(x))^2 + \frac{y(x)^{5/2}}{\sqrt{x}}\right] dx = B$ (Eq. 2.12),
  unconditionally from `IsThomasFermiBVPSolution y` and $y'(0) = -B$.
* **Integral Sum-Rules (Eqs. 2.10, 2.11, 2.13)**:
  Using the maximum-principle decay bound $y(x) \le 144 / x^3$ and derivative bound
  $-2304 / x^4 \le y'(x) < 0$ from `ExactResults`, we prove automatic integrability on
  $(0, \infty)$ and derive $\int_0^\infty \frac{y(x)^{3/2}}{\sqrt{x}} \, dx = B$ (Eq. 2.13),
  $\int_0^\infty \sqrt{x} \, y(x)^{3/2} \, dx = 1$ (Eq. 2.10), and
  $\int_0^\infty y(x) \, dx = \frac{1}{2} \int_0^\infty x^{3/2} y(x)^{3/2} \, dx$ (Eq. 2.11)
  with no extra decay or integrability hypotheses beyond `IsThomasFermiBVPSolution y`.
-/

@[expose] public section

namespace Papers.arxiv_2011_09889

open Set Filter Topology MeasureTheory

/-! ## Section 1: Pointwise Differential Identities (Eq. 2.14) -/

/-- A solution to the Thomas-Fermi equation on $(0, \infty)$ is differentiable at every $x > 0$. -/
theorem IsThomasFermiSolution.differentiableAt {y : ℝ → ℝ} (hy : IsThomasFermiSolution y)
    {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ y x :=
  (hy x hx).1

/-- The derivative $y'$ of a solution to the Thomas-Fermi equation on $(0, \infty)$ is
differentiable at every $x > 0$. -/
theorem IsThomasFermiSolution.differentiableAt_deriv {y : ℝ → ℝ} (hy : IsThomasFermiSolution y)
    {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ (deriv y) x :=
  (hy x hx).2.1

/-- A solution to the Thomas-Fermi equation on $(0, \infty)$ satisfies
$y''(x) = \mathrm{thomasFermiRHS}(y, x)$ for every $x > 0$. -/
theorem IsThomasFermiSolution.iteratedDeriv_two_eq {y : ℝ → ℝ} (hy : IsThomasFermiSolution y)
    {x : ℝ} (hx : 0 < x) : iteratedDeriv 2 y x = thomasFermiRHS y x :=
  (hy x hx).2.2

private theorem iteratedDeriv_two_eq_deriv_deriv (y : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 y x = deriv (deriv y) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- Antiderivative identity for Eq. (2.13): for any solution $y$ of the Thomas-Fermi equation and
$x > 0$, $y'$ has derivative $\mathrm{thomasFermiRHS}(y, x) = y(x)^{3/2} / x^{1/2}$ at $x$. -/
theorem hasDerivAt_deriv_eq_thomasFermiRHS {y : ℝ → ℝ} (hy : IsThomasFermiSolution y)
    {x : ℝ} (hx : 0 < x) : HasDerivAt (deriv y) (thomasFermiRHS y x) x := by
  have h := (hy.differentiableAt_deriv hx).hasDerivAt
  rwa [← iteratedDeriv_two_eq_deriv_deriv, hy.iteratedDeriv_two_eq hx] at h

/-- Antiderivative identity for Eq. (2.13) in $\sqrt{x}$ form: for any solution $y$ of the
Thomas-Fermi equation and $x > 0$, $y'$ has derivative $y(x)^{3/2} / \sqrt{x}$ at $x$. -/
theorem hasDerivAt_deriv_eq_div_sqrt {y : ℝ → ℝ} (hy : IsThomasFermiSolution y)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv y) (y x ^ ((3 : ℝ) / 2) / Real.sqrt x) x := by
  rw [← thomasFermiRHS_eq_div_sqrt]
  exact hasDerivAt_deriv_eq_thomasFermiRHS hy hx

private theorem mul_rpow_three_halves {a : ℝ} (ha : 0 ≤ a) :
    a * a ^ ((3 : ℝ) / 2) = a ^ ((5 : ℝ) / 2) := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · rw [zero_mul, Real.zero_rpow (by positivity)]
  · calc
      a * a ^ ((3 : ℝ) / 2) = a ^ (1 : ℝ) * a ^ ((3 : ℝ) / 2) := by rw [Real.rpow_one]
      _ = a ^ ((1 : ℝ) + (3 : ℝ) / 2) := (Real.rpow_add hpos 1 ((3 : ℝ) / 2)).symm
      _ = a ^ ((5 : ℝ) / 2) := by ring_nf

/-- **Equation (2.14)**: For any solution $y$ of the Thomas-Fermi equation (Eq. 1.1) and any
$x > 0$ with $y(x) \ge 0$,
$$y(x) \frac{d^2 y(x)}{dx^2} = \frac{y(x)^{5/2}}{\sqrt{x}}.$$ -/
theorem mul_iteratedDeriv_two_eq_div_sqrt {y : ℝ → ℝ} (hy : IsThomasFermiSolution y)
    {x : ℝ} (hx : 0 < x) (hyx : 0 ≤ y x) :
    y x * iteratedDeriv 2 y x = y x ^ ((5 : ℝ) / 2) / Real.sqrt x := by
  rw [hy.iteratedDeriv_two_eq hx, thomasFermiRHS_eq_div_sqrt, ← mul_div_assoc,
    mul_rpow_three_halves hyx]

/-- **Equation (2.14)** expressed in terms of `potentialEnergyDensity`:
$$y(x) y''(x) = \mathrm{potentialEnergyDensity}(y, x).$$ -/
theorem mul_iteratedDeriv_two_eq_potentialEnergyDensity {y : ℝ → ℝ}
    (hy : IsThomasFermiSolution y) {x : ℝ} (hx : 0 < x) (hyx : 0 ≤ y x) :
    y x * iteratedDeriv 2 y x = potentialEnergyDensity y x := by
  rw [potentialEnergyDensity_apply, mul_iteratedDeriv_two_eq_div_sqrt hy hx hyx]

/-- Antiderivative identity for Eqs. (2.12) and (2.15): for any solution $y$ of the Thomas-Fermi
equation and $x > 0$ with $y(x) \ge 0$,
$$\frac{d}{dx}\bigl(y(x) y'(x)\bigr) = (y'(x))^2 + \frac{y(x)^{5/2}}{\sqrt{x}}
  = \mathrm{energySumRuleIntegrand}(y, x).$$ -/
theorem hasDerivAt_mul_deriv_eq_energySumRuleIntegrand {y : ℝ → ℝ}
    (hy : IsThomasFermiSolution y) {x : ℝ} (hx : 0 < x) (hyx : 0 ≤ y x) :
    HasDerivAt (fun t => y t * deriv y t) (energySumRuleIntegrand y x) x := by
  have hy_deriv : HasDerivAt y (deriv y x) x := (hy.differentiableAt hx).hasDerivAt
  have hdy_deriv : HasDerivAt (deriv y) (y x ^ ((3 : ℝ) / 2) / Real.sqrt x) x :=
    hasDerivAt_deriv_eq_div_sqrt hy hx
  have hmul := hy_deriv.mul hdy_deriv
  have heq : deriv y x * deriv y x + y x * (y x ^ ((3 : ℝ) / 2) / Real.sqrt x) =
      energySumRuleIntegrand y x := by
    rw [energySumRuleIntegrand_apply, sq, ← mul_div_assoc, mul_rpow_three_halves hyx]
  rwa [heq] at hmul

/-- Antiderivative identity for Eq. (2.10): for any solution $y$ of the Thomas-Fermi equation and
$x > 0$,
$$\frac{d}{dx}\bigl(x y'(x) - y(x)\bigr) = \sqrt{x} \, y(x)^{3/2}.$$ -/
theorem hasDerivAt_mul_deriv_sub_self {y : ℝ → ℝ} (hy : IsThomasFermiSolution y)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t * deriv y t - y t) (Real.sqrt x * y x ^ ((3 : ℝ) / 2)) x := by
  have hy_deriv : HasDerivAt y (deriv y x) x := (hy.differentiableAt hx).hasDerivAt
  have hdy_deriv : HasDerivAt (deriv y) (y x ^ ((3 : ℝ) / 2) / Real.sqrt x) x :=
    hasDerivAt_deriv_eq_div_sqrt hy hx
  have hsub := ((hasDerivAt_id x).mul hdy_deriv).sub hy_deriv
  have hsqrt : Real.sqrt x ≠ 0 := Real.sqrt_ne_zero'.mpr hx
  have heq : 1 * deriv y x + id x * (y x ^ ((3 : ℝ) / 2) / Real.sqrt x) - deriv y x =
      Real.sqrt x * y x ^ ((3 : ℝ) / 2) := by
    change 1 * deriv y x + x * (y x ^ ((3 : ℝ) / 2) / Real.sqrt x) - deriv y x =
      Real.sqrt x * y x ^ ((3 : ℝ) / 2)
    have hx_eq : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx.le).symm
    calc
      1 * deriv y x + x * (y x ^ ((3 : ℝ) / 2) / Real.sqrt x) - deriv y x
        = x * (y x ^ ((3 : ℝ) / 2) / Real.sqrt x) := by ring
      _ = (Real.sqrt x * Real.sqrt x) * (y x ^ ((3 : ℝ) / 2) / Real.sqrt x) := by
           nth_rw 1 [hx_eq]
      _ = Real.sqrt x * y x ^ ((3 : ℝ) / 2) := by
          rw [mul_assoc, mul_div_cancel₀ _ hsqrt]
  rwa [heq] at hsub

/-- Antiderivative identity for Eq. (2.11): for any solution $y$ of the Thomas-Fermi equation and
$x > 0$,
$$\frac{d}{dx}\bigl(x^2 y'(x) - 2 x y(x)\bigr) = x^{3/2} y(x)^{3/2} - 2 y(x).$$ -/
theorem hasDerivAt_sq_mul_deriv_sub_two_mul {y : ℝ → ℝ} (hy : IsThomasFermiSolution y)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t ^ 2 * deriv y t - 2 * t * y t)
      (x ^ ((3 : ℝ) / 2) * y x ^ ((3 : ℝ) / 2) - 2 * y x) x := by
  have hy_deriv : HasDerivAt y (deriv y x) x := (hy.differentiableAt hx).hasDerivAt
  have hdy_deriv : HasDerivAt (deriv y) (thomasFermiRHS y x) x :=
    hasDerivAt_deriv_eq_thomasFermiRHS hy hx
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hsub := (hpow.mul hdy_deriv).sub (hlin.mul hy_deriv)
  have hx_rpow : x ^ 2 / x ^ ((1 : ℝ) / 2) = x ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_sub hx]
    norm_num
  have heq :
      (2 * x * deriv y x + x ^ 2 * thomasFermiRHS y x) - (2 * y x + 2 * x * deriv y x) =
        x ^ ((3 : ℝ) / 2) * y x ^ ((3 : ℝ) / 2) - 2 * y x := by
    rw [thomasFermiRHS_apply]
    calc
      (2 * x * deriv y x + x ^ 2 * (y x ^ ((3 : ℝ) / 2) / x ^ ((1 : ℝ) / 2))) -
          (2 * y x + 2 * x * deriv y x)
        = (x ^ 2 / x ^ ((1 : ℝ) / 2)) * y x ^ ((3 : ℝ) / 2) - 2 * y x := by ring
      _ = x ^ ((3 : ℝ) / 2) * y x ^ ((3 : ℝ) / 2) - 2 * y x := by rw [hx_rpow]
  rwa [heq] at hsub

/-! ## Section 2: Continuity and Nonnegativity Properties of BVP Solutions -/

/-- A solution to the Thomas-Fermi boundary-value problem is nonnegative on $[0, \infty)$. -/
theorem IsThomasFermiBVPSolution.nonneg_of_mem_Ici {y : ℝ → ℝ} (hy : IsThomasFermiBVPSolution y)
    {x : ℝ} (hx : x ∈ Ici (0 : ℝ)) : 0 ≤ y x := by
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hpos
  · rw [hy.boundary.1]
    exact zero_le_one
  · exact (hy.pos_on_Ioi x hpos).le

/-- The derivative $y'$ of a solution to the Thomas-Fermi boundary-value problem is continuous
on $[0, \infty)$. -/
theorem IsThomasFermiBVPSolution.continuousOn_deriv_Ici {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) : ContinuousOn (deriv y) (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hpos
  · exact hy.continuousWithinAt_deriv_zero
  · exact (hy.isSolution.differentiableAt_deriv hpos).continuousAt.continuousWithinAt

/-- The product $x \mapsto y(x) y'(x)$ is continuous on $[0, \infty)$ for any BVP solution $y$. -/
theorem IsThomasFermiBVPSolution.continuousOn_mul_deriv_Ici {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) :
    ContinuousOn (fun x => y x * deriv y x) (Ici 0) :=
  hy.continuousOn_Ici.mul hy.continuousOn_deriv_Ici

/-- For any function $y : \mathbb{R} \to \mathbb{R}$ and $x \in \mathbb{R}$,
$\mathrm{kineticEnergyDensity}(y, x) \ge 0$. -/
theorem kineticEnergyDensity_nonneg (y : ℝ → ℝ) (x : ℝ) :
    0 ≤ kineticEnergyDensity y x := by
  rw [kineticEnergyDensity_apply]
  exact sq_nonneg (deriv y x)

/-- For any BVP solution $y$ and $x \in [0, \infty)$,
$\mathrm{potentialEnergyDensity}(y, x) \ge 0$. -/
theorem IsThomasFermiBVPSolution.potentialEnergyDensity_nonneg {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) {x : ℝ} (hx : x ∈ Ici (0 : ℝ)) :
    0 ≤ potentialEnergyDensity y x := by
  rw [potentialEnergyDensity_apply]
  exact div_nonneg (Real.rpow_nonneg (hy.nonneg_of_mem_Ici hx) _) (Real.sqrt_nonneg x)

/-- For any BVP solution $y$ and $x \in [0, \infty)$,
$\mathrm{energySumRuleIntegrand}(y, x) \ge 0$. -/
theorem IsThomasFermiBVPSolution.energySumRuleIntegrand_nonneg {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) {x : ℝ} (hx : x ∈ Ici (0 : ℝ)) :
    0 ≤ energySumRuleIntegrand y x :=
  add_nonneg (kineticEnergyDensity_nonneg y x) (hy.potentialEnergyDensity_nonneg hx)

/-- For any BVP solution $y$ and $x \in [0, \infty)$, $\mathrm{thomasFermiRHS}(y, x) \ge 0$. -/
theorem IsThomasFermiBVPSolution.thomasFermiRHS_nonneg {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) {x : ℝ} (hx : x ∈ Ici (0 : ℝ)) :
    0 ≤ thomasFermiRHS y x := by
  rw [thomasFermiRHS_eq_div_sqrt]
  exact div_nonneg (Real.rpow_nonneg (hy.nonneg_of_mem_Ici hx) _) (Real.sqrt_nonneg x)

/-! ## Section 3: Integration by Parts (Eq. 2.15) and the Energy Sum-Rule (Eq. 2.12) -/

/-- On any finite interval $(0, R]$, the energy sum-rule integrand
$(y'(x))^2 + y(x)^{5/2}/\sqrt{x}$ is integrable for any BVP solution $y$. -/
theorem IsThomasFermiBVPSolution.integrableOn_Ioc_energySumRuleIntegrand {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) (R : ℝ) :
    IntegrableOn (energySumRuleIntegrand y) (Ioc 0 R) := by
  refine intervalIntegral.integrableOn_deriv_of_nonneg
    (hy.continuousOn_mul_deriv_Ici.mono Icc_subset_Ici_self) ?_ ?_
  · intro x hx
    exact hasDerivAt_mul_deriv_eq_energySumRuleIntegrand hy.isSolution hx.1
      (hy.nonneg_of_mem_Ici (mem_Ici.mpr hx.1.le))
  · intro x hx
    exact hy.energySumRuleIntegrand_nonneg (mem_Ici.mpr hx.1.le)

/-- Finite-interval form of Eqs. (2.12) and (2.15) on $[0, R]$ ($R \ge 0$):
$$\int_0^R \left((y'(x))^2 + \frac{y(x)^{5/2}}{\sqrt{x}}\right) dx = y(R) y'(R) - y(0) y'(0).$$ -/
theorem intervalIntegral_energySumRuleIntegrand_eq_sub {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in (0 : ℝ)..R, energySumRuleIntegrand y x) = y R * deriv y R - y 0 * deriv y 0 := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    (hy.continuousOn_mul_deriv_Ici.mono Icc_subset_Ici_self) ?_ ?_
  · intro x hx
    exact hasDerivAt_mul_deriv_eq_energySumRuleIntegrand hy.isSolution hx.1
      (hy.nonneg_of_mem_Ici (mem_Ici.mpr hx.1.le))
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
    exact hy.integrableOn_Ioc_energySumRuleIntegrand R

/-- Automatic integrability of the energy sum-rule integrand on $(0, \infty)$ for any BVP
solution $y$. -/
theorem integrableOn_energySumRuleIntegrand {y : ℝ → ℝ} (hy : IsThomasFermiBVPSolution y) :
    IntegrableOn (energySumRuleIntegrand y) (Ioi 0) := by
  have hderiv_tendsto := tendsto_deriv_atTop_zero_of_isThomasFermiBVPSolution hy
  have hprod_tendsto : Tendsto (fun x => y x * deriv y x) atTop (𝓝 0) := by
    simpa using hy.boundary.2.mul hderiv_tendsto
  exact integrableOn_Ioi_deriv_of_nonneg
    (hy.continuousOn_mul_deriv_Ici 0 self_mem_Ici)
    (fun _ hx => hasDerivAt_mul_deriv_eq_energySumRuleIntegrand hy.isSolution hx
      (hy.nonneg_of_mem_Ici (mem_Ici.mpr (le_of_lt hx))))
    (fun _ hx => hy.energySumRuleIntegrand_nonneg (mem_Ici.mpr (le_of_lt hx)))
    hprod_tendsto

/-- Automatic integrability of the kinetic-energy density $(y'(x))^2$ on $(0, \infty)$ for any BVP
solution $y$. -/
theorem integrableOn_kineticEnergyDensity {y : ℝ → ℝ} (hy : IsThomasFermiBVPSolution y) :
    IntegrableOn (kineticEnergyDensity y) (Ioi 0) := by
  have hint := integrableOn_energySumRuleIntegrand hy
  have hcont : ContinuousOn (kineticEnergyDensity y) (Ioi 0) :=
    (hy.continuousOn_deriv_Ici.pow 2).mono Ioi_subset_Ici_self
  refine hint.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (kineticEnergyDensity_nonneg y x), energySumRuleIntegrand_apply,
    kineticEnergyDensity_apply, ← potentialEnergyDensity_apply]
  exact le_add_of_nonneg_right (hy.potentialEnergyDensity_nonneg (mem_Ici.mpr (le_of_lt hx)))

/-- Automatic integrability of the potential-energy density $y(x)^{5/2}/\sqrt{x}$ on $(0, \infty)$
for any BVP solution $y$. -/
theorem integrableOn_potentialEnergyDensity {y : ℝ → ℝ} (hy : IsThomasFermiBVPSolution y) :
    IntegrableOn (potentialEnergyDensity y) (Ioi 0) := by
  have htotal := integrableOn_energySumRuleIntegrand hy
  have hkin := integrableOn_kineticEnergyDensity hy
  have hsub : IntegrableOn (fun x => energySumRuleIntegrand y x - kineticEnergyDensity y x)
      (Ioi 0) := htotal.sub hkin
  refine hsub.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp [energySumRuleIntegrand_apply, kineticEnergyDensity_apply, potentialEnergyDensity_apply]

/-- **Equation (2.12)** in terms of $y'(0)$: for any BVP solution $y$,
$$\int_0^\infty \left[\left(\frac{dy}{dx}\right)^2 + \frac{y(x)^{5/2}}{\sqrt{x}}\right] dx
  = -y'(0).$$ -/
theorem integral_energySumRuleIntegrand_eq_neg_deriv_zero {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) :
    (∫ x in Ioi 0, energySumRuleIntegrand y x) = -deriv y 0 := by
  have hderiv_tendsto := tendsto_deriv_atTop_zero_of_isThomasFermiBVPSolution hy
  have hprod_tendsto : Tendsto (fun x => y x * deriv y x) atTop (𝓝 0) := by
    simpa using hy.boundary.2.mul hderiv_tendsto
  have h := integral_Ioi_of_hasDerivAt_of_nonneg
    (hy.continuousOn_mul_deriv_Ici 0 self_mem_Ici)
    (fun _ hx => hasDerivAt_mul_deriv_eq_energySumRuleIntegrand hy.isSolution hx
      (hy.nonneg_of_mem_Ici (mem_Ici.mpr (le_of_lt hx))))
    (fun _ hx => hy.energySumRuleIntegrand_nonneg (mem_Ici.mpr (le_of_lt hx)))
    hprod_tendsto
  rw [h, hy.boundary.1, one_mul, zero_sub]

/-- **Equation (2.12)** (Section 2(g) and Section 5 Energy Sum-Rule): for any solution $y$ to the
Thomas-Fermi boundary-value problem with initial slope $y'(0) = -B$,
$$\int_0^\infty \left[\left(\frac{dy}{dx}\right)^2 + \frac{y(x)^{5/2}}{\sqrt{x}}\right] dx = B.$$ -/
theorem sum_rule_2_11 {y : ℝ → ℝ} {B : ℝ} (hy : IsThomasFermiBVPSolution y)
    (hB : deriv y 0 = -B) :
    (∫ x in Ioi 0, ((deriv y x) ^ 2 + y x ^ ((5 : ℝ) / 2) / Real.sqrt x)) = B := by
  have h := integral_energySumRuleIntegrand_eq_neg_deriv_zero hy
  simpa [energySumRuleIntegrand_apply, hB] using h

/-- **Equation (2.12)** expressed via `energySumRuleIntegral`:
$\mathrm{energySumRuleIntegral}(y) = B$. -/
theorem energySumRuleIntegral_eq {y : ℝ → ℝ} {B : ℝ} (hy : IsThomasFermiBVPSolution y)
    (hB : deriv y 0 = -B) :
    energySumRuleIntegral y = B := by
  change (∫ x in Ioi 0, energySumRuleIntegrand y x) = B
  rw [integral_energySumRuleIntegrand_eq_neg_deriv_zero hy, hB, neg_neg]

/-- **Equation (2.15)** (integration by parts on $(0, \infty)$): for any solution $y$ to the
Thomas-Fermi boundary-value problem,
$$\bigl(0 - y(0) y'(0)\bigr) - \int_0^\infty \left(\frac{dy}{dx}\right)^2 dx
  = \int_0^\infty \frac{y(x)^{5/2}}{\sqrt{x}} \, dx.$$ -/
theorem integration_by_parts_2_14 {y : ℝ → ℝ} (hy : IsThomasFermiBVPSolution y) :
    (0 - y 0 * deriv y 0) - (∫ x in Ioi 0, (deriv y x) ^ 2) =
      ∫ x in Ioi 0, y x ^ ((5 : ℝ) / 2) / Real.sqrt x := by
  have hkin := integrableOn_kineticEnergyDensity hy
  have hpot := integrableOn_potentialEnergyDensity hy
  have hsum := integral_energySumRuleIntegrand_eq_neg_deriv_zero hy
  have hadd : (∫ x in Ioi 0, energySumRuleIntegrand y x) =
      (∫ x in Ioi 0, kineticEnergyDensity y x) +
        (∫ x in Ioi 0, potentialEnergyDensity y x) :=
    integral_add hkin hpot
  rw [hadd] at hsum
  simp only [kineticEnergyDensity_apply, potentialEnergyDensity_apply] at hsum
  rw [hy.boundary.1]
  linarith

/-! ## Section 4: Sum-Rule Equation (2.13) -/

/-- Automatic integrability of $\mathrm{thomasFermiRHS}(y, x) = y(x)^{3/2}/x^{1/2}$ on $(0, \infty)$
for any BVP solution $y$. -/
theorem integrableOn_thomasFermiRHS {y : ℝ → ℝ} (hy : IsThomasFermiBVPSolution y) :
    IntegrableOn (thomasFermiRHS y) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg
    hy.continuousWithinAt_deriv_zero
    (fun _ hx => hasDerivAt_deriv_eq_thomasFermiRHS hy.isSolution hx)
    (fun _ hx => hy.thomasFermiRHS_nonneg (mem_Ici.mpr (le_of_lt hx)))
    (tendsto_deriv_atTop_zero_of_isThomasFermiBVPSolution hy)

/-- **Equation (2.13)** in terms of $y'(0)$: for any BVP solution $y$,
$$\int_0^\infty \frac{y(x)^{3/2}}{\sqrt{x}} \, dx = -y'(0).$$ -/
theorem integral_thomasFermiRHS_eq_neg_deriv_zero {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) :
    (∫ x in Ioi 0, thomasFermiRHS y x) = -deriv y 0 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg
    hy.continuousWithinAt_deriv_zero
    (fun _ hx => hasDerivAt_deriv_eq_thomasFermiRHS hy.isSolution hx)
    (fun _ hx => hy.thomasFermiRHS_nonneg (mem_Ici.mpr (le_of_lt hx)))
    (tendsto_deriv_atTop_zero_of_isThomasFermiBVPSolution hy)
  rw [h, zero_sub]

/-- **Equation (2.13)**: for any solution $y$ to the Thomas-Fermi boundary-value problem with
initial slope $y'(0) = -B$,
$$\int_0^\infty \frac{y(x)^{3/2}}{\sqrt{x}} \, dx = B.$$ -/
theorem sum_rule_2_12 {y : ℝ → ℝ} {B : ℝ} (hy : IsThomasFermiBVPSolution y)
    (hB : deriv y 0 = -B) :
    (∫ x in Ioi 0, y x ^ ((3 : ℝ) / 2) / Real.sqrt x) = B := by
  have h := integral_thomasFermiRHS_eq_neg_deriv_zero hy
  simp_rw [← thomasFermiRHS_eq_div_sqrt, h, hB, neg_neg]

/-- Corollary combining Eqs. (2.12) and (2.13): for any solution $y$ to the Thomas-Fermi
boundary-value problem,
$$\int_0^\infty \left(\frac{dy}{dx}\right)^2 dx
  = \int_0^\infty \frac{y(x)^{3/2} - y(x)^{5/2}}{\sqrt{x}} \, dx.$$ -/
theorem integral_kineticEnergyDensity_eq_sub_rpow {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) :
    (∫ x in Ioi 0, (deriv y x) ^ 2) =
      ∫ x in Ioi 0, (y x ^ ((3 : ℝ) / 2) - y x ^ ((5 : ℝ) / 2)) / Real.sqrt x := by
  have hpot := integrableOn_potentialEnergyDensity hy
  have hrhs := integrableOn_thomasFermiRHS hy
  have hrhs' : IntegrableOn (fun x => y x ^ ((3 : ℝ) / 2) / Real.sqrt x) (Ioi 0) := by
    rwa [← funext (thomasFermiRHS_eq_div_sqrt y)]
  have hpot' : IntegrableOn (fun x => y x ^ ((5 : ℝ) / 2) / Real.sqrt x) (Ioi 0) := by
    rwa [← funext (potentialEnergyDensity_apply y)]
  have h14 := integration_by_parts_2_14 hy
  have h12 := integral_thomasFermiRHS_eq_neg_deriv_zero hy
  simp_rw [thomasFermiRHS_eq_div_sqrt] at h12
  rw [hy.boundary.1, one_mul, zero_sub, ← h12] at h14
  have hsub :
      (∫ x in Ioi 0, (y x ^ ((3 : ℝ) / 2) - y x ^ ((5 : ℝ) / 2)) / Real.sqrt x) =
        (∫ x in Ioi 0, y x ^ ((3 : ℝ) / 2) / Real.sqrt x) -
          (∫ x in Ioi 0, y x ^ ((5 : ℝ) / 2) / Real.sqrt x) := by
    simp_rw [sub_div]
    exact integral_sub hrhs' hpot'
  linarith

/-! ## Section 5: Sum-Rule Equation (2.10) -/

/-- Automatic integrability of $\sqrt{x} \, y(x)^{3/2}$ on $(0, \infty)$ for any BVP solution
$y$. -/
theorem integrableOn_sqrt_mul_rpow_three_halves {y : ℝ → ℝ} (hy : IsThomasFermiBVPSolution y) :
    IntegrableOn (fun x => Real.sqrt x * y x ^ ((3 : ℝ) / 2)) (Ioi 0) := by
  have hcont : ContinuousOn (fun x => x * deriv y x - y x) (Ici 0) :=
    (continuousOn_id.mul hy.continuousOn_deriv_Ici).sub hy.continuousOn_Ici
  have hlim : Tendsto (fun x => x * deriv y x - y x) atTop (𝓝 0) := by
    simpa using (tendsto_mul_deriv_atTop_zero_of_isThomasFermiBVPSolution hy).sub hy.boundary.2
  exact integrableOn_Ioi_deriv_of_nonneg
    (hcont 0 self_mem_Ici)
    (fun _ hx => hasDerivAt_mul_deriv_sub_self hy.isSolution hx)
    (fun x hx => mul_nonneg (Real.sqrt_nonneg x)
      (Real.rpow_nonneg (hy.nonneg_of_mem_Ici (mem_Ici.mpr (le_of_lt hx))) _))
    hlim

/-- **Equation (2.10)**: for any solution $y$ to the Thomas-Fermi boundary-value problem,
$$\int_0^\infty \sqrt{x} \, y(x)^{3/2} \, dx = 1.$$ -/
theorem sum_rule_2_9 {y : ℝ → ℝ} (hy : IsThomasFermiBVPSolution y) :
    (∫ x in Ioi 0, Real.sqrt x * y x ^ ((3 : ℝ) / 2)) = 1 := by
  have hcont : ContinuousOn (fun x => x * deriv y x - y x) (Ici 0) :=
    (continuousOn_id.mul hy.continuousOn_deriv_Ici).sub hy.continuousOn_Ici
  have hlim : Tendsto (fun x => x * deriv y x - y x) atTop (𝓝 0) := by
    simpa using (tendsto_mul_deriv_atTop_zero_of_isThomasFermiBVPSolution hy).sub hy.boundary.2
  have h := integral_Ioi_of_hasDerivAt_of_nonneg
    (hcont 0 self_mem_Ici)
    (fun _ hx => hasDerivAt_mul_deriv_sub_self hy.isSolution hx)
    (fun x hx => mul_nonneg (Real.sqrt_nonneg x)
      (Real.rpow_nonneg (hy.nonneg_of_mem_Ici (mem_Ici.mpr (le_of_lt hx))) _))
    hlim
  rw [h, hy.boundary.1]
  ring

/-! ## Section 6: Sum-Rule Equation (2.11) and Automatic Integrability on $(0, \infty)$ -/

/-- Continuity of $x \mapsto x^{3/2} y(x)^{3/2} - 2 y(x)$ on $[0, \infty)$ for any BVP
solution $y$. -/
theorem IsThomasFermiBVPSolution.continuousOn_rpow_mul_rpow_sub_two_mul {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) :
    ContinuousOn (fun x => x ^ ((3 : ℝ) / 2) * y x ^ ((3 : ℝ) / 2) - 2 * y x) (Ici 0) := by
  have hx : ContinuousOn (fun x : ℝ => x ^ ((3 : ℝ) / 2)) (Ici 0) :=
    continuousOn_id.rpow_const (fun _ _ => Or.inr (by positivity))
  have hy_rpow : ContinuousOn (fun x : ℝ => y x ^ ((3 : ℝ) / 2)) (Ici 0) :=
    hy.continuousOn_Ici.rpow_const (fun _ _ => Or.inr (by positivity))
  exact (hx.mul hy_rpow).sub (continuousOn_const.mul hy.continuousOn_Ici)

/-- Finite-interval identity for Eq. (2.11) on $(0, R]$ ($R \ge 0$):
$$\int_{x \in \mathrm{Ioc}\,0\,R} \left(x^{3/2} y(x)^{3/2} - 2 y(x)\right) dx
  = R^2 y'(R) - 2 R y(R).$$ -/
theorem setIntegral_Ioc_rpow_three_halves_sub_two_mul {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in Ioc 0 R, (x ^ ((3 : ℝ) / 2) * y x ^ ((3 : ℝ) / 2) - 2 * y x)) =
      R ^ 2 * deriv y R - 2 * R * y R := by
  have hcont_g : ContinuousOn (fun t => t ^ 2 * deriv y t - 2 * t * y t) (Ici 0) :=
    ((continuousOn_id.pow 2).mul hy.continuousOn_deriv_Ici).sub
      ((continuousOn_const.mul continuousOn_id).mul hy.continuousOn_Ici)
  have hint : IntervalIntegrable
      (fun x => x ^ ((3 : ℝ) / 2) * y x ^ ((3 : ℝ) / 2) - 2 * y x) volume 0 R :=
    (hy.continuousOn_rpow_mul_rpow_sub_two_mul.mono
      (by rw [uIcc_of_le hR]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    (hcont_g.mono Icc_subset_Ici_self)
    (fun _ hx => hasDerivAt_sq_mul_deriv_sub_two_mul hy.isSolution hx.1)
    hint
  rw [intervalIntegral.integral_of_le hR] at hftc
  simpa using hftc

/-- Automatic integrability of any Thomas-Fermi BVP solution $y$ on $(0, \infty)$, via
continuity on $[0, 1]$ and the singular-solution bound $0 < y(x) \le 144 / x^3$ on $(1, \infty)$. -/
theorem integrableOn_of_isThomasFermiBVPSolution {y : ℝ → ℝ} (hy : IsThomasFermiBVPSolution y) :
    IntegrableOn y (Ioi 0) := by
  have hIoc : IntegrableOn y (Ioc 0 1) :=
    (hy.continuousOn_Ici.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdom : IntegrableOn (fun x : ℝ => (144 : ℝ) * x ^ (-3 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul 144
  have hIoi : IntegrableOn y (Ioi 1) := by
    refine hdom.mono'
      ((hy.continuousOn_Ici.mono (Ioi_subset_Ici zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    rw [Real.norm_of_nonneg (hy.pos_on_Ioi x hx_pos).le]
    have hle : y x ≤ 144 / x ^ 3 := le_singularSolution_of_isThomasFermiBVPSolution hy hx_pos
    have hpow : (144 : ℝ) / x ^ 3 = 144 * x ^ (-3 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast x 3, ← Real.rpow_neg hx_pos.le]
      norm_num
    rwa [hpow] at hle
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  exact hIoc.union hIoi

/-- Automatic integrability of $x^{3/2} y(x)^{3/2}$ on $(0, \infty)$ for any Thomas-Fermi BVP
solution $y$, via continuity on $[0, 1]$ and $x^{3/2} y(x)^{3/2} \le 1728 / x^3$ on
$(1, \infty)$. -/
theorem integrableOn_rpow_three_halves_mul_of_isThomasFermiBVPSolution {y : ℝ → ℝ}
    (hy : IsThomasFermiBVPSolution y) :
    IntegrableOn (fun x => x ^ ((3 : ℝ) / 2) * y x ^ ((3 : ℝ) / 2)) (Ioi 0) := by
  have hcont : ContinuousOn (fun x => x ^ ((3 : ℝ) / 2) * y x ^ ((3 : ℝ) / 2)) (Ici 0) :=
    (continuousOn_id.rpow_const (fun _ _ => Or.inr (by positivity))).mul
      (hy.continuousOn_Ici.rpow_const (fun _ _ => Or.inr (by positivity)))
  have hIoc : IntegrableOn (fun x => x ^ ((3 : ℝ) / 2) * y x ^ ((3 : ℝ) / 2)) (Ioc 0 1) :=
    (hcont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdom : IntegrableOn (fun x : ℝ => (1728 : ℝ) * x ^ (-3 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul 1728
  have hIoi : IntegrableOn (fun x => x ^ ((3 : ℝ) / 2) * y x ^ ((3 : ℝ) / 2)) (Ioi 1) := by
    refine hdom.mono'
      ((hcont.mono (Ioi_subset_Ici zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    have hyx_pos : 0 < y x := hy.pos_on_Ioi x hx_pos
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _)
      (Real.rpow_nonneg hyx_pos.le _))]
    have hle : y x ≤ 144 / x ^ 3 := le_singularSolution_of_isThomasFermiBVPSolution hy hx_pos
    have hrpow_le : y x ^ ((3 : ℝ) / 2) ≤ (144 / x ^ 3) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow hyx_pos.le hle (by norm_num)
    have h144 : (144 : ℝ) ^ ((3 : ℝ) / 2) = 1728 := by
      have h12 : (144 : ℝ) = (12 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h12, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
      norm_num
    have hcalc : x ^ ((3 : ℝ) / 2) * (144 / x ^ 3) ^ ((3 : ℝ) / 2) = 1728 * x ^ (-3 : ℝ) := by
      rw [Real.div_rpow (by norm_num) (by positivity), h144, ← Real.rpow_natCast x 3,
        ← Real.rpow_mul hx_pos.le, mul_div_assoc', mul_comm (x ^ ((3 : ℝ) / 2)) 1728,
        mul_div_assoc, ← Real.rpow_sub hx_pos]
      norm_num
    calc
      x ^ ((3 : ℝ) / 2) * y x ^ ((3 : ℝ) / 2)
        ≤ x ^ ((3 : ℝ) / 2) * (144 / x ^ 3) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hx_pos.le _)
      _ = 1728 * x ^ (-3 : ℝ) := hcalc
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  exact hIoc.union hIoi

/-- **Equation (2.11)**: for any solution $y$ to the Thomas-Fermi boundary-value problem,
$$\int_0^\infty y(x) \, dx = \frac{1}{2} \int_0^\infty x^{3/2} y(x)^{3/2} \, dx.$$ -/
theorem sum_rule_2_10 {y : ℝ → ℝ} (hy : IsThomasFermiBVPSolution y) :
    (∫ x in Ioi 0, y x) =
      (1 / 2 : ℝ) * ∫ x in Ioi 0, x ^ ((3 : ℝ) / 2) * y x ^ ((3 : ℝ) / 2) := by
  have h_xy := tendsto_mul_self_atTop_zero_of_isThomasFermiBVPSolution hy
  have h_x2dy := tendsto_sq_mul_deriv_atTop_zero_of_isThomasFermiBVPSolution hy
  have hy_int := integrableOn_of_isThomasFermiBVPSolution hy
  have h_x32_int := integrableOn_rpow_three_halves_mul_of_isThomasFermiBVPSolution hy
  have hcont_g : ContinuousOn (fun t => t ^ 2 * deriv y t - 2 * t * y t) (Ici 0) :=
    ((continuousOn_id.pow 2).mul hy.continuousOn_deriv_Ici).sub
      ((continuousOn_const.mul continuousOn_id).mul hy.continuousOn_Ici)
  have hlim_g : Tendsto (fun t => t ^ 2 * deriv y t - 2 * t * y t) atTop (𝓝 0) := by
    have h2xy : Tendsto (fun t => 2 * t * y t) atTop (𝓝 0) := by
      simpa [mul_assoc] using h_xy.const_mul (2 : ℝ)
    simpa using h_x2dy.sub h2xy
  have hint_g' : IntegrableOn
      (fun x => x ^ ((3 : ℝ) / 2) * y x ^ ((3 : ℝ) / 2) - 2 * y x) (Ioi 0) :=
    h_x32_int.sub (hy_int.const_mul 2)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (hcont_g 0 self_mem_Ici)
    (fun _ hx => hasDerivAt_sq_mul_deriv_sub_two_mul hy.isSolution hx)
    hint_g'
    hlim_g
  have h0 : (0 : ℝ) - ((0 : ℝ) ^ 2 * deriv y 0 - 2 * 0 * y 0) = 0 := by ring
  rw [h0] at h
  have hsub : (∫ x in Ioi 0, (x ^ ((3 : ℝ) / 2) * y x ^ ((3 : ℝ) / 2) - 2 * y x)) =
      (∫ x in Ioi 0, x ^ ((3 : ℝ) / 2) * y x ^ ((3 : ℝ) / 2)) -
        2 * (∫ x in Ioi 0, y x) := by
    rw [integral_sub h_x32_int (hy_int.const_mul 2), integral_const_mul]
  rw [hsub] at h
  linarith

end Papers.arxiv_2011_09889
