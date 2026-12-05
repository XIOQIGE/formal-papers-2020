module

public import Papers.arxiv_2011_09889.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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
# Dynamic Consistency and Approximate Rational Solutions to the Thomas-Fermi Equation

This module formalizes the mathematical results of Sections 3, 4(a), and 4(b) of
Ronald E. Mickens and Isom H. Herron, *"Dynamically Consistent Approximate Rational Solutions
to the Thomas-Fermi Equation"* (`arXiv:2011.09889v1`):

* **Section 3 (Eqs. 3.1–3.4)**: General structural lemmas for dynamic consistency
  (`IsDynamicallyConsistent` and `IsDynamicallyConsistentWith`), the embedding of
  rational functions of $x$ into rational functions of $\sqrt{x}$ on $[0, \infty)$, and the
  origin inequality $0 < y(0) \le 1$ implied by the monotonicity condition (Eq. 3.2).
* **Section 4(a) (Eq. 4.1)**: Complete verification of all five dynamic consistency conditions
  (i)–(v) for the first rational approximation
  $y_a^{(1)}(x) = \left(1 + Bx + \frac{1}{144} x^3\right)^{-1}$ for $B^3 \ge \frac{1}{48}$,
  instantiated at $B = 1.588071$ and $B = 1.588071022611375$.
* **Section 4(b) (Eqs. 4.2–4.3)**: Complete verification of all five dynamic consistency
  conditions (i)–(v) for the second rational approximation
  $y_a^{(2)}(x) = \left(1 + Bx - \frac{4}{3} x^{3/2} + Cx^2 + \frac{1}{144} x^3\right)^{-1}$
  with $C = B^2/2$ for $B^3 \ge \frac{259}{144}$, instantiated at $B = 1.588071$ and
  $B = 1.588071022611375$.
-/

@[expose] public section

namespace Papers.arxiv_2011_09889

open Set Filter Topology Asymptotics
open scoped Polynomial

/-! ## Section 3: General Properties of Dynamic Consistency -/

/-- Dynamic consistency between two systems is symmetric upon swapping the systems and their
corresponding properties (Section 3, lines 305–319). -/
theorem isDynamicallyConsistent_symm {α β : Type*} {Pα : α → Prop} {Pβ : β → Prop}
    {A : α} {B : β} :
    IsDynamicallyConsistent Pα Pβ A B ↔ IsDynamicallyConsistent Pβ Pα B A :=
  and_comm

/-- First projection of `IsDynamicallyConsistent`. -/
theorem isDynamicallyConsistent_fst {α β : Type*} {Pα : α → Prop} {Pβ : β → Prop}
    {A : α} {B : β} (h : IsDynamicallyConsistent Pα Pβ A B) : Pα A :=
  h.1

/-- Second projection of `IsDynamicallyConsistent`. -/
theorem isDynamicallyConsistent_snd {α β : Type*} {Pα : α → Prop} {Pβ : β → Prop}
    {A : α} {B : β} (h : IsDynamicallyConsistent Pα Pβ A B) : Pβ B :=
  h.2

/-- Homogeneous dynamic consistency `IsDynamicallyConsistentWith P A B` is the specialization
of `IsDynamicallyConsistent` to a single type and property. -/
theorem isDynamicallyConsistentWith_eq {α : Type*} (P : α → Prop) (A B : α) :
    IsDynamicallyConsistentWith P A B = IsDynamicallyConsistent P P A B :=
  rfl

/-- Reflexivity of `IsDynamicallyConsistentWith` on any system satisfying property `P`. -/
theorem isDynamicallyConsistentWith_refl {α : Type*} {P : α → Prop} {A : α} (hA : P A) :
    IsDynamicallyConsistentWith P A A :=
  ⟨hA, hA⟩

/-- Symmetry of `IsDynamicallyConsistentWith`. -/
theorem isDynamicallyConsistentWith_symm {α : Type*} {P : α → Prop} {A B : α} :
    IsDynamicallyConsistentWith P A B ↔ IsDynamicallyConsistentWith P B A :=
  and_comm

/-- Transitivity of `IsDynamicallyConsistentWith`. -/
theorem isDynamicallyConsistentWith_trans {α : Type*} {P : α → Prop} {A B C : α}
    (hAB : IsDynamicallyConsistentWith P A B) (hBC : IsDynamicallyConsistentWith P B C) :
    IsDynamicallyConsistentWith P A C :=
  ⟨hAB.1, hBC.2⟩

/-- Every function that is rational in $x$ on $[0, \infty)$ is also rational in $\sqrt{x}$ on
$[0, \infty)$ by composing the numerator and denominator polynomials with $X^2$
(Section 3, condition (iv), lines 339–340). -/
theorem isRationalInSqrtX_of_isRationalInX {y : ℝ → ℝ} (h : IsRationalInX y) :
    IsRationalInSqrtX y := by
  rcases h with ⟨P, Q, hPQ⟩
  refine ⟨P.comp (Polynomial.X ^ 2), Q.comp (Polynomial.X ^ 2), fun x hx => ?_⟩
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  simp only [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, hsq]
  exact hPQ x hx

/-- The monotonicity bounds on $[0, \infty)$ imply in particular the literal origin inequality
$0 < y(0) \le 1$ printed in Eq. (3.2). -/
theorem zero_bounds_of_satisfiesMonotonicityBounds {B : ℝ} {y : ℝ → ℝ}
    (h : SatisfiesMonotonicityBounds B y) :
    0 < y 0 ∧ y 0 ≤ 1 :=
  h.1 0 (le_refl 0)

/-! ## Section 4(a): Dynamic Consistency of the First Rational Approximation $y_a^{(1)}$ -/

/-- If $B^3 \ge c > 0$, then $B > 0$. -/
private theorem pos_of_cube_ge {B c : ℝ} (hc : 0 < c) (hB : c ≤ B ^ 3) : 0 < B := by
  by_contra! hle
  have hcube : B ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hle
  linarith

/-- For $B \ge 0$ and $x \ge 0$, the denominator $D_1(B, x) = 1 + Bx + \frac{1}{144} x^3$
satisfies $D_1(B, x) \ge 1$ (Eq. 4.1). -/
theorem denom1_ge_one {B x : ℝ} (hB : 0 ≤ B) (hx : 0 ≤ x) :
    1 ≤ denom1 B x := by
  rw [denom1_apply]
  have h1 : 0 ≤ B * x := mul_nonneg hB hx
  have h2 : 0 ≤ (1 / 144 : ℝ) * x ^ 3 := by positivity
  linarith

/-- For $B \ge 0$ and $x \ge 0$, the denominator $D_1(B, x)$ is strictly positive. -/
theorem denom1_pos {B x : ℝ} (hB : 0 ≤ B) (hx : 0 ≤ x) :
    0 < denom1 B x :=
  lt_of_lt_of_le zero_lt_one (denom1_ge_one hB hx)

/-- For $B \ge 0$ and $x \ge 0$, the denominator $D_1(B, x)$ is nonzero. -/
theorem denom1_ne_zero {B x : ℝ} (hB : 0 ≤ B) (hx : 0 ≤ x) :
    denom1 B x ≠ 0 :=
  ne_of_gt (denom1_pos hB hx)

/-- Derivative of $D_1(B, x) = 1 + Bx + \frac{1}{144} x^3$ with respect to $x$:
$\frac{d}{dx} D_1(B, x) = B + \frac{1}{48} x^2$. -/
theorem hasDerivAt_denom1 (B x : ℝ) :
    HasDerivAt (denom1 B) (B + (1 / 48 : ℝ) * x ^ 2) x := by
  have hfn : denom1 B = fun t => 1 + B * t + (1 / 144 : ℝ) * t ^ 3 :=
    funext (denom1_apply B)
  rw [hfn]
  have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + B * t) (0 + B * 1) x :=
    (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul B)
  have h2 : HasDerivAt (fun t : ℝ => (1 / 144 : ℝ) * t ^ 3)
      ((1 / 144 : ℝ) * ((3 : ℕ) * x ^ (3 - 1))) x :=
    (hasDerivAt_pow 3 x).const_mul (1 / 144 : ℝ)
  convert h1.add h2 using 1
  push_cast
  ring

/-- Pointwise derivative formula for `denom1 B`. -/
theorem deriv_denom1 (B x : ℝ) :
    deriv (denom1 B) x = B + (1 / 48 : ℝ) * x ^ 2 :=
  (hasDerivAt_denom1 B x).deriv

/-- Derivative of the first rational approximation $y_a^{(1)}(B, x) = 1 / D_1(B, x)$ at any point
where $D_1(B, x) \ne 0$:
$\frac{d}{dx} y_a^{(1)}(B, x) = -\frac{B + \frac{1}{48} x^2}{D_1(B, x)^2}$. -/
theorem hasDerivAt_approxSol1 {B x : ℝ} (hD : denom1 B x ≠ 0) :
    HasDerivAt (approxSol1 B) (-(B + (1 / 48 : ℝ) * x ^ 2) / (denom1 B x) ^ 2) x := by
  have hfn : approxSol1 B = fun t => (denom1 B t)⁻¹ := by
    ext t
    exact one_div (denom1 B t)
  rw [hfn]
  exact (hasDerivAt_denom1 B x).inv hD

/-- Pointwise derivative formula for `approxSol1 B`. -/
theorem deriv_approxSol1 {B x : ℝ} (hD : denom1 B x ≠ 0) :
    deriv (approxSol1 B) x = -(B + (1 / 48 : ℝ) * x ^ 2) / (denom1 B x) ^ 2 :=
  (hasDerivAt_approxSol1 hD).deriv

/-- At $x = 0$, the derivative of $y_a^{(1)}(B, x)$ equals $-B$ (Eq. 3.1). -/
@[simp]
theorem deriv_approxSol1_zero (B : ℝ) :
    deriv (approxSol1 B) 0 = -B := by
  have hD : denom1 B 0 ≠ 0 := by simp
  rw [deriv_approxSol1 hD, denom1_zero]
  ring

/-- **Condition (i) for $y_a^{(1)}$ (Eq. 3.1)**: $y_a^{(1)}(B, 0) = 1$ and
$\frac{d}{dx} y_a^{(1)}(B, 0) = -B$. -/
theorem satisfiesInitialConditions_approxSol1 (B : ℝ) :
    SatisfiesInitialConditions B (approxSol1 B) :=
  ⟨approxSol1_zero B, deriv_approxSol1_zero B⟩

/-- For $B \ge 0$ and $x \ge 0$, $y_a^{(1)}(B, x) > 0$. -/
theorem approxSol1_pos {B x : ℝ} (hB : 0 ≤ B) (hx : 0 ≤ x) :
    0 < approxSol1 B x := by
  have hD : 0 < denom1 B x := denom1_pos hB hx
  change 0 < 1 / denom1 B x
  exact one_div_pos.mpr hD

/-- For $B \ge 0$ and $x \ge 0$, $y_a^{(1)}(B, x) \le 1$. -/
theorem approxSol1_le_one {B x : ℝ} (hB : 0 ≤ B) (hx : 0 ≤ x) :
    approxSol1 B x ≤ 1 := by
  have hD : 1 ≤ denom1 B x := denom1_ge_one hB hx
  change 1 / denom1 B x ≤ 1
  exact div_le_one_of_le₀ hD (by positivity)

/-- For $B > 0$ and $x \ge 0$, $\frac{d}{dx} y_a^{(1)}(B, x) < 0$. -/
theorem deriv_approxSol1_lt_zero {B x : ℝ} (hB : 0 < B) (hx : 0 ≤ x) :
    deriv (approxSol1 B) x < 0 := by
  have hD : 0 < denom1 B x := denom1_pos hB.le hx
  rw [deriv_approxSol1 hD.ne']
  have hnum : 0 < B + (1 / 48 : ℝ) * x ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (sq_pos_of_pos hD)

/-- Algebraic non-negativity identity underlying $-B \le \frac{d}{dx} y_a^{(1)}(B, x)$:
$$B D_1(B, x)^2 - \left(B + \frac{1}{48} x^2\right)
  = 2 B^2 x + \left(B^3 - \frac{1}{48}\right) x^2 + \frac{B}{72} x^3
    + \frac{B^2}{72} x^4 + \frac{B}{20736} x^6.$$ -/
theorem denom1_deriv_lower_bound_identity (B x : ℝ) :
    B * (denom1 B x) ^ 2 - (B + (1 / 48 : ℝ) * x ^ 2) =
      2 * B ^ 2 * x + (B ^ 3 - 1 / 48) * x ^ 2 + (B / 72) * x ^ 3 +
        (B ^ 2 / 72) * x ^ 4 + (B / 20736) * x ^ 6 := by
  rw [denom1_apply]
  ring

/-- For $B^3 \ge \frac{1}{48}$ and $x \ge 0$, $-B \le \frac{d}{dx} y_a^{(1)}(B, x)$. -/
theorem neg_B_le_deriv_approxSol1 {B x : ℝ} (hB : 1 / 48 ≤ B ^ 3) (hx : 0 ≤ x) :
    -B ≤ deriv (approxSol1 B) x := by
  have hB0 : 0 < B := pos_of_cube_ge (by norm_num) hB
  have hD : 0 < denom1 B x := denom1_pos hB0.le hx
  rw [deriv_approxSol1 hD.ne', le_div_iff₀ (sq_pos_of_pos hD)]
  have hdiff : 0 ≤ B * (denom1 B x) ^ 2 - (B + (1 / 48 : ℝ) * x ^ 2) := by
    rw [denom1_deriv_lower_bound_identity]
    have hB3 : 0 ≤ B ^ 3 - 1 / 48 := sub_nonneg.mpr hB
    positivity
  linarith

/-- **Condition (ii) for $y_a^{(1)}$ (Eq. 3.2)**: For $B^3 \ge \frac{1}{48}$,
$0 < y_a^{(1)}(B, x) \le 1$ and $-B \le \frac{d}{dx} y_a^{(1)}(B, x) < 0$ for all $x \ge 0$. -/
theorem satisfiesMonotonicityBounds_approxSol1 {B : ℝ} (hB : 1 / 48 ≤ B ^ 3) :
    SatisfiesMonotonicityBounds B (approxSol1 B) := by
  have hB0 : 0 < B := pos_of_cube_ge (by norm_num) hB
  refine ⟨fun x hx => ⟨approxSol1_pos hB0.le hx, approxSol1_le_one hB0.le hx⟩,
    fun x hx => ⟨neg_B_le_deriv_approxSol1 hB hx, deriv_approxSol1_lt_zero hB0 hx⟩⟩

/-- **Condition (iii) for $y_a^{(1)}$ (Eq. 3.3)**: $y_a^{(1)}(B, x)$ satisfies the Sommerfeld
large-$x$ asymptotic relation $\lim_{x \to \infty} x^3 y_a^{(1)}(B, x) = 144$. -/
theorem hasSommerfeldAsymptotics_approxSol1 (B : ℝ) :
    HasSommerfeldAsymptotics (approxSol1 B) := by
  have h_inv2 : Tendsto (fun x : ℝ => (x ^ 2)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop
  have h_inv3 : Tendsto (fun x : ℝ => (x ^ 3)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).inv_tendsto_atTop
  have h_den : Tendsto (fun x : ℝ => (x ^ 3)⁻¹ + B * (x ^ 2)⁻¹ + (1 / 144 : ℝ))
      atTop (𝓝 (1 / 144 : ℝ)) := by
    simpa using (h_inv3.add (h_inv2.const_mul B)).add tendsto_const_nhds
  have h_lim : Tendsto (fun x : ℝ => 1 / ((x ^ 3)⁻¹ + B * (x ^ 2)⁻¹ + (1 / 144 : ℝ)))
      atTop (𝓝 144) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div h_den (by norm_num)
    norm_num at h
    exact h
  refine h_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [approxSol1_apply]
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx.ne'
  field_simp

/-- **Condition (iv) for $y_a^{(1)}$ (Section 3, line 340)**: For $B \ge 0$, $y_a^{(1)}(B, x)$ is a
rational function of $x$ on $[0, \infty)$ with nowhere-vanishing denominator. -/
theorem isRationalInX_approxSol1 {B : ℝ} (hB : 0 ≤ B) :
    IsRationalInX (approxSol1 B) := by
  refine ⟨1, 1 + Polynomial.C B * Polynomial.X +
    Polynomial.C (1 / 144 : ℝ) * Polynomial.X ^ 3, fun x hx => ?_⟩
  have h_eval : (1 + Polynomial.C B * Polynomial.X +
      Polynomial.C (1 / 144 : ℝ) * Polynomial.X ^ 3).eval x = denom1 B x := by
    simp [denom1_apply]
  rw [h_eval, Polynomial.eval_one]
  exact ⟨denom1_ne_zero hB hx, rfl⟩

/-- Exact remainder factorization for the small-$x$ linear expansion of $y_a^{(1)}(B, x)$:
$$y_a^{(1)}(B, x) - (1 - Bx)
  = \frac{\left(B^2 - \frac{1}{144} x + \frac{B}{144} x^2\right) x^2}{D_1(B, x)}.$$ -/
theorem approxSol1_sub_linear_eq {B x : ℝ} (hD : denom1 B x ≠ 0) :
    approxSol1 B x - (1 - B * x) =
      (B ^ 2 - (1 / 144 : ℝ) * x + (B / 144) * x ^ 2) * x ^ 2 / denom1 B x := by
  have hdef : approxSol1 B x = 1 / denom1 B x := rfl
  rw [hdef, div_sub' hD]
  congr 1
  rw [denom1_apply]
  ring

/-- **Condition (v) for $y_a^{(1)}$ (Eq. 3.4, first branch)**: For $B \ge 0$,
$y_a^{(1)}(B, x) = 1 - Bx + O(x^2)$ as $x \to 0^+$. -/
theorem hasSmallXLinearForm_approxSol1 {B : ℝ} (hB : 0 ≤ B) :
    HasSmallXLinearForm B (approxSol1 B) := by
  refine IsBigO.of_bound (B ^ 2 + 1 / 144 + B / 144) ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one),
    eventually_mem_nhdsWithin] with x hx1 hx0
  change 0 ≤ x at hx0
  have hx1_le : x ≤ 1 := hx1.le
  have hD1 : 1 ≤ denom1 B x := denom1_ge_one hB hx0
  have hD0 : 0 < denom1 B x := lt_of_lt_of_le zero_lt_one hD1
  rw [approxSol1_sub_linear_eq hD0.ne', Real.norm_eq_abs, Real.norm_eq_abs,
    abs_div, abs_mul, abs_of_pos hD0]
  have h_div : |B ^ 2 - (1 / 144 : ℝ) * x + (B / 144) * x ^ 2| * |x ^ 2| / denom1 B x ≤
      |B ^ 2 - (1 / 144 : ℝ) * x + (B / 144) * x ^ 2| * |x ^ 2| :=
    div_le_self (by positivity) hD1
  have hx2_le : x ^ 2 ≤ 1 := by nlinarith
  have hBx2_0 : 0 ≤ B * x ^ 2 := by positivity
  have hBx2_le : B * x ^ 2 ≤ B := mul_le_of_le_one_right hB hx2_le
  have h_coeff : |B ^ 2 - (1 / 144 : ℝ) * x + (B / 144) * x ^ 2| ≤
      B ^ 2 + 1 / 144 + B / 144 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg B]
  exact h_div.trans (mul_le_mul_of_nonneg_right h_coeff (abs_nonneg _))

/-- **Section 4(a) Main Theorem**: For $B^3 \ge \frac{1}{48}$, the first rational approximation
$y_a^{(1)}(B, x)$ satisfies all five dynamic consistency conditions (i)–(v) of Section 3. -/
theorem isDynamicallyConsistentApprox1_approxSol1 {B : ℝ} (hB : 1 / 48 ≤ B ^ 3) :
    IsDynamicallyConsistentApprox1 B (approxSol1 B) where
  initial := satisfiesInitialConditions_approxSol1 B
  bounds := satisfiesMonotonicityBounds_approxSol1 hB
  asymptotics := hasSommerfeldAsymptotics_approxSol1 B
  rational := isRationalInX_approxSol1 (pos_of_cube_ge (by norm_num) hB).le
  smallX := hasSmallXLinearForm_approxSol1 (pos_of_cube_ge (by norm_num) hB).le

/-- Explicit rational value of `B_paper`. -/
theorem B_paper_eq : B_paper = (1588071 : ℝ) / 1000000 :=
  rfl

/-- Explicit rational value of `B_highPrec`. -/
theorem B_highPrec_eq : B_highPrec = (1588071022611375 : ℝ) / 1000000000000000 :=
  rfl

/-- Verification that $y_a^{(1)}$ with $B = 1.588071$ (Section 4, line 372) satisfies all five
dynamic consistency conditions (i)–(v). -/
theorem isDynamicallyConsistentApprox1_B_paper :
    IsDynamicallyConsistentApprox1 B_paper (approxSol1 B_paper) :=
  isDynamicallyConsistentApprox1_approxSol1 (by norm_num [B_paper_eq])

/-- Verification that $y_a^{(1)}$ with the 16-digit slope $B = 1.588071022611375$ (Eq. 2.8)
satisfies all five dynamic consistency conditions (i)–(v). -/
theorem isDynamicallyConsistentApprox1_B_highPrec :
    IsDynamicallyConsistentApprox1 B_highPrec (approxSol1 B_highPrec) :=
  isDynamicallyConsistentApprox1_approxSol1 (by norm_num [B_highPrec_eq])

/-! ## Section 4(b): Dynamic Consistency of the Second Rational Approximation $y_a^{(2)}$ -/

/-- For $x \ge 0$, $x^{3/2} = (\sqrt{x})^3$. -/
theorem rpow_three_halves_eq_sqrt_cube {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = (Real.sqrt x) ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- For $x \ge 0$, $x^{3/2} = x \sqrt{x}$. -/
theorem rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  calc
    x ^ ((3 : ℝ) / 2) = (Real.sqrt x) ^ 2 * Real.sqrt x := by
      rw [rpow_three_halves_eq_sqrt_cube hx]
      ring
    _ = x * Real.sqrt x := by rw [Real.sq_sqrt hx]

/-- For $x \ge 0$, the denominator $D_2(B, x)$ is a degree-6 polynomial in $t = \sqrt{x}$:
$$D_2(B, x) = 1 + B t^2 - \frac{4}{3} t^3 + \frac{B^2}{2} t^4 + \frac{1}{144} t^6.$$ -/
theorem denom2_eq_poly_sqrt {B x : ℝ} (hx : 0 ≤ x) :
    denom2 B x =
      1 + B * (Real.sqrt x) ^ 2 - (4 / 3 : ℝ) * (Real.sqrt x) ^ 3 +
        (B ^ 2 / 2) * (Real.sqrt x) ^ 4 + (1 / 144 : ℝ) * (Real.sqrt x) ^ 6 := by
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  have h4 : (Real.sqrt x) ^ 4 = x ^ 2 := by
    calc (Real.sqrt x) ^ 4 = ((Real.sqrt x) ^ 2) ^ 2 := by ring
    _ = x ^ 2 := by rw [hsq]
  have h6 : (Real.sqrt x) ^ 6 = x ^ 3 := by
    calc (Real.sqrt x) ^ 6 = ((Real.sqrt x) ^ 2) ^ 3 := by ring
    _ = x ^ 3 := by rw [hsq]
  rw [denom2_apply, C_param_apply, rpow_three_halves_eq_sqrt_cube hx, hsq, h4, h6]

/-- Sum-of-squares decomposition for $B (D_2(B, x) - 1)$ when $x \ge 0$:
$$B (D_2(B, x) - 1)
  = \left(B \sqrt{x} - \frac{2}{3} x\right)^2 + \frac{B^3 - 8/9}{2} x^2 + \frac{B}{144} x^3.$$ -/
theorem mul_denom2_sub_one_eq {B x : ℝ} (hx : 0 ≤ x) :
    B * (denom2 B x - 1) =
      (B * Real.sqrt x - (2 / 3 : ℝ) * x) ^ 2 +
        ((B ^ 3 - 8 / 9) / 2) * x ^ 2 + (B / 144) * x ^ 3 := by
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  rw [denom2_apply, C_param_apply, rpow_three_halves_eq_mul_sqrt hx]
  linear_combination -(B ^ 2 * hsq)

/-- Sum-of-squares decomposition for $D_2(B, x) - 1$ when $B \ne 0$ and $x \ge 0$:
$$D_2(B, x) - 1
  = B x \left(1 - \frac{2}{3B} \sqrt{x}\right)^2
    + \left(\frac{B^2}{2} - \frac{4}{9B}\right) x^2 + \frac{1}{144} x^3.$$ -/
theorem denom2_sub_one_eq {B x : ℝ} (hB : B ≠ 0) (hx : 0 ≤ x) :
    denom2 B x - 1 =
      B * x * (1 - (2 / (3 * B)) * Real.sqrt x) ^ 2 +
        (B ^ 2 / 2 - 4 / (9 * B)) * x ^ 2 + (1 / 144 : ℝ) * x ^ 3 := by
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  have h_sq_exp : (1 - (2 / (3 * B)) * Real.sqrt x) ^ 2 =
      1 - (4 / (3 * B)) * Real.sqrt x + (4 / (9 * B ^ 2)) * x := by
    linear_combination (4 / (9 * B ^ 2)) * hsq
  rw [denom2_apply, C_param_apply, rpow_three_halves_eq_mul_sqrt hx, h_sq_exp]
  field_simp [hB]
  ring

/-- For $B^3 \ge \frac{8}{9}$ and $x \ge 0$, the denominator $D_2(B, x)$ satisfies
$D_2(B, x) \ge 1$. -/
theorem denom2_ge_one {B x : ℝ} (hB : 8 / 9 ≤ B ^ 3) (hx : 0 ≤ x) :
    1 ≤ denom2 B x := by
  have hB0 : 0 < B := pos_of_cube_ge (by norm_num) hB
  have hprod : 0 ≤ B * (denom2 B x - 1) := by
    rw [mul_denom2_sub_one_eq hx]
    have hB3 : 0 ≤ B ^ 3 - 8 / 9 := sub_nonneg.mpr hB
    positivity
  have hsub : 0 ≤ denom2 B x - 1 := nonneg_of_mul_nonneg_right hprod hB0
  linarith

/-- For $B^3 \ge \frac{8}{9}$ and $x \ge 0$, $D_2(B, x) > 0$. -/
theorem denom2_pos {B x : ℝ} (hB : 8 / 9 ≤ B ^ 3) (hx : 0 ≤ x) :
    0 < denom2 B x :=
  lt_of_lt_of_le zero_lt_one (denom2_ge_one hB hx)

/-- For $B^3 \ge \frac{8}{9}$ and $x \ge 0$, $D_2(B, x) \ne 0$. -/
theorem denom2_ne_zero {B x : ℝ} (hB : 8 / 9 ≤ B ^ 3) (hx : 0 ≤ x) :
    denom2 B x ≠ 0 :=
  ne_of_gt (denom2_pos hB hx)

/-- Derivative of $x \mapsto x^{3/2}$ is $\frac{3}{2} \sqrt{x}$ for $x \ge 0$ (and globally on
$\mathbb{R}$ under Mathlib's real-power convention $x^{3/2} = \sqrt{x} = 0$ for $x \le 0$). -/
theorem hasDerivAt_rpow_three_halves (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ ((3 : ℝ) / 2)) ((3 / 2 : ℝ) * Real.sqrt x) x := by
  have h := Real.hasDerivAt_rpow_const (x := x) (p := (3 : ℝ) / 2) (Or.inr (by norm_num))
  convert h using 1
  rw [Real.sqrt_eq_rpow]
  norm_num

/-- Derivative of $D_2(B, x)$ with respect to $x$:
$\frac{d}{dx} D_2(B, x) = B - 2 \sqrt{x} + B^2 x + \frac{1}{48} x^2$. -/
theorem hasDerivAt_denom2 (B x : ℝ) :
    HasDerivAt (denom2 B) (B - 2 * Real.sqrt x + B ^ 2 * x + (1 / 48 : ℝ) * x ^ 2) x := by
  have hfn : denom2 B = fun t =>
      1 + B * t - (4 / 3 : ℝ) * t ^ ((3 : ℝ) / 2) + (B ^ 2 / 2) * t ^ 2 +
        (1 / 144 : ℝ) * t ^ 3 :=
    funext (denom2_apply B)
  rw [hfn]
  have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + B * t) (0 + B * 1) x :=
    (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul B)
  have h2 : HasDerivAt (fun t : ℝ => (4 / 3 : ℝ) * t ^ ((3 : ℝ) / 2))
      ((4 / 3 : ℝ) * ((3 / 2 : ℝ) * Real.sqrt x)) x :=
    (hasDerivAt_rpow_three_halves x).const_mul (4 / 3 : ℝ)
  have h3 : HasDerivAt (fun t : ℝ => (B ^ 2 / 2) * t ^ 2)
      ((B ^ 2 / 2) * ((2 : ℕ) * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul (B ^ 2 / 2)
  have h4 : HasDerivAt (fun t : ℝ => (1 / 144 : ℝ) * t ^ 3)
      ((1 / 144 : ℝ) * ((3 : ℕ) * x ^ (3 - 1))) x :=
    (hasDerivAt_pow 3 x).const_mul (1 / 144 : ℝ)
  convert ((h1.sub h2).add h3).add h4 using 1
  push_cast
  ring

/-- Pointwise derivative formula for `denom2 B`. -/
theorem deriv_denom2 (B x : ℝ) :
    deriv (denom2 B) x = B - 2 * Real.sqrt x + B ^ 2 * x + (1 / 48 : ℝ) * x ^ 2 :=
  (hasDerivAt_denom2 B x).deriv

/-- Derivative of the second rational approximation $y_a^{(2)}(B, x) = 1 / D_2(B, x)$ at any
point where $D_2(B, x) \ne 0$:
$$\frac{d}{dx} y_a^{(2)}(B, x)
  = -\frac{B - 2 \sqrt{x} + B^2 x + \frac{1}{48} x^2}{D_2(B, x)^2}.$$ -/
theorem hasDerivAt_approxSol2 {B x : ℝ} (hD : denom2 B x ≠ 0) :
    HasDerivAt (approxSol2 B)
      (-(B - 2 * Real.sqrt x + B ^ 2 * x + (1 / 48 : ℝ) * x ^ 2) / (denom2 B x) ^ 2) x := by
  have hfn : approxSol2 B = fun t => (denom2 B t)⁻¹ := by
    ext t
    exact one_div (denom2 B t)
  rw [hfn]
  exact (hasDerivAt_denom2 B x).inv hD

/-- Pointwise derivative formula for `approxSol2 B`. -/
theorem deriv_approxSol2 {B x : ℝ} (hD : denom2 B x ≠ 0) :
    deriv (approxSol2 B) x =
      (-(B - 2 * Real.sqrt x + B ^ 2 * x + (1 / 48 : ℝ) * x ^ 2)) / (denom2 B x) ^ 2 :=
  (hasDerivAt_approxSol2 hD).deriv

/-- At $x = 0$, the derivative of $y_a^{(2)}(B, x)$ equals $-B$ (Eq. 3.1). -/
@[simp]
theorem deriv_approxSol2_zero (B : ℝ) :
    deriv (approxSol2 B) 0 = -B := by
  have hD : denom2 B 0 ≠ 0 := by simp
  rw [deriv_approxSol2 hD, denom2_zero, Real.sqrt_zero]
  ring

/-- **Condition (i) for $y_a^{(2)}$ (Eq. 3.1)**: $y_a^{(2)}(B, 0) = 1$ and
$\frac{d}{dx} y_a^{(2)}(B, 0) = -B$. -/
theorem satisfiesInitialConditions_approxSol2 (B : ℝ) :
    SatisfiesInitialConditions B (approxSol2 B) :=
  ⟨approxSol2_zero B, deriv_approxSol2_zero B⟩

/-- For $B^3 \ge \frac{8}{9}$ and $x \ge 0$, $y_a^{(2)}(B, x) > 0$. -/
theorem approxSol2_pos {B x : ℝ} (hB : 8 / 9 ≤ B ^ 3) (hx : 0 ≤ x) :
    0 < approxSol2 B x :=
  one_div_pos.mpr (denom2_pos hB hx)

/-- For $B^3 \ge \frac{8}{9}$ and $x \ge 0$, $y_a^{(2)}(B, x) \le 1$. -/
theorem approxSol2_le_one {B x : ℝ} (hB : 8 / 9 ≤ B ^ 3) (hx : 0 ≤ x) :
    approxSol2 B x ≤ 1 :=
  div_le_one_of_le₀ (denom2_ge_one hB hx) (denom2_pos hB hx).le

/-- Polynomial sum-of-squares decomposition for $\frac{d}{dx} D_2(B, x)$ when $x \ge 0$:
$$B - 2\sqrt{x} + B^2 x + \frac{1}{48} x^2
  = (B - 1) + (1 - \sqrt{x})^2 + (B^2 - 1) x + \frac{1}{48} x^2.$$ -/
theorem deriv_denom2_eq_sum_sq {B x : ℝ} (hx : 0 ≤ x) :
    B - 2 * Real.sqrt x + B ^ 2 * x + (1 / 48 : ℝ) * x ^ 2 =
      (B - 1) + (1 - Real.sqrt x) ^ 2 + (B ^ 2 - 1) * x + (1 / 48 : ℝ) * x ^ 2 := by
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  linear_combination -hsq

/-- For $B > 1$ and $x \ge 0$, $\frac{d}{dx} D_2(B, x) > 0$. -/
theorem deriv_denom2_pos {B x : ℝ} (hB : 1 < B) (hx : 0 ≤ x) :
    0 < B - 2 * Real.sqrt x + B ^ 2 * x + (1 / 48 : ℝ) * x ^ 2 := by
  rw [deriv_denom2_eq_sum_sq hx]
  have h1 : 0 < B - 1 := sub_pos.mpr hB
  have h2 : 0 ≤ (1 - Real.sqrt x) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (B ^ 2 - 1) * x := mul_nonneg (by nlinarith) hx
  have h4 : 0 ≤ (1 / 48 : ℝ) * x ^ 2 := by positivity
  linarith

/-- For $B > 1$ and $x \ge 0$, $\frac{d}{dx} y_a^{(2)}(B, x) < 0$. -/
theorem deriv_approxSol2_lt_zero {B x : ℝ} (hB : 1 < B) (hx : 0 ≤ x) :
    deriv (approxSol2 B) x < 0 := by
  have hB2 : 1 ≤ B ^ 2 := by nlinarith
  have hB3 : 8 / 9 ≤ B ^ 3 := by nlinarith
  have hD : 0 < denom2 B x := denom2_pos hB3 hx
  rw [deriv_approxSol2 hD.ne']
  have hnum : 0 < B - 2 * Real.sqrt x + B ^ 2 * x + (1 / 48 : ℝ) * x ^ 2 :=
    deriv_denom2_pos hB hx
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (sq_pos_of_pos hD)

/-- Sum-of-squares identity underlying $-B \le \frac{d}{dx} y_a^{(2)}(B, x)$ on $[0, \infty)$:
$$B D_2(B, x)^2 - \left(B - 2\sqrt{x} + B^2 x + \frac{1}{48} x^2\right)$$
$$= B (D_2(B, x) - 1)^2 + 2\sqrt{x} + x \left(B - \frac{4}{3}\sqrt{x}\right)^2
  + \left(B^3 - \frac{259}{144}\right) x^2 + \frac{B}{72} x^3.$$ -/
theorem denom2_deriv_lower_bound_identity {B x : ℝ} (hx : 0 ≤ x) :
    B * (denom2 B x) ^ 2 - (B - 2 * Real.sqrt x + B ^ 2 * x + (1 / 48 : ℝ) * x ^ 2) =
      B * (denom2 B x - 1) ^ 2 + 2 * Real.sqrt x +
        x * (B - (4 / 3 : ℝ) * Real.sqrt x) ^ 2 +
        (B ^ 3 - 259 / 144) * x ^ 2 + (B / 72) * x ^ 3 := by
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  have hD : denom2 B x = 1 + B * x - (4 / 3 : ℝ) * (x * Real.sqrt x) +
      (B ^ 2 / 2) * x ^ 2 + (1 / 144 : ℝ) * x ^ 3 := by
    rw [denom2_apply, C_param_apply, rpow_three_halves_eq_mul_sqrt hx]
  calc
    B * (denom2 B x) ^ 2 - (B - 2 * Real.sqrt x + B ^ 2 * x + (1 / 48 : ℝ) * x ^ 2)
      = B * (denom2 B x - 1) ^ 2 + 2 * B * (denom2 B x - 1) -
          (-2 * Real.sqrt x + B ^ 2 * x + (1 / 48 : ℝ) * x ^ 2) := by ring
    _ = B * (denom2 B x - 1) ^ 2 + 2 * Real.sqrt x +
          x * (B - (4 / 3 : ℝ) * Real.sqrt x) ^ 2 +
          (B ^ 3 - 259 / 144) * x ^ 2 + (B / 72) * x ^ 3 := by
        rw [hD]
        linear_combination -((16 / 9 : ℝ) * x * hsq)

/-- For $B^3 \ge \frac{259}{144}$ and $x \ge 0$, $-B \le \frac{d}{dx} y_a^{(2)}(B, x)$. -/
theorem neg_B_le_deriv_approxSol2 {B x : ℝ} (hB : 259 / 144 ≤ B ^ 3) (hx : 0 ≤ x) :
    -B ≤ deriv (approxSol2 B) x := by
  have hB0 : 0 < B := pos_of_cube_ge (by norm_num) hB
  have hB89 : 8 / 9 ≤ B ^ 3 := by linarith
  have hD : 0 < denom2 B x := denom2_pos hB89 hx
  rw [deriv_approxSol2 hD.ne', le_div_iff₀ (sq_pos_of_pos hD)]
  have hdiff :
      0 ≤ B * (denom2 B x) ^ 2 -
        (B - 2 * Real.sqrt x + B ^ 2 * x + (1 / 48 : ℝ) * x ^ 2) := by
    rw [denom2_deriv_lower_bound_identity hx]
    have hB3 : 0 ≤ B ^ 3 - 259 / 144 := sub_nonneg.mpr hB
    positivity
  linarith

/-- **Condition (ii) for $y_a^{(2)}$ (Eq. 3.2)**: For $B^3 \ge \frac{259}{144}$,
$0 < y_a^{(2)}(B, x) \le 1$ and $-B \le \frac{d}{dx} y_a^{(2)}(B, x) < 0$ for all $x \ge 0$. -/
theorem satisfiesMonotonicityBounds_approxSol2 {B : ℝ} (hB : 259 / 144 ≤ B ^ 3) :
    SatisfiesMonotonicityBounds B (approxSol2 B) := by
  have hB89 : 8 / 9 ≤ B ^ 3 := by linarith
  have hB1 : 1 < B := by
    by_contra! hle
    have hB0 : 0 < B := pos_of_cube_ge (by norm_num) hB
    have hB2 : B ^ 2 ≤ 1 := by nlinarith
    have hcube : B ^ 3 ≤ 1 := by nlinarith
    linarith
  refine ⟨fun x hx => ⟨approxSol2_pos hB89 hx, approxSol2_le_one hB89 hx⟩,
    fun x hx => ⟨neg_B_le_deriv_approxSol2 hB hx, deriv_approxSol2_lt_zero hB1 hx⟩⟩

/-- **Condition (iii) for $y_a^{(2)}$ (Eq. 3.3)**: $y_a^{(2)}(B, x)$ satisfies the Sommerfeld
large-$x$ asymptotic relation $\lim_{x \to \infty} x^3 y_a^{(2)}(B, x) = 144$. -/
theorem hasSommerfeldAsymptotics_approxSol2 (B : ℝ) :
    HasSommerfeldAsymptotics (approxSol2 B) := by
  have h_u : Tendsto (fun x : ℝ => (Real.sqrt x)⁻¹) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.sqrt x⁻¹) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp tendsto_inv_atTop_zero
    simpa [Real.sqrt_inv] using h0
  have h_den :
      Tendsto (fun x : ℝ =>
        ((Real.sqrt x)⁻¹) ^ 6 + B * ((Real.sqrt x)⁻¹) ^ 4 -
          (4 / 3 : ℝ) * ((Real.sqrt x)⁻¹) ^ 3 +
          C_param B * ((Real.sqrt x)⁻¹) ^ 2 + (1 / 144 : ℝ))
      atTop (𝓝 (1 / 144 : ℝ)) := by
    convert ((((h_u.pow 6).add ((h_u.pow 4).const_mul B)).sub
      ((h_u.pow 3).const_mul (4 / 3 : ℝ))).add
      ((h_u.pow 2).const_mul (C_param B))).add tendsto_const_nhds using 2
    norm_num
  have h_lim :
      Tendsto (fun x : ℝ =>
        1 / (((Real.sqrt x)⁻¹) ^ 6 + B * ((Real.sqrt x)⁻¹) ^ 4 -
          (4 / 3 : ℝ) * ((Real.sqrt x)⁻¹) ^ 3 +
          C_param B * ((Real.sqrt x)⁻¹) ^ 2 + (1 / 144 : ℝ)))
      atTop (𝓝 144) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).div h_den (by norm_num) using 2
    norm_num
  refine h_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have ht : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hx_eq : x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt hx.le).symm
  have hdef : approxSol2 B x = 1 / denom2 B x := rfl
  rw [hdef, denom2_eq_poly_sqrt hx.le, C_param_apply]
  have hx3 : x ^ 3 = (Real.sqrt x) ^ 6 := by
    calc x ^ 3 = ((Real.sqrt x) ^ 2) ^ 3 := by rw [← hx_eq]
    _ = (Real.sqrt x) ^ 6 := by ring
  rw [hx3]
  field_simp [ht]

/-- **Condition (iv) for $y_a^{(2)}$ (Section 3, line 340)**: For $B^3 \ge \frac{8}{9}$,
$y_a^{(2)}(B, x)$ is a rational function of $\sqrt{x}$ on $[0, \infty)$ with nowhere-vanishing
denominator. -/
theorem isRationalInSqrtX_approxSol2 {B : ℝ} (hB : 8 / 9 ≤ B ^ 3) :
    IsRationalInSqrtX (approxSol2 B) := by
  refine ⟨1,
    1 + Polynomial.C B * Polynomial.X ^ 2 -
      Polynomial.C (4 / 3 : ℝ) * Polynomial.X ^ 3 +
      Polynomial.C (B ^ 2 / 2) * Polynomial.X ^ 4 +
      Polynomial.C (1 / 144 : ℝ) * Polynomial.X ^ 6,
    fun x hx => ?_⟩
  have h_eval :
      (1 + Polynomial.C B * Polynomial.X ^ 2 -
        Polynomial.C (4 / 3 : ℝ) * Polynomial.X ^ 3 +
        Polynomial.C (B ^ 2 / 2) * Polynomial.X ^ 4 +
        Polynomial.C (1 / 144 : ℝ) * Polynomial.X ^ 6).eval (Real.sqrt x) =
      denom2 B x := by
    rw [denom2_eq_poly_sqrt hx]
    simp
  rw [h_eval, Polynomial.eval_one]
  exact ⟨denom2_ne_zero hB hx, rfl⟩

/-- Exact remainder factorization for the small-$x$ fractional expansion of $y_a^{(2)}(B, x)$:
for $x \ge 0$ with $t = \sqrt{x}$ and $D_2(B, x) \ne 0$,
$$y_a^{(2)}(B, x) - \left(1 - Bx + \frac{4}{3} x^{3/2}\right)
  = \frac{R(B, \sqrt{x}) \, x^2}{D_2(B, x)},$$
where
$R(B, t) = \frac{B^2}{2} - \frac{8}{3} B t + \left(\frac{B^3}{2} + \frac{255}{144}\right) t^2
  - \frac{2}{3} B^2 t^3 + \frac{B}{144} t^4 - \frac{1}{108} t^5$. -/
theorem approxSol2_sub_picardIterate1_eq {B x : ℝ} (hx : 0 ≤ x) (hD : denom2 B x ≠ 0) :
    approxSol2 B x - picardIterate1 B x =
      ((B ^ 2 / 2 - (8 / 3 : ℝ) * B * Real.sqrt x +
          (B ^ 3 / 2 + 255 / 144) * (Real.sqrt x) ^ 2 -
          (2 / 3 : ℝ) * B ^ 2 * (Real.sqrt x) ^ 3 +
          (B / 144) * (Real.sqrt x) ^ 4 -
          (1 / 108 : ℝ) * (Real.sqrt x) ^ 5) * x ^ 2) / denom2 B x := by
  have hdef : approxSol2 B x = 1 / denom2 B x := rfl
  rw [hdef, div_sub' hD]
  congr 1
  have hsq : x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt hx).symm
  have hpic : picardIterate1 B x =
      1 - B * (Real.sqrt x) ^ 2 + (4 / 3 : ℝ) * (Real.sqrt x) ^ 3 := by
    rw [picardIterate1_apply, rpow_three_halves_eq_sqrt_cube hx, ← hsq]
  rw [denom2_eq_poly_sqrt hx, hpic]
  calc
    1 - (1 + B * (Real.sqrt x) ^ 2 - (4 / 3 : ℝ) * (Real.sqrt x) ^ 3 +
          B ^ 2 / 2 * (Real.sqrt x) ^ 4 + (1 / 144 : ℝ) * (Real.sqrt x) ^ 6) *
        (1 - B * (Real.sqrt x) ^ 2 + (4 / 3 : ℝ) * (Real.sqrt x) ^ 3)
      = (B ^ 2 / 2 - (8 / 3 : ℝ) * B * Real.sqrt x +
          (B ^ 3 / 2 + 255 / 144) * (Real.sqrt x) ^ 2 -
          (2 / 3 : ℝ) * B ^ 2 * (Real.sqrt x) ^ 3 +
          (B / 144) * (Real.sqrt x) ^ 4 -
          (1 / 108 : ℝ) * (Real.sqrt x) ^ 5) * ((Real.sqrt x) ^ 2) ^ 2 := by ring
    _ = (B ^ 2 / 2 - (8 / 3 : ℝ) * B * Real.sqrt x +
          (B ^ 3 / 2 + 255 / 144) * (Real.sqrt x) ^ 2 -
          (2 / 3 : ℝ) * B ^ 2 * (Real.sqrt x) ^ 3 +
          (B / 144) * (Real.sqrt x) ^ 4 -
          (1 / 108 : ℝ) * (Real.sqrt x) ^ 5) * x ^ 2 := by rw [← hsq]

/-- **Condition (v) for $y_a^{(2)}$ (Eq. 3.4, second branch)**: For $B^3 \ge \frac{8}{9}$,
$y_a^{(2)}(B, x) = 1 - Bx + \frac{4}{3} x^{3/2} + O(x^2)$ as $x \to 0^+$. -/
theorem hasSmallXFractionalForm_approxSol2 {B : ℝ} (hB : 8 / 9 ≤ B ^ 3) :
    HasSmallXFractionalForm B (approxSol2 B) := by
  have hB0 : 0 ≤ B := (pos_of_cube_ge (by norm_num) hB).le
  let M : ℝ :=
    B ^ 2 / 2 + (8 / 3 : ℝ) * B + (B ^ 3 / 2 + 255 / 144) +
      (2 / 3 : ℝ) * B ^ 2 + B / 144 + 1 / 108
  refine IsBigO.of_bound M ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one),
    eventually_mem_nhdsWithin] with x hx1 hx0
  have hD1 : 1 ≤ denom2 B x := denom2_ge_one hB hx0
  have hD0 : 0 < denom2 B x := lt_of_lt_of_le zero_lt_one hD1
  rw [approxSol2_sub_picardIterate1_eq hx0 hD0.ne', Real.norm_eq_abs, Real.norm_eq_abs,
    abs_div, abs_mul, abs_of_pos hD0]
  set t := Real.sqrt x
  have ht0 : 0 ≤ t := Real.sqrt_nonneg x
  have ht1 : t ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx1.le
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have ht3 : t ^ 3 ≤ 1 := by nlinarith
  have ht4 : t ^ 4 ≤ 1 := by nlinarith
  have ht5 : t ^ 5 ≤ 1 := by nlinarith
  have h_coeff :
      |B ^ 2 / 2 - (8 / 3 : ℝ) * B * t + (B ^ 3 / 2 + 255 / 144) * t ^ 2 -
        (2 / 3 : ℝ) * B ^ 2 * t ^ 3 + (B / 144) * t ^ 4 -
        (1 / 108 : ℝ) * t ^ 5| ≤ M := by
    rw [abs_le]
    have hBt : 0 ≤ B * t ∧ B * t ≤ B := ⟨mul_nonneg hB0 ht0, mul_le_of_le_one_right hB0 ht1⟩
    have hB2t3 : 0 ≤ B ^ 2 * t ^ 3 ∧ B ^ 2 * t ^ 3 ≤ B ^ 2 :=
      ⟨by positivity, mul_le_of_le_one_right (sq_nonneg B) ht3⟩
    have hBt4 : 0 ≤ B * t ^ 4 ∧ B * t ^ 4 ≤ B :=
      ⟨by positivity, mul_le_of_le_one_right hB0 ht4⟩
    have hB3t2 : 0 ≤ (B ^ 3 / 2 + 255 / 144) * t ^ 2 ∧
        (B ^ 3 / 2 + 255 / 144) * t ^ 2 ≤ B ^ 3 / 2 + 255 / 144 :=
      ⟨by positivity, mul_le_of_le_one_right (by positivity) ht2⟩
    have ht5_0 : 0 ≤ t ^ 5 := by positivity
    dsimp [M]
    constructor <;> linarith
  have h_div :
      |B ^ 2 / 2 - (8 / 3 : ℝ) * B * t + (B ^ 3 / 2 + 255 / 144) * t ^ 2 -
        (2 / 3 : ℝ) * B ^ 2 * t ^ 3 + (B / 144) * t ^ 4 -
        (1 / 108 : ℝ) * t ^ 5| * |x ^ 2| / denom2 B x ≤
      |B ^ 2 / 2 - (8 / 3 : ℝ) * B * t + (B ^ 3 / 2 + 255 / 144) * t ^ 2 -
        (2 / 3 : ℝ) * B ^ 2 * t ^ 3 + (B / 144) * t ^ 4 -
        (1 / 108 : ℝ) * t ^ 5| * |x ^ 2| :=
    div_le_self (by positivity) hD1
  exact h_div.trans (mul_le_mul_of_nonneg_right h_coeff (abs_nonneg _))

/-- **Section 4(b) Main Theorem**: For $B^3 \ge \frac{259}{144}$, the second rational
approximation $y_a^{(2)}(B, x)$ satisfies all five dynamic consistency conditions (i)–(v) of
Section 3. -/
theorem isDynamicallyConsistentApprox2_approxSol2 {B : ℝ} (hB : 259 / 144 ≤ B ^ 3) :
    IsDynamicallyConsistentApprox2 B (approxSol2 B) where
  initial := satisfiesInitialConditions_approxSol2 B
  bounds := satisfiesMonotonicityBounds_approxSol2 hB
  asymptotics := hasSommerfeldAsymptotics_approxSol2 B
  rational := isRationalInSqrtX_approxSol2 (by linarith)
  smallX := hasSmallXFractionalForm_approxSol2 (by linarith)

/-- Verification that $y_a^{(2)}$ with $B = 1.588071$ (Section 4, line 372) satisfies all five
dynamic consistency conditions (i)–(v). -/
theorem isDynamicallyConsistentApprox2_B_paper :
    IsDynamicallyConsistentApprox2 B_paper (approxSol2 B_paper) :=
  isDynamicallyConsistentApprox2_approxSol2 (by norm_num [B_paper_eq])

/-- Verification that $y_a^{(2)}$ with the 16-digit slope $B = 1.588071022611375$ (Eq. 2.8)
satisfies all five dynamic consistency conditions (i)–(v). -/
theorem isDynamicallyConsistentApprox2_B_highPrec :
    IsDynamicallyConsistentApprox2 B_highPrec (approxSol2 B_highPrec) :=
  isDynamicallyConsistentApprox2_approxSol2 (by norm_num [B_highPrec_eq])

end Papers.arxiv_2011_09889
