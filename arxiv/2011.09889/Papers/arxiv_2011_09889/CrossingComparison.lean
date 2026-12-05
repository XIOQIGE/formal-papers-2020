module

public import Papers.arxiv_2011_09889.ApproximateSolutions
public import Papers.arxiv_2011_09889.Asymptotics
public import Papers.arxiv_2011_09889.ExactResults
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
# Crossing-Point Comparison and Table 1 Numerical Verification

This module formalizes Section 4(c) (Eq. 4.4) and Section 5 (Table 1 and fractional percentage
errors) of Ronald E. Mickens and Isom H. Herron, *"Dynamically Consistent Approximate Rational
Solutions to the Thomas-Fermi Equation"* (`arXiv:2011.09889v1`):

* **Section 4(c) (Eq. 4.4)**: Explicit factorization of the denominator difference
  $D_2(B, x) - D_1(B, x) = x^{3/2} \left(C\sqrt{x} - \frac{4}{3}\right)$, localization of the
  unique positive crossing point $x_0 = \left(\frac{4}{3C}\right)^2 = \frac{64}{9B^4} \in
  \left(1, \frac{6}{5}\right)$ for $B = 1.588071$, and proof of the strict comparison
  $y_a^{(1)}(x) < y_a^{(2)}(x)$ on $(0, x_0)$, $y_a^{(1)}(x_0) = y_a^{(2)}(x_0)$, and
  $y_a^{(2)}(x) < y_a^{(1)}(x)$ on $(x_0, \infty)$.
* **Section 5 (Table 1 and Energy Sum-Rule Errors)**: Verification of the rounded parameter
  $C = 1.260985$, every analytical entry of Table 1 for $y_a^{(1)}(x)$ and $y_a^{(2)}(x)$ at
  $x \in \{0, 0.5, 1, 2, 4, 5, 10, 25, 40\}$ to four decimal places, and the fractional
  percentage error evaluations $E_1$ and $E_2$.
-/

@[expose] public section

namespace Papers.arxiv_2011_09889

open Set

/-! ## Section 4(c): Crossing Point $x_0$ and Strict Ordering of $y_a^{(1)}$ and $y_a^{(2)}$ -/

private theorem pos_of_cube_ge {B c : ℝ} (hc : 0 < c) (hB : c ≤ B ^ 3) : 0 < B := by
  by_contra! hle
  have hcube : B ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hle
  linarith

/-- Exact factorization of the denominator difference $D_2(B, x) - D_1(B, x)$ on $[0, \infty)$:
$$D_2(B, x) - D_1(B, x) = x^{3/2} \left(C \sqrt{x} - \frac{4}{3}\right).$$ -/
theorem denom2_sub_denom1 {B x : ℝ} (hx : 0 ≤ x) :
    denom2 B x - denom1 B x = x ^ ((3 : ℝ) / 2) * (C_param B * Real.sqrt x - 4 / 3) := by
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  rw [denom2_apply, denom1_apply, rpow_three_halves_eq_mul_sqrt hx]
  linear_combination -(C_param B * x * hsq)

/-- For $B > 0$, $C = B^2/2 > 0$. -/
theorem C_param_pos {B : ℝ} (hB : 0 < B) : 0 < C_param B := by
  rw [C_param_apply]
  positivity

/-- For $B > 0$, the crossing point $x_0 = \left(\frac{4}{3C}\right)^2$ is strictly positive. -/
theorem crossingPoint_pos {B : ℝ} (hB : 0 < B) : 0 < crossingPoint B := by
  rw [crossingPoint_eq]
  positivity

/-- For $B > 0$, $\sqrt{x_0} = \frac{4}{3C}$. -/
theorem sqrt_crossingPoint {B : ℝ} (hB : 0 < B) :
    Real.sqrt (crossingPoint B) = 4 / (3 * C_param B) := by
  have hC : 0 < C_param B := C_param_pos hB
  rw [crossingPoint_apply, Real.sqrt_sq (by positivity)]

/-- Expressing $D_2(B, x) - D_1(B, x)$ directly in terms of $\sqrt{x} - \sqrt{x_0}$ for $B > 0$
and $x \ge 0$. -/
theorem denom2_sub_denom1_eq_crossingPoint {B x : ℝ} (hB : 0 < B) (hx : 0 ≤ x) :
    denom2 B x - denom1 B x =
      x ^ ((3 : ℝ) / 2) * C_param B * (Real.sqrt x - Real.sqrt (crossingPoint B)) := by
  have hC : C_param B ≠ 0 := (C_param_pos hB).ne'
  rw [denom2_sub_denom1 hx, sqrt_crossingPoint hB]
  field_simp [hC]

/-- Localization of the crossing point $x_0 = \left(\frac{4}{3C}\right)^2$ for $B = 1.588071$
(Eq. 4.4, line 415: $x_0 \approx 1$): $1 < x_0 < \frac{6}{5}$ (in fact $x_0 \approx 1.11804$). -/
theorem crossingPoint_B_paper_bounds :
    1 < crossingPoint B_paper ∧ crossingPoint B_paper < 6 / 5 := by
  rw [crossingPoint_eq]
  norm_num [B_paper_eq]

/-- **Eq. (4.4), first branch**: For $B^3 \ge \frac{8}{9}$ and $0 < x < x_0$,
$y_a^{(1)}(B, x) < y_a^{(2)}(B, x)$. -/
theorem approxSol1_lt_approxSol2 {B x : ℝ} (hB : 8 / 9 ≤ B ^ 3)
    (hx0 : 0 < x) (hx1 : x < crossingPoint B) :
    approxSol1 B x < approxSol2 B x := by
  have hB0 : 0 < B := pos_of_cube_ge (by norm_num) hB
  have hD1 : 0 < denom1 B x := denom1_pos hB0.le hx0.le
  have hD2 : 0 < denom2 B x := denom2_pos hB hx0.le
  have hsqrt : Real.sqrt x < Real.sqrt (crossingPoint B) :=
    Real.sqrt_lt_sqrt hx0.le hx1
  have hdiff : denom2 B x - denom1 B x < 0 := by
    rw [denom2_sub_denom1_eq_crossingPoint hB0 hx0.le]
    have hpos : 0 < x ^ ((3 : ℝ) / 2) * C_param B :=
      mul_pos (Real.rpow_pos_of_pos hx0 _) (C_param_pos hB0)
    exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr hsqrt)
  exact one_div_lt_one_div_of_lt hD2 (sub_neg.mp hdiff)

/-- **Eq. (4.4), crossing point equality**: For $B^3 \ge \frac{8}{9}$, the two rational
approximations coincide at $x_0 = \left(\frac{4}{3C}\right)^2$:
$y_a^{(1)}(B, x_0) = y_a^{(2)}(B, x_0)$. -/
theorem approxSol1_eq_approxSol2_crossingPoint {B : ℝ} (hB : 8 / 9 ≤ B ^ 3) :
    approxSol1 B (crossingPoint B) = approxSol2 B (crossingPoint B) := by
  have hB0 : 0 < B := pos_of_cube_ge (by norm_num) hB
  have hx0 : 0 ≤ crossingPoint B := (crossingPoint_pos hB0).le
  have hdiff : denom2 B (crossingPoint B) - denom1 B (crossingPoint B) = 0 := by
    rw [denom2_sub_denom1_eq_crossingPoint hB0 hx0, sub_self, mul_zero]
  have hD : denom1 B (crossingPoint B) = denom2 B (crossingPoint B) :=
    (sub_eq_zero.mp hdiff).symm
  change 1 / denom1 B (crossingPoint B) = 1 / denom2 B (crossingPoint B)
  rw [hD]

/-- **Eq. (4.4), second branch**: For $B^3 \ge \frac{8}{9}$ and $x > x_0$,
$y_a^{(2)}(B, x) < y_a^{(1)}(B, x)$. -/
theorem approxSol2_lt_approxSol1 {B x : ℝ} (hB : 8 / 9 ≤ B ^ 3)
    (hx : crossingPoint B < x) :
    approxSol2 B x < approxSol1 B x := by
  have hB0 : 0 < B := pos_of_cube_ge (by norm_num) hB
  have hx0_pos : 0 < crossingPoint B := crossingPoint_pos hB0
  have hx_pos : 0 < x := lt_trans hx0_pos hx
  have hD1 : 0 < denom1 B x := denom1_pos hB0.le hx_pos.le
  have hD2 : 0 < denom2 B x := denom2_pos hB hx_pos.le
  have hsqrt : Real.sqrt (crossingPoint B) < Real.sqrt x :=
    Real.sqrt_lt_sqrt hx0_pos.le hx
  have hdiff : 0 < denom2 B x - denom1 B x := by
    rw [denom2_sub_denom1_eq_crossingPoint hB0 hx_pos.le]
    have hpos : 0 < x ^ ((3 : ℝ) / 2) * C_param B :=
      mul_pos (Real.rpow_pos_of_pos hx_pos _) (C_param_pos hB0)
    exact mul_pos hpos (sub_pos.mpr hsqrt)
  exact one_div_lt_one_div_of_lt hD1 (sub_pos.mp hdiff)

/-! ## Section 5: Discussion, Table 1 Numerical Verification, and Percentage Errors -/

/-- Explicit rational value of `C_paper_rounded`. -/
theorem C_paper_rounded_eq : C_paper_rounded = (1260985 : ℝ) / 1000000 :=
  rfl

/-- Explicit rational value of `B1_numerical`. -/
theorem B1_numerical_eq : B1_numerical = (1584744 : ℝ) / 1000000 :=
  rfl

/-- Explicit rational value of `B2_numerical`. -/
theorem B2_numerical_eq : B2_numerical = (1592931 : ℝ) / 1000000 :=
  rfl

/-- Verification that $C = B^2/2$ for $B = 1.588071$ agrees with the value $C = 1.260985$
reported in Section 4 (line 372) to within $3 \times 10^{-7} < 10^{-6}$. -/
theorem C_param_B_paper_approx :
    |C_param B_paper - C_paper_rounded| < 1 / 10 ^ 6 := by
  norm_num [C_param_apply, B_paper_eq, C_paper_rounded_eq]

/-- **Section 5, Table 1 verification for $y_a^{(1)}(x)$ (lines 449–460)**:
At every tabulated point $x \in \{0, 0.5, 1, 2, 4, 5, 10, 25, 40\}$, the rational approximation
$y_a^{(1)}(B_{\mathrm{paper}}, x)$ matches the four-decimal value printed in Table 1 to within
$< 10^{-4}$. -/
theorem table1_approxSol1_bounds :
    approxSol1 B_paper 0 = 1 ∧
      |approxSol1 B_paper (1 / 2) - 5571 / 10000| < 1 / 10 ^ 4 ∧
      |approxSol1 B_paper 1 - 3853 / 10000| < 1 / 10 ^ 4 ∧
      |approxSol1 B_paper 2 - 2363 / 10000| < 1 / 10 ^ 4 ∧
      |approxSol1 B_paper 4 - 1283 / 10000| < 1 / 10 ^ 4 ∧
      |approxSol1 B_paper 5 - 1020 / 10000| < 1 / 10 ^ 4 ∧
      |approxSol1 B_paper 10 - 420 / 10000| < 1 / 10 ^ 4 ∧
      |approxSol1 B_paper 25 - 67 / 10000| < 1 / 10 ^ 4 ∧
      |approxSol1 B_paper 40 - 20 / 10000| < 1 / 10 ^ 4 := by
  refine ⟨approxSol1_zero B_paper, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [approxSol1_apply, B_paper_eq]

/-- Helper for enclosing $\sqrt{x}$ between two non-negative rational bounds $a \le \sqrt{x} \le b$
from $a^2 \le x \le b^2$. -/
private theorem sqrt_bounds_of_sq_bounds {x a b : ℝ} (hb : 0 ≤ b)
    (h1 : a ^ 2 ≤ x) (h2 : x ≤ b ^ 2) :
    a ≤ Real.sqrt x ∧ Real.sqrt x ≤ b :=
  ⟨Real.le_sqrt_of_sq_le h1, (Real.sqrt_le_left hb).mpr h2⟩

/-- Helper for bounding $|y_a^{(2)}(B, x) - v| < \varepsilon$ from rational bounds
$a \le \sqrt{x} \le b$ on $x \ge 0$. -/
private theorem approxSol2_abs_sub_lt_of_sqrt_bounds {B x a b v ε : ℝ}
    (hx : 0 ≤ x) (hb : 0 ≤ b)
    (h1 : a ^ 2 ≤ x) (h2 : x ≤ b ^ 2)
    (hD_low : 0 < 1 + B * x - (4 / 3 : ℝ) * (x * b) + C_param B * x ^ 2 + (1 / 144 : ℝ) * x ^ 3)
    (h_low : v - ε <
      1 / (1 + B * x - (4 / 3 : ℝ) * (x * a) + C_param B * x ^ 2 + (1 / 144 : ℝ) * x ^ 3))
    (h_high :
      1 / (1 + B * x - (4 / 3 : ℝ) * (x * b) + C_param B * x ^ 2 + (1 / 144 : ℝ) * x ^ 3) <
      v + ε) :
    |approxSol2 B x - v| < ε := by
  have ⟨hsa, hsb⟩ := sqrt_bounds_of_sq_bounds hb h1 h2
  have hD_eq : denom2 B x =
      1 + B * x - (4 / 3 : ℝ) * (x * Real.sqrt x) +
        C_param B * x ^ 2 + (1 / 144 : ℝ) * x ^ 3 := by
    rw [denom2_apply, rpow_three_halves_eq_mul_sqrt hx]
  have hD_le :
      denom2 B x ≤
        1 + B * x - (4 / 3 : ℝ) * (x * a) + C_param B * x ^ 2 + (1 / 144 : ℝ) * x ^ 3 := by
    rw [hD_eq]
    have : x * a ≤ x * Real.sqrt x := mul_le_mul_of_nonneg_left hsa hx
    linarith
  have hD_ge :
      1 + B * x - (4 / 3 : ℝ) * (x * b) + C_param B * x ^ 2 + (1 / 144 : ℝ) * x ^ 3 ≤
        denom2 B x := by
    rw [hD_eq]
    have : x * Real.sqrt x ≤ x * b := mul_le_mul_of_nonneg_left hsb hx
    linarith
  have hD_pos : 0 < denom2 B x := lt_of_lt_of_le hD_low hD_ge
  have hy_low :
      1 / (1 + B * x - (4 / 3 : ℝ) * (x * a) + C_param B * x ^ 2 + (1 / 144 : ℝ) * x ^ 3) ≤
        approxSol2 B x :=
    one_div_le_one_div_of_le hD_pos hD_le
  have hy_high :
      approxSol2 B x ≤
        1 / (1 + B * x - (4 / 3 : ℝ) * (x * b) + C_param B * x ^ 2 + (1 / 144 : ℝ) * x ^ 3) :=
    one_div_le_one_div_of_le hD_low hD_ge
  rw [abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- **Section 5, Table 1 verification for $y_a^{(2)}(x)$ (lines 461–473)**:
At every tabulated point $x \in \{0, 0.5, 1, 2, 4, 5, 10, 25, 40\}$, the rational approximation
$y_a^{(2)}(B_{\mathrm{paper}}, x)$ matches the four-decimal value printed in Table 1 to within
$< 10^{-4}$. -/
theorem table1_approxSol2_bounds :
    approxSol2 B_paper 0 = 1 ∧
      |approxSol2 B_paper (1 / 2) - 6102 / 10000| < 1 / 10 ^ 4 ∧
      |approxSol2 B_paper 1 - 3964 / 10000| < 1 / 10 ^ 4 ∧
      |approxSol2 B_paper 2 - 1817 / 10000| < 1 / 10 ^ 4 ∧
      |approxSol2 B_paper 4 - 578 / 10000| < 1 / 10 ^ 4 ∧
      |approxSol2 B_paper 5 - 378 / 10000| < 1 / 10 ^ 4 ∧
      |approxSol2 B_paper 10 - 93 / 10000| < 1 / 10 ^ 4 ∧
      |approxSol2 B_paper 25 - 13 / 10000| < 1 / 10 ^ 4 ∧
      |approxSol2 B_paper 40 - 5 / 10000| < 1 / 10 ^ 4 := by
  refine ⟨approxSol2_zero B_paper, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine approxSol2_abs_sub_lt_of_sqrt_bounds (a := 707106 / 1000000) (b := 707107 / 1000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [C_param_apply, B_paper_eq]) (by norm_num [C_param_apply, B_paper_eq])
      (by norm_num [C_param_apply, B_paper_eq])
  · refine approxSol2_abs_sub_lt_of_sqrt_bounds (a := 1) (b := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [C_param_apply, B_paper_eq]) (by norm_num [C_param_apply, B_paper_eq])
      (by norm_num [C_param_apply, B_paper_eq])
  · refine approxSol2_abs_sub_lt_of_sqrt_bounds (a := 1414213 / 1000000) (b := 1414214 / 1000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [C_param_apply, B_paper_eq]) (by norm_num [C_param_apply, B_paper_eq])
      (by norm_num [C_param_apply, B_paper_eq])
  · refine approxSol2_abs_sub_lt_of_sqrt_bounds (a := 2) (b := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [C_param_apply, B_paper_eq]) (by norm_num [C_param_apply, B_paper_eq])
      (by norm_num [C_param_apply, B_paper_eq])
  · refine approxSol2_abs_sub_lt_of_sqrt_bounds (a := 2236067 / 1000000) (b := 2236068 / 1000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [C_param_apply, B_paper_eq]) (by norm_num [C_param_apply, B_paper_eq])
      (by norm_num [C_param_apply, B_paper_eq])
  · refine approxSol2_abs_sub_lt_of_sqrt_bounds (a := 3162277 / 1000000) (b := 3162278 / 1000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [C_param_apply, B_paper_eq]) (by norm_num [C_param_apply, B_paper_eq])
      (by norm_num [C_param_apply, B_paper_eq])
  · refine approxSol2_abs_sub_lt_of_sqrt_bounds (a := 5) (b := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [C_param_apply, B_paper_eq]) (by norm_num [C_param_apply, B_paper_eq])
      (by norm_num [C_param_apply, B_paper_eq])
  · refine approxSol2_abs_sub_lt_of_sqrt_bounds (a := 6324555 / 1000000) (b := 6324556 / 1000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [C_param_apply, B_paper_eq]) (by norm_num [C_param_apply, B_paper_eq])
      (by norm_num [C_param_apply, B_paper_eq])

/-- Verification of the fractional percentage error $E_1 = \frac{B - B_1}{B} \cdot 100$ for
$B = 1.588071$ and $B_1 = 1.584744$ (Section 5, lines 499–508: $E_1 \approx 0.2095\% \approx
0.21\%$): $|E_1 - 0.21| < 10^{-3}$. -/
theorem fractionalPercentageError_B1_approx :
    |fractionalPercentageError B_paper B1_numerical - 21 / 100| < 1 / 1000 := by
  norm_num [fractionalPercentageError_apply, B_paper_eq, B1_numerical_eq]

/-- Exact evaluation and bounds for the fractional percentage error
$E_2 = \frac{B - B_2}{B} \cdot 100$ at the reported values $B = 1.588071$ and $B_2 = 1.592931$
(Section 5, lines 499–508): $E_2 = -\frac{486000}{1588071} \approx -0.30603\% \approx -0.31\%$. -/
theorem fractionalPercentageError_B2_exact :
    fractionalPercentageError B_paper B2_numerical = -486000 / 1588071 ∧
      |fractionalPercentageError B_paper B2_numerical - (-306 / 1000)| < 1 / 1000 := by
  norm_num [fractionalPercentageError_apply, B_paper_eq, B2_numerical_eq]

/-- Disproof of the printed value $E_2 = -0.27\%$ in Section 5 (line 508) for the stated inputs
$B = 1.588071$ and $B_2 = 1.592931$: the actual value $E_2 = -486000 / 1588071 \approx -0.30603\%$
differs from $-0.27\%$ by more than $0.036\%$ (exceeding two-decimal rounding tolerance
$0.005\%$). See `## Formalization Notes` in `Papers/arxiv_2011_09889/README.md`. -/
theorem fractionalPercentageError_B2_ne_printed :
    (36 / 1000 : ℝ) < |fractionalPercentageError B_paper B2_numerical - (-27 / 100)| := by
  norm_num [fractionalPercentageError_apply, B_paper_eq, B2_numerical_eq]

/-- Dynamic consistency bridge between any exact Thomas-Fermi BVP solution $y$ with
$y'(0) = -B$ ($B^3 \ge 1/48$) and the first rational approximation $y_a^{(1)}(B, \cdot)$ with
respect to Conditions (i), (ii), and (iii) (Eqs. 3.1–3.3). -/
theorem isDynamicallyConsistentWith_bvp_approxSol1 {y : ℝ → ℝ} {B : ℝ}
    (hy : IsThomasFermiBVPSolution y) (hB : deriv y 0 = -B) (hB3 : 1 / 48 ≤ B ^ 3) :
    IsDynamicallyConsistentWith
      (fun f => SatisfiesInitialConditions B f ∧ SatisfiesMonotonicityBounds B f ∧
        HasSommerfeldAsymptotics f)
      y (approxSol1 B) :=
  ⟨⟨satisfiesInitialConditions_of_isThomasFermiBVPSolution hy hB,
      satisfiesMonotonicityBounds_of_isThomasFermiBVPSolution hy hB,
      hasSommerfeldAsymptotics_of_isThomasFermiBVPSolution hy⟩,
    ⟨satisfiesInitialConditions_approxSol1 B, satisfiesMonotonicityBounds_approxSol1 hB3,
      hasSommerfeldAsymptotics_approxSol1 B⟩⟩

/-- Dynamic consistency bridge between any exact Thomas-Fermi BVP solution $y$ with
$y'(0) = -B$ ($B^3 \ge 259/144$) and the second rational approximation $y_a^{(2)}(B, \cdot)$ with
respect to Conditions (i), (ii), (iii), and (v) (Eqs. 3.1–3.4). -/
theorem isDynamicallyConsistentWith_bvp_approxSol2 {y : ℝ → ℝ} {B : ℝ}
    (hy : IsThomasFermiBVPSolution y) (hB : deriv y 0 = -B) (hB3 : 259 / 144 ≤ B ^ 3) :
    IsDynamicallyConsistentWith
      (fun f => SatisfiesInitialConditions B f ∧ SatisfiesMonotonicityBounds B f ∧
        HasSommerfeldAsymptotics f ∧ HasSmallXFractionalForm B f)
      y (approxSol2 B) := by
  have hB89 : 8 / 9 ≤ B ^ 3 := by linarith
  exact ⟨⟨satisfiesInitialConditions_of_isThomasFermiBVPSolution hy hB,
      satisfiesMonotonicityBounds_of_isThomasFermiBVPSolution hy hB,
      hasSommerfeldAsymptotics_of_isThomasFermiBVPSolution hy,
      hasSmallXFractionalForm_of_isThomasFermiBVPSolution hy hB⟩,
    ⟨satisfiesInitialConditions_approxSol2 B, satisfiesMonotonicityBounds_approxSol2 hB3,
      hasSommerfeldAsymptotics_approxSol2 B, hasSmallXFractionalForm_approxSol2 hB89⟩⟩

end Papers.arxiv_2011_09889
