module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert M. Corless, "Inverse Cubic
   Iteration", arXiv:2007.06571v1, https://arxiv.org/abs/2007.06571v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_06571.MultipleRoots

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Compiled-Source Discrepancy Witnesses and Trajectory Instantiations

Formal counterexamples on genuine smooth `ℝ → ℝ` functions and exact integer/rational orbits,
paired with non-vacuity trajectory instantiations, documenting five compiled-source discrepancies
in Robert M. Corless, *"Inverse Cubic Iteration"* (`arXiv:2007.06571v1`, Sections 4--5, Figure 1,
and Section 7):

1. **Section 4 asymptotic error coefficient**: the displayed error formula prints
   `f⁽⁴⁾(r) f''(r)` instead of `f⁽⁴⁾(r) f'(r)²` in the numerator (`printedAsymptoticErrorCoeff`),
   which vanishes on `quarticPerturbedLinear x = x + x ^ 4` at the simple root `r = 0` (`0 ≠ 1`)
   and fails to be invariant under nonzero rescaling `f ↦ c * f`, whereas `asymptoticErrorConst`
   gives `1` and is scale-invariant. In addition, `iciPairOrbit_quarticPerturbedLinear_exact_order`
   verifies that every unguarded two-point ICI trajectory on `quarticPerturbedLinear` starting
   from `0 < x₁ < x₀ ≤ 1 / 4` converges strictly monotonically to `0` and attains exact Q-order
   `1 + √3`, R-order `1 + √3`, and asymptotic constant `1`.
2. **Section 4 residual error denominator remark**: normalizing residual ratios
   `f(x_{n+1}) / (f(x_{n-1}) * f(x_n)) ^ 2` removes no factor of `f'(r)` from the `(f'(r)) ^ 3`
   denominator; instead it introduces three additional factors of `f'(r)` to yield `24 f'(r) ^ 6`
   (`residualErrorConst`). On `scaledQuarticWitness x = 2 * x + x ^ 4` at `r = 0`, the
   iterate-normalized residual ratio tends to `1`, whereas the residual-to-residual ratio tends
   to `1 / 16` rather than `(24 * f'(0) ^ 2)⁻¹ = 1 / 96` or `1`.
3. **Section 4 exponential benchmark critical points**: the prose formula
   `proseBenchmarkFun x = (x ^ 2 + 1) * Real.exp (-x) - 1 / 3` has unique critical point `x = 1`,
   whereas Figure 1's caption formula `expBenchmarkFun x = (x ^ 2 + x) * Real.exp (-x) - 1 / 3`
   has critical points `x = (1 ± √5) / 2`.
4. **Section 5 error-exponent indexing for initial error `2⁻¹`**: for initial error `2⁻¹`, the
   dyadic error-exponent sequence `dyadicIciExponent 1` (`1, 2, 6, 16, 44, 120, ...`) reaches
   exponents `6, 16, 44` at steps `2, 3, 4` rather than `3, 4, 5`, and reaches `120 > 52` at step
   `5` (surpassing IEEE binary64 precision `2 ^ (-52)` in `5` iterations rather than `6`).
5. **Section 7 double-root ten-iteration error estimate**: starting from `x₀ = 1 / 2` on
   `doubleRootTwo x = (x - 2) ^ 2`, the 10th iterate satisfies
   `|x₁₀ - 2| ≥ (3 / 2) * (2 / 5) ^ 10 > 10 ^ (-4)` (`≈ 1.573e-4`), rather than `"about 10^{-14}"`.

## Main declarations

- `printedAsymptoticErrorCoeff`, `printedAsymptoticErrorCoeff_def`, `quarticPerturbedLinear`,
  `quarticPerturbedLinear_def`, `erratum_asymptoticCoeff_disproof`,
  `printedAsymptoticErrorCoeff_ne_asymptoticErrorConst`,
  `printedAsymptoticErrorCoeff_not_scale_invariant`, `asymptoticErrorConst_scale_invariant`,
  `iciPairOrbit_quarticPerturbedLinear_exact_order`
- `scaledQuarticWitness`, `scaledQuarticWitness_def`, `erratum_residualDenominator_disproof`,
  `tendsto_scaledQuarticWitness_residual_div_eps_sq`
- `proseBenchmarkFun`, `proseBenchmarkFun_def`, `deriv_proseBenchmarkFun`,
  `erratum_expBenchmark_criticalPoints`
- `erratum_halfInit_exponent_indexing`, `erratum_halfInit_doublePrecision_step`
- `erratum_doubleRootTwo_ten_iterations`

## Source correspondence

- `InverseCubicIteration.tex`, Section 4 (The order of the method),
  Figure 1, Section 5 (The cost of the method), and Section 7 (Multiple roots and infinite
  derivatives).

## Formalization Notes

See `README.md#formalization-notes` for full mathematical context on all five items.
-/

@[expose] public section

open Filter Topology
open scoped Real
open NumericalAnalysis.NonlinearEquations

namespace Papers.arxiv_2007_06571

/-! ### Private Derivative Helpers -/

private lemma deriv_const_mul_uncond (c : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) :
    deriv (fun x ↦ c * g x) x₀ = c * deriv g x₀ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hg : DifferentiableAt ℝ g x₀
    · exact deriv_const_mul c hg
    · have hcg : ¬ DifferentiableAt ℝ (fun x ↦ c * g x) x₀ := by
        intro h
        apply hg
        have hinv : DifferentiableAt ℝ (fun x ↦ c⁻¹ * (c * g x)) x₀ := h.const_mul c⁻¹
        simpa [hc] using hinv
      rw [deriv_zero_of_not_differentiableAt hcg, deriv_zero_of_not_differentiableAt hg, mul_zero]

private lemma iteratedDeriv_const_mul_uncond (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x₀ : ℝ) :
    iteratedDeriv n (fun x ↦ c * f x) x₀ = c * iteratedDeriv n f x₀ := by
  induction n generalizing x₀ with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun x ↦ c * f x) = fun x ↦ c * iteratedDeriv n f x :=
      funext ih
    rw [hfun]
    exact deriv_const_mul_uncond c (iteratedDeriv n f) x₀

private lemma deriv_poly4 (a b c : ℝ) :
    deriv (fun x : ℝ ↦ a * x + b * x ^ 2 + c * x ^ 4) =
      fun x ↦ a + 2 * b * x + 4 * c * x ^ 3 := by
  funext x
  have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have h2 : HasDerivAt (fun t : ℝ ↦ b * t ^ 2) (2 * b * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul b using 1
    ring
  have h3 : HasDerivAt (fun t : ℝ ↦ c * t ^ 4) (4 * c * x ^ 3) x := by
    convert (hasDerivAt_pow 4 x).const_mul c using 1
    ring
  exact ((h1.add h2).add h3).deriv

private lemma iteratedDeriv2_poly4 (a b c : ℝ) :
    iteratedDeriv 2 (fun x : ℝ ↦ a * x + b * x ^ 2 + c * x ^ 4) =
      fun x ↦ 2 * b + 12 * c * x ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_poly4]
  funext x
  have h1 : HasDerivAt (fun _ : ℝ ↦ a) 0 x := hasDerivAt_const x a
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * b * t) (2 * b) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * b)
  have h3 : HasDerivAt (fun t : ℝ ↦ 4 * c * t ^ 3) (12 * c * x ^ 2) x := by
    convert (hasDerivAt_pow 3 x).const_mul (4 * c) using 1
    ring
  convert ((h1.add h2).add h3).deriv using 1
  ring

private lemma iteratedDeriv3_poly4 (a b c : ℝ) :
    iteratedDeriv 3 (fun x : ℝ ↦ a * x + b * x ^ 2 + c * x ^ 4) =
      fun x ↦ 24 * c * x := by
  rw [iteratedDeriv_succ, iteratedDeriv2_poly4]
  funext x
  have h1 : HasDerivAt (fun _ : ℝ ↦ 2 * b) 0 x := hasDerivAt_const x (2 * b)
  have h2 : HasDerivAt (fun t : ℝ ↦ 12 * c * t ^ 2) (24 * c * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (12 * c) using 1
    ring
  convert (h1.add h2).deriv using 1
  ring

private lemma iteratedDeriv4_poly4 (a b c : ℝ) :
    iteratedDeriv 4 (fun x : ℝ ↦ a * x + b * x ^ 2 + c * x ^ 4) =
      fun _ ↦ 24 * c := by
  rw [iteratedDeriv_succ, iteratedDeriv3_poly4]
  funext x
  simp

/-! ### 1. Section 4 Asymptotic Error Coefficient Discrepancy & Exact-Order Witness -/

/-- Printed asymptotic error coefficient formula
`(f⁽⁴⁾(r) f''(r) - 10 f'(r) f''(r) f'''(r) + 15 f''(r)³) / (24 f'(r)³)`, which prints
`f''(r)` instead of `f'(r)²` in the leading numerator term. -/
noncomputable def printedAsymptoticErrorCoeff (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (iteratedDeriv 4 f r * iteratedDeriv 2 f r -
    10 * deriv f r * iteratedDeriv 2 f r * iteratedDeriv 3 f r +
    15 * iteratedDeriv 2 f r ^ 3) / (24 * deriv f r ^ 3)

/-- Definitional unfolding of `printedAsymptoticErrorCoeff`. -/
theorem printedAsymptoticErrorCoeff_def (f : ℝ → ℝ) (r : ℝ) :
    printedAsymptoticErrorCoeff f r =
      (iteratedDeriv 4 f r * iteratedDeriv 2 f r -
        10 * deriv f r * iteratedDeriv 2 f r * iteratedDeriv 3 f r +
        15 * iteratedDeriv 2 f r ^ 3) / (24 * deriv f r ^ 3) :=
  rfl

/-- Smooth witness `f(x) = x + x ^ 4` separating `printedAsymptoticErrorCoeff` (`0`) from the true
ICI asymptotic error constant `asymptoticErrorConst` (`1`) at `r = 0`. -/
def quarticPerturbedLinear (x : ℝ) : ℝ := x + x ^ 4

/-- Definitional unfolding of `quarticPerturbedLinear`. -/
theorem quarticPerturbedLinear_def (x : ℝ) : quarticPerturbedLinear x = x + x ^ 4 := rfl

private lemma quarticPerturbedLinear_eq_poly4 :
    quarticPerturbedLinear = fun x : ℝ ↦ 1 * x + 0 * x ^ 2 + 1 * x ^ 4 := by
  funext x
  simp [quarticPerturbedLinear_def]

/-- Smoothness (`C^∞`) of `quarticPerturbedLinear`. -/
theorem contDiff_quarticPerturbedLinear : ContDiff ℝ ⊤ quarticPerturbedLinear := by
  rw [quarticPerturbedLinear_eq_poly4]
  fun_prop

/-- Root condition `quarticPerturbedLinear 0 = 0`. -/
theorem quarticPerturbedLinear_zero : quarticPerturbedLinear 0 = 0 := by
  norm_num [quarticPerturbedLinear_def]

/-- First derivative `deriv quarticPerturbedLinear 0 = 1`. -/
theorem deriv_quarticPerturbedLinear_zero : deriv quarticPerturbedLinear 0 = 1 := by
  rw [quarticPerturbedLinear_eq_poly4, deriv_poly4]
  norm_num

/-- `printedAsymptoticErrorCoeff` evaluates to `0` on `quarticPerturbedLinear` at `0`. -/
theorem printedAsymptoticErrorCoeff_quarticPerturbedLinear :
    printedAsymptoticErrorCoeff quarticPerturbedLinear 0 = 0 := by
  rw [printedAsymptoticErrorCoeff_def, quarticPerturbedLinear_eq_poly4,
    deriv_poly4, iteratedDeriv2_poly4, iteratedDeriv3_poly4, iteratedDeriv4_poly4]
  norm_num

/-- The true asymptotic error constant `asymptoticErrorConst` evaluates to `1` on
`quarticPerturbedLinear` at `0`. -/
theorem asymptoticErrorConst_quarticPerturbedLinear :
    asymptoticErrorConst quarticPerturbedLinear 0 = 1 := by
  rw [asymptoticErrorConst_def, quarticPerturbedLinear_eq_poly4,
    deriv_poly4, iteratedDeriv2_poly4, iteratedDeriv3_poly4, iteratedDeriv4_poly4]
  norm_num

/-- Direct asymptotic limit witness for `quarticPerturbedLinear` at `r = 0`: the normalized error
`(iciStep f f' x₀ x₁ - 0) / ((x₀ - 0) * (x₁ - 0)) ^ 2` converges to `1` (`≠ 0`). -/
theorem erratum_asymptoticCoeff_disproof :
    Tendsto
      (fun p : ℝ × ℝ ↦
        (iciStep quarticPerturbedLinear (deriv quarticPerturbedLinear) p.1 p.2 - 0) /
          ((p.1 - 0) * (p.2 - 0)) ^ 2)
      (𝓝 (0, 0) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0})
      (𝓝 1) := by
  have h := iciStep_sub_div_sq_tendsto
    (contDiff_quarticPerturbedLinear.contDiffAt.of_le (by decide))
    quarticPerturbedLinear_zero (by rw [deriv_quarticPerturbedLinear_zero]; exact one_ne_zero)
  rwa [asymptoticErrorConst_quarticPerturbedLinear] at h

/-- Explicit inequality `printedAsymptoticErrorCoeff quarticPerturbedLinear 0 ≠
asymptoticErrorConst quarticPerturbedLinear 0` (`0 ≠ 1`). -/
theorem printedAsymptoticErrorCoeff_ne_asymptoticErrorConst :
    printedAsymptoticErrorCoeff quarticPerturbedLinear 0 ≠
      asymptoticErrorConst quarticPerturbedLinear 0 := by
  rw [printedAsymptoticErrorCoeff_quarticPerturbedLinear,
    asymptoticErrorConst_quarticPerturbedLinear]
  norm_num

/-- Non-invariance of `printedAsymptoticErrorCoeff` under rescaling `f ↦ 2 * f` on
`x ↦ x + x ^ 2 + x ^ 4` at `r = 0` (`6 ≠ 7`). -/
theorem printedAsymptoticErrorCoeff_not_scale_invariant :
    printedAsymptoticErrorCoeff (fun x ↦ 2 * (x + x ^ 2 + x ^ 4)) 0 ≠
      printedAsymptoticErrorCoeff (fun x ↦ x + x ^ 2 + x ^ 4) 0 := by
  have h1 : (fun x : ℝ ↦ x + x ^ 2 + x ^ 4) = fun x ↦ 1 * x + 1 * x ^ 2 + 1 * x ^ 4 := by
    funext x; ring
  have h2 : (fun x : ℝ ↦ 2 * (x + x ^ 2 + x ^ 4)) =
      fun x ↦ 2 * x + 2 * x ^ 2 + 2 * x ^ 4 := by
    funext x; ring
  rw [printedAsymptoticErrorCoeff_def, printedAsymptoticErrorCoeff_def, h1, h2,
    deriv_poly4, iteratedDeriv2_poly4, iteratedDeriv3_poly4, iteratedDeriv4_poly4,
    deriv_poly4, iteratedDeriv2_poly4, iteratedDeriv3_poly4, iteratedDeriv4_poly4]
  norm_num

/-- Exact scale invariance of the true asymptotic error constant `asymptoticErrorConst` under
multiplying `f` by any nonzero scalar `c`. -/
theorem asymptoticErrorConst_scale_invariant (f : ℝ → ℝ) (r : ℝ) {c : ℝ} (hc : c ≠ 0) :
    asymptoticErrorConst (fun x ↦ c * f x) r = asymptoticErrorConst f r := by
  simp only [asymptoticErrorConst_def, ← iteratedDeriv_one, iteratedDeriv_const_mul_uncond]
  have hnum :
      (c * iteratedDeriv 4 f r) * (c * iteratedDeriv 1 f r) ^ 2 -
        10 * (c * iteratedDeriv 1 f r) * (c * iteratedDeriv 2 f r) *
          (c * iteratedDeriv 3 f r) +
        15 * (c * iteratedDeriv 2 f r) ^ 3 =
      c ^ 3 * (iteratedDeriv 4 f r * iteratedDeriv 1 f r ^ 2 -
        10 * iteratedDeriv 1 f r * iteratedDeriv 2 f r * iteratedDeriv 3 f r +
        15 * iteratedDeriv 2 f r ^ 3) := by
    ring
  have hden : 24 * (c * iteratedDeriv 1 f r) ^ 3 = c ^ 3 * (24 * iteratedDeriv 1 f r ^ 3) := by
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 3 hc)]

private def quarticIciNum (x₀ x₁ : ℝ) : ℝ :=
  1 - 7 * (x₀ + x₁) ^ 3 - 8 * x₁ ^ 6 - 24 * x₀ * x₁ ^ 5 - 3 * x₀ ^ 2 * x₁ ^ 4 +
    4 * x₀ ^ 3 * x₁ ^ 3 - 3 * x₀ ^ 4 * x₁ ^ 2 - 24 * x₀ ^ 5 * x₁ - 8 * x₀ ^ 6 +
    39 * x₀ ^ 2 * x₁ ^ 7 + 65 * x₀ ^ 3 * x₁ ^ 6 + 78 * x₀ ^ 4 * x₁ ^ 5 +
    78 * x₀ ^ 5 * x₁ ^ 4 + 65 * x₀ ^ 6 * x₁ ^ 3 + 39 * x₀ ^ 7 * x₁ ^ 2 +
    12 * x₀ ^ 2 * x₁ ^ 10 + 36 * x₀ ^ 3 * x₁ ^ 9 + 72 * x₀ ^ 4 * x₁ ^ 8 +
    120 * x₀ ^ 5 * x₁ ^ 7 + 136 * x₀ ^ 6 * x₁ ^ 6 + 120 * x₀ ^ 7 * x₁ ^ 5 +
    72 * x₀ ^ 8 * x₁ ^ 4 + 36 * x₀ ^ 9 * x₁ ^ 3 + 12 * x₀ ^ 10 * x₁ ^ 2

private lemma deriv_quarticPerturbedLinear_eq (x : ℝ) :
    deriv quarticPerturbedLinear x = 1 + 4 * x ^ 3 :=
  (((hasDerivAt_id x).add (hasDerivAt_pow 4 x)).congr_deriv (by ring)).deriv

private lemma iciStep_quarticPerturbedLinear_eq {x₀ x₁ : ℝ} (hne : x₀ ≠ x₁)
    (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) :
    iciStep quarticPerturbedLinear (deriv quarticPerturbedLinear) x₀ x₁ =
      x₀ ^ 2 * x₁ ^ 2 * quarticIciNum x₀ x₁ /
        ((1 + x₀ ^ 3 + x₀ ^ 2 * x₁ + x₀ * x₁ ^ 2 + x₁ ^ 3) ^ 3 *
          (1 + 4 * x₀ ^ 3) * (1 + 4 * x₁ ^ 3)) := by
  set S : ℝ := 1 + x₀ ^ 3 + x₀ ^ 2 * x₁ + x₀ * x₁ ^ 2 + x₁ ^ 3
  have hS : 0 < S := by positivity
  have hfp0 : 0 < 1 + 4 * x₀ ^ 3 := by positivity
  have hfp1 : 0 < 1 + 4 * x₁ ^ 3 := by positivity
  have hx10 : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hx01 : x₀ - x₁ ≠ 0 := sub_ne_zero.mpr hne
  have hy_sub1 : quarticPerturbedLinear x₁ - quarticPerturbedLinear x₀ = (x₁ - x₀) * S := by
    simp only [quarticPerturbedLinear_def, S]
    ring
  have hy_sub0 : quarticPerturbedLinear x₀ - quarticPerturbedLinear x₁ = (x₀ - x₁) * S := by
    simp only [quarticPerturbedLinear_def, S]
    ring
  simp only [iciStep_def, iciWeightLeft_def, iciWeightRight_def, iciWeightSecant_def,
    newtonScalarStep_apply, secantScalarStep_apply, deriv_quarticPerturbedLinear_eq]
  rw [hy_sub0, hy_sub1]
  simp only [quarticPerturbedLinear_def, quarticIciNum, S]
  field_simp [hx10, hx01, hS.ne', hfp0.ne', hfp1.ne']
  ring

private lemma iciStep_quarticPerturbedLinear_bounds {x₀ x₁ : ℝ}
    (hx₁ : 0 < x₁) (h10 : x₁ < x₀) (hx₀ : x₀ ≤ 1 / 4) :
    0 < iciStep quarticPerturbedLinear (deriv quarticPerturbedLinear) x₀ x₁ ∧
      iciStep quarticPerturbedLinear (deriv quarticPerturbedLinear) x₀ x₁ ≤ (1 / 4) * x₁ := by
  have hx₀_pos : 0 < x₀ := hx₁.trans h10
  have hx₁_le : x₁ ≤ 1 / 4 := h10.le.trans hx₀
  rw [iciStep_quarticPerturbedLinear_eq h10.ne' hx₀_pos.le hx₁.le]
  set S : ℝ := 1 + x₀ ^ 3 + x₀ ^ 2 * x₁ + x₀ * x₁ ^ 2 + x₁ ^ 3
  have hden_ge : 1 ≤ S ^ 3 * (1 + 4 * x₀ ^ 3) * (1 + 4 * x₁ ^ 3) := by
    have hS1 : 1 ≤ S := by
      simp only [S]
      nlinarith [pow_nonneg hx₀_pos.le 3, pow_nonneg hx₁.le 3,
        mul_nonneg (sq_nonneg x₀) hx₁.le, mul_nonneg hx₀_pos.le (sq_nonneg x₁)]
    have hf0 : 1 ≤ 1 + 4 * x₀ ^ 3 := by nlinarith [pow_nonneg hx₀_pos.le 3]
    have hf1 : 1 ≤ 1 + 4 * x₁ ^ 3 := by nlinarith [pow_nonneg hx₁.le 3]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hS1) hf0) hf1
  have hpow_le : ∀ k : ℕ, x₀ ^ k ≤ (1 / 4 : ℝ) ^ k ∧ x₁ ^ k ≤ (1 / 4 : ℝ) ^ k := fun k ↦
    ⟨pow_le_pow_left₀ hx₀_pos.le hx₀ k, pow_le_pow_left₀ hx₁.le hx₁_le k⟩
  have hpow_mul : ∀ {d a b : ℕ}, a + b = d → x₀ ^ a * x₁ ^ b ≤ (1 / 4 : ℝ) ^ d := by
    intro d a b hab
    rw [← hab, pow_add]
    exact mul_le_mul (hpow_le a).1 (hpow_le b).2 (by positivity) (by positivity)
  have hsum_le : (x₀ + x₁) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hneg6 : 8 * x₁ ^ 6 + 24 * x₀ * x₁ ^ 5 + 3 * x₀ ^ 2 * x₁ ^ 4 +
      3 * x₀ ^ 4 * x₁ ^ 2 + 24 * x₀ ^ 5 * x₁ + 8 * x₀ ^ 6 ≤ 70 * (1 / 4 : ℝ) ^ 6 := by
    have p1 : x₁ ^ 6 ≤ (1 / 4 : ℝ) ^ 6 := (hpow_le 6).2
    have p2 : x₀ ^ 6 ≤ (1 / 4 : ℝ) ^ 6 := (hpow_le 6).1
    have p3 : x₀ * x₁ ^ 5 ≤ (1 / 4 : ℝ) ^ 6 := by
      simpa using hpow_mul (d := 6) (a := 1) (b := 5) rfl
    have p4 : x₀ ^ 5 * x₁ ≤ (1 / 4 : ℝ) ^ 6 := by
      simpa using hpow_mul (d := 6) (a := 5) (b := 1) rfl
    have p5 : x₀ ^ 2 * x₁ ^ 4 ≤ (1 / 4 : ℝ) ^ 6 := hpow_mul (d := 6) (a := 2) (b := 4) rfl
    have p6 : x₀ ^ 4 * x₁ ^ 2 ≤ (1 / 4 : ℝ) ^ 6 := hpow_mul (d := 6) (a := 4) (b := 2) rfl
    linarith
  have hQ_pos : 0 < quarticIciNum x₀ x₁ := by
    have hpos_terms : 0 ≤ 4 * x₀ ^ 3 * x₁ ^ 3 +
        39 * x₀ ^ 2 * x₁ ^ 7 + 65 * x₀ ^ 3 * x₁ ^ 6 + 78 * x₀ ^ 4 * x₁ ^ 5 +
        78 * x₀ ^ 5 * x₁ ^ 4 + 65 * x₀ ^ 6 * x₁ ^ 3 + 39 * x₀ ^ 7 * x₁ ^ 2 +
        12 * x₀ ^ 2 * x₁ ^ 10 + 36 * x₀ ^ 3 * x₁ ^ 9 + 72 * x₀ ^ 4 * x₁ ^ 8 +
        120 * x₀ ^ 5 * x₁ ^ 7 + 136 * x₀ ^ 6 * x₁ ^ 6 + 120 * x₀ ^ 7 * x₁ ^ 5 +
        72 * x₀ ^ 8 * x₁ ^ 4 + 36 * x₀ ^ 9 * x₁ ^ 3 + 12 * x₀ ^ 10 * x₁ ^ 2 := by
      positivity
    rw [quarticIciNum]
    linarith
  have hQ_le : quarticIciNum x₀ x₁ ≤ 2 := by
    have hsub_nn : 0 ≤ 7 * (x₀ + x₁) ^ 3 + 8 * x₁ ^ 6 + 24 * x₀ * x₁ ^ 5 + 3 * x₀ ^ 2 * x₁ ^ 4 +
        3 * x₀ ^ 4 * x₁ ^ 2 + 24 * x₀ ^ 5 * x₁ + 8 * x₀ ^ 6 := by
      positivity
    have h33 : x₀ ^ 3 * x₁ ^ 3 ≤ (1 / 4 : ℝ) ^ 6 := hpow_mul (d := 6) (a := 3) (b := 3) rfl
    have m27 := hpow_mul (d := 9) (a := 2) (b := 7) rfl
    have m36 := hpow_mul (d := 9) (a := 3) (b := 6) rfl
    have m45 := hpow_mul (d := 9) (a := 4) (b := 5) rfl
    have m54 := hpow_mul (d := 9) (a := 5) (b := 4) rfl
    have m63 := hpow_mul (d := 9) (a := 6) (b := 3) rfl
    have m72 := hpow_mul (d := 9) (a := 7) (b := 2) rfl
    have n210 := hpow_mul (d := 12) (a := 2) (b := 10) rfl
    have n39 := hpow_mul (d := 12) (a := 3) (b := 9) rfl
    have n48 := hpow_mul (d := 12) (a := 4) (b := 8) rfl
    have n57 := hpow_mul (d := 12) (a := 5) (b := 7) rfl
    have n66 := hpow_mul (d := 12) (a := 6) (b := 6) rfl
    have n75 := hpow_mul (d := 12) (a := 7) (b := 5) rfl
    have n84 := hpow_mul (d := 12) (a := 8) (b := 4) rfl
    have n93 := hpow_mul (d := 12) (a := 9) (b := 3) rfl
    have n102 := hpow_mul (d := 12) (a := 10) (b := 2) rfl
    rw [quarticIciNum]
    linarith
  constructor
  · exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hx₀_pos) (sq_pos_of_pos hx₁)) hQ_pos)
      (by linarith)
  · calc
      x₀ ^ 2 * x₁ ^ 2 * quarticIciNum x₀ x₁ /
          (S ^ 3 * (1 + 4 * x₀ ^ 3) * (1 + 4 * x₁ ^ 3))
        ≤ x₀ ^ 2 * x₁ ^ 2 * 2 / 1 := by gcongr
      _ = (2 * x₀ ^ 2 * x₁) * x₁ := by ring
      _ ≤ (2 * (1 / 4 : ℝ) ^ 2 * (1 / 4 : ℝ)) * x₁ := by gcongr
      _ ≤ (1 / 4 : ℝ) * x₁ := by
          have : (2 : ℝ) * (1 / 4) ^ 2 * (1 / 4) ≤ 1 / 4 := by norm_num
          exact mul_le_mul_of_nonneg_right this hx₁.le

/-- Explicit instantiation of `iciPairOrbit_exact_order` and `asymptoticErrorConst` on
`quarticPerturbedLinear x = x + x ^ 4` at the simple root `r = 0`
(`asymptoticErrorConst quarticPerturbedLinear 0 = 1`) for every initial pair `(x₀, x₁)` with
`0 < x₁ < x₀ ≤ 1 / 4` (for instance `x₀ = 1 / 4`, `x₁ = 1 / 8`): the unguarded two-point ICI
sequence remains strictly positive and strictly decreasing, converges to `0`, and realizes exact
Q-order `1 + √3`, R-order `1 + √3`, and asymptotic constant `1`. -/
theorem iciPairOrbit_quarticPerturbedLinear_exact_order {x₀ x₁ : ℝ}
    (hx₁ : 0 < x₁) (h10 : x₁ < x₀) (hx₀ : x₀ ≤ 1 / 4) :
    let x := iciPairOrbit quarticPerturbedLinear (deriv quarticPerturbedLinear) x₀ x₁
    (∀ n : ℕ, 0 < x (n + 1) ∧ x (n + 1) < x n ∧ x n ≤ 1 / 4) ∧
    Tendsto x atTop (𝓝 0) ∧
    Tendsto (fun n ↦ |x (n + 1) - 0| / |x n - 0| ^ twoStepOrder) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ Real.log |x (n + 1) - 0| / Real.log |x n - 0|) atTop
      (𝓝 twoStepOrder) ∧
    Tendsto (fun n ↦ (-Real.log |x n - 0|) ^ (1 / (n : ℝ))) atTop (𝓝 twoStepOrder) := by
  intro x
  have hmono : ∀ n : ℕ, 0 < x (n + 1) ∧ x (n + 1) < x n ∧ x n ≤ 1 / 4 ∧
      x (n + 1) ≤ (1 / 4) ^ n * x₁ := by
    intro n
    induction n with
    | zero =>
      exact ⟨hx₁, h10, hx₀, by norm_num [x]⟩
    | succ k ih =>
      rcases ih with ⟨hk1_pos, hk1_lt, hxk_le, hxk1_pow⟩
      have hxk1_le : x (k + 1) ≤ 1 / 4 := hk1_lt.le.trans hxk_le
      have hstep := iciStep_quarticPerturbedLinear_bounds hk1_pos hk1_lt hxk_le
      have hx2_eq : x (k + 2) =
          iciStep quarticPerturbedLinear (deriv quarticPerturbedLinear) (x k) (x (k + 1)) := rfl
      rw [← hx2_eq] at hstep
      refine ⟨hstep.1, hstep.2.trans_lt (by linarith), hxk1_le, ?_⟩
      calc
        x (k + 2) ≤ (1 / 4 : ℝ) * x (k + 1) := hstep.2
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ k * x₁) :=
            mul_le_mul_of_nonneg_left hxk1_pow (by norm_num)
        _ = (1 / 4 : ℝ) ^ (k + 1) * x₁ := by
            rw [pow_succ']
            ring
  have hmono' : ∀ n : ℕ, 0 < x (n + 1) ∧ x (n + 1) < x n ∧ x n ≤ 1 / 4 :=
    fun n ↦ ⟨(hmono n).1, (hmono n).2.1, (hmono n).2.2.1⟩
  have hpos_all : ∀ n : ℕ, 0 < x n := fun n ↦ (hmono' n).1.trans (hmono' n).2.1
  have htend : Tendsto x atTop (𝓝 0) := by
    have hshift : Tendsto (fun n : ℕ ↦ x (n + 1)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun n ↦ (hmono n).1.le) (fun n ↦ (hmono n).2.2.2)
      have hpow : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using hpow.mul_const x₁
    exact (tendsto_add_atTop_iff_nat 1).mp hshift
  have hC_val : asymptoticErrorConst quarticPerturbedLinear 0 = 1 :=
    asymptoticErrorConst_quarticPerturbedLinear
  have hlim := iciPairOrbit_exact_order
    (contDiff_quarticPerturbedLinear.contDiffAt.of_le (by decide))
    quarticPerturbedLinear_zero
    (by rw [deriv_quarticPerturbedLinear_zero]; exact one_ne_zero)
    (by rw [hC_val]; exact one_ne_zero)
    htend
    (Eventually.of_forall fun n ↦ (hmono' n).2.1.ne')
    (Eventually.of_forall fun n ↦ (hpos_all n).ne')
  rw [hC_val, norm_one, Real.one_rpow] at hlim
  simpa only [Real.norm_eq_abs] using ⟨hmono', htend, hlim.1, hlim.2.1, hlim.2.2⟩

/-! ### 2. Section 4 Residual Error Denominator Discrepancy -/

/-- Smooth witness `f(x) = 2 * x + x ^ 4` (`f(0) = 0`, `f'(0) = 2`) distinguishing
iterate-normalized residual limits (`1`) from residual-to-residual limits (`1 / 16`). -/
def scaledQuarticWitness (x : ℝ) : ℝ := 2 * x + x ^ 4

/-- Definitional unfolding of `scaledQuarticWitness`. -/
theorem scaledQuarticWitness_def (x : ℝ) : scaledQuarticWitness x = 2 * x + x ^ 4 := rfl

private lemma scaledQuarticWitness_eq_poly4 :
    scaledQuarticWitness = fun x : ℝ ↦ 2 * x + 0 * x ^ 2 + 1 * x ^ 4 := by
  funext x
  simp [scaledQuarticWitness_def]

/-- Smoothness (`C^∞`) of `scaledQuarticWitness`. -/
theorem contDiff_scaledQuarticWitness : ContDiff ℝ ⊤ scaledQuarticWitness := by
  rw [scaledQuarticWitness_eq_poly4]
  fun_prop

/-- Root condition `scaledQuarticWitness 0 = 0`. -/
theorem scaledQuarticWitness_zero : scaledQuarticWitness 0 = 0 := by
  norm_num [scaledQuarticWitness_def]

/-- First derivative `deriv scaledQuarticWitness 0 = 2`. -/
theorem deriv_scaledQuarticWitness_zero : deriv scaledQuarticWitness 0 = 2 := by
  rw [scaledQuarticWitness_eq_poly4, deriv_poly4]
  norm_num

/-- True iterate asymptotic error constant `asymptoticErrorConst scaledQuarticWitness 0 = 1 / 2`. -/
theorem asymptoticErrorConst_scaledQuarticWitness :
    asymptoticErrorConst scaledQuarticWitness 0 = 1 / 2 := by
  rw [asymptoticErrorConst_def, scaledQuarticWitness_eq_poly4,
    deriv_poly4, iteratedDeriv2_poly4, iteratedDeriv3_poly4, iteratedDeriv4_poly4]
  norm_num

/-- True residual-to-residual asymptotic constant
`residualErrorConst scaledQuarticWitness 0 = 1 / 16`. -/
theorem residualErrorConst_scaledQuarticWitness :
    residualErrorConst scaledQuarticWitness 0 = 1 / 16 := by
  rw [residualErrorConst_def, scaledQuarticWitness_eq_poly4,
    deriv_poly4, iteratedDeriv2_poly4, iteratedDeriv3_poly4, iteratedDeriv4_poly4]
  norm_num

/-- When normalized by the iterate product `(x₀ * x₁) ^ 2`, the residual
`scaledQuarticWitness (iciStep ...) / (x₀ * x₁) ^ 2` converges to
`deriv scaledQuarticWitness 0 * asymptoticErrorConst scaledQuarticWitness 0 = 1`. -/
theorem tendsto_scaledQuarticWitness_residual_div_eps_sq :
    Tendsto
      (fun p : ℝ × ℝ ↦
        scaledQuarticWitness
            (iciStep scaledQuarticWitness (deriv scaledQuarticWitness) p.1 p.2) /
          (p.1 * p.2) ^ 2)
      (𝓝 (0, 0) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0})
      (𝓝 1) := by
  have h := iciStep_residual_iterate_tendsto
    (contDiff_scaledQuarticWitness.contDiffAt.of_le (by decide))
    scaledQuarticWitness_zero (by rw [deriv_scaledQuarticWitness_zero]; norm_num)
  have hlim : deriv scaledQuarticWitness 0 * asymptoticErrorConst scaledQuarticWitness 0 = 1 := by
    rw [deriv_scaledQuarticWitness_zero, asymptoticErrorConst_scaledQuarticWitness]
    norm_num
  rw [hlim] at h
  simpa only [sub_zero] using h

/-- Disproof of the residual denominator remark on `scaledQuarticWitness` at `r = 0`:
removing one factor of `f'(0)` from `24 * (f'(0)) ^ 3` gives `24 * (f'(0)) ^ 2 = 96` (yielding
`(24 * f'(0) ^ 2)⁻¹ = 1 / 96` and numerator-over-`96` equal to `1`), whereas the true
residual-to-residual ratio `f(x_{n+1}) / (f(x_{n-1}) * f(x_n)) ^ 2` converges to
`residualErrorConst scaledQuarticWitness 0 = 1 / 16`. -/
theorem erratum_residualDenominator_disproof :
    (24 * deriv scaledQuarticWitness 0 ^ 2)⁻¹ ≠
      residualErrorConst scaledQuarticWitness 0 ∧
    (iteratedDeriv 4 scaledQuarticWitness 0 * deriv scaledQuarticWitness 0 ^ 2 -
      10 * deriv scaledQuarticWitness 0 * iteratedDeriv 2 scaledQuarticWitness 0 *
        iteratedDeriv 3 scaledQuarticWitness 0 +
      15 * iteratedDeriv 2 scaledQuarticWitness 0 ^ 3) /
      (24 * deriv scaledQuarticWitness 0 ^ 2) ≠
      residualErrorConst scaledQuarticWitness 0 ∧
    residualErrorConst scaledQuarticWitness 0 = 1 / 16 ∧
    Tendsto
      (fun p : ℝ × ℝ ↦
        scaledQuarticWitness
            (iciStep scaledQuarticWitness (deriv scaledQuarticWitness) p.1 p.2) /
          (scaledQuarticWitness p.1 * scaledQuarticWitness p.2) ^ 2)
      (𝓝 (0, 0) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0})
      (𝓝 (1 / 16)) := by
  have hlim := iciStep_residual_ratio_tendsto
    (contDiff_scaledQuarticWitness.contDiffAt.of_le (by decide))
    scaledQuarticWitness_zero (by rw [deriv_scaledQuarticWitness_zero]; norm_num)
  rw [residualErrorConst_scaledQuarticWitness] at hlim
  refine ⟨?_, ?_, residualErrorConst_scaledQuarticWitness, hlim⟩
  · rw [deriv_scaledQuarticWitness_zero, residualErrorConst_scaledQuarticWitness]
    norm_num
  · rw [residualErrorConst_scaledQuarticWitness, scaledQuarticWitness_eq_poly4,
      deriv_poly4, iteratedDeriv2_poly4, iteratedDeriv3_poly4, iteratedDeriv4_poly4]
    norm_num

/-! ### 3. Section 4 Prose Benchmark vs Figure 1 Caption -/

/-- Prose exponential benchmark function `f(x) = (x ^ 2 + 1) * exp (-x) - 1 / 3`. -/
noncomputable def proseBenchmarkFun (x : ℝ) : ℝ :=
  (x ^ 2 + 1) * Real.exp (-x) - 1 / 3

/-- Definitional unfolding of `proseBenchmarkFun`. -/
theorem proseBenchmarkFun_def (x : ℝ) :
    proseBenchmarkFun x = (x ^ 2 + 1) * Real.exp (-x) - 1 / 3 :=
  rfl

/-- Analytic derivative of `proseBenchmarkFun`: `-(x - 1) ^ 2 * Real.exp (-x)`. -/
theorem deriv_proseBenchmarkFun (x : ℝ) :
    deriv proseBenchmarkFun x = -(x - 1) ^ 2 * Real.exp (-x) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * x) x := by
    convert (hasDerivAt_pow 2 x).add_const (1 : ℝ) using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hsub : HasDerivAt proseBenchmarkFun (-(x - 1) ^ 2 * Real.exp (-x)) x := by
    rw [show proseBenchmarkFun = fun t : ℝ ↦ (t ^ 2 + 1) * Real.exp (-t) - 1 / 3 from rfl]
    convert (h1.mul h2).sub_const (1 / 3 : ℝ) using 1
    ring
  exact hsub.deriv

/-- Critical-point comparison between `proseBenchmarkFun` and Figure 1's `expBenchmarkFun`:
`proseBenchmarkFun` has unique critical point `x = 1` (so `(1 ± √5) / 2` are not critical points),
whereas `expBenchmarkFun` has critical points `(1 ± √5) / 2` matching the figure caption. -/
theorem erratum_expBenchmark_criticalPoints :
    (∀ x : ℝ, deriv proseBenchmarkFun x = 0 ↔ x = 1) ∧
    deriv proseBenchmarkFun ((1 + √5) / 2) ≠ 0 ∧
    deriv proseBenchmarkFun ((1 - √5) / 2) ≠ 0 ∧
    (∀ x : ℝ, deriv expBenchmarkFun x = 0 ↔
      x = (1 + √5) / 2 ∨ x = (1 - √5) / 2) := by
  have hprose : ∀ x : ℝ, deriv proseBenchmarkFun x = 0 ↔ x = 1 := by
    intro x
    rw [deriv_proseBenchmarkFun, mul_eq_zero, neg_eq_zero, sq_eq_zero_iff, sub_eq_zero]
    simp [Real.exp_ne_zero (-x)]
  refine ⟨hprose, ?_, ?_, ?_⟩
  · rw [ne_eq, hprose]
    intro h
    have hs : √5 = 1 := by linarith
    have h5 : (5 : ℝ) = 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num at h5
  · rw [ne_eq, hprose]
    intro h
    have hs : √5 = -1 := by linarith
    have hnn : (0 : ℝ) ≤ √5 := Real.sqrt_nonneg 5
    linarith
  · intro x
    have hfac : x ^ 2 - x - 1 = (x - (1 + √5) / 2) * (x - (1 - √5) / 2) := by
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
    rw [deriv_expBenchmarkFun, hfac, mul_eq_zero, neg_eq_zero, mul_eq_zero,
      sub_eq_zero, sub_eq_zero]
    simp [Real.exp_ne_zero (-x)]

/-! ### 4. Section 5 Error-Exponent Indexing for Initial Error `2⁻¹` -/

/-- Exact index values of `dyadicIciExponent 1`: `6, 16, 44` occur at indices `2, 3, 4` (not
`3, 4, 5`), and index `5` reaches `120`. -/
theorem erratum_halfInit_exponent_indexing :
    dyadicIciExponent 1 0 = 1 ∧
    dyadicIciExponent 1 1 = 2 ∧
    dyadicIciExponent 1 2 = 6 ∧
    dyadicIciExponent 1 3 = 16 ∧
    dyadicIciExponent 1 4 = 44 ∧
    dyadicIciExponent 1 5 = 120 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Step `4` (`44 ≤ 52`) has not yet reached IEEE binary64 precision `2 ^ (-52)`, whereas step `5`
(`120 > 52`) achieves `2 ^ (-120) < 2 ^ (-52)` in `5` iterations rather than `6`. -/
theorem erratum_halfInit_doublePrecision_step :
    dyadicIciExponent 1 4 ≤ 52 ∧
    52 < dyadicIciExponent 1 5 ∧
    (2 : ℝ) ^ (-(dyadicIciExponent 1 5 : ℤ)) < (2 : ℝ) ^ (-(52 : ℤ)) := by
  refine ⟨by decide, by decide, ?_⟩
  rw [show dyadicIciExponent 1 5 = 120 from rfl]
  exact zpow_lt_zpow_right₀ (by norm_num) (by decide)

/-! ### 5. Section 7 Double-Root Ten-Iteration Error Estimate -/

/-- Disproof of the Section 7 ten-iteration error estimate on `doubleRootTwo x = (x - 2) ^ 2`
starting from `x₀ = 1 / 2`: the 10th iterate satisfies
`|x₁₀ - 2| ≥ (3 / 2) * (2 / 5) ^ 10 = 1536 / 9765625 > 1 / 10000` (`≈ 1.573e-4`), rather than
`"about 10^{-14}"`. -/
theorem erratum_doubleRootTwo_ten_iterations :
    let x := iciOrbit (doubleRootTwo : ℝ → ℝ) (deriv doubleRootTwo) (1 / 2 : ℝ)
    (3 / 2 : ℝ) * (2 / 5 : ℝ) ^ 10 ≤ |x 10 - 2| ∧
    (1 / 10000 : ℝ) < |x 10 - 2| := by
  intro x
  have hb := (doubleRootTwo_half_error_bounds 10).1
  refine ⟨hb, ?_⟩
  have hnum : (1 / 10000 : ℝ) < (3 / 2 : ℝ) * (2 / 5 : ℝ) ^ 10 := by norm_num
  linarith

end Papers.arxiv_2007_06571
