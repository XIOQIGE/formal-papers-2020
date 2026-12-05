module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Zhang, Yanhui Lv, "Supercloseness of
   finite element method on a Bakhvalov-type mesh for a singularly perturbed problem with two
   parameters", arXiv:2011.05631, https://arxiv.org/abs/2011.05631. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05631.Defs
public import Papers.arxiv_2011_05631.FiniteElement
public import Papers.arxiv_2011_05631.Mesh
public import Papers.arxiv_2011_05631.Regularity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 5 Exact-Solution Benchmark and Intended-Domain Non-Vacuity

Formalizes the constant-coefficient two-parameter singularly perturbed benchmark problem from
Section 5 of `arXiv:2011.05631`,
`-ε₁ u'' + ε₂ u' + u = cos(π x)` on `(0, 1)`, `u(0) = u(1) = 0`,
verifies its closed-form exact solution
`u(x) = a cos(π x) + b sin(π x) + A e^{-μ₀ x} + B e^{-μ₁(1-x)}`,
and proves joint intended-domain satisfiability of all regularity, coercivity, characteristic,
and Bakhvalov-mesh hypotheses at concrete non-degenerate parameters
(`ε₁ = 10⁻⁸`, `ε₂ = 10⁻⁴`, `p = 1/2`, `κ = 1/2`, `τ = 5/2`, `N = 16`).

## Main declarations

- `benchmarkMu0`, `benchmarkMu1`, `benchmarkCoeffA`, `benchmarkCoeffB`, `benchmarkCoeffLayer0`,
  `benchmarkCoeffLayer1`, `benchmarkExactSol`: closed-form benchmark parameters and exact solution.
- `benchmarkExactSol_isClassicalSolution`: proves `benchmarkExactSol` solves the Section 5 BVP
  for every `ε₁ > 0`, `ε₂ > 0`.
- `benchmarkExactSol_ne_zero`: proves `benchmarkExactSol` is non-degenerate (`≠ 0`).
- `benchmark_joint_hypotheses_inhabited`: verifies joint satisfiability of all standing problem,
  Lemma 1, Bakhvalov-mesh, weak-solution, and Galerkin-FE hypotheses on the Section 5 problem.

## Source correspondence

Corresponds to Section 5 ("Numerical experimentation", exact-solution test problem) of Jin Zhang
and Yanhui Lv, *Supercloseness of finite element method on a Bakhvalov-type mesh for a singularly
perturbed problem with two parameters*, `arXiv:2011.05631`.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05631

open Set

/-- Characteristic left-layer parameter `μ₀ = (-ε₂ + √(ε₂² + 4 ε₁)) / (2 ε₁)` for `b = c = 1`. -/
def benchmarkMu0 (ε₁ ε₂ : ℝ) : ℝ :=
  (-ε₂ + Real.sqrt (ε₂ ^ 2 + 4 * ε₁)) / (2 * ε₁)

theorem benchmarkMu0_def (ε₁ ε₂ : ℝ) :
    benchmarkMu0 ε₁ ε₂ = (-ε₂ + Real.sqrt (ε₂ ^ 2 + 4 * ε₁)) / (2 * ε₁) := by rfl

/-- Characteristic right-layer parameter `μ₁ = (ε₂ + √(ε₂² + 4 ε₁)) / (2 ε₁)` for `b = c = 1`. -/
def benchmarkMu1 (ε₁ ε₂ : ℝ) : ℝ :=
  (ε₂ + Real.sqrt (ε₂ ^ 2 + 4 * ε₁)) / (2 * ε₁)

theorem benchmarkMu1_def (ε₁ ε₂ : ℝ) :
    benchmarkMu1 ε₁ ε₂ = (ε₂ + Real.sqrt (ε₂ ^ 2 + 4 * ε₁)) / (2 * ε₁) := by rfl

/-- Smooth cosine amplitude `a = (ε₁ π² + 1) / (ε₂² π² + (ε₁ π² + 1)²)` of the Section 5
benchmark solution. -/
def benchmarkCoeffA (ε₁ ε₂ : ℝ) : ℝ :=
  (ε₁ * Real.pi ^ 2 + 1) / (ε₂ ^ 2 * Real.pi ^ 2 + (ε₁ * Real.pi ^ 2 + 1) ^ 2)

theorem benchmarkCoeffA_def (ε₁ ε₂ : ℝ) :
    benchmarkCoeffA ε₁ ε₂ =
      (ε₁ * Real.pi ^ 2 + 1) / (ε₂ ^ 2 * Real.pi ^ 2 + (ε₁ * Real.pi ^ 2 + 1) ^ 2) := by rfl

/-- Smooth sine amplitude `b = (ε₂ π) / (ε₂² π² + (ε₁ π² + 1)²)` of the Section 5
benchmark solution. -/
def benchmarkCoeffB (ε₁ ε₂ : ℝ) : ℝ :=
  (ε₂ * Real.pi) / (ε₂ ^ 2 * Real.pi ^ 2 + (ε₁ * Real.pi ^ 2 + 1) ^ 2)

theorem benchmarkCoeffB_def (ε₁ ε₂ : ℝ) :
    benchmarkCoeffB ε₁ ε₂ =
      (ε₂ * Real.pi) / (ε₂ ^ 2 * Real.pi ^ 2 + (ε₁ * Real.pi ^ 2 + 1) ^ 2) := by rfl

/-- Left boundary-layer coefficient `A = -a (1 + e^{-μ₁}) / (1 - e^{-μ₀ - μ₁})` of the
Section 5 benchmark solution. -/
def benchmarkCoeffLayer0 (ε₁ ε₂ : ℝ) : ℝ :=
  -benchmarkCoeffA ε₁ ε₂ *
    ((1 + Real.exp (-benchmarkMu1 ε₁ ε₂)) /
      (1 - Real.exp (-benchmarkMu0 ε₁ ε₂ - benchmarkMu1 ε₁ ε₂)))

theorem benchmarkCoeffLayer0_def (ε₁ ε₂ : ℝ) :
    benchmarkCoeffLayer0 ε₁ ε₂ =
      -benchmarkCoeffA ε₁ ε₂ *
        ((1 + Real.exp (-benchmarkMu1 ε₁ ε₂)) /
          (1 - Real.exp (-benchmarkMu0 ε₁ ε₂ - benchmarkMu1 ε₁ ε₂))) := by rfl

/-- Right boundary-layer coefficient `B = a (1 + e^{-μ₀}) / (1 - e^{-μ₀ - μ₁})` of the
Section 5 benchmark solution. -/
def benchmarkCoeffLayer1 (ε₁ ε₂ : ℝ) : ℝ :=
  benchmarkCoeffA ε₁ ε₂ *
    ((1 + Real.exp (-benchmarkMu0 ε₁ ε₂)) /
      (1 - Real.exp (-benchmarkMu0 ε₁ ε₂ - benchmarkMu1 ε₁ ε₂)))

theorem benchmarkCoeffLayer1_def (ε₁ ε₂ : ℝ) :
    benchmarkCoeffLayer1 ε₁ ε₂ =
      benchmarkCoeffA ε₁ ε₂ *
        ((1 + Real.exp (-benchmarkMu0 ε₁ ε₂)) /
          (1 - Real.exp (-benchmarkMu0 ε₁ ε₂ - benchmarkMu1 ε₁ ε₂))) := by rfl

/-- Closed-form exact solution of `-ε₁ u'' + ε₂ u' + u = cos(π x)`, `u(0) = u(1) = 0`. -/
def benchmarkExactSol (ε₁ ε₂ : ℝ) (x : ℝ) : ℝ :=
  benchmarkCoeffA ε₁ ε₂ * Real.cos (Real.pi * x) +
    benchmarkCoeffB ε₁ ε₂ * Real.sin (Real.pi * x) +
    benchmarkCoeffLayer0 ε₁ ε₂ * Real.exp (-benchmarkMu0 ε₁ ε₂ * x) +
    benchmarkCoeffLayer1 ε₁ ε₂ * Real.exp (-benchmarkMu1 ε₁ ε₂ * (1 - x))

theorem benchmarkExactSol_def (ε₁ ε₂ x : ℝ) :
    benchmarkExactSol ε₁ ε₂ x =
      benchmarkCoeffA ε₁ ε₂ * Real.cos (Real.pi * x) +
        benchmarkCoeffB ε₁ ε₂ * Real.sin (Real.pi * x) +
        benchmarkCoeffLayer0 ε₁ ε₂ * Real.exp (-benchmarkMu0 ε₁ ε₂ * x) +
        benchmarkCoeffLayer1 ε₁ ε₂ * Real.exp (-benchmarkMu1 ε₁ ε₂ * (1 - x)) := by rfl

theorem mu0_const_one {ε₁ ε₂ : ℝ} :
    mu0 ε₁ ε₂ (fun _ ↦ 1) (fun _ ↦ 1) = benchmarkMu0 ε₁ ε₂ := by
  rw [mu0_def, benchmarkMu0_def]
  have himg : charRoot0 ε₁ ε₂ (fun _ ↦ 1) (fun _ ↦ 1) '' Icc (0 : ℝ) 1 =
      {((ε₂ * 1 - Real.sqrt ((ε₂ * 1) ^ 2 + 4 * ε₁ * 1)) / (2 * ε₁))} := by
    ext y
    simp only [mem_image, mem_singleton_iff, charRoot0_def]
    constructor
    · rintro ⟨x, -, rfl⟩; rfl
    · intro hy; exact ⟨0, ⟨le_rfl, zero_le_one⟩, hy.symm⟩
  rw [himg, csSup_singleton]
  simp only [mul_one]
  ring

theorem mu1_const_one {ε₁ ε₂ : ℝ} :
    mu1 ε₁ ε₂ (fun _ ↦ 1) (fun _ ↦ 1) = benchmarkMu1 ε₁ ε₂ := by
  rw [mu1_def, benchmarkMu1_def]
  have himg : charRoot1 ε₁ ε₂ (fun _ ↦ 1) (fun _ ↦ 1) '' Icc (0 : ℝ) 1 =
      {((ε₂ * 1 + Real.sqrt ((ε₂ * 1) ^ 2 + 4 * ε₁ * 1)) / (2 * ε₁))} := by
    ext y
    simp only [mem_image, mem_singleton_iff, charRoot1_def]
    constructor
    · rintro ⟨x, -, rfl⟩; rfl
    · intro hy; exact ⟨0, ⟨le_rfl, zero_le_one⟩, hy.symm⟩
  rw [himg, csInf_singleton]
  simp only [mul_one]

theorem benchmarkMu0_pos {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    0 < benchmarkMu0 ε₁ ε₂ := by
  rw [benchmarkMu0_def]
  apply div_pos _ (by linarith)
  have hlt : Real.sqrt (ε₂ ^ 2) < Real.sqrt (ε₂ ^ 2 + 4 * ε₁) :=
    Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  rw [Real.sqrt_sq (le_of_lt hε₂)] at hlt
  linarith

theorem benchmarkMu1_pos {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    0 < benchmarkMu1 ε₁ ε₂ := by
  rw [benchmarkMu1_def]
  exact div_pos (by linarith [Real.sqrt_nonneg (ε₂ ^ 2 + 4 * ε₁)]) (by linarith)

private theorem benchmarkMu0_char {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) :
    -ε₁ * (benchmarkMu0 ε₁ ε₂) ^ 2 - ε₂ * benchmarkMu0 ε₁ ε₂ + 1 = 0 := by
  rw [benchmarkMu0_def]
  set s := Real.sqrt (ε₂ ^ 2 + 4 * ε₁)
  have hsq : s ^ 2 = ε₂ ^ 2 + 4 * ε₁ := Real.sq_sqrt (by nlinarith)
  have hne : (2 * ε₁ : ℝ) ≠ 0 := by linarith
  field_simp [hne]
  linear_combination -hsq

private theorem benchmarkMu1_char {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) :
    -ε₁ * (benchmarkMu1 ε₁ ε₂) ^ 2 + ε₂ * benchmarkMu1 ε₁ ε₂ + 1 = 0 := by
  rw [benchmarkMu1_def]
  set s := Real.sqrt (ε₂ ^ 2 + 4 * ε₁)
  have hsq : s ^ 2 = ε₂ ^ 2 + 4 * ε₁ := Real.sq_sqrt (by nlinarith)
  have hne : (2 * ε₁ : ℝ) ≠ 0 := by linarith
  field_simp [hne]
  linear_combination -hsq

/-- The Section 5 closed-form formula solves `-ε₁ u'' + ε₂ u' + u = cos(π x)` with
`u(0) = u(1) = 0` for all `ε₁ > 0`, `ε₂ > 0`. -/
theorem benchmarkExactSol_isClassicalSolution {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    IsClassicalSolution ε₁ ε₂ (fun _ ↦ 1) (fun _ ↦ 1)
      (fun x ↦ Real.cos (Real.pi * x)) (benchmarkExactSol ε₁ ε₂) := by
  set m₀ := benchmarkMu0 ε₁ ε₂
  set m₁ := benchmarkMu1 ε₁ ε₂
  set a := benchmarkCoeffA ε₁ ε₂
  set b := benchmarkCoeffB ε₁ ε₂
  set A := benchmarkCoeffLayer0 ε₁ ε₂
  set B := benchmarkCoeffLayer1 ε₁ ε₂
  have hm₀ : 0 < m₀ := benchmarkMu0_pos hε₁ hε₂
  have hm₁ : 0 < m₁ := benchmarkMu1_pos hε₁ hε₂
  have hden_exp : 1 - Real.exp (-m₀ - m₁) ≠ 0 := by
    have hlt : Real.exp (-m₀ - m₁) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hcont : ContDiff ℝ 2 (benchmarkExactSol ε₁ ε₂) := by
    have heq : benchmarkExactSol ε₁ ε₂ = fun x ↦
        a * Real.cos (Real.pi * x) + b * Real.sin (Real.pi * x) +
          A * Real.exp (-m₀ * x) + B * Real.exp (-m₁ * (1 - x)) := by
      funext x; exact benchmarkExactSol_def ε₁ ε₂ x
    rw [heq]
    have h1 : ContDiff ℝ 2 (fun x : ℝ ↦ Real.cos (Real.pi * x)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have h2 : ContDiff ℝ 2 (fun x : ℝ ↦ Real.sin (Real.pi * x)) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    have h3 : ContDiff ℝ 2 (fun x : ℝ ↦ Real.exp (-m₀ * x)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have h4 : ContDiff ℝ 2 (fun x : ℝ ↦ Real.exp (-m₁ * (1 - x))) :=
      Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
    exact (((contDiff_const.mul h1).add (contDiff_const.mul h2)).add
      (contDiff_const.mul h3)).add (contDiff_const.mul h4)
  have hu0 : benchmarkExactSol ε₁ ε₂ 0 = 0 := by
    rw [benchmarkExactSol_def]
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, Real.exp_zero, sub_zero, mul_one, add_zero]
    change a + A + B * Real.exp (-m₁) = 0
    have hA : A = -a * ((1 + Real.exp (-m₁)) / (1 - Real.exp (-m₀ - m₁))) :=
      benchmarkCoeffLayer0_def ε₁ ε₂
    have hB : B = a * ((1 + Real.exp (-m₀)) / (1 - Real.exp (-m₀ - m₁))) :=
      benchmarkCoeffLayer1_def ε₁ ε₂
    rw [hA, hB]
    have hexp : Real.exp (-m₀) * Real.exp (-m₁) = Real.exp (-m₀ - m₁) := by
      rw [← Real.exp_add]; ring_nf
    field_simp [hden_exp]
    linear_combination a * hexp
  have hu1 : benchmarkExactSol ε₁ ε₂ 1 = 0 := by
    rw [benchmarkExactSol_def]
    simp only [mul_one, Real.cos_pi, Real.sin_pi, sub_self, mul_zero, Real.exp_zero, add_zero]
    change a * (-1) + A * Real.exp (-m₀) + B = 0
    have hA : A = -a * ((1 + Real.exp (-m₁)) / (1 - Real.exp (-m₀ - m₁))) :=
      benchmarkCoeffLayer0_def ε₁ ε₂
    have hB : B = a * ((1 + Real.exp (-m₀)) / (1 - Real.exp (-m₀ - m₁))) :=
      benchmarkCoeffLayer1_def ε₁ ε₂
    rw [hA, hB]
    have hexp : Real.exp (-m₁) * Real.exp (-m₀) = Real.exp (-m₀ - m₁) := by
      rw [← Real.exp_add]; ring_nf
    field_simp [hden_exp]
    linear_combination -a * hexp
  have hderiv_lin0 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -m₀ * t) (-m₀) x := fun x ↦ by
    have h := (hasDerivAt_id' x).const_mul (-m₀)
    simpa only [mul_one] using h
  have hderiv_lin1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -m₁ * (1 - t)) m₁ x := fun x ↦ by
    have hsub : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1) x :=
      (hasDerivAt_id' x).const_sub (1 : ℝ)
    have h := hsub.const_mul (-m₁)
    simpa only [mul_neg, mul_one, neg_neg] using h
  have hderiv1 : ∀ x : ℝ, HasDerivAt (benchmarkExactSol ε₁ ε₂)
      (-a * Real.pi * Real.sin (Real.pi * x) + b * Real.pi * Real.cos (Real.pi * x) -
        A * m₀ * Real.exp (-m₀ * x) + B * m₁ * Real.exp (-m₁ * (1 - x))) x := by
    intro x
    have heq : benchmarkExactSol ε₁ ε₂ = fun t ↦
        a * Real.cos (Real.pi * t) + b * Real.sin (Real.pi * t) +
          A * Real.exp (-m₀ * t) + B * Real.exp (-m₁ * (1 - t)) := by
      funext t; exact benchmarkExactSol_def ε₁ ε₂ t
    rw [heq]
    have d1 : HasDerivAt (fun t ↦ a * Real.cos (Real.pi * t))
        (a * (-Real.sin (Real.pi * x) * Real.pi)) x := by
      have h := (Real.hasDerivAt_cos (Real.pi * x)).comp x
        (by simpa using (hasDerivAt_id' x).const_mul Real.pi)
      exact h.const_mul a
    have d2 : HasDerivAt (fun t ↦ b * Real.sin (Real.pi * t))
        (b * (Real.cos (Real.pi * x) * Real.pi)) x := by
      have h := (Real.hasDerivAt_sin (Real.pi * x)).comp x
        (by simpa using (hasDerivAt_id' x).const_mul Real.pi)
      exact h.const_mul b
    have d3 : HasDerivAt (fun t ↦ A * Real.exp (-m₀ * t))
        (A * (Real.exp (-m₀ * x) * (-m₀))) x :=
      (hderiv_lin0 x).exp.const_mul A
    have d4 : HasDerivAt (fun t ↦ B * Real.exp (-m₁ * (1 - t)))
        (B * (Real.exp (-m₁ * (1 - x)) * m₁)) x :=
      (hderiv_lin1 x).exp.const_mul B
    convert ((d1.add d2).add d3).add d4 using 1
    ring
  have hderiv2 : ∀ x : ℝ, HasDerivAt (deriv (benchmarkExactSol ε₁ ε₂))
      (-a * Real.pi ^ 2 * Real.cos (Real.pi * x) - b * Real.pi ^ 2 * Real.sin (Real.pi * x) +
        A * m₀ ^ 2 * Real.exp (-m₀ * x) + B * m₁ ^ 2 * Real.exp (-m₁ * (1 - x))) x := by
    intro x
    have hfun : deriv (benchmarkExactSol ε₁ ε₂) = fun t ↦
        -a * Real.pi * Real.sin (Real.pi * t) + b * Real.pi * Real.cos (Real.pi * t) -
          A * m₀ * Real.exp (-m₀ * t) + B * m₁ * Real.exp (-m₁ * (1 - t)) := by
      funext t; exact (hderiv1 t).deriv
    rw [hfun]
    have d1 : HasDerivAt (fun t ↦ -a * Real.pi * Real.sin (Real.pi * t))
        ((-a * Real.pi) * (Real.cos (Real.pi * x) * Real.pi)) x := by
      have h := (Real.hasDerivAt_sin (Real.pi * x)).comp x
        (by simpa using (hasDerivAt_id' x).const_mul Real.pi)
      exact h.const_mul (-a * Real.pi)
    have d2 : HasDerivAt (fun t ↦ b * Real.pi * Real.cos (Real.pi * t))
        ((b * Real.pi) * (-Real.sin (Real.pi * x) * Real.pi)) x := by
      have h := (Real.hasDerivAt_cos (Real.pi * x)).comp x
        (by simpa using (hasDerivAt_id' x).const_mul Real.pi)
      exact h.const_mul (b * Real.pi)
    have d3 : HasDerivAt (fun t ↦ A * m₀ * Real.exp (-m₀ * t))
        ((A * m₀) * (Real.exp (-m₀ * x) * (-m₀))) x :=
      (hderiv_lin0 x).exp.const_mul (A * m₀)
    have d4 : HasDerivAt (fun t ↦ B * m₁ * Real.exp (-m₁ * (1 - t)))
        ((B * m₁) * (Real.exp (-m₁ * (1 - x)) * m₁)) x :=
      (hderiv_lin1 x).exp.const_mul (B * m₁)
    convert ((d1.add d2).sub d3).add d4 using 1
    ring
  rw [isClassicalSolution_iff]
  refine ⟨hcont.contDiffOn, hu0, hu1, fun x _ ↦ ?_⟩
  rw [(hderiv1 x).deriv, (hderiv2 x).deriv, benchmarkExactSol_def]
  have hden_ab : ε₂ ^ 2 * Real.pi ^ 2 + (ε₁ * Real.pi ^ 2 + 1) ^ 2 ≠ 0 := by positivity
  have hcos_coeff : (ε₁ * Real.pi ^ 2 + 1) * a + ε₂ * Real.pi * b = 1 := by
    change (ε₁ * Real.pi ^ 2 + 1) * benchmarkCoeffA ε₁ ε₂ +
      ε₂ * Real.pi * benchmarkCoeffB ε₁ ε₂ = 1
    rw [benchmarkCoeffA_def, benchmarkCoeffB_def]
    field_simp [hden_ab]
    ring
  have hsin_coeff : -ε₂ * Real.pi * a + (ε₁ * Real.pi ^ 2 + 1) * b = 0 := by
    change -ε₂ * Real.pi * benchmarkCoeffA ε₁ ε₂ +
      (ε₁ * Real.pi ^ 2 + 1) * benchmarkCoeffB ε₁ ε₂ = 0
    rw [benchmarkCoeffA_def, benchmarkCoeffB_def]
    field_simp [hden_ab]
    ring
  have hc0 : -ε₁ * m₀ ^ 2 - ε₂ * m₀ + 1 = 0 := benchmarkMu0_char hε₁
  have hc1 : -ε₁ * m₁ ^ 2 + ε₂ * m₁ + 1 = 0 := benchmarkMu1_char hε₁
  linear_combination
    Real.cos (Real.pi * x) * hcos_coeff + Real.sin (Real.pi * x) * hsin_coeff +
      A * Real.exp (-m₀ * x) * hc0 + B * Real.exp (-m₁ * (1 - x)) * hc1

/-- The Section 5 benchmark exact solution is nonzero for all `ε₁ > 0`, `ε₂ > 0`. -/
theorem benchmarkExactSol_ne_zero {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    benchmarkExactSol ε₁ ε₂ ≠ 0 := by
  intro hzero
  have hsol := (isClassicalSolution_iff ..).mp (benchmarkExactSol_isClassicalSolution hε₁ hε₂)
  have hode := hsol.2.2.2 (1 / 4) (by norm_num)
  have hd0 : deriv (benchmarkExactSol ε₁ ε₂) = fun _ ↦ 0 := by
    rw [hzero]
    funext x
    exact deriv_const x (0 : ℝ)
  have hd2 : deriv (deriv (benchmarkExactSol ε₁ ε₂)) (1 / 4) = 0 := by
    rw [hd0]
    exact deriv_const (1 / 4 : ℝ) (0 : ℝ)
  rw [hd2, hd0, hzero] at hode
  simp only [Pi.zero_apply, mul_zero, add_zero] at hode
  have hpos : 0 < Real.cos (Real.pi * (1 / 4 : ℝ)) := by
    have harg : Real.pi * (1 / 4 : ℝ) = Real.pi / 4 := by ring
    rw [harg, Real.cos_pi_div_four]
    positivity
  linarith

private theorem sigma_five_halves_half_le_quarter {μ : ℝ} (hμ : 1600 ≤ μ) :
    sigma (5 / 2) (1 / 2) μ ≤ 1 / 4 := by
  have hμ_pos : 0 < μ := by linarith
  have hsqrt_ge : (40 : ℝ) ≤ Real.sqrt μ := by
    have h1 : (40 : ℝ) ^ 2 ≤ μ := by linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 40)] at h2
  have hlog : Real.log μ ≤ 2 * Real.sqrt μ := by
    have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt (le_of_lt hμ_pos)
    have hlog1 : Real.log (Real.sqrt μ) ≤ Real.sqrt μ - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hμ_pos)
    have hlog2 : Real.log μ = 2 * Real.log (Real.sqrt μ) := by
      conv_lhs => rw [← hsq]
      rw [Real.log_pow]
      ring
    linarith
  rw [sigma_def]
  have h1 : (5 / 2 : ℝ) / ((1 / 2) * μ) * Real.log μ = 5 * Real.log μ / μ := by ring
  rw [h1]
  have h2 : 5 * Real.log μ / μ ≤ 5 * (2 * Real.sqrt μ) / μ :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hμ_pos)
  have h3 : 5 * (2 * Real.sqrt μ) / μ = 10 / Real.sqrt μ := by
    have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt (le_of_lt hμ_pos)
    have hne : Real.sqrt μ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hμ_pos)
    field_simp [hne]
    nlinarith
  have h4 : 10 / Real.sqrt μ ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- Joint intended-domain non-vacuity witness on the paper's Section 5 benchmark problem
`-ε₁ u'' + ε₂ u' + u = cos(π x)` at `ε₁ = 10⁻⁸`, `ε₂ = 10⁻⁴`, `p = 1/2`, `κ = 1/2`,
`τ = 5/2`, `N = 16`: every regularity, coercivity, characteristic, Bakhvalov-mesh, exact-solution,
and finite-element hypothesis holds simultaneously on a concrete non-degenerate solution. -/
theorem benchmark_joint_hypotheses_inhabited :
    let b : ℝ → ℝ := fun _ ↦ 1
    let c : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun x ↦ Real.cos (Real.pi * x)
    let ε₁ : ℝ := 1e-8
    let ε₂ : ℝ := 1e-4
    let p : ℝ := 1 / 2
    let κ : ℝ := 1 / 2
    let τ : ℝ := 5 / 2
    let N : ℕ := 16
    let μ₀ := mu0 ε₁ ε₂ b c
    let μ₁ := mu1 ε₁ ε₂ b c
    0 < ε₁ ∧ 0 < ε₂ ∧
      ContDiffOn ℝ 3 b (Icc (0 : ℝ) 1) ∧ ContDiffOn ℝ 3 c (Icc (0 : ℝ) 1) ∧
      ContDiffOn ℝ 3 f (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (1 : ℝ) ≤ b x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (1 : ℝ) ≤ c x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (1 : ℝ) ≤ c x - (1 / 2) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) x) ∧
      (3 : ℝ) * supNormOn (deriv b) * ε₂ ≤ κ * (1 - p) ∧
      p ∈ Ioo (0 : ℝ) 1 ∧ κ ∈ Ioo (0 : ℝ) 1 ∧ (5 / 2 : ℝ) ≤ τ ∧
      16 ≤ N ∧ 4 ∣ N ∧
      0 < μ₀ ∧ 0 < μ₁ ∧ μ₁⁻¹ ≤ μ₀⁻¹ ∧ μ₀⁻¹ ≤ (N : ℝ)⁻¹ ∧
      sigma τ p μ₀ ≤ 1 / 4 ∧ sigma τ p μ₁ ≤ 1 / 4 ∧
      ∃ (u_cl : ℝ → ℝ) (u uN : H10Unit) (hx : StrictMono (bakhvalovFin τ p μ₀ μ₁ N))
        (hx0 : bakhvalovFin τ p μ₀ μ₁ N 0 = 0)
        (hx1 : bakhvalovFin τ p μ₀ μ₁ N (Fin.last N) = 1),
        u_cl ≠ 0 ∧ IsClassicalSolution ε₁ ε₂ b c f u_cl ∧
        (∀ t : Icc (0 : ℝ) 1, contRep (u : H1Unit) t = u_cl t.1) ∧
        IsWeakSolution ε₁ ε₂ b c f u ∧
        IsFESolution ε₁ ε₂ b c f (feSpace hx hx0 hx1) uN := by
  intro b c f ε₁ ε₂ p κ τ N μ₀ μ₁
  have hε₁ : 0 < ε₁ := by norm_num [ε₁]
  have hε₂ : 0 < ε₂ := by norm_num [ε₂]
  have hb3 : ContDiffOn ℝ 3 b (Icc (0 : ℝ) 1) := contDiffOn_const
  have hc3 : ContDiffOn ℝ 3 c (Icc (0 : ℝ) 1) := contDiffOn_const
  have hf3 : ContDiffOn ℝ 3 f (Icc (0 : ℝ) 1) :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hcoer : ∀ x ∈ Icc (0 : ℝ) 1,
      (1 : ℝ) ≤ c x - (1 / 2) * ε₂ * derivWithin b (Icc (0 : ℝ) 1) x := by
    intro x _
    simp [b, c]
  have hb'_small : (3 : ℝ) * supNormOn (deriv b) * ε₂ ≤ κ * (1 - p) := by
    have hsup : supNormOn (deriv b) = 0 := by
      rw [supNormOn_def]
      have himg : (fun x ↦ |deriv b x|) '' Ioo (0 : ℝ) 1 = {0} := by
        ext y
        simp only [mem_image, mem_singleton_iff, b, deriv_const', abs_zero]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hy ↦ ⟨1 / 2, by norm_num, hy.symm⟩⟩
      rw [himg, csSup_singleton]
    rw [hsup]
    norm_num [κ, p]
  have hμ₀_eq : μ₀ = benchmarkMu0 ε₁ ε₂ := mu0_const_one
  have hμ₁_eq : μ₁ = benchmarkMu1 ε₁ ε₂ := mu1_const_one
  have hμ₀_ge : (1600 : ℝ) ≤ μ₀ := by
    rw [hμ₀_eq, benchmarkMu0_def]
    have hsq : (2.2e-4 : ℝ) ≤ Real.sqrt (ε₂ ^ 2 + 4 * ε₁) := by
      have h1 : (2.2e-4 : ℝ) ^ 2 ≤ ε₂ ^ 2 + 4 * ε₁ := by norm_num [ε₁, ε₂]
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2e-4)] at h2
    have hnum : (-ε₂ + Real.sqrt (ε₂ ^ 2 + 4 * ε₁)) / (2 * ε₁) ≥ (1.2e-4) / (2 * 1e-8) := by
      apply div_le_div_of_nonneg_right _ (by norm_num [ε₁])
      norm_num [ε₂] at hsq ⊢
      linarith
    linarith [show (1.2e-4 : ℝ) / (2 * 1e-8) = 6000 by norm_num]
  have hμ₀_pos : 0 < μ₀ := by linarith
  have hμ₀_le_μ₁ : μ₀ ≤ μ₁ := by
    rw [hμ₀_eq, hμ₁_eq, benchmarkMu0_def, benchmarkMu1_def]
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith
  have hμ₁_ge : (1600 : ℝ) ≤ μ₁ := le_trans hμ₀_ge hμ₀_le_μ₁
  have hμ₁_pos : 0 < μ₁ := by linarith
  have hμ_inv_le : μ₁⁻¹ ≤ μ₀⁻¹ := inv_anti₀ hμ₀_pos hμ₀_le_μ₁
  have hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹ := inv_anti₀ (by norm_num [N]) (by norm_num [N]; linarith)
  have hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹ := le_trans hμ_inv_le hinv₀
  have hσ₀ : sigma τ p μ₀ ≤ 1 / 4 := sigma_five_halves_half_le_quarter hμ₀_ge
  have hσ₁ : sigma τ p μ₁ ≤ 1 / 4 := sigma_five_halves_half_le_quarter hμ₁_ge
  have hx : StrictMono (bakhvalovFin τ p μ₀ μ₁ N) :=
    bakhvalovFin_strictMono (by norm_num [p]) (by norm_num [τ]) (by omega) (by decide)
      hμ₀_pos hμ₁_pos hinv₀ hinv₁ hσ₀ hσ₁
  have hx0 : bakhvalovFin τ p μ₀ μ₁ N 0 = 0 :=
    bakhvalovFin_zero τ p μ₀ μ₁ N
  have hx1 : bakhvalovFin τ p μ₀ μ₁ N (Fin.last N) = 1 :=
    bakhvalovFin_last τ p μ₀ μ₁ (by omega)
  have hcl : IsClassicalSolution ε₁ ε₂ b c f (benchmarkExactSol ε₁ ε₂) :=
    benchmarkExactSol_isClassicalSolution hε₁ hε₂
  obtain ⟨u, hu_rep, hu_weak⟩ :=
    classicalSolution_exists_weakSolution hb3.continuousOn hc3.continuousOn hcl
  let _ : CompleteSpace (feSpace hx hx0 hx1) := instCompleteSpace_feSpace hx hx0 hx1
  obtain ⟨uN, huN, -⟩ := existsUnique_feSolution hε₁ (hb3.of_le (by norm_num))
    hc3.continuousOn hf3.continuousOn (by norm_num : (0 : ℝ) < 1) hcoer (feSpace hx hx0 hx1)
  refine ⟨hε₁, hε₂, hb3, hc3, hf3, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, hcoer, hb'_small,
    by norm_num [p], by norm_num [κ], by norm_num [τ], by omega, by decide,
    hμ₀_pos, hμ₁_pos, hμ_inv_le, hinv₀, hσ₀, hσ₁,
    benchmarkExactSol ε₁ ε₂, u, uN, hx, hx0, hx1,
    benchmarkExactSol_ne_zero hε₁ hε₂, hcl, hu_rep, hu_weak, huN⟩

end Papers.arxiv_2011_05631
