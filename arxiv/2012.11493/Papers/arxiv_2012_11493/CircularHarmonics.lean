module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Snowball, Sheehan Olver, "Sparse
   spectral methods for partial differential equations on spherical caps", arXiv:2012.11493,
   https://arxiv.org/abs/2012.11493. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Orthonormal Circular Harmonic Polynomials on the Unit Circle

This module formalizes Definition 1 (`\label{def:Ydefinition}`) of Snowball & Olver
(`arXiv:2012.11493`), defining the circular harmonics $\{Y_{k, i}\}$ on the unit circle via
Chebyshev polynomials $T_k$ and $U_{k - 1}$, their homogeneous 2D harmonic polynomial lifts
$H_{k, i}(x, y)$ (satisfying Cauchy--Riemann and 2D Laplace equations), and their exact
orthonormality on $[0, 2\pi]$.

## Main declarations

* `Papers.«arxiv-2012.11493».Y0`: normalization constant $\sqrt{2} / 2$.
* `Papers.«arxiv-2012.11493».circHarmPoly` and `Papers.«arxiv-2012.11493».circHarmAngle`:
  polynomial and trigonometric forms of $Y_{k, i}$ (`\label{def:Ydefinition}`), connected by
  `eval_circHarmPoly_cos_sin`.
* `Papers.«arxiv-2012.11493».circHarmHomog`: degree-$k$ homogeneous harmonic polynomials
  $H_{k, i}(x, y)$ satisfying `eval_circHarmHomog_polar`,
  `eval_circHarmHomog_eq_pow_mul_circHarmPoly`, `isHomogeneous_circHarmHomog`,
  `pderiv_circHarmHomog_cauchyRiemann`, and `laplacian_circHarmHomog_eq_zero`.
* `Papers.«arxiv-2012.11493».innerY`, `Papers.«arxiv-2012.11493».integral_circHarmAngle_mul`, and
  `Papers.«arxiv-2012.11493».innerY_circHarmAngle`: orthonormality of $\{Y_{k, i}\}$.

## Source correspondence

`spherical-caps.tex` (`arXiv:2012.11493`):
* Definition `\label{def:Ydefinition}` (lines 100–112): `Y0`, `circHarmPoly`, `circHarmAngle`,
  `eval_circHarmPoly_cos_sin`, `innerY`, `integral_circHarmAngle_mul`, `innerY_circHarmAngle`.

-/

@[expose] public section

open Finset MeasureTheory MvPolynomial Polynomial Set
open scoped Polynomial Real

namespace Papers.arxiv_2012_11493

/-- Evaluation of `Polynomial.aeval a p` under `MvPolynomial.eval v`. -/
theorem eval_poly_aeval {σ : Type*} (v : σ → ℝ) (a : MvPolynomial σ ℝ) (p : ℝ[X]) :
    MvPolynomial.eval v (Polynomial.aeval a p) = p.eval (MvPolynomial.eval v a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
      map_pow, Polynomial.eval_monomial]

/-- Normalization constant $Y_0 = \sqrt{2} / 2$ ensuring orthonormality of $Y_{0, 0}$. -/
noncomputable def Y0 : ℝ :=
  Real.sqrt 2 / 2

theorem Y0_def : Y0 = Real.sqrt 2 / 2 := rfl

theorem Y0_pos : 0 < Y0 := by
  rw [Y0_def]
  positivity

theorem Y0_sq : Y0 ^ 2 = 1 / 2 := by
  rw [Y0_def, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Circular harmonic polynomials $Y_{k, i}(x, y) \in \mathbb{R}[x, y]$ defined in terms of
Chebyshev polynomials $T_k$ and $U_{k - 1}$ (`\label{def:Ydefinition}`). For $(k, i) = (0, 1)$
(not in the basis), `circHarmPoly 0 1 = 0`. -/
noncomputable def circHarmPoly (k : ℕ) (i : Fin 2) : MvPolynomial (Fin 2) ℝ :=
  match k, i with
  | 0, ⟨0, _⟩ => MvPolynomial.C Y0
  | 0, ⟨1, _⟩ => 0
  | m + 1, ⟨0, _⟩ => Polynomial.aeval (MvPolynomial.X (0 : Fin 2))
      (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ))
  | m + 1, ⟨1, _⟩ => MvPolynomial.X (1 : Fin 2) *
      Polynomial.aeval (MvPolynomial.X (0 : Fin 2))
        (Polynomial.Chebyshev.U ℝ (m : ℤ))

/-- Trigonometric form $Y_{k, i}(\theta)$ of the circular harmonics (`\label{def:Ydefinition}`). -/
noncomputable def circHarmAngle (k : ℕ) (i : Fin 2) (θ : ℝ) : ℝ :=
  match k, i with
  | 0, ⟨0, _⟩ => Y0
  | 0, ⟨1, _⟩ => 0
  | m + 1, ⟨0, _⟩ => Real.cos (((m + 1 : ℕ) : ℝ) * θ)
  | m + 1, ⟨1, _⟩ => Real.sin (((m + 1 : ℕ) : ℝ) * θ)

theorem circHarmAngle_zero_zero (θ : ℝ) : circHarmAngle 0 0 θ = Y0 := rfl

theorem circHarmAngle_zero_one (θ : ℝ) : circHarmAngle 0 1 θ = 0 := rfl

theorem circHarmAngle_succ_zero (m : ℕ) (θ : ℝ) :
    circHarmAngle (m + 1) 0 θ = Real.cos (((m + 1 : ℕ) : ℝ) * θ) := rfl

theorem circHarmAngle_succ_one (m : ℕ) (θ : ℝ) :
    circHarmAngle (m + 1) 1 θ = Real.sin (((m + 1 : ℕ) : ℝ) * θ) := rfl

/-- Evaluation of $Y_{k, i}(x, y)$ at $(\cos\theta, \sin\theta)$ yields $Y_{k, i}(\theta)$
(`\label{def:Ydefinition}`). -/
theorem eval_circHarmPoly_cos_sin (k : ℕ) (i : Fin 2) (θ : ℝ) :
    MvPolynomial.eval ![Real.cos θ, Real.sin θ] (circHarmPoly k i) = circHarmAngle k i θ := by
  cases k with
  | zero =>
    fin_cases i <;> simp [circHarmPoly, circHarmAngle]
  | succ m =>
    fin_cases i
    · change MvPolynomial.eval ![Real.cos θ, Real.sin θ]
          (Polynomial.aeval (MvPolynomial.X (0 : Fin 2))
            (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ))) =
        Real.cos (((m + 1 : ℕ) : ℝ) * θ)
      rw [eval_poly_aeval, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
    · change MvPolynomial.eval ![Real.cos θ, Real.sin θ]
          (MvPolynomial.X (1 : Fin 2) *
            Polynomial.aeval (MvPolynomial.X (0 : Fin 2))
              (Polynomial.Chebyshev.U ℝ (m : ℤ))) =
        Real.sin (((m + 1 : ℕ) : ℝ) * θ)
      rw [map_mul, MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
        eval_poly_aeval, MvPolynomial.eval_X, Matrix.cons_val_zero,
        mul_comm, Polynomial.Chebyshev.U_real_cos]
      push_cast
      rfl

/-- Homogeneous harmonic polynomial lift $H_{k, i}(x, y) \in \mathbb{R}[x, y]$ of degree $k$
satisfying $H_{k, i}(r\cos\theta, r\sin\theta) = r^k Y_{k, i}(\theta)$
($\mathrm{Re}/\mathrm{Im}((x + \mathrm{i} y)^k)$ for $k \ge 1$). -/
noncomputable def circHarmHomog : ℕ → Fin 2 → MvPolynomial (Fin 2) ℝ
  | 0, ⟨0, _⟩ => MvPolynomial.C Y0
  | 0, ⟨1, _⟩ => 0
  | 1, ⟨0, _⟩ => MvPolynomial.X 0
  | 1, ⟨1, _⟩ => MvPolynomial.X 1
  | m + 2, ⟨0, _⟩ =>
      MvPolynomial.X 0 * circHarmHomog (m + 1) 0 - MvPolynomial.X 1 * circHarmHomog (m + 1) 1
  | m + 2, ⟨1, _⟩ =>
      MvPolynomial.X 1 * circHarmHomog (m + 1) 0 + MvPolynomial.X 0 * circHarmHomog (m + 1) 1

theorem eval_circHarmHomog_polar (k : ℕ) (i : Fin 2) (r θ : ℝ) :
    MvPolynomial.eval ![r * Real.cos θ, r * Real.sin θ] (circHarmHomog k i) =
      r ^ k * circHarmAngle k i θ := by
  induction k generalizing i with
  | zero =>
    fin_cases i <;> simp [circHarmHomog, circHarmAngle]
  | succ m ih =>
    cases m with
    | zero =>
      fin_cases i <;> simp [circHarmHomog, circHarmAngle]
    | succ l =>
      fin_cases i
      · change MvPolynomial.eval ![r * Real.cos θ, r * Real.sin θ]
            (MvPolynomial.X 0 * circHarmHomog (l + 1) 0 -
              MvPolynomial.X 1 * circHarmHomog (l + 1) 1) =
          r ^ (l + 2) * Real.cos (((l + 2 : ℕ) : ℝ) * θ)
        simp only [map_sub, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, ih 0, ih 1, circHarmAngle_succ_zero, circHarmAngle_succ_one]
        have hcos : Real.cos (((l + 2 : ℕ) : ℝ) * θ) =
            Real.cos θ * Real.cos (((l + 1 : ℕ) : ℝ) * θ) -
              Real.sin θ * Real.sin (((l + 1 : ℕ) : ℝ) * θ) := by
          have harg : ((l + 2 : ℕ) : ℝ) * θ = θ + ((l + 1 : ℕ) : ℝ) * θ := by push_cast; ring
          rw [harg, Real.cos_add]
        rw [hcos]
        ring
      · change MvPolynomial.eval ![r * Real.cos θ, r * Real.sin θ]
            (MvPolynomial.X 1 * circHarmHomog (l + 1) 0 +
              MvPolynomial.X 0 * circHarmHomog (l + 1) 1) =
          r ^ (l + 2) * Real.sin (((l + 2 : ℕ) : ℝ) * θ)
        simp only [map_add, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, ih 0, ih 1, circHarmAngle_succ_zero, circHarmAngle_succ_one]
        have hsin : Real.sin (((l + 2 : ℕ) : ℝ) * θ) =
            Real.sin θ * Real.cos (((l + 1 : ℕ) : ℝ) * θ) +
              Real.cos θ * Real.sin (((l + 1 : ℕ) : ℝ) * θ) := by
          have harg : ((l + 2 : ℕ) : ℝ) * θ = θ + ((l + 1 : ℕ) : ℝ) * θ := by push_cast; ring
          rw [harg, Real.sin_add]
        rw [hsin]
        ring

/-- On $x^2 + y^2 = r^2$ ($r > 0$), $H_{k, i}(x, y) = r^k Y_{k, i}(x / r, y / r)$. -/
theorem eval_circHarmHomog_eq_pow_mul_circHarmPoly (k : ℕ) (i : Fin 2)
    {x y r : ℝ} (hr : 0 < r) (hxy : x ^ 2 + y ^ 2 = r ^ 2) :
    MvPolynomial.eval ![x, y] (circHarmHomog k i) =
      r ^ k * MvPolynomial.eval ![x / r, y / r] (circHarmPoly k i) := by
  let c : ℂ := ⟨x / r, y / r⟩
  have hnormc : ‖c‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hsum : c.re * c.re + c.im * c.im = 1 := by
      dsimp [c]; field_simp [hr.ne']; nlinarith
    rw [hsum, Real.sqrt_one]
  set θ := Complex.arg c
  have hcos : Real.cos θ = x / r := by
    rw [Complex.cos_arg (by intro h0; rw [h0, norm_zero] at hnormc; norm_num at hnormc),
      hnormc, div_one]
  have hsin : Real.sin θ = y / r := by
    rw [Complex.sin_arg, hnormc, div_one]
  have hx : r * Real.cos θ = x := by rw [hcos]; exact mul_div_cancel₀ _ hr.ne'
  have hy : r * Real.sin θ = y := by rw [hsin]; exact mul_div_cancel₀ _ hr.ne'
  conv_lhs => rw [← hx, ← hy]
  rw [eval_circHarmHomog_polar, ← eval_circHarmPoly_cos_sin, hcos, hsin]

theorem isHomogeneous_circHarmHomog (k : ℕ) (i : Fin 2) :
    (circHarmHomog k i).IsHomogeneous k := by
  induction k generalizing i with
  | zero =>
    fin_cases i
    · exact MvPolynomial.isHomogeneous_C _ Y0
    · exact MvPolynomial.isHomogeneous_zero _ _ 0
  | succ m ih =>
    cases m with
    | zero =>
      fin_cases i <;> exact MvPolynomial.isHomogeneous_X _ _
    | succ l =>
      fin_cases i
      · change (MvPolynomial.X 0 * circHarmHomog (l + 1) 0 -
            MvPolynomial.X 1 * circHarmHomog (l + 1) 1).IsHomogeneous (l + 2)
        have h1 : (MvPolynomial.X (0 : Fin 2) * circHarmHomog (l + 1) 0).IsHomogeneous
            (1 + (l + 1)) := (MvPolynomial.isHomogeneous_X ℝ 0).mul (ih 0)
        have h2 : (MvPolynomial.X (1 : Fin 2) * circHarmHomog (l + 1) 1).IsHomogeneous
            (1 + (l + 1)) := (MvPolynomial.isHomogeneous_X ℝ 1).mul (ih 1)
        rw [show 1 + (l + 1) = l + 2 by omega] at h1 h2
        exact h1.sub h2
      · change (MvPolynomial.X 1 * circHarmHomog (l + 1) 0 +
            MvPolynomial.X 0 * circHarmHomog (l + 1) 1).IsHomogeneous (l + 2)
        have h1 : (MvPolynomial.X (1 : Fin 2) * circHarmHomog (l + 1) 0).IsHomogeneous
            (1 + (l + 1)) := (MvPolynomial.isHomogeneous_X ℝ 1).mul (ih 0)
        have h2 : (MvPolynomial.X (0 : Fin 2) * circHarmHomog (l + 1) 1).IsHomogeneous
            (1 + (l + 1)) := (MvPolynomial.isHomogeneous_X ℝ 0).mul (ih 1)
        rw [show 1 + (l + 1) = l + 2 by omega] at h1 h2
        exact h1.add h2

theorem totalDegree_circHarmHomog_le (k : ℕ) (i : Fin 2) :
    (circHarmHomog k i).totalDegree ≤ k :=
  (isHomogeneous_circHarmHomog k i).totalDegree_le

/-- Cauchy--Riemann relations for `circHarmHomog k 0` and `circHarmHomog k 1`. -/
theorem pderiv_circHarmHomog_cauchyRiemann (k : ℕ) :
    MvPolynomial.pderiv 0 (circHarmHomog k 0) = MvPolynomial.pderiv 1 (circHarmHomog k 1) ∧
    MvPolynomial.pderiv 1 (circHarmHomog k 0) = -MvPolynomial.pderiv 0 (circHarmHomog k 1) := by
  induction k with
  | zero =>
    simp [circHarmHomog]
  | succ m ih =>
    cases m with
    | zero =>
      simp [circHarmHomog, MvPolynomial.pderiv_X]
    | succ l =>
      obtain ⟨hcr1, hcr2⟩ := ih
      have h00 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X (0 : Fin 2) :
          MvPolynomial (Fin 2) ℝ) = 1 := by simp [MvPolynomial.pderiv_X]
      have h01 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X (1 : Fin 2) :
          MvPolynomial (Fin 2) ℝ) = 0 := by simp [MvPolynomial.pderiv_X]
      have h10 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (0 : Fin 2) :
          MvPolynomial (Fin 2) ℝ) = 0 := by simp [MvPolynomial.pderiv_X]
      have h11 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (1 : Fin 2) :
          MvPolynomial (Fin 2) ℝ) = 1 := by simp [MvPolynomial.pderiv_X]
      constructor
      · change MvPolynomial.pderiv 0
            (MvPolynomial.X 0 * circHarmHomog (l + 1) 0 -
              MvPolynomial.X 1 * circHarmHomog (l + 1) 1) =
          MvPolynomial.pderiv 1
            (MvPolynomial.X 1 * circHarmHomog (l + 1) 0 +
              MvPolynomial.X 0 * circHarmHomog (l + 1) 1)
        simp only [map_sub, map_add, Derivation.leibniz, smul_eq_mul, h00, h01, h10, h11]
        rw [hcr1, hcr2]
        ring
      · change MvPolynomial.pderiv 1
            (MvPolynomial.X 0 * circHarmHomog (l + 1) 0 -
              MvPolynomial.X 1 * circHarmHomog (l + 1) 1) =
          -MvPolynomial.pderiv 0
            (MvPolynomial.X 1 * circHarmHomog (l + 1) 0 +
              MvPolynomial.X 0 * circHarmHomog (l + 1) 1)
        simp only [map_sub, map_add, Derivation.leibniz, smul_eq_mul, h00, h01, h10, h11]
        rw [hcr1, hcr2]
        ring

/-- Every `circHarmHomog k i` is 2D harmonic:
$\partial_{xx} H_{k, i} + \partial_{yy} H_{k, i} = 0$. -/
theorem laplacian_circHarmHomog_eq_zero (k : ℕ) (i : Fin 2) :
    MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (circHarmHomog k i)) +
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (circHarmHomog k i)) = 0 := by
  obtain ⟨hcr1, hcr2⟩ := pderiv_circHarmHomog_cauchyRiemann k
  fin_cases i
  · change MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (circHarmHomog k 0)) +
        MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (circHarmHomog k 0)) = 0
    rw [hcr1, hcr2, map_neg, MvPolynomial.pderiv_comm, add_neg_cancel]
  · change MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (circHarmHomog k 1)) +
        MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (circHarmHomog k 1)) = 0
    have hcr2' : MvPolynomial.pderiv 0 (circHarmHomog k 1) =
        -MvPolynomial.pderiv 1 (circHarmHomog k 0) := by
      rw [hcr2, neg_neg]
    rw [hcr2', ← hcr1, map_neg, MvPolynomial.pderiv_comm, neg_add_cancel]

/-- Inner product on the unit circle $\langle p, q \rangle_Y = \frac{1}{\pi}\int_0^{2\pi}
p(\theta) q(\theta)\,\mathrm{d}\theta$ (`\label{def:Ydefinition}`). -/
noncomputable def innerY (p q : ℝ → ℝ) : ℝ :=
  π⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), p θ * q θ

theorem innerY_def (p q : ℝ → ℝ) :
    innerY p q = π⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), p θ * q θ := rfl

/-- Integral of $\cos(m\theta)$ over $[0, 2\pi]$. -/
theorem integral_cos_nat_mul_two_pi (m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos ((m : ℝ) * θ) = if m = 0 then 2 * π else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun t ↦ Real.sin ((m : ℝ) * t) / (m : ℝ)) (Real.cos ((m : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t ↦ (m : ℝ) * t) ((m : ℝ) * 1) θ :=
        (hasDerivAt_id θ).const_mul (m : ℝ)
      have h2 : HasDerivAt (fun t ↦ Real.sin ((m : ℝ) * t))
          (Real.cos ((m : ℝ) * θ) * ((m : ℝ) * 1)) θ :=
        (Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ h1
      have h3 : HasDerivAt (fun t ↦ Real.sin ((m : ℝ) * t) / (m : ℝ))
          (Real.cos ((m : ℝ) * θ) * ((m : ℝ) * 1) / (m : ℝ)) θ :=
        h2.div_const (m : ℝ)
      have hval : Real.cos ((m : ℝ) * θ) * ((m : ℝ) * 1) / (m : ℝ) =
          Real.cos ((m : ℝ) * θ) := by field_simp [hmR]
      rwa [hval] at h3
    have hint : IntervalIntegrable (fun x : ℝ ↦ Real.cos ((m : ℝ) * x)) volume 0 (2 * π) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 (2 * π)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin : Real.sin ((m : ℝ) * (2 * π)) = 0 := by
      rw [show (m : ℝ) * (2 * π) = ((2 * m : ℕ) : ℝ) * π by push_cast; ring,
        Real.sin_nat_mul_pi]
    simp [hsin]

/-- Integral of $\sin(m\theta)$ over $[0, 2\pi]$. -/
theorem integral_sin_nat_mul_two_pi (m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.sin ((m : ℝ) * θ) = 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun t ↦ -(Real.cos ((m : ℝ) * t)) / (m : ℝ)) (Real.sin ((m : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t ↦ (m : ℝ) * t) ((m : ℝ) * 1) θ :=
        (hasDerivAt_id θ).const_mul (m : ℝ)
      have h2 : HasDerivAt (fun t ↦ Real.cos ((m : ℝ) * t))
          (-Real.sin ((m : ℝ) * θ) * ((m : ℝ) * 1)) θ :=
        (Real.hasDerivAt_cos ((m : ℝ) * θ)).comp θ h1
      have h3 : HasDerivAt (fun t ↦ -(Real.cos ((m : ℝ) * t)) / (m : ℝ))
          (-(-Real.sin ((m : ℝ) * θ) * ((m : ℝ) * 1)) / (m : ℝ)) θ :=
        h2.neg.div_const (m : ℝ)
      have hval : -(-Real.sin ((m : ℝ) * θ) * ((m : ℝ) * 1)) / (m : ℝ) =
          Real.sin ((m : ℝ) * θ) := by field_simp [hmR]
      rwa [hval] at h3
    have hint : IntervalIntegrable (fun x : ℝ ↦ Real.sin ((m : ℝ) * x)) volume 0 (2 * π) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 (2 * π)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hcos : Real.cos ((m : ℝ) * (2 * π)) = 1 := by
      rw [show (m : ℝ) * (2 * π) = 0 + (m : ℤ) * (2 * π) by simp,
        Real.cos_add_int_mul_two_pi, Real.cos_zero]
    simp [hcos]

/-- Integral of $\cos(z\theta)$ over $[0, 2\pi]$ for integer frequency $z \in \mathbb{Z}$. -/
theorem integral_cos_int_mul_two_pi (z : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos ((z : ℝ) * θ) = if z = 0 then 2 * π else 0 := by
  have hcos : (fun θ : ℝ ↦ Real.cos ((z : ℝ) * θ)) =
      fun θ : ℝ ↦ Real.cos ((z.natAbs : ℝ) * θ) := by
    ext θ
    rcases le_or_gt 0 z with hz | hz
    · have hzZ : z = (z.natAbs : ℤ) := (Int.natAbs_of_nonneg hz).symm
      have hzR : (z : ℝ) = (z.natAbs : ℝ) := by
        have h := congrArg (Int.cast (R := ℝ)) hzZ
        simpa using h
      rw [hzR]
    · rw [← Real.cos_neg]
      have hneg : (z.natAbs : ℤ) = -z := by
        rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg (by omega)
      have hnegR : (z.natAbs : ℝ) = -(z : ℝ) := by
        have h := congrArg (Int.cast (R := ℝ)) hneg
        simpa using h
      rw [hnegR]; ring_nf
  rw [hcos, integral_cos_nat_mul_two_pi]
  by_cases hz : z = 0
  · subst hz; simp
  · have hna : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
    simp [hz, hna]

/-- Integral of $\sin(z\theta)$ over $[0, 2\pi]$ for integer frequency $z \in \mathbb{Z}$. -/
theorem integral_sin_int_mul_two_pi (z : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.sin ((z : ℝ) * θ) = 0 := by
  rcases le_or_gt 0 z with hz | hz
  · have hzZ : z = (z.natAbs : ℤ) := (Int.natAbs_of_nonneg hz).symm
    have hnat : (z : ℝ) = (z.natAbs : ℝ) := by
      have h := congrArg (Int.cast (R := ℝ)) hzZ
      simpa using h
    simp_rw [hnat]
    exact integral_sin_nat_mul_two_pi z.natAbs
  · have hneg : (z.natAbs : ℤ) = -z := by
      rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg (by omega)
    have hnat : (z : ℝ) = -(z.natAbs : ℝ) := by
      have h := congrArg (Int.cast (R := ℝ)) hneg
      simp only [Int.cast_natCast, Int.cast_neg] at h
      linarith
    simp_rw [hnat, neg_mul, Real.sin_neg, intervalIntegral.integral_neg,
      integral_sin_nat_mul_two_pi, neg_zero]

/-- Raw integral orthogonality of circular harmonics on $[0, 2\pi]$ (`\label{def:Ydefinition}`). -/
theorem integral_circHarmAngle_mul {k j : ℕ} {i h : Fin 2}
    (hi : k = 0 → i = 0) (hh : j = 0 → h = 0) :
    ∫ θ in (0 : ℝ)..(2 * π), circHarmAngle k i θ * circHarmAngle j h θ =
      if k = j ∧ i = h then π else 0 := by
  cases k with
  | zero =>
    have hi0 : i = 0 := hi rfl
    subst hi0
    cases j with
    | zero =>
      have hh0 : h = 0 := hh rfl
      subst hh0
      simp only [circHarmAngle_zero_zero, and_self, ↓reduceIte, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
      have hsq : Y0 * Y0 = 1 / 2 := by rw [← sq, Y0_sq]
      rw [hsq]; ring
    | succ m =>
      have hne : ¬ (0 = m + 1 ∧ (0 : Fin 2) = h) := fun hc ↦ Nat.zero_ne_add_one m hc.1
      simp only [hne, ↓reduceIte, circHarmAngle_zero_zero, intervalIntegral.integral_const_mul]
      fin_cases h
      · change Y0 * ∫ θ in (0 : ℝ)..(2 * π), Real.cos (((m + 1 : ℕ) : ℝ) * θ) = 0
        rw [integral_cos_nat_mul_two_pi]
        simp
      · change Y0 * ∫ θ in (0 : ℝ)..(2 * π), Real.sin (((m + 1 : ℕ) : ℝ) * θ) = 0
        rw [integral_sin_nat_mul_two_pi, mul_zero]
  | succ l =>
    cases j with
    | zero =>
      have hh0 : h = 0 := hh rfl
      subst hh0
      have hne : ¬ (l + 1 = 0 ∧ i = 0) := fun hc ↦ Nat.succ_ne_zero l hc.1
      simp only [hne, ↓reduceIte, circHarmAngle_zero_zero, intervalIntegral.integral_mul_const]
      fin_cases i
      · change (∫ θ in (0 : ℝ)..(2 * π), Real.cos (((l + 1 : ℕ) : ℝ) * θ)) * Y0 = 0
        rw [integral_cos_nat_mul_two_pi]
        simp
      · change (∫ θ in (0 : ℝ)..(2 * π), Real.sin (((l + 1 : ℕ) : ℝ) * θ)) * Y0 = 0
        rw [integral_sin_nat_mul_two_pi, zero_mul]
    | succ m =>
      fin_cases i <;> fin_cases h
      · change ∫ θ in (0 : ℝ)..(2 * π),
            Real.cos (((l + 1 : ℕ) : ℝ) * θ) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) =
          if l + 1 = m + 1 ∧ (0 : Fin 2) = 0 then π else 0
        have hprod : (fun θ : ℝ ↦
            Real.cos (((l + 1 : ℕ) : ℝ) * θ) * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) =
            fun θ : ℝ ↦ (1 / 2 : ℝ) *
              (Real.cos ((((l + 1) + (m + 1) : ℕ) : ℝ) * θ) +
                Real.cos ((((l + 1 : ℤ) - (m + 1 : ℤ) : ℤ) : ℝ) * θ)) := by
          ext θ
          have := Real.two_mul_cos_mul_cos (((l + 1 : ℕ) : ℝ) * θ) (((m + 1 : ℕ) : ℝ) * θ)
          have h1 : ((l + 1 : ℕ) : ℝ) * θ + ((m + 1 : ℕ) : ℝ) * θ =
              (((l + 1) + (m + 1) : ℕ) : ℝ) * θ := by push_cast; ring
          have h2 : ((l + 1 : ℕ) : ℝ) * θ - ((m + 1 : ℕ) : ℝ) * θ =
              (((l + 1 : ℤ) - (m + 1 : ℤ) : ℤ) : ℝ) * θ := by push_cast; ring
          rw [h1, h2] at this
          linarith
        have hc1 : IntervalIntegrable
            (fun θ : ℝ ↦ Real.cos ((((l + 1) + (m + 1) : ℕ) : ℝ) * θ)) volume 0 (2 * π) :=
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
        have hc2 : IntervalIntegrable
            (fun θ : ℝ ↦ Real.cos ((((l + 1 : ℤ) - (m + 1 : ℤ) : ℤ) : ℝ) * θ)) volume 0 (2 * π) :=
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
        rw [hprod, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hc1 hc2,
          integral_cos_nat_mul_two_pi, integral_cos_int_mul_two_pi]
        by_cases hlm : l = m
        · subst hlm; simp
        · have hz : (l : ℤ) - (m : ℤ) ≠ 0 := by omega
          simp [hlm, hz]
      · change ∫ θ in (0 : ℝ)..(2 * π),
            Real.cos (((l + 1 : ℕ) : ℝ) * θ) * Real.sin (((m + 1 : ℕ) : ℝ) * θ) =
          if l + 1 = m + 1 ∧ (0 : Fin 2) = 1 then π else 0
        have hprod : (fun θ : ℝ ↦
            Real.cos (((l + 1 : ℕ) : ℝ) * θ) * Real.sin (((m + 1 : ℕ) : ℝ) * θ)) =
            fun θ : ℝ ↦ (1 / 2 : ℝ) *
              (Real.sin ((((l + 1) + (m + 1) : ℕ) : ℝ) * θ) -
                Real.sin ((((l + 1 : ℤ) - (m + 1 : ℤ) : ℤ) : ℝ) * θ)) := by
          ext θ
          have := Real.two_mul_sin_mul_cos (((m + 1 : ℕ) : ℝ) * θ) (((l + 1 : ℕ) : ℝ) * θ)
          have h1 : ((m + 1 : ℕ) : ℝ) * θ + ((l + 1 : ℕ) : ℝ) * θ =
              (((l + 1) + (m + 1) : ℕ) : ℝ) * θ := by push_cast; ring
          have h2 : ((m + 1 : ℕ) : ℝ) * θ - ((l + 1 : ℕ) : ℝ) * θ =
              -((((l + 1 : ℤ) - (m + 1 : ℤ) : ℤ) : ℝ) * θ) := by push_cast; ring
          rw [h1, h2, Real.sin_neg] at this
          linarith
        have hs1 : IntervalIntegrable
            (fun θ : ℝ ↦ Real.sin ((((l + 1) + (m + 1) : ℕ) : ℝ) * θ)) volume 0 (2 * π) :=
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
        have hs2 : IntervalIntegrable
            (fun θ : ℝ ↦ Real.sin ((((l + 1 : ℤ) - (m + 1 : ℤ) : ℤ) : ℝ) * θ)) volume 0 (2 * π) :=
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
        rw [hprod, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hs1 hs2,
          integral_sin_nat_mul_two_pi, integral_sin_int_mul_two_pi]
        simp
      · change ∫ θ in (0 : ℝ)..(2 * π),
            Real.sin (((l + 1 : ℕ) : ℝ) * θ) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) =
          if l + 1 = m + 1 ∧ (1 : Fin 2) = 0 then π else 0
        have hprod : (fun θ : ℝ ↦
            Real.sin (((l + 1 : ℕ) : ℝ) * θ) * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) =
            fun θ : ℝ ↦ (1 / 2 : ℝ) *
              (Real.sin ((((l + 1) + (m + 1) : ℕ) : ℝ) * θ) +
                Real.sin ((((l + 1 : ℤ) - (m + 1 : ℤ) : ℤ) : ℝ) * θ)) := by
          ext θ
          have := Real.two_mul_sin_mul_cos (((l + 1 : ℕ) : ℝ) * θ) (((m + 1 : ℕ) : ℝ) * θ)
          have h1 : ((l + 1 : ℕ) : ℝ) * θ + ((m + 1 : ℕ) : ℝ) * θ =
              (((l + 1) + (m + 1) : ℕ) : ℝ) * θ := by push_cast; ring
          have h2 : ((l + 1 : ℕ) : ℝ) * θ - ((m + 1 : ℕ) : ℝ) * θ =
              (((l + 1 : ℤ) - (m + 1 : ℤ) : ℤ) : ℝ) * θ := by push_cast; ring
          rw [h1, h2] at this
          linarith
        have hs1 : IntervalIntegrable
            (fun θ : ℝ ↦ Real.sin ((((l + 1) + (m + 1) : ℕ) : ℝ) * θ)) volume 0 (2 * π) :=
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
        have hs2 : IntervalIntegrable
            (fun θ : ℝ ↦ Real.sin ((((l + 1 : ℤ) - (m + 1 : ℤ) : ℤ) : ℝ) * θ)) volume 0 (2 * π) :=
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
        rw [hprod, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hs1 hs2,
          integral_sin_nat_mul_two_pi, integral_sin_int_mul_two_pi]
        simp
      · change ∫ θ in (0 : ℝ)..(2 * π),
            Real.sin (((l + 1 : ℕ) : ℝ) * θ) * Real.sin (((m + 1 : ℕ) : ℝ) * θ) =
          if l + 1 = m + 1 ∧ (1 : Fin 2) = 1 then π else 0
        have hprod : (fun θ : ℝ ↦
            Real.sin (((l + 1 : ℕ) : ℝ) * θ) * Real.sin (((m + 1 : ℕ) : ℝ) * θ)) =
            fun θ : ℝ ↦ (1 / 2 : ℝ) *
              (Real.cos ((((l + 1 : ℤ) - (m + 1 : ℤ) : ℤ) : ℝ) * θ) -
                Real.cos ((((l + 1) + (m + 1) : ℕ) : ℝ) * θ)) := by
          ext θ
          have := Real.two_mul_sin_mul_sin (((l + 1 : ℕ) : ℝ) * θ) (((m + 1 : ℕ) : ℝ) * θ)
          have h1 : ((l + 1 : ℕ) : ℝ) * θ + ((m + 1 : ℕ) : ℝ) * θ =
              (((l + 1) + (m + 1) : ℕ) : ℝ) * θ := by push_cast; ring
          have h2 : ((l + 1 : ℕ) : ℝ) * θ - ((m + 1 : ℕ) : ℝ) * θ =
              (((l + 1 : ℤ) - (m + 1 : ℤ) : ℤ) : ℝ) * θ := by push_cast; ring
          rw [h1, h2] at this
          linarith
        have hc1 : IntervalIntegrable
            (fun θ : ℝ ↦ Real.cos ((((l + 1 : ℤ) - (m + 1 : ℤ) : ℤ) : ℝ) * θ)) volume 0 (2 * π) :=
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
        have hc2 : IntervalIntegrable
            (fun θ : ℝ ↦ Real.cos ((((l + 1) + (m + 1) : ℕ) : ℝ) * θ)) volume 0 (2 * π) :=
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
        rw [hprod, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hc1 hc2,
          integral_cos_nat_mul_two_pi, integral_cos_int_mul_two_pi]
        by_cases hlm : l = m
        · subst hlm; simp
        · have hz : (l : ℤ) - (m : ℤ) ≠ 0 := by omega
          simp [hlm, hz]

/-- Orthonormality of $\{Y_{k, i}\}$ under $\langle \cdot, \cdot \rangle_Y$
(`\label{def:Ydefinition}`). -/
theorem innerY_circHarmAngle {k j : ℕ} {i h : Fin 2}
    (hi : k = 0 → i = 0) (hh : j = 0 → h = 0) :
    innerY (circHarmAngle k i) (circHarmAngle j h) = if k = j ∧ i = h then 1 else 0 := by
  rw [innerY_def, integral_circHarmAngle_mul hi hh]
  split_ifs
  · exact inv_mul_cancel₀ Real.pi_ne_zero
  · simp

/-- Orthonormality of the polynomial circular harmonics $Y_{k, i}(\cos\theta, \sin\theta)$ on the
unit circle under $\langle \cdot, \cdot \rangle_Y$. -/
theorem innerY_circHarmPoly {k j : ℕ} {i h : Fin 2}
    (hi : k = 0 → i = 0) (hh : j = 0 → h = 0) :
    innerY (fun θ ↦ MvPolynomial.eval ![Real.cos θ, Real.sin θ] (circHarmPoly k i))
        (fun θ ↦ MvPolynomial.eval ![Real.cos θ, Real.sin θ] (circHarmPoly j h)) =
      if k = j ∧ i = h then 1 else 0 := by
  simp_rw [eval_circHarmPoly_cos_sin]
  exact innerY_circHarmAngle hi hh

end Papers.arxiv_2012_11493
