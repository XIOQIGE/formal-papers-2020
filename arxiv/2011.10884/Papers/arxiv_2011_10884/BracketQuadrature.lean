/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Fasondini, Sheehan Olver, Yuan Xu,
   "Orthogonal Polynomials on Planar Cubic Curves", arXiv:2011.10884v1,
   https://arxiv.org/abs/2011.10884v1, DOI: https://doi.org/10.1007/s10208-021-09540-w. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10884.QuadratureInterpolation

/-!
# Alternative Inner Product `[·, ·]_{γ, w}` and Quadrature-Based Interpolation

Formalizes Sections 3.3 (Eq. (3.12)) and 3.4 (Proposition 3.5, Theorem 3.6) of
Fasondini, Olver, and Xu, *Orthogonal polynomials on planar cubic curves*
(`paper_OPs_cubic.tex`, lines 1346–1455).

## Main declarations

- **Alternative inner product `[·, ·]_{γ, w}`** (`eq:ipd3`):
  `bracketInner`, `bracketInner_def`, `bracketInner_comm`, `bracketInnerRing`,
  `bracketInnerRing_def`, `bracketInnerRing_comm`, `bracketInnerRing_zero_left`,
  `bracketInnerRing_zero_right`, `bracketInnerRing_neg_left`, `bracketInnerRing_neg_right`,
  `bracketInnerRing_smul_left`, `bracketInnerRing_smul_right`, `bracketInnerRing_add_left`,
  `bracketInnerRing_add_right`, `bracketInnerRing_sub_left`, `bracketInnerRing_sub_right`,
  `bracketInner_curveEval_eq_bracketInnerRing`, `bracketInnerRing_algebraMap_mul_y_eq_zero`,
  `bracketInnerRing_algebraMap_eq`, `bracketInnerRing_algebraMap_mul_y_eq`,
  `bracketInnerRing_self_pos`, `bracketInnerRing_ortho_even`, `bracketInnerRing_ortho_odd`,
  `bracketInnerRing_y_mul_eq`, `bracketInnerRing_y_sq_mul_eq`,
  `bracketInnerRing_y_not_selfAdjoint_witness`.
- **Discretized `[·, ·]_N` and interpolation via Gaussian quadrature** (`prop:discorth`,
  `thm:interpviaquadgauss`):
  `bracketDiscreteInner`, `bracketDiscreteInner_def`, `bracketDiscreteInner_comm`,
  `bracketDiscreteInner_even_odd_eq_zero`, `bracketDiscreteInner_even_eq`,
  `bracketDiscreteInner_odd_eq`, `bracketDiscreteInner_orth_system`,
  `curveInterpPoly_eq_sum_ortho`, `bracketDiscreteInner_div_even_eq`,
  `bracketDiscreteInner_div_odd_eq`, `quadrature_interpolation_laguerre_witness`.

## Source correspondence

- `paper_OPs_cubic.tex` §3.3 (Eq. (3.12), lines 1346–1376):
  `bracketInner`, `bracketInnerRing`, `bracketInnerRing_y_mul_eq`,
  `bracketInnerRing_y_sq_mul_eq`, `bracketInnerRing_y_not_selfAdjoint_witness`.
- `paper_OPs_cubic.tex` §3.4 (Proposition 3.5, Theorem 3.6, Eq. (3.14), Eqs. (3.15)–(3.16),
  lines 1377–1455):
  `bracketDiscreteInner`, `bracketDiscreteInner_even_odd_eq_zero`,
  `bracketDiscreteInner_even_eq`, `bracketDiscreteInner_odd_eq`,
  `bracketDiscreteInner_orth_system`, `curveInterpPoly_eq_sum_ortho`,
  `bracketDiscreteInner_div_even_eq`, `bracketDiscreteInner_div_odd_eq`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Polynomial

namespace Papers.arxiv_2011_10884

private lemma evenPart_smul_real_bq (φ : ℝ[X]) (c : ℝ) (f : CoordinateRing φ) :
    evenPart φ (c • f) = C c * evenPart φ f := by
  rw [← LinearMap.restrictScalars_apply ℝ, map_smul, LinearMap.restrictScalars_apply,
    Algebra.smul_def, Polynomial.algebraMap_eq]

private lemma oddPart_smul_real_bq (φ : ℝ[X]) (c : ℝ) (f : CoordinateRing φ) :
    oddPart φ (c • f) = C c * oddPart φ f := by
  rw [← LinearMap.restrictScalars_apply ℝ, map_smul, LinearMap.restrictScalars_apply,
    Algebra.smul_def, Polynomial.algebraMap_eq]

private lemma curveOddPart_curveEval_algebraMap_bq (φ : ℝ[X]) (r : ℝ[X]) (x : ℝ) :
    curveOddPart φ (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) r)) x = 0 := by
  rw [curveOddPart_apply, curveEval_algebraMap, curveEval_algebraMap, sub_self, zero_div]

private lemma algebraMap_C_mul_bq (φ : ℝ[X]) (c : ℝ) (r : ℝ[X]) :
    algebraMap ℝ[X] (CoordinateRing φ) (C c * r) =
      c • algebraMap ℝ[X] (CoordinateRing φ) r := by
  rw [map_mul, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply ℝ ℝ[X] (CoordinateRing φ), ← Algebra.smul_def]

private lemma laguerre_zero_mulWeight_eq_bq :
    let φ : ℝ[X] := X ^ 3
    let μ : Measure ℝ := weightMeasure (Set.Ioi 0) (fun x ↦ x ^ (0 : ℝ) * Real.exp (-x))
    mulWeightMeasure μ φ =
      weightMeasure (Set.Ioi (0 : ℝ)) (fun x ↦ x ^ (3 : ℝ) * Real.exp (-x)) := by
  intro φ μ
  have hm1 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ (0 : ℝ) * Real.exp (-x))) := by
    have hfn : (fun x : ℝ ↦ ENNReal.ofReal (x ^ (0 : ℝ) * Real.exp (-x))) =
        fun x ↦ ENNReal.ofReal (Real.exp (-x)) := by ext x; simp [Real.rpow_zero]
    rw [hfn]; exact (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
  have hm2 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (φ.eval x)) := by
    simp_rw [φ, eval_pow, eval_X]
    exact (measurable_id.pow_const 3).ennreal_ofReal
  rw [mulWeightMeasure_def]; dsimp only [μ]
  rw [weightMeasure_def, weightMeasure_def, ← withDensity_mul (volume.restrict (Set.Ioi 0)) hm1 hm2]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by simp [Real.rpow_zero, (Real.exp_pos _).le])]
  congr 1
  rw [Real.rpow_zero, one_mul, show (x : ℝ) ^ (3 : ℝ) = x ^ (3 : ℕ) from Real.rpow_natCast x 3]
  simp only [φ, eval_pow, eval_X]; ring

/-! ### Section 1: The Alternative Inner Product `[·, ·]_{γ, w}` (`eq:ipd3`) -/

section BracketInnerProduct

/-- Functional alternative inner product `[f, g]_{γ, w} = ∫ (f_e g_e + f_o g_o) dμ` (`eq:ipd3`). -/
def bracketInner (φ : ℝ[X]) (μ : Measure ℝ) (f g : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x, (curveEvenPart φ f x * curveEvenPart φ g x + curveOddPart φ f x * curveOddPart φ g x) ∂μ

/-- Definitional unfolding of `bracketInner`. -/
theorem bracketInner_def (φ : ℝ[X]) (μ : Measure ℝ) (f g : ℝ × ℝ → ℝ) :
    bracketInner φ μ f g = ∫ x, (curveEvenPart φ f x * curveEvenPart φ g x +
      curveOddPart φ f x * curveOddPart φ g x) ∂μ := rfl

/-- Symmetry of `bracketInner`. -/
theorem bracketInner_comm (φ : ℝ[X]) (μ : Measure ℝ) (f g : ℝ × ℝ → ℝ) :
    bracketInner φ μ f g = bracketInner φ μ g f := by
  simp only [bracketInner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- Algebraic alternative inner product `[f, g]_{γ, w}` on `CoordinateRing φ`:
`∫ ((evenPart φ f)(x) (evenPart φ g)(x) + (oddPart φ f)(x) (oddPart φ g)(x)) dμ`. -/
def bracketInnerRing (φ : ℝ[X]) (μ : Measure ℝ) (f g : CoordinateRing φ) : ℝ :=
  ∫ x, ((evenPart φ f).eval x * (evenPart φ g).eval x +
    (oddPart φ f).eval x * (oddPart φ g).eval x) ∂μ

/-- Definitional unfolding of `bracketInnerRing`. -/
theorem bracketInnerRing_def (φ : ℝ[X]) (μ : Measure ℝ) (f g : CoordinateRing φ) :
    bracketInnerRing φ μ f g = ∫ x, ((evenPart φ f).eval x * (evenPart φ g).eval x +
      (oddPart φ f).eval x * (oddPart φ g).eval x) ∂μ := rfl

/-- Agreement between `bracketInner` on `curveEval` and `bracketInnerRing` when
`μ (posDomain φ)ᶜ = 0`. -/
theorem bracketInner_curveEval_eq_bracketInnerRing {φ : ℝ[X]} {μ : Measure ℝ}
    (hsupp : μ (posDomain φ)ᶜ = 0) (f g : CoordinateRing φ) :
    bracketInner φ μ (curveEval φ f) (curveEval φ g) = bracketInnerRing φ μ f g := by
  rw [bracketInner_def, bracketInnerRing_def]
  refine integral_congr_ae ((ae_iff.mpr hsupp).mono fun x hx ↦ ?_)
  dsimp only; have hpos : 0 < φ.eval x := mem_posDomain_iff.mp hx
  rw [curveEvenPart_curveEval, curveEvenPart_curveEval,
    curveOddPart_curveEval_of_pos f hpos, curveOddPart_curveEval_of_pos g hpos]

/-- Symmetry of `bracketInnerRing`. -/
theorem bracketInnerRing_comm (φ : ℝ[X]) (μ : Measure ℝ) (f g : CoordinateRing φ) :
    bracketInnerRing φ μ f g = bracketInnerRing φ μ g f := by
  simp only [bracketInnerRing_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- Left zero annihilation of `bracketInnerRing`. -/
@[simp] theorem bracketInnerRing_zero_left (φ : ℝ[X]) (μ : Measure ℝ) (g : CoordinateRing φ) :
    bracketInnerRing φ μ 0 g = 0 := by simp [bracketInnerRing_def]

/-- Right zero annihilation of `bracketInnerRing`. -/
@[simp] theorem bracketInnerRing_zero_right (φ : ℝ[X]) (μ : Measure ℝ) (f : CoordinateRing φ) :
    bracketInnerRing φ μ f 0 = 0 := by rw [bracketInnerRing_comm, bracketInnerRing_zero_left]

/-- Left negation of `bracketInnerRing`. -/
@[simp] theorem bracketInnerRing_neg_left (φ : ℝ[X]) (μ : Measure ℝ) (f g : CoordinateRing φ) :
    bracketInnerRing φ μ (-f) g = -bracketInnerRing φ μ f g := by
  rw [bracketInnerRing_def, bracketInnerRing_def, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp; ring)

/-- Right negation of `bracketInnerRing`. -/
@[simp] theorem bracketInnerRing_neg_right (φ : ℝ[X]) (μ : Measure ℝ) (f g : CoordinateRing φ) :
    bracketInnerRing φ μ f (-g) = -bracketInnerRing φ μ f g := by
  rw [bracketInnerRing_comm, bracketInnerRing_neg_left, bracketInnerRing_comm]

/-- Left scalar homogeneity of `bracketInnerRing`. -/
@[simp] theorem bracketInnerRing_smul_left (φ : ℝ[X]) (μ : Measure ℝ) (c : ℝ)
    (f g : CoordinateRing φ) : bracketInnerRing φ μ (c • f) g = c * bracketInnerRing φ μ f g := by
  rw [bracketInnerRing_def, bracketInnerRing_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [evenPart_smul_real_bq, oddPart_smul_real_bq]; simp [eval_mul, eval_C]; ring

/-- Right scalar homogeneity of `bracketInnerRing`. -/
@[simp] theorem bracketInnerRing_smul_right (φ : ℝ[X]) (μ : Measure ℝ) (c : ℝ)
    (f g : CoordinateRing φ) : bracketInnerRing φ μ f (c • g) = c * bracketInnerRing φ μ f g := by
  rw [bracketInnerRing_comm, bracketInnerRing_smul_left, bracketInnerRing_comm]

private lemma integrable_bracket_integrand {φ : ℝ[X]} {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (f g : CoordinateRing φ) :
    Integrable (fun x ↦ (evenPart φ f).eval x * (evenPart φ g).eval x +
      (oddPart φ f).eval x * (oddPart φ g).eval x) μ :=
  (integrable_mul_eval_of_hasFiniteMoments hμ (evenPart φ f) (evenPart φ g)).add
    (integrable_mul_eval_of_hasFiniteMoments hμ (oddPart φ f) (oddPart φ g))

/-- Left additivity of `bracketInnerRing`. -/
theorem bracketInnerRing_add_left {φ : ℝ[X]} {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (f₁ f₂ g : CoordinateRing φ) :
    bracketInnerRing φ μ (f₁ + f₂) g = bracketInnerRing φ μ f₁ g + bracketInnerRing φ μ f₂ g := by
  rw [bracketInnerRing_def, bracketInnerRing_def, bracketInnerRing_def,
    ← integral_add (integrable_bracket_integrand hμ f₁ g) (integrable_bracket_integrand hμ f₂ g)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp; ring)

/-- Right additivity of `bracketInnerRing`. -/
theorem bracketInnerRing_add_right {φ : ℝ[X]} {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (f g₁ g₂ : CoordinateRing φ) :
    bracketInnerRing φ μ f (g₁ + g₂) = bracketInnerRing φ μ f g₁ + bracketInnerRing φ μ f g₂ := by
  rw [bracketInnerRing_comm, bracketInnerRing_add_left hμ, bracketInnerRing_comm _ _ f g₁,
    bracketInnerRing_comm _ _ f g₂]

/-- Left subtraction linearity of `bracketInnerRing`. -/
theorem bracketInnerRing_sub_left {φ : ℝ[X]} {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (f₁ f₂ g : CoordinateRing φ) :
    bracketInnerRing φ μ (f₁ - f₂) g = bracketInnerRing φ μ f₁ g - bracketInnerRing φ μ f₂ g := by
  rw [sub_eq_add_neg, bracketInnerRing_add_left hμ, bracketInnerRing_neg_left, sub_eq_add_neg]

/-- Right subtraction linearity of `bracketInnerRing`. -/
theorem bracketInnerRing_sub_right {φ : ℝ[X]} {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (f g₁ g₂ : CoordinateRing φ) :
    bracketInnerRing φ μ f (g₁ - g₂) = bracketInnerRing φ μ f g₁ - bracketInnerRing φ μ f g₂ := by
  rw [sub_eq_add_neg, bracketInnerRing_add_right hμ, bracketInnerRing_neg_right, sub_eq_add_neg]

/-- Parity orthogonality for `[·, ·]_{γ, w}`: `[r(x), y s(x)]_{γ, w} = 0`. -/
theorem bracketInnerRing_algebraMap_mul_y_eq_zero (φ : ℝ[X]) (μ : Measure ℝ) (r s : ℝ[X]) :
    bracketInnerRing φ μ (algebraMap ℝ[X] (CoordinateRing φ) r)
      (algebraMap ℝ[X] (CoordinateRing φ) s * y φ) = 0 := by
  rw [bracketInnerRing_def, evenPart_algebraMap, oddPart_algebraMap,
    evenPart_algebraMap_mul_y, oddPart_algebraMap_mul_y]; simp

/-- Even-even formula for `[·, ·]_{γ, w}`: `[r(x), s(x)]_{γ, w} = ∫ r(x) s(x) dμ`. -/
theorem bracketInnerRing_algebraMap_eq (φ : ℝ[X]) (μ : Measure ℝ) (r s : ℝ[X]) :
    bracketInnerRing φ μ (algebraMap ℝ[X] (CoordinateRing φ) r)
      (algebraMap ℝ[X] (CoordinateRing φ) s) = ∫ x, r.eval x * s.eval x ∂μ := by
  rw [bracketInnerRing_def, evenPart_algebraMap, evenPart_algebraMap,
    oddPart_algebraMap, oddPart_algebraMap]; simp

/-- Odd-odd formula for `[·, ·]_{γ, w}`: `[y r(x), y s(x)]_{γ, w} = ∫ r(x) s(x) dμ`. -/
theorem bracketInnerRing_algebraMap_mul_y_eq (φ : ℝ[X]) (μ : Measure ℝ) (r s : ℝ[X]) :
    bracketInnerRing φ μ (algebraMap ℝ[X] (CoordinateRing φ) r * y φ)
      (algebraMap ℝ[X] (CoordinateRing φ) s * y φ) = ∫ x, r.eval x * s.eval x ∂μ := by
  rw [bracketInnerRing_def, evenPart_algebraMap_mul_y, evenPart_algebraMap_mul_y,
    oddPart_algebraMap_mul_y, oddPart_algebraMap_mul_y]; simp

/-- Positive-definiteness of `bracketInnerRing φ μ` on nonzero elements of `CoordinateRing φ`. -/
theorem bracketInnerRing_self_pos {φ : ℝ[X]} {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (hpos : ∀ q : ℝ[X], q ≠ 0 → 0 < ∫ x, q.eval x ^ 2 ∂μ) {f : CoordinateRing φ} (hf : f ≠ 0) :
    0 < bracketInnerRing φ μ f f := by
  rw [bracketInnerRing_def, integral_add
      (integrable_mul_eval_of_hasFiniteMoments hμ (evenPart φ f) (evenPart φ f))
      (integrable_mul_eval_of_hasFiniteMoments hμ (oddPart φ f) (oddPart φ f)),
    show (fun x ↦ (evenPart φ f).eval x * (evenPart φ f).eval x) =
      fun x ↦ (evenPart φ f).eval x ^ 2 by ext x; ring,
    show (fun x ↦ (oddPart φ f).eval x * (oddPart φ f).eval x) =
      fun x ↦ (oddPart φ f).eval x ^ 2 by ext x; ring]
  have h1 : 0 ≤ ∫ x, (evenPart φ f).eval x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ x, (oddPart φ f).eval x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases he : evenPart φ f = 0
  · by_cases ho : oddPart φ f = 0
    · exact absurd (by rw [← evenPart_add_oddPart_mul_y φ f, he, ho, map_zero, zero_mul, add_zero])
        hf
    · linarith [hpos _ ho]
  · linarith [hpos _ he]

/-- Continuous orthogonality of `{p_k}` under `[·, ·]_{γ, w}`: `[p_m, p_n] = δ_{m, n} h_n`. -/
theorem bracketInnerRing_ortho_even (φ : ℝ[X]) {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (m n : ℕ) :
    bracketInnerRing φ μ (algebraMap ℝ[X] (CoordinateRing φ) (p m))
      (algebraMap ℝ[X] (CoordinateRing φ) (p n)) = if m = n then h n else 0 := by
  rw [bracketInnerRing_algebraMap_eq, hO.integral_mul_eq m n]

/-- Continuous orthogonality of `{y p_k}` under `[·, ·]_{γ, w}`: `[y p_m, y p_n] = δ_{m, n} h_n`. -/
theorem bracketInnerRing_ortho_odd (φ : ℝ[X]) {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (m n : ℕ) :
    bracketInnerRing φ μ (algebraMap ℝ[X] (CoordinateRing φ) (p m) * y φ)
      (algebraMap ℝ[X] (CoordinateRing φ) (p n) * y φ) = if m = n then h n else 0 := by
  rw [bracketInnerRing_algebraMap_mul_y_eq, hO.integral_mul_eq m n]

/-- Non-self-adjointness formula 1 (`line 1364`): `[y * f(x), y * g(x)]_{γ, w} = ∫ f(x) g(x) dμ`. -/
theorem bracketInnerRing_y_mul_eq (φ : ℝ[X]) (μ : Measure ℝ) (f g : ℝ[X]) :
    bracketInnerRing φ μ (y φ * algebraMap ℝ[X] (CoordinateRing φ) f)
      (y φ * algebraMap ℝ[X] (CoordinateRing φ) g) = ∫ x, f.eval x * g.eval x ∂μ := by
  rw [mul_comm (y φ), mul_comm (y φ), bracketInnerRing_algebraMap_mul_y_eq]

/-- Non-self-adjointness formula 2 (`line 1364`): `[y^2 f(x), g(x)]_{γ, w} = ∫ (φ f)(x) g(x) dμ`. -/
theorem bracketInnerRing_y_sq_mul_eq (φ : ℝ[X]) (μ : Measure ℝ) (f g : ℝ[X]) :
    bracketInnerRing φ μ (y φ ^ 2 * algebraMap ℝ[X] (CoordinateRing φ) f)
      (algebraMap ℝ[X] (CoordinateRing φ) g) = ∫ x, (φ * f).eval x * g.eval x ∂μ := by
  rw [y_sq, ← map_mul, bracketInnerRing_algebraMap_eq]

/-- **Concrete witness for non-self-adjointness of `y` under `[·, ·]_{γ, w}` (`lines 1361–1364`)**:
On `φ = X^3` with Laguerre weight `e^{-x}` on `(0, ∞)`,
`[y · 1, y · 1]_{γ, w} = 1 ≠ 6 = [y^2 · 1, 1]_{γ, w}`. -/
theorem bracketInnerRing_y_not_selfAdjoint_witness :
    let φ : ℝ[X] := X ^ 3
    let μ : Measure ℝ := weightMeasure (Set.Ioi 0) (fun x ↦ x ^ (0 : ℝ) * Real.exp (-x))
    bracketInnerRing φ μ (y φ * 1) (y φ * 1) = 1 ∧
      bracketInnerRing φ μ (y φ ^ 2 * 1) 1 = 6 ∧
      bracketInnerRing φ μ (y φ * 1) (y φ * 1) ≠ bracketInnerRing φ μ (y φ ^ 2 * 1) 1 := by
  intro φ μ
  have hOp := isOrthogonalPolyMeasure_laguerre (α := 0) (by norm_num)
  have hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) (genLaguerre ℝ 3)
      (fun n ↦ Real.Gamma ((3 : ℝ) + n + 1) / (Nat.factorial n : ℝ)) := by
    rw [laguerre_zero_mulWeight_eq_bq]
    exact isOrthogonalPolyMeasure_laguerre (α := 3) (by norm_num)
  have hsupp : μ (nonnegDomain φ)ᶜ = 0 := weightMeasure_compl_eq_zero measurableSet_Ioi
    (fun x (hx : 0 < x) ↦ by rw [mem_nonnegDomain_iff]; simp [φ, eval_pow, eval_X, hx.le]) _
  have hφ0 : ∀ᵐ x ∂μ, 0 ≤ φ.eval x :=
    (ae_iff.mpr hsupp).mono fun _ hx ↦ mem_nonnegDomain_iff.mp hx
  have h1 : bracketInnerRing φ μ (y φ * 1) (y φ * 1) = 1 := by
    rw [show (1 : CoordinateRing φ) = algebraMap ℝ[X] (CoordinateRing φ) 1 from rfl,
      bracketInnerRing_y_mul_eq]
    have h00 := hOp.integral_mul_eq 0 0
    rw [show genLaguerre ℝ 0 0 = 1 by simp] at h00; rw [h00]; simp [Real.Gamma_one]
  have h2 : bracketInnerRing φ μ (y φ ^ 2 * 1) 1 = 6 := by
    rw [show (1 : CoordinateRing φ) = algebraMap ℝ[X] (CoordinateRing φ) 1 from rfl,
      bracketInnerRing_y_sq_mul_eq]
    have h00 := hOq.integral_mul_eq 0 0
    rw [show genLaguerre ℝ 3 0 = 1 by simp, integral_mulWeightMeasure hφ0] at h00
    rw [show (fun x ↦ (φ * 1).eval x * (1 : ℝ[X]).eval x) =
        fun x ↦ φ.eval x * ((1 : ℝ[X]).eval x * (1 : ℝ[X]).eval x) by ext x; simp, h00]
    simp only [↓reduceIte, Nat.cast_zero, add_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [show (3 : ℝ) + 1 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

end BracketInnerProduct

/-! ### Section 2: Discretized `[·, ·]_N` and Interpolation via Quadrature (Section 3.4) -/

section BracketDiscreteInnerAndInterpolation

/-- Discretized alternative inner product `[f, g]_N` (`lines 1379–1382`). -/
def bracketDiscreteInner (φ : ℝ[X]) (μ : Measure ℝ) (p : ℕ → ℝ[X]) (N : ℕ)
    (f g : ℝ × ℝ → ℝ) : ℝ :=
  ∑ k : Fin N, gaussQuadWeight μ p N k *
    (curveEvenPart φ f (orthoZero p N k) * curveEvenPart φ g (orthoZero p N k) +
      curveOddPart φ f (orthoZero p N k) * curveOddPart φ g (orthoZero p N k))

/-- Definitional unfolding of `bracketDiscreteInner`. -/
theorem bracketDiscreteInner_def (φ : ℝ[X]) (μ : Measure ℝ) (p : ℕ → ℝ[X]) (N : ℕ)
    (f g : ℝ × ℝ → ℝ) :
    bracketDiscreteInner φ μ p N f g =
      ∑ k : Fin N, gaussQuadWeight μ p N k *
        (curveEvenPart φ f (orthoZero p N k) * curveEvenPart φ g (orthoZero p N k) +
          curveOddPart φ f (orthoZero p N k) * curveOddPart φ g (orthoZero p N k)) := rfl

/-- Symmetry of `bracketDiscreteInner`. -/
theorem bracketDiscreteInner_comm (φ : ℝ[X]) (μ : Measure ℝ) (p : ℕ → ℝ[X]) (N : ℕ)
    (f g : ℝ × ℝ → ℝ) :
    bracketDiscreteInner φ μ p N f g = bracketDiscreteInner φ μ p N g f := by
  simp only [bracketDiscreteInner_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Proposition `prop:discorth` (parity orthogonality)**: `[r(x), y s(x)]_N = 0`. -/
theorem bracketDiscreteInner_even_odd_eq_zero (φ : ℝ[X]) (μ : Measure ℝ) (p : ℕ → ℝ[X]) (N : ℕ)
    (r s : ℝ[X]) :
    bracketDiscreteInner φ μ p N
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) r))
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) s * y φ)) = 0 := by
  simp only [bracketDiscreteInner_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [curveEvenPart_curveEval, curveEvenPart_curveEval, evenPart_algebraMap_mul_y, eval_zero,
    curveOddPart_curveEval_algebraMap_bq]
  ring

/-- **Proposition `prop:discorth` (even-even discrete orthogonality)**: for `k, j < N`,
`[p_k(w), p_j(w)]_N = δ_{k, j} h_j`. -/
theorem bracketDiscreteInner_even_eq (φ : ℝ[X]) {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) {N k j : ℕ} (hk : k < N) (hj : j < N) :
    bracketDiscreteInner φ μ p N
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p k)))
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p j))) =
      if k = j then h j else 0 := by
  rw [bracketDiscreteInner_def, ← sum_gaussQuadWeight_mul_eval_mul_eval hO hk hj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [curveEvenPart_curveEval, curveEvenPart_curveEval, evenPart_algebraMap, evenPart_algebraMap,
    curveOddPart_curveEval_algebraMap_bq, curveOddPart_curveEval_algebraMap_bq, mul_zero,
    add_zero, mul_assoc]

/-- **Proposition `prop:discorth` (odd-odd discrete orthogonality)**: for `k, j < N` and
`0 < φ(x_{i,N})` at all nodes, `[y p_k(w), y p_j(w)]_N = δ_{k, j} h_j`. -/
theorem bracketDiscreteInner_odd_eq {φ : ℝ[X]} {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) {N k j : ℕ}
    (hφ_pos : ∀ i : Fin N, 0 < φ.eval (orthoZero p N i)) (hk : k < N) (hj : j < N) :
    bracketDiscreteInner φ μ p N
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p k) * y φ))
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p j) * y φ)) =
      if k = j then h j else 0 := by
  rw [bracketDiscreteInner_def, ← sum_gaussQuadWeight_mul_eval_mul_eval hO hk hj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [curveEvenPart_curveEval, curveEvenPart_curveEval, evenPart_algebraMap_mul_y,
    evenPart_algebraMap_mul_y, eval_zero, zero_mul, zero_add,
    curveOddPart_curveEval_of_pos _ (hφ_pos i), curveOddPart_curveEval_of_pos _ (hφ_pos i),
    oddPart_algebraMap_mul_y, oddPart_algebraMap_mul_y, mul_assoc]

/-- **Proposition `prop:discorth` (complete `2N`-function orthogonal system)**:
indexed by `Fin N ⊕ Fin N` (left `p_k`, right `y p_k`), all `2N` functions are pairwise
orthogonal with strictly positive squared norms `h_k > 0` under `[·, ·]_N`. -/
theorem bracketDiscreteInner_orth_system {φ : ℝ[X]} {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ)
    (hφ_pos : ∀ i : Fin N, 0 < φ.eval (orthoZero p N i)) :
    let ψ : Fin N ⊕ Fin N → ℝ × ℝ → ℝ := Sum.elim
      (fun k ↦ curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p k)))
      (fun k ↦ curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p k) * y φ))
    (∀ a b : Fin N ⊕ Fin N, a ≠ b → bracketDiscreteInner φ μ p N (ψ a) (ψ b) = 0) ∧
      (∀ a : Fin N ⊕ Fin N, 0 < bracketDiscreteInner φ μ p N (ψ a) (ψ a)) := by
  intro ψ; refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · cases a with
    | inl k =>
      cases b with
      | inl j =>
        simp only [ψ, Sum.elim_inl]
        rw [bracketDiscreteInner_even_eq φ hO k.isLt j.isLt,
          ite_eq_right (fun heq ↦ hab (congrArg Sum.inl (Fin.ext heq)))]
      | inr j =>
        simp only [ψ, Sum.elim_inl, Sum.elim_inr]
        exact bracketDiscreteInner_even_odd_eq_zero φ μ p N (p k) (p j)
    | inr k =>
      cases b with
      | inl j =>
        simp only [ψ, Sum.elim_inr, Sum.elim_inl]; rw [bracketDiscreteInner_comm]
        exact bracketDiscreteInner_even_odd_eq_zero φ μ p N (p j) (p k)
      | inr j =>
        simp only [ψ, Sum.elim_inr]
        rw [bracketDiscreteInner_odd_eq hO hφ_pos k.isLt j.isLt,
          ite_eq_right (fun heq ↦ hab (congrArg Sum.inr (Fin.ext heq)))]
  · cases a with
    | inl k =>
      simp only [ψ, Sum.elim_inl]
      rw [bracketDiscreteInner_even_eq φ hO k.isLt k.isLt, ite_eq_left rfl]; exact hO.normSq_pos k
    | inr k =>
      simp only [ψ, Sum.elim_inr]
      rw [bracketDiscreteInner_odd_eq hO hφ_pos k.isLt k.isLt, ite_eq_left rfl]
      exact hO.normSq_pos k

/-- **Theorem `thm:interpviaquadgauss` (`eq:interpexp`, `eq:eointerp`)**:
`curveInterpPoly φ p N f` expands in the `[·, ·]` orthogonal polynomial basis `{p_k, y p_k}` with
Gaussian quadrature coefficients `a_{k,N}` and `b_{k,N}`. -/
theorem curveInterpPoly_eq_sum_ortho (φ : ℝ[X]) {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) (f : ℝ × ℝ → ℝ) :
    curveInterpPoly φ p N f =
      (∑ k ∈ Finset.range N,
        ((∑ j : Fin N, gaussQuadWeight μ p N j * curveEvenPart φ f (orthoZero p N j) *
            (p k).eval (orthoZero p N j)) / h k) •
          algebraMap ℝ[X] (CoordinateRing φ) (p k)) +
      (∑ k ∈ Finset.range N,
        ((∑ j : Fin N, gaussQuadWeight μ p N j * curveOddPart φ f (orthoZero p N j) *
            (p k).eval (orthoZero p N j)) / h k) •
          algebraMap ℝ[X] (CoordinateRing φ) (p k)) * y φ := by
  have hmap : ∀ c : ℕ → ℝ,
      algebraMap ℝ[X] (CoordinateRing φ) (∑ k ∈ Finset.range N, C (c k) * p k) =
        ∑ k ∈ Finset.range N, c k • algebraMap ℝ[X] (CoordinateRing φ) (p k) := fun c ↦ by
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ algebraMap_C_mul_bq φ (c k) (p k)
  rw [curveInterpPoly_def, lagrangeInterpolate_eq_sum hO N (curveEvenPart φ f),
    lagrangeInterpolate_eq_sum hO N (curveOddPart φ f), hmap, hmap]

/-- **Theorem `thm:interpviaquadgauss` (even coefficient identity, `line 1441`)**:
`[f, p_k]_N / [p_k, p_k]_N = (∑ j, λ_j f_e(x_j) p_k(x_j)) / h_k` for `k < N`. -/
theorem bracketDiscreteInner_div_even_eq (φ : ℝ[X]) {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) {N k : ℕ} (hk : k < N) (f : ℝ × ℝ → ℝ) :
    bracketDiscreteInner φ μ p N f (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p k))) /
        bracketDiscreteInner φ μ p N
          (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p k)))
          (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p k))) =
      (∑ j : Fin N, gaussQuadWeight μ p N j * curveEvenPart φ f (orthoZero p N j) *
        (p k).eval (orthoZero p N j)) / h k := by
  rw [bracketDiscreteInner_even_eq φ hO hk hk, ite_eq_left rfl, bracketDiscreteInner_def]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [curveEvenPart_curveEval, evenPart_algebraMap, curveOddPart_curveEval_algebraMap_bq, mul_zero,
    add_zero, mul_assoc]

/-- **Theorem `thm:interpviaquadgauss` (odd coefficient identity, `line 1445`)**:
`[f, y p_k]_N / [y p_k, y p_k]_N = (∑ j, λ_j f_o(x_j) p_k(x_j)) / h_k` for `k < N` under `hφ_pos`.
-/
theorem bracketDiscreteInner_div_odd_eq {φ : ℝ[X]} {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) {N k : ℕ}
    (hφ_pos : ∀ i : Fin N, 0 < φ.eval (orthoZero p N i)) (hk : k < N) (f : ℝ × ℝ → ℝ) :
    bracketDiscreteInner φ μ p N f
        (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p k) * y φ)) /
        bracketDiscreteInner φ μ p N
          (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p k) * y φ))
          (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p k) * y φ)) =
      (∑ j : Fin N, gaussQuadWeight μ p N j * curveOddPart φ f (orthoZero p N j) *
        (p k).eval (orthoZero p N j)) / h k := by
  rw [bracketDiscreteInner_odd_eq hO hφ_pos hk hk, ite_eq_left rfl, bracketDiscreteInner_def]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [curveEvenPart_curveEval, evenPart_algebraMap_mul_y, eval_zero, mul_zero, zero_add,
    curveOddPart_curveEval_of_pos _ (hφ_pos j), oddPart_algebraMap_mul_y, mul_assoc]

/-- **Positive witness exercising `thm:Gaussian`, `thm:laginterp`, `prop:discorth`, and
`thm:interpviaquadgauss` simultaneously** on `φ = X^3` with Laguerre weight `e^{-x}` on `(0, ∞)`
at `n = 2` (`N = quadNodeCount 2 = 3`). -/
theorem quadrature_interpolation_laguerre_witness :
    let φ : ℝ[X] := X ^ 3
    let μ : Measure ℝ := weightMeasure (Set.Ioi 0) (fun x ↦ x ^ (0 : ℝ) * Real.exp (-x))
    let p : ℕ → ℝ[X] := genLaguerre ℝ 0
    let h : ℕ → ℝ := fun n ↦ Real.Gamma ((0 : ℝ) + n + 1) / (Nat.factorial n : ℝ)
    let N : ℕ := quadNodeCount 2
    (∀ f ∈ polySubspace φ 3,
      ∫ z, curveEval φ f z ∂(curveMeasure φ μ) = curveQuad φ μ p N (curveEval φ f)) ∧
    (∀ f : ℝ × ℝ → ℝ, ∀ k : Fin N,
      curveEval φ (curveInterpPoly φ p N f)
        (orthoZero p N k, Real.sqrt (φ.eval (orthoZero p N k))) =
        f (orthoZero p N k, Real.sqrt (φ.eval (orthoZero p N k))) ∧
      curveEval φ (curveInterpPoly φ p N f)
        (orthoZero p N k, -Real.sqrt (φ.eval (orthoZero p N k))) =
        f (orthoZero p N k, -Real.sqrt (φ.eval (orthoZero p N k)))) ∧
    (∀ k j : Fin N,
      bracketDiscreteInner φ μ p N
        (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p k) * y φ))
        (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p j) * y φ)) =
        if (k : ℕ) = (j : ℕ) then h j else 0) ∧
    (∀ f : ℝ × ℝ → ℝ, curveInterpPoly φ p N f =
      (∑ k ∈ Finset.range N,
        ((∑ j : Fin N, gaussQuadWeight μ p N j * curveEvenPart φ f (orthoZero p N j) *
            (p k).eval (orthoZero p N j)) / h k) •
          algebraMap ℝ[X] (CoordinateRing φ) (p k)) +
      (∑ k ∈ Finset.range N,
        ((∑ j : Fin N, gaussQuadWeight μ p N j * curveOddPart φ f (orthoZero p N j) *
            (p k).eval (orthoZero p N j)) / h k) •
          algebraMap ℝ[X] (CoordinateRing φ) (p k)) * y φ) := by
  intro φ μ p h N
  have hO := isOrthogonalPolyMeasure_laguerre (α := 0) (by norm_num)
  have hdeg : φ.natDegree = 3 := natDegree_X_pow 3
  have hsupp : μ (nonnegDomain φ)ᶜ = 0 := weightMeasure_compl_eq_zero measurableSet_Ioi
    (fun x (hx : 0 < x) ↦ by rw [mem_nonnegDomain_iff]; simp [φ, eval_pow, eval_X, hx.le]) _
  have hsupp_Ici : μ (Set.Ici (0 : ℝ))ᶜ = 0 :=
    weightMeasure_compl_eq_zero measurableSet_Ioi Set.Ioi_subset_Ici_self _
  have hφ_pos : ∀ k : Fin N, 0 < φ.eval (orthoZero p N k) := fun k ↦
    eval_orthoZero_pos_of_Ici_subset hO hsupp_Ici
      (fun x (hx : 0 < x) ↦ by simp [φ, eval_pow, eval_X, pow_pos hx 3]) N k
  exact ⟨fun _ hf ↦ integral_curveEval_eq_curveQuad hdeg hO hsupp (n := 2) (by omega) hf,
    fun f k ↦ ⟨curveEval_curveInterpPoly_pos hO N f k, curveEval_curveInterpPoly_neg hO N f k⟩,
    fun k j ↦ bracketDiscreteInner_odd_eq hO hφ_pos k.isLt j.isLt,
    fun f ↦ curveInterpPoly_eq_sum_ortho φ hO N f⟩

end BracketDiscreteInnerAndInterpolation

end Papers.arxiv_2011_10884
