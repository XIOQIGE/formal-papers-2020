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

public import Papers.arxiv_2011_10884.CoordinateRing
public import Papers.arxiv_2011_10884.UnivariateQuadrature

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Curve Measures, Inner Products, and Even/Odd Decomposition on Planar Cubic Curves

Formalizes the polynomial-weighted multiplier measure `mulWeightMeasure`, the two-branch curve
measure `curveMeasure` (Eq. (2.6)), algebraic evaluation `curveEval`, the curve inner product
`curveInner` (Eqs. (2.6), (2.7), (2.8), (2.9)), and the even/odd `L²`
decomposition (`curveEvenPart`, `curveOddPart`, Eq. (2.10)) on `y² = φ(x)` from Section 2.2 and
Section 3.2 of Fasondini, Olver, and Xu, *Orthogonal polynomials on planar cubic curves*
(`paper_OPs_cubic.tex`).

## Main declarations

* `mulWeightMeasure`, `mulWeightMeasure_def`,
  `integral_mulWeightMeasure`, `integrable_mulWeightMeasure_iff`,
  `hasFiniteMoments_mulWeightMeasure`,
  `integral_sq_mulWeightMeasure_pos`,
  `exists_integrable_exp_mulWeightMeasure_of_exists_integrable_exp`,
  `mulWeightMeasure_compl_eq_zero`.
* `curveMeasure`, `curveMeasure_def`,
  `curveMeasure_compl_locus_eq_zero`, `integrable_curveMeasure_iff`,
  `memLp_curveMeasure_iff`, `integral_curveMeasure`.
* `curveEval`, `curveEval_def`, `curveEval_apply`,
  `curveEval_zero`, `curveEval_add`, `curveEval_neg`,
  `curveEval_sub`, `curveEval_smul`, `curveEval_algebraMap`,
  `curveEval_algebraMap_mul_y`, `curveEval_y`,
  `curveEval_eq_evalPoint`, `continuous_curveEval`,
  `memLp_two_curveEval`, `integrable_curveEval_mul`.
* `curveInner`, `curveInner_def`, `curveInner_comm`,
  `curveInner_zero_left`, `curveInner_zero_right`,
  `curveInner_neg_left`, `curveInner_neg_right`,
  `curveInner_smul_left`, `curveInner_smul_right`,
  `curveInner_add_left`, `curveInner_add_right`,
  `curveInner_sub_left`, `curveInner_sub_right`,
  `curveInner_sum_left`, `curveInner_sum_right`,
  `curveInner_eq_integral_even_add_odd`,
  `curveInner_algebraMap_mul_y_eq_zero`, `curveInner_algebraMap_eq`,
  `curveInner_algebraMap_mul_y_eq`, `curveInner_self_pos`.
* `curveEvenPart`, `curveEvenPart_def`, `curveEvenPart_apply`,
  `curveOddPart`, `curveOddPart_def`, `curveOddPart_apply`,
  `curveEvenPart_add_sqrt_mul_curveOddPart`,
  `curveEvenPart_sub_sqrt_mul_curveOddPart`,
  `mul_add_mul_neg_eq_even_add_odd`, `sq_add_mul_sq_even_odd`,
  `sq_sub_curveAdd_eq_even_odd`, `curveEvenPart_curveEval`,
  `curveOddPart_curveEval_of_pos`, `memLp_two_curveEvenPart`,
  `integral_curveEvenPart_sq_le`, `memLp_two_curveOddPart`,
  `integral_curveOddPart_sq_le`, `integral_sub_curveAdd_sq_eq`.
* Witnesses: `arcLength_ne_curveMeasure_witness`,
  `curveInner_pos_laguerre_witness`,
  `not_curveInner_self_pos_of_neg_support`,
  `not_curveInner_self_pos_of_zero_poly`.

## Source correspondence

* `paper_OPs_cubic.tex` §2.2 (Eq. (2.4), Eq. (2.6)):
  `mulWeightMeasure`, `curveMeasure`, `curveEval`,
  `curveInner`, `curveInner_eq_integral_even_add_odd`,
  `curveInner_self_pos`.
* `paper_OPs_cubic.tex` §2.2 (Eq. (2.7), Eq. (2.8), Eq. (2.9)):
  `curveInner_algebraMap_mul_y_eq_zero`, `curveInner_algebraMap_eq`,
  `curveInner_algebraMap_mul_y_eq`.
* `paper_OPs_cubic.tex` §2.3 / §3.2 (Eq. (2.10)): `curveEvenPart`,
  `curveOddPart`, `curveEvenPart_add_sqrt_mul_curveOddPart`,
  `curveEvenPart_sub_sqrt_mul_curveOddPart`, `memLp_two_curveEvenPart`,
  `integral_curveEvenPart_sq_le`, `memLp_two_curveOddPart`,
  `integral_curveOddPart_sq_le`, `integral_sub_curveAdd_sq_eq`.

## Formalization notes

* Eq. (2.10): dividing by `2 √(φ(x))` uses totalized real division to define `curveOddPart`
  everywhere, matching `(oddPart φ f).eval x` on `{x | 0 < φ.eval x}`
  (`curveOddPart_curveEval_of_pos`) while vanishing in `L²(mulWeightMeasure μ φ)` on
  `{x | φ.eval x ≤ 0}`.
* Eq. (2.4) vs. Eq. (2.6): `paper_OPs_cubic.tex` introduces Eq. (2.6) as a parametrization of the
  Euclidean arc-length inner product Eq. (2.4), omitting the arc-length Jacobian factor
  `√(1 + (φ'(x))² / (4 φ(x)))`. `arcLength_ne_curveMeasure_witness` shows the
  arc-length integral strictly exceeds `curveInner φ μ 1 1 = 2` on `φ(x) = x^3`, `w(x) = e^{-x}`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped ENNReal

namespace Papers.arxiv_2011_10884

/-! ### Section 1: Polynomial-Weighted Multiplier Measure -/


/-- Measure `μ` weighted by `(ENNReal.ofReal ∘ φ.eval)`. -/
def mulWeightMeasure (μ : Measure ℝ) (φ : ℝ[X]) : Measure ℝ :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (φ.eval x))

/-- Definitional unfolding of `mulWeightMeasure`. -/
theorem mulWeightMeasure_def (μ : Measure ℝ) (φ : ℝ[X]) :
    mulWeightMeasure μ φ = μ.withDensity (fun x ↦ ENNReal.ofReal (φ.eval x)) := rfl

/-- Integration against `mulWeightMeasure μ φ` equals `∫ x, φ.eval x * f x ∂μ` when `φ ≥ 0` a.e. -/
theorem integral_mulWeightMeasure {μ : Measure ℝ} {φ : ℝ[X]} (hφ0 : ∀ᵐ x ∂μ, 0 ≤ φ.eval x)
    (f : ℝ → ℝ) : ∫ x, f x ∂(mulWeightMeasure μ φ) = ∫ x, φ.eval x * f x ∂μ :=
  integral_withDensity_poly hφ0 f

/-- Integrability with respect to `mulWeightMeasure μ φ` when `φ ≥ 0` a.e. -/
theorem integrable_mulWeightMeasure_iff {μ : Measure ℝ} {φ : ℝ[X]}
    (hφ0 : ∀ᵐ x ∂μ, 0 ≤ φ.eval x) {f : ℝ → ℝ} :
    Integrable f (mulWeightMeasure μ φ) ↔ Integrable (fun x ↦ φ.eval x * f x) μ := by
  rw [mulWeightMeasure_def, integrable_withDensity_iff_integrable_smul₀'
    φ.continuous.measurable.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (hφ0.mono fun x hx ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal hx])

/-- Finite moments are preserved by `mulWeightMeasure` when `φ ≥ 0` a.e. -/
theorem hasFiniteMoments_mulWeightMeasure {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    {φ : ℝ[X]} (hφ0 : ∀ᵐ x ∂μ, 0 ≤ φ.eval x) : HasFiniteMoments (mulWeightMeasure μ φ) :=
  hasFiniteMoments_withDensity_poly hμ hφ0

/-- Positive-definiteness of `mulWeightMeasure μ φ` on nonzero polynomials. -/
theorem integral_sq_mulWeightMeasure_pos {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (hpos : ∀ q : ℝ[X], q ≠ 0 → 0 < ∫ x, q.eval x ^ 2 ∂μ)
    {φ : ℝ[X]} (hφ_ne : φ ≠ 0) (hφ0 : ∀ᵐ x ∂μ, 0 ≤ φ.eval x) {q : ℝ[X]} (hq : q ≠ 0) :
    0 < ∫ x, q.eval x ^ 2 ∂(mulWeightMeasure μ φ) :=
  integral_sq_withDensity_poly_pos hμ hpos hφ_ne hφ0 hq

/-- Exponential moment permanence under `mulWeightMeasure μ φ` (at half the decay rate). -/
theorem exists_integrable_exp_mulWeightMeasure_of_exists_integrable_exp {μ : Measure ℝ}
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) μ) (φ : ℝ[X]) :
    ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ ↦ Real.exp (b * |x|)) (mulWeightMeasure μ φ) := by
  obtain ⟨a, ha, hexpa⟩ := hexp; let b : ℝ := a / 2
  have hmem_exp : MemLp (fun x : ℝ ↦ Real.exp (b * |x|)) 2 μ :=
    (memLp_two_iff_integrable_sq (Real.continuous_exp.comp
      (continuous_const.mul continuous_abs)).aestronglyMeasurable).2 ((show
      (fun x : ℝ ↦ Real.exp (a * |x|)) = fun x : ℝ ↦ Real.exp (b * |x|) ^ 2 by
      ext x; rw [← Real.exp_nat_mul]; congr 1; push_cast; simp [b]; ring) ▸ hexpa)
  have hmem_poly : MemLp (fun x : ℝ ↦ φ.eval x) 2 μ := by
    simpa using TauCeti.memLp_two_algebraMap_eval (𝕜 := ℝ) ⟨a, ha, hexpa⟩ φ
  refine ⟨b, half_pos ha, ?_⟩
  rw [mulWeightMeasure_def, integrable_withDensity_iff_integrable_smul₀'
    φ.continuous.measurable.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (show Integrable (fun x : ℝ ↦ φ.eval x * Real.exp (b * |x|)) μ from
      by simpa only [Pi.mul_def] using hmem_poly.integrable_mul hmem_exp).mono
    (φ.continuous.measurable.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable.smul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [smul_eq_mul, ENNReal.toReal_ofReal', Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (by simpa using abs_max_sub_max_le_abs (φ.eval x) 0 0)
    (Real.exp_pos _).le

/-- Support preservation under `mulWeightMeasure μ φ`. -/
theorem mulWeightMeasure_compl_eq_zero {μ : Measure ℝ} {s : Set ℝ} (hsupp : μ sᶜ = 0)
    (φ : ℝ[X]) : mulWeightMeasure μ φ sᶜ = 0 :=
  withDensity_poly_compl_eq_zero hsupp φ


/-! ### Section 2: Two-Branch Curve Measure, Evaluation, and Inner Product -/


private lemma emb_pos (φ : ℝ[X]) :
    Topology.IsClosedEmbedding (fun x : ℝ ↦ (x, Real.sqrt (φ.eval x))) :=
  Function.LeftInverse.isClosedEmbedding (f := Prod.fst) (fun _ ↦ rfl) continuous_fst
    (continuous_id.prodMk (Real.continuous_sqrt.comp φ.continuous))

private lemma emb_neg (φ : ℝ[X]) :
    Topology.IsClosedEmbedding (fun x : ℝ ↦ (x, -Real.sqrt (φ.eval x))) :=
  Function.LeftInverse.isClosedEmbedding (f := Prod.fst) (fun _ ↦ rfl) continuous_fst
    (continuous_id.prodMk (Real.continuous_sqrt.comp φ.continuous).neg)

private lemma ae_nonneg_of_compl_nonnegDomain {μ : Measure ℝ} {φ : ℝ[X]}
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) : ∀ᵐ x ∂μ, 0 ≤ φ.eval x :=
  (ae_iff.mpr hsupp).mono fun _ hx ↦ mem_nonnegDomain_iff.mp hx

/-- Two-branch measure `μ.map (x, √φ(x)) + μ.map (x, -√φ(x))` on `ℝ × ℝ` (`eq:ipd2`). -/
def curveMeasure (φ : ℝ[X]) (μ : Measure ℝ) : Measure (ℝ × ℝ) :=
  μ.map (fun x ↦ (x, Real.sqrt (φ.eval x))) + μ.map (fun x ↦ (x, -Real.sqrt (φ.eval x)))

/-- Definitional unfolding of `curveMeasure`. -/
theorem curveMeasure_def (φ : ℝ[X]) (μ : Measure ℝ) :
    curveMeasure φ μ = μ.map (fun x ↦ (x, Real.sqrt (φ.eval x))) +
      μ.map (fun x ↦ (x, -Real.sqrt (φ.eval x))) := rfl

/-- When `μ (nonnegDomain φ)ᶜ = 0`, `curveMeasure φ μ` is concentrated on `locus φ`. -/
theorem curveMeasure_compl_locus_eq_zero {φ : ℝ[X]} {μ : Measure ℝ}
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) : curveMeasure φ μ (locus φ)ᶜ = 0 := by
  have hloc : MeasurableSet (locus φ) :=
    (isClosed_eq (continuous_snd.pow 2) (φ.continuous.comp continuous_fst)).measurableSet
  have h1 : (fun x ↦ (x, Real.sqrt (φ.eval x))) ⁻¹' (locus φ)ᶜ ⊆ (nonnegDomain φ)ᶜ :=
    fun _ hx hm ↦ hx (mem_locus_iff.mpr (Real.sq_sqrt (mem_nonnegDomain_iff.mp hm)))
  have h2 : (fun x ↦ (x, -Real.sqrt (φ.eval x))) ⁻¹' (locus φ)ᶜ ⊆ (nonnegDomain φ)ᶜ :=
    fun _ hx hm ↦ hx (mem_locus_iff.mpr (by rw [neg_sq, Real.sq_sqrt (mem_nonnegDomain_iff.mp hm)]))
  rw [curveMeasure_def, add_apply, Measure.map_apply (emb_pos φ).continuous.measurable hloc.compl,
    Measure.map_apply (emb_neg φ).continuous.measurable hloc.compl,
    measure_mono_null h1 hsupp, measure_mono_null h2 hsupp, zero_add]

/-- Integrability on `curveMeasure φ μ` reduces to both branches under `μ`. -/
theorem integrable_curveMeasure_iff {φ : ℝ[X]} {μ : Measure ℝ} {f : ℝ × ℝ → ℝ} :
    Integrable f (curveMeasure φ μ) ↔ Integrable (fun x ↦ f (x, Real.sqrt (φ.eval x))) μ ∧
      Integrable (fun x ↦ f (x, -Real.sqrt (φ.eval x))) μ := by
  rw [curveMeasure_def, integrable_add_measure, (emb_pos φ).measurableEmbedding.integrable_map_iff,
    (emb_neg φ).measurableEmbedding.integrable_map_iff]; rfl

/-- `MemLp` on `curveMeasure φ μ` reduces to both branches under `μ`. -/
theorem memLp_curveMeasure_iff {φ : ℝ[X]} {μ : Measure ℝ} {p : ℝ≥0∞} {f : ℝ × ℝ → ℝ} :
    MemLp f p (curveMeasure φ μ) ↔ MemLp (fun x ↦ f (x, Real.sqrt (φ.eval x))) p μ ∧
      MemLp (fun x ↦ f (x, -Real.sqrt (φ.eval x))) p μ := by
  rw [curveMeasure_def, memLp_add_measure, (emb_pos φ).measurableEmbedding.memLp_map_measure_iff,
    (emb_neg φ).measurableEmbedding.memLp_map_measure_iff]; rfl

/-- Integration against `curveMeasure φ μ` splits over the `+√φ` and `-√φ` branches. -/
theorem integral_curveMeasure {φ : ℝ[X]} {μ : Measure ℝ} {f : ℝ × ℝ → ℝ}
    (hf : Integrable f (curveMeasure φ μ)) :
    ∫ pt, f pt ∂(curveMeasure φ μ) =
      ∫ x, f (x, Real.sqrt (φ.eval x)) ∂μ + ∫ x, f (x, -Real.sqrt (φ.eval x)) ∂μ := by
  rw [curveMeasure_def] at hf ⊢; have h12 := integrable_add_measure.mp hf
  rw [integral_add_measure h12.1 h12.2, (emb_pos φ).integral_map, (emb_neg φ).integral_map]

/-- Evaluation of `f : CoordinateRing φ` as `f_e(x) + f_o(x) * y` on `R × R`. -/
def curveEval {R : Type*} [CommRing R] (φ : R[X]) (f : CoordinateRing φ) : R × R → R :=
  fun pt ↦ (evenPart φ f).eval pt.1 + (oddPart φ f).eval pt.1 * pt.2

/-- Definitional unfolding of `curveEval`. -/
theorem curveEval_def {R : Type*} [CommRing R] (φ : R[X]) (f : CoordinateRing φ) :
    curveEval φ f = fun pt ↦ (evenPart φ f).eval pt.1 + (oddPart φ f).eval pt.1 * pt.2 := rfl

/-- Pointwise evaluation formula for `curveEval`. -/
@[grind =] theorem curveEval_apply {R : Type*} [CommRing R] (φ : R[X])
    (f : CoordinateRing φ) (pt : R × R) :
    curveEval φ f pt = (evenPart φ f).eval pt.1 + (oddPart φ f).eval pt.1 * pt.2 := rfl

private lemma evenPart_smul_ring {R : Type*} [CommRing R] (φ : R[X]) (c : R)
    (f : CoordinateRing φ) : evenPart φ (c • f) = C c * evenPart φ f := by
  rw [← LinearMap.restrictScalars_apply R, map_smul, LinearMap.restrictScalars_apply,
    Algebra.smul_def, Polynomial.algebraMap_eq]

private lemma oddPart_smul_ring {R : Type*} [CommRing R] (φ : R[X]) (c : R)
    (f : CoordinateRing φ) : oddPart φ (c • f) = C c * oddPart φ f := by
  rw [← LinearMap.restrictScalars_apply R, map_smul, LinearMap.restrictScalars_apply,
    Algebra.smul_def, Polynomial.algebraMap_eq]

section CurveEvalAPI
variable {R : Type*} [CommRing R] (φ : R[X])

/-- Zero annihilation of `curveEval`. -/
@[simp] theorem curveEval_zero (pt : R × R) : curveEval φ 0 pt = 0 := by
  simp [curveEval_apply]

/-- Additivity of `curveEval`. -/
@[simp] theorem curveEval_add (f g : CoordinateRing φ) (pt : R × R) :
    curveEval φ (f + g) pt = curveEval φ f pt + curveEval φ g pt := by
  simp only [curveEval_apply, map_add, eval_add]; ring

/-- Negation under `curveEval`. -/
@[simp] theorem curveEval_neg (f : CoordinateRing φ) (pt : R × R) :
    curveEval φ (-f) pt = -curveEval φ f pt := by
  simp only [curveEval_apply, map_neg, eval_neg]; ring

/-- Subtraction under `curveEval`. -/
@[simp] theorem curveEval_sub (f g : CoordinateRing φ) (pt : R × R) :
    curveEval φ (f - g) pt = curveEval φ f pt - curveEval φ g pt := by
  rw [sub_eq_add_neg, curveEval_add, curveEval_neg, sub_eq_add_neg]

/-- Scalar compatibility of `curveEval`. -/
@[simp] theorem curveEval_smul (c : R) (f : CoordinateRing φ) (pt : R × R) :
    curveEval φ (c • f) pt = c * curveEval φ f pt := by
  simp only [curveEval_apply, evenPart_smul_ring, oddPart_smul_ring, eval_mul, eval_C]; ring

/-- Evaluation of `algebraMap R[X] (CoordinateRing φ) p` under `curveEval`. -/
theorem curveEval_algebraMap (p : R[X]) (pt : R × R) :
    curveEval φ (algebraMap R[X] (CoordinateRing φ) p) pt = p.eval pt.1 := by
  rw [curveEval_apply, evenPart_algebraMap, oddPart_algebraMap, eval_zero, zero_mul, add_zero]

/-- Evaluation of `algebraMap R[X] (CoordinateRing φ) q * y φ` under `curveEval`. -/
theorem curveEval_algebraMap_mul_y (q : R[X]) (pt : R × R) :
    curveEval φ (algebraMap R[X] (CoordinateRing φ) q * y φ) pt = q.eval pt.1 * pt.2 := by
  rw [curveEval_apply, evenPart_algebraMap_mul_y, oddPart_algebraMap_mul_y, eval_zero, zero_add]

/-- `curveEval` of `y φ` at `pt` is `pt.2`. -/
@[simp] theorem curveEval_y (pt : R × R) : curveEval φ (y φ) pt = pt.2 := by
  rw [curveEval_apply, evenPart_y, oddPart_y, eval_zero, eval_one, zero_add, one_mul]

/-- Agreement between `curveEval` and `evalPoint` on `locus φ`. -/
theorem curveEval_eq_evalPoint {pt : R × R} (hpt : pt ∈ locus φ) (f : CoordinateRing φ) :
    curveEval φ f pt = evalPoint φ pt hpt f := by
  rw [curveEval_apply, evalPoint_eq_evenPart_add_oddPart_mul]

end CurveEvalAPI

/-- Continuity of `curveEval φ f : ℝ × ℝ → ℝ`. -/
theorem continuous_curveEval (φ : ℝ[X]) (f : CoordinateRing φ) : Continuous (curveEval φ f) :=
  ((evenPart φ f).continuous.comp continuous_fst).add
    (((oddPart φ f).continuous.comp continuous_fst).mul continuous_snd)

/-- Every `curveEval φ f` lies in `L²(curveMeasure φ μ)` when `μ` has finite moments and
`μ (nonnegDomain φ)ᶜ = 0`. -/
theorem memLp_two_curveEval {φ : ℝ[X]} {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) (f : CoordinateRing φ) :
    MemLp (curveEval φ f) 2 (curveMeasure φ μ) := by
  let bound : ℝ[X] := C 2 * (evenPart φ f ^ 2 + φ * oddPart φ f ^ 2)
  have hbr : ∀ sgn : ℝ, sgn ^ 2 = 1 →
      MemLp (fun x ↦ curveEval φ f (x, sgn * Real.sqrt (φ.eval x))) 2 μ := fun sgn hsgn ↦ by
    have hc : Continuous (fun x : ℝ ↦ curveEval φ f (x, sgn * Real.sqrt (φ.eval x))) :=
      (continuous_curveEval φ f).comp (continuous_id.prodMk
        (continuous_const.mul (Real.continuous_sqrt.comp φ.continuous)))
    refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
      ((integrable_eval_of_hasFiniteMoments hμ bound).mono' (hc.pow 2).aestronglyMeasurable ?_)
    filter_upwards [ae_nonneg_of_compl_nonnegDomain hsupp] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), curveEval_apply]
    have hle : ((evenPart φ f).eval x + (oddPart φ f).eval x * (sgn * Real.sqrt (φ.eval x))) ^ 2
        ≤ 2 * ((evenPart φ f).eval x ^ 2 +
          ((oddPart φ f).eval x * (sgn * Real.sqrt (φ.eval x))) ^ 2) := by
      nlinarith [sq_nonneg ((evenPart φ f).eval x -
        (oddPart φ f).eval x * (sgn * Real.sqrt (φ.eval x)))]
    refine hle.trans_eq ?_; simp only [bound, eval_mul, eval_add, eval_pow, eval_C]
    linear_combination (oddPart φ f).eval x ^ 2 * (2 * (by rw [mul_pow, hsgn, one_mul,
      Real.sq_sqrt hx] : (sgn * Real.sqrt (φ.eval x)) ^ 2 = φ.eval x))
  rw [memLp_curveMeasure_iff]
  exact ⟨by simpa only [one_mul] using hbr 1 (one_pow 2),
    by simpa only [neg_one_mul] using hbr (-1) neg_one_sq⟩

/-- Integrability of `curveEval φ f * curveEval φ g` against `curveMeasure φ μ`. -/
theorem integrable_curveEval_mul {φ : ℝ[X]} {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) (f g : CoordinateRing φ) :
    Integrable (fun pt : ℝ × ℝ ↦ curveEval φ f pt * curveEval φ g pt) (curveMeasure φ μ) := by
  simpa only [Pi.mul_def] using
    (memLp_two_curveEval hμ hsupp f).integrable_mul (memLp_two_curveEval hμ hsupp g)

/-- Algebraic curve inner product `⟨f, g⟩_{γ, w} = ∫ curveEval φ f * curveEval φ g d(curveMeasure)`.
-/
def curveInner (φ : ℝ[X]) (μ : Measure ℝ) (f g : CoordinateRing φ) : ℝ :=
  ∫ pt, curveEval φ f pt * curveEval φ g pt ∂(curveMeasure φ μ)

/-- Definitional unfolding of `curveInner`. -/
theorem curveInner_def (φ : ℝ[X]) (μ : Measure ℝ) (f g : CoordinateRing φ) :
    curveInner φ μ f g = ∫ pt, curveEval φ f pt * curveEval φ g pt ∂(curveMeasure φ μ) := rfl

section CurveInnerAPI

/-- Symmetry of `curveInner`. -/
theorem curveInner_comm (φ : ℝ[X]) (μ : Measure ℝ) (f g : CoordinateRing φ) :
    curveInner φ μ f g = curveInner φ μ g f := by simp only [curveInner_def, mul_comm]

/-- Left zero annihilation of `curveInner`. -/
@[simp] theorem curveInner_zero_left (φ : ℝ[X]) (μ : Measure ℝ) (g : CoordinateRing φ) :
    curveInner φ μ 0 g = 0 := by simp [curveInner_def]

/-- Right zero annihilation of `curveInner`. -/
@[simp] theorem curveInner_zero_right (φ : ℝ[X]) (μ : Measure ℝ) (f : CoordinateRing φ) :
    curveInner φ μ f 0 = 0 := by rw [curveInner_comm, curveInner_zero_left]

/-- Left negation of `curveInner`. -/
@[simp] theorem curveInner_neg_left (φ : ℝ[X]) (μ : Measure ℝ) (f g : CoordinateRing φ) :
    curveInner φ μ (-f) g = -curveInner φ μ f g := by
  rw [curveInner_def]; simp_rw [curveEval_neg, neg_mul]; exact integral_neg _

/-- Right negation of `curveInner`. -/
@[simp] theorem curveInner_neg_right (φ : ℝ[X]) (μ : Measure ℝ) (f g : CoordinateRing φ) :
    curveInner φ μ f (-g) = -curveInner φ μ f g := by
  rw [curveInner_comm, curveInner_neg_left, curveInner_comm]

/-- Left homogeneity of `curveInner`. -/
@[simp] theorem curveInner_smul_left (φ : ℝ[X]) (μ : Measure ℝ) (c : ℝ)
    (f g : CoordinateRing φ) : curveInner φ μ (c • f) g = c * curveInner φ μ f g := by
  rw [curveInner_def]; simp_rw [curveEval_smul, mul_assoc]; exact integral_const_mul _ _

/-- Right homogeneity of `curveInner`. -/
@[simp] theorem curveInner_smul_right (φ : ℝ[X]) (μ : Measure ℝ) (c : ℝ)
    (f g : CoordinateRing φ) : curveInner φ μ f (c • g) = c * curveInner φ μ f g := by
  rw [curveInner_comm, curveInner_smul_left, curveInner_comm]

/-- Left additivity of `curveInner`. -/
theorem curveInner_add_left {φ : ℝ[X]} {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) (f₁ f₂ g : CoordinateRing φ) :
    curveInner φ μ (f₁ + f₂) g = curveInner φ μ f₁ g + curveInner φ μ f₂ g := by
  simp only [curveInner_def, curveEval_add, add_mul]
  exact integral_add (integrable_curveEval_mul hμ hsupp f₁ g)
    (integrable_curveEval_mul hμ hsupp f₂ g)

/-- Right additivity of `curveInner`. -/
theorem curveInner_add_right {φ : ℝ[X]} {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) (f g₁ g₂ : CoordinateRing φ) :
    curveInner φ μ f (g₁ + g₂) = curveInner φ μ f g₁ + curveInner φ μ f g₂ := by
  rw [curveInner_comm, curveInner_add_left hμ hsupp, curveInner_comm _ _ f g₁,
    curveInner_comm _ _ f g₂]

/-- Left subtraction linearity of `curveInner`. -/
theorem curveInner_sub_left {φ : ℝ[X]} {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) (f₁ f₂ g : CoordinateRing φ) :
    curveInner φ μ (f₁ - f₂) g = curveInner φ μ f₁ g - curveInner φ μ f₂ g := by
  rw [sub_eq_add_neg, curveInner_add_left hμ hsupp, curveInner_neg_left, sub_eq_add_neg]

/-- Right subtraction linearity of `curveInner`. -/
theorem curveInner_sub_right {φ : ℝ[X]} {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) (f g₁ g₂ : CoordinateRing φ) :
    curveInner φ μ f (g₁ - g₂) = curveInner φ μ f g₁ - curveInner φ μ f g₂ := by
  rw [sub_eq_add_neg, curveInner_add_right hμ hsupp, curveInner_neg_right, sub_eq_add_neg]

/-- Left finite-sum linearity of `curveInner`. -/
theorem curveInner_sum_left {ι : Type*} {φ : ℝ[X]} {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) (s : Finset ι) (f : ι → CoordinateRing φ)
    (g : CoordinateRing φ) :
    curveInner φ μ (∑ i ∈ s, f i) g = ∑ i ∈ s, curveInner φ μ (f i) g := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, curveInner_add_left hμ hsupp, ih, Finset.sum_insert ha]

/-- Right finite-sum linearity of `curveInner`. -/
theorem curveInner_sum_right {ι : Type*} {φ : ℝ[X]} {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) (s : Finset ι) (f : CoordinateRing φ)
    (g : ι → CoordinateRing φ) :
    curveInner φ μ f (∑ i ∈ s, g i) = ∑ i ∈ s, curveInner φ μ f (g i) := by
  rw [curveInner_comm, curveInner_sum_left hμ hsupp]
  exact Finset.sum_congr rfl fun i _ ↦ curveInner_comm φ μ (g i) f

end CurveInnerAPI

/-- **Even/odd inner-product reduction (`eq:ipd2`)**:
`⟨f, g⟩_{γ, w} = 2 ∫ f_e g_e dμ + 2 ∫ φ f_o g_o dμ`. -/
theorem curveInner_eq_integral_even_add_odd {φ : ℝ[X]} {μ : Measure ℝ}
    (hμ : HasFiniteMoments μ) (hsupp : μ (nonnegDomain φ)ᶜ = 0) (f g : CoordinateRing φ) :
    curveInner φ μ f g = 2 * ∫ x, (evenPart φ f).eval x * (evenPart φ g).eval x ∂μ +
      2 * ∫ x, φ.eval x * (oddPart φ f).eval x * (oddPart φ g).eval x ∂μ := by
  have hint := integrable_curveEval_mul hμ hsupp f g
  have hbr := integrable_curveMeasure_iff.mp hint
  rw [curveInner_def, integral_curveMeasure hint, ← integral_add hbr.1 hbr.2, ← integral_const_mul,
    ← integral_const_mul, ← integral_add
      ((integrable_mul_eval_of_hasFiniteMoments hμ (evenPart φ f) (evenPart φ g)).const_mul 2)
      (((integrable_eval_of_hasFiniteMoments hμ (φ * oddPart φ f * oddPart φ g)).congr
        (Filter.Eventually.of_forall fun x ↦ by simp [eval_mul])).const_mul 2)]
  refine integral_congr_ae ((ae_nonneg_of_compl_nonnegDomain hsupp).mono fun x hx ↦ ?_)
  dsimp only [Pi.add_apply]; simp only [curveEval_apply]
  linear_combination 2 * (oddPart φ f).eval x * (oddPart φ g).eval x * Real.mul_self_sqrt hx

/-- **Parity orthogonality (`eq:ipd-parity`)**: `p(x)` is orthogonal to `y * q(x)`. -/
theorem curveInner_algebraMap_mul_y_eq_zero (φ : ℝ[X]) (μ : Measure ℝ) (p q : ℝ[X]) :
    curveInner φ μ (algebraMap ℝ[X] (CoordinateRing φ) p)
      (algebraMap ℝ[X] (CoordinateRing φ) q * y φ) = 0 := by
  by_cases hint : Integrable (fun pt : ℝ × ℝ ↦
      curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) p) pt *
        curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) q * y φ) pt) (curveMeasure φ μ)
  · rw [curveInner_def, integral_curveMeasure hint]
    simp only [curveEval_algebraMap, curveEval_algebraMap_mul_y, mul_neg, integral_neg,
      add_neg_cancel]
  · rw [curveInner_def, integral_undef hint]

/-- Purely even inner product (`eq:xip1`): `⟨p(x), q(x)⟩_{γ, w} = 2 ∫ p(x) q(x) dμ`. -/
theorem curveInner_algebraMap_eq (φ : ℝ[X]) (μ : Measure ℝ) (p q : ℝ[X]) :
    curveInner φ μ (algebraMap ℝ[X] (CoordinateRing φ) p)
      (algebraMap ℝ[X] (CoordinateRing φ) q) = 2 * ∫ x, p.eval x * q.eval x ∂μ := by
  by_cases hint : Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ
  · have hcm : Integrable (fun pt : ℝ × ℝ ↦
        curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) p) pt *
          curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) q) pt) (curveMeasure φ μ) :=
      integrable_curveMeasure_iff.mpr ⟨by simpa only [curveEval_algebraMap] using hint,
        by simpa only [curveEval_algebraMap] using hint⟩
    rw [curveInner_def, integral_curveMeasure hcm]; simp only [curveEval_algebraMap]; ring
  · have hncm : ¬ Integrable (fun pt : ℝ × ℝ ↦
        curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) p) pt *
          curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) q) pt) (curveMeasure φ μ) := fun hcm ↦
      hint (by simpa only [curveEval_algebraMap] using (integrable_curveMeasure_iff.mp hcm).1)
    rw [curveInner_def, integral_undef hncm, integral_undef hint, mul_zero]

/-- Purely odd inner product (`eq:xyip1`): `⟨y q₁, y q₂⟩_{γ, w} = 2 ∫ q₁ q₂ d(φ · μ)`. -/
theorem curveInner_algebraMap_mul_y_eq {φ : ℝ[X]} {μ : Measure ℝ}
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) (q₁ q₂ : ℝ[X]) :
    curveInner φ μ (algebraMap ℝ[X] (CoordinateRing φ) q₁ * y φ)
      (algebraMap ℝ[X] (CoordinateRing φ) q₂ * y φ) =
      2 * ∫ x, q₁.eval x * q₂.eval x ∂(mulWeightMeasure μ φ) := by
  have hφ0 := ae_nonneg_of_compl_nonnegDomain hsupp
  have hae (s : ℝ) (hs : s ^ 2 = 1) : (fun x : ℝ ↦ q₁.eval x * (s * Real.sqrt (φ.eval x)) *
      (q₂.eval x * (s * Real.sqrt (φ.eval x)))) =ᵐ[μ]
      fun x : ℝ ↦ φ.eval x * (q₁.eval x * q₂.eval x) :=
    hφ0.mono fun x hx ↦ by linear_combination q₁.eval x * q₂.eval x *
      (s ^ 2 * Real.mul_self_sqrt hx + φ.eval x * hs)
  by_cases hint : Integrable (fun x : ℝ ↦ q₁.eval x * q₂.eval x) (mulWeightMeasure μ φ)
  · have hμ_int := (integrable_mulWeightMeasure_iff hφ0).mp hint
    have h1 := hae 1 (one_pow 2); have h2 := hae (-1) neg_one_sq
    simp only [one_mul, neg_one_mul] at h1 h2
    have hcm : Integrable (fun pt : ℝ × ℝ ↦
        curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) q₁ * y φ) pt *
          curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) q₂ * y φ) pt) (curveMeasure φ μ) := by
      rw [integrable_curveMeasure_iff]; simp only [curveEval_algebraMap_mul_y]
      exact ⟨hμ_int.congr h1.symm, hμ_int.congr h2.symm⟩
    rw [curveInner_def, integral_curveMeasure hcm]; simp only [curveEval_algebraMap_mul_y]
    rw [integral_congr_ae h1, integral_congr_ae h2, integral_mulWeightMeasure hφ0]; ring
  · have h1 := hae 1 (one_pow 2); simp only [one_mul] at h1
    have hcm : ¬ Integrable (fun pt : ℝ × ℝ ↦
        curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) q₁ * y φ) pt *
          curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) q₂ * y φ) pt)
        (curveMeasure φ μ) := fun hc ↦ hint ((integrable_mulWeightMeasure_iff hφ0).mpr
      (Integrable.congr (by simpa only [curveEval_algebraMap_mul_y] using
        (integrable_curveMeasure_iff.mp hc).1) h1))
    rw [curveInner_def, integral_undef hcm, integral_undef hint, mul_zero]

/-- Positive-definiteness of `curveInner φ μ` on nonzero elements of `CoordinateRing φ`. -/
theorem curveInner_self_pos {φ : ℝ[X]} (hφ : φ ≠ 0) {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) (hpos : ∀ q : ℝ[X], q ≠ 0 → 0 < ∫ x, q.eval x ^ 2 ∂μ)
    {f : CoordinateRing φ} (hf : f ≠ 0) : 0 < curveInner φ μ f f := by
  have hφ0 := ae_nonneg_of_compl_nonnegDomain hsupp
  rw [curveInner_eq_integral_even_add_odd hμ hsupp,
    show (fun x ↦ (evenPart φ f).eval x * (evenPart φ f).eval x) =
      fun x ↦ (evenPart φ f).eval x ^ 2 by ext x; ring,
    show (fun x ↦ φ.eval x * (oddPart φ f).eval x * (oddPart φ f).eval x) =
      fun x ↦ φ.eval x * (oddPart φ f).eval x ^ 2 by ext x; ring,
    ← integral_mulWeightMeasure hφ0]
  have h1_nn : 0 ≤ ∫ x, (evenPart φ f).eval x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h2_nn : 0 ≤ ∫ x, (oddPart φ f).eval x ^ 2 ∂(mulWeightMeasure μ φ) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  by_cases he : evenPart φ f = 0
  · by_cases ho : oddPart φ f = 0
    · exact absurd (by rw [← evenPart_add_oddPart_mul_y φ f, he, ho, map_zero, zero_mul, add_zero])
        hf
    · linarith [integral_sq_mulWeightMeasure_pos hμ hpos hφ hφ0 ho]
  · linarith [hpos _ he]

/-! ### Section 3: Even/Odd Functional Decomposition (`eq:fe-fo`) -/

/-- Even part `f_e(x) = (f(x, √(φ(x))) + f(x, -√(φ(x)))) / 2`. -/
def curveEvenPart (φ : ℝ[X]) (f : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  (f (x, Real.sqrt (φ.eval x)) + f (x, -Real.sqrt (φ.eval x))) / 2

/-- Definitional unfolding of `curveEvenPart`. -/
theorem curveEvenPart_def (φ : ℝ[X]) (f : ℝ × ℝ → ℝ) : curveEvenPart φ f =
    fun x ↦ (f (x, Real.sqrt (φ.eval x)) + f (x, -Real.sqrt (φ.eval x))) / 2 := rfl

/-- Pointwise evaluation of `curveEvenPart`. -/
@[simp, grind =] theorem curveEvenPart_apply (φ : ℝ[X]) (f : ℝ × ℝ → ℝ) (x : ℝ) :
    curveEvenPart φ f x = (f (x, Real.sqrt (φ.eval x)) + f (x, -Real.sqrt (φ.eval x))) / 2 := rfl

/-- Odd part `f_o(x) = (f(x, √(φ(x))) - f(x, -√(φ(x)))) / (2 √(φ(x)))`. -/
def curveOddPart (φ : ℝ[X]) (f : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  (f (x, Real.sqrt (φ.eval x)) - f (x, -Real.sqrt (φ.eval x))) / (2 * Real.sqrt (φ.eval x))

/-- Definitional unfolding of `curveOddPart`. -/
theorem curveOddPart_def (φ : ℝ[X]) (f : ℝ × ℝ → ℝ) : curveOddPart φ f = fun x ↦
    (f (x, Real.sqrt (φ.eval x)) - f (x, -Real.sqrt (φ.eval x))) /
      (2 * Real.sqrt (φ.eval x)) := rfl

/-- Pointwise evaluation of `curveOddPart`. -/
@[simp, grind =] theorem curveOddPart_apply (φ : ℝ[X]) (f : ℝ × ℝ → ℝ) (x : ℝ) :
    curveOddPart φ f x = (f (x, Real.sqrt (φ.eval x)) - f (x, -Real.sqrt (φ.eval x))) /
      (2 * Real.sqrt (φ.eval x)) := rfl

/-- Zero annihilation of `curveEvenPart`. -/
theorem curveEvenPart_zero (φ : ℝ[X]) (x : ℝ) : curveEvenPart φ 0 x = 0 := by
  simp [curveEvenPart_apply]

/-- Additivity of `curveEvenPart`. -/
theorem curveEvenPart_add (φ : ℝ[X]) (f g : ℝ × ℝ → ℝ) (x : ℝ) :
    curveEvenPart φ (f + g) x = curveEvenPart φ f x + curveEvenPart φ g x := by
  simp [curveEvenPart_apply]; ring

/-- Negation under `curveEvenPart`. -/
theorem curveEvenPart_neg (φ : ℝ[X]) (f : ℝ × ℝ → ℝ) (x : ℝ) :
    curveEvenPart φ (-f) x = -curveEvenPart φ f x := by
  simp [curveEvenPart_apply]; ring

/-- Subtraction under `curveEvenPart`. -/
theorem curveEvenPart_sub (φ : ℝ[X]) (f g : ℝ × ℝ → ℝ) (x : ℝ) :
    curveEvenPart φ (f - g) x = curveEvenPart φ f x - curveEvenPart φ g x := by
  simp [curveEvenPart_apply]; ring

/-- Scalar compatibility of `curveEvenPart`. -/
theorem curveEvenPart_smul (φ : ℝ[X]) (c : ℝ) (f : ℝ × ℝ → ℝ) (x : ℝ) :
    curveEvenPart φ (c • f) x = c * curveEvenPart φ f x := by
  simp [curveEvenPart_apply]; ring

/-- Zero annihilation of `curveOddPart`. -/
theorem curveOddPart_zero (φ : ℝ[X]) (x : ℝ) : curveOddPart φ 0 x = 0 := by
  simp [curveOddPart_apply]

/-- Additivity of `curveOddPart`. -/
theorem curveOddPart_add (φ : ℝ[X]) (f g : ℝ × ℝ → ℝ) (x : ℝ) :
    curveOddPart φ (f + g) x = curveOddPart φ f x + curveOddPart φ g x := by
  simp [curveOddPart_apply]; ring

/-- Negation under `curveOddPart`. -/
theorem curveOddPart_neg (φ : ℝ[X]) (f : ℝ × ℝ → ℝ) (x : ℝ) :
    curveOddPart φ (-f) x = -curveOddPart φ f x := by
  simp [curveOddPart_apply]; ring

/-- Subtraction under `curveOddPart`. -/
theorem curveOddPart_sub (φ : ℝ[X]) (f g : ℝ × ℝ → ℝ) (x : ℝ) :
    curveOddPart φ (f - g) x = curveOddPart φ f x - curveOddPart φ g x := by
  simp [curveOddPart_apply]; ring

/-- Scalar compatibility of `curveOddPart`. -/
theorem curveOddPart_smul (φ : ℝ[X]) (c : ℝ) (f : ℝ × ℝ → ℝ) (x : ℝ) :
    curveOddPart φ (c • f) x = c * curveOddPart φ f x := by
  simp [curveOddPart_apply]; ring

/-- The even part of `g_e(x) + y * g_o(x)` is `g_e(x)`. -/
theorem curveEvenPart_const_add_y_mul (φ : ℝ[X]) (g_e g_o : ℝ → ℝ) (x : ℝ) :
    curveEvenPart φ (fun pt : ℝ × ℝ ↦ g_e pt.1 + pt.2 * g_o pt.1) x = g_e x := by
  simp [curveEvenPart_apply]; ring

/-- Where `0 < φ.eval x`, the odd part of `g_e(x) + y * g_o(x)` is `g_o(x)`. -/
theorem curveOddPart_const_add_y_mul_of_pos {φ : ℝ[X]} (g_e g_o : ℝ → ℝ) {x : ℝ}
    (hx : 0 < φ.eval x) :
    curveOddPart φ (fun pt : ℝ × ℝ ↦ g_e pt.1 + pt.2 * g_o pt.1) x = g_o x := by
  have hs : Real.sqrt (φ.eval x) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  simp [curveOddPart_apply]; field_simp; ring

/-- The even part of a function of `x` alone is that function itself. -/
theorem curveEvenPart_fst (φ : ℝ[X]) (g : ℝ → ℝ) (x : ℝ) :
    curveEvenPart φ (fun pt : ℝ × ℝ ↦ g pt.1) x = g x := by
  simp [curveEvenPart_apply]

/-- The odd part of a function of `x` alone is `0`. -/
theorem curveOddPart_fst (φ : ℝ[X]) (g : ℝ → ℝ) (x : ℝ) :
    curveOddPart φ (fun pt : ℝ × ℝ ↦ g pt.1) x = 0 := by
  simp [curveOddPart_apply]

/-- The even part of `y * g(x)` is `0`. -/
theorem curveEvenPart_y_mul (φ : ℝ[X]) (g : ℝ → ℝ) (x : ℝ) :
    curveEvenPart φ (fun pt : ℝ × ℝ ↦ pt.2 * g pt.1) x = 0 := by
  simp [curveEvenPart_apply]

/-- Where `0 < φ.eval x`, the odd part of `y * g(x)` is `g(x)`. -/
theorem curveOddPart_y_mul_of_pos {φ : ℝ[X]} (g : ℝ → ℝ) {x : ℝ} (hx : 0 < φ.eval x) :
    curveOddPart φ (fun pt : ℝ × ℝ ↦ pt.2 * g pt.1) x = g x := by
  have hs : Real.sqrt (φ.eval x) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  simp [curveOddPart_apply]; field_simp; ring

/-- When `f` agrees on both branches at `x`, `curveEvenPart φ f x` equals the upper-branch value.
-/
theorem curveEvenPart_eval_eq_left {φ : ℝ[X]} {f : ℝ × ℝ → ℝ} {x : ℝ}
    (hf : f (x, -Real.sqrt (φ.eval x)) = f (x, Real.sqrt (φ.eval x))) :
    curveEvenPart φ f x = f (x, Real.sqrt (φ.eval x)) := by
  rw [curveEvenPart_apply, hf]; ring

/-- Upper-branch reconstruction `f_e(x) + √(φ(x)) f_o(x) = f(x, √(φ(x)))`. -/
theorem curveEvenPart_add_sqrt_mul_curveOddPart (φ : ℝ[X]) (f : ℝ × ℝ → ℝ) (x : ℝ) :
    curveEvenPart φ f x + Real.sqrt (φ.eval x) * curveOddPart φ f x =
      f (x, Real.sqrt (φ.eval x)) := by
  by_cases h0 : Real.sqrt (φ.eval x) = 0 <;> simp [curveEvenPart_apply, curveOddPart_apply, h0]
  field_simp; ring

/-- Lower-branch reconstruction `f_e(x) - √(φ(x)) f_o(x) = f(x, -√(φ(x)))`. -/
theorem curveEvenPart_sub_sqrt_mul_curveOddPart (φ : ℝ[X]) (f : ℝ × ℝ → ℝ) (x : ℝ) :
    curveEvenPart φ f x - Real.sqrt (φ.eval x) * curveOddPart φ f x =
      f (x, -Real.sqrt (φ.eval x)) := by
  by_cases h0 : Real.sqrt (φ.eval x) = 0 <;> simp [curveEvenPart_apply, curveOddPart_apply, h0]
  field_simp; ring

/-- Pointwise two-branch product identity on `nonnegDomain φ`. -/
theorem mul_add_mul_neg_eq_even_add_odd {φ : ℝ[X]} (f g : ℝ × ℝ → ℝ) {x : ℝ}
    (hx : x ∈ nonnegDomain φ) :
    f (x, Real.sqrt (φ.eval x)) * g (x, Real.sqrt (φ.eval x)) +
        f (x, -Real.sqrt (φ.eval x)) * g (x, -Real.sqrt (φ.eval x)) =
      2 * (curveEvenPart φ f x * curveEvenPart φ g x) +
        2 * (φ.eval x * (curveOddPart φ f x * curveOddPart φ g x)) := by
  rw [← curveEvenPart_add_sqrt_mul_curveOddPart φ f x,
    ← curveEvenPart_sub_sqrt_mul_curveOddPart φ f x,
    ← curveEvenPart_add_sqrt_mul_curveOddPart φ g x,
    ← curveEvenPart_sub_sqrt_mul_curveOddPart φ g x]
  linear_combination 2 * curveOddPart φ f x * curveOddPart φ g x *
    Real.mul_self_sqrt (mem_nonnegDomain_iff.mp hx)

/-- Pointwise two-branch square identity on `nonnegDomain φ`. -/
theorem sq_add_mul_sq_even_odd {φ : ℝ[X]} (f : ℝ × ℝ → ℝ) {x : ℝ} (hx : x ∈ nonnegDomain φ) :
    f (x, Real.sqrt (φ.eval x)) ^ 2 + f (x, -Real.sqrt (φ.eval x)) ^ 2 =
      2 * curveEvenPart φ f x ^ 2 + 2 * (φ.eval x * curveOddPart φ f x ^ 2) := by
  simpa only [sq] using mul_add_mul_neg_eq_even_add_odd f f hx

/-- Pointwise `L²` approximation error splitting at `x ∈ nonnegDomain φ`. -/
theorem sq_sub_curveAdd_eq_even_odd {φ : ℝ[X]} (f : ℝ × ℝ → ℝ) (g_e g_o : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ nonnegDomain φ) :
    (f (x, Real.sqrt (φ.eval x)) - (g_e x + Real.sqrt (φ.eval x) * g_o x)) ^ 2 +
        (f (x, -Real.sqrt (φ.eval x)) - (g_e x + (-Real.sqrt (φ.eval x)) * g_o x)) ^ 2 =
      2 * (curveEvenPart φ f x - g_e x) ^ 2 +
        2 * (φ.eval x * (curveOddPart φ f x - g_o x) ^ 2) := by
  by_cases h0 : φ.eval x = 0
  · simp [curveEvenPart_apply, curveOddPart_apply, h0]; ring
  · have hpos : 0 < φ.eval x := lt_of_le_of_ne (mem_nonnegDomain_iff.mp hx) (Ne.symm h0)
    have hsq_ev := sq_add_mul_sq_even_odd (fun pt ↦ f pt - (g_e pt.1 + pt.2 * g_o pt.1)) hx
    change _ = _ at hsq_ev
    have h1 : curveEvenPart φ (fun pt ↦ f pt - (g_e pt.1 + pt.2 * g_o pt.1)) x =
        curveEvenPart φ f x - g_e x := by
      change curveEvenPart φ (f - fun pt ↦ g_e pt.1 + pt.2 * g_o pt.1) x = _
      rw [curveEvenPart_sub, curveEvenPart_const_add_y_mul]
    have h2 : curveOddPart φ (fun pt ↦ f pt - (g_e pt.1 + pt.2 * g_o pt.1)) x =
        curveOddPart φ f x - g_o x := by
      change curveOddPart φ (f - fun pt ↦ g_e pt.1 + pt.2 * g_o pt.1) x = _
      rw [curveOddPart_sub, curveOddPart_const_add_y_mul_of_pos g_e g_o hpos]
    rwa [h1, h2] at hsq_ev

/-- `curveEvenPart φ (curveEval φ f)` equals `(evenPart φ f).eval`. -/
theorem curveEvenPart_curveEval (φ : ℝ[X]) (f : CoordinateRing φ) (x : ℝ) :
    curveEvenPart φ (curveEval φ f) x = (evenPart φ f).eval x := by
  simp [curveEvenPart_apply, curveEval_apply]; ring

/-- `curveOddPart φ (curveEval φ f) x` equals `(oddPart φ f).eval x` where `0 < φ.eval x`. -/
theorem curveOddPart_curveEval_of_pos {φ : ℝ[X]} (f : CoordinateRing φ) {x : ℝ}
    (hx : 0 < φ.eval x) : curveOddPart φ (curveEval φ f) x = (oddPart φ f).eval x := by
  have hs : Real.sqrt (φ.eval x) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  simp [curveOddPart_apply, curveEval_apply]; field_simp; ring

private lemma sq_int_of_memLp {α : Type*} [MeasurableSpace α] {ν : Measure α} {g : α → ℝ}
    (hg : MemLp g 2 ν) : Integrable (fun x ↦ g x ^ 2) ν :=
  (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg

private lemma branch_sq_integrable_of_memLp {φ : ℝ[X]} {μ : Measure ℝ} {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (curveMeasure φ μ)) :
    Integrable (fun x ↦ f (x, Real.sqrt (φ.eval x)) ^ 2) μ ∧
      Integrable (fun x ↦ f (x, -Real.sqrt (φ.eval x)) ^ 2) μ :=
  let h := memLp_curveMeasure_iff.mp hf; ⟨sq_int_of_memLp h.1, sq_int_of_memLp h.2⟩

private lemma integral_branch_sq_add {φ : ℝ[X]} {μ : Measure ℝ} {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (curveMeasure φ μ)) :
    ∫ a, ((fun x ↦ f (x, √(φ.eval x)) ^ 2) + (fun x ↦ f (x, -√(φ.eval x)) ^ 2)) a ∂μ =
      ∫ z, f z ^ 2 ∂(curveMeasure φ μ) := by
  obtain ⟨h1, h2⟩ := branch_sq_integrable_of_memLp hf
  rw [show ((fun x ↦ f (x, √(φ.eval x)) ^ 2) + fun x ↦ f (x, -√(φ.eval x)) ^ 2) =
    fun a ↦ f (a, √(φ.eval a)) ^ 2 + f (a, -√(φ.eval a)) ^ 2 from rfl, integral_add h1 h2,
    integral_curveMeasure (sq_int_of_memLp hf)]

private lemma integrable_mulWeight_sq_iff {φ : ℝ[X]} {μ : Measure ℝ} {g : ℝ → ℝ} :
    Integrable (fun x ↦ g x ^ 2) (mulWeightMeasure μ φ) ↔
      Integrable (fun x ↦ (ENNReal.ofReal (φ.eval x)).toReal • g x ^ 2) μ := by
  rw [mulWeightMeasure_def, integrable_withDensity_iff_integrable_smul₀'
    φ.continuous.measurable.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]

private lemma curveOddPart_sq_pointwise_le (φ : ℝ[X]) (f : ℝ × ℝ → ℝ) (x : ℝ) :
    (ENNReal.ofReal (φ.eval x)).toReal • curveOddPart φ f x ^ 2 ≤
      (1 / 2 : ℝ) * (f (x, Real.sqrt (φ.eval x)) ^ 2 + f (x, -Real.sqrt (φ.eval x)) ^ 2) := by
  rw [smul_eq_mul, ENNReal.toReal_ofReal']
  rcases le_or_gt (φ.eval x) 0 with hle0 | hpos
  · simp only [curveOddPart_apply, Real.sqrt_eq_zero'.mpr hle0, mul_zero, div_zero,
      zero_pow two_ne_zero]; positivity
  · rw [max_eq_left hpos.le, curveOddPart_apply, div_pow, mul_pow, Real.sq_sqrt hpos.le,
      show φ.eval x * ((f (x, Real.sqrt (φ.eval x)) -
        f (x, -Real.sqrt (φ.eval x))) ^ 2 / (2 ^ 2 * φ.eval x)) =
        (f (x, Real.sqrt (φ.eval x)) - f (x, -Real.sqrt (φ.eval x))) ^ 2 / 4 by
        field_simp [hpos.ne']; ring]
    nlinarith [sq_nonneg (f (x, Real.sqrt (φ.eval x)) + f (x, -Real.sqrt (φ.eval x)))]

/-- If `f ∈ L²(curveMeasure φ μ)`, then `curveEvenPart φ f ∈ L²(μ)`. -/
theorem memLp_two_curveEvenPart {φ : ℝ[X]} {μ : Measure ℝ} {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (curveMeasure φ μ)) : MemLp (curveEvenPart φ f) 2 μ := by
  have hbr := memLp_curveMeasure_iff.mp hf
  rw [show curveEvenPart φ f = (2 : ℝ)⁻¹ •
      ((fun x ↦ f (x, Real.sqrt (φ.eval x))) + (fun x ↦ f (x, -Real.sqrt (φ.eval x)))) by
    ext x; simp [curveEvenPart_apply, div_eq_inv_mul]]
  exact (hbr.1.add hbr.2).const_smul (2 : ℝ)⁻¹

/-- `‖f_e‖²_{L²(μ)} ≤ (1 / 2) ‖f‖²_{L²(curveMeasure φ μ)}`. -/
theorem integral_curveEvenPart_sq_le {φ : ℝ[X]} {μ : Measure ℝ} {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (curveMeasure φ μ)) :
    ∫ x, curveEvenPart φ f x ^ 2 ∂μ ≤ (1 / 2 : ℝ) * ∫ z, f z ^ 2 ∂(curveMeasure φ μ) := by
  obtain ⟨h1, h2⟩ := branch_sq_integrable_of_memLp hf
  have hle := integral_mono (sq_int_of_memLp (memLp_two_curveEvenPart hf))
    ((h1.add h2).const_mul (1 / 2)) fun x ↦ by
      dsimp only [Pi.add_apply]; simp only [curveEvenPart_apply]
      nlinarith [sq_nonneg (f (x, Real.sqrt (φ.eval x)) - f (x, -Real.sqrt (φ.eval x)))]
  rw [integral_const_mul, integral_branch_sq_add hf] at hle; exact hle

/-- If `f ∈ L²(curveMeasure φ μ)`, then `curveOddPart φ f ∈ L²(mulWeightMeasure μ φ)`. -/
theorem memLp_two_curveOddPart {φ : ℝ[X]} {μ : Measure ℝ} {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (curveMeasure φ μ)) :
    MemLp (curveOddPart φ f) 2 (mulWeightMeasure μ φ) := by
  have hbr := memLp_curveMeasure_iff.mp hf
  obtain ⟨h1, h2⟩ := branch_sq_integrable_of_memLp hf
  have hmeas_μ : AEStronglyMeasurable (curveOddPart φ f) μ := by
    rw [curveOddPart_def]; simp_rw [div_eq_mul_inv]
    exact (hbr.1.aestronglyMeasurable.sub hbr.2.aestronglyMeasurable).mul
      ((continuous_const.mul (Real.continuous_sqrt.comp φ.continuous)).measurable.inv
        |>.aestronglyMeasurable)
  refine (memLp_two_iff_integrable_sq
    (hmeas_μ.mono_ac (mulWeightMeasure_def μ φ ▸ withDensity_absolutelyContinuous _ _))).2 ?_
  rw [integrable_mulWeight_sq_iff]
  refine ((h1.add h2).const_mul (1 / 2 : ℝ)).mono
    ((φ.continuous.measurable.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable).smul
      (hmeas_μ.pow 2)) (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul,
    abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)),
    abs_of_nonneg (mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
  simpa only [smul_eq_mul] using curveOddPart_sq_pointwise_le φ f x

/-- `‖f_o‖²_{L²(φ · μ)} ≤ (1 / 2) ‖f‖²_{L²(curveMeasure φ μ)}`. -/
theorem integral_curveOddPart_sq_le {φ : ℝ[X]} {μ : Measure ℝ} {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (curveMeasure φ μ)) :
    ∫ x, curveOddPart φ f x ^ 2 ∂(mulWeightMeasure μ φ) ≤
      (1 / 2 : ℝ) * ∫ z, f z ^ 2 ∂(curveMeasure φ μ) := by
  obtain ⟨h1, h2⟩ := branch_sq_integrable_of_memLp hf
  rw [mulWeightMeasure_def, integral_withDensity_eq_integral_toReal_smul
    φ.continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hle := integral_mono (integrable_mulWeight_sq_iff.mp
      (sq_int_of_memLp (memLp_two_curveOddPart hf))) ((h1.add h2).const_mul (1 / 2))
    (curveOddPart_sq_pointwise_le φ f)
  rw [integral_const_mul, integral_branch_sq_add hf] at hle; exact hle

private lemma memLp_two_sqrt_mul_of_memLp_mulWeightMeasure {φ : ℝ[X]} {μ : Measure ℝ}
    {g : ℝ → ℝ} (hg : MemLp g 2 (mulWeightMeasure μ φ)) :
    MemLp (fun x ↦ Real.sqrt (φ.eval x) * g x) 2 μ := by
  let A : Set ℝ := {x : ℝ | 0 < φ.eval x}
  have hAm : MeasurableSet A := measurableSet_lt measurable_const φ.continuous.measurable
  have hle : (μ.restrict A).withDensity (fun x ↦ ENNReal.ofReal (φ.eval x)) ≤
      mulWeightMeasure μ φ := by
    rw [mulWeightMeasure_def, ← restrict_withDensity hAm]; exact Measure.restrict_le_self
  have hac : μ.restrict A ≪ mulWeightMeasure μ φ :=
    (absolutelyContinuous_withDensity_ofReal φ.continuous.aemeasurable
      ((ae_restrict_iff' hAm).mpr (Filter.Eventually.of_forall fun _ hx ↦ hx))).trans
      hle.absolutelyContinuous
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.sqrt (φ.eval x) * g x) μ := by
    rw [← Measure.restrict_add_restrict_compl hAm (μ := μ)]
    refine ((Real.continuous_sqrt.comp φ.continuous).aestronglyMeasurable.mul
      (hg.aestronglyMeasurable.mono_ac hac)).add_measure (aestronglyMeasurable_zero.congr ?_)
    filter_upwards [ae_restrict_mem hAm.compl] with x hx
    simp [Real.sqrt_eq_zero'.mpr (not_lt.mp hx)]
  refine (memLp_two_iff_integrable_sq hmeas).2 ((integrable_mulWeight_sq_iff.mp
    (sq_int_of_memLp hg)).congr (Filter.Eventually.of_forall fun x ↦ ?_))
  dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal']
  rcases le_or_gt (φ.eval x) 0 with hle | hpos
  · rw [Real.sqrt_eq_zero'.mpr hle, zero_mul, zero_pow two_ne_zero, max_eq_right hle, zero_mul]
  · rw [max_eq_left hpos.le, mul_pow, Real.sq_sqrt hpos.le]

/-- **Pythagorean `L²` approximation identity**: squared error of `g_e(x) + y * g_o(x)` on
`curveMeasure φ μ` equals `2 ‖f_e - g_e‖²_{L²(μ)} + 2 ‖f_o - g_o‖²_{L²(φ · μ)}`. -/
theorem integral_sub_curveAdd_sq_eq {φ : ℝ[X]} {μ : Measure ℝ}
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {f : ℝ × ℝ → ℝ} {g_e g_o : ℝ → ℝ}
    (hf : MemLp f 2 (curveMeasure φ μ)) (hge : MemLp g_e 2 μ)
    (hgo : MemLp g_o 2 (mulWeightMeasure μ φ)) :
    ∫ z : ℝ × ℝ, (f z - (g_e z.1 + z.2 * g_o z.1)) ^ 2 ∂(curveMeasure φ μ) =
      2 * ∫ x, (curveEvenPart φ f x - g_e x) ^ 2 ∂μ +
        2 * ∫ x, (curveOddPart φ f x - g_o x) ^ 2 ∂(mulWeightMeasure μ φ) := by
  have hsqrt_go := memLp_two_sqrt_mul_of_memLp_mulWeightMeasure hgo
  have hadd_mem : MemLp (fun z : ℝ × ℝ ↦ g_e z.1 + z.2 * g_o z.1) 2 (curveMeasure φ μ) := by
    rw [memLp_curveMeasure_iff]; refine ⟨hge.add hsqrt_go, ?_⟩
    rw [show (fun x ↦ g_e x + (-Real.sqrt (φ.eval x)) * g_o x) =
      (g_e - fun x ↦ Real.sqrt (φ.eval x) * g_o x) by ext x; simp [Pi.sub_apply]; ring]
    exact hge.sub hsqrt_go
  have hdiff_int : Integrable (fun z : ℝ × ℝ ↦ (f z - (g_e z.1 + z.2 * g_o z.1)) ^ 2)
      (curveMeasure φ μ) := by simpa only [Pi.sub_apply] using sq_int_of_memLp (hf.sub hadd_mem)
  have hbr := integrable_curveMeasure_iff.mp hdiff_int
  have hfe_sub : Integrable (fun x ↦ 2 * (curveEvenPart φ f x - g_e x) ^ 2) μ := by
    simpa only [Pi.sub_apply] using
      (sq_int_of_memLp ((memLp_two_curveEvenPart hf).sub hge)).const_mul 2
  have hfo_sub : Integrable (fun x ↦ 2 * ((ENNReal.ofReal (φ.eval x)).toReal •
      (curveOddPart φ f x - g_o x) ^ 2)) μ := (integrable_mulWeight_sq_iff.mp (by
    simpa only [Pi.sub_apply] using
      sq_int_of_memLp ((memLp_two_curveOddPart hf).sub hgo))).const_mul 2
  rw [integral_curveMeasure hdiff_int, ← integral_add hbr.1 hbr.2, mulWeightMeasure_def,
    integral_withDensity_eq_integral_toReal_smul φ.continuous.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_const_mul, ← integral_const_mul, ← integral_add hfe_sub hfo_sub]
  refine integral_congr_ae ((ae_iff.mpr hsupp).mono fun x hx ↦ ?_)
  dsimp only [Pi.add_apply]; rw [smul_eq_mul, ENNReal.toReal_ofReal (mem_nonnegDomain_iff.mp hx)]
  exact sq_sub_curveAdd_eq_even_odd f g_e g_o hx

/-! ### Section 4: Positive Witnesses and Erratum / Sharpness Counterexamples -/

/-- **Erratum witness (`eq:ipd1` vs `eq:ipd2`)**: on `φ(x) = x^3` with `μ = e^{-x} dx` on `(0, ∞)`,
the Euclidean arc-length integral strictly exceeds `curveInner φ μ 1 1 = 2`. -/
theorem arcLength_ne_curveMeasure_witness :
    let φ : ℝ[X] := X ^ 3
    let μ : Measure ℝ := weightMeasure (Set.Ioi 0) (fun x ↦ Real.exp (-x))
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * Real.sqrt (1 + (9 / 4 : ℝ) * x)) (Set.Ioi 0) ∧
      curveInner φ μ 1 1 = 2 ∧
      curveInner φ μ 1 1 <
        2 * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * Real.sqrt (1 + (9 / 4 : ℝ) * x) := by
  intro φ μ
  have hint_exp : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
  have hint_xexp : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x)) (Set.Ioi 0) :=
    (integrableOn_poly_mul_laguerreWeight (α := 0) (by norm_num) X).congr_fun
      (fun x _ ↦ by simp only [Real.rpow_zero, one_mul, eval_X]) measurableSet_Ioi
  have hint_dom : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * (1 + (9 / 4 : ℝ) * x)) (Set.Ioi 0) :=
    (hint_exp.add (hint_xexp.const_mul (9 / 4 : ℝ))).congr_fun
      (fun x _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hint_arc : IntegrableOn
      (fun x : ℝ ↦ Real.exp (-x) * Real.sqrt (1 + (9 / 4 : ℝ) * x)) (Set.Ioi 0) := by
    refine hint_dom.mono' ((Real.continuous_exp.comp continuous_neg).mul (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
      (Real.exp_pos _).le
  have hval : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) = 1 := by
    simpa [neg_one_mul] using integral_exp_mul_Ioi (a := -1) (by norm_num) 0
  have hci : curveInner φ μ 1 1 = 2 := by
    rw [show (1 : CoordinateRing φ) = algebraMap ℝ[X] (CoordinateRing φ) 1 from rfl,
      curveInner_algebraMap_eq]
    dsimp only [μ]; rw [integral_weightMeasure (w := fun x ↦ Real.exp (-x))
      (Real.continuous_exp.comp continuous_neg).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]; simp [hval]
  have hpos_on : ∀ x ∈ Set.Ioi (0 : ℝ),
      0 < Real.exp (-x) * Real.sqrt (1 + (9 / 4 : ℝ) * x) - Real.exp (-x) := fun x (hx : 0 < x) ↦
    by have hrt : 1 < Real.sqrt (1 + (9 / 4 : ℝ) * x) := by rw [Real.lt_sqrt zero_le_one]; linarith
       linarith [mul_pos (Real.exp_pos (-x)) (sub_pos.mpr hrt)]
  have hdiff_pos : 0 < ∫ x in Set.Ioi (0 : ℝ),
      (Real.exp (-x) * Real.sqrt (1 + (9 / 4 : ℝ) * x) - Real.exp (-x)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun x hx ↦ (hpos_on x hx).le)) (hint_arc.sub hint_exp)]
    exact (isOpen_Ioi.measure_pos volume ⟨1, zero_lt_one⟩).trans_le
      (measure_mono fun x hx ↦ ⟨Function.mem_support.mpr (hpos_on x hx).ne', hx⟩)
  rw [integral_sub hint_arc hint_exp, hval] at hdiff_pos; exact ⟨hint_arc, hci, by linarith⟩

private lemma laguerre_zero_measure_eq :
    weightMeasure (Set.Ioi (0 : ℝ)) (fun x ↦ Real.exp (-x)) =
      weightMeasure (Set.Ioi (0 : ℝ)) (fun x ↦ x ^ (0 : ℝ) * Real.exp (-x)) := by
  simp [Real.rpow_zero]

/-- **Laguerre cubic positive witness**: on `φ = X^3` and `μ = e^{-x} dx` on `(0, ∞)`,
`curveInner φ μ` is positive definite on `CoordinateRing φ` and `curveInner φ μ (y φ) (y φ) = 12`.
-/
theorem curveInner_pos_laguerre_witness :
    let φ : ℝ[X] := X ^ 3
    let μ : Measure ℝ := weightMeasure (Set.Ioi 0) (fun x ↦ Real.exp (-x))
    HasFiniteMoments μ ∧ μ (nonnegDomain φ)ᶜ = 0 ∧
      (∀ f : CoordinateRing φ, f ≠ 0 → 0 < curveInner φ μ f f) ∧
      curveInner φ μ (y φ) (y φ) = 12 := by
  intro φ μ
  have hO₁ : IsOrthogonalPolyMeasure μ (genLaguerre ℝ 0)
      (fun n ↦ Real.Gamma ((0 : ℝ) + n + 1) / (Nat.factorial n : ℝ)) := by
    rw [show μ = _ from laguerre_zero_measure_eq]
    exact isOrthogonalPolyMeasure_laguerre (α := 0) (by norm_num)
  have hsupp : μ (nonnegDomain φ)ᶜ = 0 := weightMeasure_compl_eq_zero measurableSet_Ioi
    (fun x (hx : 0 < x) ↦ by rw [mem_nonnegDomain_iff]; simp [φ, eval_pow, eval_X, hx.le]) _
  have hw_eq : mulWeightMeasure μ φ =
      weightMeasure (Set.Ioi (0 : ℝ)) (fun x ↦ x ^ (3 : ℝ) * Real.exp (-x)) := by
    have hm1 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x))) :=
      (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
    rw [mulWeightMeasure_def]; dsimp only [μ]
    rw [weightMeasure_def, weightMeasure_def, ← withDensity_mul (volume.restrict (Set.Ioi 0)) hm1
      φ.continuous.measurable.ennreal_ofReal]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; rw [show (x : ℝ) ^ (3 : ℝ) = x ^ (3 : ℕ) from Real.rpow_natCast x 3]
    simp only [φ, eval_pow, eval_X]; ring
  have hO₂ : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) (genLaguerre ℝ 3)
      (fun n ↦ Real.Gamma ((3 : ℝ) + n + 1) / (Nat.factorial n : ℝ)) := by
    rw [hw_eq]; exact isOrthogonalPolyMeasure_laguerre (α := 3) (by norm_num)
  have hφ_ne : φ ≠ 0 := pow_ne_zero 3 X_ne_zero
  have hyy : curveInner φ μ (y φ) (y φ) = 12 := by
    have hq0 : genLaguerre ℝ 3 0 = 1 := by simp
    rw [show y φ = algebraMap ℝ[X] (CoordinateRing φ) (genLaguerre ℝ 3 0) * y φ by
        rw [hq0, map_one, one_mul],
      curveInner_algebraMap_mul_y_eq hsupp, hO₂.integral_mul_eq 0 0]
    simp only [↓reduceIte, Nat.cast_zero, add_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [show (3 : ℝ) + 1 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  exact ⟨hO₁.hasFiniteMoments, hsupp,
    fun _ hf ↦ curveInner_self_pos hφ_ne hO₁.hasFiniteMoments hsupp
      (fun _ hq ↦ hO₁.integral_sq_pos hq) hf, hyy⟩

private lemma hasFiniteMoments_weight_one_Icc_of_sub {A B : ℝ} {s : Set ℝ}
    (hs : s ⊆ Set.Icc A B) : HasFiniteMoments (weightMeasure s (fun _ ↦ 1)) :=
  hasFiniteMoments_iff.mpr fun n ↦ by
    rw [integrable_weightMeasure_iff aemeasurable_const
      (Filter.Eventually.of_forall fun _ ↦ zero_le_one)]
    exact ((continuous_const.mul (continuous_pow n)).integrableOn_Icc (μ := volume)).mono_set hs

private lemma integral_sq_pos_of_Ioo_subset {A B : ℝ} {s : Set ℝ} (hAB : A < B)
    (hs_sub : Set.Ioo A B ⊆ s) (hs_Icc : s ⊆ Set.Icc A B) :
    ∀ q : ℝ[X], q ≠ 0 → 0 < ∫ x, q.eval x ^ 2 ∂(weightMeasure s (fun _ ↦ 1)) := by
  intro q hq
  rw [integral_weightMeasure aemeasurable_const (Filter.Eventually.of_forall fun _ ↦ zero_le_one)]
  obtain ⟨c, hc_mem, hc_not_root⟩ :=
    ((Set.Ioo_infinite hAB).sdiff q.roots.toFinset.finite_toSet).nonempty
  have hqc : q.eval c ≠ 0 :=
    fun h0 ↦ hc_not_root (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr h0))
  have hint : IntegrableOn (fun x ↦ (1 : ℝ) * q.eval x ^ 2) s volume :=
    ((continuous_const.mul (q.continuous.pow 2)).integrableOn_Icc (μ := volume)).mono_set hs_Icc
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ mul_nonneg zero_le_one (sq_nonneg _)) hint]
  have hU : IsOpen (Set.Ioo A B ∩ (fun x ↦ (1 : ℝ) * q.eval x ^ 2) ⁻¹' Set.Ioi 0) :=
    (continuous_const.mul (q.continuous.pow 2)).continuousOn.isOpen_inter_preimage
      isOpen_Ioo isOpen_Ioi
  exact (hU.measure_pos volume ⟨c, hc_mem, by simp [sq_pos_of_ne_zero hqc]⟩).trans_le
    (measure_mono fun _ hx ↦ ⟨Function.mem_support.mpr (ne_of_gt hx.2), hs_sub hx.1⟩)

/-- **Sharpness witness for `μ (nonnegDomain φ)ᶜ = 0`**: on `φ = X^3` and `μ = 1_{(-2, -1)} dx`,
`y φ ≠ 0` yet `curveInner φ μ (y φ) (y φ) = 0`. -/
theorem not_curveInner_self_pos_of_neg_support :
    let φ : ℝ[X] := X ^ 3
    let μ : Measure ℝ := weightMeasure (Set.Ioo (-2 : ℝ) (-1)) (fun _ ↦ 1)
    φ.natDegree = 3 ∧ HasFiniteMoments μ ∧ (∀ q : ℝ[X], q ≠ 0 → 0 < ∫ x, q.eval x ^ 2 ∂μ) ∧
      μ (nonnegDomain φ)ᶜ ≠ 0 ∧ y φ ≠ (0 : CoordinateRing φ) ∧
      curveInner φ μ (y φ) (y φ) = 0 := by
  intro φ μ
  have hy_ne : y φ ≠ (0 : CoordinateRing φ) := fun h0 ↦ by
    have h1 := congrArg (oddPart φ) h0; rw [oddPart_y, map_zero] at h1; exact one_ne_zero h1
  have hcompl_ne : μ (nonnegDomain φ)ᶜ ≠ 0 := by
    have hsub : Set.Ioo (-2 : ℝ) (-1) ⊆ (nonnegDomain φ)ᶜ := fun x hx hmem ↦ by
      rw [mem_nonnegDomain_iff, show φ.eval x = x ^ 3 by simp [φ, eval_pow, eval_X]] at hmem
      have hneg : x ^ 3 < 0 := Odd.pow_neg (n := 3) (by decide) (by linarith [hx.2]); linarith
    have hmeas_pos : 0 < μ (Set.Ioo (-2 : ℝ) (-1)) := by
      dsimp only [μ]; rw [weightMeasure_def, withDensity_apply _ measurableSet_Ioo,
        setLIntegral_const]; simp [ENNReal.ofReal_one]
    exact fun h0 ↦ hmeas_pos.ne' (measure_mono_null hsub h0)
  have hci : curveInner φ μ (y φ) (y φ) = 0 := by
    have hae_le : ∀ᵐ x ∂μ, φ.eval x ≤ 0 :=
      (ae_iff.mpr (weightMeasure_compl_eq_zero measurableSet_Ioo Set.Subset.rfl _)).mono
        fun x hx ↦ by simp only [φ, eval_pow, eval_X]; exact (Odd.pow_neg (n := 3) (by decide)
          (by linarith [hx.2])).le
    have hae_zero : (fun x : ℝ ↦ Real.sqrt (φ.eval x) * Real.sqrt (φ.eval x)) =ᵐ[μ] 0 :=
      hae_le.mono fun x hx ↦ by simp [Real.sqrt_eq_zero'.mpr hx]
    have hint_cm : Integrable (fun pt : ℝ × ℝ ↦ curveEval φ (y φ) pt * curveEval φ (y φ) pt)
        (curveMeasure φ μ) := by
      rw [integrable_curveMeasure_iff]; simp only [curveEval_y, neg_mul, mul_neg, neg_neg]
      exact ⟨(integrable_zero _ _ _).congr hae_zero.symm,
        (integrable_zero _ _ _).congr hae_zero.symm⟩
    rw [curveInner_def, integral_curveMeasure hint_cm]
    simp only [curveEval_y, neg_mul, mul_neg, neg_neg, integral_congr_ae hae_zero]; simp
  exact ⟨natDegree_X_pow 3, hasFiniteMoments_weight_one_Icc_of_sub Set.Ioo_subset_Icc_self,
    integral_sq_pos_of_Ioo_subset (by norm_num : (-2 : ℝ) < -1) Set.Subset.rfl
      Set.Ioo_subset_Icc_self, hcompl_ne, hy_ne, hci⟩

/-- **Sharpness witness for `φ ≠ 0`**: on `φ = 0` and `μ = e^{-x} dx` on `(0, ∞)`, `y 0 ≠ 0` yet
`curveInner 0 μ (y 0) (y 0) = 0`. -/
theorem not_curveInner_self_pos_of_zero_poly :
    let μ : Measure ℝ := weightMeasure (Set.Ioi 0) (fun x ↦ Real.exp (-x))
    HasFiniteMoments μ ∧ μ (nonnegDomain (0 : ℝ[X]))ᶜ = 0 ∧
      (∀ q : ℝ[X], q ≠ 0 → 0 < ∫ x, q.eval x ^ 2 ∂μ) ∧
      y (0 : ℝ[X]) ≠ 0 ∧ curveInner (0 : ℝ[X]) μ (y 0) (y 0) = 0 := by
  intro μ
  have hO := isOrthogonalPolyMeasure_laguerre (α := 0) (by norm_num)
  rw [← laguerre_zero_measure_eq] at hO
  have hy_ne : y (0 : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (oddPart (0 : ℝ[X])) h0
    rw [oddPart_y, map_zero] at h1; exact one_ne_zero h1
  have hsupp : μ (nonnegDomain (0 : ℝ[X]))ᶜ = 0 := by
    have hdom : nonnegDomain (0 : ℝ[X]) = Set.univ := by ext x; simp [mem_nonnegDomain_iff]
    simp [hdom]
  have hci : curveInner (0 : ℝ[X]) μ (y 0) (y 0) = 0 := by
    rw [show y (0 : ℝ[X]) = algebraMap ℝ[X] (CoordinateRing (0 : ℝ[X])) 1 * y 0 by simp,
      curveInner_algebraMap_mul_y_eq hsupp, mulWeightMeasure_def]; simp
  exact ⟨hO.hasFiniteMoments, hsupp, fun _ hq ↦ hO.integral_sq_pos hq, hy_ne, hci⟩

end Papers.arxiv_2011_10884
