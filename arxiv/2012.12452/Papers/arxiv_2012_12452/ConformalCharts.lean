module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangqin Zhang, Yisong Yang, "Yang–Mills
   monopoles in extremal Reissner–Nordström black hole metric", arXiv:2012.12452,
   https://arxiv.org/abs/2012.12452, DOI: https://doi.org/10.1063/5.0046290. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Papers.arxiv_2012_12452.Spacetime

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Exterior and Interior Conformal Charts for Extremal Reissner–Nordström Spacetime

Exterior (`r > M ↔ x ∈ ℝ`) and interior (`0 < r < M ↔ x < 0`) conformal coordinate
transformations, conformal factors `Ω(x)`, `C(x) = cosh(x / 2)`, and `S(x) = sinh(x / 2)`,
conformal weight integrals, Jacobians, and exact metric pullback identities under standard Lean
axioms.

## Main declarations
`extOmega`, `extC`, `extC_eq_one_iff`, `hasDerivAt_inv_extC_sq`, `setIntegral_Ioi_inv_extC_sq`,
`integrable_inv_extC_sq`, `integral_inv_extC_sq`, `extToRN`, `extFromRN`, `extToRN_midway_one`,
`extFromRN_schwarzschild_one`, `extMetric`, `extInvMetric`, `det_extMetric`,
`sqrt_abs_det_extMetric`, `extToRNJacobian`, `extToRN_pullback_ernMetric`, `intOmega`, `intS`,
`hasDerivAt_inv_intS_sq`, `intToRN`, `intFromRN`, `intMetric`, `intInvMetric`, `det_intMetric`,
`sqrt_abs_det_intMetric`, `intToRNJacobian`, `intToRN_pullback_ernMetric`.

## Source correspondence & errata
`black-hole-ym.tex` (`arXiv:2012.12452`): `\label{xx2.5}`,
`\label{xx2.6}`, `(2.6)` (`r_s = 2M`), `\label{xx2.17}`, `\label{x2.16}`, `\label{x2.17}`.
Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2012_12452

open scoped BigOperators Matrix Topology

/-! ### Private matrix and Fréchet helpers -/
private theorem diag4_isSymm' (d : Fin 4 → ℝ) : (Matrix.diagonal d).IsSymm :=
  Matrix.diagonal_transpose d

private theorem diag4_mul_inv' (a b c d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) :
    Matrix.diagonal ![-a, b, c, d] * Matrix.diagonal ![-(a⁻¹), b⁻¹, c⁻¹, d⁻¹] = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr; ext i
  fin_cases i <;> simp [ha, hb, hc, hd]

private theorem diag4_inv_comm' {A B : Matrix (Fin 4) (Fin 4) ℝ} (hAB : A * B = 1)
    (hA : A.IsSymm) (hB : B.IsSymm) : B * A = 1 := by
  have h := congrArg Matrix.transpose hAB
  rwa [Matrix.transpose_mul, Matrix.transpose_one, hA.eq, hB.eq] at h

private theorem diag4_conj_eq' {a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ}
    (h0 : a0 * b0 * a0 = c0) (h1 : a1 * b1 * a1 = c1)
    (h2 : a2 * b2 * a2 = c2) (h3 : a3 * b3 * a3 = c3) :
    (Matrix.diagonal ![a0, a1, a2, a3]).transpose * Matrix.diagonal ![b0, b1, b2, b3] *
      Matrix.diagonal ![a0, a1, a2, a3] = Matrix.diagonal ![c0, c1, c2, c3] := by
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr; ext i; fin_cases i <;> simp [h0, h1, h2, h3]

private theorem hasFDerivAt_diag4 {g0 g1 g2 g3 : ℝ → ℝ} {d0 d1 d2 d3 : ℝ} {y : Fin 4 → ℝ}
    (h0 : HasDerivAt g0 d0 (y 0)) (h1 : HasDerivAt g1 d1 (y 1))
    (h2 : HasDerivAt g2 d2 (y 2)) (h3 : HasDerivAt g3 d3 (y 3)) :
    HasFDerivAt (fun z : Fin 4 → ℝ ↦ ![g0 (z 0), g1 (z 1), g2 (z 2), g3 (z 3)])
      (Matrix.toLin' (Matrix.diagonal ![d0, d1, d2, d3])).toContinuousLinearMap y := by
  rw [hasFDerivAt_pi']; intro i
  let L := (Matrix.toLin' (Matrix.diagonal ![d0, d1, d2, d3])).toContinuousLinearMap
  have hc : ∀ {g : ℝ → ℝ} {d : ℝ} (j : Fin 4), HasDerivAt g d (y j) →
      ![d0, d1, d2, d3] j = d →
      HasFDerivAt (fun z : Fin 4 → ℝ ↦ g (z j))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).comp L) y :=
    fun j hg hj ↦ (hg.comp_hasFDerivAt y
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).hasFDerivAt).congr_fderiv
      (by ext v; simp [L, Matrix.toLin'_apply, Matrix.mulVec_diagonal, ← hj])
  fin_cases i <;>
    [exact hc 0 h0 rfl; exact hc 1 h1 rfl; exact hc 2 h2 rfl; exact hc 3 h3 rfl]

/-! ### 1. Exterior Conformal Chart (`r > M ↔ x ∈ ℝ`) -/
section ExteriorChart
/-- Exterior conformal factor `Ω(x) = 16 M² / (1 + exp(-x))²`. -/
noncomputable def extOmega (M x : ℝ) : ℝ := 16 * M ^ 2 / (1 + Real.exp (-x)) ^ 2
theorem extOmega_def (M x : ℝ) : extOmega M x = 16 * M ^ 2 / (1 + Real.exp (-x)) ^ 2 := by rfl

/-- Strict positivity of `extOmega M x` for `M ≠ 0`. -/
theorem extOmega_pos {M : ℝ} (hM : M ≠ 0) (x : ℝ) : 0 < extOmega M x := by
  rw [extOmega_def]; positivity

/-- Exterior conformal weight `C(x) = cosh(x / 2)`. -/
noncomputable def extC (x : ℝ) : ℝ := Real.cosh (x / 2)
theorem extC_def (x : ℝ) : extC x = Real.cosh (x / 2) := by rfl
@[simp] theorem extC_zero : extC 0 = 1 := by simp [extC_def]

/-- Evenness of `extC` under negation. -/
theorem extC_neg (x : ℝ) : extC (-x) = extC x := by simp [extC_def, neg_div]

/-- Strict positivity of `extC` everywhere on `ℝ`. -/
theorem extC_pos (x : ℝ) : 0 < extC x := by rw [extC_def]; exact Real.cosh_pos _

/-- Global lower bound `1 ≤ extC x` on `ℝ`. -/
theorem one_le_extC (x : ℝ) : 1 ≤ extC x := by rw [extC_def]; exact Real.one_le_cosh _

/-- Strict lower bound `1 < extC x` for `x ≠ 0`. -/
theorem one_lt_extC {x : ℝ} (hx : x ≠ 0) : 1 < extC x := by
  rw [extC_def, Real.one_lt_cosh]; exact div_ne_zero hx two_ne_zero

/-- Unique global minimum characterization `extC x = 1 ↔ x = 0`. -/
@[simp] theorem extC_eq_one_iff {x : ℝ} : extC x = 1 ↔ x = 0 := by
  constructor
  · intro h; by_contra hx; exact (one_lt_extC hx).ne' h
  · rintro rfl; exact extC_zero

/-- Exponential upper bound `(extC x ^ 2)⁻¹ ≤ 4 * Real.exp (-|x|)` for all `x : ℝ`. -/
theorem inv_extC_sq_le_four_mul_exp_neg_abs (x : ℝ) :
    (extC x ^ 2)⁻¹ ≤ 4 * Real.exp (-|x|) := by
  have hle : Real.exp (|x| / 2) ≤ 2 * extC x := by
    rw [extC_def, Real.cosh_eq]
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-(x / 2))]
    · rw [abs_of_neg hx, neg_div]; linarith [Real.exp_pos (x / 2)]
  have hsq : Real.exp |x| ≤ 4 * extC x ^ 2 := by
    have h1 := sq_le_sq' (by linarith [Real.exp_pos (|x| / 2)]) hle
    have h2 : Real.exp (|x| / 2) ^ 2 = Real.exp |x| := by
      rw [sq, ← Real.exp_add, add_halves]
    linarith
  rw [Real.exp_neg]
  have hc2 : 0 < extC x ^ 2 := sq_pos_of_pos (extC_pos x)
  have he : 0 < Real.exp |x| := Real.exp_pos |x|
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hc2 he]
  linarith

/-- Arbitrary smoothness of `extC` on `ℝ`. -/
theorem contDiff_extC {n : WithTop ℕ∞} : ContDiff ℝ n extC := by
  rw [show extC = fun x ↦ Real.cosh (x / 2) from funext extC_def]
  exact Real.contDiff_cosh.comp (contDiff_id.div_const 2)

/-- Derivative of `extC` at any `x : ℝ`. -/
theorem hasDerivAt_extC (x : ℝ) : HasDerivAt extC (Real.sinh (x / 2) / 2) x := by
  have h0 := ((Real.hasDerivAt_cosh (x / 2)).comp x ((hasDerivAt_id' x).div_const 2)).congr_deriv
    (by ring : Real.sinh (x / 2) * (1 / 2) = Real.sinh (x / 2) / 2)
  exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    dsimp; rw [extC_def, div_eq_mul_inv])

/-- Global derivative function of `extC`. -/
theorem deriv_extC : deriv extC = fun x ↦ Real.sinh (x / 2) / 2 :=
  funext fun x ↦ (hasDerivAt_extC x).deriv

/-- Derivative of `y ↦ (extC y ^ 2)⁻¹` at any `x : ℝ`. -/
theorem hasDerivAt_inv_extC_sq (x : ℝ) :
    HasDerivAt (fun y ↦ (extC y ^ 2)⁻¹) (-Real.tanh (x / 2) / extC x ^ 2) x := by
  refine (((hasDerivAt_extC x).fun_pow 2).fun_inv
    (pow_ne_zero 2 (extC_pos x).ne')).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh, extC_def]; field_simp [(Real.cosh_pos (x / 2)).ne']; ring

private theorem hasDerivAt_two_tanh_half (x : ℝ) :
    HasDerivAt (fun y ↦ 2 * Real.sinh (y / 2) / Real.cosh (y / 2)) (extC x ^ 2)⁻¹ x := by
  have hs0 := (((Real.hasDerivAt_sinh (x / 2)).comp x
    ((hasDerivAt_id' x).div_const 2)).const_mul 2).congr_deriv
    (by ring : 2 * (Real.cosh (x / 2) * (1 / 2)) = Real.cosh (x / 2))
  have hs : HasDerivAt (fun y ↦ 2 * Real.sinh (y / 2)) (Real.cosh (x / 2)) x :=
    hs0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hc : HasDerivAt (fun y ↦ Real.cosh (y / 2)) (Real.sinh (x / 2) / 2) x :=
    (hasDerivAt_extC x).congr_of_eventuallyEq (Filter.Eventually.of_forall extC_def)
  have hcos := Real.cosh_pos (x / 2)
  refine (hs.fun_div hc hcos.ne').congr_deriv ?_
  have hch : Real.cosh (x / 2) ^ 2 = 1 + Real.sinh (x / 2) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (x / 2)]
  rw [extC_def]; field_simp [hcos.ne']; rw [hch]; ring

private theorem tendsto_two_tanh_half_atTop :
    Filter.Tendsto (fun y : ℝ ↦ 2 * Real.sinh (y / 2) / Real.cosh (y / 2))
      Filter.atTop (𝓝 2) := by
  have heq : ∀ y : ℝ, 2 * Real.sinh (y / 2) / Real.cosh (y / 2) =
      2 * (1 - Real.exp (-y)) / (1 + Real.exp (-y)) := fun y ↦ by
    rw [Real.sinh_eq, Real.cosh_eq,
      show Real.exp (-(y / 2)) = Real.exp (y / 2) * Real.exp (-y) by
        rw [← Real.exp_add]; ring_nf]
    field_simp [(Real.exp_pos (y / 2)).ne']
  simp_rw [heq]
  have hlim : Filter.Tendsto (fun y : ℝ ↦ Real.exp (-y)) Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  simpa [Pi.div_def] using ((tendsto_const_nhds (x := (2 : ℝ))).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add hlim) (by norm_num)

/-- Half-line integral `∫ x in (0, ∞), C(x)⁻² = 2`. -/
theorem setIntegral_Ioi_inv_extC_sq : ∫ x in Set.Ioi (0 : ℝ), (extC x ^ 2)⁻¹ = 2 := by
  simpa using MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0)
    (fun x _ ↦ hasDerivAt_two_tanh_half x)
    (fun x _ ↦ inv_nonneg.mpr (sq_nonneg _)) tendsto_two_tanh_half_atTop

/-- Integrability of `C(x)⁻²` over all of `ℝ`. -/
theorem integrable_inv_extC_sq : MeasureTheory.Integrable (fun x : ℝ ↦ (extC x ^ 2)⁻¹) := by
  have hIoi : MeasureTheory.IntegrableOn (fun x : ℝ ↦ (extC x ^ 2)⁻¹) (Set.Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hasDerivAt_two_tanh_half x)
      (fun x _ ↦ inv_nonneg.mpr (sq_nonneg _)) tendsto_two_tanh_half_atTop
  have hIic : MeasureTheory.IntegrableOn (fun x : ℝ ↦ (extC x ^ 2)⁻¹) (Set.Iic 0) := by
    have hmp := (MeasureTheory.Measure.measurePreserving_neg
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ioi 0)
      (f := fun x : ℝ ↦ (extC x ^ 2)⁻¹)
    have hneg : MeasureTheory.IntegrableOn (fun x : ℝ ↦ (extC (-x) ^ 2)⁻¹) (Set.Iio 0) := by
      rw [← (by ext x; simp : (⇑(MeasurableEquiv.neg ℝ) ⁻¹' Set.Ioi (0 : ℝ)) = Set.Iio 0)]
      exact hmp.mpr hIoi
    exact (hneg.congr_fun (fun x _ ↦ by simp [extC_neg]) measurableSet_Iio).congr_set_ae
      MeasureTheory.Iio_ae_eq_Iic.symm
  rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- Full-line integral `∫ x : ℝ, C(x)⁻² = 4`. -/
theorem integral_inv_extC_sq : ∫ x : ℝ, (extC x ^ 2)⁻¹ = 4 := by
  have hbot : Filter.Tendsto (fun y : ℝ ↦ 2 * Real.sinh (y / 2) / Real.cosh (y / 2))
      Filter.atBot (𝓝 (-2)) := by
    rw [show (fun y : ℝ ↦ 2 * Real.sinh (y / 2) / Real.cosh (y / 2)) = fun y ↦
      -(2 * Real.sinh (-y / 2) / Real.cosh (-y / 2)) by
      ext y; simp [neg_div, Real.sinh_neg, Real.cosh_neg]]
    exact (tendsto_two_tanh_half_atTop.comp Filter.tendsto_neg_atBot_atTop).neg
  linarith [MeasureTheory.integral_of_hasDerivAt_of_tendsto (fun x ↦ hasDerivAt_two_tanh_half x)
    integrable_inv_extC_sq hbot tendsto_two_tanh_half_atTop]

/-- Exterior conformal chart map `(τ, x, θ, φ) ↦ (4M τ, M (1 + exp x), θ, φ)`. -/
noncomputable def extToRN (M : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![4 * M * y 0, M * (1 + Real.exp (y 1)), y 2, y 3]
theorem extToRN_def (M : ℝ) (y : Fin 4 → ℝ) :
    extToRN M y = ![4 * M * y 0, M * (1 + Real.exp (y 1)), y 2, y 3] := by rfl
@[simp, grind =] theorem extToRN_zero {M y} : extToRN M y 0 = 4 * M * y 0 := by rfl
@[simp, grind =] theorem extToRN_one {M y} : extToRN M y 1 = M * (1 + Real.exp (y 1)) := by rfl
@[simp, grind =] theorem extToRN_two {M y} : extToRN M y 2 = y 2 := by rfl
@[simp, grind =] theorem extToRN_three {M y} : extToRN M y 3 = y 3 := by rfl

/-- Inverse exterior conformal chart `(t, r, θ, φ) ↦ (t / (4M), log (r / M - 1), θ, φ)`. -/
noncomputable def extFromRN (M : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0 / (4 * M), Real.log (x 1 / M - 1), x 2, x 3]
theorem extFromRN_def (M : ℝ) (x : Fin 4 → ℝ) :
    extFromRN M x = ![x 0 / (4 * M), Real.log (x 1 / M - 1), x 2, x 3] := by rfl
@[simp, grind =] theorem extFromRN_zero {M x} : extFromRN M x 0 = x 0 / (4 * M) := by rfl
@[simp, grind =] theorem extFromRN_one {M x} :
    extFromRN M x 1 = Real.log (x 1 / M - 1) := by rfl
@[simp, grind =] theorem extFromRN_two {M x} : extFromRN M x 2 = x 2 := by rfl
@[simp, grind =] theorem extFromRN_three {M x} : extFromRN M x 3 = x 3 := by rfl

/-- Left-inverse identity `extFromRN M (extToRN M y) = y` for `0 < M`. -/
theorem extFromRN_extToRN {M : ℝ} (hM : 0 < M) (y : Fin 4 → ℝ) :
    extFromRN M (extToRN M y) = y := by
  ext i; fin_cases i <;> simp [hM.ne', mul_div_cancel_left₀]

/-- Right-inverse identity `extToRN M (extFromRN M x) = x` for `0 < M` and `M < x 1`. -/
theorem extToRN_extFromRN {M : ℝ} (hM : 0 < M) {x : Fin 4 → ℝ} (hx : M < x 1) :
    extToRN M (extFromRN M x) = x := by
  have hpos : 0 < x 1 / M - 1 := sub_pos.mpr ((one_lt_div hM).mpr hx)
  ext i; fin_cases i <;> simp [mul_div_cancel₀ _ (mul_ne_zero four_ne_zero hM.ne'),
    Real.exp_log hpos]; field_simp [hM.ne']

/-- Radial coordinate of `extToRN M` at `x = 0` equals the Schwarzschild radius `2M`. -/
theorem extToRN_midway_one (M τ θ φ : ℝ) : extToRN M ![τ, 0, θ, φ] 1 = 2 * M := by
  simp [Real.exp_zero]; ring

/-- Conformal coordinate of `extFromRN M` at `r = 2M` equals `0` for `0 < M`. -/
theorem extFromRN_schwarzschild_one {M : ℝ} (hM : 0 < M) (t θ φ : ℝ) :
    extFromRN M ![t, 2 * M, θ, φ] 1 = 0 := by
  have h1 : 2 * M / M - 1 = 1 := by field_simp [hM.ne']; ring
  rw [extFromRN_one]; simp [h1]

/-- Exterior conformal metric matrix `g^{(ext)}_{μν}`. -/
noncomputable def extMetric (M : ℝ) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-extOmega M (y 1), extOmega M (y 1) * extC (y 1) ^ 4,
    extOmega M (y 1) * extC (y 1) ^ 4,
    extOmega M (y 1) * extC (y 1) ^ 4 * Real.sin (y 2) ^ 2]
theorem extMetric_def (M : ℝ) (y : Fin 4 → ℝ) : extMetric M y = Matrix.diagonal
    ![-extOmega M (y 1), extOmega M (y 1) * extC (y 1) ^ 4, extOmega M (y 1) * extC (y 1) ^ 4,
      extOmega M (y 1) * extC (y 1) ^ 4 * Real.sin (y 2) ^ 2] := by rfl
@[simp, grind =] theorem extMetric_00 {M y} : extMetric M y 0 0 = -extOmega M (y 1) := by rfl
@[simp, grind =] theorem extMetric_11 {M y} :
    extMetric M y 1 1 = extOmega M (y 1) * extC (y 1) ^ 4 := by rfl
@[simp, grind =] theorem extMetric_22 {M y} :
    extMetric M y 2 2 = extOmega M (y 1) * extC (y 1) ^ 4 := by rfl
@[simp, grind =] theorem extMetric_33 {M y} :
    extMetric M y 3 3 = extOmega M (y 1) * extC (y 1) ^ 4 * Real.sin (y 2) ^ 2 := by rfl
@[simp, grind =] theorem extMetric_apply_of_ne {M y} {i j : Fin 4} (h : i ≠ j) :
    extMetric M y i j = 0 := Matrix.diagonal_apply_ne _ h

/-- Exterior conformal inverse metric matrix `g_{(ext)}^{μν}`. -/
noncomputable def extInvMetric (M : ℝ) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(extOmega M (y 1))⁻¹, (extOmega M (y 1) * extC (y 1) ^ 4)⁻¹,
    (extOmega M (y 1) * extC (y 1) ^ 4)⁻¹,
    (extOmega M (y 1) * extC (y 1) ^ 4 * Real.sin (y 2) ^ 2)⁻¹]
theorem extInvMetric_def (M : ℝ) (y : Fin 4 → ℝ) : extInvMetric M y = Matrix.diagonal
    ![-(extOmega M (y 1))⁻¹, (extOmega M (y 1) * extC (y 1) ^ 4)⁻¹,
      (extOmega M (y 1) * extC (y 1) ^ 4)⁻¹,
      (extOmega M (y 1) * extC (y 1) ^ 4 * Real.sin (y 2) ^ 2)⁻¹] := by rfl
@[simp, grind =] theorem extInvMetric_00 {M y} :
    extInvMetric M y 0 0 = -(extOmega M (y 1))⁻¹ := by rfl
@[simp, grind =] theorem extInvMetric_11 {M y} :
    extInvMetric M y 1 1 = (extOmega M (y 1) * extC (y 1) ^ 4)⁻¹ := by rfl
@[simp, grind =] theorem extInvMetric_22 {M y} :
    extInvMetric M y 2 2 = (extOmega M (y 1) * extC (y 1) ^ 4)⁻¹ := by rfl
@[simp, grind =] theorem extInvMetric_33 {M y} :
    extInvMetric M y 3 3 = (extOmega M (y 1) * extC (y 1) ^ 4 * Real.sin (y 2) ^ 2)⁻¹ := by rfl
@[simp, grind =] theorem extInvMetric_apply_of_ne {M y} {i j : Fin 4} (h : i ≠ j) :
    extInvMetric M y i j = 0 := Matrix.diagonal_apply_ne _ h

/-- Determinant of the exterior conformal metric `extMetric M y`. -/
theorem det_extMetric (M : ℝ) (y : Fin 4 → ℝ) :
    (extMetric M y).det = -(extOmega M (y 1) ^ 4 * extC (y 1) ^ 12 * Real.sin (y 2) ^ 2) := by
  rw [extMetric_def, Matrix.det_diagonal]; simp [Fin.prod_univ_four]; ring

/-- Volume density `√|det(extMetric M y)|` in exterior conformal coordinates for `0 ≤ M`. -/
theorem sqrt_abs_det_extMetric {M : ℝ} (hM : 0 ≤ M) (y : Fin 4 → ℝ) :
    Real.sqrt |(extMetric M y).det| =
      extOmega M (y 1) ^ 2 * extC (y 1) ^ 6 * |Real.sin (y 2)| := by
  have hOm : 0 ≤ extOmega M (y 1) := by
    rw [extOmega_def]
    exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hM 2)) (sq_nonneg _)
  have hOm2 : 0 ≤ extOmega M (y 1) ^ 2 := pow_nonneg hOm 2
  have hOm4 : 0 ≤ extOmega M (y 1) ^ 4 := pow_nonneg hOm 4
  have hC6 : 0 ≤ extC (y 1) ^ 6 := pow_nonneg (extC_pos (y 1)).le 6
  have hnonneg : 0 ≤ extOmega M (y 1) ^ 2 * extC (y 1) ^ 6 * |Real.sin (y 2)| :=
    mul_nonneg (mul_nonneg hOm2 hC6) (abs_nonneg _)
  rw [det_extMetric, abs_neg,
    abs_of_nonneg (mul_nonneg (mul_nonneg hOm4 (by positivity)) (sq_nonneg _)),
    show extOmega M (y 1) ^ 4 * extC (y 1) ^ 12 * Real.sin (y 2) ^ 2 =
      (extOmega M (y 1) ^ 2 * extC (y 1) ^ 6 * |Real.sin (y 2)|) ^ 2 by
      rw [mul_pow, mul_pow, sq_abs]; ring,
    Real.sqrt_sq hnonneg]

/-- Right-inverse identity `extMetric M y * extInvMetric M y = 1` for `M ≠ 0` and
`sin (y 2) ≠ 0`. -/
theorem extMetric_mul_extInvMetric {M : ℝ} (hM : M ≠ 0) {y : Fin 4 → ℝ}
    (hs : Real.sin (y 2) ≠ 0) : extMetric M y * extInvMetric M y = 1 := by
  have hO := (extOmega_pos hM (y 1)).ne'; have hC := pow_ne_zero 4 (extC_pos (y 1)).ne'
  rw [extMetric_def, extInvMetric_def]
  exact diag4_mul_inv' (extOmega M (y 1)) (extOmega M (y 1) * extC (y 1) ^ 4)
    (extOmega M (y 1) * extC (y 1) ^ 4)
    (extOmega M (y 1) * extC (y 1) ^ 4 * Real.sin (y 2) ^ 2)
    hO (mul_ne_zero hO hC) (mul_ne_zero hO hC)
    (mul_ne_zero (mul_ne_zero hO hC) (pow_ne_zero 2 hs))

/-- Left-inverse identity `extInvMetric M y * extMetric M y = 1` for `M ≠ 0` and
`sin (y 2) ≠ 0`. -/
theorem extInvMetric_mul_extMetric {M : ℝ} (hM : M ≠ 0) {y : Fin 4 → ℝ}
    (hs : Real.sin (y 2) ≠ 0) : extInvMetric M y * extMetric M y = 1 := by
  rw [extInvMetric_def, extMetric_def]
  exact diag4_inv_comm' (by rw [← extMetric_def, ← extInvMetric_def]
                            exact extMetric_mul_extInvMetric hM hs)
    (diag4_isSymm' _) (diag4_isSymm' _)

/-- Jacobian matrix of `extToRN M` at `y`. -/
noncomputable def extToRNJacobian (M : ℝ) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![4 * M, M * Real.exp (y 1), 1, 1]
theorem extToRNJacobian_def (M : ℝ) (y : Fin 4 → ℝ) :
    extToRNJacobian M y = Matrix.diagonal ![4 * M, M * Real.exp (y 1), 1, 1] := by rfl
@[simp, grind =] theorem extToRNJacobian_00 {M y} : extToRNJacobian M y 0 0 = 4 * M := by rfl
@[simp, grind =] theorem extToRNJacobian_11 {M y} :
    extToRNJacobian M y 1 1 = M * Real.exp (y 1) := by rfl
@[simp, grind =] theorem extToRNJacobian_22 {M y} : extToRNJacobian M y 2 2 = 1 := by rfl
@[simp, grind =] theorem extToRNJacobian_33 {M y} : extToRNJacobian M y 3 3 = 1 := by rfl
@[simp, grind =] theorem extToRNJacobian_apply_of_ne {M y} {i j : Fin 4} (h : i ≠ j) :
    extToRNJacobian M y i j = 0 := Matrix.diagonal_apply_ne _ h

/-- Fréchet differentiability of `extToRN M` with derivative given by `extToRNJacobian M y`. -/
theorem hasFDerivAt_extToRN (M : ℝ) (y : Fin 4 → ℝ) :
    HasFDerivAt (extToRN M)
      (Matrix.toLin' (extToRNJacobian M y)).toContinuousLinearMap y := by
  rw [show extToRN M = fun z : Fin 4 → ℝ ↦ ![4 * M * z 0, M * (1 + Real.exp (z 1)), z 2, z 3]
    from funext (extToRN_def M), extToRNJacobian_def]
  exact hasFDerivAt_diag4 (by simpa using (hasDerivAt_id' (y 0)).const_mul (4 * M))
    (((hasDerivAt_const (y 1) (1 : ℝ)).fun_add (Real.hasDerivAt_exp (y 1))).const_mul M
      |>.congr_deriv (by ring)) (hasDerivAt_id' (y 2)) (hasDerivAt_id' (y 3))

/-- Action of `fderiv ℝ (extToRN M) y` as matrix-vector multiplication by `extToRNJacobian`. -/
theorem fderiv_extToRN_apply (M : ℝ) (y v : Fin 4 → ℝ) :
    fderiv ℝ (extToRN M) y v = extToRNJacobian M y *ᵥ v := by
  rw [(hasFDerivAt_extToRN M y).fderiv]; rfl

/-- Matrix representation of `fderiv ℝ (extToRN M) y` equals `extToRNJacobian M y`. -/
theorem toMatrix'_fderiv_extToRN (M : ℝ) (y : Fin 4 → ℝ) :
    LinearMap.toMatrix' ((fderiv ℝ (extToRN M) y).toLinearMap) = extToRNJacobian M y := by
  rw [(hasFDerivAt_extToRN M y).fderiv]; exact LinearMap.toMatrix'_toLin' _

private theorem ern_conformal_pullback {M s : ℝ} (hs : s = 1 ∨ s = -1) (hM : 0 < M)
    {y : Fin 4 → ℝ} (h1s : 1 + s * Real.exp (y 1) ≠ 0) :
    let ω := 16 * M ^ 2 / (1 + s * Real.exp (-y 1)) ^ 2
    let c := ((Real.exp (y 1 / 2) + s * Real.exp (-(y 1 / 2))) / 2) ^ 4
    (Matrix.diagonal ![4 * M, s * M * Real.exp (y 1), 1, 1]).transpose *
      ernMetric M ![4 * M * y 0, M * (1 + s * Real.exp (y 1)), y 2, y 3] *
      Matrix.diagonal ![4 * M, s * M * Real.exp (y 1), 1, 1] =
      Matrix.diagonal ![-ω, ω * c, ω * c, ω * c * Real.sin (y 2) ^ 2] := by
  intro ω c
  have he2 : Real.exp (2 * y 1) ≠ 0 := (Real.exp_pos _).ne'
  have he1 : Real.exp (y 1) ^ 2 = Real.exp (2 * y 1) := by rw [sq, ← Real.exp_add, two_mul]
  have hh2 : Real.exp (y 1 / 2) ^ 2 = Real.exp (y 1) := by rw [sq, ← Real.exp_add, add_halves]
  have hh4 : Real.exp (y 1 / 2) ^ 4 = Real.exp (2 * y 1) := by
    calc Real.exp (y 1 / 2) ^ 4 = (Real.exp (y 1 / 2) ^ 2) ^ 2 := by ring
      _ = Real.exp (2 * y 1) := by rw [hh2, he1]
  have h1pm : (1 + s * Real.exp (-y 1)) ^ 2 = (Real.exp (y 1) + s) ^ 2 / Real.exp (2 * y 1) := by
    rw [Real.exp_neg]; field_simp [(Real.exp_pos (y 1)).ne']; rw [he1]; ring
  have hpow4 : c = (Real.exp (y 1) + s) ^ 4 / (16 * Real.exp (2 * y 1)) := by
    dsimp [c]; rw [Real.exp_neg, show (Real.exp (y 1 / 2) + s * (Real.exp (y 1 / 2))⁻¹) / 2 =
      (Real.exp (y 1 / 2) ^ 2 + s) / (2 * Real.exp (y 1 / 2)) by
      field_simp [(Real.exp_pos (y 1 / 2)).ne'], div_pow, mul_pow, hh2, hh4]; norm_num
  have hes : (Real.exp (y 1) + s) ^ 2 = (1 + s * Real.exp (y 1)) ^ 2 := by
    rcases hs with rfl | rfl <;> ring
  have hne : Real.exp (y 1) + s ≠ 0 := fun h ↦ h1s (by
    have h2 := congrArg (· ^ 2) h; rw [zero_pow two_ne_zero, hes] at h2
    exact sq_eq_zero_iff.mp h2)
  have hL : rnLapse M M (M * (1 + s * Real.exp (y 1))) = 1 / (1 + s * Real.exp (-y 1)) ^ 2 := by
    rw [rnLapse_extremal (mul_ne_zero hM.ne' h1s), h1pm,
      show M * (1 + s * Real.exp (y 1)) - M = s * M * Real.exp (y 1) by ring]
    field_simp [hM.ne', h1s, hne, he2]; rw [he1]; rcases hs with rfl | rfl <;> ring
  rw [ernMetric_def, rnMetric_def, show ![4 * M * y 0, M * (1 + s * Real.exp (y 1)), y 2, y 3] 1
    = M * (1 + s * Real.exp (y 1)) from rfl,
    show ![4 * M * y 0, M * (1 + s * Real.exp (y 1)), y 2, y 3] 2 = y 2 from rfl, hL]
  dsimp [ω]; rw [h1pm, hpow4]
  exact diag4_conj_eq' (by field_simp [hne, he2]; ring)
    (by field_simp [hne, he2]; rw [he1]; rcases hs with rfl | rfl <;> ring)
    (by field_simp [hne, he2]; rw [hes]) (by field_simp [hne, he2]; rw [hes]; ring)

/-- Exact coordinate pullback identity: `Jᵀ · ernMetric(extToRN M y) · J = extMetric M y`. -/
theorem extToRN_pullback_ernMetric {M : ℝ} (hM : 0 < M) (y : Fin 4 → ℝ) :
    (extToRNJacobian M y).transpose * ernMetric M (extToRN M y) * extToRNJacobian M y =
      extMetric M y := by
  simpa [extToRNJacobian_def, extToRN_def, extMetric_def, extOmega_def, extC_def, Real.cosh_eq]
    using ern_conformal_pullback (Or.inl rfl) hM (y := y) (by positivity)
end ExteriorChart

/-! ### 2. Interior Conformal Chart (`0 < r < M ↔ x < 0`) -/
section InteriorChart
/-- Interior conformal factor `Ω(x) = 16 M² / (1 - exp(-x))²`. -/
noncomputable def intOmega (M x : ℝ) : ℝ := 16 * M ^ 2 / (1 - Real.exp (-x)) ^ 2
theorem intOmega_def (M x : ℝ) : intOmega M x = 16 * M ^ 2 / (1 - Real.exp (-x)) ^ 2 := by rfl

/-- Strict positivity of `intOmega M x` for `M ≠ 0` and `x ≠ 0`. -/
theorem intOmega_pos {M x : ℝ} (hM : M ≠ 0) (hx : x ≠ 0) : 0 < intOmega M x := by
  have hne : 1 - Real.exp (-x) ≠ 0 := sub_ne_zero.mpr
    (mt (fun h ↦ by simpa using congrArg Real.log h.symm) (neg_ne_zero.mpr hx))
  rw [intOmega_def]; positivity

/-- Interior conformal weight `S(x) = sinh(x / 2)`. -/
noncomputable def intS (x : ℝ) : ℝ := Real.sinh (x / 2)
theorem intS_def (x : ℝ) : intS x = Real.sinh (x / 2) := by rfl
@[simp] theorem intS_zero : intS 0 = 0 := by simp [intS_def]

/-- Oddness of `intS` under negation. -/
theorem intS_neg (x : ℝ) : intS (-x) = -intS x := by simp [intS_def, neg_div, Real.sinh_neg]

/-- Strict negativity of `intS x` for `x < 0`. -/
theorem intS_lt_zero {x : ℝ} (hx : x < 0) : intS x < 0 := by
  rw [intS_def, Real.sinh_neg_iff]; linarith

/-- Nonvanishing of `intS x` for `x ≠ 0`. -/
theorem intS_ne_zero {x : ℝ} (hx : x ≠ 0) : intS x ≠ 0 := by
  rw [intS_def, ne_eq, Real.sinh_eq_zero]; exact div_ne_zero hx two_ne_zero

/-- Strict positivity of `intS x ^ 2` for `x ≠ 0`. -/
theorem intS_sq_pos {x : ℝ} (hx : x ≠ 0) : 0 < intS x ^ 2 := sq_pos_of_ne_zero (intS_ne_zero hx)

/-- Arbitrary smoothness of `intS` on `ℝ`. -/
theorem contDiff_intS {n : WithTop ℕ∞} : ContDiff ℝ n intS := by
  rw [show intS = fun x ↦ Real.sinh (x / 2) from funext intS_def]
  exact Real.contDiff_sinh.comp (contDiff_id.div_const 2)

/-- Derivative of `intS` at any `x : ℝ`. -/
theorem hasDerivAt_intS (x : ℝ) : HasDerivAt intS (Real.cosh (x / 2) / 2) x := by
  have h0 := ((Real.hasDerivAt_sinh (x / 2)).comp x ((hasDerivAt_id' x).div_const 2)).congr_deriv
    (by ring : Real.cosh (x / 2) * (1 / 2) = Real.cosh (x / 2) / 2)
  exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    dsimp; rw [intS_def, div_eq_mul_inv])

/-- Global derivative function of `intS`. -/
theorem deriv_intS : deriv intS = fun x ↦ Real.cosh (x / 2) / 2 :=
  funext fun x ↦ (hasDerivAt_intS x).deriv

/-- Derivative of `y ↦ (intS y ^ 2)⁻¹` away from `x = 0`. -/
theorem hasDerivAt_inv_intS_sq {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y ↦ (intS y ^ 2)⁻¹) (-(Real.tanh (x / 2))⁻¹ / intS x ^ 2) x := by
  refine (((hasDerivAt_intS x).fun_pow 2).fun_inv
    (pow_ne_zero 2 (intS_ne_zero hx))).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh, inv_div, intS_def]
  field_simp [intS_ne_zero hx, (Real.cosh_pos (x / 2)).ne']; ring

/-- Interior conformal chart `(τ, x, θ, φ) ↦ (4M τ, M (1 - exp x), θ, φ)`. -/
noncomputable def intToRN (M : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![4 * M * y 0, M * (1 - Real.exp (y 1)), y 2, y 3]
theorem intToRN_def (M : ℝ) (y : Fin 4 → ℝ) :
    intToRN M y = ![4 * M * y 0, M * (1 - Real.exp (y 1)), y 2, y 3] := by rfl
@[simp, grind =] theorem intToRN_zero {M y} : intToRN M y 0 = 4 * M * y 0 := by rfl
@[simp, grind =] theorem intToRN_one {M y} : intToRN M y 1 = M * (1 - Real.exp (y 1)) := by rfl
@[simp, grind =] theorem intToRN_two {M y} : intToRN M y 2 = y 2 := by rfl
@[simp, grind =] theorem intToRN_three {M y} : intToRN M y 3 = y 3 := by rfl

/-- Inverse interior conformal chart `(t, r, θ, φ) ↦ (t / (4M), log (1 - r / M), θ, φ)`. -/
noncomputable def intFromRN (M : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0 / (4 * M), Real.log (1 - x 1 / M), x 2, x 3]
theorem intFromRN_def (M : ℝ) (x : Fin 4 → ℝ) :
    intFromRN M x = ![x 0 / (4 * M), Real.log (1 - x 1 / M), x 2, x 3] := by rfl
@[simp, grind =] theorem intFromRN_zero {M x} : intFromRN M x 0 = x 0 / (4 * M) := by rfl
@[simp, grind =] theorem intFromRN_one {M x} :
    intFromRN M x 1 = Real.log (1 - x 1 / M) := by rfl
@[simp, grind =] theorem intFromRN_two {M x} : intFromRN M x 2 = x 2 := by rfl
@[simp, grind =] theorem intFromRN_three {M x} : intFromRN M x 3 = x 3 := by rfl

/-- Left-inverse identity `intFromRN M (intToRN M y) = y` for `0 < M`. -/
theorem intFromRN_intToRN {M : ℝ} (hM : 0 < M) (y : Fin 4 → ℝ) :
    intFromRN M (intToRN M y) = y := by
  ext i; fin_cases i <;> simp [hM.ne', mul_div_cancel_left₀]

/-- Right-inverse identity `intToRN M (intFromRN M x) = x` for `0 < M` and `x 1 < M`. -/
theorem intToRN_intFromRN {M : ℝ} (hM : 0 < M) {x : Fin 4 → ℝ} (hxM : x 1 < M) :
    intToRN M (intFromRN M x) = x := by
  have hpos : 0 < 1 - x 1 / M := sub_pos.mpr ((div_lt_one hM).mpr hxM)
  ext i; fin_cases i <;> simp [mul_div_cancel₀ _ (mul_ne_zero four_ne_zero hM.ne'),
    Real.exp_log hpos]; field_simp [hM.ne']

/-- Interior conformal metric matrix `g^{(int)}_{μν}`. -/
noncomputable def intMetric (M : ℝ) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-intOmega M (y 1), intOmega M (y 1) * intS (y 1) ^ 4,
    intOmega M (y 1) * intS (y 1) ^ 4,
    intOmega M (y 1) * intS (y 1) ^ 4 * Real.sin (y 2) ^ 2]
theorem intMetric_def (M : ℝ) (y : Fin 4 → ℝ) : intMetric M y = Matrix.diagonal
    ![-intOmega M (y 1), intOmega M (y 1) * intS (y 1) ^ 4, intOmega M (y 1) * intS (y 1) ^ 4,
      intOmega M (y 1) * intS (y 1) ^ 4 * Real.sin (y 2) ^ 2] := by rfl
@[simp, grind =] theorem intMetric_00 {M y} : intMetric M y 0 0 = -intOmega M (y 1) := by rfl
@[simp, grind =] theorem intMetric_11 {M y} :
    intMetric M y 1 1 = intOmega M (y 1) * intS (y 1) ^ 4 := by rfl
@[simp, grind =] theorem intMetric_22 {M y} :
    intMetric M y 2 2 = intOmega M (y 1) * intS (y 1) ^ 4 := by rfl
@[simp, grind =] theorem intMetric_33 {M y} :
    intMetric M y 3 3 = intOmega M (y 1) * intS (y 1) ^ 4 * Real.sin (y 2) ^ 2 := by rfl
@[simp, grind =] theorem intMetric_apply_of_ne {M y} {i j : Fin 4} (h : i ≠ j) :
    intMetric M y i j = 0 := Matrix.diagonal_apply_ne _ h

/-- Interior conformal inverse metric matrix `g_{(int)}^{μν}`. -/
noncomputable def intInvMetric (M : ℝ) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(intOmega M (y 1))⁻¹, (intOmega M (y 1) * intS (y 1) ^ 4)⁻¹,
    (intOmega M (y 1) * intS (y 1) ^ 4)⁻¹,
    (intOmega M (y 1) * intS (y 1) ^ 4 * Real.sin (y 2) ^ 2)⁻¹]
theorem intInvMetric_def (M : ℝ) (y : Fin 4 → ℝ) : intInvMetric M y = Matrix.diagonal
    ![-(intOmega M (y 1))⁻¹, (intOmega M (y 1) * intS (y 1) ^ 4)⁻¹,
      (intOmega M (y 1) * intS (y 1) ^ 4)⁻¹,
      (intOmega M (y 1) * intS (y 1) ^ 4 * Real.sin (y 2) ^ 2)⁻¹] := by rfl
@[simp, grind =] theorem intInvMetric_00 {M y} :
    intInvMetric M y 0 0 = -(intOmega M (y 1))⁻¹ := by rfl
@[simp, grind =] theorem intInvMetric_11 {M y} :
    intInvMetric M y 1 1 = (intOmega M (y 1) * intS (y 1) ^ 4)⁻¹ := by rfl
@[simp, grind =] theorem intInvMetric_22 {M y} :
    intInvMetric M y 2 2 = (intOmega M (y 1) * intS (y 1) ^ 4)⁻¹ := by rfl
@[simp, grind =] theorem intInvMetric_33 {M y} :
    intInvMetric M y 3 3 = (intOmega M (y 1) * intS (y 1) ^ 4 * Real.sin (y 2) ^ 2)⁻¹ := by rfl
@[simp, grind =] theorem intInvMetric_apply_of_ne {M y} {i j : Fin 4} (h : i ≠ j) :
    intInvMetric M y i j = 0 := Matrix.diagonal_apply_ne _ h

/-- Determinant of the interior conformal metric `intMetric M y`. -/
theorem det_intMetric (M : ℝ) (y : Fin 4 → ℝ) :
    (intMetric M y).det = -(intOmega M (y 1) ^ 4 * intS (y 1) ^ 12 * Real.sin (y 2) ^ 2) := by
  rw [intMetric_def, Matrix.det_diagonal]; simp [Fin.prod_univ_four]; ring

/-- Volume density `√|det(intMetric M y)|` in interior conformal coordinates for `0 ≤ M`. -/
theorem sqrt_abs_det_intMetric {M : ℝ} (hM : 0 ≤ M) (y : Fin 4 → ℝ) :
    Real.sqrt |(intMetric M y).det| =
      intOmega M (y 1) ^ 2 * intS (y 1) ^ 6 * |Real.sin (y 2)| := by
  have hOm : 0 ≤ intOmega M (y 1) := by
    rw [intOmega_def]
    exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hM 2)) (sq_nonneg _)
  have hOm2 : 0 ≤ intOmega M (y 1) ^ 2 := pow_nonneg hOm 2
  have hOm4 : 0 ≤ intOmega M (y 1) ^ 4 := pow_nonneg hOm 4
  have hS6 : 0 ≤ intS (y 1) ^ 6 := Even.pow_nonneg (by decide) _
  have hnonneg : 0 ≤ intOmega M (y 1) ^ 2 * intS (y 1) ^ 6 * |Real.sin (y 2)| :=
    mul_nonneg (mul_nonneg hOm2 hS6) (abs_nonneg _)
  rw [det_intMetric, abs_neg,
    abs_of_nonneg (mul_nonneg (mul_nonneg hOm4 (Even.pow_nonneg (by decide) _)) (sq_nonneg _)),
    show intOmega M (y 1) ^ 4 * intS (y 1) ^ 12 * Real.sin (y 2) ^ 2 =
      (intOmega M (y 1) ^ 2 * intS (y 1) ^ 6 * |Real.sin (y 2)|) ^ 2 by
      rw [mul_pow, mul_pow, sq_abs]; ring,
    Real.sqrt_sq hnonneg]

/-- Right-inverse identity `intMetric M y * intInvMetric M y = 1` for `M ≠ 0`, `y 1 ≠ 0`,
and `sin (y 2) ≠ 0`. -/
theorem intMetric_mul_intInvMetric {M : ℝ} (hM : M ≠ 0) {y : Fin 4 → ℝ}
    (hy1 : y 1 ≠ 0) (hs : Real.sin (y 2) ≠ 0) : intMetric M y * intInvMetric M y = 1 := by
  have hO := (intOmega_pos hM hy1).ne'; have hS := pow_ne_zero 4 (intS_ne_zero hy1)
  rw [intMetric_def, intInvMetric_def]
  exact diag4_mul_inv' (intOmega M (y 1)) (intOmega M (y 1) * intS (y 1) ^ 4)
    (intOmega M (y 1) * intS (y 1) ^ 4)
    (intOmega M (y 1) * intS (y 1) ^ 4 * Real.sin (y 2) ^ 2)
    hO (mul_ne_zero hO hS) (mul_ne_zero hO hS)
    (mul_ne_zero (mul_ne_zero hO hS) (pow_ne_zero 2 hs))

/-- Left-inverse identity `intInvMetric M y * intMetric M y = 1` for `M ≠ 0`, `y 1 ≠ 0`,
and `sin (y 2) ≠ 0`. -/
theorem intInvMetric_mul_intMetric {M : ℝ} (hM : M ≠ 0) {y : Fin 4 → ℝ}
    (hy1 : y 1 ≠ 0) (hs : Real.sin (y 2) ≠ 0) : intInvMetric M y * intMetric M y = 1 := by
  rw [intInvMetric_def, intMetric_def]
  exact diag4_inv_comm' (by rw [← intMetric_def, ← intInvMetric_def]
                            exact intMetric_mul_intInvMetric hM hy1 hs)
    (diag4_isSymm' _) (diag4_isSymm' _)

/-- Jacobian matrix of `intToRN M` at `y`. -/
noncomputable def intToRNJacobian (M : ℝ) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![4 * M, -M * Real.exp (y 1), 1, 1]
theorem intToRNJacobian_def (M : ℝ) (y : Fin 4 → ℝ) :
    intToRNJacobian M y = Matrix.diagonal ![4 * M, -M * Real.exp (y 1), 1, 1] := by rfl
@[simp, grind =] theorem intToRNJacobian_00 {M y} : intToRNJacobian M y 0 0 = 4 * M := by rfl
@[simp, grind =] theorem intToRNJacobian_11 {M y} :
    intToRNJacobian M y 1 1 = -M * Real.exp (y 1) := by rfl
@[simp, grind =] theorem intToRNJacobian_22 {M y} : intToRNJacobian M y 2 2 = 1 := by rfl
@[simp, grind =] theorem intToRNJacobian_33 {M y} : intToRNJacobian M y 3 3 = 1 := by rfl
@[simp, grind =] theorem intToRNJacobian_apply_of_ne {M y} {i j : Fin 4} (h : i ≠ j) :
    intToRNJacobian M y i j = 0 := Matrix.diagonal_apply_ne _ h

/-- Fréchet differentiability of `intToRN M` with derivative given by `intToRNJacobian M y`. -/
theorem hasFDerivAt_intToRN (M : ℝ) (y : Fin 4 → ℝ) :
    HasFDerivAt (intToRN M)
      (Matrix.toLin' (intToRNJacobian M y)).toContinuousLinearMap y := by
  rw [show intToRN M = fun z : Fin 4 → ℝ ↦ ![4 * M * z 0, M * (1 - Real.exp (z 1)), z 2, z 3]
    from funext (intToRN_def M), intToRNJacobian_def]
  exact hasFDerivAt_diag4 (by simpa using (hasDerivAt_id' (y 0)).const_mul (4 * M))
    (((hasDerivAt_const (y 1) (1 : ℝ)).fun_sub (Real.hasDerivAt_exp (y 1))).const_mul M
      |>.congr_deriv (by ring)) (hasDerivAt_id' (y 2)) (hasDerivAt_id' (y 3))

/-- Action of `fderiv ℝ (intToRN M) y` as matrix-vector multiplication by `intToRNJacobian`. -/
theorem fderiv_intToRN_apply (M : ℝ) (y v : Fin 4 → ℝ) :
    fderiv ℝ (intToRN M) y v = intToRNJacobian M y *ᵥ v := by
  rw [(hasFDerivAt_intToRN M y).fderiv]; rfl

/-- Matrix representation of `fderiv ℝ (intToRN M) y` equals `intToRNJacobian M y`. -/
theorem toMatrix'_fderiv_intToRN (M : ℝ) (y : Fin 4 → ℝ) :
    LinearMap.toMatrix' ((fderiv ℝ (intToRN M) y).toLinearMap) = intToRNJacobian M y := by
  rw [(hasFDerivAt_intToRN M y).fderiv]; exact LinearMap.toMatrix'_toLin' _

/-- Exact interior pullback identity: `Jᵀ · ernMetric(intToRN M y) · J = intMetric M y`. -/
theorem intToRN_pullback_ernMetric {M : ℝ} (hM : 0 < M) {y : Fin 4 → ℝ} (hy : y 1 < 0) :
    (intToRNJacobian M y).transpose * ernMetric M (intToRN M y) * intToRNJacobian M y =
      intMetric M y := by
  simpa [intToRNJacobian_def, intToRN_def, intMetric_def, intOmega_def, intS_def, Real.sinh_eq,
    sub_eq_add_neg, neg_mul, one_mul] using ern_conformal_pullback (Or.inr rfl) hM (y := y)
    (fun h ↦ (Real.exp_lt_one_iff.mpr hy).ne (by linarith))
end InteriorChart

end Papers.arxiv_2012_12452
