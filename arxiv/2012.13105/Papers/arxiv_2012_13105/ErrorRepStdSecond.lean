module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dong An, Di Fang, Lin Lin, "Time-dependent unbounded Hamiltonian simulation with vector norm
scaling", arXiv:2012.13105 (v1), https://arxiv.org/abs/2012.13105v1 (DOI:
10.22331/q-2021-05-26-459; Quantum 5, 459 (2021)). Original paper copyright (c) 2020-2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2012_13105.ErrorRepFirstOrder

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Second-Order Standard Trotter Exact Error Representation

Formalization of Section 3.2 and Appendix B ( and )
for Dong An, Di Fang, and Lin Lin, *Time-dependent unbounded Hamiltonian simulation with vector
norm scaling* (`arXiv:2012.13105v1`).

## Main declarations

- **Unexpanded second-order standard Trotter kernel**: `errorKernelStd2`, `errorKernelStd2_def`,
  `errorKernelStd2_apply`.
- **Expanded second-order standard Trotter kernel**: `errorKernelStd2Expanded`,
  `errorKernelStd2Expanded_def`, `errorKernelStd2Expanded_apply`, `errorKernelStd2_eq_expanded`.
- **Second-order standard Trotter error representations**:
  `error_rep_std2`, `error_rep_std2_expanded`.
- **Printed  expression and refutations**: `errorKernelStd2Printed`,
  `errorKernelStd2Printed_def`, `errorKernelStd2Printed_apply`,
  `exists_counterexample_errorKernelStd2Printed`,
  `exists_counterexample_errorKernelStd2Printed_const`.

## Source correspondence

- `main.tex` (`arXiv:2012.13105v1`), Section 3.2 and Appendix B:
  -  (`main.tex:458-467`, `1581-1602`): `errorKernelStd2`,
    `error_rep_std2`.
  -  (`main.tex:1549-1565`, `1603-1678`): `errorKernelStd2Expanded`,
    `errorKernelStd2_eq_expanded`, `error_rep_std2_expanded`, `errorKernelStd2Printed`,
    `exists_counterexample_errorKernelStd2Printed`,
    `exists_counterexample_errorKernelStd2Printed_const`.

## Formalization Notes

- In  (`main.tex:1549-1565`, derived in `main.tex:1615-1658`), three algebraic
  slips appear in the second-order Taylor expansion of `E_{s,2}(h)`:
  1. In `main.tex:1551` and `1557` (propagated from `main.tex:1635`), the conjugated operator is
     printed as `H₁` rather than `[H₁, H₂]`.
  2. In `main.tex:1554` and `1559` (from `main.tex:1646`), omitting the Leibniz factor `2` in the
     cross term `2 f₂' C'` halves the coefficients of `f₂'(s) f₁(s/2)` and `f₂'(s) f₁'(s/2) s`
     from `-1` and `-1/2` to `-1/2` and `-1/4`, respectively.
  3. In `main.tex:1555`, `1560`, and `1562` (from `main.tex:1623`), the three `[H₂, [H₁, H₂]]`
     integrals carry `+I/2`, `+I/2`, and `+I/8` rather than `-I/2`, `-I/2`, and `-I/8`.
  `errorKernelStd2Expanded` and `error_rep_std2_expanded` formalize the exact expansion, while
  `errorKernelStd2Printed`, `exists_counterexample_errorKernelStd2Printed`, and
  `exists_counterexample_errorKernelStd2Printed_const` refute both the printed kernel and the
  printed integral identity on `EuclideanSpace ℂ (Fin 2)`.
-/

public section

open Set intervalIntegral
open Complex (I)
open NormedSpace (exp)

namespace Papers.arxiv_2012_13105

/-! ### Private Calculus Helpers -/

section PrivateHelpers

private lemma ad_comm_neg {B : Type*} [Ring B] (A₁ A₂ : B) : ad A₂ A₁ = -ad A₁ A₂ := by
  simp only [ad_apply]; abel

private lemma contDiff_one_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 f :=
  hf.of_le (by decide)

private lemma hasDerivAt_of_contDiff_one {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (t : ℝ) :
    HasDerivAt f (deriv f t) t :=
  (hf.differentiable one_ne_zero).differentiableAt.hasDerivAt

private lemma hasDerivAt_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
  have hd : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.differentiable_iteratedDeriv 1 (by decide)
  have heq : deriv (deriv f) t = iteratedDeriv 2 f t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact heq ▸ hd.differentiableAt.hasDerivAt

private lemma hasDerivAt_comp_div_two {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ f (u / 2)) ((1 / 2 : ℝ) * deriv f (s / 2)) s := by
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2 : ℝ) s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const (2 : ℝ)⁻¹
  exact ((hasDerivAt_of_contDiff_one hf (s / 2)).comp s hdiv).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_deriv_comp_div_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ deriv f (u / 2)) ((1 / 2 : ℝ) * iteratedDeriv 2 f (s / 2)) s := by
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2 : ℝ) s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const (2 : ℝ)⁻¹
  exact ((hasDerivAt_deriv_of_contDiff_two hf (s / 2)).comp s hdiv).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_complex_smul {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {c : ℝ → ℂ} {c' : ℂ} {x : ℝ → B} {x' : B} {t : ℝ}
    (hc : HasDerivAt c c' t) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ c s • x s) (c' • x t + c t • x') t := by
  let : NormedSpace ℝ B := .restrictScalars ℝ ℂ B
  have hbl : IsBoundedBilinearMap ℝ (fun p : ℂ × B ↦ p.1 • p.2) :=
    { add_left := fun c₁ c₂ y ↦ add_smul c₁ c₂ y
      smul_left := fun r c y ↦ smul_assoc r c y
      add_right := fun c y₁ y₂ ↦ smul_add c y₁ y₂
      smul_right := fun r c y ↦ smul_comm c r y
      bound := ⟨1, zero_lt_one, fun c y ↦ by rw [one_mul, norm_smul]⟩ }
  exact (hbl.toContinuousLinearMap.hasDerivAt_of_bilinear
    (fun _ ↦ hc) (fun _ ↦ hx)).congr_deriv (add_comm _ _)

private lemma hasDerivAt_ofReal_mul_I {φ : ℝ → ℝ} {φ' t : ℝ} (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s : ℝ ↦ I * (φ s : ℂ)) (I * (φ' : ℂ)) t := by
  simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hφ).const_mul I

private lemma mul_hasDerivAt_order_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ψ ψ' : ℝ → E}
    (hψ : ∀ s, HasDerivAt ψ (ψ' s) s) (hψ' : Continuous ψ') (t : ℝ) :
    t • ψ t = t • ψ 0 + ∫ s in (0 : ℝ)..t, t • ψ' s := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hψ s)
    (hψ'.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_smul, hftc, smul_sub]
  abel

private lemma integral_add_smul {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {a b : ℝ → ℂ} {F : ℝ → B} (ha : Continuous a) (hb : Continuous b) (hF : Continuous F)
    (h : ℝ) :
    (∫ s in (0 : ℝ)..h, (a s + b s) • F s) =
      (∫ s in (0 : ℝ)..h, a s • F s) + (∫ s in (0 : ℝ)..h, b s • F s) := by
  let : NormedSpace ℝ B := .restrictScalars ℝ ℂ B
  simpa [Pi.add_apply, add_smul] using intervalIntegral.integral_add
    ((ha.smul hF).intervalIntegrable 0 h) ((hb.smul hF).intervalIntegrable 0 h)

private lemma integral_congr_smul_expConj {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    {c₁ c₂ : ℝ → ℂ} (hc : ∀ s, c₁ s = c₂ s) (A : B) (g : ℝ → ℝ) (M : B) (h : ℝ) :
    (∫ s in (0 : ℝ)..h, c₁ s • expConj A (g s) M) =
      ∫ s in (0 : ℝ)..h, c₂ s • expConj A (g s) M :=
  intervalIntegral.integral_congr fun s _ ↦ by rw [hc s]

end PrivateHelpers

/-! ### Second-Order Standard Trotter Error Representation -/

section ErrorStd2

/-- Unexpanded error kernel `E_{s,2}(h)` for the second-order standard Trotter formula
(`main.tex:1595-1597`). -/
noncomputable def errorKernelStd2 {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (h : ℝ) : B :=
  (I * (f₁ h : ℂ)) • H₁ - (I * ((1 / 2 * f₁ (h / 2) : ℝ) : ℂ)) • H₁ -
  (I * ((h / 4 * deriv f₁ (h / 2) : ℝ) : ℂ)) • H₁ -
  (I * ((1 / 2 * f₁ (h / 2) + h / 4 * deriv f₁ (h / 2) : ℝ) : ℂ)) •
    (exp (-(I * ((h * f₂ (h / 2) : ℝ) : ℂ)) • H₂) * H₁ *
      exp ((I * ((h * f₂ (h / 2) : ℝ) : ℂ)) • H₂)) +
  (I * (f₂ h : ℂ)) •
    (exp ((I * ((h / 2 * f₁ (h / 2) : ℝ) : ℂ)) • H₁) * H₂ *
      exp (-(I * ((h / 2 * f₁ (h / 2) : ℝ) : ℂ)) • H₁)) -
  (I * ((f₂ (h / 2) + h / 2 * deriv f₂ (h / 2) : ℝ) : ℂ)) • H₂

/-- Function-level unfolding of `errorKernelStd2`. -/
theorem errorKernelStd2_def {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) :
    errorKernelStd2 f₁ f₂ H₁ H₂ = fun h ↦
      (I * (f₁ h : ℂ)) • H₁ - (I * ((1 / 2 * f₁ (h / 2) : ℝ) : ℂ)) • H₁ -
      (I * ((h / 4 * deriv f₁ (h / 2) : ℝ) : ℂ)) • H₁ -
      (I * ((1 / 2 * f₁ (h / 2) + h / 4 * deriv f₁ (h / 2) : ℝ) : ℂ)) •
        (exp (-(I * ((h * f₂ (h / 2) : ℝ) : ℂ)) • H₂) * H₁ *
          exp ((I * ((h * f₂ (h / 2) : ℝ) : ℂ)) • H₂)) +
      (I * (f₂ h : ℂ)) •
        (exp ((I * ((h / 2 * f₁ (h / 2) : ℝ) : ℂ)) • H₁) * H₂ *
          exp (-(I * ((h / 2 * f₁ (h / 2) : ℝ) : ℂ)) • H₁)) -
      (I * ((f₂ (h / 2) + h / 2 * deriv f₂ (h / 2) : ℝ) : ℂ)) • H₂ := by rfl

/-- Pointwise evaluation of `errorKernelStd2`. -/
@[simp, grind =]
theorem errorKernelStd2_apply {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (h : ℝ) :
    errorKernelStd2 f₁ f₂ H₁ H₂ h =
      (I * (f₁ h : ℂ)) • H₁ - (I * ((1 / 2 * f₁ (h / 2) : ℝ) : ℂ)) • H₁ -
      (I * ((h / 4 * deriv f₁ (h / 2) : ℝ) : ℂ)) • H₁ -
      (I * ((1 / 2 * f₁ (h / 2) + h / 4 * deriv f₁ (h / 2) : ℝ) : ℂ)) •
        (exp (-(I * ((h * f₂ (h / 2) : ℝ) : ℂ)) • H₂) * H₁ *
          exp ((I * ((h * f₂ (h / 2) : ℝ) : ℂ)) • H₂)) +
      (I * (f₂ h : ℂ)) •
        (exp ((I * ((h / 2 * f₁ (h / 2) : ℝ) : ℂ)) • H₁) * H₂ *
          exp (-(I * ((h / 2 * f₁ (h / 2) : ℝ) : ℂ)) • H₁)) -
      (I * ((f₂ (h / 2) + h / 2 * deriv f₂ (h / 2) : ℝ) : ℂ)) • H₂ := by rfl

/-- Exact second-order Taylor integral expansion of `E_{s,2}(h)` (corrected ). -/
noncomputable def errorKernelStd2Expanded {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (h : ℝ) : B :=
  (∫ s in (0 : ℝ)..h, (I * ((iteratedDeriv 2 f₁ s * (h - s) : ℝ) : ℂ)) • H₁) -
  (∫ s in (0 : ℝ)..h, (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) * (2 * h - s) : ℝ) : ℂ)) • H₁) -
  (∫ s in (0 : ℝ)..h, (I * ((1 / 4 * iteratedDeriv 2 f₂ (s / 2) * (2 * h - s) : ℝ) : ℂ)) • H₂) -
  (∫ s in (0 : ℝ)..h, (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) * (2 * h - s) : ℝ) : ℂ)) •
    (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * H₁ *
      exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) +
  (∫ s in (0 : ℝ)..h, ((1 / 4 * deriv f₁ (s / 2) * f₂ (s / 2) * h : ℝ) : ℂ) •
    (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
      exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) +
  (∫ s in (0 : ℝ)..h, (I * ((iteratedDeriv 2 f₂ s * (h - s) : ℝ) : ℂ)) •
    (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * H₂ *
      exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
  (∫ s in (0 : ℝ)..h,
    ((1 / 2 * (deriv f₁ (s / 2) * f₂ (s / 2) + f₁ (s / 2) * deriv f₂ (s / 2)) * (h - s) : ℝ) : ℂ) •
      (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
        exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
  (∫ s in (0 : ℝ)..h,
    (((deriv f₂ s * f₁ (s / 2) + 1 / 2 * f₂ s * deriv f₁ (s / 2)) * (h - s) : ℝ) : ℂ) •
      (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ H₂ *
        exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) -
  (∫ s in (0 : ℝ)..h, (I * ((1 / 2 * f₁ (s / 2) * f₂ (s / 2) ^ 2 * (h - s) : ℝ) : ℂ)) •
    (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
      exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
  (∫ s in (0 : ℝ)..h, (I * ((1 / 4 * f₂ s * f₁ (s / 2) ^ 2 * (h - s) : ℝ) : ℂ)) •
    (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
      exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
  (∫ s in (0 : ℝ)..h, ((1 / 8 * deriv f₁ (s / 2) * deriv f₂ (s / 2) * s * h : ℝ) : ℂ) •
    (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
      exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) +
  (∫ s in (0 : ℝ)..h,
    ((1 / 4 * (deriv f₁ (s / 2) * deriv f₂ (s / 2) +
        1 / 2 * f₁ (s / 2) * iteratedDeriv 2 f₂ (s / 2)) * s * (h - s) : ℝ) : ℂ) •
      (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
        exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
  (∫ s in (0 : ℝ)..h,
    (((1 / 2 * deriv f₂ s * deriv f₁ (s / 2) +
        1 / 8 * f₂ s * iteratedDeriv 2 f₁ (s / 2)) * s * (h - s) : ℝ) : ℂ) •
      (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ H₂ *
        exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) -
  (∫ s in (0 : ℝ)..h,
    (I * ((1 / 2 * f₁ (s / 2) * f₂ (s / 2) * deriv f₂ (s / 2) * s * (h - s) : ℝ) : ℂ)) •
      (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
        exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
  (∫ s in (0 : ℝ)..h,
    (I * ((1 / 4 * f₂ s * f₁ (s / 2) * deriv f₁ (s / 2) * s * (h - s) : ℝ) : ℂ)) •
      (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
        exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) -
  (∫ s in (0 : ℝ)..h,
    (I * ((1 / 8 * f₁ (s / 2) * deriv f₂ (s / 2) ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ)) •
      (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
        exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
  (∫ s in (0 : ℝ)..h,
    (I * ((1 / 16 * f₂ s * deriv f₁ (s / 2) ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ)) •
      (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
        exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁)))

/-- Function-level unfolding of `errorKernelStd2Expanded`. -/
theorem errorKernelStd2Expanded_def {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) :
    errorKernelStd2Expanded f₁ f₂ H₁ H₂ = fun h ↦
      (∫ s in (0 : ℝ)..h, (I * ((iteratedDeriv 2 f₁ s * (h - s) : ℝ) : ℂ)) • H₁) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) * (2 * h - s) : ℝ) : ℂ)) • H₁) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 4 * iteratedDeriv 2 f₂ (s / 2) * (2 * h - s) : ℝ) : ℂ)) • H₂) -
      (∫ s in (0 : ℝ)..h, (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) * (2 * h - s) : ℝ) : ℂ)) •
        (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * H₁ *
          exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) +
      (∫ s in (0 : ℝ)..h, ((1 / 4 * deriv f₁ (s / 2) * f₂ (s / 2) * h : ℝ) : ℂ) •
        (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
          exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) +
      (∫ s in (0 : ℝ)..h, (I * ((iteratedDeriv 2 f₂ s * (h - s) : ℝ) : ℂ)) •
        (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * H₂ *
          exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
      (∫ s in (0 : ℝ)..h,
        ((1 / 2 * (deriv f₁ (s / 2) * f₂ (s / 2) + f₁ (s / 2) * deriv f₂ (s / 2)) *
            (h - s) : ℝ) : ℂ) •
          (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
            exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
      (∫ s in (0 : ℝ)..h,
        (((deriv f₂ s * f₁ (s / 2) + 1 / 2 * f₂ s * deriv f₁ (s / 2)) * (h - s) : ℝ) : ℂ) •
          (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ H₂ *
            exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) -
      (∫ s in (0 : ℝ)..h, (I * ((1 / 2 * f₁ (s / 2) * f₂ (s / 2) ^ 2 * (h - s) : ℝ) : ℂ)) •
        (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
          exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
      (∫ s in (0 : ℝ)..h, (I * ((1 / 4 * f₂ s * f₁ (s / 2) ^ 2 * (h - s) : ℝ) : ℂ)) •
        (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
          exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
      (∫ s in (0 : ℝ)..h, ((1 / 8 * deriv f₁ (s / 2) * deriv f₂ (s / 2) * s * h : ℝ) : ℂ) •
        (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
          exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) +
      (∫ s in (0 : ℝ)..h,
        ((1 / 4 * (deriv f₁ (s / 2) * deriv f₂ (s / 2) +
            1 / 2 * f₁ (s / 2) * iteratedDeriv 2 f₂ (s / 2)) * s * (h - s) : ℝ) : ℂ) •
          (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
            exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
      (∫ s in (0 : ℝ)..h,
        (((1 / 2 * deriv f₂ s * deriv f₁ (s / 2) +
            1 / 8 * f₂ s * iteratedDeriv 2 f₁ (s / 2)) * s * (h - s) : ℝ) : ℂ) •
          (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ H₂ *
            exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 2 * f₁ (s / 2) * f₂ (s / 2) * deriv f₂ (s / 2) * s * (h - s) : ℝ) : ℂ)) •
          (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
            exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 4 * f₂ s * f₁ (s / 2) * deriv f₁ (s / 2) * s * (h - s) : ℝ) : ℂ)) •
          (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
            exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 8 * f₁ (s / 2) * deriv f₂ (s / 2) ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ)) •
          (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
            exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 16 * f₂ s * deriv f₁ (s / 2) ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ)) •
          (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
            exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) := by rfl

/-- Pointwise evaluation of `errorKernelStd2Expanded`. -/
@[simp, grind =]
theorem errorKernelStd2Expanded_apply {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (h : ℝ) :
    errorKernelStd2Expanded f₁ f₂ H₁ H₂ h =
      (∫ s in (0 : ℝ)..h, (I * ((iteratedDeriv 2 f₁ s * (h - s) : ℝ) : ℂ)) • H₁) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) * (2 * h - s) : ℝ) : ℂ)) • H₁) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 4 * iteratedDeriv 2 f₂ (s / 2) * (2 * h - s) : ℝ) : ℂ)) • H₂) -
      (∫ s in (0 : ℝ)..h, (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) * (2 * h - s) : ℝ) : ℂ)) •
        (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * H₁ *
          exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) +
      (∫ s in (0 : ℝ)..h, ((1 / 4 * deriv f₁ (s / 2) * f₂ (s / 2) * h : ℝ) : ℂ) •
        (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
          exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) +
      (∫ s in (0 : ℝ)..h, (I * ((iteratedDeriv 2 f₂ s * (h - s) : ℝ) : ℂ)) •
        (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * H₂ *
          exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
      (∫ s in (0 : ℝ)..h,
        ((1 / 2 * (deriv f₁ (s / 2) * f₂ (s / 2) + f₁ (s / 2) * deriv f₂ (s / 2)) *
            (h - s) : ℝ) : ℂ) •
          (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
            exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
      (∫ s in (0 : ℝ)..h,
        (((deriv f₂ s * f₁ (s / 2) + 1 / 2 * f₂ s * deriv f₁ (s / 2)) * (h - s) : ℝ) : ℂ) •
          (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ H₂ *
            exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) -
      (∫ s in (0 : ℝ)..h, (I * ((1 / 2 * f₁ (s / 2) * f₂ (s / 2) ^ 2 * (h - s) : ℝ) : ℂ)) •
        (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
          exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
      (∫ s in (0 : ℝ)..h, (I * ((1 / 4 * f₂ s * f₁ (s / 2) ^ 2 * (h - s) : ℝ) : ℂ)) •
        (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
          exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
      (∫ s in (0 : ℝ)..h, ((1 / 8 * deriv f₁ (s / 2) * deriv f₂ (s / 2) * s * h : ℝ) : ℂ) •
        (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
          exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) +
      (∫ s in (0 : ℝ)..h,
        ((1 / 4 * (deriv f₁ (s / 2) * deriv f₂ (s / 2) +
            1 / 2 * f₁ (s / 2) * iteratedDeriv 2 f₂ (s / 2)) * s * (h - s) : ℝ) : ℂ) •
          (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
            exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
      (∫ s in (0 : ℝ)..h,
        (((1 / 2 * deriv f₂ s * deriv f₁ (s / 2) +
            1 / 8 * f₂ s * iteratedDeriv 2 f₁ (s / 2)) * s * (h - s) : ℝ) : ℂ) •
          (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ H₂ *
            exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 2 * f₁ (s / 2) * f₂ (s / 2) * deriv f₂ (s / 2) * s * (h - s) : ℝ) : ℂ)) •
          (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
            exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 4 * f₂ s * f₁ (s / 2) * deriv f₁ (s / 2) * s * (h - s) : ℝ) : ℂ)) •
          (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
            exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 8 * f₁ (s / 2) * deriv f₂ (s / 2) ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ)) •
          (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
            exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 16 * f₂ s * deriv f₁ (s / 2) ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ)) •
          (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
            exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) := by rfl

private lemma errorKernelStd2_term1 {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {f₁ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (H₁ : B) (h : ℝ) :
    (I * (f₁ h : ℂ)) • H₁ =
      (I * (f₁ 0 : ℂ)) • H₁ + (I * ((h * deriv f₁ 0 : ℝ) : ℂ)) • H₁ +
        ∫ s in (0 : ℝ)..h, (I * ((iteratedDeriv 2 f₁ s * (h - s) : ℝ) : ℂ)) • H₁ := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  have h1 := congrArg (fun r : ℝ ↦ (I * (r : ℂ)) • H₁) (scalar_taylor_two hf₁ h)
  have hint : (I * ((∫ s in (0 : ℝ)..h, iteratedDeriv 2 f₁ s * (h - s) : ℝ) : ℂ)) • H₁ =
      ∫ s in (0 : ℝ)..h, (I * ((iteratedDeriv 2 f₁ s * (h - s) : ℝ) : ℂ)) • H₁ := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_smul_const]
  simpa only [Complex.ofReal_add, Complex.ofReal_mul, mul_add, add_smul, hint] using h1

private lemma errorKernelStd2_half_sub {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (H : B) (h : ℝ) :
    (I * (f (h / 2) : ℂ)) • H + (I * ((h / 2 * deriv f (h / 2) : ℝ) : ℂ)) • H =
      (I * (f 0 : ℂ)) • H + (I * ((h * deriv f 0 : ℝ) : ℂ)) • H +
        ∫ s in (0 : ℝ)..h,
          (I * ((1 / 4 * iteratedDeriv 2 f (s / 2) * (2 * h - s) : ℝ) : ℂ)) • H := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  have h1 := congrArg (fun r : ℝ ↦ (I * (r : ℂ)) • H) (scalar_half_taylor_two hf h)
  have hint : (I * ((∫ s in (0 : ℝ)..h, 1 / 4 * iteratedDeriv 2 f (s / 2) * (2 * h - s) : ℝ) : ℂ)) •
      H = ∫ s in (0 : ℝ)..h,
        (I * ((1 / 4 * iteratedDeriv 2 f (s / 2) * (2 * h - s) : ℝ) : ℂ)) • H := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_smul_const]
  simpa only [Complex.ofReal_add, Complex.ofReal_mul, mul_add, add_smul, hint] using h1

private lemma errorKernelStd2_term4a {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (H₁ H₂ : B) (h : ℝ) :
    (I * ((1 / 2 * f₁ (h / 2) : ℝ) : ℂ)) • expConj H₂ (-(h * f₂ (h / 2))) H₁ =
      (I * ((1 / 2 * f₁ 0 : ℝ) : ℂ)) • H₁ + (I * ((h / 4 * deriv f₁ 0 : ℝ) : ℂ)) • H₁ -
      ((1 / 2 * h * f₁ 0 * f₂ 0 : ℝ) : ℂ) • ad H₁ H₂ +
      (∫ s in (0 : ℝ)..h, (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) * (h - s) : ℝ) : ℂ)) •
        expConj H₂ (-(s * f₂ (s / 2))) H₁) -
      (∫ s in (0 : ℝ)..h,
        ((1 / 2 * (deriv f₁ (s / 2) * f₂ (s / 2) + f₁ (s / 2) * deriv f₂ (s / 2)) *
            (h - s) : ℝ) : ℂ) • expConj H₂ (-(s * f₂ (s / 2))) (ad H₁ H₂)) -
      (∫ s in (0 : ℝ)..h,
        ((1 / 4 * (deriv f₁ (s / 2) * deriv f₂ (s / 2) +
            1 / 2 * f₁ (s / 2) * iteratedDeriv 2 f₂ (s / 2)) * s * (h - s) : ℝ) : ℂ) •
          expConj H₂ (-(s * f₂ (s / 2))) (ad H₁ H₂)) +
      (∫ s in (0 : ℝ)..h, (I * ((1 / 2 * f₁ (s / 2) * f₂ (s / 2) ^ 2 * (h - s) : ℝ) : ℂ)) •
        expConj H₂ (-(s * f₂ (s / 2))) (ad H₂ (ad H₁ H₂))) +
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 2 * f₁ (s / 2) * f₂ (s / 2) * deriv f₂ (s / 2) * s * (h - s) : ℝ) : ℂ)) •
          expConj H₂ (-(s * f₂ (s / 2))) (ad H₂ (ad H₁ H₂))) +
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 8 * f₁ (s / 2) * deriv f₂ (s / 2) ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ)) •
          expConj H₂ (-(s * f₂ (s / 2))) (ad H₂ (ad H₁ H₂))) := by
  have hf1 := contDiff_one_of_two hf₁
  have hf2 := contDiff_one_of_two hf₂
  have hddf1 := hf₁.continuous_iteratedDeriv (m := 2) le_rfl
  have hddf2 := hf₂.continuous_iteratedDeriv (m := 2) le_rfl
  have ht := smul_expConj_mul_taylor_two
    (φ := fun s ↦ (1 / 2 : ℝ) * f₁ (s / 2)) (φ' := fun s ↦ (1 / 4 : ℝ) * deriv f₁ (s / 2))
    (φ'' := fun s ↦ (1 / 8 : ℝ) * iteratedDeriv 2 f₁ (s / 2))
    (ψ := fun s ↦ -f₂ (s / 2)) (ψ' := fun s ↦ -(1 / 2 : ℝ) * deriv f₂ (s / 2))
    (ψ'' := fun s ↦ -(1 / 4 : ℝ) * iteratedDeriv 2 f₂ (s / 2))
    (fun s ↦ ((hasDerivAt_comp_div_two hf1 s).const_mul _).congr_deriv (by ring))
    (fun s ↦ ((hasDerivAt_deriv_comp_div_two hf₁ s).const_mul _).congr_deriv (by ring))
    (by fun_prop) (fun s ↦ (hasDerivAt_comp_div_two hf2 s).neg.congr_deriv (by ring))
    (fun s ↦ ((hasDerivAt_deriv_comp_div_two hf₂ s).const_mul _).congr_deriv (by ring))
    (by fun_prop) H₂ H₁ h
  have had1 : ad H₂ H₁ = -ad H₁ H₂ := ad_comm_neg H₁ H₂
  have had2 : ad H₂ (ad H₂ H₁) = -ad H₂ (ad H₁ H₂) := by rw [had1, ad_neg_right]
  simp_rw [mul_neg, had2, had1, expConj_neg_right, smul_neg, intervalIntegral.integral_neg] at ht
  simp only [zero_div] at ht
  have h0a : (I * ((h * (1 / 4 * deriv f₁ 0) : ℝ) : ℂ)) • H₁ =
      (I * ((h / 4 * deriv f₁ 0 : ℝ) : ℂ)) • H₁ := by
    congr 1; push_cast; ring
  have h0b : -((( -(h * (1 / 2 * f₁ 0) * f₂ 0) : ℝ) : ℂ) • ad H₁ H₂) =
      ((1 / 2 * h * f₁ 0 * f₂ 0 : ℝ) : ℂ) • ad H₁ H₂ := by
    rw [← neg_smul]; congr 1; push_cast; ring
  have hi2 :
      (∫ x in (0 : ℝ)..h,
        (((-(2 * (1 / 4 * deriv f₁ (x / 2)) * f₂ (x / 2)) +
          2 * (1 / 2 * f₁ (x / 2)) * (-(1 / 2) * deriv f₂ (x / 2))) * (h - x) : ℝ) : ℂ) •
          expConj H₂ (-(x * f₂ (x / 2))) (ad H₁ H₂)) =
      -(∫ s in (0 : ℝ)..h,
        ((1 / 2 * (deriv f₁ (s / 2) * f₂ (s / 2) + f₁ (s / 2) * deriv f₂ (s / 2)) *
            (h - s) : ℝ) : ℂ) • expConj H₂ (-(s * f₂ (s / 2))) (ad H₁ H₂)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← neg_smul]; congr 1; push_cast; ring
  have hi3 :
      (∫ x in (0 : ℝ)..h,
        (((2 * (1 / 4 * deriv f₁ (x / 2)) * (-(1 / 2) * deriv f₂ (x / 2)) +
          1 / 2 * f₁ (x / 2) * (-(1 / 4) * iteratedDeriv 2 f₂ (x / 2))) * x * (h - x) : ℝ) : ℂ) •
          expConj H₂ (-(x * f₂ (x / 2))) (ad H₁ H₂)) =
      -(∫ s in (0 : ℝ)..h,
        ((1 / 4 * (deriv f₁ (s / 2) * deriv f₂ (s / 2) +
            1 / 2 * f₁ (s / 2) * iteratedDeriv 2 f₂ (s / 2)) * s * (h - s) : ℝ) : ℂ) •
          expConj H₂ (-(s * f₂ (s / 2))) (ad H₁ H₂)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← neg_smul]; congr 1; push_cast; ring
  have hi4 := integral_congr_smul_expConj
    (c₁ := fun s ↦ I * ((1 / 2 * f₁ (s / 2) * (-f₂ (s / 2)) ^ 2 * (h - s) : ℝ) : ℂ))
    (c₂ := fun s ↦ I * ((1 / 2 * f₁ (s / 2) * f₂ (s / 2) ^ 2 * (h - s) : ℝ) : ℂ))
    (fun s ↦ by congr 1; push_cast; ring) H₂ (fun s ↦ -(s * f₂ (s / 2))) (ad H₂ (ad H₁ H₂)) h
  have hi5 := integral_congr_smul_expConj
    (c₁ := fun s ↦ I * ((-(2 * (1 / 2 * f₁ (s / 2)) * f₂ (s / 2)) *
      (-(1 / 2) * deriv f₂ (s / 2)) * s * (h - s) : ℝ) : ℂ))
    (c₂ := fun s ↦ I * ((1 / 2 * f₁ (s / 2) * f₂ (s / 2) *
      deriv f₂ (s / 2) * s * (h - s) : ℝ) : ℂ))
    (fun s ↦ by congr 1; push_cast; ring) H₂ (fun s ↦ -(s * f₂ (s / 2))) (ad H₂ (ad H₁ H₂)) h
  have hi6 := integral_congr_smul_expConj
    (c₁ := fun s ↦ I * ((1 / 2 * f₁ (s / 2) *
      (-(1 / 2) * deriv f₂ (s / 2)) ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ))
    (c₂ := fun s ↦ I * ((1 / 8 * f₁ (s / 2) *
      deriv f₂ (s / 2) ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ))
    (fun s ↦ by congr 1; push_cast; ring) H₂ (fun s ↦ -(s * f₂ (s / 2))) (ad H₂ (ad H₁ H₂)) h
  rw [ht, h0a, h0b, hi2, hi3, hi4, hi5, hi6]
  abel

private lemma errorKernelStd2_term4b {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (H₁ H₂ : B) (h : ℝ) :
    (I * ((h / 4 * deriv f₁ (h / 2) : ℝ) : ℂ)) • expConj H₂ (-(h * f₂ (h / 2))) H₁ =
      (I * ((h / 4 * deriv f₁ 0 : ℝ) : ℂ)) • H₁ +
      (∫ s in (0 : ℝ)..h, (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) * h : ℝ) : ℂ)) •
        expConj H₂ (-(s * f₂ (s / 2))) H₁) -
      (∫ s in (0 : ℝ)..h, ((1 / 4 * deriv f₁ (s / 2) * f₂ (s / 2) * h : ℝ) : ℂ) •
        expConj H₂ (-(s * f₂ (s / 2))) (ad H₁ H₂)) -
      (∫ s in (0 : ℝ)..h, ((1 / 8 * deriv f₁ (s / 2) * deriv f₂ (s / 2) * s * h : ℝ) : ℂ) •
        expConj H₂ (-(s * f₂ (s / 2))) (ad H₁ H₂)) := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  have hf2_c := hf₂.continuous
  have hdf1_c := (contDiff_one_of_two hf₁).continuous_deriv le_rfl
  have hdf2_c := hf₂.continuous_deriv le_rfl
  have hddf1_c := hf₁.continuous_iteratedDeriv (m := 2) le_rfl
  let g : ℝ → ℝ := fun s ↦ -(s * f₂ (s / 2))
  let g' : ℝ → ℝ := fun s ↦ -f₂ (s / 2) - s / 2 * deriv f₂ (s / 2)
  have hg : ∀ s, HasDerivAt g (g' s) s := fun s ↦
    ((hasDerivAt_id s).fun_mul (hasDerivAt_comp_div_two hf₂ s)).neg.congr_deriv
      (by simp only [id, g']; ring)
  let C : ℝ → B := fun s ↦ expConj H₂ (g s) H₁
  let C₁ : ℝ → B := fun s ↦ expConj H₂ (g s) (ad H₁ H₂)
  let ψ : ℝ → B := fun s ↦ (I * ((1 / 4 * deriv f₁ (s / 2) : ℝ) : ℂ)) • C s
  let ψ' : ℝ → B := fun s ↦
    (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) : ℝ) : ℂ)) • C s -
      ((1 / 4 * deriv f₁ (s / 2) * (f₂ (s / 2) + s / 2 * deriv f₂ (s / 2)) : ℝ) : ℂ) • C₁ s
  have hψ : ∀ s, HasDerivAt ψ (ψ' s) s := fun s ↦ by
    have hC : HasDerivAt C ((I * (g' s : ℂ)) • (-C₁ s)) s := by
      simpa only [C, C₁, expConj_def, ad_comm_neg H₁ H₂, mul_neg, neg_mul] using
        hasDerivAt_exp_I_smul_conj (hg s) H₂ H₁
    have hsc : HasDerivAt (fun u : ℝ ↦ I * ((1 / 4 * deriv f₁ (u / 2) : ℝ) : ℂ))
        (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) : ℝ) : ℂ)) s :=
      hasDerivAt_ofReal_mul_I
        (((hasDerivAt_deriv_comp_div_two hf₁ s).const_mul (1 / 4 : ℝ)).congr_deriv (by ring))
    refine (hasDerivAt_complex_smul hsc hC).congr_deriv ?_
    simp only [ψ', g', smul_smul, smul_neg, sub_eq_add_neg, ← neg_smul]
    congr 2; push_cast
    calc I * (1 / 4 * ↑(deriv f₁ (s / 2))) *
          -(I * (-↑(f₂ (s / 2)) - ↑s / 2 * ↑(deriv f₂ (s / 2))))
        = (I * I) * (1 / 4 * ↑(deriv f₁ (s / 2)) *
            (↑(f₂ (s / 2)) + ↑s / 2 * ↑(deriv f₂ (s / 2)))) := by ring
      _ = -(1 / 4 * ↑(deriv f₁ (s / 2)) * (↑(f₂ (s / 2)) + ↑s / 2 * ↑(deriv f₂ (s / 2)))) := by
          rw [Complex.I_mul_I]; ring
  have hg_c : Continuous g := (continuous_id.mul (hf2_c.comp (continuous_id.div_const 2))).neg
  have hC_cont : Continuous C := continuous_expConj hg_c H₂ H₁
  have hC₁_cont : Continuous C₁ := continuous_expConj hg_c H₂ (ad H₁ H₂)
  have hψ'_cont : Continuous ψ' :=
    ((by fun_prop : Continuous fun s : ℝ ↦
        I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) : ℝ) : ℂ)).smul hC_cont).sub
      ((by fun_prop : Continuous fun s : ℝ ↦ ((1 / 4 * deriv f₁ (s / 2) *
        (f₂ (s / 2) + s / 2 * deriv f₂ (s / 2)) : ℝ) : ℂ)).smul hC₁_cont)
  have hlin := mul_hasDerivAt_order_one hψ hψ'_cont h
  have hlhs : h • ψ h = (I * ((h / 4 * deriv f₁ (h / 2) : ℝ) : ℂ)) • C h := by
    simp only [ψ, ← Complex.coe_smul h, smul_smul]; congr 1; push_cast; ring
  have h0 : h • ψ 0 = (I * ((h / 4 * deriv f₁ 0 : ℝ) : ℂ)) • H₁ := by
    simp only [ψ, C, g, zero_div, zero_mul, neg_zero, expConj_zero, ← Complex.coe_smul h, smul_smul]
    congr 1; push_cast; ring
  let p₀ : ℝ → ℂ := fun s ↦ I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) * h : ℝ) : ℂ)
  let q₁ : ℝ → ℂ := fun s ↦ ((1 / 4 * deriv f₁ (s / 2) * f₂ (s / 2) * h : ℝ) : ℂ)
  let q₂ : ℝ → ℂ := fun s ↦ ((1 / 8 * deriv f₁ (s / 2) * deriv f₂ (s / 2) * s * h : ℝ) : ℂ)
  have hp₀ : Continuous p₀ := by fun_prop
  have hq₁ : Continuous q₁ := by fun_prop
  have hq₂ : Continuous q₂ := by fun_prop
  have hpC : IntervalIntegrable (fun s ↦ p₀ s • C s) MeasureTheory.volume 0 h :=
    (hp₀.smul hC_cont).intervalIntegrable 0 h
  have hqC : IntervalIntegrable (fun s ↦ (q₁ s + q₂ s) • C₁ s) MeasureTheory.volume 0 h :=
    ((hq₁.add hq₂).smul hC₁_cont).intervalIntegrable 0 h
  have hint0 : (∫ s in (0 : ℝ)..h, h • ψ' s) =
      (∫ s in (0 : ℝ)..h, p₀ s • C s) - (∫ s in (0 : ℝ)..h, q₁ s • C₁ s) -
        (∫ s in (0 : ℝ)..h, q₂ s • C₁ s) := by
    rw [sub_sub, ← integral_add_smul hq₁ hq₂ hC₁_cont h, ← intervalIntegral.integral_sub hpC hqC]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [ψ', p₀, q₁, q₂, smul_sub, ← Complex.coe_smul h, smul_smul]
    congr 2 <;> · push_cast; ring
  change _ = (I * ((h / 4 * deriv f₁ 0 : ℝ) : ℂ)) • H₁ +
    (∫ s in (0 : ℝ)..h, p₀ s • C s) - (∫ s in (0 : ℝ)..h, q₁ s • C₁ s) -
    (∫ s in (0 : ℝ)..h, q₂ s • C₁ s)
  rw [← hlhs, hlin, h0, hint0]
  abel

private lemma errorKernelStd2_term5 {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (H₁ H₂ : B) (h : ℝ) :
    (I * (f₂ h : ℂ)) • expConj H₁ (h / 2 * f₁ (h / 2)) H₂ =
      (I * (f₂ 0 : ℂ)) • H₂ + (I * ((h * deriv f₂ 0 : ℝ) : ℂ)) • H₂ -
      ((1 / 2 * h * f₂ 0 * f₁ 0 : ℝ) : ℂ) • ad H₁ H₂ +
      (∫ s in (0 : ℝ)..h, (I * ((iteratedDeriv 2 f₂ s * (h - s) : ℝ) : ℂ)) •
        expConj H₁ (s / 2 * f₁ (s / 2)) H₂) -
      (∫ s in (0 : ℝ)..h,
        (((deriv f₂ s * f₁ (s / 2) + 1 / 2 * f₂ s * deriv f₁ (s / 2)) * (h - s) : ℝ) : ℂ) •
          expConj H₁ (s / 2 * f₁ (s / 2)) (ad H₁ H₂)) -
      (∫ s in (0 : ℝ)..h,
        (((1 / 2 * deriv f₂ s * deriv f₁ (s / 2) +
            1 / 8 * f₂ s * iteratedDeriv 2 f₁ (s / 2)) * s * (h - s) : ℝ) : ℂ) •
          expConj H₁ (s / 2 * f₁ (s / 2)) (ad H₁ H₂)) -
      (∫ s in (0 : ℝ)..h, (I * ((1 / 4 * f₂ s * f₁ (s / 2) ^ 2 * (h - s) : ℝ) : ℂ)) •
        expConj H₁ (s / 2 * f₁ (s / 2)) (ad H₁ (ad H₁ H₂))) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 4 * f₂ s * f₁ (s / 2) * deriv f₁ (s / 2) * s * (h - s) : ℝ) : ℂ)) •
          expConj H₁ (s / 2 * f₁ (s / 2)) (ad H₁ (ad H₁ H₂))) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 16 * f₂ s * deriv f₁ (s / 2) ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ)) •
          expConj H₁ (s / 2 * f₁ (s / 2)) (ad H₁ (ad H₁ H₂))) := by
  have hf1 := contDiff_one_of_two hf₁
  have hf2 := contDiff_one_of_two hf₂
  have hddf1 := hf₁.continuous_iteratedDeriv (m := 2) le_rfl
  have hddf2 := hf₂.continuous_iteratedDeriv (m := 2) le_rfl
  have ht := smul_expConj_mul_taylor_two
    (φ := f₂) (φ' := deriv f₂) (φ'' := iteratedDeriv 2 f₂)
    (ψ := fun s ↦ (1 / 2 : ℝ) * f₁ (s / 2)) (ψ' := fun s ↦ (1 / 4 : ℝ) * deriv f₁ (s / 2))
    (ψ'' := fun s ↦ (1 / 8 : ℝ) * iteratedDeriv 2 f₁ (s / 2))
    (fun s ↦ hasDerivAt_of_contDiff_one hf2 s) (fun s ↦ hasDerivAt_deriv_of_contDiff_two hf₂ s)
    hddf2 (fun s ↦ ((hasDerivAt_comp_div_two hf1 s).const_mul _).congr_deriv (by ring))
    (fun s ↦ ((hasDerivAt_deriv_comp_div_two hf₁ s).const_mul _).congr_deriv (by ring))
    (by fun_prop) H₁ H₂ h
  have harg : ∀ s : ℝ, s * (1 / 2 * f₁ (s / 2)) = s / 2 * f₁ (s / 2) := fun s ↦ by ring
  simp_rw [harg] at ht
  have h0b : ((h * f₂ 0 * (1 / 2 * f₁ (0 / 2)) : ℝ) : ℂ) • ad H₁ H₂ =
      ((1 / 2 * h * f₂ 0 * f₁ 0 : ℝ) : ℂ) • ad H₁ H₂ := by
    simp only [zero_div]; congr 2; ring
  have hi2 := integral_congr_smul_expConj
    (c₁ := fun s ↦ ((2 * deriv f₂ s * (1 / 2 * f₁ (s / 2)) +
      2 * f₂ s * (1 / 4 * deriv f₁ (s / 2))) * (h - s) : ℝ))
    (c₂ := fun s ↦ ((deriv f₂ s * f₁ (s / 2) + 1 / 2 * f₂ s * deriv f₁ (s / 2)) * (h - s) : ℝ))
    (fun s ↦ by congr 1; ring) H₁ (fun s ↦ s / 2 * f₁ (s / 2)) (ad H₁ H₂) h
  have hi3 := integral_congr_smul_expConj
    (c₁ := fun s ↦ ((2 * deriv f₂ s * (1 / 4 * deriv f₁ (s / 2)) +
      f₂ s * (1 / 8 * iteratedDeriv 2 f₁ (s / 2))) * s * (h - s) : ℝ))
    (c₂ := fun s ↦ ((1 / 2 * deriv f₂ s * deriv f₁ (s / 2) +
      1 / 8 * f₂ s * iteratedDeriv 2 f₁ (s / 2)) * s * (h - s) : ℝ))
    (fun s ↦ by congr 1; ring) H₁ (fun s ↦ s / 2 * f₁ (s / 2)) (ad H₁ H₂) h
  have hi4 := integral_congr_smul_expConj
    (c₁ := fun s ↦ I * ((f₂ s * (1 / 2 * f₁ (s / 2)) ^ 2 * (h - s) : ℝ) : ℂ))
    (c₂ := fun s ↦ I * ((1 / 4 * f₂ s * f₁ (s / 2) ^ 2 * (h - s) : ℝ) : ℂ))
    (fun s ↦ by congr 1; push_cast; ring) H₁ (fun s ↦ s / 2 * f₁ (s / 2)) (ad H₁ (ad H₁ H₂)) h
  have hi5 := integral_congr_smul_expConj
    (c₁ := fun s ↦ I * ((2 * f₂ s * (1 / 2 * f₁ (s / 2)) *
      (1 / 4 * deriv f₁ (s / 2)) * s * (h - s) : ℝ) : ℂ))
    (c₂ := fun s ↦ I * ((1 / 4 * f₂ s * f₁ (s / 2) * deriv f₁ (s / 2) * s * (h - s) : ℝ) : ℂ))
    (fun s ↦ by congr 1; push_cast; ring) H₁ (fun s ↦ s / 2 * f₁ (s / 2)) (ad H₁ (ad H₁ H₂)) h
  have hi6 := integral_congr_smul_expConj
    (c₁ := fun s ↦ I * ((f₂ s * (1 / 4 * deriv f₁ (s / 2)) ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ))
    (c₂ := fun s ↦ I * ((1 / 16 * f₂ s * deriv f₁ (s / 2) ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ))
    (fun s ↦ by congr 1; push_cast; ring) H₁ (fun s ↦ s / 2 * f₁ (s / 2)) (ad H₁ (ad H₁ H₂)) h
  rw [ht, h0b, hi2, hi3, hi4, hi5, hi6]

/-- Equivalence between `errorKernelStd2` and its second-order Taylor integral expansion
`errorKernelStd2Expanded` (corrected ). -/
theorem errorKernelStd2_eq_expanded {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (H₁ H₂ : B) (h : ℝ) :
    errorKernelStd2 f₁ f₂ H₁ H₂ h = errorKernelStd2Expanded f₁ f₂ H₁ H₂ h := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  have hddf1_c := hf₁.continuous_iteratedDeriv (m := 2) le_rfl
  have hf2_c := hf₂.continuous
  have h1 := errorKernelStd2_term1 hf₁ H₁ h
  have h23 := errorKernelStd2_half_sub hf₁ H₁ h
  have h6 := errorKernelStd2_half_sub hf₂ H₂ h
  have h4a := errorKernelStd2_term4a hf₁ hf₂ H₁ H₂ h
  have h4b := errorKernelStd2_term4b hf₁ (contDiff_one_of_two hf₂) H₁ H₂ h
  have h5 := errorKernelStd2_term5 hf₁ hf₂ H₁ H₂ h
  have hC₂_cont : Continuous (fun s ↦ expConj H₂ (-(s * f₂ (s / 2))) H₁) :=
    continuous_expConj (continuous_id.mul (hf2_c.comp (continuous_id.div_const 2))).neg H₂ H₁
  have h23_scale :
      (I * ((1 / 2 * f₁ (h / 2) : ℝ) : ℂ)) • H₁ + (I * ((h / 4 * deriv f₁ (h / 2) : ℝ) : ℂ)) • H₁ =
        (I * ((1 / 2 * f₁ 0 : ℝ) : ℂ)) • H₁ + (I * ((h / 2 * deriv f₁ 0 : ℝ) : ℂ)) • H₁ +
        ∫ s in (0 : ℝ)..h,
          (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) * (2 * h - s) : ℝ) : ℂ)) • H₁ := by
    have hs := congrArg ((1 / 2 : ℂ) • ·) h23
    have hint23 :
        (1 / 2 : ℂ) • (∫ s in (0 : ℝ)..h,
          (I * ((1 / 4 * iteratedDeriv 2 f₁ (s / 2) * (2 * h - s) : ℝ) : ℂ)) • H₁) =
          ∫ s in (0 : ℝ)..h,
            (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) * (2 * h - s) : ℝ) : ℂ)) • H₁ := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [smul_smul]; congr 1; push_cast; ring
    have hsc : ∀ (a b : ℝ), ((1 / 2 : ℂ) * (I * (a : ℂ)) = I * (b : ℂ)) →
        ((1 / 2 : ℂ) * (I * (a : ℂ))) • H₁ = (I * (b : ℂ)) • H₁ := fun _ _ e ↦ congrArg (· • H₁) e
    simp only [smul_add, smul_smul, hint23] at hs
    rw [hsc (f₁ (h / 2)) (1 / 2 * f₁ (h / 2)) (by push_cast; ring),
      hsc (h / 2 * deriv f₁ (h / 2)) (h / 4 * deriv f₁ (h / 2)) (by push_cast; ring),
      hsc (f₁ 0) (1 / 2 * f₁ 0) (by push_cast; ring),
      hsc (h * deriv f₁ 0) (h / 2 * deriv f₁ 0) (by push_cast; ring)] at hs
    exact hs
  have h4_comb_int :
      (∫ s in (0 : ℝ)..h, (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) * (h - s) : ℝ) : ℂ)) •
        expConj H₂ (-(s * f₂ (s / 2))) H₁) +
      (∫ s in (0 : ℝ)..h, (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) * h : ℝ) : ℂ)) •
        expConj H₂ (-(s * f₂ (s / 2))) H₁) =
      ∫ s in (0 : ℝ)..h, (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) * (2 * h - s) : ℝ) : ℂ)) •
        expConj H₂ (-(s * f₂ (s / 2))) H₁ := by
    rw [← integral_add_smul (by fun_prop) (by fun_prop) hC₂_cont h]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    congr 1; push_cast; ring
  have hcancel :
      (I * (f₁ 0 : ℂ)) • H₁ - (I * ((1 / 2 * f₁ 0 : ℝ) : ℂ)) • H₁ -
        (I * ((1 / 2 * f₁ 0 : ℝ) : ℂ)) • H₁ +
      ((I * ((h * deriv f₁ 0 : ℝ) : ℂ)) • H₁ - (I * ((h / 2 * deriv f₁ 0 : ℝ) : ℂ)) • H₁ -
        (I * ((h / 4 * deriv f₁ 0 : ℝ) : ℂ)) • H₁ - (I * ((h / 4 * deriv f₁ 0 : ℝ) : ℂ)) • H₁) +
      (((1 / 2 * h * f₁ 0 * f₂ 0 : ℝ) : ℂ) • ad H₁ H₂ -
        ((1 / 2 * h * f₂ 0 * f₁ 0 : ℝ) : ℂ) • ad H₁ H₂) = 0 := by
    have ha : (I * (f₁ 0 : ℂ)) • H₁ - (I * ((1 / 2 * f₁ 0 : ℝ) : ℂ)) • H₁ -
        (I * ((1 / 2 * f₁ 0 : ℝ) : ℂ)) • H₁ = 0 := by
      rw [← sub_smul, ← sub_smul]; convert zero_smul ℂ H₁; push_cast; ring
    have hb : (I * ((h * deriv f₁ 0 : ℝ) : ℂ)) • H₁ - (I * ((h / 2 * deriv f₁ 0 : ℝ) : ℂ)) • H₁ -
        (I * ((h / 4 * deriv f₁ 0 : ℝ) : ℂ)) • H₁ - (I * ((h / 4 * deriv f₁ 0 : ℝ) : ℂ)) • H₁ =
        0 := by
      rw [← sub_smul, ← sub_smul, ← sub_smul]; convert zero_smul ℂ H₁; push_cast; ring
    have hc : ((1 / 2 * h * f₁ 0 * f₂ 0 : ℝ) : ℂ) • ad H₁ H₂ -
        ((1 / 2 * h * f₂ 0 * f₁ 0 : ℝ) : ℂ) • ad H₁ H₂ = 0 := by
      rw [← sub_smul]; convert zero_smul ℂ (ad H₁ H₂); push_cast; ring
    rw [ha, hb, hc, add_zero, add_zero]
  have hsplit :
      errorKernelStd2 f₁ f₂ H₁ H₂ h =
        (I * (f₁ h : ℂ)) • H₁ -
        ((I * ((1 / 2 * f₁ (h / 2) : ℝ) : ℂ)) • H₁ +
          (I * ((h / 4 * deriv f₁ (h / 2) : ℝ) : ℂ)) • H₁) -
        ((I * ((1 / 2 * f₁ (h / 2) : ℝ) : ℂ)) • expConj H₂ (-(h * f₂ (h / 2))) H₁ +
          (I * ((h / 4 * deriv f₁ (h / 2) : ℝ) : ℂ)) • expConj H₂ (-(h * f₂ (h / 2))) H₁) +
        (I * (f₂ h : ℂ)) • expConj H₁ (h / 2 * f₁ (h / 2)) H₂ -
        ((I * (f₂ (h / 2) : ℂ)) • H₂ + (I * ((h / 2 * deriv f₂ (h / 2) : ℝ) : ℂ)) • H₂) := by
    simp only [errorKernelStd2_apply, expConj_def, Complex.ofReal_neg, mul_neg, neg_neg,
      Complex.ofReal_add, mul_add, add_smul]
    abel
  have hrearrange :
      ∀ (A₀ A₁ A₂ B₀ B₁ C₀ C₁ D₀ D₁ E₀ F₀ K₁ K₂ K₃ K₄a K₄b
          J₅ J₆ J₇ J₈ J₉ J₁₀ J₁₁ J₁₂ J₁₃ J₁₄ J₁₅ J₁₆ J₁₇ : B),
        (A₀ + B₀ + K₁) - (A₁ + B₁ + K₂) -
          ((A₂ + C₀ - D₀ + K₄a - J₇ - J₁₂ + J₉ + J₁₄ + J₁₆) + (C₁ + K₄b - J₅ - J₁₁)) +
          (E₀ + F₀ - D₁ + J₆ - J₈ - J₁₃ - J₁₀ - J₁₅ - J₁₇) - (E₀ + F₀ + K₃) =
        (A₀ - A₁ - A₂ + (B₀ - B₁ - C₀ - C₁) + (D₀ - D₁)) +
        (K₁ - K₂ - K₃ - (K₄a + K₄b) + J₅ + J₆ + J₇ - J₈ - J₉ - J₁₀ + J₁₁ + J₁₂ -
          J₁₃ - J₁₄ - J₁₅ - J₁₆ - J₁₇) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by abel
  rw [hsplit, h1, h23_scale, h4a, h4b, h5, h6, errorKernelStd2Expanded_apply]
  simp_rw [← expConj_neg, ← expConj_def]
  rw [hrearrange, hcancel, zero_add, h4_comb_int]

/-- **Error representation of the second-order standard Trotter formula**: for `C¹` scalar
controls `f₁, f₂` and `0 ≤ h`,
`stdTrotter2 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0 =
  ∫ s in 0..h, exactPropagator f₁ f₂ H₁ H₂ h s * exp(-(I s / 2) f₁(s/2) H₁) *
    errorKernelStd2 f₁ f₂ H₁ H₂ s * exp(-I s f₂(s/2) H₂) * exp(-(I s / 2) f₁(s/2) H₁)`. -/
theorem error_rep_std2 {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (H₁ H₂ : B)
    {h : ℝ} (hh : 0 ≤ h) :
    stdTrotter2 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0 =
      ∫ s in (0 : ℝ)..h,
        exactPropagator f₁ f₂ H₁ H₂ h s *
          exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) *
          errorKernelStd2 f₁ f₂ H₁ H₂ s *
          exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) *
          exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) := by
  let : NormedAlgebra ℝ B := .restrictScalars ℝ ℂ B
  have hf1_c := hf₁.continuous
  have hf2_c := hf₂.continuous
  have hdf1_c := hf₁.continuous_deriv le_rfl
  have hdf2_c := hf₂.continuous_deriv le_rfl
  let U_tilde : ℝ → B := fun τ ↦ stdTrotter2 f₁ f₂ H₁ H₂ τ 0
  let R : ℝ → B := fun s ↦
    exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * errorKernelStd2 f₁ f₂ H₁ H₂ s *
      exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) *
      exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁)
  have hK_cont : Continuous (fun s ↦ errorKernelStd2 f₁ f₂ H₁ H₂ s) := by
    have hconj2 : Continuous (fun s ↦ expConj H₂ (-(s * f₂ (s / 2))) H₁) :=
      continuous_expConj (continuous_id.mul (hf2_c.comp (continuous_id.div_const 2))).neg H₂ H₁
    have hconj1 : Continuous (fun s ↦ expConj H₁ (s / 2 * f₁ (s / 2)) H₂) :=
      continuous_expConj
        ((continuous_id.div_const 2).mul (hf1_c.comp (continuous_id.div_const 2))) H₁ H₂
    simp_rw [errorKernelStd2_apply, ← expConj_neg, ← expConj_def]
    exact ((((((by fun_prop : Continuous fun s : ℝ ↦ I * (f₁ s : ℂ)).smul
      continuous_const).sub
      ((by fun_prop : Continuous fun s : ℝ ↦
        I * ((1 / 2 * f₁ (s / 2) : ℝ) : ℂ)).smul continuous_const)).sub
      ((by fun_prop : Continuous fun s : ℝ ↦
        I * ((s / 4 * deriv f₁ (s / 2) : ℝ) : ℂ)).smul continuous_const)).sub
      ((by fun_prop : Continuous fun s : ℝ ↦
        I * ((1 / 2 * f₁ (s / 2) + s / 4 * deriv f₁ (s / 2) : ℝ) : ℂ)).smul hconj2)).add
      ((by fun_prop : Continuous fun s : ℝ ↦ I * (f₂ s : ℂ)).smul hconj1)).sub
      ((by fun_prop : Continuous fun s : ℝ ↦
        I * ((f₂ (s / 2) + s / 2 * deriv f₂ (s / 2) : ℝ) : ℂ)).smul continuous_const)
  have hR_cont : Continuous R :=
    (((continuous_exp_neg_I_smul
      ((continuous_id.div_const 2).mul (hf1_c.comp (continuous_id.div_const 2))) H₁).mul
      hK_cont).mul
      (continuous_exp_neg_I_smul
        (continuous_id.mul (hf2_c.comp (continuous_id.div_const 2))) H₂)).mul
      (continuous_exp_neg_I_smul
        ((continuous_id.div_const 2).mul (hf1_c.comp (continuous_id.div_const 2))) H₁)
  have hderiv : ∀ τ ∈ Set.Icc (0 : ℝ) h,
      HasDerivAt U_tilde (controlGenerator f₁ f₂ H₁ H₂ τ * U_tilde τ + R τ) τ := fun τ _ ↦ by
    have hhalf : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2 : ℝ) τ := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id τ).mul_const (2 : ℝ)⁻¹
    have hg₁ : HasDerivAt (fun t ↦ t / 2 * f₁ (t / 2))
        (1 / 2 * f₁ (τ / 2) + τ / 4 * deriv f₁ (τ / 2)) τ :=
      (hhalf.fun_mul (hasDerivAt_comp_div_two hf₁ τ)).congr_deriv (by ring)
    have hg₂ : HasDerivAt (fun t ↦ t * f₂ (t / 2))
        (f₂ (τ / 2) + τ / 2 * deriv f₂ (τ / 2)) τ :=
      ((hasDerivAt_id τ).fun_mul (hasDerivAt_comp_div_two hf₂ τ)).congr_deriv
        (by simp only [id]; ring)
    have hA₁ := hasDerivAt_exp_neg_I_smul hg₁ H₁
    have hA₂ := hasDerivAt_exp_neg_I_smul hg₂ H₂
    have hU_eq : U_tilde =
        ((fun t ↦ exp (-(I * ((t / 2 * f₁ (t / 2) : ℝ) : ℂ)) • H₁)) *
          (fun t ↦ exp (-(I * ((t * f₂ (t / 2) : ℝ) : ℂ)) • H₂))) *
          (fun t ↦ exp (-(I * ((t / 2 * f₁ (t / 2) : ℝ) : ℂ)) • H₁)) := by
      ext t; simp [U_tilde, stdTrotter2_def]
    rw [hU_eq]
    refine ((hA₁.mul hA₂).mul hA₁).congr_deriv ?_
    dsimp only [R]
    simp only [Pi.mul_apply, controlGenerator_apply]
    set E₁ := exp (-(I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁)
    set E₁p := exp ((I * ((τ / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁)
    set E₂ := exp (-(I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂)
    set E₂p := exp ((I * ((τ * f₂ (τ / 2) : ℝ) : ℂ)) • H₂)
    set α : ℂ := ((1 / 2 * f₁ (τ / 2) + τ / 4 * deriv f₁ (τ / 2) : ℝ) : ℂ)
    set β : ℂ := ((f₂ (τ / 2) + τ / 2 * deriv f₂ (τ / 2) : ℝ) : ℂ)
    have hE₁_inv : E₁ * E₁p = 1 := exp_neg_I_smul_mul_pos H₁ (τ / 2 * f₁ (τ / 2))
    have hE₂_inv : E₂p * E₂ = 1 := exp_I_smul_mul_neg H₂ (τ * f₂ (τ / 2))
    have hH₁E₁ : E₁ * H₁ = H₁ * E₁ := exp_neg_I_smul_mul_self H₁ (τ / 2 * f₁ (τ / 2))
    have hα_split :
        (I * ((1 / 2 * f₁ (τ / 2) : ℝ) : ℂ)) • H₁ + (I * ((τ / 4 * deriv f₁ (τ / 2) : ℝ) : ℂ)) •
          H₁ = (I * α) • H₁ := by
      rw [← add_smul]; congr 1; simp only [α, Complex.ofReal_add, mul_add]
    have hK_eq : errorKernelStd2 f₁ f₂ H₁ H₂ τ =
        (I * (f₁ τ : ℂ)) • H₁ - (I * α) • H₁ - (I * α) • (E₂ * H₁ * E₂p) +
          (I * (f₂ τ : ℂ)) • (E₁p * H₂ * E₁) - (I * β) • H₂ := by
      rw [errorKernelStd2_apply, ← hα_split]; abel
    have hR_eval : E₁ * errorKernelStd2 f₁ f₂ H₁ H₂ τ * E₂ * E₁ =
        ((I * (f₁ τ : ℂ)) • H₁) * E₁ * E₂ * E₁ - ((I * α) • H₁) * E₁ * E₂ * E₁ -
          E₁ * E₂ * ((I * α) • H₁) * E₁ + ((I * (f₂ τ : ℂ)) • H₂) * E₁ * E₂ * E₁ -
          E₁ * ((I * β) • H₂) * E₂ * E₁ := by
      have ht1 : E₁ * ((I * (f₁ τ : ℂ)) • H₁) * E₂ * E₁ =
          ((I * (f₁ τ : ℂ)) • H₁) * E₁ * E₂ * E₁ := by
        rw [mul_smul_comm, hH₁E₁, ← smul_mul_assoc]
      have ht2 : E₁ * ((I * α) • H₁) * E₂ * E₁ = ((I * α) • H₁) * E₁ * E₂ * E₁ := by
        rw [mul_smul_comm, hH₁E₁, ← smul_mul_assoc]
      have ht3 : E₁ * ((I * α) • (E₂ * H₁ * E₂p)) * E₂ * E₁ = E₁ * E₂ * ((I * α) • H₁) * E₁ := by
        rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm (I * α) (E₁ * E₂),
          smul_mul_assoc]
        congr 1
        calc E₁ * (E₂ * H₁ * E₂p) * E₂ * E₁
            = E₁ * E₂ * H₁ * (E₂p * E₂) * E₁ := by simp only [mul_assoc]
          _ = E₁ * E₂ * H₁ * E₁ := by rw [hE₂_inv, mul_one]
      have ht4 : E₁ * ((I * (f₂ τ : ℂ)) • (E₁p * H₂ * E₁)) * E₂ * E₁ =
          ((I * (f₂ τ : ℂ)) • H₂) * E₁ * E₂ * E₁ := by
        rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
          smul_mul_assoc]
        congr 1
        calc E₁ * (E₁p * H₂ * E₁) * E₂ * E₁
            = (E₁ * E₁p) * H₂ * E₁ * E₂ * E₁ := by simp only [mul_assoc]
          _ = H₂ * E₁ * E₂ * E₁ := by rw [hE₁_inv, one_mul]
      rw [hK_eq]
      simp only [mul_sub, mul_add, sub_mul, add_mul]
      rw [ht1, ht2, ht3, ht4]
    rw [hR_eval]
    simp only [sub_mul, add_mul, neg_smul, neg_mul, mul_neg, mul_assoc]
    abel
  have hsub := exactPropagator_sub_of_hasDerivAt hf1_c hf2_c H₁ H₂ hh
    (by simp [U_tilde, stdTrotter2_def]) hR_cont.continuousOn hderiv
  simpa only [U_tilde, R, mul_assoc] using hsub

/-- **Expanded error representation of the second-order standard Trotter formula
(, corrected )**: for `C²` scalar controls `f₁, f₂`
and `0 ≤ h`,
`stdTrotter2 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0 =
  ∫ s in 0..h, exactPropagator f₁ f₂ H₁ H₂ h s * exp(-(I s / 2) f₁(s/2) H₁) *
    errorKernelStd2Expanded f₁ f₂ H₁ H₂ s * exp(-I s f₂(s/2) H₂) *
    exp(-(I s / 2) f₁(s/2) H₁)`. -/
theorem error_rep_std2_expanded {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (H₁ H₂ : B) {h : ℝ} (hh : 0 ≤ h) :
    stdTrotter2 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0 =
      ∫ s in (0 : ℝ)..h,
        exactPropagator f₁ f₂ H₁ H₂ h s *
          exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) *
          errorKernelStd2Expanded f₁ f₂ H₁ H₂ s *
          exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) *
          exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) := by
  rw [error_rep_std2 (contDiff_one_of_two hf₁) (contDiff_one_of_two hf₂) H₁ H₂ hh]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [errorKernelStd2_eq_expanded hf₁ hf₂ H₁ H₂ s]

/-- Literal printed expression for `E_{s,2}(h)` in  (`main.tex:1549-1564`),
carrying `H₁` instead of `[H₁, H₂]` in lines `1551` and `1557`, halving the `f₂'(s)` cross terms
in lines `1554` and `1559`, and printing `+I` instead of `-I` on the `[H₂, [H₁, H₂]]` integrals
in lines `1555`, `1560`, and `1562`. -/
noncomputable def errorKernelStd2Printed {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (h : ℝ) : B :=
  (∫ s in (0 : ℝ)..h, (I * ((iteratedDeriv 2 f₁ s * (h - s) : ℝ) : ℂ)) • H₁) -
  (∫ s in (0 : ℝ)..h, (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) * (2 * h - s) : ℝ) : ℂ)) • H₁) -
  (∫ s in (0 : ℝ)..h, (I * ((1 / 4 * iteratedDeriv 2 f₂ (s / 2) * (2 * h - s) : ℝ) : ℂ)) • H₂) -
  (∫ s in (0 : ℝ)..h, (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) * (2 * h - s) : ℝ) : ℂ)) •
    (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * H₁ *
      exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) +
  (∫ s in (0 : ℝ)..h, ((1 / 4 * deriv f₁ (s / 2) * f₂ (s / 2) * h : ℝ) : ℂ) •
    (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * H₁ *
      exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) +
  (∫ s in (0 : ℝ)..h, (I * ((iteratedDeriv 2 f₂ s * (h - s) : ℝ) : ℂ)) •
    (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * H₂ *
      exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
  (∫ s in (0 : ℝ)..h,
    ((1 / 2 * (deriv f₁ (s / 2) * f₂ (s / 2) + f₁ (s / 2) * deriv f₂ (s / 2)) * (h - s) : ℝ) : ℂ) •
      (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
        exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
  (∫ s in (0 : ℝ)..h,
    ((1 / 2 * (deriv f₂ s * f₁ (s / 2) + f₂ s * deriv f₁ (s / 2)) * (h - s) : ℝ) : ℂ) •
      (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ H₂ *
        exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
  (∫ s in (0 : ℝ)..h, (I * ((1 / 2 * f₁ (s / 2) * f₂ (s / 2) ^ 2 * (h - s) : ℝ) : ℂ)) •
    (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
      exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
  (∫ s in (0 : ℝ)..h, (I * ((1 / 4 * f₂ s * f₁ (s / 2) ^ 2 * (h - s) : ℝ) : ℂ)) •
    (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
      exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
  (∫ s in (0 : ℝ)..h, ((1 / 8 * deriv f₁ (s / 2) * deriv f₂ (s / 2) * s * h : ℝ) : ℂ) •
    (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * H₁ *
      exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) +
  (∫ s in (0 : ℝ)..h,
    ((1 / 4 * (deriv f₁ (s / 2) * deriv f₂ (s / 2) +
        1 / 2 * f₁ (s / 2) * iteratedDeriv 2 f₂ (s / 2)) * s * (h - s) : ℝ) : ℂ) •
      (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
        exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
  (∫ s in (0 : ℝ)..h,
    ((1 / 4 * (deriv f₂ s * deriv f₁ (s / 2) +
        1 / 2 * f₂ s * iteratedDeriv 2 f₁ (s / 2)) * s * (h - s) : ℝ) : ℂ) •
      (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ H₂ *
        exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
  (∫ s in (0 : ℝ)..h,
    (I * ((1 / 2 * f₁ (s / 2) * f₂ (s / 2) * deriv f₂ (s / 2) * s * (h - s) : ℝ) : ℂ)) •
      (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
        exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
  (∫ s in (0 : ℝ)..h,
    (I * ((1 / 4 * f₂ s * f₁ (s / 2) * deriv f₁ (s / 2) * s * (h - s) : ℝ) : ℂ)) •
      (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
        exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
  (∫ s in (0 : ℝ)..h,
    (I * ((1 / 8 * f₁ (s / 2) * deriv f₂ (s / 2) ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ)) •
      (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
        exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
  (∫ s in (0 : ℝ)..h,
    (I * ((1 / 16 * f₂ s * deriv f₁ (s / 2) ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ)) •
      (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
        exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁)))

/-- Function-level unfolding of `errorKernelStd2Printed`. -/
theorem errorKernelStd2Printed_def {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) :
    errorKernelStd2Printed f₁ f₂ H₁ H₂ = fun h ↦
      (∫ s in (0 : ℝ)..h, (I * ((iteratedDeriv 2 f₁ s * (h - s) : ℝ) : ℂ)) • H₁) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) * (2 * h - s) : ℝ) : ℂ)) • H₁) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 4 * iteratedDeriv 2 f₂ (s / 2) * (2 * h - s) : ℝ) : ℂ)) • H₂) -
      (∫ s in (0 : ℝ)..h, (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) * (2 * h - s) : ℝ) : ℂ)) •
        (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * H₁ *
          exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) +
      (∫ s in (0 : ℝ)..h, ((1 / 4 * deriv f₁ (s / 2) * f₂ (s / 2) * h : ℝ) : ℂ) •
        (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * H₁ *
          exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) +
      (∫ s in (0 : ℝ)..h, (I * ((iteratedDeriv 2 f₂ s * (h - s) : ℝ) : ℂ)) •
        (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * H₂ *
          exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
      (∫ s in (0 : ℝ)..h,
        ((1 / 2 * (deriv f₁ (s / 2) * f₂ (s / 2) + f₁ (s / 2) * deriv f₂ (s / 2)) *
            (h - s) : ℝ) : ℂ) •
          (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
            exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
      (∫ s in (0 : ℝ)..h,
        ((1 / 2 * (deriv f₂ s * f₁ (s / 2) + f₂ s * deriv f₁ (s / 2)) * (h - s) : ℝ) : ℂ) •
          (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ H₂ *
            exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
      (∫ s in (0 : ℝ)..h, (I * ((1 / 2 * f₁ (s / 2) * f₂ (s / 2) ^ 2 * (h - s) : ℝ) : ℂ)) •
        (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
          exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
      (∫ s in (0 : ℝ)..h, (I * ((1 / 4 * f₂ s * f₁ (s / 2) ^ 2 * (h - s) : ℝ) : ℂ)) •
        (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
          exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
      (∫ s in (0 : ℝ)..h, ((1 / 8 * deriv f₁ (s / 2) * deriv f₂ (s / 2) * s * h : ℝ) : ℂ) •
        (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * H₁ *
          exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) +
      (∫ s in (0 : ℝ)..h,
        ((1 / 4 * (deriv f₁ (s / 2) * deriv f₂ (s / 2) +
            1 / 2 * f₁ (s / 2) * iteratedDeriv 2 f₂ (s / 2)) * s * (h - s) : ℝ) : ℂ) •
          (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
            exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
      (∫ s in (0 : ℝ)..h,
        ((1 / 4 * (deriv f₂ s * deriv f₁ (s / 2) +
            1 / 2 * f₂ s * iteratedDeriv 2 f₁ (s / 2)) * s * (h - s) : ℝ) : ℂ) •
          (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ H₂ *
            exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 2 * f₁ (s / 2) * f₂ (s / 2) * deriv f₂ (s / 2) * s * (h - s) : ℝ) : ℂ)) •
          (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
            exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 4 * f₂ s * f₁ (s / 2) * deriv f₁ (s / 2) * s * (h - s) : ℝ) : ℂ)) •
          (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
            exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 8 * f₁ (s / 2) * deriv f₂ (s / 2) ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ)) •
          (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
            exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 16 * f₂ s * deriv f₁ (s / 2) ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ)) •
          (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
            exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) := by rfl

/-- Pointwise evaluation of `errorKernelStd2Printed`. -/
@[simp, grind =]
theorem errorKernelStd2Printed_apply {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : B) (h : ℝ) :
    errorKernelStd2Printed f₁ f₂ H₁ H₂ h =
      (∫ s in (0 : ℝ)..h, (I * ((iteratedDeriv 2 f₁ s * (h - s) : ℝ) : ℂ)) • H₁) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) * (2 * h - s) : ℝ) : ℂ)) • H₁) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 4 * iteratedDeriv 2 f₂ (s / 2) * (2 * h - s) : ℝ) : ℂ)) • H₂) -
      (∫ s in (0 : ℝ)..h, (I * ((1 / 8 * iteratedDeriv 2 f₁ (s / 2) * (2 * h - s) : ℝ) : ℂ)) •
        (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * H₁ *
          exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) +
      (∫ s in (0 : ℝ)..h, ((1 / 4 * deriv f₁ (s / 2) * f₂ (s / 2) * h : ℝ) : ℂ) •
        (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * H₁ *
          exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) +
      (∫ s in (0 : ℝ)..h, (I * ((iteratedDeriv 2 f₂ s * (h - s) : ℝ) : ℂ)) •
        (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * H₂ *
          exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
      (∫ s in (0 : ℝ)..h,
        ((1 / 2 * (deriv f₁ (s / 2) * f₂ (s / 2) + f₁ (s / 2) * deriv f₂ (s / 2)) *
            (h - s) : ℝ) : ℂ) •
          (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
            exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
      (∫ s in (0 : ℝ)..h,
        ((1 / 2 * (deriv f₂ s * f₁ (s / 2) + f₂ s * deriv f₁ (s / 2)) * (h - s) : ℝ) : ℂ) •
          (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ H₂ *
            exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
      (∫ s in (0 : ℝ)..h, (I * ((1 / 2 * f₁ (s / 2) * f₂ (s / 2) ^ 2 * (h - s) : ℝ) : ℂ)) •
        (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
          exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
      (∫ s in (0 : ℝ)..h, (I * ((1 / 4 * f₂ s * f₁ (s / 2) ^ 2 * (h - s) : ℝ) : ℂ)) •
        (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
          exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
      (∫ s in (0 : ℝ)..h, ((1 / 8 * deriv f₁ (s / 2) * deriv f₂ (s / 2) * s * h : ℝ) : ℂ) •
        (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * H₁ *
          exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) +
      (∫ s in (0 : ℝ)..h,
        ((1 / 4 * (deriv f₁ (s / 2) * deriv f₂ (s / 2) +
            1 / 2 * f₁ (s / 2) * iteratedDeriv 2 f₂ (s / 2)) * s * (h - s) : ℝ) : ℂ) •
          (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₁ H₂ *
            exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
      (∫ s in (0 : ℝ)..h,
        ((1 / 4 * (deriv f₂ s * deriv f₁ (s / 2) +
            1 / 2 * f₂ s * iteratedDeriv 2 f₁ (s / 2)) * s * (h - s) : ℝ) : ℂ) •
          (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ H₂ *
            exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 2 * f₁ (s / 2) * f₂ (s / 2) * deriv f₂ (s / 2) * s * (h - s) : ℝ) : ℂ)) •
          (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
            exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 4 * f₂ s * f₁ (s / 2) * deriv f₁ (s / 2) * s * (h - s) : ℝ) : ℂ)) •
          (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
            exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) +
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 8 * f₁ (s / 2) * deriv f₂ (s / 2) ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ)) •
          (exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) * ad H₂ (ad H₁ H₂) *
            exp ((I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂))) -
      (∫ s in (0 : ℝ)..h,
        (I * ((1 / 16 * f₂ s * deriv f₁ (s / 2) ^ 2 * s ^ 2 * (h - s) : ℝ) : ℂ)) •
          (exp ((I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) * ad H₁ (ad H₁ H₂) *
            exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁))) := by rfl

end ErrorStd2

/-! ### Counterexamples to the Printed  Expression -/

section Counterexamples

private noncomputable def pauliXOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then v 1 else v 0
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }

private noncomputable def pauliZOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then v 0 else -v 1
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }

private lemma isSelfAdjoint_pauliXOp : IsSelfAdjoint pauliXOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, pauliXOp]; ring

private lemma isSelfAdjoint_pauliZOp : IsSelfAdjoint pauliZOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, pauliZOp]

private lemma exp_smul_pauliZOp_apply (z : ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    exp (z • pauliZOp) v =
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then Complex.exp z * v 0 else Complex.exp (-z) * v 1 := by
  have hpow : ∀ n : ℕ, ((z • pauliZOp) ^ n) v =
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then z ^ n * v 0 else (-z) ^ n * v 1 := by
    intro n
    induction n with
    | zero => ext i; fin_cases i <;> simp
    | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih]
        ext i; fin_cases i <;> simp [pauliZOp, pow_succ', mul_assoc]
  have hexp_sum : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (z • pauliZOp) ^ n))
      (exp (z • pauliZOp)) := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • pauliZOp)
  ext i
  let L : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →L[ℂ] ℂ :=
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin 2)) v)
  have hL_sum := hexp_sum.map L L.continuous
  fin_cases i
  · have h1 : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * z ^ n) (Complex.exp z) := by
      simpa [Complex.exp_eq_exp_ℂ, smul_eq_mul] using
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z
    simpa [L] using hL_sum.unique ((h1.mul_right (v 0)).congr_fun fun n ↦ by
      simp [L, hpow n, mul_assoc])
  · have h1 : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * (-z) ^ n) (Complex.exp (-z)) := by
      simpa [Complex.exp_eq_exp_ℂ, smul_eq_mul] using
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-z)
    simpa [L] using hL_sum.unique ((h1.mul_right (v 1)).congr_fun fun n ↦ by
      simp [L, hpow n, mul_assoc])

/-- **Refutation of the printed  (`main.tex:1549-1564`)**: on
`EuclideanSpace ℂ (Fin 2)` with self-adjoint identity operators `H₁ = 1`, `H₂ = 1` and smooth
controls `f₁(t) = t`, `f₂(t) = 1`, all commutators and second derivatives vanish so the exact
error kernel `errorKernelStd2` vanishes identically, whereas the printed kernel
`errorKernelStd2Printed` retains the non-commutator term `(h² / 4) • 1` from `main.tex:1551`.
Consequently, both the printed kernel equality and the printed integral representation in
 fail. -/
theorem exists_counterexample_errorKernelStd2Printed :
    ∃ (f₁ f₂ : ℝ → ℝ) (H₁ H₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ContDiff ℝ 2 f₁ ∧ ContDiff ℝ 2 f₂ ∧ IsSelfAdjoint H₁ ∧ IsSelfAdjoint H₂ ∧
      (∃ h : ℝ, 0 < h ∧ errorKernelStd2Printed f₁ f₂ H₁ H₂ h ≠ errorKernelStd2 f₁ f₂ H₁ H₂ h) ∧
      ¬ (∀ h : ℝ, 0 ≤ h →
        stdTrotter2 f₁ f₂ H₁ H₂ h 0 - exactPropagator f₁ f₂ H₁ H₂ h 0 =
          ∫ s in (0 : ℝ)..h,
            exactPropagator f₁ f₂ H₁ H₂ h s *
              exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁) *
              errorKernelStd2Printed f₁ f₂ H₁ H₂ s *
              exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • H₂) *
              exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • H₁)) := by
  let Op := EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)
  let : NormedAlgebra ℝ Op := .restrictScalars ℝ ℂ Op
  let : NormedAlgebra ℚ Op := .restrictScalars ℚ ℂ Op
  let f₁ : ℝ → ℝ := fun t ↦ t
  let f₂ : ℝ → ℝ := fun _ ↦ 1
  have hdf₁ : deriv f₁ = fun _ ↦ 1 := deriv_id''
  have hdf₂ : deriv f₂ = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
  have hddf₁ : iteratedDeriv 2 f₁ = fun _ ↦ 0 := by
    ext s; rw [iteratedDeriv_succ, iteratedDeriv_one, hdf₁, deriv_const]
  have hddf₂ : iteratedDeriv 2 f₂ = fun _ ↦ 0 := by
    ext s; rw [iteratedDeriv_succ, iteratedDeriv_one, hdf₂, deriv_const]
  have hK_exact : ∀ s : ℝ, errorKernelStd2 f₁ f₂ (1 : Op) (1 : Op) s = 0 := fun s ↦ by
    rw [errorKernelStd2_apply, hdf₁, hdf₂]
    simp only [f₁, f₂, mul_one, mul_zero, add_zero, exp_neg_I_smul_mul_pos, exp_I_smul_mul_neg]
    rw [← sub_smul, ← sub_smul, ← sub_smul, ← add_smul, ← sub_smul]
    convert zero_smul ℂ (1 : Op); push_cast; ring
  have hK_printed : ∀ s : ℝ,
      errorKernelStd2Printed f₁ f₂ (1 : Op) (1 : Op) s = ((s ^ 2 / 4 : ℝ) : ℂ) • (1 : Op) := by
    intro s
    rw [errorKernelStd2Printed_apply, hdf₁, hdf₂, hddf₁, hddf₂, ad_self (1 : Op)]
    have had0 : ad (1 : Op) 0 = 0 := by simp [ad_apply]
    simp only [f₁, f₂, had0, mul_zero, zero_mul, Complex.ofReal_zero, zero_smul, smul_zero,
      intervalIntegral.integral_zero, sub_zero, zero_add, add_zero, mul_one,
      exp_neg_I_smul_mul_pos]
    rw [intervalIntegral.integral_const, sub_zero, ← Complex.coe_smul s, smul_smul]
    congr 1; push_cast; ring
  have h1_ne : (1 : Op) ≠ 0 := by
    intro h0
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 else 0
    have he := congrArg (fun T : Op ↦ (T e₀) 0) h0
    simp [e₀] at he
  have hneq : errorKernelStd2Printed f₁ f₂ (1 : Op) (1 : Op) 1 ≠
      errorKernelStd2 f₁ f₂ (1 : Op) (1 : Op) 1 := by
    rw [hK_printed 1, hK_exact 1]
    intro h0
    rcases smul_eq_zero.mp h0 with hc | h1
    · norm_num at hc
    · exact h1_ne h1
  refine ⟨f₁, f₂, 1, 1, contDiff_id, contDiff_const, IsSelfAdjoint.one Op, IsSelfAdjoint.one Op,
    ⟨1, zero_lt_one, hneq⟩, ?_⟩
  intro hEq
  have hRep1 := error_rep_std2 (B := Op) (f₁ := f₁) (f₂ := f₂)
    contDiff_id contDiff_const (1 : Op) (1 : Op) zero_le_one
  have hLhs_zero : stdTrotter2 f₁ f₂ (1 : Op) (1 : Op) 1 0 -
      exactPropagator f₁ f₂ (1 : Op) (1 : Op) 1 0 = 0 := by
    simp_rw [hK_exact, mul_zero, zero_mul, intervalIntegral.integral_zero] at hRep1
    exact hRep1
  have hInt_zero : (∫ s in (0 : ℝ)..1,
      exactPropagator f₁ f₂ (1 : Op) (1 : Op) 1 s *
        exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • (1 : Op)) *
        errorKernelStd2Printed f₁ f₂ (1 : Op) (1 : Op) s *
        exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • (1 : Op)) *
        exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • (1 : Op))) = 0 := by
    rw [← hEq 1 zero_le_one, hLhs_zero]
  have hprop : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      exactPropagator f₁ f₂ (1 : Op) (1 : Op) 1 s =
        exp (-(I * (((3 / 2 : ℝ) - (s ^ 2 / 2 + s) : ℝ) : ℂ)) • (1 : Op)) := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    let U_c : ℝ → Op := fun τ ↦
      exp (-(I * (((τ ^ 2 / 2 + τ) - (s ^ 2 / 2 + s) : ℝ) : ℂ)) • (1 : Op))
    have hU₀ : U_c s = 1 := by simp [U_c]
    have hU_deriv : ∀ τ ∈ Set.Icc s 1,
        HasDerivAt U_c (controlGenerator f₁ f₂ (1 : Op) (1 : Op) τ * U_c τ + 0) τ := fun τ _ ↦ by
      have hg : HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2 + t) - (s ^ 2 / 2 + s)) (τ + 1) τ := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) τ τ := by
          simpa using ((hasDerivAt_pow 2 τ).div_const 2).congr_deriv (by ring)
        exact (hsq.add (hasDerivAt_id τ)).sub_const _
      refine (hasDerivAt_exp_neg_I_smul hg (1 : Op)).congr_deriv ?_
      rw [add_zero, controlGenerator_apply]
      congr 1
      rw [← sub_smul]
      congr 1
      simp only [f₁, f₂]; push_cast; ring
    have hsub := exactPropagator_sub_of_hasDerivAt continuous_id continuous_const
      (1 : Op) (1 : Op) hs.2 hU₀ continuousOn_const hU_deriv
    simp only [mul_zero, intervalIntegral.integral_zero] at hsub
    have heq := (sub_eq_zero.mp hsub).symm
    have h32 : (1 : ℝ) ^ 2 / 2 + 1 = 3 / 2 := by norm_num
    dsimp only [U_c] at heq
    rwa [h32] at heq
  have hcongr : (∫ s in (0 : ℝ)..1,
      exactPropagator f₁ f₂ (1 : Op) (1 : Op) 1 s *
        exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • (1 : Op)) *
        errorKernelStd2Printed f₁ f₂ (1 : Op) (1 : Op) s *
        exp (-(I * ((s * f₂ (s / 2) : ℝ) : ℂ)) • (1 : Op)) *
        exp (-(I * ((s / 2 * f₁ (s / 2) : ℝ) : ℂ)) • (1 : Op))) =
      ∫ s in (0 : ℝ)..1, ((s ^ 2 / 4 : ℝ) : ℂ) • exp (-(I * ((3 / 2 : ℝ) : ℂ)) • (1 : Op)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [hprop s hs, hK_printed s]
    simp only [f₁, f₂, mul_smul_comm, smul_mul_assoc, mul_one]
    congr 1
    have hadd_exp : ∀ a b : ℂ, exp (a • (1 : Op)) * exp (b • (1 : Op)) = exp ((a + b) • (1 : Op)) :=
      fun a b ↦ by
        rw [← NormedSpace.exp_add_of_commute ((Commute.refl (1 : Op)).smul_left a |>.smul_right b),
          add_smul]
    rw [hadd_exp, hadd_exp, hadd_exp]
    congr 2; push_cast; ring
  rw [hcongr, intervalIntegral.integral_smul_const] at hInt_zero
  have hint_val : (∫ s in (0 : ℝ)..1, ((s ^ 2 / 4 : ℝ) : ℂ)) = (1 / 12 : ℂ) := by
    rw [intervalIntegral.integral_ofReal]
    have hftc : (∫ s in (0 : ℝ)..1, s ^ 2 / 4) = (1 : ℝ) ^ 3 / 12 - (0 : ℝ) ^ 3 / 12 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ ((hasDerivAt_pow 3 s).div_const 12).congr_deriv (by ring))
        (((continuous_pow 2).div_const 4).intervalIntegrable 0 1)
    rw [hftc]; norm_num
  rw [hint_val] at hInt_zero
  have hmul := congrArg (exp ((I * ((3 / 2 : ℝ) : ℂ)) • (1 : Op)) * ·) hInt_zero
  rw [mul_zero, mul_smul_comm, exp_I_smul_mul_neg] at hmul
  rcases smul_eq_zero.mp hmul with hc | h1
  · norm_num at hc
  · exact h1_ne h1

/-- **Constant-control refutation of  (`main.tex:1555`)**: with constant controls
`f₁ ≡ 1, f₂ ≡ 1` and non-commuting self-adjoint Pauli operators `H₁ = σ_x, H₂ = σ_z` on
`EuclideanSpace ℂ (Fin 2)`, all control derivatives vanish, isolating the sign discrepancy on the
`[H₂, [H₁, H₂]]` integral in `main.tex:1555` at `h = π / 2`. -/
theorem exists_counterexample_errorKernelStd2Printed_const :
    ∃ (H₁ H₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsSelfAdjoint H₁ ∧ IsSelfAdjoint H₂ ∧
      ∃ h : ℝ, 0 < h ∧
        errorKernelStd2Printed (fun _ ↦ 1) (fun _ ↦ 1) H₁ H₂ h ≠
          errorKernelStd2 (fun _ ↦ 1) (fun _ ↦ 1) H₁ H₂ h := by
  let Op := EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)
  let : NormedAlgebra ℝ Op := .restrictScalars ℝ ℂ Op
  refine ⟨pauliXOp, pauliZOp, isSelfAdjoint_pauliXOp, isSelfAdjoint_pauliZOp,
    Real.pi / 2, by positivity, ?_⟩
  intro heq
  rw [errorKernelStd2_eq_expanded contDiff_const contDiff_const] at heq
  have hd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
  have hdd1 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    ext s; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
  have hdiff : errorKernelStd2Printed (fun _ ↦ 1) (fun _ ↦ 1) pauliXOp pauliZOp (Real.pi / 2) -
      errorKernelStd2Expanded (fun _ ↦ 1) (fun _ ↦ 1) pauliXOp pauliZOp (Real.pi / 2) = 0 :=
    sub_eq_zero.mpr heq
  rw [errorKernelStd2Printed_apply, errorKernelStd2Expanded_apply, hd1, hdd1] at hdiff
  simp only [mul_zero, zero_mul, one_pow, zero_pow two_ne_zero, mul_one, Complex.ofReal_zero,
    zero_smul, intervalIntegral.integral_zero, sub_zero, zero_sub, zero_add, add_zero] at hdiff
  set A : Op := ∫ s in (0 : ℝ)..(Real.pi / 2),
    (I * ((1 / 2 * (Real.pi / 2 - s) : ℝ) : ℂ)) •
      (exp (-(I * (s : ℂ)) • pauliZOp) * ad pauliZOp (ad pauliXOp pauliZOp) *
        exp ((I * (s : ℂ)) • pauliZOp))
  set B : Op := ∫ s in (0 : ℝ)..(Real.pi / 2),
    (I * ((1 / 4 * (Real.pi / 2 - s) : ℝ) : ℂ)) •
      (exp ((I * ((s / 2 : ℝ) : ℂ)) • pauliXOp) * ad pauliXOp (ad pauliXOp pauliZOp) *
        exp (-(I * ((s / 2 : ℝ) : ℂ)) • pauliXOp))
  have hAA : A + A = 0 := by
    have hsub : (A - B) - (-A - B) = A + A := by abel
    rw [← hsub]; exact hdiff
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else 1
  let L : Op →L[ℝ] ℂ :=
    ((EuclideanSpace.proj (0 : Fin 2)).comp
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin 2)) e₁)).restrictScalars ℝ
  have hLA_zero : L A = 0 := by
    have h2 : L A + L A = 0 := by rw [← map_add, hAA, map_zero]
    have h2' : (2 : ℂ) * L A = 0 := by linear_combination h2
    exact (mul_eq_zero.mp h2').resolve_left (by norm_num)
  have hint_A : IntervalIntegrable (fun s : ℝ ↦
      (I * ((1 / 2 * (Real.pi / 2 - s) : ℝ) : ℂ)) •
        (exp (-(I * (s : ℂ)) • pauliZOp) * ad pauliZOp (ad pauliXOp pauliZOp) *
          exp ((I * (s : ℂ)) • pauliZOp))) MeasureTheory.volume 0 (Real.pi / 2) := by
    have hconj : Continuous (fun s : ℝ ↦
        expConj pauliZOp (-s) (ad pauliZOp (ad pauliXOp pauliZOp))) :=
      continuous_expConj continuous_neg pauliZOp (ad pauliZOp (ad pauliXOp pauliZOp))
    simp_rw [← expConj_neg]
    exact ((by fun_prop : Continuous fun s : ℝ ↦
      I * ((1 / 2 * (Real.pi / 2 - s) : ℝ) : ℂ)).smul hconj).intervalIntegrable 0 (Real.pi / 2)
  have hLA_int : L A = ∫ s in (0 : ℝ)..(Real.pi / 2),
      (-2 * I) * ((Real.pi / 2 - s : ℝ) : ℂ) * Complex.exp (-2 * I * (s : ℂ)) := by
    rw [← L.intervalIntegral_comp_comm hint_A]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change (((I * ((1 / 2 * (Real.pi / 2 - s) : ℝ) : ℂ)) •
      (exp (-(I * (s : ℂ)) • pauliZOp) * ad pauliZOp (ad pauliXOp pauliZOp) *
        exp ((I * (s : ℂ)) • pauliZOp))) e₁) 0 = _
    simp only [smul_apply, mul_apply_eq_comp, PiLp.smul_apply, smul_eq_mul]
    rw [exp_smul_pauliZOp_apply, ad_apply, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      ad_apply, sub_apply, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp, exp_smul_pauliZOp_apply]
    have h10 : ((1 : Fin 2) ≠ 0) := by decide
    simp only [pauliXOp, pauliZOp, e₁, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, ↓reduceIte, h10, mul_zero, mul_one, PiLp.sub_apply]
    have hexp2 : Complex.exp (-(I * (s : ℂ))) * Complex.exp (-(I * (s : ℂ))) =
        Complex.exp (-2 * I * (s : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    push_cast
    linear_combination (-2 * I * ((Real.pi / 2 : ℂ) - (s : ℂ))) * hexp2
  let F : ℝ → ℂ := fun s ↦
    (((Real.pi / 2 - s : ℝ) : ℂ) + I / 2) * Complex.exp (-2 * I * (s : ℂ))
  have hF_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F ((-2 * I) * ((Real.pi / 2 - s : ℝ) : ℂ) * Complex.exp (-2 * I * (s : ℂ))) s :=
    fun s _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ ((Real.pi / 2 - u : ℝ) : ℂ) + I / 2) (-1) s := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).const_sub (Real.pi / 2))).add_const (I / 2)
      have h2 : HasDerivAt (fun u : ℝ ↦ Complex.exp (-2 * I * (u : ℂ)))
          (Complex.exp (-2 * I * (s : ℂ)) * (-2 * I)) s := by
        have ha : HasDerivAt (fun u : ℝ ↦ -2 * I * (u : ℂ)) (-2 * I) s := by
          simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)).const_mul
            (-2 * I)
        exact ha.cexp
      refine (h1.mul h2).congr_deriv ?_
      have hI2 : I * I = -1 := Complex.I_mul_I
      linear_combination -Complex.exp (-2 * I * (s : ℂ)) * hI2
  have hLA_val : L A = F (Real.pi / 2) - F 0 := by
    rw [hLA_int]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      ((by fun_prop : Continuous fun s : ℝ ↦
        (-2 * I) * ((Real.pi / 2 - s : ℝ) : ℂ) *
          Complex.exp (-2 * I * (s : ℂ))).intervalIntegrable 0 (Real.pi / 2))
  have hF_pi2 : F (Real.pi / 2) = -(I / 2) := by
    simp only [F, sub_self, Complex.ofReal_zero, zero_add]
    have harg : -2 * I * ((Real.pi / 2 : ℝ) : ℂ) = -((Real.pi : ℂ) * I) := by push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
  have hF_0 : F 0 = ((Real.pi / 2 : ℝ) : ℂ) + I / 2 := by simp [F]
  rw [hLA_val, hF_pi2, hF_0] at hLA_zero
  have him := congrArg Complex.im hLA_zero
  simp only [Complex.sub_im, Complex.neg_im, Complex.add_im, Complex.div_ofNat_im,
    Complex.I_im, Complex.ofReal_im, Complex.zero_im] at him
  norm_num at him

end Counterexamples

end Papers.arxiv_2012_13105
