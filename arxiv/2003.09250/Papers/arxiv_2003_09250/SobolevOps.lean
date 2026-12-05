/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajan Puri, "Non-uniqueness for the ab
   family of equations in periodic case", arXiv:2003.09250v1, https://arxiv.org/abs/2003.09250v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2003_09250.CircleKernel
public import TauCeti.Analysis.Sobolev.Circle.Derivative

import TauCeti.Analysis.Sobolev.Circle.Duality

/-!
# Periodic Sobolev Embedding, Helmholtz Resolvent `D⁻²`, and Duality Pairing

Defines the canonical `L¹(𝕋) ↪ CircleSobolev (-1) ℂ` embedding, the Helmholtz differential operator
`1 - ∂_x² : H^t(𝕋) →L[ℂ] H^s(𝕋)` and its inverse resolvent
`D⁻² = (1 - ∂_x²)⁻¹ : H^s(𝕋) ≃L[ℂ] H^t(𝕋)` for `s + 2 = t`, and the complex bilinear pairing
`circlePairing : CircleSobolev (-1) ℂ →L[ℂ] CircleSobolev 1 ℂ →L[ℂ] ℂ`, proving Parseval's
identity and integration-by-parts identities against `(1 - ∂_x²) ψ` for
*Non-uniqueness for the ab-family of equations in Periodic case* (`arXiv:2003.09250v1`).

## Main declarations

* `Papers.arxiv_2003_09250.circleL1ToSobolev`: canonical embedding of `L¹(AddCircle (2 * π))`
  into `TauCeti.CircleSobolev (-1) ℂ`.
* `Papers.arxiv_2003_09250.circleHelmholtzOp`,
  `Papers.arxiv_2003_09250.circleHelmholtzInv`: operator `1 - ∂_x²` and inverse Helmholtz
  resolvent `D⁻² = (1 - ∂_x²)⁻¹` on `TauCeti.CircleSobolev`.
* `Papers.arxiv_2003_09250.circlePairing`: bilinear duality pairing `H^(-1)(𝕋) × H^1(𝕋) → ℂ`.
* `Papers.arxiv_2003_09250.circlePairing_circleL1ToSobolev_eq_integral`: Parseval identity
  relating `circlePairing` to Haar integration on `AddCircle (2 * π)`.
* `Papers.arxiv_2003_09250.circlePairing_helmholtzInv_sub_deriv_two`,
  `Papers.arxiv_2003_09250.circlePairing_helmholtzInv_deriv_sub_deriv_two`: duality identities
  reducing `D⁻²` and `D⁻² ∂_x` pairings on `(1 - ∂_x²) ψ` to `ψ` and `-ψ'`.

## Source correspondence

* `periodic_case.tex` (`arXiv:2003.09250v1`):
  * Lines 118–126 (Eqs. (1) and (3)): nonlocal Helmholtz operator
    $D^{-2} = (1 - \partial_x^2)^{-1}$ multiplying Fourier modes by $(1 + \xi^2)^{-1}$.

## Formalization notes

None in this module; see `## Formalization Notes` in `README.md`.
-/

public noncomputable section

namespace Papers.arxiv_2003_09250

open MeasureTheory Set
open scoped Real

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩

private lemma norm_fourierCoeff_real_le_integral (f : AddCircle (2 * Real.pi) → ℝ) (n : ℤ) :
    ‖fourierCoeff (fun x ↦ (f x : ℂ)) n‖ ≤
      ∫ x : AddCircle (2 * Real.pi), ‖f x‖ ∂AddCircle.haarAddCircle := by
  rw [fourierCoeff]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [fourier_apply]

private lemma memℓp_weight_neg_one_fourierCoeff {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f AddCircle.haarAddCircle) :
    Memℓp (fun n : ℤ ↦
      TauCeti.CircleSobolev.weight (-1) n • fourierCoeff (fun x ↦ (f x : ℂ)) n) 2 := by
  have _ := hf
  let M : ℝ := ∫ x : AddCircle (2 * Real.pi), ‖f x‖ ∂AddCircle.haarAddCircle
  rw [TauCeti.CircleSobolev.memℓp_weight_smul_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    ((TauCeti.CircleSobolev.summable_weight (r := -2) (by norm_num)).mul_left (M ^ 2))
  have hw0 : 0 ≤ TauCeti.CircleSobolev.weight (-1) n :=
    TauCeti.CircleSobolev.weight_nonneg (-1) n
  have hle : TauCeti.CircleSobolev.weight (-1) n * ‖fourierCoeff (fun x ↦ (f x : ℂ)) n‖ ≤
      TauCeti.CircleSobolev.weight (-1) n * M :=
    mul_le_mul_of_nonneg_left (norm_fourierCoeff_real_le_integral f n) hw0
  calc (TauCeti.CircleSobolev.weight (-1) n * ‖fourierCoeff (fun x ↦ (f x : ℂ)) n‖) ^ 2
      ≤ (TauCeti.CircleSobolev.weight (-1) n * M) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hw0 (norm_nonneg _)) hle 2
    _ = M ^ 2 * (TauCeti.CircleSobolev.weight (-1) n * TauCeti.CircleSobolev.weight (-1) n) := by
        ring
    _ = M ^ 2 * TauCeti.CircleSobolev.weight (-2) n := by
        rw [← TauCeti.CircleSobolev.weight_add]; norm_num

/-- Canonical embedding of a real Haar-integrable function on `AddCircle (2 * π)` into
`TauCeti.CircleSobolev (-1) ℂ` via its Fourier coefficients. -/
def circleL1ToSobolev {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f AddCircle.haarAddCircle) : TauCeti.CircleSobolev (-1) ℂ where
  coeff n := fourierCoeff (fun x ↦ (f x : ℂ)) n
  memℓp_weight_smul_coeff := memℓp_weight_neg_one_fourierCoeff hf

@[simp]
theorem coeff_circleL1ToSobolev {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f AddCircle.haarAddCircle) (n : ℤ) :
    (circleL1ToSobolev hf).coeff n = fourierCoeff (fun x ↦ (f x : ℂ)) n :=
  (rfl)

theorem circleL1ToSobolev_congr_ae {f g : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f AddCircle.haarAddCircle) (hg : Integrable g AddCircle.haarAddCircle)
    (h : f =ᵐ[AddCircle.haarAddCircle] g) :
    circleL1ToSobolev hf = circleL1ToSobolev hg := by
  ext n
  refine congrFun (fourierCoeff_congr_ae ?_) n
  exact h.mono fun x hx ↦ by simp [hx]

@[simp]
theorem circleL1ToSobolev_zero (h0 : Integrable (0 : AddCircle (2 * Real.pi) → ℝ)
    AddCircle.haarAddCircle) : circleL1ToSobolev h0 = 0 := by
  ext n
  simp [fourierCoeff]

theorem circleL1ToSobolev_add {f g : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f AddCircle.haarAddCircle) (hg : Integrable g AddCircle.haarAddCircle) :
    circleL1ToSobolev (hf.add hg) = circleL1ToSobolev hf + circleL1ToSobolev hg := by
  ext n
  rw [TauCeti.CircleSobolev.coeff_add, Pi.add_apply, coeff_circleL1ToSobolev,
    coeff_circleL1ToSobolev, coeff_circleL1ToSobolev]
  have heq : (fun x : AddCircle (2 * Real.pi) ↦ (((f + g) x : ℝ) : ℂ)) =
      (fun x ↦ (f x : ℂ)) + fun x ↦ (g x : ℂ) := by
    ext x; simp
  rw [heq]
  exact congrFun (fourierCoeff.add (f := fun x ↦ (f x : ℂ)) (g := fun x ↦ (g x : ℂ))
    hf.ofReal hg.ofReal) n

theorem circleL1ToSobolev_sub {f g : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f AddCircle.haarAddCircle) (hg : Integrable g AddCircle.haarAddCircle) :
    circleL1ToSobolev (hf.sub hg) = circleL1ToSobolev hf - circleL1ToSobolev hg := by
  ext n
  rw [TauCeti.CircleSobolev.coeff_sub, Pi.sub_apply, coeff_circleL1ToSobolev,
    coeff_circleL1ToSobolev, coeff_circleL1ToSobolev]
  have heq : (fun x : AddCircle (2 * Real.pi) ↦ (((f - g) x : ℝ) : ℂ)) =
      (fun x ↦ (f x : ℂ)) + fun x ↦ ((-g x : ℝ) : ℂ) := by
    ext x; simp [sub_eq_add_neg]
  rw [heq, congrFun (fourierCoeff.add (f := fun x ↦ (f x : ℂ)) (g := fun x ↦ ((-g x : ℝ) : ℂ))
    hf.ofReal hg.neg.ofReal) n, Pi.add_apply]
  have hneg : fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ ((-g x : ℝ) : ℂ)) n =
      -fourierCoeff (fun x ↦ (g x : ℂ)) n := by
    have heq2 : (fun x : AddCircle (2 * Real.pi) ↦ ((-g x : ℝ) : ℂ)) =
        fun x ↦ (-1 : ℂ) * (g x : ℂ) := by
      ext x; push_cast; ring
    rw [heq2, fourierCoeff.const_mul]
    simp
  rw [hneg, sub_eq_add_neg]

theorem circleL1ToSobolev_const_mul {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f AddCircle.haarAddCircle) (c : ℝ) :
    circleL1ToSobolev (hf.const_mul c) = (c : ℂ) • circleL1ToSobolev hf := by
  ext n
  rw [TauCeti.CircleSobolev.coeff_smul, Pi.smul_apply, coeff_circleL1ToSobolev,
    coeff_circleL1ToSobolev]
  have heq : (fun x : AddCircle (2 * Real.pi) ↦ ((c * f x : ℝ) : ℂ)) =
      fun x ↦ (c : ℂ) * (f x : ℂ) := by
    ext x; simp
  rw [heq]
  simpa [smul_eq_mul] using fourierCoeff.const_mul (fun x ↦ (f x : ℂ)) (c : ℂ) n

private lemma one_add_sq_pos (n : ℤ) : 0 < 1 + (n : ℝ) ^ 2 := by positivity

private lemma helmholtz_inv_weight_bound {s t : ℝ} (h : s + 2 = t) (a : TauCeti.CircleSobolev s ℂ)
    (n : ℤ) :
    TauCeti.CircleSobolev.weight t n * ‖((1 + (n : ℝ) ^ 2)⁻¹ : ℝ) • a.coeff n‖ ≤
      2 * (TauCeti.CircleSobolev.weight s n * ‖a.coeff n‖) := by
  subst h
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (one_add_sq_pos n).le),
    TauCeti.CircleSobolev.weight_add, TauCeti.CircleSobolev.weight_def 2, Real.rpow_two]
  have hsq : (1 + |(n : ℝ)|) ^ 2 ≤ 2 * (1 + (n : ℝ) ^ 2) := by
    nlinarith [sq_nonneg (1 - |(n : ℝ)|), sq_abs (n : ℝ)]
  have hmul : (1 + |(n : ℝ)|) ^ 2 * (1 + (n : ℝ) ^ 2)⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (one_add_sq_pos n)]
    exact hsq
  calc TauCeti.CircleSobolev.weight s n * (1 + |(n : ℝ)|) ^ 2 *
        ((1 + (n : ℝ) ^ 2)⁻¹ * ‖a.coeff n‖)
      = ((1 + |(n : ℝ)|) ^ 2 * (1 + (n : ℝ) ^ 2)⁻¹) *
          (TauCeti.CircleSobolev.weight s n * ‖a.coeff n‖) := by ring
    _ ≤ 2 * (TauCeti.CircleSobolev.weight s n * ‖a.coeff n‖) :=
        mul_le_mul_of_nonneg_right hmul
          (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg s n) (norm_nonneg _))

private lemma helmholtz_op_weight_bound {s t : ℝ} (h : s + 2 = t) (b : TauCeti.CircleSobolev t ℂ)
    (n : ℤ) :
    TauCeti.CircleSobolev.weight s n * ‖((1 + (n : ℝ) ^ 2) : ℝ) • b.coeff n‖ ≤
      1 * (TauCeti.CircleSobolev.weight t n * ‖b.coeff n‖) := by
  subst h
  rw [norm_smul, Real.norm_of_nonneg (one_add_sq_pos n).le, one_mul,
    TauCeti.CircleSobolev.weight_add, TauCeti.CircleSobolev.weight_def 2, Real.rpow_two]
  have hsq : 1 + (n : ℝ) ^ 2 ≤ (1 + |(n : ℝ)|) ^ 2 := by
    nlinarith [abs_nonneg (n : ℝ), sq_abs (n : ℝ)]
  calc TauCeti.CircleSobolev.weight s n * ((1 + (n : ℝ) ^ 2) * ‖b.coeff n‖)
      = (1 + (n : ℝ) ^ 2) * (TauCeti.CircleSobolev.weight s n * ‖b.coeff n‖) := by ring
    _ ≤ (1 + |(n : ℝ)|) ^ 2 * (TauCeti.CircleSobolev.weight s n * ‖b.coeff n‖) :=
        mul_le_mul_of_nonneg_right hsq
          (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg s n) (norm_nonneg _))
    _ = TauCeti.CircleSobolev.weight s n * (1 + |(n : ℝ)|) ^ 2 * ‖b.coeff n‖ := by ring

private def circleHelmholtzInvCLM (s t : ℝ) (h : s + 2 = t) :
    TauCeti.CircleSobolev s ℂ →L[ℂ] TauCeti.CircleSobolev t ℂ :=
  LinearMap.mkContinuous
    { toFun a := ⟨fun n ↦ ((1 + (n : ℝ) ^ 2)⁻¹ : ℝ) • a.coeff n,
        TauCeti.CircleSobolev.memℓp_of_forall_le (helmholtz_inv_weight_bound h a)⟩
      map_add' a b := TauCeti.CircleSobolev.ext (funext fun n ↦ by simp [smul_add])
      map_smul' c a := TauCeti.CircleSobolev.ext (funext fun n ↦ by
        simp only [TauCeti.CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Complex.real_smul]
        ring) }
    2 fun a ↦ TauCeti.CircleSobolev.norm_le_of_forall_le (helmholtz_inv_weight_bound h a)

/-- The differential operator `1 - ∂_x² : H^t(𝕋) →L[ℂ] H^s(𝕋)` on `AddCircle (2 * π)` for
`s + 2 = t`. -/
def circleHelmholtzOp (s t : ℝ) (h : s + 2 = t) :
    TauCeti.CircleSobolev t ℂ →L[ℂ] TauCeti.CircleSobolev s ℂ :=
  LinearMap.mkContinuous
    { toFun b := ⟨fun n ↦ (1 + (n : ℝ) ^ 2 : ℝ) • b.coeff n,
        TauCeti.CircleSobolev.memℓp_of_forall_le (helmholtz_op_weight_bound h b)⟩
      map_add' a b := TauCeti.CircleSobolev.ext (funext fun n ↦ by simp [smul_add])
      map_smul' c a := TauCeti.CircleSobolev.ext (funext fun n ↦ by
        simp only [TauCeti.CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Complex.real_smul]
        ring) }
    1 fun b ↦ TauCeti.CircleSobolev.norm_le_of_forall_le (helmholtz_op_weight_bound h b)

@[simp]
theorem coeff_circleHelmholtzOp (s t : ℝ) (h : s + 2 = t) (b : TauCeti.CircleSobolev t ℂ)
    (n : ℤ) :
    (circleHelmholtzOp s t h b).coeff n = (1 + (n : ℝ) ^ 2 : ℝ) • b.coeff n :=
  (rfl)

/-- `circleHelmholtzOp s t h` equals `inclusion - ∂_x²` on `TauCeti.CircleSobolev t ℂ`. -/
theorem circleHelmholtzOp_eq_sub_derivative_sq (s t : ℝ) (h : s + 2 = t) :
    circleHelmholtzOp s t h =
      TauCeti.CircleSobolev.inclusion (by linarith) -
        (TauCeti.CircleSobolev.derivative (2 * Real.pi) le_rfl).comp
          (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by linarith)) := by
  ext b n
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    TauCeti.CircleSobolev.coeff_sub, Pi.sub_apply, TauCeti.CircleSobolev.coeff_inclusion,
    TauCeti.CircleSobolev.coeff_derivative, coeff_circleHelmholtzOp, Complex.real_smul,
    smul_eq_mul]
  have hfac : (2 * (Real.pi : ℂ) * Complex.I * n / ↑(2 * Real.pi) : ℂ) = Complex.I * n := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
  rw [hfac]
  calc (((1 + (n : ℝ) ^ 2 : ℝ) : ℂ) * b.coeff n)
      = (1 - (Complex.I * n) * (Complex.I * n)) * b.coeff n := by
          push_cast; rw [show (Complex.I * n) * (Complex.I * n) = Complex.I ^ 2 * n ^ 2 by ring,
            Complex.I_sq]; ring
    _ = b.coeff n - Complex.I * n * (Complex.I * n * b.coeff n) := by ring

/-- The periodic Helmholtz resolvent `D⁻² = (1 - ∂_x²)⁻¹ : H^s(𝕋) ≃L[ℂ] H^t(𝕋)` on
`AddCircle (2 * π)` for `s + 2 = t`, multiplying the `n`-th Fourier coefficient by `(1 + n²)⁻¹`.
-/
def circleHelmholtzInv (s t : ℝ) (h : s + 2 = t) :
    TauCeti.CircleSobolev s ℂ ≃L[ℂ] TauCeti.CircleSobolev t ℂ :=
  ContinuousLinearEquiv.equivOfInverse (circleHelmholtzInvCLM s t h) (circleHelmholtzOp s t h)
    (fun a ↦ TauCeti.CircleSobolev.ext (funext fun n ↦ by
      change (1 + (n : ℝ) ^ 2 : ℝ) • ((1 + (n : ℝ) ^ 2)⁻¹ : ℝ) • a.coeff n = a.coeff n
      rw [smul_smul, mul_inv_cancel₀ (one_add_sq_pos n).ne', one_smul]))
    (fun b ↦ TauCeti.CircleSobolev.ext (funext fun n ↦ by
      change ((1 + (n : ℝ) ^ 2)⁻¹ : ℝ) • (1 + (n : ℝ) ^ 2 : ℝ) • b.coeff n = b.coeff n
      rw [smul_smul, inv_mul_cancel₀ (one_add_sq_pos n).ne', one_smul]))

@[simp]
theorem coeff_circleHelmholtzInv (s t : ℝ) (h : s + 2 = t) (a : TauCeti.CircleSobolev s ℂ)
    (n : ℤ) :
    (circleHelmholtzInv s t h a).coeff n = ((1 + (n : ℝ) ^ 2)⁻¹ : ℝ) • a.coeff n :=
  (rfl)

@[simp]
theorem circleHelmholtzOp_circleHelmholtzInv (s t : ℝ) (h : s + 2 = t)
    (a : TauCeti.CircleSobolev s ℂ) :
    circleHelmholtzOp s t h (circleHelmholtzInv s t h a) = a :=
  (circleHelmholtzInv s t h).symm_apply_apply a

@[simp]
theorem circleHelmholtzInv_circleHelmholtzOp (s t : ℝ) (h : s + 2 = t)
    (b : TauCeti.CircleSobolev t ℂ) :
    circleHelmholtzInv s t h (circleHelmholtzOp s t h b) = b :=
  (circleHelmholtzInv s t h).apply_symm_apply b

private lemma summable_circlePairing_terms (a : TauCeti.CircleSobolev (-1) ℂ)
    (φ : TauCeti.CircleSobolev 1 ℂ) :
    Summable (fun n : ℤ ↦ a.coeff n * φ.coeff (-n)) ∧
      ‖∑' n : ℤ, a.coeff n * φ.coeff (-n)‖ ≤ 1 * ‖a‖ * ‖φ‖ := by
  let u : ℤ → ℝ := fun n ↦ TauCeti.CircleSobolev.weight (-1) n * ‖a.coeff n‖
  let v : ℤ → ℝ := fun n ↦ TauCeti.CircleSobolev.weight 1 (-n) * ‖φ.coeff (-n)‖
  have hu_sum : HasSum (fun n ↦ u n ^ (2 : ℝ)) (‖a‖ ^ 2) := by
    simpa only [u, Real.rpow_two] using TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff a
  have hv_sum : HasSum (fun n ↦ v n ^ (2 : ℝ)) (‖φ‖ ^ 2) := by
    have h0 := (Equiv.neg ℤ).hasSum_iff.2 (TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff φ)
    simpa only [Function.comp_def, Equiv.neg_apply, v, Real.rpow_two] using h0
  obtain ⟨hsum_uv, hle_uv⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two
    (fun n ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg (-1) n) (norm_nonneg _))
    (fun n ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg 1 (-n)) (norm_nonneg _))
    hu_sum.summable hv_sum.summable
  have hnorm_eq : ∀ n : ℤ, ‖a.coeff n * φ.coeff (-n)‖ = u n * v n := fun n ↦ by
    have hw : TauCeti.CircleSobolev.weight (-1) n * TauCeti.CircleSobolev.weight 1 (-n) = 1 := by
      rw [TauCeti.CircleSobolev.weight_neg_right, ← TauCeti.CircleSobolev.weight_add]
      simp
    calc ‖a.coeff n * φ.coeff (-n)‖
        = 1 * (‖a.coeff n‖ * ‖φ.coeff (-n)‖) := by rw [norm_mul, one_mul]
      _ = (TauCeti.CircleSobolev.weight (-1) n * TauCeti.CircleSobolev.weight 1 (-n)) *
            (‖a.coeff n‖ * ‖φ.coeff (-n)‖) := by rw [hw]
      _ = u n * v n := by dsimp [u, v]; ring
  have hsum_norm : Summable (fun n : ℤ ↦ ‖a.coeff n * φ.coeff (-n)‖) := by
    simpa only [hnorm_eq] using hsum_uv
  have hle_norm : ‖∑' n : ℤ, a.coeff n * φ.coeff (-n)‖ ≤ 1 * ‖a‖ * ‖φ‖ := by
    refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
    simp_rw [hnorm_eq]
    refine hle_uv.trans_eq ?_
    rw [hu_sum.tsum_eq, hv_sum.tsum_eq]
    have ha_sqrt : (‖a‖ ^ 2) ^ (1 / 2 : ℝ) = ‖a‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    have hφ_sqrt : (‖φ‖ ^ 2) ^ (1 / 2 : ℝ) = ‖φ‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    rw [ha_sqrt, hφ_sqrt, one_mul]
  exact ⟨Summable.of_norm hsum_norm, hle_norm⟩

/-- Complex bilinear duality pairing `H^(-1)(𝕋) →L[ℂ] H^1(𝕋) →L[ℂ] ℂ` given by
`∑ₙ a.coeff n * φ.coeff (-n)`. -/
def circlePairing :
    TauCeti.CircleSobolev (-1) ℂ →L[ℂ] TauCeti.CircleSobolev 1 ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun a :=
        { toFun φ := ∑' n : ℤ, a.coeff n * φ.coeff (-n)
          map_add' φ₁ φ₂ := by
            have heq : (fun n : ℤ ↦ a.coeff n * (φ₁ + φ₂).coeff (-n)) =
                fun n ↦ a.coeff n * φ₁.coeff (-n) + a.coeff n * φ₂.coeff (-n) := by
              ext n; simp [mul_add]
            rw [heq]
            exact Summable.tsum_add (summable_circlePairing_terms a φ₁).1
              (summable_circlePairing_terms a φ₂).1
          map_smul' c φ := by
            have heq : (fun n : ℤ ↦ a.coeff n * (c • φ).coeff (-n)) =
                fun n ↦ c • (a.coeff n * φ.coeff (-n)) := by
              ext n; simp [smul_eq_mul]; ring
            rw [heq, RingHom.id_apply, Summable.tsum_const_smul c
              (summable_circlePairing_terms a φ).1] }
      map_add' a₁ a₂ := by
        ext φ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        have heq : (fun n : ℤ ↦ (a₁ + a₂).coeff n * φ.coeff (-n)) =
            fun n ↦ a₁.coeff n * φ.coeff (-n) + a₂.coeff n * φ.coeff (-n) := by
          ext n; simp [add_mul]
        rw [heq]
        exact Summable.tsum_add (summable_circlePairing_terms a₁ φ).1
          (summable_circlePairing_terms a₂ φ).1
      map_smul' c a := by
        ext φ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        have heq : (fun n : ℤ ↦ (c • a).coeff n * φ.coeff (-n)) =
            fun n ↦ c • (a.coeff n * φ.coeff (-n)) := by
          ext n; simp [smul_eq_mul]; ring
        rw [heq, ← smul_eq_mul, Summable.tsum_const_smul c
          (summable_circlePairing_terms a φ).1] }
    1 fun a φ ↦ (summable_circlePairing_terms a φ).2

theorem circlePairing_apply (a : TauCeti.CircleSobolev (-1) ℂ) (φ : TauCeti.CircleSobolev 1 ℂ) :
    circlePairing a φ = ∑' n : ℤ, a.coeff n * φ.coeff (-n) :=
  (rfl)

/-- Parseval identity extending `circlePairing` to arbitrary `L¹(AddCircle (2 * π))` functions and
`H¹(𝕋)` test functions: `circlePairing (circleL1ToSobolev hf) φ = ∫ f * φ dμ_Haar`. -/
theorem circlePairing_circleL1ToSobolev_eq_integral {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f AddCircle.haarAddCircle) (φ : TauCeti.CircleSobolev 1 ℂ) :
    circlePairing (circleL1ToSobolev hf) φ =
      ∫ x : AddCircle (2 * Real.pi),
        (f x : ℂ) * TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num) φ x
          ∂AddCircle.haarAddCircle := by
  have hφ_sum : Summable (fun n : ℤ ↦ ‖φ.coeff n‖) :=
    TauCeti.CircleSobolev.summable_norm_coeff (by norm_num) φ
  have hpoint : ∀ x : AddCircle (2 * Real.pi),
      (f x : ℂ) * TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num) φ x =
        ∑' n : ℤ, (f x : ℂ) * (fourier n x • φ.coeff n) := by
    intro x
    rw [TauCeti.CircleSobolev.toContinuousMap_apply, ← Summable.tsum_mul_left]
    exact hφ_sum.of_norm_bounded fun n ↦ by simp [fourier_apply]
  have hterm_int : ∀ n : ℤ,
      Integrable (fun x : AddCircle (2 * Real.pi) ↦ (f x : ℂ) * (fourier n x • φ.coeff n))
        AddCircle.haarAddCircle := fun n ↦ by
    have hcont : Continuous (fun x : AddCircle (2 * Real.pi) ↦ fourier n x • φ.coeff n) := by
      fun_prop
    exact MeasureTheory.Integrable.mul_bdd (c := ‖φ.coeff n‖)
      (f := fun x ↦ (f x : ℂ)) (g := fun x ↦ fourier n x • φ.coeff n)
      hf.ofReal hcont.aestronglyMeasurable (.of_forall fun x ↦ by simp [fourier_apply])
  have hnorm_sum : Summable (fun n : ℤ ↦
      ∫ x : AddCircle (2 * Real.pi), ‖(f x : ℂ) * (fourier n x • φ.coeff n)‖
        ∂AddCircle.haarAddCircle) := by
    refine (hφ_sum.mul_left (∫ x : AddCircle (2 * Real.pi), ‖(f x : ℂ)‖
      ∂AddCircle.haarAddCircle)).congr fun n ↦ ?_
    have heq : (fun x : AddCircle (2 * Real.pi) ↦ ‖(f x : ℂ) * (fourier n x • φ.coeff n)‖) =
        fun x ↦ ‖(f x : ℂ)‖ * ‖φ.coeff n‖ := by
      ext x; simp [fourier_apply]
    rw [heq, integral_mul_const, mul_comm]
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hnorm_sum
  simp_rw [hpoint]
  rw [← hswap]
  have hterm_eq : ∀ n : ℤ,
      (∫ x : AddCircle (2 * Real.pi), (f x : ℂ) * (fourier n x • φ.coeff n)
        ∂AddCircle.haarAddCircle) =
        (circleL1ToSobolev hf).coeff (-n) * φ.coeff n := by
    intro n
    rw [coeff_circleL1ToSobolev, fourierCoeff, neg_neg]
    have heq : (fun x : AddCircle (2 * Real.pi) ↦ (f x : ℂ) * (fourier n x • φ.coeff n)) =
        fun x ↦ (fourier n x • (f x : ℂ)) * φ.coeff n := by
      ext x; simp [smul_eq_mul]; ring
    rw [heq, integral_mul_const, mul_comm]
  simp_rw [hterm_eq]
  rw [circlePairing_apply, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp

/-- Helmholtz duality identity `<D⁻² b, (1 - ∂_x²) ψ> = <b, ψ>` for `b ∈ H⁻¹(𝕋)`, `ψ ∈ H³(𝕋)`. -/
theorem circlePairing_helmholtzInv_sub_deriv_two (b : TauCeti.CircleSobolev (-1) ℂ)
    (ψ : TauCeti.CircleSobolev 3 ℂ) :
    circlePairing
        (TauCeti.CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 1)
          (circleHelmholtzInv (-1) 1 (by norm_num) b))
        (circleHelmholtzOp 1 3 (by norm_num) ψ) =
      circlePairing b (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) ψ) := by
  rw [circlePairing_apply, circlePairing_apply]
  refine tsum_congr fun n ↦ ?_
  rw [TauCeti.CircleSobolev.coeff_inclusion, coeff_circleHelmholtzInv, coeff_circleHelmholtzOp,
    TauCeti.CircleSobolev.coeff_inclusion, Complex.real_smul, Complex.real_smul]
  have hsq : ((-n : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by push_cast; ring
  rw [hsq]
  have hne : (1 + (n : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (one_add_sq_pos n).ne'
  push_cast
  field_simp [hne]

/-- Helmholtz derivative duality `<D⁻² ∂_x b, (1 - ∂_x²) ψ> = -<b, ∂_x ψ>`. -/
theorem circlePairing_helmholtzInv_deriv_sub_deriv_two (b : TauCeti.CircleSobolev (-1) ℂ)
    (ψ : TauCeti.CircleSobolev 3 ℂ) :
    circlePairing
        (TauCeti.CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0)
          (circleHelmholtzInv (-2) 0 (by norm_num)
            (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (-2 : ℝ) + 1 ≤ -1) b)))
        (circleHelmholtzOp 1 3 (by norm_num) ψ) =
      -circlePairing b
        (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
          (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (2 : ℝ) + 1 ≤ 3) ψ)) := by
  rw [circlePairing_apply, circlePairing_apply, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  simp only [TauCeti.CircleSobolev.coeff_inclusion, coeff_circleHelmholtzInv,
    TauCeti.CircleSobolev.coeff_derivative, coeff_circleHelmholtzOp, Complex.real_smul,
    smul_eq_mul]
  have hfac1 : (2 * (Real.pi : ℂ) * Complex.I * n / (2 * (Real.pi : ℂ)) : ℂ) = Complex.I * n := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  have hfac2 : (2 * (Real.pi : ℂ) * Complex.I * -(n : ℂ) / (2 * (Real.pi : ℂ)) : ℂ) =
      -(Complex.I * n) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  have hsq : ((-n : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by push_cast; ring
  have hne : (1 + (n : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (one_add_sq_pos n).ne'
  rw [hsq]
  push_cast
  rw [hfac1, hfac2]
  field_simp [hne]

end Papers.arxiv_2003_09250

end
