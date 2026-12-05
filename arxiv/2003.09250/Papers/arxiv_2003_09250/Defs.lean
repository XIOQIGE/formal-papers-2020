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

public import Papers.arxiv_2003_09250.CircleKernel
public import Papers.arxiv_2003_09250.SobolevOps
public import TauCeti.Analysis.Calculus.PeriodicDeriv

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic Weak Derivatives, `abSpatialOp`, and `H^s(𝕋)` Cauchy Problem

Defines periodic spatial weak derivatives `HasPeriodicWeakDeriv`, the nonlocal cubic spatial
operator `abSpatialOp` on `TauCeti.CircleSobolev (-1) ℂ` (along with its `(1 - ∂_x²) ψ` test-form
identity and FORQ/Novikov specializations), the space-time weak solution predicate
`IsABWeakSolution`, and the `H^s(𝕋)` Cauchy problem `IsABCauchySolution` for Rajan Puri,
*Non-uniqueness for the ab-family of equations in Periodic case* (`arXiv:2003.09250v1`).

## Main declarations

* `Papers.arxiv_2003_09250.HasPeriodicWeakDeriv`: periodic spatial weak derivative relation on
  `AddCircle (2 * π)`.
* `Papers.arxiv_2003_09250.integrable_sq_mul`, `Papers.arxiv_2003_09250.integrable_cube`,
  `Papers.arxiv_2003_09250.integrable_mul_sq`: $L^1$ bounds for cubic nonlinearities from
  $L^3(\mathbb{T})$ regularity (`abSpatialOp` input witnesses).
* `Papers.arxiv_2003_09250.abSpatialOp`: cubic nonlocal spatial operator
  `u² u_x - a u_x³ + D⁻² ∂_x [(b/3) u³ + ((6 - 6a - b)/2) u u_x²] + D⁻² [((2a + b - 2)/2) u_x³]`
  in `TauCeti.CircleSobolev (-1) ℂ`.
* `Papers.arxiv_2003_09250.abSpatialOp_apply_sub_deriv_two`: exact integral formula pairing
  `abSpatialOp` against `(1 - ∂_x²) ψ` (`ψ ∈ H³(𝕋)`).
* `Papers.arxiv_2003_09250.abSpatialOp_forq`, `Papers.arxiv_2003_09250.abSpatialOp_novikov`:
  specializations to FORQ (`a = 1/3, b = 2`) and Novikov (`a = 0, b = 3`).
* `Papers.arxiv_2003_09250.IsABWeakSolution`: space-time weak solution predicate on `I ⊆ ℝ`.
* `Papers.arxiv_2003_09250.IsABCauchySolution`: `H^s(𝕋)` Cauchy problem on `[0, T]`.

## Source correspondence

* `periodic_case.tex` (`arXiv:2003.09250v1`):
  * Eqs. (1)–(3) (lines 109–126): `abSpatialOp`,
    `IsABWeakSolution`, `IsABCauchySolution`.
  * Section 1 lines 137–138: `abSpatialOp_forq`, `abSpatialOp_novikov`.

## Formalization notes

* Eq. (2) (line 114) writes $u_0 \in H^s(\mathbb{R})$ as a typo for $H^s(\mathbb{T})$.
* See `## Formalization Notes` in `README.md` for details.
-/

public noncomputable section

namespace Papers.arxiv_2003_09250

open MeasureTheory Set
open scoped ContDiff ENNReal Real

local instance instFactTwoPiPosDefs : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩

private lemma integrable_mul_continuous_haar {f g : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f AddCircle.haarAddCircle) (hg : Continuous g) :
    Integrable (fun x ↦ g x * f x) AddCircle.haarAddCircle := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn (⟨0, mem_univ _⟩) hg.norm.continuousOn
  exact hf.bdd_mul hg.aestronglyMeasurable (.of_forall fun x ↦ hx₀ (mem_univ x))

/-- Periodic spatial weak derivative relation on `AddCircle (2 * π)`: `u` and `ux` are Haar
integrable and integrate by parts against every $2\pi$-periodic $C^1$ test function. -/
def HasPeriodicWeakDeriv (u ux : AddCircle (2 * Real.pi) → ℝ) : Prop :=
  Integrable u AddCircle.haarAddCircle ∧ Integrable ux AddCircle.haarAddCircle ∧
    ∀ (ψ : ℝ → ℝ) (hper : Function.Periodic ψ (2 * Real.pi)), ContDiff ℝ 1 ψ →
      ∫ x : AddCircle (2 * Real.pi),
        (hper.deriv.lift x * u x + hper.lift x * ux x) ∂AddCircle.haarAddCircle = 0

theorem hasPeriodicWeakDeriv_def (u ux : AddCircle (2 * Real.pi) → ℝ) :
    HasPeriodicWeakDeriv u ux =
      (Integrable u AddCircle.haarAddCircle ∧ Integrable ux AddCircle.haarAddCircle ∧
        ∀ (ψ : ℝ → ℝ) (hper : Function.Periodic ψ (2 * Real.pi)), ContDiff ℝ 1 ψ →
          ∫ x : AddCircle (2 * Real.pi),
            (hper.deriv.lift x * u x + hper.lift x * ux x) ∂AddCircle.haarAddCircle = 0) :=
  (rfl)

@[simp]
theorem hasPeriodicWeakDeriv_zero :
    HasPeriodicWeakDeriv (0 : AddCircle (2 * Real.pi) → ℝ) 0 := by
  refine ⟨integrable_zero _ _ _, integrable_zero _ _ _, fun _ _ _ ↦ by simp⟩

theorem HasPeriodicWeakDeriv.congr_ae {u₁ u₂ ux₁ ux₂ : AddCircle (2 * Real.pi) → ℝ}
    (h : HasPeriodicWeakDeriv u₁ ux₁) (hu : u₁ =ᵐ[AddCircle.haarAddCircle] u₂)
    (hux : ux₁ =ᵐ[AddCircle.haarAddCircle] ux₂) :
    HasPeriodicWeakDeriv u₂ ux₂ := by
  refine ⟨h.1.congr hu, h.2.1.congr hux, fun ψ hper hψ ↦ ?_⟩
  rw [← h.2.2 ψ hper hψ]
  refine integral_congr_ae ?_
  filter_upwards [hu, hux] with x hx1 hx2
  simp [hx1, hx2]

theorem HasPeriodicWeakDeriv.add {u₁ ux₁ u₂ ux₂ : AddCircle (2 * Real.pi) → ℝ}
    (h₁ : HasPeriodicWeakDeriv u₁ ux₁) (h₂ : HasPeriodicWeakDeriv u₂ ux₂) :
    HasPeriodicWeakDeriv (u₁ + u₂) (ux₁ + ux₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun ψ hper hψ ↦ ?_⟩
  have hlift : Continuous hper.lift :=
    continuous_coinduced_dom.2 (hψ.continuous.congr fun x ↦ (hper.lift_coe x).symm)
  have hdlift : Continuous hper.deriv.lift :=
    continuous_coinduced_dom.2 ((hψ.continuous_deriv le_rfl).congr fun x ↦
      (hper.deriv.lift_coe x).symm)
  have hi1 : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      hper.deriv.lift x * u₁ x + hper.lift x * ux₁ x) AddCircle.haarAddCircle :=
    (integrable_mul_continuous_haar h₁.1 hdlift).add
      (integrable_mul_continuous_haar h₁.2.1 hlift)
  have hi2 : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      hper.deriv.lift x * u₂ x + hper.lift x * ux₂ x) AddCircle.haarAddCircle :=
    (integrable_mul_continuous_haar h₂.1 hdlift).add
      (integrable_mul_continuous_haar h₂.2.1 hlift)
  have hrew : (fun x : AddCircle (2 * Real.pi) ↦
      hper.deriv.lift x * (u₁ + u₂) x + hper.lift x * (ux₁ + ux₂) x) =
      fun x ↦ (hper.deriv.lift x * u₁ x + hper.lift x * ux₁ x) +
        (hper.deriv.lift x * u₂ x + hper.lift x * ux₂ x) := by
    ext x; simp only [Pi.add_apply]; ring
  rw [hrew, integral_add hi1 hi2, h₁.2.2 ψ hper hψ, h₂.2.2 ψ hper hψ, add_zero]

theorem HasPeriodicWeakDeriv.const_mul {u ux : AddCircle (2 * Real.pi) → ℝ}
    (h : HasPeriodicWeakDeriv u ux) (c : ℝ) :
    HasPeriodicWeakDeriv (fun x ↦ c * u x) (fun x ↦ c * ux x) := by
  refine ⟨h.1.const_mul c, h.2.1.const_mul c, fun ψ hper hψ ↦ ?_⟩
  have hrew : (fun x : AddCircle (2 * Real.pi) ↦
      hper.deriv.lift x * (c * u x) + hper.lift x * (c * ux x)) =
      fun x ↦ c * (hper.deriv.lift x * u x + hper.lift x * ux x) := by
    ext x; ring
  rw [hrew, integral_const_mul, h.2.2 ψ hper hψ, mul_zero]

theorem HasPeriodicWeakDeriv.intervalIntegral_eq_zero {u ux : AddCircle (2 * Real.pi) → ℝ}
    (h : HasPeriodicWeakDeriv u ux) {ψ : ℝ → ℝ} (hper : Function.Periodic ψ (2 * Real.pi))
    (hψ : ContDiff ℝ 1 ψ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      (deriv ψ x * u (x : AddCircle (2 * Real.pi)) +
        ψ x * ux (x : AddCircle (2 * Real.pi))) = 0 := by
  have h0 : ∫ x in (0 : ℝ)..(0 + 2 * Real.pi),
      (deriv ψ x * u (x : AddCircle (2 * Real.pi)) +
        ψ x * ux (x : AddCircle (2 * Real.pi))) = 0 := by
    have hrew : (fun x : ℝ ↦
        deriv ψ x * u (x : AddCircle (2 * Real.pi)) +
          ψ x * ux (x : AddCircle (2 * Real.pi))) =
        fun x : ℝ ↦ hper.deriv.lift (x : AddCircle (2 * Real.pi)) * u x +
          hper.lift (x : AddCircle (2 * Real.pi)) * ux x := by
      ext x; rw [hper.deriv.lift_coe, hper.lift_coe]
    rw [hrew, AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
      (fun y ↦ hper.deriv.lift y * u y + hper.lift y * ux y)]
    have hhaar := h.2.2 ψ hper hψ
    rw [AddCircle.integral_haarAddCircle] at hhaar
    rw [smul_eq_mul, mul_eq_zero] at hhaar
    exact hhaar.resolve_left (inv_ne_zero two_pi_pos.ne')
  simpa using h0

/-- Fourier coefficient relation for periodic weak derivatives:
`fourierCoeff (ux) n = I * n * fourierCoeff (u) n`. -/
theorem HasPeriodicWeakDeriv.fourierCoeff_eq {u ux : AddCircle (2 * Real.pi) → ℝ}
    (h : HasPeriodicWeakDeriv u ux) (n : ℤ) :
    fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (ux x : ℂ)) n =
      Complex.I * n * fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (u x : ℂ)) n := by
  let ψc : ℝ → ℝ := fun x ↦ Real.cos (n * x)
  let ψs : ℝ → ℝ := fun x ↦ -Real.sin (n * x)
  have hperc : Function.Periodic ψc (2 * Real.pi) := fun x ↦ by
    dsimp [ψc]
    rw [mul_add, Real.cos_add_int_mul_two_pi]
  have hpers : Function.Periodic ψs (2 * Real.pi) := fun x ↦ by
    dsimp [ψs]
    rw [mul_add, Real.sin_add_int_mul_two_pi]
  have hcc : ContDiff ℝ 1 ψc := by dsimp [ψc]; fun_prop
  have hcs : ContDiff ℝ 1 ψs := by dsimp [ψs]; fun_prop
  have hdc : ∀ x, deriv ψc x = -(n : ℝ) * Real.sin (n * x) := fun x ↦ by
    have hd : HasDerivAt ψc (-(Real.sin (n * x) * (n : ℝ))) x :=
      ((Real.hasDerivAt_cos (n * x)).comp x ((hasDerivAt_id' x).const_mul (n : ℝ))).congr_deriv
        (by ring)
    exact hd.deriv.trans (by ring)
  have hds : ∀ x, deriv ψs x = -(n : ℝ) * Real.cos (n * x) := fun x ↦ by
    have hd : HasDerivAt ψs (-(Real.cos (n * x) * (n : ℝ))) x :=
      (((Real.hasDerivAt_sin (n * x)).comp x
        ((hasDerivAt_id' x).const_mul (n : ℝ))).fun_neg).congr_deriv (by ring)
    exact hd.deriv.trans (by ring)
  have hcc_lift : Continuous hperc.lift :=
    continuous_coinduced_dom.2 (hcc.continuous.congr fun x ↦ (hperc.lift_coe x).symm)
  have hcs_lift : Continuous hpers.lift :=
    continuous_coinduced_dom.2 (hcs.continuous.congr fun x ↦ (hpers.lift_coe x).symm)
  have hdc_lift : Continuous hperc.deriv.lift :=
    continuous_coinduced_dom.2 ((hcc.continuous_deriv le_rfl).congr fun x ↦
      (hperc.deriv.lift_coe x).symm)
  have hds_lift : Continuous hpers.deriv.lift :=
    continuous_coinduced_dom.2 ((hcs.continuous_deriv le_rfl).congr fun x ↦
      (hpers.deriv.lift_coe x).symm)
  have hliftc : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      hperc.deriv.lift x * u x + hperc.lift x * ux x) AddCircle.haarAddCircle :=
    (integrable_mul_continuous_haar h.1 hdc_lift).add
      (integrable_mul_continuous_haar h.2.1 hcc_lift)
  have hlifts : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      hpers.deriv.lift x * u x + hpers.lift x * ux x) AddCircle.haarAddCircle :=
    (integrable_mul_continuous_haar h.1 hds_lift).add
      (integrable_mul_continuous_haar h.2.1 hcs_lift)
  have hintc := h.2.2 ψc hperc hcc
  have hints := h.2.2 ψs hpers hcs
  have hc_c : ∫ x : AddCircle (2 * Real.pi),
      ((hperc.deriv.lift x * u x + hperc.lift x * ux x : ℝ) : ℂ) ∂AddCircle.haarAddCircle = 0 := by
    rw [integral_complex_ofReal, hintc, Complex.ofReal_zero]
  have hs_c : ∫ x : AddCircle (2 * Real.pi),
      ((hpers.deriv.lift x * u x + hpers.lift x * ux x : ℝ) : ℂ) ∂AddCircle.haarAddCircle = 0 := by
    rw [integral_complex_ofReal, hints, Complex.ofReal_zero]
  have hfc_u : fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (u x : ℂ)) n =
      ∫ x : AddCircle (2 * Real.pi),
        ((hperc.lift x : ℂ) + Complex.I * (hpers.lift x : ℂ)) * (u x : ℂ)
        ∂AddCircle.haarAddCircle := by
    rw [fourierCoeff]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    dsimp only
    rw [hperc.lift_coe, hpers.lift_coe, fourier_coe_apply, smul_eq_mul]
    have harg : (2 * Real.pi * Complex.I * (-n : ℤ) * (y : ℂ) / ((2 * Real.pi : ℝ) : ℂ) : ℂ) =
        ((-(n * y : ℝ) : ℝ) : ℂ) * Complex.I := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]
    rw [harg, Complex.exp_mul_I]
    dsimp only [ψc, ψs]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  have hfc_ux : fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (ux x : ℂ)) n =
      ∫ x : AddCircle (2 * Real.pi),
        ((hperc.lift x : ℂ) + Complex.I * (hpers.lift x : ℂ)) * (ux x : ℂ)
        ∂AddCircle.haarAddCircle := by
    rw [fourierCoeff]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    dsimp only
    rw [hperc.lift_coe, hpers.lift_coe, fourier_coe_apply, smul_eq_mul]
    have harg : (2 * Real.pi * Complex.I * (-n : ℤ) * (y : ℂ) / ((2 * Real.pi : ℝ) : ℂ) : ℂ) =
        ((-(n * y : ℝ) : ℝ) : ℂ) * Complex.I := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]
    rw [harg, Complex.exp_mul_I]
    dsimp only [ψc, ψs]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  have hc_int : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      ((hperc.deriv.lift x * u x + hperc.lift x * ux x : ℝ) : ℂ))
      AddCircle.haarAddCircle := hliftc.ofReal (𝕜 := ℂ)
  have hs_int : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      Complex.I * ((hpers.deriv.lift x * u x + hpers.lift x * ux x : ℝ) : ℂ))
      AddCircle.haarAddCircle := (hlifts.ofReal (𝕜 := ℂ)).const_mul Complex.I
  have hcomb : (∫ x : AddCircle (2 * Real.pi),
      (((hperc.deriv.lift x * u x + hperc.lift x * ux x : ℝ) : ℂ) +
        Complex.I * ((hpers.deriv.lift x * u x + hpers.lift x * ux x : ℝ) : ℂ))
      ∂AddCircle.haarAddCircle) = 0 := by
    rw [integral_add hc_int hs_int, integral_const_mul, hc_c, hs_c]
    simp
  have hident : (fun x : AddCircle (2 * Real.pi) ↦
      (((hperc.deriv.lift x * u x + hperc.lift x * ux x : ℝ) : ℂ) +
        Complex.I * ((hpers.deriv.lift x * u x + hpers.lift x * ux x : ℝ) : ℂ))) =
      fun x : AddCircle (2 * Real.pi) ↦
        ((hperc.lift x : ℂ) + Complex.I * (hpers.lift x : ℂ)) * (ux x : ℂ) -
          (Complex.I * n) *
            (((hperc.lift x : ℂ) + Complex.I * (hpers.lift x : ℂ)) * (u x : ℂ)) := by
    ext x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [hperc.lift_coe, hpers.lift_coe, hperc.deriv.lift_coe, hpers.deriv.lift_coe,
      hdc y, hds y]
    dsimp only [ψc, ψs]
    push_cast
    rw [show (Complex.I * n) *
          ((Complex.cos (n * y) + Complex.I * -Complex.sin (n * y)) * (u y : ℂ)) =
        Complex.I * n * Complex.cos (n * y) * u y -
          Complex.I ^ 2 * n * Complex.sin (n * y) * u y by ring, Complex.I_sq]
    ring
  have hi_ux : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      ((hperc.lift x : ℂ) + Complex.I * (hpers.lift x : ℂ)) * (ux x : ℂ))
      AddCircle.haarAddCircle := by
    have h1 : Integrable (fun x : AddCircle (2 * Real.pi) ↦
        ((hperc.lift x * ux x : ℝ) : ℂ)) AddCircle.haarAddCircle :=
      (integrable_mul_continuous_haar h.2.1 hcc_lift).ofReal (𝕜 := ℂ)
    have h2 : Integrable (fun x : AddCircle (2 * Real.pi) ↦
        Complex.I * ((hpers.lift x * ux x : ℝ) : ℂ)) AddCircle.haarAddCircle :=
      ((integrable_mul_continuous_haar h.2.1 hcs_lift).ofReal (𝕜 := ℂ)).const_mul Complex.I
    refine (h1.add h2).congr (.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply]
    push_cast
    ring
  have hi_u : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      (Complex.I * n) *
        (((hperc.lift x : ℂ) + Complex.I * (hpers.lift x : ℂ)) * (u x : ℂ)))
      AddCircle.haarAddCircle := by
    have h1 : Integrable (fun x : AddCircle (2 * Real.pi) ↦
        ((hperc.lift x * u x : ℝ) : ℂ)) AddCircle.haarAddCircle :=
      (integrable_mul_continuous_haar h.1 hcc_lift).ofReal (𝕜 := ℂ)
    have h2 : Integrable (fun x : AddCircle (2 * Real.pi) ↦
        Complex.I * ((hpers.lift x * u x : ℝ) : ℂ)) AddCircle.haarAddCircle :=
      ((integrable_mul_continuous_haar h.1 hcs_lift).ofReal (𝕜 := ℂ)).const_mul Complex.I
    refine ((h1.add h2).congr (.of_forall fun x ↦ ?_)).const_mul (Complex.I * n)
    simp only [Pi.add_apply]
    push_cast
    ring
  rw [hident, integral_sub hi_ux hi_u, integral_const_mul, ← hfc_ux, ← hfc_u, sub_eq_zero] at hcomb
  exact hcomb

/-- If `u, ux ∈ L³(AddCircle (2 * π))`, then `x ↦ u(x)² ux(x)` belongs to `L¹(haarAddCircle)`. -/
theorem integrable_sq_mul {u ux : AddCircle (2 * Real.pi) → ℝ}
    (hu : MemLp u 3 AddCircle.haarAddCircle) (hux : MemLp ux 3 AddCircle.haarAddCircle) :
    Integrable (fun x ↦ u x ^ 2 * ux x) AddCircle.haarAddCircle := by
  have hinv32 : ((3 : ℝ≥0∞) / 2)⁻¹ = 2 / 3 :=
    ENNReal.inv_div (.inl (by norm_num)) (.inl (by norm_num))
  have htriple : ENNReal.HolderTriple 3 3 (3 / 2) := ⟨by
    rw [hinv32, ← one_div, ← ENNReal.add_div]; norm_num⟩
  have hconj : ENNReal.HolderTriple (3 / 2) 3 1 := ⟨by
    rw [hinv32, ← one_div (3 : ℝ≥0∞), ← ENNReal.add_div, inv_one]
    norm_num; exact ENNReal.div_self (by norm_num) (by norm_num)⟩
  have hu2 : MemLp (fun x ↦ u x ^ 2) (3 / 2) AddCircle.haarAddCircle := by
    simpa only [sq] using hu.fun_mul hu
  exact memLp_one_iff_integrable.mp (hu2.fun_mul hux)

/-- If `u ∈ L³(AddCircle (2 * π))`, then `x ↦ u(x)³` belongs to `L¹(haarAddCircle)`. -/
theorem integrable_cube {u : AddCircle (2 * Real.pi) → ℝ}
    (hu : MemLp u 3 AddCircle.haarAddCircle) :
    Integrable (fun x ↦ u x ^ 3) AddCircle.haarAddCircle := by
  simpa only [← pow_succ] using integrable_sq_mul hu hu

/-- If `u, ux ∈ L³(AddCircle (2 * π))`, then `x ↦ u(x) ux(x)²` belongs to `L¹(haarAddCircle)`. -/
theorem integrable_mul_sq {u ux : AddCircle (2 * Real.pi) → ℝ}
    (hu : MemLp u 3 AddCircle.haarAddCircle) (hux : MemLp ux 3 AddCircle.haarAddCircle) :
    Integrable (fun x ↦ u x * ux x ^ 2) AddCircle.haarAddCircle := by
  simpa only [mul_comm] using integrable_sq_mul hux hu

/-- Nonlocal cubic spatial operator of the periodic `ab`-equation in `TauCeti.CircleSobolev (-1) ℂ`
for `u, ux ∈ L³(AddCircle (2 * π))`:
`u² u_x - a u_x³ + D⁻² ∂_x [(b/3) u³ + ((6 - 6a - b)/2) u u_x²] + D⁻² [((2a + b - 2)/2) u_x³]`. -/
def abSpatialOp (a b : ℝ) {u ux : AddCircle (2 * Real.pi) → ℝ}
    (hu : MemLp u 3 AddCircle.haarAddCircle) (hux : MemLp ux 3 AddCircle.haarAddCircle) :
    TauCeti.CircleSobolev (-1) ℂ :=
  circleL1ToSobolev (integrable_sq_mul hu hux) -
    (a : ℂ) • circleL1ToSobolev (integrable_cube hux) +
    TauCeti.CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0)
      (circleHelmholtzInv (-2) 0 (by norm_num)
        (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (-2 : ℝ) + 1 ≤ -1)
          (((b / 3 : ℝ) : ℂ) • circleL1ToSobolev (integrable_cube hu) +
            (((6 - 6 * a - b) / 2 : ℝ) : ℂ) •
              circleL1ToSobolev (integrable_mul_sq hu hux)))) +
    TauCeti.CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 1)
      (circleHelmholtzInv (-1) 1 (by norm_num)
        ((((2 * a + b - 2) / 2 : ℝ) : ℂ) • circleL1ToSobolev (integrable_cube hux)))

theorem abSpatialOp_def (a b : ℝ) {u ux : AddCircle (2 * Real.pi) → ℝ}
    (hu : MemLp u 3 AddCircle.haarAddCircle) (hux : MemLp ux 3 AddCircle.haarAddCircle) :
    abSpatialOp a b hu hux =
      circleL1ToSobolev (integrable_sq_mul hu hux) -
        (a : ℂ) • circleL1ToSobolev (integrable_cube hux) +
        TauCeti.CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0)
          (circleHelmholtzInv (-2) 0 (by norm_num)
            (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (-2 : ℝ) + 1 ≤ -1)
              (((b / 3 : ℝ) : ℂ) • circleL1ToSobolev (integrable_cube hu) +
                (((6 - 6 * a - b) / 2 : ℝ) : ℂ) •
                  circleL1ToSobolev (integrable_mul_sq hu hux)))) +
        TauCeti.CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 1)
          (circleHelmholtzInv (-1) 1 (by norm_num)
            ((((2 * a + b - 2) / 2 : ℝ) : ℂ) • circleL1ToSobolev (integrable_cube hux))) :=
  (rfl)

theorem abSpatialOp_congr_ae (a b : ℝ) {u₁ u₂ ux₁ ux₂ : AddCircle (2 * Real.pi) → ℝ}
    (hu₁ : MemLp u₁ 3 AddCircle.haarAddCircle) (hu₂ : MemLp u₂ 3 AddCircle.haarAddCircle)
    (hux₁ : MemLp ux₁ 3 AddCircle.haarAddCircle) (hux₂ : MemLp ux₂ 3 AddCircle.haarAddCircle)
    (hu : u₁ =ᵐ[AddCircle.haarAddCircle] u₂) (hux : ux₁ =ᵐ[AddCircle.haarAddCircle] ux₂) :
    abSpatialOp a b hu₁ hux₁ = abSpatialOp a b hu₂ hux₂ := by
  rw [abSpatialOp_def, abSpatialOp_def,
    circleL1ToSobolev_congr_ae (integrable_sq_mul hu₁ hux₁) (integrable_sq_mul hu₂ hux₂)
      (by filter_upwards [hu, hux] with x hx1 hx2; simp [hx1, hx2]),
    circleL1ToSobolev_congr_ae (integrable_cube hux₁) (integrable_cube hux₂)
      (by filter_upwards [hux] with x hx; simp [hx]),
    circleL1ToSobolev_congr_ae (integrable_cube hu₁) (integrable_cube hu₂)
      (by filter_upwards [hu] with x hx; simp [hx]),
    circleL1ToSobolev_congr_ae (integrable_mul_sq hu₁ hux₁) (integrable_mul_sq hu₂ hux₂)
      (by filter_upwards [hu, hux] with x hx1 hx2; simp [hx1, hx2])]

@[simp]
theorem abSpatialOp_zero (a b : ℝ)
    (h0 : MemLp (0 : AddCircle (2 * Real.pi) → ℝ) 3 AddCircle.haarAddCircle) :
    abSpatialOp a b h0 h0 = 0 := by
  have h01 : Integrable (0 : AddCircle (2 * Real.pi) → ℝ) AddCircle.haarAddCircle :=
    integrable_zero _ _ _
  rw [abSpatialOp_def,
    circleL1ToSobolev_congr_ae (integrable_sq_mul h0 h0) h01 (.of_forall fun _ ↦ by simp),
    circleL1ToSobolev_congr_ae (integrable_cube h0) h01 (.of_forall fun _ ↦ by simp),
    circleL1ToSobolev_congr_ae (integrable_mul_sq h0 h0) h01 (.of_forall fun _ ↦ by simp),
    circleL1ToSobolev_zero]
  simp

/-- Specialization of `abSpatialOp` to the FORQ equation (`a = 1/3`, `b = 2`). -/
theorem abSpatialOp_forq {u ux : AddCircle (2 * Real.pi) → ℝ}
    (hu : MemLp u 3 AddCircle.haarAddCircle) (hux : MemLp ux 3 AddCircle.haarAddCircle) :
    abSpatialOp (1 / 3) 2 hu hux =
      circleL1ToSobolev (integrable_sq_mul hu hux) -
        ((1 / 3 : ℝ) : ℂ) • circleL1ToSobolev (integrable_cube hux) +
        TauCeti.CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0)
          (circleHelmholtzInv (-2) 0 (by norm_num)
            (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (-2 : ℝ) + 1 ≤ -1)
              (((2 / 3 : ℝ) : ℂ) • circleL1ToSobolev (integrable_cube hu) +
                circleL1ToSobolev (integrable_mul_sq hu hux)))) +
        TauCeti.CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 1)
          (circleHelmholtzInv (-1) 1 (by norm_num)
            (((1 / 3 : ℝ) : ℂ) • circleL1ToSobolev (integrable_cube hux))) := by
  rw [abSpatialOp_def]
  norm_num

/-- Specialization of `abSpatialOp` to the Novikov equation (`a = 0`, `b = 3`). -/
theorem abSpatialOp_novikov {u ux : AddCircle (2 * Real.pi) → ℝ}
    (hu : MemLp u 3 AddCircle.haarAddCircle) (hux : MemLp ux 3 AddCircle.haarAddCircle) :
    abSpatialOp 0 3 hu hux =
      circleL1ToSobolev (integrable_sq_mul hu hux) +
        TauCeti.CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0)
          (circleHelmholtzInv (-2) 0 (by norm_num)
            (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (-2 : ℝ) + 1 ≤ -1)
              (circleL1ToSobolev (integrable_cube hu) +
                ((3 / 2 : ℝ) : ℂ) •
                  circleL1ToSobolev (integrable_mul_sq hu hux)))) +
        TauCeti.CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 1)
          (circleHelmholtzInv (-1) 1 (by norm_num)
            (((1 / 2 : ℝ) : ℂ) • circleL1ToSobolev (integrable_cube hux))) := by
  rw [abSpatialOp_def]
  norm_num

/-- Evaluating `abSpatialOp a b hu hux` on `(1 - ∂_x²) ψ` (`ψ ∈ H³(𝕋)`) eliminates the nonlocal
Helmholtz resolvents and expresses the pairing as three Haar integrals on `AddCircle (2 * π)`. -/
theorem abSpatialOp_apply_sub_deriv_two (a b : ℝ) {u ux : AddCircle (2 * Real.pi) → ℝ}
    (hu : MemLp u 3 AddCircle.haarAddCircle) (hux : MemLp ux 3 AddCircle.haarAddCircle)
    (ψ : TauCeti.CircleSobolev 3 ℂ) :
    let ψc := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num)
      (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) ψ)
    let ψ'c := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num)
      (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (2 : ℝ) + 1 ≤ 3) ψ))
    let φc := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num)
      (circleHelmholtzOp 1 3 (by norm_num) ψ)
    circlePairing (abSpatialOp a b hu hux) (circleHelmholtzOp 1 3 (by norm_num) ψ) =
      (∫ x : AddCircle (2 * Real.pi),
        ((u x ^ 2 * ux x - a * ux x ^ 3 : ℝ) : ℂ) * φc x ∂AddCircle.haarAddCircle) -
      (∫ x : AddCircle (2 * Real.pi),
        ((b / 3 * u x ^ 3 + (6 - 6 * a - b) / 2 * u x * ux x ^ 2 : ℝ) : ℂ) * ψ'c x
        ∂AddCircle.haarAddCircle) +
      (∫ x : AddCircle (2 * Real.pi),
        (((2 * a + b - 2) / 2 * ux x ^ 3 : ℝ) : ℂ) * ψc x ∂AddCircle.haarAddCircle) := by
  rw [abSpatialOp_def, map_add, map_add, map_sub, map_smul, add_apply, add_apply, sub_apply,
    smul_apply, smul_eq_mul, circlePairing_helmholtzInv_deriv_sub_deriv_two,
    circlePairing_helmholtzInv_sub_deriv_two, map_add, map_smul, map_smul, map_smul,
    add_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rw [circlePairing_circleL1ToSobolev_eq_integral (integrable_sq_mul hu hux),
    circlePairing_circleL1ToSobolev_eq_integral (integrable_cube hux),
    circlePairing_circleL1ToSobolev_eq_integral (integrable_cube hu),
    circlePairing_circleL1ToSobolev_eq_integral (integrable_mul_sq hu hux),
    circlePairing_circleL1ToSobolev_eq_integral (integrable_cube hux)]
  set φ := circleHelmholtzOp 1 3 (by norm_num) ψ
  set ψ₁ := TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) ψ
  set ψ' := TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
    (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (2 : ℝ) + 1 ≤ 3) ψ)
  set φc := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num) φ
  set ψc := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num) ψ₁
  set ψ'c := TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num) ψ'
  have hi1 : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      ((u x ^ 2 * ux x : ℝ) : ℂ) * φc x) AddCircle.haarAddCircle :=
    MeasureTheory.Integrable.mul_bdd (c := ‖φc‖)
      (integrable_sq_mul hu hux).ofReal φc.continuous.aestronglyMeasurable
      (.of_forall fun x ↦ φc.norm_coe_le_norm x)
  have hi2 : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      (a : ℂ) * (((ux x ^ 3 : ℝ) : ℂ) * φc x)) AddCircle.haarAddCircle :=
    (MeasureTheory.Integrable.mul_bdd (c := ‖φc‖)
      (integrable_cube hux).ofReal φc.continuous.aestronglyMeasurable
      (.of_forall fun x ↦ φc.norm_coe_le_norm x)).const_mul _
  have hi3 : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      ((b / 3 : ℝ) : ℂ) * (((u x ^ 3 : ℝ) : ℂ) * ψ'c x)) AddCircle.haarAddCircle :=
    (MeasureTheory.Integrable.mul_bdd (c := ‖ψ'c‖)
      (integrable_cube hu).ofReal ψ'c.continuous.aestronglyMeasurable
      (.of_forall fun x ↦ ψ'c.norm_coe_le_norm x)).const_mul _
  have hi4 : Integrable (fun x : AddCircle (2 * Real.pi) ↦
      (((6 - 6 * a - b) / 2 : ℝ) : ℂ) * (((u x * ux x ^ 2 : ℝ) : ℂ) * ψ'c x))
      AddCircle.haarAddCircle :=
    (MeasureTheory.Integrable.mul_bdd (c := ‖ψ'c‖)
      (integrable_mul_sq hu hux).ofReal ψ'c.continuous.aestronglyMeasurable
      (.of_forall fun x ↦ ψ'c.norm_coe_le_norm x)).const_mul _
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hi1 hi2, ← integral_add hi3 hi4, ← sub_eq_add_neg]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_ <;>
    refine integral_congr_ae (.of_forall fun x ↦ ?_) <;>
    · push_cast; ring

/-- Space-time distributional weak solution of the periodic `ab`-equation on a time set `I ⊆ ℝ`:
`u t` and its periodic spatial weak derivative `ux t` belong to `L³(AddCircle (2 * π))` for each
`t ∈ I`, and for every spatial test `φ ∈ H¹(𝕋)` and compactly supported smooth `η` with
`tsupport η ⊆ I`, the weak time-evolution identity holds with integrable time pairings. -/
def IsABWeakSolution (a b : ℝ) (I : Set ℝ) (u : ℝ → AddCircle (2 * Real.pi) → ℝ) : Prop :=
  ∃ ux : ℝ → AddCircle (2 * Real.pi) → ℝ,
    (∀ t ∈ I, HasPeriodicWeakDeriv (u t) (ux t)) ∧
    ∃ (hu : ∀ t ∈ I, MemLp (u t) 3 AddCircle.haarAddCircle)
      (hux : ∀ t ∈ I, MemLp (ux t) 3 AddCircle.haarAddCircle),
      ∀ (φ : TauCeti.CircleSobolev 1 ℂ) (η : ℝ → ℝ),
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
        Integrable (fun t : ℝ ↦ -(@dite ℂ (t ∈ I) (Classical.propDecidable _)
          (fun ht ↦ circlePairing (circleL1ToSobolev ((hu t ht).integrable (by norm_num))) φ)
          (fun _ ↦ 0)) * ((deriv η t : ℝ) : ℂ)) volume ∧
        Integrable (fun t : ℝ ↦ (@dite ℂ (t ∈ I) (Classical.propDecidable _)
          (fun ht ↦ circlePairing (abSpatialOp a b (hu t ht) (hux t ht)) φ) (fun _ ↦ 0)) *
            (η t : ℂ)) volume ∧
        (∫ t : ℝ, (-(@dite ℂ (t ∈ I) (Classical.propDecidable _)
            (fun ht ↦ circlePairing (circleL1ToSobolev ((hu t ht).integrable (by norm_num))) φ)
            (fun _ ↦ 0)) * ((deriv η t : ℝ) : ℂ) +
          (@dite ℂ (t ∈ I) (Classical.propDecidable _)
            (fun ht ↦ circlePairing (abSpatialOp a b (hu t ht) (hux t ht)) φ) (fun _ ↦ 0)) *
              (η t : ℂ))) = 0

theorem isABWeakSolution_def (a b : ℝ) (I : Set ℝ)
    (u : ℝ → AddCircle (2 * Real.pi) → ℝ) :
    IsABWeakSolution a b I u =
      (∃ ux : ℝ → AddCircle (2 * Real.pi) → ℝ,
        (∀ t ∈ I, HasPeriodicWeakDeriv (u t) (ux t)) ∧
        ∃ (hu : ∀ t ∈ I, MemLp (u t) 3 AddCircle.haarAddCircle)
          (hux : ∀ t ∈ I, MemLp (ux t) 3 AddCircle.haarAddCircle),
          ∀ (φ : TauCeti.CircleSobolev 1 ℂ) (η : ℝ → ℝ),
            ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
            Integrable (fun t : ℝ ↦ -(@dite ℂ (t ∈ I) (Classical.propDecidable _)
              (fun ht ↦ circlePairing (circleL1ToSobolev
                ((hu t ht).integrable (by norm_num))) φ) (fun _ ↦ 0)) *
                ((deriv η t : ℝ) : ℂ)) volume ∧
            Integrable (fun t : ℝ ↦ (@dite ℂ (t ∈ I) (Classical.propDecidable _)
              (fun ht ↦ circlePairing (abSpatialOp a b (hu t ht) (hux t ht)) φ)
                (fun _ ↦ 0)) * (η t : ℂ)) volume ∧
            (∫ t : ℝ, (-(@dite ℂ (t ∈ I) (Classical.propDecidable _)
                (fun ht ↦ circlePairing (circleL1ToSobolev
                  ((hu t ht).integrable (by norm_num))) φ) (fun _ ↦ 0)) *
                  ((deriv η t : ℝ) : ℂ) +
              (@dite ℂ (t ∈ I) (Classical.propDecidable _)
                (fun ht ↦ circlePairing (abSpatialOp a b (hu t ht) (hux t ht)) φ)
                  (fun _ ↦ 0)) * (η t : ℂ))) = 0) :=
  (rfl)

theorem isABWeakSolution_iff {a b : ℝ} {I : Set ℝ}
    {u : ℝ → AddCircle (2 * Real.pi) → ℝ} :
    IsABWeakSolution a b I u ↔
      ∃ ux : ℝ → AddCircle (2 * Real.pi) → ℝ,
        (∀ t ∈ I, HasPeriodicWeakDeriv (u t) (ux t)) ∧
        ∃ (hu : ∀ t ∈ I, MemLp (u t) 3 AddCircle.haarAddCircle)
          (hux : ∀ t ∈ I, MemLp (ux t) 3 AddCircle.haarAddCircle),
          ∀ (φ : TauCeti.CircleSobolev 1 ℂ) (η : ℝ → ℝ),
            ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
            Integrable (fun t : ℝ ↦ -(@dite ℂ (t ∈ I) (Classical.propDecidable _)
              (fun ht ↦ circlePairing (circleL1ToSobolev
                ((hu t ht).integrable (by norm_num))) φ) (fun _ ↦ 0)) *
                ((deriv η t : ℝ) : ℂ)) volume ∧
            Integrable (fun t : ℝ ↦ (@dite ℂ (t ∈ I) (Classical.propDecidable _)
              (fun ht ↦ circlePairing (abSpatialOp a b (hu t ht) (hux t ht)) φ)
                (fun _ ↦ 0)) * (η t : ℂ)) volume ∧
            (∫ t : ℝ, (-(@dite ℂ (t ∈ I) (Classical.propDecidable _)
                (fun ht ↦ circlePairing (circleL1ToSobolev
                  ((hu t ht).integrable (by norm_num))) φ) (fun _ ↦ 0)) *
                  ((deriv η t : ℝ) : ℂ) +
              (@dite ℂ (t ∈ I) (Classical.propDecidable _)
                (fun ht ↦ circlePairing (abSpatialOp a b (hu t ht) (hux t ht)) φ)
                  (fun _ ↦ 0)) * (η t : ℂ))) = 0 :=
  (Iff.rfl)

theorem IsABWeakSolution.mono {a b : ℝ} {I J : Set ℝ}
    {u : ℝ → AddCircle (2 * Real.pi) → ℝ} (h : IsABWeakSolution a b I u) (hJI : J ⊆ I) :
    IsABWeakSolution a b J u := by
  classical
  obtain ⟨ux, hw, hu, hux, hpair⟩ := h
  refine ⟨ux, fun t ht ↦ hw t (hJI ht), fun t ht ↦ hu t (hJI ht),
    fun t ht ↦ hux t (hJI ht), fun φ η hηs hηc hηJ ↦ ?_⟩
  obtain ⟨hi1, hi2, hint⟩ := hpair φ η hηs hηc (hηJ.trans hJI)
  have hf1 : (fun t : ℝ ↦
      -(if ht : t ∈ J then circlePairing (circleL1ToSobolev
        ((hu t (hJI ht)).integrable (by norm_num))) φ else 0) * ((deriv η t : ℝ) : ℂ)) =
      (fun t : ℝ ↦
        -(if ht : t ∈ I then circlePairing (circleL1ToSobolev
          ((hu t ht).integrable (by norm_num))) φ else 0) * ((deriv η t : ℝ) : ℂ)) := by
    ext t; by_cases htJ : t ∈ J
    · simp [htJ, hJI htJ]
    · simp [(notMem_tsupport_iff_eventuallyEq.mp fun hmem ↦ htJ (hηJ hmem)).deriv_eq]
  have hf2 : (fun t : ℝ ↦
      (if ht : t ∈ J then circlePairing (abSpatialOp a b (hu t (hJI ht)) (hux t (hJI ht))) φ
        else 0) * (η t : ℂ)) =
      (fun t : ℝ ↦
        (if ht : t ∈ I then circlePairing (abSpatialOp a b (hu t ht) (hux t ht)) φ
          else 0) * (η t : ℂ)) := by
    ext t; by_cases htJ : t ∈ J
    · simp [htJ, hJI htJ]
    · simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ htJ (hηJ hmem)]
  rw [hf1, hf2]
  exact ⟨hi1, hi2, by rw [funext fun t ↦ congrArg₂ (· + ·) (congrFun hf1 t) (congrFun hf2 t), hint]⟩

@[simp]
theorem isABWeakSolution_zero (a b : ℝ) (I : Set ℝ) :
    IsABWeakSolution a b I (fun _ _ ↦ 0) := by
  classical
  refine ⟨fun _ _ ↦ 0, fun _ _ ↦ hasPeriodicWeakDeriv_zero,
    fun _ _ ↦ MemLp.zero, fun _ _ ↦ MemLp.zero, fun _ _ _ _ _ ↦ ?_⟩
  have h0 : (0 : AddCircle (2 * Real.pi) → ℝ) = fun _ ↦ 0 := rfl
  simp only [← h0, circleL1ToSobolev_zero, abSpatialOp_zero, map_zero,
    zero_apply, dite_eq_ite, ite_self, neg_zero, zero_mul, add_zero,
    integral_zero, and_true]
  exact ⟨integrable_zero _ _ _, integrable_zero _ _ _⟩

/-- Solution of the `H^s(𝕋)` Cauchy problem (`TauCeti.CircleSobolev s ℂ`) for the periodic
`ab`-equation on `[0, T]` with initial datum `u₀ : TauCeti.CircleSobolev s ℂ`. -/
def IsABCauchySolution (a b s : ℝ) (u₀ : TauCeti.CircleSobolev s ℂ) (T : ℝ)
    (U : ℝ → TauCeti.CircleSobolev s ℂ) : Prop :=
  0 < T ∧ ContinuousOn U (Set.Icc 0 T) ∧ U 0 = u₀ ∧
    ∃ u : ℝ → AddCircle (2 * Real.pi) → ℝ,
      IsABWeakSolution a b (Set.Ioo 0 T) u ∧
      ∀ t ∈ Set.Icc 0 T,
        MemLp (u t) 3 AddCircle.haarAddCircle ∧
        ∀ n : ℤ, (U t).coeff n = fourierCoeff (fun x ↦ (u t x : ℂ)) n

theorem isABCauchySolution_def (a b s : ℝ) (u₀ : TauCeti.CircleSobolev s ℂ) (T : ℝ)
    (U : ℝ → TauCeti.CircleSobolev s ℂ) :
    IsABCauchySolution a b s u₀ T U =
      (0 < T ∧ ContinuousOn U (Set.Icc 0 T) ∧ U 0 = u₀ ∧
        ∃ u : ℝ → AddCircle (2 * Real.pi) → ℝ,
          IsABWeakSolution a b (Set.Ioo 0 T) u ∧
          ∀ t ∈ Set.Icc 0 T,
            MemLp (u t) 3 AddCircle.haarAddCircle ∧
            ∀ n : ℤ, (U t).coeff n = fourierCoeff (fun x ↦ (u t x : ℂ)) n) :=
  (rfl)

theorem isABCauchySolution_iff {a b s : ℝ} {u₀ : TauCeti.CircleSobolev s ℂ} {T : ℝ}
    {U : ℝ → TauCeti.CircleSobolev s ℂ} :
    IsABCauchySolution a b s u₀ T U ↔
      0 < T ∧ ContinuousOn U (Set.Icc 0 T) ∧ U 0 = u₀ ∧
        ∃ u : ℝ → AddCircle (2 * Real.pi) → ℝ,
          IsABWeakSolution a b (Set.Ioo 0 T) u ∧
          ∀ t ∈ Set.Icc 0 T,
            MemLp (u t) 3 AddCircle.haarAddCircle ∧
            ∀ n : ℤ, (U t).coeff n = fourierCoeff (fun x ↦ (u t x : ℂ)) n :=
  (Iff.rfl)

theorem isABCauchySolution_zero (a b s : ℝ) {T : ℝ} (hT : 0 < T) :
    IsABCauchySolution a b s 0 T (fun _ ↦ 0) := by
  refine ⟨hT, continuousOn_const, rfl, fun _ _ ↦ 0,
    isABWeakSolution_zero a b (Set.Ioo 0 T), fun _ _ ↦ ⟨MemLp.zero, fun n ↦ ?_⟩⟩
  simp [fourierCoeff]

end Papers.arxiv_2003_09250

end
