module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Xin Dong, "Boundary asymptotics of
   the relative Bergman kernel metric for curves", arXiv:2005.11826v3,
   https://arxiv.org/abs/2005.11826, DOI: https://doi.org/10.1007/s00526-022-02347-9. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HyperellipticPeriod.RiemannBilinear
public import Papers.arxiv_2005_11826.AsymptoticEngine
public import Papers.arxiv_2005_11826.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cusp I Hyperelliptic Period Matrices and Branch-Square-Root Expansions

This module defines the unshifted Cusp I period matrices `cuspIA`, `cuspIB`, `cuspIZ`, proves their
exact shift-cancellation and Bergman–Siegel identities, defines the Cusp I elliptic moments and
leading branch constants, and establishes the exact branch evaluations of `spiralSqrtPlus` and
`spiralSqrt` along the inner even and odd cuts for the degenerating Cusp I family
$X_\lambda : y^2 = x(x^2 - \lambda)P(x)$ ($\lambda = s^2$) in Sections 5 and 6 of Robert Xin Dong,
*Boundary asymptotics of the relative Bergman kernel metric for curves* (`arXiv:2005.11826v3`).

## Main declarations

- **Unshifted Cusp I period matrices & shift cancellation**:
  `cuspIA`, `cuspIB`, `cuspIZ`, `isUnit_det_cuspIA`, `cuspIZ_eq_inv_mul`,
  `cuspIA_inv_mulVec_monomialVec`, `bergmanKernelZ_cuspIRoots_eq_siegelQuadForm`.
- **Cusp I elliptic moments and leading constants**:
  `cuspIMoment`, `cuspIMoment_zero`, `cuspIMoment_one`, `cuspIOuterConst`, `cuspIOuterConstAt`,
  `cuspILeadingConst`, `cuspILeadingConst_sq`, `cuspILeadingConst_ne_zero`, `cuspIA0Col`,
  `cuspIB0Col`.
- **Inner branch evaluations and perturbation bounds**:
  `exists_outerConst_bound_slit`, `norm_prod_cpow_neg_half_sub_one_le`,
  `spiralSqrtPlus_cuspIShifted_even`, `spiralSqrt_cuspIShifted_odd`.

## Source correspondence

Supports Lemmas 5.2, 5.3, 6.1, and 6.2 in Sections 5 and 6 of `main.tex`
(`arXiv:2005.11826v3`).

## Formalization notes

None in the definitions and branch identities established in this module.
-/

@[expose] public section

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped Asymptotics BigOperators ComplexConjugate Interval Real

noncomputable section

namespace Papers.arxiv_2005_11826

/-! ### 1. Unshifted Cusp I period matrices and shift-cancellation identities -/

section CuspIPeriodDefs

/-- The unshifted Cusp I $A$-period matrix in the standard monomial basis `x^i dx / y` on
`y² = x(x² - s²) P(x)`, obtained from the ordered-modulus shifted curve by `shiftMatrix g s`. -/
def cuspIA {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  Hyperelliptic.shiftMatrix g s * Hyperelliptic.periodA 1 (cuspIShiftedRoots a s)

theorem cuspIA_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ) :
    cuspIA a s =
      Hyperelliptic.shiftMatrix g s * Hyperelliptic.periodA 1 (cuspIShiftedRoots a s) := rfl

/-- The unshifted Cusp I $B$-period matrix in the standard monomial basis `x^i dx / y` on
`y² = x(x² - s²) P(x)`. -/
def cuspIB {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  Hyperelliptic.shiftMatrix g s * Hyperelliptic.periodB 1 (cuspIShiftedRoots a s)

theorem cuspIB_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ) :
    cuspIB a s =
      Hyperelliptic.shiftMatrix g s * Hyperelliptic.periodB 1 (cuspIShiftedRoots a s) := rfl

/-- The normalized Cusp I period matrix `Z(s) = A(s)⁻¹ B(s)`, identical for the shifted and
unshifted bases. -/
def cuspIZ {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  Hyperelliptic.normalizedPeriodMatrix 1 (cuspIShiftedRoots a s)

theorem cuspIZ_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ) :
    cuspIZ a s = Hyperelliptic.normalizedPeriodMatrix 1 (cuspIShiftedRoots a s) := rfl

/-- When `cuspIShiftedRoots a s` has ordered moduli, `cuspIA a s` has unit determinant. -/
theorem isUnit_det_cuspIA {g : ℕ} {a : Fin (2 * g - 2) → ℂ} {s : ℂ}
    (hr : Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s)) :
    IsUnit (cuspIA a s).det := by
  rw [cuspIA_def, Matrix.det_mul]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Hyperelliptic.isUnit_shiftMatrix g s)).mul
    (Hyperelliptic.isUnit_det_periodA one_ne_zero hr)

/-- Exact shift cancellation: `(cuspIA a s)⁻¹ * cuspIB a s = cuspIZ a s`. -/
theorem cuspIZ_eq_inv_mul {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s : ℂ) :
    (cuspIA a s)⁻¹ * cuspIB a s = cuspIZ a s := by
  have hS : (Hyperelliptic.shiftMatrix g s)⁻¹ * Hyperelliptic.shiftMatrix g s = 1 := by
    rw [Hyperelliptic.inv_shiftMatrix, Hyperelliptic.shiftMatrix_mul, neg_add_cancel,
      Hyperelliptic.shiftMatrix_zero]
  rw [cuspIA_def, cuspIB_def, cuspIZ_def, Hyperelliptic.normalizedPeriodMatrix_def,
    Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (Hyperelliptic.shiftMatrix g s)⁻¹,
    hS, Matrix.one_mul]

/-- Exact action of `(cuspIA a s)⁻¹` on the unshifted monomial vector:
`(cuspIA a s)⁻¹ *ᵥ m(x) = (periodA 1 (cuspIShiftedRoots a s))⁻¹ *ᵥ m(x + s)`. -/
theorem cuspIA_inv_mulVec_monomialVec {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (s x : ℂ) :
    (cuspIA a s)⁻¹ *ᵥ Hyperelliptic.monomialVec g x =
      (Hyperelliptic.periodA 1 (cuspIShiftedRoots a s))⁻¹ *ᵥ
        Hyperelliptic.monomialVec g (x + s) := by
  rw [cuspIA_def, Matrix.mul_inv_rev, ← Matrix.mulVec_mulVec, Hyperelliptic.inv_shiftMatrix,
    Hyperelliptic.shiftMatrix_mulVec_monomialVec, sub_neg_eq_add]

/-- Exact Bergman–Siegel identity for the unshifted Cusp I curve in terms of `cuspIA` and
`cuspIZ`. -/
theorem bergmanKernelZ_cuspIRoots_eq_siegelQuadForm {g : ℕ} (hg : 1 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} {s : ℂ}
    (hr : Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s)) (z : ℂ) :
    Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a s) z =
      4 * ‖z‖ ^ 2 *
        Matrix.siegelQuadForm (cuspIZ a s)
          ((cuspIA a s)⁻¹ *ᵥ Hyperelliptic.monomialVec g (z ^ 2)) /
        ‖z ^ 2 * (z ^ 4 - s ^ 2) * outerPoly a (z ^ 2)‖ := by
  rw [Hyperelliptic.bergmanKernelZ_def,
    bergmanKernelX_cuspIRoots_eq_shifted (cuspIRoots_injective_of_shifted hr),
    Hyperelliptic.bergmanKernelX_eq_siegelQuadForm one_ne_zero hr,
    ← cuspIA_inv_mulVec_monomialVec, ← cuspIZ_def, evalPoly_cuspIShiftedRoots hg, mul_div_assoc]
  congr 2; ring_nf

/-- The `k`-th real Cusp I elliptic moment `2 ∫ u in 0..1, (u - 1) ^ k / √(u(1 - u)(2 - u))`. -/
def cuspIMoment (k : ℕ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..1, (u - 1) ^ k / Real.sqrt (u * (1 - u) * (2 - u))

theorem cuspIMoment_def (k : ℕ) :
    cuspIMoment k = 2 * ∫ u in (0 : ℝ)..1, (u - 1) ^ k / Real.sqrt (u * (1 - u) * (2 - u)) := rfl

/-- Zero-th Cusp I moment equals `cuspIConstC5`. -/
theorem cuspIMoment_zero : cuspIMoment 0 = cuspIConstC5 := by
  simp [cuspIMoment_def, cuspIConstC5_def]

/-- First Cusp I moment equals `-cuspIConstC4`. -/
theorem cuspIMoment_one : cuspIMoment 1 = -cuspIConstC4 := by
  rw [cuspIMoment_def, cuspIConstC4_def, ← mul_neg, ← intervalIntegral.integral_neg]
  congr 1; exact intervalIntegral.integral_congr fun u _ ↦ by
    rw [pow_one, ← neg_div, neg_sub]

/-- Outer constant factor `K₀(a)` in the inner branch expansion of
`spiralSqrt 1 (cuspIShiftedRoots a s)` satisfying `K₀(a)² = -2 * outerPoly a 0`. -/
def cuspIOuterConst {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) : ℂ :=
  -(Real.sqrt 2 : ℂ) * (a ⟨0, by omega⟩) ^ ((1 : ℂ) / 2) *
    Hyperelliptic.raySqrt (cuspNormRoots a (Fin.last (2 * (g - 1))))
      (Hyperelliptic.spiralArg (cuspNormRoots a) (Fin.last (2 * (g - 1)))) 0 *
    ∏ j : Fin (g - 1) with j.val ≠ 0,
      Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * j.val, by omega⟩)
        (Hyperelliptic.spiralSegDeriv (cuspNormRoots a) ⟨2 * j.val, by omega⟩)
        (cuspNormRoots a ⟨2 * j.val + 1, by omega⟩) 0

/-- Outer constant factor `K_s(a)` at parameter `s` in the inner branch expansion of
`spiralSqrt 1 (cuspIShiftedRoots a s)`. -/
def cuspIOuterConstAt {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) (s : ℂ) : ℂ :=
  Hyperelliptic.raySqrt (cuspIShiftedRoots a s (Fin.last (2 * g)))
      (Hyperelliptic.spiralArg (cuspIShiftedRoots a s) (Fin.last (2 * g))) 0 *
    (∏ j : Fin (g - 1) with j.val ≠ 0,
      Hyperelliptic.cutSqrt
        (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * (j.val + 1), by omega⟩)
        (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * (j.val + 1), by omega⟩)
        (cuspIShiftedRoots a s ⟨2 * (j.val + 1) + 1, by omega⟩) 0) *
    (-(Real.sqrt 2 : ℂ) * (a ⟨0, by omega⟩ + s) ^ ((1 : ℂ) / 2))

/-- Canonical branch of `1 / √(P(0))` appearing in the first column of `cuspIA a s`:
`cuspILeadingConst hg a = I * √2 / cuspIOuterConst hg a`, satisfying
`(cuspILeadingConst hg a)² = (outerPoly a 0)⁻¹`. -/
def cuspILeadingConst {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) : ℂ :=
  Complex.I * (Real.sqrt 2 : ℂ) / cuspIOuterConst hg a

/-- Definitional unfolding of `cuspILeadingConst`. -/
theorem cuspILeadingConst_def {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) :
    cuspILeadingConst hg a = Complex.I * (Real.sqrt 2 : ℂ) / cuspIOuterConst hg a := rfl

/-- Limit of row `0`, column `m + 1` of `cuspIA a s` as `s → 0`:
`∮ x in C(0, midRadius (cuspNormRoots a) m), (x * spiralSqrt 1 (cuspNormRoots a) x)⁻¹`. -/
def cuspIA0Col {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (m : Fin (g - 1)) : ℂ :=
  ∮ x in C(0, Hyperelliptic.midRadius (cuspNormRoots a) m),
    (x * Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x)⁻¹

/-- Definitional unfolding of `cuspIA0Col`. -/
theorem cuspIA0Col_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (m : Fin (g - 1)) :
    cuspIA0Col a m = ∮ x in C(0, Hyperelliptic.midRadius (cuspNormRoots a) m),
      (x * Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x)⁻¹ := rfl

/-- Limit of row `0`, column `m + 1` of `cuspIB a s` as `s → 0`:
`-2 ∫ t in 0..1, (γ(t) * spiralSqrt 1 (cuspNormRoots a) (γ(t)))⁻¹ * γ'(t)` along the `m`-th odd
spiral segment of `cuspNormRoots a`. -/
def cuspIB0Col {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (m : Fin (g - 1)) : ℂ :=
  -2 * ∫ t in (0 : ℝ)..1,
    (Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩ t *
      Hyperelliptic.spiralSqrt 1 (cuspNormRoots a)
        (Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩ t))⁻¹ *
      Hyperelliptic.spiralSegDeriv (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩ t

/-- Definitional unfolding of `cuspIB0Col`. -/
theorem cuspIB0Col_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (m : Fin (g - 1)) :
    cuspIB0Col a m = -2 * ∫ t in (0 : ℝ)..1,
      (Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩ t *
        Hyperelliptic.spiralSqrt 1 (cuspNormRoots a)
          (Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩ t))⁻¹ *
        Hyperelliptic.spiralSegDeriv (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩ t := rfl

end CuspIPeriodDefs

/-! ### 2. Complex square-root, branch-at-zero, and slit-plane helpers -/

section BranchHelpers

private lemma cpow_half_sq (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  rw [show ((1 : ℂ) / 2) = (2⁻¹ : ℂ) by norm_num]; exact Complex.cpow_ofNat_inv_pow z 2

private lemma cpow_of_re_pos_mul {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) (c : ℂ) :
    (z * w) ^ c = z ^ c * w ^ c := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have harg_z : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have harg_w : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have hlog : Complex.log (z * w) = Complex.log z + Complex.log w :=
    Complex.log_mul hz0 hw0 ⟨by linarith [(abs_lt.mp harg_z).1, (abs_lt.mp harg_w).1],
      by linarith [(abs_lt.mp harg_z).2, (abs_lt.mp harg_w).2]⟩
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hz0 hw0), Complex.cpow_def_of_ne_zero hz0,
    Complex.cpow_def_of_ne_zero hw0, hlog, add_mul, Complex.exp_add]

private lemma cpow_half_of_pos_real_mul {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w ≠ 0) :
    ((t : ℂ) * w) ^ ((1 : ℂ) / 2) = (Real.sqrt t : ℂ) * w ^ ((1 : ℂ) / 2) := by
  have hlog : Complex.log ((t : ℂ) * w) = Complex.log (t : ℂ) + Complex.log w := by
    rw [mul_comm, Complex.log_mul_ofReal t ht w hw, Complex.ofReal_log ht.le, add_comm]
  have hsqrt : ((t : ℂ)) ^ ((1 : ℂ) / 2) = (Real.sqrt t : ℂ) := by
    rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow ht.le,
      Real.sqrt_eq_rpow]
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hw),
    hlog, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
    ← Complex.cpow_def_of_ne_zero hw, hsqrt]

private lemma cpow_half_eq_sqrt_norm_mul_exp {z : ℂ} (hz : z ≠ 0) :
    z ^ ((1 : ℂ) / 2) = (Real.sqrt ‖z‖ : ℂ) * Complex.exp (Complex.I * ((z.arg / 2 : ℝ) : ℂ)) := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hlog : Complex.log z = (Real.log ‖z‖ : ℂ) + (z.arg : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  rw [Complex.cpow_def_of_ne_zero hz, hlog, add_mul, Complex.exp_add]
  have h1 : Complex.exp ((Real.log ‖z‖ : ℂ) * ((1 : ℂ) / 2)) = (Real.sqrt ‖z‖ : ℂ) := by
    rw [show (Real.log ‖z‖ : ℂ) * ((1 : ℂ) / 2) = ((Real.log ‖z‖ * (1 / 2) : ℝ) : ℂ) by
        push_cast; ring,
      ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
  rw [h1]; congr 2; push_cast; ring

private lemma raySqrt_zero_eq {rLast : ℂ} {α : ℝ} (hrLast : rLast ≠ 0)
    (hpolar : rLast = (‖rLast‖ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) :
    Hyperelliptic.raySqrt rLast α 0 =
      (Real.sqrt ‖rLast‖ : ℂ) * Complex.exp (Complex.I * (((α + Real.pi) / 2 : ℝ) : ℂ)) := by
  have hpos : 0 < ‖rLast‖ := norm_pos_iff.mpr hrLast
  have hexp_neg : Complex.exp (-Complex.I * ((α + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (-Complex.I * (α : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add,
      show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]; ring
  have harg : (0 - rLast) * Complex.exp (-Complex.I * ((α + Real.pi : ℝ) : ℂ)) = (‖rLast‖ : ℂ) := by
    rw [zero_sub, hexp_neg, neg_mul, mul_neg, neg_neg]
    conv_lhs => rw [hpolar]
    rw [mul_assoc, ← Complex.exp_add,
      show Complex.I * (α : ℂ) + -Complex.I * (α : ℂ) = 0 by ring, Complex.exp_zero, mul_one]
  rw [Hyperelliptic.raySqrt_def, harg,
    show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hpos.le,
    ← Real.sqrt_eq_rpow, mul_comm]

private lemma cutSqrt_zero_eq {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : Hyperelliptic.IsOrderedModuli r) (k : Fin (2 * g)) (hk0 : 0 < ‖r k.castSucc‖) :
    Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg r k) (Hyperelliptic.spiralSegDeriv r k)
        (r k.succ) 0 =
      -(Real.sqrt (‖r k.castSucc‖ * ‖r k.succ‖) : ℂ) *
        Complex.exp (Complex.I *
          (((Hyperelliptic.spiralArg r k.castSucc + Hyperelliptic.spiralArg r k.succ) / 2 : ℝ) :
            ℂ)) := by
  set ρ₀ := ‖r k.castSucc‖
  set ρ₁ := ‖r k.succ‖
  set θ₀ := Hyperelliptic.spiralArg r k.castSucc
  set θ₁ := Hyperelliptic.spiralArg r k.succ
  have hlt : ρ₀ < ρ₁ := hr Fin.castSucc_lt_succ
  have hρ₁ : 0 < ρ₁ := hk0.trans hlt
  have hρ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (1 - t) * ρ₀ + t * ρ₁ := fun t ht ↦ by
    nlinarith [ht.1, ht.2]
  have hcutLog : Hyperelliptic.cutLog (Hyperelliptic.spiralSeg r k)
      (Hyperelliptic.spiralSegDeriv r k) 0 =
      -(((Real.log ρ₁ - Real.log ρ₀ : ℝ) : ℂ) + Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ)) := by
    rw [Hyperelliptic.cutLog_def]
    let F : ℝ → ℂ := fun t ↦
      -(((Real.log ((1 - t) * ρ₀ + t * ρ₁) : ℝ) : ℂ) +
        Complex.I * (((1 - t) * θ₀ + t * θ₁ : ℝ) : ℂ))
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F
          (Hyperelliptic.spiralSegDeriv r k t / (0 - Hyperelliptic.spiralSeg r k t)) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hρt : 0 < (1 - t) * ρ₀ + t * ρ₁ := hρ_pos t ht
      have hlin : ∀ a b : ℝ, HasDerivAt (fun u : ℝ ↦ (1 - u) * a + u * b) (b - a) t :=
        fun a b ↦ by
          have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const a
          have h2 := (hasDerivAt_id t).mul_const b
          simpa [sub_eq_add_neg, add_comm] using h1.fun_add h2
      have hd1 : HasDerivAt (fun u : ℝ ↦ ((Real.log ((1 - u) * ρ₀ + u * ρ₁) : ℝ) : ℂ))
          (((ρ₁ - ρ₀) / ((1 - t) * ρ₀ + t * ρ₁) : ℝ) : ℂ) t :=
        ((hlin ρ₀ ρ₁).log hρt.ne').ofReal_comp
      have hd2 : HasDerivAt (fun u : ℝ ↦ Complex.I * (((1 - u) * θ₀ + u * θ₁ : ℝ) : ℂ))
          (Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ)) t :=
        ((hlin θ₀ θ₁).ofReal_comp).const_mul Complex.I
      refine (hd1.fun_add hd2).fun_neg.congr_deriv ?_
      rw [Hyperelliptic.spiralSegDeriv_def, Hyperelliptic.spiralSeg_def, zero_sub]
      set R : ℂ := (((1 - t) * ρ₀ + t * ρ₁ : ℝ) : ℂ)
      set E : ℂ := Complex.exp (Complex.I * (((1 - t) * θ₀ + t * θ₁ : ℝ) : ℂ))
      have hR : R ≠ 0 := Complex.ofReal_ne_zero.mpr hρt.ne'
      have hE : E ≠ 0 := Complex.exp_ne_zero _
      rw [Complex.ofReal_div]
      change -((((ρ₁ - ρ₀ : ℝ) : ℂ) / R) + Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ)) =
        (((ρ₁ - ρ₀ : ℝ) : ℂ) * E + R * (Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ) * E)) / -(R * E)
      field_simp [hR, hE]
    have hint : IntervalIntegrable (fun t : ℝ ↦
        Hyperelliptic.spiralSegDeriv r k t / (0 - Hyperelliptic.spiralSeg r k t)) volume 0 1 := by
      refine ((Hyperelliptic.continuous_spiralSegDeriv r k).continuousOn.div
        (continuousOn_const.sub (Hyperelliptic.continuous_spiralSeg r k).continuousOn)
        fun t ht ↦ ?_).intervalIntegrable_of_Icc zero_le_one
      change (0 : ℂ) - Hyperelliptic.spiralSeg r k t ≠ 0
      rw [zero_sub, neg_ne_zero, ← norm_pos_iff, Hyperelliptic.norm_spiralSeg_eq r k ht]
      exact hρ_pos t ht
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero]
    push_cast; ring
  rw [Hyperelliptic.cutSqrt_def, zero_sub, hcutLog]
  have h1 : Complex.exp ((1 / 2 : ℂ) *
      -(((Real.log ρ₁ - Real.log ρ₀ : ℝ) : ℂ) + Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ))) =
      ((Real.sqrt ρ₀ / Real.sqrt ρ₁ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((θ₀ - θ₁) / 2 : ℝ) : ℂ)) := by
    rw [show (1 / 2 : ℂ) * -(((Real.log ρ₁ - Real.log ρ₀ : ℝ) : ℂ) +
          Complex.I * ((θ₁ - θ₀ : ℝ) : ℂ)) =
        (((Real.log ρ₀ - Real.log ρ₁) / 2 : ℝ) : ℂ) +
          Complex.I * (((θ₀ - θ₁) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp]
    congr 2
    rw [sub_div, Real.exp_sub,
      show Real.log ρ₀ / 2 = Real.log ρ₀ * (1 / 2) by ring,
      show Real.log ρ₁ / 2 = Real.log ρ₁ * (1 / 2) by ring,
      ← Real.rpow_def_of_pos hk0, ← Real.rpow_def_of_pos hρ₁,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  rw [h1, Hyperelliptic.eq_norm_mul_exp_spiralArg r k.succ]
  have hsq : Real.sqrt ρ₁ * Real.sqrt ρ₁ = ρ₁ := Real.mul_self_sqrt hρ₁.le
  have hs1_ne : (Real.sqrt ρ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ₁).ne'
  have hrad : (ρ₁ : ℂ) * ((Real.sqrt ρ₀ / Real.sqrt ρ₁ : ℝ) : ℂ) =
      (Real.sqrt (ρ₀ * ρ₁) : ℂ) := by
    rw [Real.sqrt_mul hk0.le]; push_cast
    have hsqC : (Real.sqrt ρ₁ : ℂ) * (Real.sqrt ρ₁ : ℂ) = (ρ₁ : ℂ) := by
      exact_mod_cast hsq
    field_simp [hs1_ne]; linear_combination (Real.sqrt ρ₀ : ℂ) * hsqC.symm
  have hang : Complex.exp (Complex.I * (θ₁ : ℂ)) *
      Complex.exp (Complex.I * (((θ₀ - θ₁) / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((θ₀ + θ₁) / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc -((ρ₁ : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ))) *
        (((Real.sqrt ρ₀ / Real.sqrt ρ₁ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((θ₀ - θ₁) / 2 : ℝ) : ℂ)))
      = -(((ρ₁ : ℂ) * ((Real.sqrt ρ₀ / Real.sqrt ρ₁ : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (θ₁ : ℂ)) *
            Complex.exp (Complex.I * (((θ₀ - θ₁) / 2 : ℝ) : ℂ)))) := by ring
    _ = -(Real.sqrt (ρ₀ * ρ₁) : ℂ) *
          Complex.exp (Complex.I * (((θ₀ + θ₁) / 2 : ℝ) : ℂ)) := by rw [hrad, hang]; ring

private lemma prod_fin_outer_split {g : ℕ} (hg : 2 ≤ g) (f : Fin (2 * g - 2) → ℂ) :
    f ⟨0, by omega⟩ * f ⟨2 * g - 3, by omega⟩ *
      (∏ j : Fin (g - 1) with j.val ≠ 0,
        (f ⟨2 * j.val - 1, by omega⟩ * f ⟨2 * j.val, by omega⟩)) =
      ∏ k : Fin (2 * g - 2), f k := by
  have hsplit : (Finset.univ : Finset (Fin (2 * g - 2))) =
      insert ⟨0, by omega⟩ (insert ⟨2 * g - 3, by omega⟩
        ((Finset.univ.filter fun k : Fin (2 * g - 2) ↦
            1 ≤ k.val ∧ k.val < 2 * g - 3 ∧ k.val % 2 = 1) ∪
         (Finset.univ.filter fun k : Fin (2 * g - 2) ↦
            1 ≤ k.val ∧ k.val < 2 * g - 3 ∧ k.val % 2 = 0))) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      Fin.ext_iff, true_and, true_iff]; omega
  have hdisj : Disjoint
      (Finset.univ.filter fun k : Fin (2 * g - 2) ↦
        1 ≤ k.val ∧ k.val < 2 * g - 3 ∧ k.val % 2 = 1)
      (Finset.univ.filter fun k : Fin (2 * g - 2) ↦
        1 ≤ k.val ∧ k.val < 2 * g - 3 ∧ k.val % 2 = 0) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2.2.2; have := (Finset.mem_filter.mp h2).2.2.2; omega
  have hnot1 : (⟨0, by omega⟩ : Fin (2 * g - 2)) ∉
      insert ⟨2 * g - 3, by omega⟩
        ((Finset.univ.filter fun k : Fin (2 * g - 2) ↦
            1 ≤ k.val ∧ k.val < 2 * g - 3 ∧ k.val % 2 = 1) ∪
         (Finset.univ.filter fun k : Fin (2 * g - 2) ↦
            1 ≤ k.val ∧ k.val < 2 * g - 3 ∧ k.val % 2 = 0)) := by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      Fin.ext_iff, true_and]; omega
  have hnot2 : (⟨2 * g - 3, by omega⟩ : Fin (2 * g - 2)) ∉
      (Finset.univ.filter fun k : Fin (2 * g - 2) ↦
        1 ≤ k.val ∧ k.val < 2 * g - 3 ∧ k.val % 2 = 1) ∪
      (Finset.univ.filter fun k : Fin (2 * g - 2) ↦
        1 ≤ k.val ∧ k.val < 2 * g - 3 ∧ k.val % 2 = 0) := by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  conv_rhs => rw [hsplit, Finset.prod_insert hnot1, Finset.prod_insert hnot2,
    Finset.prod_union hdisj]
  rw [Finset.prod_mul_distrib, mul_assoc]; congr 1; congr 1; congr 1
  · refine Finset.prod_bij (fun j _ ↦ ⟨2 * j.val - 1, by omega⟩)
      (fun j hj ↦ by
        have : j.val ≠ 0 := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun u hu v hv h ↦ Fin.ext <| by
        have hu' : u.val ≠ 0 := (Finset.mem_filter.mp hu).2
        have hv' : v.val ≠ 0 := (Finset.mem_filter.mp hv).2
        have := congrArg Fin.val h; dsimp at this; omega)
      (fun k hk ↦ by
        have ⟨_, _, _⟩ := (Finset.mem_filter.mp hk).2
        exact ⟨⟨(k.val + 1) / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
      (fun _ _ ↦ rfl)
  · refine Finset.prod_bij (fun j _ ↦ ⟨2 * j.val, by omega⟩)
      (fun j hj ↦ by
        have : j.val ≠ 0 := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun u _ v _ h ↦ Fin.ext <| by have := congrArg Fin.val h; dsimp at this; omega)
      (fun k hk ↦ by
        have ⟨_, _, _⟩ := (Finset.mem_filter.mp hk).2
        exact ⟨⟨k.val / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
      (fun _ _ ↦ rfl)

/-- Squaring identity `(cuspIOuterConst hg a)² = -2 * outerPoly a 0`. -/
theorem cuspIOuterConst_sq {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) :
    (cuspIOuterConst hg a) ^ 2 = -2 * outerPoly a 0 := by
  have hr0 := isOrderedModuli_cuspNormRoots ha
  rw [cuspIOuterConst, mul_pow, mul_pow, mul_pow, neg_sq,
    show ((Real.sqrt 2 : ℂ)) ^ 2 = 2 by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    cpow_half_sq, Hyperelliptic.raySqrt_sq, zero_sub, ← Finset.prod_pow]
  have hprod : ∏ j : Fin (g - 1) with j.val ≠ 0,
      (Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * j.val, by omega⟩)
        (Hyperelliptic.spiralSegDeriv (cuspNormRoots a) ⟨2 * j.val, by omega⟩)
        (cuspNormRoots a ⟨2 * j.val + 1, by omega⟩) 0) ^ 2 =
      ∏ j : Fin (g - 1) with j.val ≠ 0,
        (a ⟨2 * j.val - 1, by omega⟩ * a ⟨2 * j.val, by omega⟩) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjne : j.val ≠ 0 := (Finset.mem_filter.mp hj).2
    let kj : Fin (2 * (g - 1)) := ⟨2 * j.val, by omega⟩
    have hnot : (0 : ℂ) ∉ Hyperelliptic.spiralSeg (cuspNormRoots a) kj '' Icc 0 1 := by
      rintro ⟨t, ht, h0⟩
      have hnorm := congrArg norm h0
      rw [Hyperelliptic.norm_spiralSeg_eq _ _ ht, norm_zero] at hnorm
      have hpos : 0 < ‖cuspNormRoots a kj.castSucc‖ :=
        hr0.norm_pos_of_ne_zero fun h ↦
          hjne (by have := congrArg Fin.val h; simp [kj] at this; omega)
      have hlt : ‖cuspNormRoots a kj.castSucc‖ < ‖cuspNormRoots a kj.succ‖ :=
        hr0 Fin.castSucc_lt_succ
      nlinarith [ht.1, ht.2]
    have hsq := Hyperelliptic.cutSqrt_sq_of_notMem_spiralSeg hr0 kj hnot
    have h1 : cuspNormRoots a kj.castSucc = a ⟨2 * j.val - 1, by omega⟩ := by
      have hidx : kj.castSucc = ⟨(⟨2 * j.val - 1, by omega⟩ : Fin (2 * g - 2)).val + 1, by omega⟩ :=
        Fin.ext (by dsimp [kj]; omega)
      rw [hidx, cuspNormRoots_succ]
    have h2 : cuspNormRoots a kj.succ = a ⟨2 * j.val, by omega⟩ := by
      have hidx : kj.succ = ⟨(⟨2 * j.val, by omega⟩ : Fin (2 * g - 2)).val + 1, by omega⟩ := rfl
      rw [hidx, cuspNormRoots_succ]
    change (Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspNormRoots a) kj)
      (Hyperelliptic.spiralSegDeriv (cuspNormRoots a) kj) (cuspNormRoots a kj.succ) 0) ^ 2 = _
    rw [hsq, h1, h2]; ring
  have hlast : cuspNormRoots a (Fin.last (2 * (g - 1))) = a ⟨2 * g - 3, by omega⟩ := by
    have hidx : (Fin.last (2 * (g - 1)) : Fin (2 * (g - 1) + 1)) =
        ⟨(⟨2 * g - 3, by omega⟩ : Fin (2 * g - 2)).val + 1, by omega⟩ := by
      ext; simp [Fin.val_last]; omega
    rw [hidx, cuspNormRoots_succ]
  rw [hprod, hlast, outerPoly_zero]
  linear_combination (-2 : ℂ) * prod_fin_outer_split hg a

/-- Nonvanishing of `cuspIOuterConst hg a`. -/
theorem cuspIOuterConst_ne_zero {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) : cuspIOuterConst hg a ≠ 0 := fun h0 ↦ by
  have hsq := cuspIOuterConst_sq hg ha
  rw [h0, zero_pow two_ne_zero] at hsq
  exact mul_ne_zero (by norm_num) (outerPoly_zero_ne_zero ha) hsq.symm

/-- Squaring identity `(cuspILeadingConst hg a)² = (outerPoly a 0)⁻¹`. -/
theorem cuspILeadingConst_sq {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) :
    (cuspILeadingConst hg a) ^ 2 = (outerPoly a 0)⁻¹ := by
  rw [cuspILeadingConst, div_pow, mul_pow, Complex.I_sq,
    show ((Real.sqrt 2 : ℂ)) ^ 2 = 2 by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    cuspIOuterConst_sq hg ha]
  have hP0 := outerPoly_zero_ne_zero ha
  field_simp [hP0]

/-- Nonvanishing of `cuspILeadingConst hg a`. -/
theorem cuspILeadingConst_ne_zero {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) : cuspILeadingConst hg a ≠ 0 := fun h0 ↦ by
  have hsq := cuspILeadingConst_sq hg ha
  rw [h0, zero_pow two_ne_zero] at hsq
  exact inv_ne_zero (outerPoly_zero_ne_zero ha) hsq.symm

end BranchHelpers

/-! ### 3. Column `0` asymptotics of `cuspIA` and `cuspIB` (Lemmas 5.2, 5.3, 6.1, 6.2) -/

section ColumnZeroAsymptotics

theorem spiralSeg_cuspIShifted_zero {g : ℕ} (hg : 2 ≤ g)
    (a : Fin (2 * g - 2) → ℂ) (s : ℂ) (t : ℝ) :
    Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨0, by omega⟩ t = (t : ℂ) * s := by
  have hr0 : cuspIShiftedRoots a s 0 = 0 := cuspIShiftedRoots_zero a s
  have harg := Hyperelliptic.spiralArg_zero_eq_one (cuspIShiftedRoots a s) hr0 (by omega)
  have h0 : (⟨0, by omega⟩ : Fin (2 * g)).castSucc = 0 := rfl
  have h1 : (⟨0, by omega⟩ : Fin (2 * g)).succ = ⟨1, by omega⟩ := rfl
  rw [Hyperelliptic.spiralSeg_def, h0, h1, hr0, norm_zero, mul_zero, zero_add, harg]
  have hcomb : (1 - t) * Hyperelliptic.spiralArg (cuspIShiftedRoots a s) ⟨1, by omega⟩ +
      t * Hyperelliptic.spiralArg (cuspIShiftedRoots a s) ⟨1, by omega⟩ =
      Hyperelliptic.spiralArg (cuspIShiftedRoots a s) ⟨1, by omega⟩ := by ring
  rw [hcomb, Complex.ofReal_mul, mul_assoc, ← Hyperelliptic.eq_norm_mul_exp_spiralArg,
    cuspIShiftedRoots_one (by omega)]

theorem spiralSegDeriv_cuspIShifted_zero {g : ℕ} (hg : 2 ≤ g)
    (a : Fin (2 * g - 2) → ℂ) (s : ℂ) (t : ℝ) :
    Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨0, by omega⟩ t = s := by
  have hr0 : cuspIShiftedRoots a s 0 = 0 := cuspIShiftedRoots_zero a s
  have harg := Hyperelliptic.spiralArg_zero_eq_one (cuspIShiftedRoots a s) hr0 (by omega)
  have h0 : (⟨0, by omega⟩ : Fin (2 * g)).castSucc = 0 := rfl
  have h1 : (⟨0, by omega⟩ : Fin (2 * g)).succ = ⟨1, by omega⟩ := rfl
  rw [Hyperelliptic.spiralSegDeriv_def, h0, h1, hr0, norm_zero, sub_zero, harg, sub_self]
  have hcomb : (1 - t) * Hyperelliptic.spiralArg (cuspIShiftedRoots a s) ⟨1, by omega⟩ +
      t * Hyperelliptic.spiralArg (cuspIShiftedRoots a s) ⟨1, by omega⟩ =
      Hyperelliptic.spiralArg (cuspIShiftedRoots a s) ⟨1, by omega⟩ := by ring
  simp only [hcomb, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
  rw [← Hyperelliptic.eq_norm_mul_exp_spiralArg, cuspIShiftedRoots_one (by omega)]

theorem spiralSeg_cuspIShifted_one {g : ℕ} (hg : 2 ≤ g)
    (a : Fin (2 * g - 2) → ℂ) (s : ℂ) (t : ℝ) :
    Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨1, by omega⟩ t = ((1 + t : ℝ) : ℂ) * s := by
  have h1 : (⟨1, by omega⟩ : Fin (2 * g)).castSucc = ⟨1, by omega⟩ := rfl
  have h2 : (⟨1, by omega⟩ : Fin (2 * g)).succ = ⟨2, by omega⟩ := rfl
  have harg2 : Hyperelliptic.spiralArg (cuspIShiftedRoots a s) ⟨2, by omega⟩ =
      Hyperelliptic.spiralArg (cuspIShiftedRoots a s) ⟨1, by omega⟩ := by
    simp only [Hyperelliptic.spiralArg_def, OfNat.ofNat_ne_zero, Nat.one_ne_zero, false_and,
      ↓reduceIte]
    rw [cuspIShiftedRoots_one (by omega), cuspIShiftedRoots_two (by omega)]
    exact Complex.arg_real_mul s two_pos
  rw [Hyperelliptic.spiralSeg_def, h1, h2, harg2]
  have hcomb : (1 - t) * Hyperelliptic.spiralArg (cuspIShiftedRoots a s) ⟨1, by omega⟩ +
      t * Hyperelliptic.spiralArg (cuspIShiftedRoots a s) ⟨1, by omega⟩ =
      Hyperelliptic.spiralArg (cuspIShiftedRoots a s) ⟨1, by omega⟩ := by ring
  rw [hcomb, cuspIShiftedRoots_one (by omega), cuspIShiftedRoots_two (by omega),
    norm_mul, Complex.norm_ofNat]
  have hrad : (1 - t) * ‖s‖ + t * (2 * ‖s‖) = (1 + t) * ‖s‖ := by ring
  rw [hrad, Complex.ofReal_mul, mul_assoc]
  have hpol := Hyperelliptic.eq_norm_mul_exp_spiralArg (cuspIShiftedRoots a s) ⟨1, by omega⟩
  rw [cuspIShiftedRoots_one (by omega)] at hpol
  rw [← hpol]

theorem spiralSegDeriv_cuspIShifted_one {g : ℕ} (hg : 2 ≤ g)
    (a : Fin (2 * g - 2) → ℂ) (s : ℂ) (t : ℝ) :
    Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨1, by omega⟩ t = s := by
  have h1 : (⟨1, by omega⟩ : Fin (2 * g)).castSucc = ⟨1, by omega⟩ := rfl
  have h2 : (⟨1, by omega⟩ : Fin (2 * g)).succ = ⟨2, by omega⟩ := rfl
  have harg2 : Hyperelliptic.spiralArg (cuspIShiftedRoots a s) ⟨2, by omega⟩ =
      Hyperelliptic.spiralArg (cuspIShiftedRoots a s) ⟨1, by omega⟩ := by
    simp only [Hyperelliptic.spiralArg_def, OfNat.ofNat_ne_zero, Nat.one_ne_zero, false_and,
      ↓reduceIte]
    rw [cuspIShiftedRoots_one (by omega), cuspIShiftedRoots_two (by omega)]
    exact Complex.arg_real_mul s two_pos
  rw [Hyperelliptic.spiralSegDeriv_def, h1, h2, harg2, sub_self, Complex.ofReal_zero, mul_zero,
    zero_mul, mul_zero, add_zero]
  have hcomb : (1 - t) * Hyperelliptic.spiralArg (cuspIShiftedRoots a s) ⟨1, by omega⟩ +
      t * Hyperelliptic.spiralArg (cuspIShiftedRoots a s) ⟨1, by omega⟩ =
      Hyperelliptic.spiralArg (cuspIShiftedRoots a s) ⟨1, by omega⟩ := by ring
  rw [hcomb, cuspIShiftedRoots_one (by omega), cuspIShiftedRoots_two (by omega),
    norm_mul, Complex.norm_ofNat, show 2 * ‖s‖ - ‖s‖ = ‖s‖ by ring]
  have hpol := Hyperelliptic.eq_norm_mul_exp_spiralArg (cuspIShiftedRoots a s) ⟨1, by omega⟩
  rw [cuspIShiftedRoots_one (by omega)] at hpol
  exact hpol.symm

/-- Exact evaluation of the `0`-th `cutSqrt` factor on `x' = (1 + t) * s` (`t ∈ (0, 1)`):
`cutSqrt_0(s) ((1 + t) * s) = s * √(t * (1 + t))`. -/
private lemma cutSqrt0_cuspIShifted_odd {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} {s : ℂ} (hr : Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s))
    (hs : s ≠ 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨0, by omega⟩)
      (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨0, by omega⟩)
      (cuspIShiftedRoots a s ⟨1, by omega⟩) (((1 + t : ℝ) : ℂ) * s) =
      s * (Real.sqrt (t * (1 + t)) : ℂ) := by
  have hx_gt : ‖cuspIShiftedRoots a s (⟨0, by omega⟩ : Fin (2 * g)).succ‖ <
      ‖((1 + t : ℝ) : ℂ) * s‖ := by
    have h1 : (⟨0, by omega⟩ : Fin (2 * g)).succ = ⟨1, by omega⟩ := rfl
    rw [h1, cuspIShiftedRoots_one (by omega), norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [ht.1])]
    nlinarith [ht.1, norm_pos_iff.mpr hs]
  have hcut := Hyperelliptic.cutSqrt_eq_outer hr ⟨0, by omega⟩ hx_gt
  have h0 : (⟨0, by omega⟩ : Fin (2 * g)).castSucc = 0 := rfl
  have h1 : (⟨0, by omega⟩ : Fin (2 * g)).succ = ⟨1, by omega⟩ := rfl
  rw [h0, h1, cuspIShiftedRoots_zero, cuspIShiftedRoots_one (by omega), zero_div, sub_zero,
    Complex.one_cpow, mul_one] at hcut
  rw [cuspIShiftedRoots_one (by omega), hcut]
  have h1t : (0 : ℝ) < 1 + t := by linarith [ht.1]
  have hquot : 1 - s / (((1 + t : ℝ) : ℂ) * s) = ((t / (1 + t) : ℝ) : ℂ) := by
    have h1tc : (1 : ℂ) + (t : ℂ) ≠ 0 := by exact_mod_cast h1t.ne'
    push_cast; field_simp [hs, h1tc]; ring
  rw [hquot, show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (div_nonneg ht.1.le h1t.le), ← Real.sqrt_eq_rpow]
  have hsq_eq : (1 + t) * Real.sqrt (t / (1 + t)) = Real.sqrt (t * (1 + t)) := by
    rw [Real.sqrt_div ht.1.le, Real.sqrt_mul ht.1.le]
    have hs1 : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr h1t
    have hsq1 : Real.sqrt (1 + t) * Real.sqrt (1 + t) = 1 + t := Real.mul_self_sqrt h1t.le
    field_simp [hs1.ne']; linear_combination Real.sqrt t * hsq1.symm
  calc ((1 + t : ℝ) : ℂ) * s * (Real.sqrt (t / (1 + t)) : ℂ)
      = s * (((1 + t) * Real.sqrt (t / (1 + t)) : ℝ) : ℂ) := by push_cast; ring
    _ = s * (Real.sqrt (t * (1 + t)) : ℂ) := by rw [hsq_eq]

/-- Exact evaluation of `cutSqrt_0` along `t * s * exp(I * φ)` (`t ∈ (0, 1)`, `φ ∈ (0, 2π)`),
and its `+`-side boundary limit as `φ → 0⁺`: `I * s * √(t * (1 - t))`. -/
private lemma tendsto_cutSqrt0_cuspIShifted_even {g : ℕ} (hg : 2 ≤ g)
    (a : Fin (2 * g - 2) → ℂ) {s : ℂ} (hs : s ≠ 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun φ : ℝ ↦
        Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨0, by omega⟩)
          (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨0, by omega⟩)
          (cuspIShiftedRoots a s ⟨1, by omega⟩)
          ((t : ℂ) * s * Complex.exp (Complex.I * (φ : ℂ))))
      (𝓝[>] 0) (𝓝 (Complex.I * s * (Real.sqrt (t * (1 - t)) : ℂ))) := by
  have hseg : Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨0, by omega⟩ =
      fun u : ℝ ↦ (u : ℂ) * s := funext (spiralSeg_cuspIShifted_zero hg a s)
  have hseg' : Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨0, by omega⟩ =
      fun _ : ℝ ↦ s := funext (spiralSegDeriv_cuspIShifted_zero hg a s)
  have hcut_eq : ∀ φ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨0, by omega⟩)
        (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨0, by omega⟩)
        (cuspIShiftedRoots a s ⟨1, by omega⟩)
        ((t : ℂ) * s * Complex.exp (Complex.I * (φ : ℂ))) =
      s * (((t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1) *
        Complex.exp ((1 / 2 : ℂ) * (Complex.log ((t : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) -
          Complex.log ((t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1)))) := by
    intro φ hφ
    rw [Hyperelliptic.cutSqrt_def, Hyperelliptic.cutLog_def, hseg, hseg',
      cuspIShiftedRoots_one (by omega)]
    set w : ℂ := (t : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    have hw_im : 0 < w.im := by
      dsimp only [w]
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
        mul_one, add_zero, zero_add]
      exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos]))
    have hlog_int : (∫ u in (0 : ℝ)..1, s / (w * s - (u : ℂ) * s)) =
        Complex.log w - Complex.log (w - 1) := by
      have hsimpl : (∫ u in (0 : ℝ)..1, s / (w * s - (u : ℂ) * s)) =
          ∫ u in (0 : ℝ)..1, (w - (u : ℂ))⁻¹ := by
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have hwu : w - (u : ℂ) ≠ 0 := fun h ↦ by
          have := congrArg Complex.im h
          simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at this
          linarith
        rw [show w * s - (u : ℂ) * s = (w - (u : ℂ)) * s by ring]; field_simp [hs, hwu]
      rw [hsimpl]
      have hslit : ∀ u : ℝ, w - (u : ℂ) ∈ Complex.slitPlane := fun u ↦ by
        rw [Complex.mem_slitPlane_iff]; right; simp [hw_im.ne']
      have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun v : ℝ ↦ -Complex.log (w - (v : ℂ))) (w - (u : ℂ))⁻¹ u := fun u _ ↦ by
        have hsub : HasDerivAt (fun v : ℝ ↦ w - (v : ℂ)) (-1) u := by
          simpa using (hasDerivAt_const u w).fun_sub (Complex.ofRealCLM.hasDerivAt (x := u))
        exact (hsub.clog_real (hslit u)).fun_neg.congr_deriv (by ring)
      have hint : IntervalIntegrable (fun u : ℝ ↦ (w - (u : ℂ))⁻¹) volume 0 1 := by
        refine (ContinuousOn.inv₀ (continuousOn_const.sub Complex.continuous_ofReal.continuousOn)
          fun u _ ↦ Complex.slitPlane_ne_zero (hslit u)).intervalIntegrable_of_Icc zero_le_one
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_zero]; ring
    have hw_eq : (t : ℂ) * s * Complex.exp (Complex.I * (φ : ℂ)) = w * s := by dsimp [w]; ring
    rw [hw_eq, hlog_int]; ring
  have hev : (fun φ : ℝ ↦
        Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨0, by omega⟩)
          (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨0, by omega⟩)
          (cuspIShiftedRoots a s ⟨1, by omega⟩)
          ((t : ℂ) * s * Complex.exp (Complex.I * (φ : ℂ)))) =ᶠ[𝓝[>] 0]
      fun φ ↦ s * (((t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1) *
        Complex.exp ((1 / 2 : ℂ) * (Complex.log ((t : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) -
          Complex.log ((t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1)))) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)] with φ hφ
    exact hcut_eq φ hφ
  refine Tendsto.congr' hev.symm ?_
  have hw_lim : Tendsto (fun φ : ℝ ↦ (t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
      (𝓝[>] 0) (𝓝 (t : ℂ)) := by
    have hcont : Continuous fun φ : ℝ ↦ (t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlog1 : Tendsto (fun φ : ℝ ↦ Complex.log ((t : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))
      (𝓝[>] 0) (𝓝 (Real.log t : ℂ)) := by
    have hslit : (t : ℂ) ∈ Complex.slitPlane := by rw [Complex.mem_slitPlane_iff]; left; simp [ht.1]
    have h := (differentiableAt_id.clog hslit).continuousAt.tendsto.comp hw_lim
    change Tendsto (fun φ : ℝ ↦ Complex.log ((t : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.log (t : ℂ))) at h
    have hlog_t : Complex.log (t : ℂ) = (Real.log t : ℂ) := (Complex.ofReal_log ht.1.le).symm
    rwa [hlog_t] at h
  have hlog2 : Tendsto (fun φ : ℝ ↦ Complex.log ((t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1))
      (𝓝[>] 0) (𝓝 ((Real.log (1 - t) : ℂ) + (Real.pi : ℂ) * Complex.I)) := by
    have hnorm : Tendsto (fun φ : ℝ ↦ ‖(t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1‖)
        (𝓝[>] 0) (𝓝 (1 - t)) := by
      have h := (hw_lim.sub_const (1 : ℂ)).norm
      have hn : ‖(t : ℂ) - 1‖ = 1 - t := by
        rw [show (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_neg (by linarith [ht.2])]; ring
      rwa [hn] at h
    have hre : Tendsto (fun φ : ℝ ↦
        (Real.log ‖(t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1‖ : ℂ))
        (𝓝[>] 0) (𝓝 (Real.log (1 - t) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp
        ((Real.continuousAt_log (sub_pos.mpr ht.2).ne').tendsto.comp hnorm)
    have harg : Tendsto (fun φ : ℝ ↦
        Complex.arg ((t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1))
        (𝓝[>] 0) (𝓝 Real.pi) := by
      have hre0 : Tendsto (fun φ : ℝ ↦
          ((t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1).re) (𝓝[>] 0) (𝓝 (t - 1)) := by
        have h := (Complex.continuous_re.tendsto ((t : ℂ) - 1)).comp (hw_lim.sub_const (1 : ℂ))
        simpa [Function.comp_def] using h
      have him0 : Tendsto (fun φ : ℝ ↦
          (-((t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1)).im) (𝓝[>] 0) (𝓝 0) := by
        have h := (Complex.continuous_im.tendsto (-((t : ℂ) - 1))).comp
          (hw_lim.sub_const (1 : ℂ)).neg
        simpa [Function.comp_def] using h
      have hre_neg : ∀ᶠ φ : ℝ in 𝓝[>] 0,
          ((t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1).re < 0 :=
        hre0.eventually (Iio_mem_nhds (by linarith [ht.2]))
      have him_pos : ∀ᶠ φ : ℝ in 𝓝[>] 0,
          0 < ((t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1).im := by
        filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)] with φ hφ
        rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.sub_im, Complex.one_im, sub_zero, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.I_re,
          Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add]
        exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos]))
      have hlim_ratio : Tendsto (fun φ : ℝ ↦
          (-((t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1)).im /
          ‖(t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1‖) (𝓝[>] 0) (𝓝 0) := by
        have hdiv := Filter.Tendsto.div him0 hnorm (sub_pos.mpr ht.2).ne'
        rwa [zero_div] at hdiv
      have harcsin : Tendsto (fun φ : ℝ ↦
          Real.arcsin ((-((t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1)).im /
            ‖(t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1‖) + Real.pi)
          (𝓝[>] 0) (𝓝 Real.pi) := by
        simpa [Real.arcsin_zero] using
          ((Real.continuous_arcsin.tendsto 0).comp hlim_ratio).add_const Real.pi
      refine harcsin.congr' ?_
      filter_upwards [hre_neg, him_pos] with φ hrn hip
      exact (Complex.arg_of_re_neg_of_im_nonneg hrn hip.le).symm
    have hlog_eq : ∀ φ : ℝ, Complex.log ((t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1) =
        (Real.log ‖(t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1‖ : ℂ) +
          (Complex.arg ((t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1) : ℂ) * Complex.I :=
      fun φ ↦ Complex.ext (by simp [Complex.log_re]) (by simp [Complex.log_im])
    simp_rw [hlog_eq]
    exact hre.add (((Complex.continuous_ofReal.tendsto _).comp harg).mul_const Complex.I)
  have hlim := ((hw_lim.sub_const (1 : ℂ)).mul
    (((hlog1.sub hlog2).const_mul (1 / 2 : ℂ)).cexp)).const_mul s
  have hval : s * (((t : ℂ) - 1) * Complex.exp ((1 / 2 : ℂ) *
      ((Real.log t : ℂ) - ((Real.log (1 - t) : ℂ) + (Real.pi : ℂ) * Complex.I)))) =
      Complex.I * s * (Real.sqrt (t * (1 - t)) : ℂ) := by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hexp_val : Complex.exp ((1 / 2 : ℂ) *
        ((Real.log t : ℂ) - ((Real.log (1 - t) : ℂ) + (Real.pi : ℂ) * Complex.I))) =
        -Complex.I * ((Real.sqrt t / Real.sqrt (1 - t) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) * ((Real.log t : ℂ) -
            ((Real.log (1 - t) : ℂ) + (Real.pi : ℂ) * Complex.I)) =
          (((Real.log t - Real.log (1 - t)) / 2 : ℝ) : ℂ) + (-(Real.pi / 2) : ℂ) * Complex.I by
            push_cast; ring,
        Complex.exp_add, ← Complex.ofReal_exp,
        show (-(Real.pi / 2) : ℂ) * Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
      rw [sub_div, Real.exp_sub,
        show Real.log t / 2 = Real.log t * (1 / 2) by ring,
        show Real.log (1 - t) / 2 = Real.log (1 - t) * (1 / 2) by ring,
        ← Real.rpow_def_of_pos ht.1, ← Real.rpow_def_of_pos h1t,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]; ring
    rw [hexp_val]
    have hs1 : (Real.sqrt (1 - t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1t).ne'
    have hsq1 : (Real.sqrt (1 - t) : ℂ) ^ 2 = ((1 - t : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt h1t.le
    rw [Real.sqrt_mul ht.1.le, Complex.ofReal_mul, Complex.ofReal_div]
    have hsub : (t : ℂ) - 1 = -((1 - t : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, ← hsq1]; field_simp [hs1]
  rwa [hval] at hlim

/-- Perturbation bound on the outer square-root constant as `s → 0` when all `a k ∈ slitPlane`. -/
theorem exists_outerConst_bound_slit {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k : Fin (2 * g - 2), a k ∈ Complex.slitPlane) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s) ∧
      ‖cuspIOuterConstAt hg a s - cuspIOuterConst hg a‖ ≤ C * ‖s‖ := by
  have hr0 := isOrderedModuli_cuspNormRoots ha
  obtain ⟨δ_ord, hδ_ord, hord⟩ := exists_cuspIShiftedRoots_ordered ha
  have hray_eq : ∀ w : ℂ, w ≠ 0 →
      Hyperelliptic.raySqrt w w.arg 0 = Complex.I * w ^ ((1 : ℂ) / 2) := fun w hw ↦ by
    rw [raySqrt_zero_eq hw
        (by rw [mul_comm Complex.I]; exact (Complex.norm_mul_exp_arg_mul_I w).symm),
      cpow_half_eq_sqrt_norm_mul_exp hw,
      show (((w.arg + Real.pi) / 2 : ℝ) : ℂ) =
        ((w.arg / 2 : ℝ) : ℂ) + ((Real.pi / 2 : ℂ)) by push_cast; ring,
      mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi / 2 : ℂ),
      Complex.exp_pi_div_two_mul_I]; ring
  have hcut_eq : ∀ {m : ℕ} {r : Fin (2 * m + 1) → ℂ} (hr : Hyperelliptic.IsOrderedModuli r)
      (k : Fin (2 * m)) (hk0 : 0 < ‖r k.castSucc‖),
      Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg r k) (Hyperelliptic.spiralSegDeriv r k)
          (r k.succ) 0 =
        -(r k.castSucc) ^ ((1 : ℂ) / 2) * (r k.succ) ^ ((1 : ℂ) / 2) := by
    intro m r hr k hk0
    have h0_ne : r k.castSucc ≠ 0 := norm_pos_iff.mp hk0
    have h1_ne : r k.succ ≠ 0 := norm_pos_iff.mp (hk0.trans (hr Fin.castSucc_lt_succ))
    have harg0 : Hyperelliptic.spiralArg r k.castSucc = (r k.castSucc).arg := by
      rw [Hyperelliptic.spiralArg_def]
      exact ite_eq_right_iff.mpr fun h ↦ by
        have heq : k.castSucc = 0 := Fin.ext h.1
        rw [heq, h.2] at h0_ne; exact absurd rfl h0_ne
    have harg1 : Hyperelliptic.spiralArg r k.succ = (r k.succ).arg := by
      simp [Hyperelliptic.spiralArg_def]
    rw [cutSqrt_zero_eq hr k hk0, harg0, harg1, cpow_half_eq_sqrt_norm_mul_exp h0_ne,
      cpow_half_eq_sqrt_norm_mul_exp h1_ne, Real.sqrt_mul (norm_nonneg _), Complex.ofReal_mul,
      show (((r k.castSucc).arg + (r k.succ).arg) / 2 : ℝ) =
        (r k.castSucc).arg / 2 + (r k.succ).arg / 2 by ring,
      Complex.ofReal_add, mul_add, Complex.exp_add]; ring
  have hcard_ne0 : (Finset.univ.filter fun j : Fin (g - 1) ↦ j.val ≠ 0).card = g - 2 := by
    have hcompl : (Finset.univ.filter fun j : Fin (g - 1) ↦ j.val ≠ 0) =
        Finset.univ.erase ⟨0, by omega⟩ := by
      ext j; simp [Fin.ext_iff]
    rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]; omega
  have hprod_factor : ∀ (s : ℂ) (hr : Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s)),
      cuspIOuterConstAt hg a s =
      -(Real.sqrt 2 : ℂ) * Complex.I * (-1 : ℂ) ^ (g - 2) *
        ∏ k : Fin (2 * g - 2), (a k + s) ^ ((1 : ℂ) / 2) := by
    intro s hr
    rw [cuspIOuterConstAt]
    have hlast_idx : (Fin.last (2 * g) : Fin (2 * g + 1)) =
        ⟨(⟨2 * g - 3, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ := by
      ext; simp [Fin.val_last]; omega
    have hlast_ne : cuspIShiftedRoots a s (Fin.last (2 * g)) ≠ 0 := hr.ne_zero_of_ne_zero fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    have hlast_arg : Hyperelliptic.spiralArg (cuspIShiftedRoots a s) (Fin.last (2 * g)) =
        (cuspIShiftedRoots a s (Fin.last (2 * g))).arg := by
      rw [Hyperelliptic.spiralArg_def]
      exact ite_eq_right_iff.mpr fun h ↦ by simp [Fin.val_last] at h; omega
    rw [hlast_arg, hray_eq _ hlast_ne, hlast_idx, cuspIShiftedRoots_add_three]
    have hprod_cut : (∏ j : Fin (g - 1) with j.val ≠ 0,
        Hyperelliptic.cutSqrt
          (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * (j.val + 1), by omega⟩)
          (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * (j.val + 1), by omega⟩)
          (cuspIShiftedRoots a s ⟨2 * (j.val + 1) + 1, by omega⟩) 0) =
        (-1 : ℂ) ^ (g - 2) *
        ∏ j : Fin (g - 1) with j.val ≠ 0,
          ((a ⟨2 * j.val - 1, by omega⟩ + s) ^ ((1 : ℂ) / 2) *
            (a ⟨2 * j.val, by omega⟩ + s) ^ ((1 : ℂ) / 2)) := by
      rw [← hcard_ne0, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjne : j.val ≠ 0 := (Finset.mem_filter.mp hj).2
      let kj : Fin (2 * g) := ⟨2 * (j.val + 1), by omega⟩
      have hpos : 0 < ‖cuspIShiftedRoots a s kj.castSucc‖ :=
        hr.norm_pos_of_ne_zero fun h ↦ by have := congrArg Fin.val h; simp [kj] at this
      have hc := hcut_eq hr kj hpos
      have h1 : cuspIShiftedRoots a s kj.castSucc = a ⟨2 * j.val - 1, by omega⟩ + s := by
        have hidx : kj.castSucc =
            ⟨(⟨2 * j.val - 1, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ :=
          Fin.ext (by dsimp [kj]; omega)
        rw [hidx, cuspIShiftedRoots_add_three]
      have h2 : cuspIShiftedRoots a s kj.succ = a ⟨2 * j.val, by omega⟩ + s := by
        have hidx : kj.succ =
            ⟨(⟨2 * j.val, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ :=
          Fin.ext (by dsimp [kj]; omega)
        rw [hidx, cuspIShiftedRoots_add_three]
      change Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) kj)
        (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) kj)
        (cuspIShiftedRoots a s kj.succ) 0 = _
      rw [hc, h1, h2]; ring
    rw [hprod_cut]
    linear_combination -(Real.sqrt 2 : ℂ) * Complex.I * (-1 : ℂ) ^ (g - 2) *
      prod_fin_outer_split hg (fun k ↦ (a k + s) ^ ((1 : ℂ) / 2))
  have hconst_factor : cuspIOuterConst hg a =
      -(Real.sqrt 2 : ℂ) * Complex.I * (-1 : ℂ) ^ (g - 2) *
        ∏ k : Fin (2 * g - 2), (a k) ^ ((1 : ℂ) / 2) := by
    rw [cuspIOuterConst]
    have hlast_idx : (Fin.last (2 * (g - 1)) : Fin (2 * (g - 1) + 1)) =
        ⟨(⟨2 * g - 3, by omega⟩ : Fin (2 * g - 2)).val + 1, by omega⟩ := by
      ext; simp [Fin.val_last]; omega
    have hlast_ne : cuspNormRoots a (Fin.last (2 * (g - 1))) ≠ 0 :=
      hr0.ne_zero_of_ne_zero fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    have hlast_arg : Hyperelliptic.spiralArg (cuspNormRoots a) (Fin.last (2 * (g - 1))) =
        (cuspNormRoots a (Fin.last (2 * (g - 1)))).arg := by
      rw [Hyperelliptic.spiralArg_def]
      exact ite_eq_right_iff.mpr fun h ↦ by simp [Fin.val_last] at h; omega
    rw [hlast_arg, hray_eq _ hlast_ne, hlast_idx, cuspNormRoots_succ]
    have hprod_cut : (∏ j : Fin (g - 1) with j.val ≠ 0,
        Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * j.val, by omega⟩)
          (Hyperelliptic.spiralSegDeriv (cuspNormRoots a) ⟨2 * j.val, by omega⟩)
          (cuspNormRoots a ⟨2 * j.val + 1, by omega⟩) 0) =
        (-1 : ℂ) ^ (g - 2) *
        ∏ j : Fin (g - 1) with j.val ≠ 0,
          ((a ⟨2 * j.val - 1, by omega⟩) ^ ((1 : ℂ) / 2) *
            (a ⟨2 * j.val, by omega⟩) ^ ((1 : ℂ) / 2)) := by
      rw [← hcard_ne0, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjne : j.val ≠ 0 := (Finset.mem_filter.mp hj).2
      let kj : Fin (2 * (g - 1)) := ⟨2 * j.val, by omega⟩
      have hpos : 0 < ‖cuspNormRoots a kj.castSucc‖ :=
        hr0.norm_pos_of_ne_zero fun h ↦ by have := congrArg Fin.val h; simp [kj] at this; omega
      have hc := hcut_eq hr0 kj hpos
      have h1 : cuspNormRoots a kj.castSucc = a ⟨2 * j.val - 1, by omega⟩ := by
        have hidx : kj.castSucc =
            ⟨(⟨2 * j.val - 1, by omega⟩ : Fin (2 * g - 2)).val + 1, by omega⟩ :=
          Fin.ext (by dsimp [kj]; omega)
        rw [hidx, cuspNormRoots_succ]
      have h2 : cuspNormRoots a kj.succ = a ⟨2 * j.val, by omega⟩ := by
        have hidx : kj.succ =
            ⟨(⟨2 * j.val, by omega⟩ : Fin (2 * g - 2)).val + 1, by omega⟩ := rfl
        rw [hidx, cuspNormRoots_succ]
      change Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspNormRoots a) kj)
        (Hyperelliptic.spiralSegDeriv (cuspNormRoots a) kj) (cuspNormRoots a kj.succ) 0 = _
      rw [hc, h1, h2]; ring
    rw [hprod_cut]
    linear_combination -(Real.sqrt 2 : ℂ) * Complex.I * (-1 : ℂ) ^ (g - 2) *
      prod_fin_outer_split hg (fun k ↦ (a k) ^ ((1 : ℂ) / 2))
  have hdiff : DifferentiableAt ℂ
      (fun s : ℂ ↦ ∏ k : Fin (2 * g - 2), (a k + s) ^ ((1 : ℂ) / 2)) 0 :=
    DifferentiableAt.fun_finsetProd fun k _ ↦ by
      have h1 : HasDerivAt (fun s : ℂ ↦ a k + s) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℂ) (a k)).fun_add (hasDerivAt_id (0 : ℂ))
      have hsl : a k + 0 ∈ Complex.slitPlane := by simpa using hslit k
      exact (h1.cpow_const hsl).differentiableAt
  have hO := (hdiff.hasDerivAt.isBigO_sub).const_mul_left
    (-(Real.sqrt 2 : ℂ) * Complex.I * (-1 : ℂ) ^ (g - 2))
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  obtain ⟨δ_lip, hδ_lip, hball⟩ := Metric.eventually_nhds_iff.mp hC
  refine ⟨min δ_ord δ_lip, lt_min hδ_ord hδ_lip, max C 0, le_max_right _ _, fun s hs0 hsδ ↦ ?_⟩
  have hsr : Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s) :=
    hord s hs0 (hsδ.trans_le (min_le_left _ _))
  refine ⟨hsr, ?_⟩
  rw [hprod_factor s hsr, hconst_factor, ← mul_sub]
  have hmem : dist s 0 < δ_lip := by
    simpa [dist_zero_right] using hsδ.trans_le (min_le_right _ _)
  have hle := hball hmem
  simp only [add_zero, sub_zero] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg s))

/-- Helper: finite product of `(1 - w k)^(-1/2)` perturbation bound on `‖w k‖ ≤ 1/2`. -/
theorem norm_prod_cpow_neg_half_sub_one_le {ι : Type*} (S : Finset ι) {w : ι → ℂ}
    {M : ℝ} (hM : 0 ≤ M) (hw : ∀ k ∈ S, ‖w k‖ ≤ 1 / 2) (hbd : ∀ k ∈ S, ‖w k‖ ≤ M) :
    ‖(∏ k ∈ S, (1 - w k) ^ (-(1 / 2 : ℂ))) - 1‖ ≤
      (S.card : ℝ) * (2 : ℝ) ^ S.card * M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hwa : ‖w a‖ ≤ 1 / 2 := hw a (Finset.mem_insert_self a t)
    have hba : ‖w a‖ ≤ M := hbd a (Finset.mem_insert_self a t)
    have hfa : ‖(1 - w a) ^ (-(1 / 2 : ℂ)) - 1‖ ≤ 2 * ‖w a‖ := norm_cpow_neg_half_sub_one_le hwa
    have hprod_le : ‖∏ k ∈ t, (1 - w k) ^ (-(1 / 2 : ℂ))‖ ≤ (2 : ℝ) ^ t.card := by
      rw [norm_prod]
      have hle : ∀ (u : Finset ι), (∀ k ∈ u, ‖(1 - w k) ^ (-(1 / 2 : ℂ))‖ ≤ 2) →
          ∏ k ∈ u, ‖(1 - w k) ^ (-(1 / 2 : ℂ))‖ ≤ (2 : ℝ) ^ u.card := fun u ↦ by
        induction u using Finset.induction_on with
        | empty => simp
        | insert b s hb ihu =>
          intro hbu
          rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, pow_succ']
          exact mul_le_mul (hbu b (Finset.mem_insert_self b s))
            (ihu fun k hk ↦ hbu k (Finset.mem_insert_of_mem hk))
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by norm_num)
      exact hle t fun k hk ↦ by
        have hk' := norm_cpow_neg_half_sub_one_le (hw k (Finset.mem_insert_of_mem hk))
        have := norm_sub_norm_le ((1 - w k) ^ (-(1 / 2 : ℂ))) 1
        rw [norm_one] at this; linarith [hw k (Finset.mem_insert_of_mem hk)]
    have hih := ih (fun k hk ↦ hw k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ hbd k (Finset.mem_insert_of_mem hk))
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    set P := ∏ k ∈ t, (1 - w k) ^ (-(1 / 2 : ℂ))
    set A := (1 - w a) ^ (-(1 / 2 : ℂ))
    have hdecomp : A * P - 1 = (A - 1) * P + (P - 1) := by ring
    rw [hdecomp]
    have htri := norm_add_le ((A - 1) * P) (P - 1)
    rw [norm_mul] at htri
    have h1 : ‖A - 1‖ * ‖P‖ ≤ 2 * M * (2 : ℝ) ^ t.card :=
      mul_le_mul (hfa.trans (by linarith)) hprod_le (norm_nonneg _) (by positivity)
    have h2 : (t.card : ℝ) * (2 : ℝ) ^ t.card * M ≤
        (t.card : ℝ) * (2 : ℝ) ^ (t.card + 1) * M := by
      have hp : (2 : ℝ) ^ t.card ≤ (2 : ℝ) ^ (t.card + 1) := by
        rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) t.card]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) hM
    calc ‖(A - 1) * P + (P - 1)‖
        ≤ ‖A - 1‖ * ‖P‖ + ‖P - 1‖ := htri
      _ ≤ 2 * M * (2 : ℝ) ^ t.card + (t.card : ℝ) * (2 : ℝ) ^ t.card * M := by linarith
      _ ≤ ((t.card + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (t.card + 1) * M := by
            push_cast; rw [pow_succ]
            have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ t.card := by positivity
            have hcard : (0 : ℝ) ≤ (t.card : ℝ) := Nat.cast_nonneg _
            nlinarith [mul_nonneg hpow hM, mul_nonneg hcard (mul_nonneg hpow hM)]

/-- Exact outer-factor extraction for `j ≥ 1` and `raySqrt` when `‖x‖ < ‖2 * s‖`. -/
private lemma spiralSqrt_outer_factors_small {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    {s : ℂ} (hs : s ≠ 0) (hr : Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s))
    {x : ℂ} (hx : ‖x‖ < ‖2 * s‖) :
    Hyperelliptic.raySqrt (cuspIShiftedRoots a s (Fin.last (2 * g)))
        (Hyperelliptic.spiralArg (cuspIShiftedRoots a s) (Fin.last (2 * g))) x *
      (∏ j : Fin g with j.val ≠ 0,
        Hyperelliptic.cutSqrt
          (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * j.val, by omega⟩)
          (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * j.val, by omega⟩)
          (cuspIShiftedRoots a s ⟨2 * j.val + 1, by omega⟩) x) =
      s ^ ((1 : ℂ) / 2) * cuspIOuterConstAt hg a s * (1 - x / (2 * s)) ^ ((1 : ℂ) / 2) *
        ∏ k : Fin (2 * g - 2), (1 - x / (a k + s)) ^ ((1 : ℂ) / 2) := by
  have h2s_eq : cuspIShiftedRoots a s ⟨2, by omega⟩ = 2 * s := cuspIShiftedRoots_two (by omega) a s
  have h3_eq : cuspIShiftedRoots a s ⟨3, by omega⟩ = a ⟨0, by omega⟩ + s :=
    cuspIShiftedRoots_add_three a s ⟨0, by omega⟩
  have hx_lt_k : ∀ k : Fin (2 * g + 1), 2 ≤ k.val → ‖x‖ < ‖cuspIShiftedRoots a s k‖ := fun k hk ↦
    (hx.trans_eq (congrArg norm h2s_eq.symm)).trans_le
      (hr.monotone (show (⟨2, by omega⟩ : Fin (2 * g + 1)) ≤ k from hk))
  have hlast_ne : cuspIShiftedRoots a s (Fin.last (2 * g)) ≠ 0 := hr.ne_zero_of_ne_zero fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  have hray := Hyperelliptic.raySqrt_eq_inner hlast_ne
    (Hyperelliptic.eq_norm_mul_exp_spiralArg (cuspIShiftedRoots a s) _)
    (hx_lt_k (Fin.last (2 * g)) (by simp [Fin.val_last]; omega))
  have hsplit_g : (Finset.univ.filter fun j : Fin g ↦ j.val ≠ 0) =
      insert ⟨1, by omega⟩ (Finset.univ.filter fun j : Fin g ↦ 2 ≤ j.val) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot_mem : (⟨1, by omega⟩ : Fin g) ∉ Finset.univ.filter (fun j : Fin g ↦ 2 ≤ j.val) := by
    simp
  rw [hray, hsplit_g, Finset.prod_insert hnot_mem]
  have hcut1 : Hyperelliptic.cutSqrt
        (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * 1, by omega⟩)
        (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * 1, by omega⟩)
        (cuspIShiftedRoots a s ⟨2 * 1 + 1, by omega⟩) x =
      -(Real.sqrt 2 : ℂ) * s ^ ((1 : ℂ) / 2) * (a ⟨0, by omega⟩ + s) ^ ((1 : ℂ) / 2) *
        (1 - x / (2 * s)) ^ ((1 : ℂ) / 2) *
        (1 - x / (a ⟨0, by omega⟩ + s)) ^ ((1 : ℂ) / 2) := by
    let k1 : Fin (2 * g) := ⟨2, by omega⟩
    have hk1_c : k1.castSucc = ⟨2, by omega⟩ := rfl
    have hk1_s : k1.succ = ⟨3, by omega⟩ := rfl
    have hpos1 : 0 < ‖cuspIShiftedRoots a s k1.castSucc‖ := hr.norm_pos_of_ne_zero fun h ↦ by
      have := congrArg Fin.val h; simp [k1] at this
    have hinner := Hyperelliptic.cutSqrt_eq_inner hr k1 hpos1 (hx_lt_k k1.castSucc (by simp [k1]))
    have h0_eq : Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) k1)
        (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) k1)
        (cuspIShiftedRoots a s k1.succ) 0 =
        -(Real.sqrt 2 : ℂ) * s ^ ((1 : ℂ) / 2) * (a ⟨0, by omega⟩ + s) ^ ((1 : ℂ) / 2) := by
      have hc0 := cutSqrt_zero_eq hr k1 hpos1
      have harg2 : Hyperelliptic.spiralArg (cuspIShiftedRoots a s) k1.castSucc = s.arg := by
        simp only [Hyperelliptic.spiralArg_def, hk1_c, OfNat.ofNat_ne_zero, false_and, ↓reduceIte]
        rw [h2s_eq]; exact Complex.arg_real_mul s two_pos
      have harg3 : Hyperelliptic.spiralArg (cuspIShiftedRoots a s) k1.succ =
          (a ⟨0, by omega⟩ + s).arg := by
        simp only [Hyperelliptic.spiralArg_def, hk1_s, OfNat.ofNat_ne_zero, false_and, ↓reduceIte]
        exact congrArg Complex.arg h3_eq
      have h3_ne : a ⟨0, by omega⟩ + s ≠ 0 := by
        rw [← h3_eq]
        exact hr.ne_zero_of_ne_zero fun h ↦ by have := congrArg Fin.val h; simp at this
      rw [hc0, harg2, harg3, hk1_c, hk1_s, h2s_eq, h3_eq, norm_mul, Complex.norm_ofNat,
        cpow_half_eq_sqrt_norm_mul_exp hs, cpow_half_eq_sqrt_norm_mul_exp h3_ne,
        mul_assoc (2 : ℝ), Real.sqrt_mul two_pos.le, Real.sqrt_mul (norm_nonneg s),
        Complex.ofReal_mul, Complex.ofReal_mul,
        show (s.arg + (a ⟨0, by omega⟩ + s).arg) / 2 =
          s.arg / 2 + (a ⟨0, by omega⟩ + s).arg / 2 by ring,
        Complex.ofReal_add, mul_add, Complex.exp_add]; ring
    change Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) k1)
      (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) k1)
      (cuspIShiftedRoots a s k1.succ) x = _
    rw [hinner, h0_eq, hk1_c, hk1_s, h2s_eq, h3_eq]
  have hcut_tail : (∏ j : Fin g with 2 ≤ j.val,
      Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * j.val, by omega⟩)
        (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * j.val, by omega⟩)
        (cuspIShiftedRoots a s ⟨2 * j.val + 1, by omega⟩) x) =
      (∏ j : Fin (g - 1) with j.val ≠ 0,
        Hyperelliptic.cutSqrt
          (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * (j.val + 1), by omega⟩)
          (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * (j.val + 1), by omega⟩)
          (cuspIShiftedRoots a s ⟨2 * (j.val + 1) + 1, by omega⟩) 0) *
      (∏ j : Fin (g - 1) with j.val ≠ 0,
        ((1 - x / (a ⟨2 * j.val - 1, by omega⟩ + s)) ^ ((1 : ℂ) / 2) *
          (1 - x / (a ⟨2 * j.val, by omega⟩ + s)) ^ ((1 : ℂ) / 2))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_bij (fun j hj ↦ ⟨j.val - 1, by
        have := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun j hj ↦ by
        have := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun u hu v hv h ↦ Fin.ext <| by
        have := (Finset.mem_filter.mp hu).2; have := (Finset.mem_filter.mp hv).2
        have hv0 := congrArg Fin.val h; dsimp at hv0; omega)
      (fun j hj ↦ ⟨⟨j.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hj).2; change 2 ≤ j.val + 1; omega⟩,
        Fin.ext (by change j.val + 1 - 1 = j.val; omega)⟩)
      (fun j hj ↦ by
        have hj2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
        let kj : Fin (2 * g) := ⟨2 * j.val, by omega⟩
        have hposj : 0 < ‖cuspIShiftedRoots a s kj.castSucc‖ := hr.norm_pos_of_ne_zero fun h ↦ by
          have := congrArg Fin.val h; simp [kj] at this; omega
        have hinner := Hyperelliptic.cutSqrt_eq_inner hr kj hposj
          (hx_lt_k kj.castSucc (by simp [kj]; omega))
        have h1 : cuspIShiftedRoots a s kj.castSucc = a ⟨2 * (j.val - 1) - 1, by omega⟩ + s := by
          have hidx : kj.castSucc =
              ⟨(⟨2 * (j.val - 1) - 1, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ :=
            Fin.ext (by dsimp [kj]; omega)
          rw [hidx, cuspIShiftedRoots_add_three]
        have h2 : cuspIShiftedRoots a s kj.succ = a ⟨2 * (j.val - 1), by omega⟩ + s := by
          have hidx : kj.succ =
              ⟨(⟨2 * (j.val - 1), by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ :=
            Fin.ext (by dsimp [kj]; omega)
          rw [hidx, cuspIShiftedRoots_add_three]
        have hk_eq : (⟨2 * (j.val - 1 + 1), by omega⟩ : Fin (2 * g)) = kj :=
          Fin.ext (by dsimp [kj]; omega)
        have hks_eq : (⟨2 * (j.val - 1 + 1) + 1, by omega⟩ : Fin (2 * g + 1)) = kj.succ :=
          Fin.ext (by dsimp [kj]; omega)
        change Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) kj)
          (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) kj)
          (cuspIShiftedRoots a s kj.succ) x =
          Hyperelliptic.cutSqrt
              (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * (j.val - 1 + 1), by omega⟩)
              (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * (j.val - 1 + 1), by omega⟩)
              (cuspIShiftedRoots a s ⟨2 * (j.val - 1 + 1) + 1, by omega⟩) 0 *
            ((1 - x / (a ⟨2 * (j.val - 1) - 1, by omega⟩ + s)) ^ ((1 : ℂ) / 2) *
              (1 - x / (a ⟨2 * (j.val - 1), by omega⟩ + s)) ^ ((1 : ℂ) / 2))
        rw [hinner, hk_eq, hks_eq, mul_assoc]
        congr 1
        rw [h1, h2])
  have hlast_eq : cuspIShiftedRoots a s (Fin.last (2 * g)) = a ⟨2 * g - 3, by omega⟩ + s := by
    have hidx : (Fin.last (2 * g) : Fin (2 * g + 1)) =
        ⟨(⟨2 * g - 3, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ := by
      ext; simp [Fin.val_last]; omega
    rw [hidx, cuspIShiftedRoots_add_three]
  rw [hcut1, hcut_tail]
  have hfac_last : (1 - x / cuspIShiftedRoots a s (Fin.last (2 * g))) ^ ((1 : ℂ) / 2) =
      (1 - x / (a ⟨2 * g - 3, by omega⟩ + s)) ^ ((1 : ℂ) / 2) := by rw [hlast_eq]
  rw [hfac_last, cuspIOuterConstAt]
  have hprod_all := prod_fin_outer_split hg (fun k ↦ (1 - x / (a k + s)) ^ ((1 : ℂ) / 2))
  linear_combination
    (s ^ ((1 : ℂ) / 2) *
      (Hyperelliptic.raySqrt (cuspIShiftedRoots a s (Fin.last (2 * g)))
          (Hyperelliptic.spiralArg (cuspIShiftedRoots a s) (Fin.last (2 * g))) 0 *
        (∏ j : Fin (g - 1) with j.val ≠ 0,
          Hyperelliptic.cutSqrt
            (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * (j.val + 1), by omega⟩)
            (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * (j.val + 1), by omega⟩)
            (cuspIShiftedRoots a s ⟨2 * (j.val + 1) + 1, by omega⟩) 0) *
        (-(Real.sqrt 2 : ℂ) * (a ⟨0, by omega⟩ + s) ^ ((1 : ℂ) / 2))) *
      (1 - x / (2 * s)) ^ ((1 : ℂ) / 2)) * hprod_all

/-- Exact evaluation of `spiralSqrtPlus 1 (cuspIShiftedRoots a s) (t * ‖s‖)` on `t ∈ (0, 1)`. -/
theorem spiralSqrtPlus_cuspIShifted_even {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    {s : ℂ} (hs : s ≠ 0) (hr : Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Hyperelliptic.spiralSqrtPlus 1 (cuspIShiftedRoots a s) (t * ‖s‖) =
      Complex.I * s * s ^ ((1 : ℂ) / 2) * (cuspIOuterConstAt hg a s / (Real.sqrt 2 : ℂ)) *
        (Real.sqrt (t * (1 - t) * (2 - t)) : ℂ) *
        ∏ k : Fin (2 * g - 2), (1 - (t : ℂ) * s / (a k + s)) ^ ((1 : ℂ) / 2) := by
  have hρ_pos : 0 < t * ‖s‖ := mul_pos ht.1 (norm_pos_iff.mpr hs)
  have hρ_lt_s : t * ‖s‖ < ‖s‖ := by nlinarith [ht.2, norm_pos_iff.mpr hs]
  have havoid : ∀ k : Fin (2 * g + 1), ‖cuspIShiftedRoots a s k‖ ≠ t * ‖s‖ := fun k hk ↦ by
    rcases eq_or_ne k.val 0 with hk0 | hk0
    · have : k = 0 := Fin.ext hk0
      rw [this, cuspIShiftedRoots_zero, norm_zero] at hk; linarith
    · have hge : ‖cuspIShiftedRoots a s ⟨1, by omega⟩‖ ≤ ‖cuspIShiftedRoots a s k‖ :=
        hr.monotone (show (⟨1, by omega⟩ : Fin (2 * g + 1)) ≤ k from by
          change 1 ≤ k.val; omega)
      rw [cuspIShiftedRoots_one (by omega)] at hge; linarith
  have hlim1 := Hyperelliptic.tendsto_spiralSqrt_spiralSqrtPlus one_ne_zero hr hρ_pos havoid
  have hpolar_eq : ∀ φ : ℝ,
      Hyperelliptic.spiralPolar (cuspIShiftedRoots a s) (t * ‖s‖) φ =
        (t : ℂ) * s * Complex.exp (Complex.I * (φ : ℂ)) := fun φ ↦ by
    have hseg0 : Hyperelliptic.spiralPolar (cuspIShiftedRoots a s) (t * ‖s‖) 0 = (t : ℂ) * s := by
      have h := Hyperelliptic.spiralPolar_seg_eq hr (⟨0, by omega⟩ : Fin (2 * g))
        (Ioo_subset_Icc_self ht)
      rw [show (⟨0, by omega⟩ : Fin (2 * g)).castSucc = 0 from rfl,
        show (⟨0, by omega⟩ : Fin (2 * g)).succ = ⟨1, by omega⟩ from rfl,
        cuspIShiftedRoots_zero, cuspIShiftedRoots_one (by omega), norm_zero, mul_zero,
        zero_add, spiralSeg_cuspIShifted_zero hg a s t] at h
      exact h
    rw [Hyperelliptic.spiralPolar_def, Complex.ofReal_add, mul_add, Complex.exp_add, ← mul_assoc]
    have h0 := Hyperelliptic.spiralPolar_def (cuspIShiftedRoots a s) (t * ‖s‖) 0
    rw [add_zero] at h0
    rw [← h0, hseg0]
  have hsplit_eq : ∀ φ : ℝ,
      Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s)
          (Hyperelliptic.spiralPolar (cuspIShiftedRoots a s) (t * ‖s‖) φ) =
        Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨0, by omega⟩)
            (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨0, by omega⟩)
            (cuspIShiftedRoots a s ⟨1, by omega⟩)
            ((t : ℂ) * s * Complex.exp (Complex.I * (φ : ℂ))) *
          (s ^ ((1 : ℂ) / 2) * cuspIOuterConstAt hg a s *
            (1 - ((t : ℂ) * s * Complex.exp (Complex.I * (φ : ℂ))) / (2 * s)) ^ ((1 : ℂ) / 2) *
            ∏ k : Fin (2 * g - 2),
              (1 - ((t : ℂ) * s * Complex.exp (Complex.I * (φ : ℂ))) / (a k + s)) ^
                ((1 : ℂ) / 2)) :=
    fun φ ↦ by
      rw [Hyperelliptic.spiralSqrt_def, Complex.one_cpow, one_mul, hpolar_eq φ]
      have hfin0 : (Finset.univ : Finset (Fin g)) =
          insert ⟨0, by omega⟩ (Finset.univ.filter fun j : Fin g ↦ j.val ≠ 0) := by
        ext j; simp [Fin.ext_iff]; omega
      rw [hfin0, Finset.prod_insert (by simp)]
      have hx_lt : ‖(t : ℂ) * s * Complex.exp (Complex.I * (φ : ℂ))‖ < ‖2 * s‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_ofNat]
        nlinarith [ht.2, norm_pos_iff.mpr hs]
      have hout := spiralSqrt_outer_factors_small hg hs hr hx_lt
      calc Hyperelliptic.raySqrt (cuspIShiftedRoots a s (Fin.last (2 * g)))
              (Hyperelliptic.spiralArg (cuspIShiftedRoots a s) (Fin.last (2 * g)))
              ((t : ℂ) * s * Complex.exp (Complex.I * (φ : ℂ))) *
            (Hyperelliptic.cutSqrt
                (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * 0, by omega⟩)
                (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * 0, by omega⟩)
                (cuspIShiftedRoots a s ⟨2 * 0 + 1, by omega⟩)
                ((t : ℂ) * s * Complex.exp (Complex.I * (φ : ℂ))) *
              ∏ j : Fin g with j.val ≠ 0,
                Hyperelliptic.cutSqrt
                  (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * j.val, by omega⟩)
                  (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * j.val, by omega⟩)
                  (cuspIShiftedRoots a s ⟨2 * j.val + 1, by omega⟩)
                  ((t : ℂ) * s * Complex.exp (Complex.I * (φ : ℂ))))
          = Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨0, by omega⟩)
                (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨0, by omega⟩)
                (cuspIShiftedRoots a s ⟨1, by omega⟩)
                ((t : ℂ) * s * Complex.exp (Complex.I * (φ : ℂ))) *
              (Hyperelliptic.raySqrt (cuspIShiftedRoots a s (Fin.last (2 * g)))
                  (Hyperelliptic.spiralArg (cuspIShiftedRoots a s) (Fin.last (2 * g)))
                  ((t : ℂ) * s * Complex.exp (Complex.I * (φ : ℂ))) *
                ∏ j : Fin g with j.val ≠ 0,
                  Hyperelliptic.cutSqrt
                    (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * j.val, by omega⟩)
                    (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * j.val, by omega⟩)
                    (cuspIShiftedRoots a s ⟨2 * j.val + 1, by omega⟩)
                    ((t : ℂ) * s * Complex.exp (Complex.I * (φ : ℂ)))) := by ring
        _ = _ := by rw [hout]
  have hlim_x : Tendsto (fun φ : ℝ ↦ (t : ℂ) * s * Complex.exp (Complex.I * (φ : ℂ)))
      (𝓝[>] 0) (𝓝 ((t : ℂ) * s)) := by
    have hc : Continuous fun φ : ℝ ↦ (t : ℂ) * s * Complex.exp (Complex.I * (φ : ℂ)) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim_fac2 : Tendsto (fun φ : ℝ ↦
        (1 - ((t : ℂ) * s * Complex.exp (Complex.I * (φ : ℂ))) / (2 * s)) ^ ((1 : ℂ) / 2))
      (𝓝[>] 0) (𝓝 ((1 - (t : ℂ) * s / (2 * s)) ^ ((1 : ℂ) / 2))) := by
    have hnorm : ‖(t : ℂ) * s / (2 * s)‖ < 1 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1,
        Complex.norm_ofNat]
      have hspos : 0 < ‖s‖ := norm_pos_iff.mpr hs
      rw [div_lt_one (by positivity)]; linarith [ht.2]
    have hsl : 1 - (t : ℂ) * s / (2 * s) ∈ Complex.slitPlane :=
      one_sub_mem_slitPlane_of_norm_lt_one hnorm
    exact ((hasDerivAt_id _).cpow_const hsl).differentiableAt.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub (hlim_x.div_const (2 * s)))
  have hlim_prod : Tendsto (fun φ : ℝ ↦ ∏ k : Fin (2 * g - 2),
        (1 - ((t : ℂ) * s * Complex.exp (Complex.I * (φ : ℂ))) / (a k + s)) ^ ((1 : ℂ) / 2))
      (𝓝[>] 0) (𝓝 (∏ k : Fin (2 * g - 2), (1 - (t : ℂ) * s / (a k + s)) ^ ((1 : ℂ) / 2))) := by
    refine tendsto_finsetProd _ fun k _ ↦ ?_
    have hk_gt : ‖(t : ℂ) * s‖ < ‖a k + s‖ := by
      have h1 : ‖cuspIShiftedRoots a s ⟨1, by omega⟩‖ <
          ‖cuspIShiftedRoots a s ⟨k.val + 3, by omega⟩‖ :=
        hr (show (⟨1, by omega⟩ : Fin (2 * g + 1)) < ⟨k.val + 3, by omega⟩ from by
          change 1 < k.val + 3; omega)
      rw [cuspIShiftedRoots_one (by omega), cuspIShiftedRoots_add_three] at h1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; linarith
    have hnorm : ‖(t : ℂ) * s / (a k + s)‖ < 1 := by
      rw [norm_div, div_lt_one ((norm_nonneg _).trans_lt hk_gt)]; exact hk_gt
    have hsl : 1 - (t : ℂ) * s / (a k + s) ∈ Complex.slitPlane :=
      one_sub_mem_slitPlane_of_norm_lt_one hnorm
    exact ((hasDerivAt_id _).cpow_const hsl).differentiableAt.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub (hlim_x.div_const (a k + s)))
  have hlim2 := (tendsto_cutSqrt0_cuspIShifted_even hg a hs ht).mul
    ((hlim_fac2.const_mul (s ^ ((1 : ℂ) / 2) * cuspIOuterConstAt hg a s)).mul hlim_prod)
  simp_rw [← hsplit_eq] at hlim2
  have heq := tendsto_nhds_unique hlim1 hlim2
  rw [heq]
  have h2t : (0 : ℝ) < 2 - t := by linarith [ht.2]
  have h1sub : (1 - (t : ℂ) * s / (2 * s)) ^ ((1 : ℂ) / 2) =
      (Real.sqrt (2 - t) : ℂ) / (Real.sqrt 2 : ℂ) := by
    have hq : 1 - (t : ℂ) * s / (2 * s) = (((2 - t) / 2 : ℝ) : ℂ) := by
      push_cast; field_simp [hs]
    rw [hq, show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (div_nonneg h2t.le two_pos.le), ← Real.sqrt_eq_rpow,
      Real.sqrt_div h2t.le, Complex.ofReal_div]
  rw [h1sub, Real.sqrt_mul (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)), Complex.ofReal_mul]
  ring

/-- Exact evaluation of `spiralSqrt 1 (cuspIShiftedRoots a s) ((1 + t) * s)` on `t ∈ (0, 1)`. -/
theorem spiralSqrt_cuspIShifted_odd {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    {s : ℂ} (hs : s ≠ 0) (hr : Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s) (((1 + t : ℝ) : ℂ) * s) =
      s * s ^ ((1 : ℂ) / 2) * (cuspIOuterConstAt hg a s / (Real.sqrt 2 : ℂ)) *
        (Real.sqrt (t * (1 + t) * (1 - t)) : ℂ) *
        ∏ k : Fin (2 * g - 2), (1 - ((1 + t : ℝ) : ℂ) * s / (a k + s)) ^ ((1 : ℂ) / 2) := by
  rw [Hyperelliptic.spiralSqrt_def, Complex.one_cpow, one_mul]
  have hfin0 : (Finset.univ : Finset (Fin g)) =
      insert ⟨0, by omega⟩ (Finset.univ.filter fun j : Fin g ↦ j.val ≠ 0) := by
    ext j; simp [Fin.ext_iff]; omega
  rw [hfin0, Finset.prod_insert (by simp)]
  have hx_lt : ‖((1 + t : ℝ) : ℂ) * s‖ < ‖2 * s‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1]),
      norm_mul, Complex.norm_ofNat]
    nlinarith [ht.2, norm_pos_iff.mpr hs]
  have hout := spiralSqrt_outer_factors_small hg hs hr hx_lt
  have hcut0 := cutSqrt0_cuspIShifted_odd hg hr hs ht
  have h1t : (0 : ℝ) < 1 - t := sub_pos.mpr ht.2
  have h1sub : (1 - ((1 + t : ℝ) : ℂ) * s / (2 * s)) ^ ((1 : ℂ) / 2) =
      (Real.sqrt (1 - t) : ℂ) / (Real.sqrt 2 : ℂ) := by
    have hq : 1 - ((1 + t : ℝ) : ℂ) * s / (2 * s) = (((1 - t) / 2 : ℝ) : ℂ) := by
      push_cast; field_simp [hs]; ring
    rw [hq, show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (div_nonneg h1t.le two_pos.le), ← Real.sqrt_eq_rpow,
      Real.sqrt_div h1t.le, Complex.ofReal_div]
  have hrearr : Hyperelliptic.raySqrt (cuspIShiftedRoots a s (Fin.last (2 * g)))
        (Hyperelliptic.spiralArg (cuspIShiftedRoots a s) (Fin.last (2 * g)))
        (((1 + t : ℝ) : ℂ) * s) *
      (Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * 0, by omega⟩)
          (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * 0, by omega⟩)
          (cuspIShiftedRoots a s ⟨2 * 0 + 1, by omega⟩) (((1 + t : ℝ) : ℂ) * s) *
        ∏ j : Fin g with j.val ≠ 0,
          Hyperelliptic.cutSqrt
            (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * j.val, by omega⟩)
            (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * j.val, by omega⟩)
            (cuspIShiftedRoots a s ⟨2 * j.val + 1, by omega⟩) (((1 + t : ℝ) : ℂ) * s)) =
      Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨0, by omega⟩)
          (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨0, by omega⟩)
          (cuspIShiftedRoots a s ⟨1, by omega⟩) (((1 + t : ℝ) : ℂ) * s) *
        (Hyperelliptic.raySqrt (cuspIShiftedRoots a s (Fin.last (2 * g)))
            (Hyperelliptic.spiralArg (cuspIShiftedRoots a s) (Fin.last (2 * g)))
            (((1 + t : ℝ) : ℂ) * s) *
          ∏ j : Fin g with j.val ≠ 0,
            Hyperelliptic.cutSqrt
              (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * j.val, by omega⟩)
              (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * j.val, by omega⟩)
              (cuspIShiftedRoots a s ⟨2 * j.val + 1, by omega⟩) (((1 + t : ℝ) : ℂ) * s)) := by ring
  rw [hrearr, hcut0, hout, h1sub,
    Real.sqrt_mul (mul_nonneg ht.1.le (by linarith [ht.1] : (0 : ℝ) ≤ 1 + t)),
    Complex.ofReal_mul]; ring

end ColumnZeroAsymptotics

end Papers.arxiv_2005_11826

end
