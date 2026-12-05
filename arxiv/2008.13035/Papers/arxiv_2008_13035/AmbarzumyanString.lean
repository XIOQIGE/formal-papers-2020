/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuri Ashrafyan, Dominik L. Michels, "On Ambarzumyan-type Inverse Problems of Vibrating String
Equations", arXiv:2008.13035v1 (2020-08-29), https://arxiv.org/abs/2008.13035. Original paper
copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.SeparatedPicone
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2008_13035.Operators

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 2 Vibrating String Ambarzumyan-Type Theorems for `arXiv:2008.13035v1`

Formalizes Section 2 of *On Ambarzumyan-type Inverse Problems of Vibrating String Equations*
(`arXiv:2008.13035v1`):

1. **Green–Lagrange orthogonality and Theorem 2.1**: ground-mode orthogonality
   `string_ground_green_lagrange` and extremal density-ratio uniqueness (`theorem_2_1`,
   `theorem_2_1_ae`) off the zero curve `offZeroCurveCond α β`, covering both `λ̃₀ > 0` and
   `λ̃₀ < 0`.
2. **Theorem 2.2 (repaired weighted form, constant-reference case, and smooth counterexample)**:
   weighted $L^2_p$ Rayleigh quotient uniqueness (`theorem_2_2_weighted`,
   `theorem_2_2_weighted_continuousOn`), validity of the unweighted quotient when `pt ≡ c₀` is
   constant with `λ̃₀ > 0` (`theorem_2_2_const_ref`, `theorem_2_2_const_ref_stringEigenfun`), and
   an explicit `C^∞` counterexample to the literal unweighted statement at
   `(α, β) = (3π/4, π/4)` (`counterexample_theorem_2_2_unweighted`).
3. **Remark 1, Example 1, Theorem 2.3, and Remark 2**: non-uniqueness on `zeroCurveCond α β`
   (`remark_1_nonuniqueness`), Dirichlet corollaries at `p̃ ≡ 1` (`example_1_corollary_1`,
   `example_1_corollary_2`), and `n`-th eigenvalue uniqueness under combined Rayleigh and
   extremal hypotheses (`theorem_2_3`, `theorem_2_3_ae`, `remark_2_min`, `remark_2_min_ae`).

## Main declarations

* `Papers.arxiv_2008_13035.string_ground_green_lagrange`,
  `Papers.arxiv_2008_13035.theorem_2_1`,
  `Papers.arxiv_2008_13035.theorem_2_1_ae`.
* `Papers.arxiv_2008_13035.theorem_2_2_weighted`,
  `Papers.arxiv_2008_13035.theorem_2_2_weighted_continuousOn`,
  `Papers.arxiv_2008_13035.theorem_2_2_const_ref`,
  `Papers.arxiv_2008_13035.theorem_2_2_const_ref_stringEigenfun`,
  `Papers.arxiv_2008_13035.counterexample_theorem_2_2_unweighted`.
* `Papers.arxiv_2008_13035.remark_1_nonuniqueness`,
  `Papers.arxiv_2008_13035.example_1_corollary_1`,
  `Papers.arxiv_2008_13035.example_1_corollary_2`,
  `Papers.arxiv_2008_13035.theorem_2_3`,
  `Papers.arxiv_2008_13035.theorem_2_3_ae`,
  `Papers.arxiv_2008_13035.remark_2_min`.

## Source correspondence

* `On_Ambarzumyan_type_inverse.tex` (Section 2, Theorems 2.1–2.3, Remarks 1–2, Example 1
  Corollaries 1–2, lines 127–268). See `README.md` (`## Formalization Notes`) for details on
  Theorem 2.2.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2008_13035

section Helpers

private lemma zeroPot_integrableOn_str (a b : ℝ) : IntegrableOn (0 : ℝ → ℝ) (Icc a b) :=
  integrableOn_zero

private lemma integrableOn_mul_continuousOn_Icc_str {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun x ↦ k x * u x) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left M 0)) (norm_nonneg _)

private lemma inv_integrableOn_of_ae_lb {p : ℝ → ℝ} {c_p : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t) :
    IntegrableOn (fun x ↦ (p x)⁻¹) (Icc 0 1) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ (p x)⁻¹) (volume.restrict (Icc 0 1)) :=
    hp.aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable
  refine (integrableOn_const (C := c_p⁻¹) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [hp_lb] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hc_p.trans_le hx))]
  exact inv_anti₀ hc_p hx

private lemma div_integrableOn_of_ae_lb {p pt : ℝ → ℝ} {c_p : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hpt : IntegrableOn pt (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t) :
    IntegrableOn (fun x ↦ pt x / p x) (Icc 0 1) := by
  have hinv := inv_integrableOn_of_ae_lb hp hc_p hp_lb
  have hmeas : AEStronglyMeasurable (fun x ↦ pt x / p x) (volume.restrict (Icc 0 1)) := by
    simpa only [div_eq_mul_inv, Pi.mul_def] using
      hpt.aestronglyMeasurable.mul hinv.aestronglyMeasurable
  refine (hpt.norm.mul_const c_p⁻¹).mono' hmeas ?_
  filter_upwards [hp_lb] with x hx
  have hpx_pos : 0 < p x := hc_p.trans_le hx
  rw [div_eq_mul_inv, norm_mul, norm_inv, Real.norm_eq_abs (p x), abs_of_pos hpx_pos]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hc_p hx) (norm_nonneg _)

private lemma stringEigenvalue_ne_zero_mem_bc {p : ℝ → ℝ} {α β : ℝ} {n : ℕ}
    (hne : stringEigenvalue p α β n ≠ 0) :
    α ∈ Ioc 0 Real.pi ∧ β ∈ Ico 0 Real.pi := by
  rw [stringEigenvalue_def, ODE.slSeparatedEigenvalue_def] at hne
  split_ifs at hne with h
  · exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  · exact absurd rfl hne

private lemma setIntegral_pos_of_continuousOn_nonneg_of_pos {g : ℝ → ℝ} {x₀ : ℝ}
    (hg_cont : ContinuousOn g (Icc 0 1)) (hg_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hg_pos : 0 < g x₀) :
    0 < ∫ x in Icc (0 : ℝ) 1, g x := by
  have hnn : 0 ≤ ∫ x in Icc (0 : ℝ) 1, g x :=
    setIntegral_nonneg measurableSet_Icc fun x hx ↦ hg_nn x hx
  rcases hnn.eq_or_lt with h0 | hpos
  · have hnn_ae : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] g :=
      (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hg_nn)
    have hae0 : g =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn_ae hg_cont.integrableOn_Icc).mp h0.symm
    have heq := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae0 hg_cont continuousOn_const
    linarith [heq hx₀, show (0 : ℝ → ℝ) x₀ = 0 from rfl]
  · exact hpos

private lemma setIntegral_stringEigenfun_sq_pos {p : ℝ → ℝ} {α β c_p : ℝ} {n : ℕ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t) :
    0 < ∫ x in Icc (0 : ℝ) 1, stringEigenfun p α β n x ^ 2 := by
  have hcont : ContinuousOn (fun x ↦ stringEigenfun p α β n x ^ 2) (Icc 0 1) :=
    (isWeightedSLSolOn_stringEigenfun hp).continuousOn_left.pow 2
  have hnn : 0 ≤ ∫ x in Icc (0 : ℝ) 1, stringEigenfun p α β n x ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  rcases hnn.eq_or_lt with h0 | hpos
  · have hnn_ae : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun x ↦ stringEigenfun p α β n x ^ 2 :=
      Eventually.of_forall fun _ ↦ sq_nonneg _
    have hae0 : (fun x ↦ stringEigenfun p α β n x ^ 2) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn_ae hcont.integrableOn_Icc).mp h0.symm
    have hp_ae0 : (fun x ↦ p x * stringEigenfun p α β n x ^ 2)
        =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ 0 := by
      filter_upwards [hae0] with x hx
      simp [hx]
    have hnorm := setIntegral_weight_mul_stringEigenfun_sq (α := α) (β := β) (n := n)
      hp hc_p hp_lb
    rw [integral_congr_ae hp_ae0, integral_zero] at hnorm
    exact absurd hnorm zero_ne_one
  · exact hpos

end Helpers

/-! ### 1. Green–Lagrange Orthogonality and Theorem 2.1 -/

section GreenLagrangeAndTheorem21

/-- **Green–Lagrange orthogonality** for ground eigenfunctions `stringEigenfun p α β 0` and
`stringEigenfun pt α β 0` of `S(p, α, β)` and `S(pt, α, β)` on `[0, 1]`:
`∫ x in Icc 0 1, (λ₀(p) * p x - λ₀(pt) * pt x) * (φ₀ x * φ̃₀ x) = 0`. -/
theorem string_ground_green_lagrange {p pt : ℝ → ℝ} {α β c_p c_pt : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hpt : IntegrableOn pt (Icc 0 1))
    (hc_p : 0 < c_p) (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t)
    (hc_pt : 0 < c_pt) (hpt_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_pt ≤ pt t)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi) :
    ∫ x in Icc (0 : ℝ) 1,
      (stringEigenvalue p α β 0 * p x - stringEigenvalue pt α β 0 * pt x) *
        (stringEigenfun p α β 0 x * stringEigenfun pt α β 0 x) = 0 := by
  have hsol_p := isWeightedSLSolOn_stringEigenfun (p := p) (α := α) (β := β) (n := 0) hp
  have hsol_pt := isWeightedSLSolOn_stringEigenfun (p := pt) (α := α) (β := β) (n := 0) hpt
  have hbc_p := hasSeparatedBC_stringEigenfun (n := 0) hp hc_p hp_lb hα hβ
  have hbc_pt := hasSeparatedBC_stringEigenfun (n := 0) hpt hc_pt hpt_lb hα hβ
  have hgl := ODE.green_lagrange_wronskian_weighted hsol_p hsol_pt
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  rw [ODE.hasSeparatedBC_wronskian_sub_eq_zero hbc_p hbc_pt,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hgl
  have hpt_eq : (fun x ↦
      (stringEigenvalue p α β 0 * p x - stringEigenvalue pt α β 0 * pt x) *
        (stringEigenfun p α β 0 x * stringEigenfun pt α β 0 x)) =
      fun x ↦ ((0 - stringEigenvalue pt α β 0 * pt x) -
        (0 - stringEigenvalue p α β 0 * p x)) *
          stringEigenfun p α β 0 x * stringEigenfun pt α β 0 x := by
    ext x; ring
  rw [hpt_eq]
  simpa only [Pi.zero_apply] using hgl.symm

private lemma ae_eq_of_stringEigenvalue_zero_ratio_const_sign {p pt : ℝ → ℝ} {α β c_p c_pt : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hpt : IntegrableOn pt (Icc 0 1))
    (hc_p : 0 < c_p) (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t)
    (hc_pt : 0 < c_pt) (hpt_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_pt ≤ pt t)
    (hoff : offZeroCurveCond α β)
    (hratio :
      (∀ᵐ x ∂volume.restrict (Icc 0 1),
        pt x / p x ≤ stringEigenvalue p α β 0 / stringEigenvalue pt α β 0) ∨
      (∀ᵐ x ∂volume.restrict (Icc 0 1),
        stringEigenvalue p α β 0 / stringEigenvalue pt α β 0 ≤ pt x / p x)) :
    p =ᵐ[volume.restrict (Icc 0 1)]
      fun x ↦ (stringEigenvalue pt α β 0 / stringEigenvalue p α β 0) * pt x := by
  have hlam_ne : stringEigenvalue p α β 0 ≠ 0 :=
    stringEigenvalue_ne_zero_of_offZeroCurveCond hp hc_p hp_lb hoff
  have hlamt_ne : stringEigenvalue pt α β 0 ≠ 0 :=
    stringEigenvalue_ne_zero_of_offZeroCurveCond hpt hc_pt hpt_lb hoff
  have hbc := (offZeroCurveCond_iff α β).mp hoff
  have hsign :
      (fun x ↦ (0 : ℝ → ℝ) x - ODE.slSeparatedEigenvalue pt 0 α β 0 1 0 * pt x)
        ≤ᵐ[volume.restrict (Icc 0 1)]
        (fun x ↦ (0 : ℝ → ℝ) x - ODE.slSeparatedEigenvalue p 0 α β 0 1 0 * p x) ∨
      (fun x ↦ (0 : ℝ → ℝ) x - ODE.slSeparatedEigenvalue p 0 α β 0 1 0 * p x)
        ≤ᵐ[volume.restrict (Icc 0 1)]
        fun x ↦ (0 : ℝ → ℝ) x - ODE.slSeparatedEigenvalue pt 0 α β 0 1 0 * pt x := by
    simp only [← stringEigenvalue_def, Pi.zero_apply, zero_sub]
    rcases hratio with hle | hge
    · rcases le_total 0 (stringEigenvalue pt α β 0) with hpos | hneg
      · right
        filter_upwards [hle, hp_lb] with x hx hpx
        have hmul := (div_le_iff₀ (hc_p.trans_le hpx)).mp hx
        have hmul' := mul_le_mul_of_nonneg_left hmul hpos
        rw [← mul_assoc, mul_div_cancel₀ _ hlamt_ne] at hmul'
        exact neg_le_neg hmul'
      · left
        filter_upwards [hle, hp_lb] with x hx hpx
        have hmul := (div_le_iff₀ (hc_p.trans_le hpx)).mp hx
        have hmul' := mul_le_mul_of_nonpos_left hmul hneg
        rw [← mul_assoc, mul_div_cancel₀ _ hlamt_ne] at hmul'
        exact neg_le_neg hmul'
    · rcases le_total 0 (stringEigenvalue pt α β 0) with hpos | hneg
      · left
        filter_upwards [hge, hp_lb] with x hx hpx
        have hmul := (le_div_iff₀ (hc_p.trans_le hpx)).mp hx
        have hmul' := mul_le_mul_of_nonneg_left hmul hpos
        rw [← mul_assoc, mul_div_cancel₀ _ hlamt_ne] at hmul'
        exact neg_le_neg hmul'
      · right
        filter_upwards [hge, hp_lb] with x hx hpx
        have hmul := (le_div_iff₀ (hc_p.trans_le hpx)).mp hx
        have hmul' := mul_le_mul_of_nonpos_left hmul hneg
        rw [← mul_assoc, mul_div_cancel₀ _ hlamt_ne] at hmul'
        exact neg_le_neg hmul'
  have hae := ODE.ae_eq_of_slSeparatedEigenvalue_zero_const_sign zero_lt_one hp
    (zeroPot_integrableOn_str 0 1) hpt (zeroPot_integrableOn_str 0 1) hc_p hp_lb hc_pt hpt_lb
    hbc.1 hbc.2.1 hsign
  filter_upwards [hae] with x hx
  simp only [← stringEigenvalue_def, Pi.zero_apply, zero_sub, neg_inj] at hx
  field_simp [hlam_ne]
  linarith

/-- **Theorem 2.1 (`EReal` essential-extremum `L¹` form)**: for general `L¹([0, 1])` positive
densities off the zero curve, if `λ₀ / λ̃₀ = essSup (pt / p)` or `λ₀ / λ̃₀ = essInf (pt / p)`
on `Icc 0 1`, then `p =ᵐ (λ̃₀ / λ₀) * pt` on `Icc 0 1`. -/
theorem theorem_2_1_ae {p pt : ℝ → ℝ} {α β c_p c_pt : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hpt : IntegrableOn pt (Icc 0 1))
    (hc_p : 0 < c_p) (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t)
    (hc_pt : 0 < c_pt) (hpt_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_pt ≤ pt t)
    (hoff : offZeroCurveCond α β)
    (hext :
      ((stringEigenvalue p α β 0 / stringEigenvalue pt α β 0 : ℝ) : EReal) =
        essSup (fun x ↦ (pt x / p x : EReal)) (volume.restrict (Icc 0 1)) ∨
      ((stringEigenvalue p α β 0 / stringEigenvalue pt α β 0 : ℝ) : EReal) =
        essInf (fun x ↦ (pt x / p x : EReal)) (volume.restrict (Icc 0 1))) :
    p =ᵐ[volume.restrict (Icc 0 1)]
      fun x ↦ (stringEigenvalue pt α β 0 / stringEigenvalue p α β 0) * pt x := by
  have hratio :
      (∀ᵐ x ∂volume.restrict (Icc 0 1),
        pt x / p x ≤ stringEigenvalue p α β 0 / stringEigenvalue pt α β 0) ∨
      (∀ᵐ x ∂volume.restrict (Icc 0 1),
        stringEigenvalue p α β 0 / stringEigenvalue pt α β 0 ≤ pt x / p x) := by
    rcases hext with hsup | hinf
    · left
      have hae : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
          (pt x / p x : EReal) ≤
            ((stringEigenvalue p α β 0 / stringEigenvalue pt α β 0 : ℝ) : EReal) :=
        hsup ▸ ae_le_essSup
      exact hae.mono fun _ hx ↦ EReal.coe_le_coe_iff.mp hx
    · right
      have hae : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
          ((stringEigenvalue p α β 0 / stringEigenvalue pt α β 0 : ℝ) : EReal) ≤
            (pt x / p x : EReal) :=
        hinf ▸ ae_essInf_le
      exact hae.mono fun _ hx ↦ EReal.coe_le_coe_iff.mp hx
  exact ae_eq_of_stringEigenvalue_zero_ratio_const_sign hp hpt hc_p hp_lb hc_pt hpt_lb hoff hratio

/-- **Theorem 2.1 (continuous densities, pointwise `EqOn`)**: off the zero curve
`offZeroCurveCond α β`, if `λ₀ = λ̃₀ * max_{[0,1]} (pt / p)` or
`λ₀ = λ̃₀ * min_{[0,1]} (pt / p)`, then `p x = (λ̃₀ / λ₀) * pt x` on `[0, 1]`. -/
theorem theorem_2_1 {p pt : ℝ → ℝ} {α β c_p c_pt : ℝ}
    (hp : ContinuousOn p (Icc 0 1)) (hpt : ContinuousOn pt (Icc 0 1))
    (hc_p : 0 < c_p) (hp_lb : ∀ x ∈ Icc (0 : ℝ) 1, c_p ≤ p x)
    (hc_pt : 0 < c_pt) (hpt_lb : ∀ x ∈ Icc (0 : ℝ) 1, c_pt ≤ pt x)
    (hoff : offZeroCurveCond α β)
    (hext :
      stringEigenvalue p α β 0 =
        stringEigenvalue pt α β 0 * sSup ((fun x ↦ pt x / p x) '' Icc 0 1) ∨
      stringEigenvalue p α β 0 =
        stringEigenvalue pt α β 0 * sInf ((fun x ↦ pt x / p x) '' Icc 0 1)) :
    EqOn p (fun x ↦ (stringEigenvalue pt α β 0 / stringEigenvalue p α β 0) * pt x) (Icc 0 1) := by
  have hp_int : IntegrableOn p (Icc 0 1) := hp.integrableOn_Icc
  have hpt_int : IntegrableOn pt (Icc 0 1) := hpt.integrableOn_Icc
  have hp_ae : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hp_lb)
  have hpt_ae : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_pt ≤ pt t :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hpt_lb)
  have hlamt_ne : stringEigenvalue pt α β 0 ≠ 0 :=
    stringEigenvalue_ne_zero_of_offZeroCurveCond hpt_int hc_pt hpt_ae hoff
  have hdiv_cont : ContinuousOn (fun x ↦ pt x / p x) (Icc 0 1) :=
    hpt.div hp fun x hx ↦ (hc_p.trans_le (hp_lb x hx)).ne'
  have hcomp : IsCompact ((fun x ↦ pt x / p x) '' Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn hdiv_cont
  have hratio :
      (∀ᵐ x ∂volume.restrict (Icc 0 1),
        pt x / p x ≤ stringEigenvalue p α β 0 / stringEigenvalue pt α β 0) ∨
      (∀ᵐ x ∂volume.restrict (Icc 0 1),
        stringEigenvalue p α β 0 / stringEigenvalue pt α β 0 ≤ pt x / p x) := by
    rcases hext with hsup | hinf
    · left
      have hsup_eq : sSup ((fun x ↦ pt x / p x) '' Icc 0 1) =
          stringEigenvalue p α β 0 / stringEigenvalue pt α β 0 :=
        (eq_div_iff_mul_eq hlamt_ne).mpr (by linarith)
      rw [← hsup_eq, ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun x hx ↦ le_csSup hcomp.bddAbove ⟨x, hx, rfl⟩
    · right
      have hinf_eq : sInf ((fun x ↦ pt x / p x) '' Icc 0 1) =
          stringEigenvalue p α β 0 / stringEigenvalue pt α β 0 :=
        (eq_div_iff_mul_eq hlamt_ne).mpr (by linarith)
      rw [← hinf_eq, ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun x hx ↦ csInf_le hcomp.bddBelow ⟨x, hx, rfl⟩
  have hae := ae_eq_of_stringEigenvalue_zero_ratio_const_sign hp_int hpt_int hc_p hp_ae hc_pt
    hpt_ae hoff hratio
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae hp (continuousOn_const.mul hpt)

end GreenLagrangeAndTheorem21

/-! ### 2. Repaired Theorem 2.2, Constant-Reference Case, and `C^∞` Counterexample -/

section Theorem22AndCounterexample

/-- **Theorem 2.2 (repaired weighted `L^2_p` form)**: for any nontrivial ground eigenfunction
`(φt₀, φt₀')` of `S(pt, α, β)` off the zero curve, if
`λ₀ = λ̃₀ * (∫ pt * φt₀^2) / (∫ p * φt₀^2)` on `Icc 0 1`, then `p =ᵐ (λ̃₀ / λ₀) * pt`. -/
theorem theorem_2_2_weighted {p pt φt₀ φt₀' : ℝ → ℝ} {α β c_p c_pt : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hpt : IntegrableOn pt (Icc 0 1))
    (hc_p : 0 < c_p) (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t)
    (hc_pt : 0 < c_pt) (hpt_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_pt ≤ pt t)
    (hoff : offZeroCurveCond α β)
    (hsol : ODE.IsWeightedSLSolOn pt 0 (stringEigenvalue pt α β 0) 0 1 φt₀ φt₀')
    (hbc : ODE.HasSeparatedBC φt₀ φt₀' 0 1 α β)
    (hne : ∃ x ∈ Icc (0 : ℝ) 1, φt₀ x ≠ 0)
    (heq : stringEigenvalue p α β 0 =
      stringEigenvalue pt α β 0 * (∫ x in Icc (0 : ℝ) 1, pt x * φt₀ x ^ 2) /
        ∫ x in Icc (0 : ℝ) 1, p x * φt₀ x ^ 2) :
    p =ᵐ[volume.restrict (Icc 0 1)]
      fun x ↦ (stringEigenvalue pt α β 0 / stringEigenvalue p α β 0) * pt x := by
  have hlam_ne := stringEigenvalue_ne_zero_of_offZeroCurveCond hp hc_p hp_lb hoff
  have hbc_ang := (offZeroCurveCond_iff α β).mp hoff
  have hsol' : ODE.IsWeightedSLSolOn pt 0 (ODE.slSeparatedEigenvalue pt 0 α β 0 1 0) 0 1
      φt₀ φt₀' := by
    rwa [← stringEigenvalue_def]
  obtain ⟨c, hφ_eq, _⟩ := ODE.eqOn_const_mul_slSeparatedEigenfun (n := 0) (γ := α) (δ := β)
    zero_lt_one hc_pt hpt_lb hsol' hbc.1
  have hc_ne : c ≠ 0 := by
    intro hc0
    obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
    exact hx₀_ne (by simpa only [hc0, zero_mul] using hφ_eq hx₀)
  let φ₀ := stringEigenfun pt α β 0
  have hnum : ∫ x in Icc (0 : ℝ) 1, pt x * φt₀ x ^ 2 =
      c ^ 2 * ∫ x in Icc (0 : ℝ) 1, pt x * φ₀ x ^ 2 := by
    have hcongr : ∫ x in Icc (0 : ℝ) 1, pt x * φt₀ x ^ 2 =
        ∫ x in Icc (0 : ℝ) 1, c ^ 2 * (pt x * φ₀ x ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      rw [hφ_eq hx]; simp only [φ₀, stringEigenfun_def]; ring
    rw [hcongr, integral_const_mul]
  have hden : ∫ x in Icc (0 : ℝ) 1, p x * φt₀ x ^ 2 =
      c ^ 2 * ∫ x in Icc (0 : ℝ) 1, p x * φ₀ x ^ 2 := by
    have hcongr : ∫ x in Icc (0 : ℝ) 1, p x * φt₀ x ^ 2 =
        ∫ x in Icc (0 : ℝ) 1, c ^ 2 * (p x * φ₀ x ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      rw [hφ_eq hx]; simp only [φ₀, stringEigenfun_def]; ring
    rw [hcongr, integral_const_mul]
  have hφ_cont : ContinuousOn φ₀ (Icc 0 1) :=
    (isWeightedSLSolOn_stringEigenfun hpt).continuousOn_left
  have hp_φ_int : IntegrableOn (fun x ↦ p x * φ₀ x ^ 2) (Icc 0 1) :=
    integrableOn_mul_continuousOn_Icc_str hp (hφ_cont.pow 2)
  have hpt_φ_int : IntegrableOn (fun x ↦ pt x * φ₀ x ^ 2) (Icc 0 1) :=
    integrableOn_mul_continuousOn_Icc_str hpt (hφ_cont.pow 2)
  have hD_pos : 0 < ∫ x in Icc (0 : ℝ) 1, p x * φ₀ x ^ 2 := by
    have hlow : 0 < c_p * ∫ x in Icc (0 : ℝ) 1, φ₀ x ^ 2 :=
      mul_pos hc_p (setIntegral_stringEigenfun_sq_pos hpt hc_pt hpt_lb)
    have hle : c_p * ∫ x in Icc (0 : ℝ) 1, φ₀ x ^ 2 ≤
        ∫ x in Icc (0 : ℝ) 1, p x * φ₀ x ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono_ae ((hφ_cont.pow 2).integrableOn_Icc.const_mul c_p) hp_φ_int ?_
      filter_upwards [hp_lb] with x hx
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    exact hlow.trans_le hle
  have heq_std : stringEigenvalue p α β 0 * ∫ x in Icc (0 : ℝ) 1, p x * φ₀ x ^ 2 =
      stringEigenvalue pt α β 0 * ∫ x in Icc (0 : ℝ) 1, pt x * φ₀ x ^ 2 := by
    rw [hnum, hden] at heq
    field_simp [pow_ne_zero 2 hc_ne, hD_pos.ne'] at heq
    linarith
  have hpic_eq : ∫ x in Icc (0 : ℝ) 1,
      (((0 : ℝ → ℝ) x - ODE.slSeparatedEigenvalue p 0 α β 0 1 0 * p x) -
        ((0 : ℝ → ℝ) x - ODE.slSeparatedEigenvalue pt 0 α β 0 1 0 * pt x)) *
        ODE.slSeparatedEigenfun pt 0 α β 0 1 0 x ^ 2 = 0 := by
    have hpt_rew : ∀ x,
        (((0 : ℝ → ℝ) x - ODE.slSeparatedEigenvalue p 0 α β 0 1 0 * p x) -
          ((0 : ℝ → ℝ) x - ODE.slSeparatedEigenvalue pt 0 α β 0 1 0 * pt x)) *
          ODE.slSeparatedEigenfun pt 0 α β 0 1 0 x ^ 2 =
        stringEigenvalue pt α β 0 * (pt x * φ₀ x ^ 2) -
          stringEigenvalue p α β 0 * (p x * φ₀ x ^ 2) := fun x ↦ by
      simp only [← stringEigenvalue_def, ← stringEigenfun_def, φ₀, Pi.zero_apply]
      ring
    simp_rw [hpt_rew]
    rw [integral_sub (hpt_φ_int.const_mul _) (hp_φ_int.const_mul _), integral_const_mul,
      integral_const_mul, heq_std, sub_self]
  have hae := ODE.ae_eq_of_slSeparatedEigenvalue_zero_rayleigh_eq zero_lt_one hp
    (zeroPot_integrableOn_str 0 1) hpt (zeroPot_integrableOn_str 0 1) hc_p hp_lb hc_pt hpt_lb
    hbc_ang.1 hbc_ang.2.1 hpic_eq
  filter_upwards [hae] with x hx
  simp only [← stringEigenvalue_def, Pi.zero_apply, zero_sub, neg_inj] at hx
  field_simp [hlam_ne]
  linarith

/-- Continuous-density pointwise corollary of `theorem_2_2_weighted`. -/
theorem theorem_2_2_weighted_continuousOn {p pt φt₀ φt₀' : ℝ → ℝ} {α β c_p c_pt : ℝ}
    (hp : ContinuousOn p (Icc 0 1)) (hpt : ContinuousOn pt (Icc 0 1))
    (hc_p : 0 < c_p) (hp_lb : ∀ x ∈ Icc (0 : ℝ) 1, c_p ≤ p x)
    (hc_pt : 0 < c_pt) (hpt_lb : ∀ x ∈ Icc (0 : ℝ) 1, c_pt ≤ pt x)
    (hoff : offZeroCurveCond α β)
    (hsol : ODE.IsWeightedSLSolOn pt 0 (stringEigenvalue pt α β 0) 0 1 φt₀ φt₀')
    (hbc : ODE.HasSeparatedBC φt₀ φt₀' 0 1 α β)
    (hne : ∃ x ∈ Icc (0 : ℝ) 1, φt₀ x ≠ 0)
    (heq : stringEigenvalue p α β 0 =
      stringEigenvalue pt α β 0 * (∫ x in Icc (0 : ℝ) 1, pt x * φt₀ x ^ 2) /
        ∫ x in Icc (0 : ℝ) 1, p x * φt₀ x ^ 2) :
    EqOn p (fun x ↦ (stringEigenvalue pt α β 0 / stringEigenvalue p α β 0) * pt x) (Icc 0 1) := by
  have hp_ae : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hp_lb)
  have hpt_ae : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_pt ≤ pt t :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hpt_lb)
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one
    (theorem_2_2_weighted hp.integrableOn_Icc hpt.integrableOn_Icc hc_p hp_ae hc_pt hpt_ae hoff
      hsol hbc hne heq)
    hp (continuousOn_const.mul hpt)

/-- **Constant-reference unweighted Theorem 2.2** (canonical `stringEigenfun` form): when
`pt ≡ c₀` (`0 < c₀`) is constant and `0 < λ₀(c₀, α, β)`, the literal unweighted quotient
identity implies `p =ᵐ (λ̃₀ / λ₀) * c₀`. -/
theorem theorem_2_2_const_ref_stringEigenfun {p : ℝ → ℝ} {α β c_p c₀ : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t) (hc₀ : 0 < c₀)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi)
    (hlam_pos : 0 < stringEigenvalue (fun _ ↦ c₀) α β 0)
    (heq : stringEigenvalue p α β 0 =
      stringEigenvalue (fun _ ↦ c₀) α β 0 *
        (∫ x in Icc (0 : ℝ) 1, (c₀ / p x) * stringEigenfun (fun _ ↦ c₀) α β 0 x ^ 2) /
        ∫ x in Icc (0 : ℝ) 1, stringEigenfun (fun _ ↦ c₀) α β 0 x ^ 2) :
    p =ᵐ[volume.restrict (Icc 0 1)]
      fun _ ↦ (stringEigenvalue (fun _ ↦ c₀) α β 0 / stringEigenvalue p α β 0) * c₀ := by
  have hc₀_int : IntegrableOn (fun _ : ℝ ↦ c₀) (Icc 0 1) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hc₀_lb : ∀ᵐ _ ∂volume.restrict (Icc (0 : ℝ) 1), c₀ ≤ c₀ :=
    Eventually.of_forall fun _ ↦ le_rfl
  have hnot_curve : ¬ zeroCurveCond α β := fun hcurve ↦
    hlam_pos.ne' (stringEigenvalue_zero_of_zeroCurveCond hc₀_int hc₀ hc₀_lb hcurve)
  have hoff : offZeroCurveCond α β := (offZeroCurveCond_iff α β).mpr
    ⟨hα, hβ, fun ha hb heq0 ↦ hnot_curve ((zeroCurveCond_iff α β).mpr ⟨ha, hb, heq0⟩)⟩
  have hlam_ne : stringEigenvalue p α β 0 ≠ 0 :=
    stringEigenvalue_ne_zero_of_offZeroCurveCond hp hc_p hp_lb hoff
  have hae := ODE.ae_eq_of_slSeparatedEigenvalue_zero_const_ref_unweighted zero_lt_one hp hc_p
    hp_lb hc₀ hα hβ (by simpa only [stringEigenvalue_def] using hlam_pos)
    (by simpa only [stringEigenvalue_def, stringEigenfun_def] using heq)
  filter_upwards [hae] with x hx
  simp only [← stringEigenvalue_def] at hx
  field_simp [hlam_ne]
  linarith

/-- **Constant-reference unweighted Theorem 2.2** (arbitrary ground eigenfunction `(φt₀, φt₀')`):
when `pt ≡ c₀` (`0 < c₀`) is constant and `0 < λ₀(c₀, α, β)`, the literal unweighted quotient
identity implies `p =ᵐ (λ̃₀ / λ₀) * c₀`. -/
theorem theorem_2_2_const_ref {p φt₀ φt₀' : ℝ → ℝ} {α β c_p c₀ : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t) (hc₀ : 0 < c₀)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi)
    (hlam_pos : 0 < stringEigenvalue (fun _ ↦ c₀) α β 0)
    (hsol : ODE.IsWeightedSLSolOn (fun _ ↦ c₀) 0 (stringEigenvalue (fun _ ↦ c₀) α β 0)
      0 1 φt₀ φt₀')
    (hbc : ODE.HasSeparatedBC φt₀ φt₀' 0 1 α β)
    (hne : ∃ x ∈ Icc (0 : ℝ) 1, φt₀ x ≠ 0)
    (heq : stringEigenvalue p α β 0 =
      stringEigenvalue (fun _ ↦ c₀) α β 0 * (∫ x in Icc (0 : ℝ) 1, (c₀ / p x) * φt₀ x ^ 2) /
        ∫ x in Icc (0 : ℝ) 1, φt₀ x ^ 2) :
    p =ᵐ[volume.restrict (Icc 0 1)]
      fun _ ↦ (stringEigenvalue (fun _ ↦ c₀) α β 0 / stringEigenvalue p α β 0) * c₀ := by
  have hc₀_lb : ∀ᵐ _ ∂volume.restrict (Icc (0 : ℝ) 1), c₀ ≤ c₀ :=
    Eventually.of_forall fun _ ↦ le_rfl
  have hsol' : ODE.IsWeightedSLSolOn (fun _ ↦ c₀) 0
      (ODE.slSeparatedEigenvalue (fun _ ↦ c₀) 0 α β 0 1 0) 0 1 φt₀ φt₀' := by
    rwa [← stringEigenvalue_def]
  obtain ⟨c, hφ_eq, _⟩ := ODE.eqOn_const_mul_slSeparatedEigenfun (n := 0) (γ := α) (δ := β)
    zero_lt_one hc₀ hc₀_lb hsol' hbc.1
  have hc_ne : c ≠ 0 := by
    intro hc0
    obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
    exact hx₀_ne (by simpa only [hc0, zero_mul] using hφ_eq hx₀)
  let φ₀ := stringEigenfun (fun _ ↦ c₀) α β 0
  have hnum : ∫ x in Icc (0 : ℝ) 1, (c₀ / p x) * φt₀ x ^ 2 =
      c ^ 2 * ∫ x in Icc (0 : ℝ) 1, (c₀ / p x) * φ₀ x ^ 2 := by
    have hcongr : ∫ x in Icc (0 : ℝ) 1, (c₀ / p x) * φt₀ x ^ 2 =
        ∫ x in Icc (0 : ℝ) 1, c ^ 2 * ((c₀ / p x) * φ₀ x ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      rw [hφ_eq hx]; simp only [φ₀, stringEigenfun_def]; ring
    rw [hcongr, integral_const_mul]
  have hden : ∫ x in Icc (0 : ℝ) 1, φt₀ x ^ 2 = c ^ 2 * ∫ x in Icc (0 : ℝ) 1, φ₀ x ^ 2 := by
    have hcongr : ∫ x in Icc (0 : ℝ) 1, φt₀ x ^ 2 =
        ∫ x in Icc (0 : ℝ) 1, c ^ 2 * φ₀ x ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      rw [hφ_eq hx]; simp only [φ₀, stringEigenfun_def]; ring
    rw [hcongr, integral_const_mul]
  have heq' : stringEigenvalue p α β 0 =
      stringEigenvalue (fun _ ↦ c₀) α β 0 *
        (∫ x in Icc (0 : ℝ) 1, (c₀ / p x) * φ₀ x ^ 2) / ∫ x in Icc (0 : ℝ) 1, φ₀ x ^ 2 := by
    rw [hnum, hden] at heq
    rw [heq]
    field_simp [pow_ne_zero 2 hc_ne]
  exact theorem_2_2_const_ref_stringEigenfun hp hc_p hp_lb hc₀ hα hβ hlam_pos heq'

section CounterexampleHelpers

private noncomputable def ceT (x : ℝ) : ℝ := x * (1 - x)

private noncomputable def ceV (x : ℝ) : ℝ := 1 + ceT x + (3 / 4 : ℝ) * ceT x ^ 2

private noncomputable def ceV' (x : ℝ) : ℝ := (1 - 2 * x) * (1 + (3 / 2 : ℝ) * ceT x)

private noncomputable def cePt (x : ℝ) : ℝ := (1 / 2 + 9 * ceT x) / ceV x

private noncomputable def ceU (c x : ℝ) : ℝ := 1 + ceT x + c * ceT x ^ 2 + ceT x ^ 4

private noncomputable def ceU' (c x : ℝ) : ℝ :=
  (1 - 2 * x) * (1 + 2 * c * ceT x + 4 * ceT x ^ 3)

private noncomputable def ceMu (c x : ℝ) : ℝ :=
  2 * (1 - c) + 12 * c * ceT x - 12 * ceT x ^ 2 + 56 * ceT x ^ 3

private noncomputable def ceP (c x : ℝ) : ℝ := ceMu c x / ceU c x

private noncomputable def ceCLo : ℝ := 11669 / 19456

private noncomputable def ceCHi : ℝ := 536 / 625

private noncomputable def ceF (c : ℝ) : ℝ :=
  ∫ x in Icc (0 : ℝ) 1, (cePt x / ceP c x - 1) * ceV x ^ 2

private lemma ceT_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ceT x ∈ Icc (0 : ℝ) (1 / 4) :=
  ⟨mul_nonneg hx.1 (sub_nonneg.mpr hx.2), by dsimp only [ceT]; nlinarith [sq_nonneg (x - 1 / 2)]⟩

private lemma ceV_ge_half (x : ℝ) : 1 / 2 ≤ ceV x := by
  have h : ceV x = (1 + ceT x) ^ 2 / 2 + 1 / 2 + ceT x ^ 2 / 4 := by dsimp only [ceV]; ring
  nlinarith [sq_nonneg (1 + ceT x), sq_nonneg (ceT x)]

private lemma ceV_le_two {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ceV x ≤ 2 := by
  have ht := ceT_mem_Icc hx
  dsimp only [ceV]
  nlinarith [ht.1, ht.2]

private lemma ceU_ge_half {c : ℝ} (hc : 1 / 2 ≤ c) (x : ℝ) : 1 / 2 ≤ ceU c x := by
  have h : ceU c x = (1 + ceT x) ^ 2 / 2 + 1 / 2 + (c - 1 / 2) * ceT x ^ 2 + ceT x ^ 4 := by
    dsimp only [ceU]; ring
  have h4 : 0 ≤ ceT x ^ 4 := by positivity
  nlinarith [sq_nonneg (1 + ceT x), mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg (ceT x)), h4]

private lemma ceU_le_two {c x : ℝ} (hc : c ≤ 1) (hx : x ∈ Icc (0 : ℝ) 1) : ceU c x ≤ 2 := by
  have ht := ceT_mem_Icc hx
  dsimp only [ceU]
  have h2 : ceT x ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
  have h4 : ceT x ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := by nlinarith [ht.1, ht.2, h2]
  have hc_sq : c * ceT x ^ 2 ≤ ceT x ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hc
  linarith [ht.2]

private lemma ceMu_ge_quarter {c x : ℝ} (hc : c ∈ Icc ceCLo ceCHi) (hx : x ∈ Icc (0 : ℝ) 1) :
    1 / 4 ≤ ceMu c x := by
  have ht := ceT_mem_Icc hx
  have hid : ceMu c x =
      2 * (1 - c) + (12 * c - 3) * ceT x + 3 * ceT x * (1 - 4 * ceT x) + 56 * ceT x ^ 3 := by
    dsimp only [ceMu]; ring
  have h1 : 1 / 4 ≤ 2 * (1 - c) := by
    have : c ≤ ceCHi := hc.2
    dsimp only [ceCHi] at this
    linarith
  have h2 : 0 ≤ (12 * c - 3) * ceT x := by
    have : ceCLo ≤ c := hc.1
    dsimp only [ceCLo] at this
    exact mul_nonneg (by linarith) ht.1
  have h3 : 0 ≤ 3 * ceT x * (1 - 4 * ceT x) :=
    mul_nonneg (mul_nonneg (by norm_num) ht.1) (by linarith [ht.2])
  have h4 : 0 ≤ 56 * ceT x ^ 3 := mul_nonneg (by norm_num) (pow_nonneg ht.1 3)
  linarith

private lemma ceT_contDiff : ContDiff ℝ ⊤ ceT :=
  contDiff_id.mul (contDiff_const.sub contDiff_id)

private lemma ceV_contDiff : ContDiff ℝ ⊤ ceV :=
  (contDiff_const.add ceT_contDiff).add (contDiff_const.mul (ceT_contDiff.pow 2))

private lemma ceU_contDiff (c : ℝ) : ContDiff ℝ ⊤ (ceU c) :=
  ((contDiff_const.add ceT_contDiff).add (contDiff_const.mul (ceT_contDiff.pow 2))).add
    (ceT_contDiff.pow 4)

private lemma ceMu_contDiff (c : ℝ) : ContDiff ℝ ⊤ (ceMu c) :=
  ((contDiff_const.add (contDiff_const.mul ceT_contDiff)).sub
    (contDiff_const.mul (ceT_contDiff.pow 2))).add
    (contDiff_const.mul (ceT_contDiff.pow 3))

private lemma cePt_contDiff_and_lb :
    ContDiff ℝ ⊤ cePt ∧ ∀ x ∈ Icc (0 : ℝ) 1, 1 / 4 ≤ cePt x := by
  have hnum_cd : ContDiff ℝ ⊤ (fun x ↦ 1 / 2 + 9 * ceT x) :=
    contDiff_const.add (contDiff_const.mul ceT_contDiff)
  refine ⟨hnum_cd.div ceV_contDiff fun x ↦ (by linarith [ceV_ge_half x] : ceV x ≠ 0),
    fun x hx ↦ ?_⟩
  have ht := ceT_mem_Icc hx
  have hv_pos : 0 < ceV x := by linarith [ceV_ge_half x]
  have hv_le := ceV_le_two hx
  dsimp only [cePt]
  rw [le_div_iff₀ hv_pos]
  linarith [ht.1]

private lemma ceP_contDiff_and_lb {c : ℝ} (hc : c ∈ Icc ceCLo ceCHi) :
    ContDiff ℝ ⊤ (ceP c) ∧ ∀ x ∈ Icc (0 : ℝ) 1, 1 / 8 ≤ ceP c x := by
  have hc_half : 1 / 2 ≤ c := le_trans (by dsimp only [ceCLo]; norm_num) hc.1
  have hc_one : c ≤ 1 := le_trans hc.2 (by dsimp only [ceCHi]; norm_num)
  refine ⟨(ceMu_contDiff c).div (ceU_contDiff c)
    fun x ↦ (by linarith [ceU_ge_half hc_half x] : ceU c x ≠ 0), fun x hx ↦ ?_⟩
  have hu_pos : 0 < ceU c x := by linarith [ceU_ge_half hc_half x]
  have hu_le := ceU_le_two hc_one hx
  have hmu_ge := ceMu_ge_quarter hc hx
  dsimp only [ceP]
  rw [le_div_iff₀ hu_pos]
  linarith

private lemma ceAlphaBeta_off : offZeroCurveCond (3 * Real.pi / 4) (Real.pi / 4) := by
  rw [offZeroCurveCond_iff]
  refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, fun _ _ ↦ ?_⟩
  have h1 : Real.cos (3 * Real.pi / 4) = -Real.cos (Real.pi / 4) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub]
  have hsub : 3 * Real.pi / 4 - Real.pi / 4 = Real.pi / 2 := by ring
  rw [h1, hsub, Real.cos_pi_div_four, Real.sin_pi_div_two]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  nlinarith

private lemma hasDerivAt_ceT (x : ℝ) : HasDerivAt ceT (1 - 2 * x) x := by
  have h := (hasDerivAt_id' x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id' x))
  exact h.congr_deriv (by simp only [Pi.sub_apply]; ring)

private lemma hasDerivAt_ceV (x : ℝ) : HasDerivAt ceV (ceV' x) x := by
  have hd := ((hasDerivAt_const x 1).add (hasDerivAt_ceT x)).add
    (((hasDerivAt_ceT x).pow 2).const_mul (3 / 4 : ℝ))
  exact hd.congr_deriv (by dsimp only [ceV']; ring)

private lemma hasDerivAt_ceV' (x : ℝ) : HasDerivAt ceV' (-(1 / 2 + 9 * ceT x)) x := by
  have h1 : HasDerivAt (fun t ↦ 1 - 2 * t) (-2) x :=
    ((hasDerivAt_const x 1).sub ((hasDerivAt_id' x).const_mul 2)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t ↦ 1 + (3 / 2 : ℝ) * ceT t) ((3 / 2 : ℝ) * (1 - 2 * x)) x :=
    ((hasDerivAt_const x 1).add ((hasDerivAt_ceT x).const_mul (3 / 2 : ℝ))).congr_deriv (by ring)
  exact (h1.mul h2).congr_deriv (by dsimp only [ceT]; ring)

private lemma hasDerivAt_ceU (c x : ℝ) : HasDerivAt (ceU c) (ceU' c x) x := by
  have hd := (((hasDerivAt_const x 1).add (hasDerivAt_ceT x)).add
    (((hasDerivAt_ceT x).pow 2).const_mul c)).add ((hasDerivAt_ceT x).pow 4)
  exact hd.congr_deriv (by dsimp only [ceU']; ring)

private lemma hasDerivAt_ceU' (c x : ℝ) : HasDerivAt (ceU' c) (-ceMu c x) x := by
  have h1 : HasDerivAt (fun t ↦ 1 - 2 * t) (-2) x :=
    ((hasDerivAt_const x 1).sub ((hasDerivAt_id' x).const_mul 2)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t ↦ 1 + 2 * c * ceT t + 4 * ceT t ^ 3)
      (2 * c * (1 - 2 * x) + 4 * (3 * ceT x ^ 2 * (1 - 2 * x))) x :=
    (((hasDerivAt_const x 1).add ((hasDerivAt_ceT x).const_mul (2 * c))).add
      (((hasDerivAt_ceT x).pow 3).const_mul 4)).congr_deriv (by ring)
  exact (h1.mul h2).congr_deriv (by dsimp only [ceMu, ceT]; ring)

private lemma hasSeparatedBC_at_ceAngles {y y' : ℝ → ℝ}
    (hy0 : y 0 = 1) (hy'0 : y' 0 = 1) (hy1 : y 1 = 1) (hy'1 : y' 1 = -1) :
    ODE.HasSeparatedBC y y' 0 1 (3 * Real.pi / 4) (Real.pi / 4) := by
  have hcos : Real.cos (3 * Real.pi / 4) = -Real.cos (Real.pi / 4) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub]
  have hsin : Real.sin (3 * Real.pi / 4) = Real.sin (Real.pi / 4) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub]
  refine ⟨?_, ?_⟩
  · rw [hy0, hy'0, hcos, hsin, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  · rw [hy1, hy'1, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring

private lemma cePt_sol_and_eig :
    ODE.IsWeightedSLSolOn cePt 0 1 0 1 ceV ceV' ∧
    ODE.HasSeparatedBC ceV ceV' 0 1 (3 * Real.pi / 4) (Real.pi / 4) ∧
    stringEigenvalue cePt (3 * Real.pi / 4) (Real.pi / 4) 0 = 1 := by
  obtain ⟨hpt_cd, hpt_lb⟩ := cePt_contDiff_and_lb
  have hpt_int : IntegrableOn cePt (Icc 0 1) := hpt_cd.continuous.continuousOn.integrableOn_Icc
  have hpt_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (1 / 4 : ℝ) ≤ cePt t :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hpt_lb)
  have hv'_cd : ContDiff ℝ ⊤ ceV' :=
    (contDiff_const.sub (contDiff_const.mul contDiff_id)).mul
      (contDiff_const.add (contDiff_const.mul ceT_contDiff))
  have hsol : ODE.IsWeightedSLSolOn cePt 0 1 0 1 ceV ceV' := by
    refine ⟨zero_le_one, hpt_int, zeroPot_integrableOn_str 0 1,
      ceV_contDiff.continuous.continuousOn, hv'_cd.continuous.continuousOn,
      fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_ceV t)
        hv'_cd.continuous.continuousOn.intervalIntegrable]
      ring
    · have hd : ∀ t : ℝ, HasDerivAt ceV' (((0 : ℝ → ℝ) t - 1 * cePt t) * ceV t) t := fun t ↦ by
        refine (hasDerivAt_ceV' t).congr_deriv ?_
        have hv_ne : ceV t ≠ 0 := by linarith [ceV_ge_half t]
        dsimp only [cePt]; simp only [Pi.zero_apply, zero_sub, one_mul]
        rw [neg_mul, div_mul_cancel₀ _ hv_ne]
      have hci : IntervalIntegrable (fun t ↦ ((0 : ℝ → ℝ) t - 1 * cePt t) * ceV t)
          volume 0 x :=
        ((continuousOn_const.sub (continuousOn_const.mul hpt_cd.continuous.continuousOn)).mul
          ceV_contDiff.continuous.continuousOn).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hci]; ring
  have hbc : ODE.HasSeparatedBC ceV ceV' 0 1 (3 * Real.pi / 4) (Real.pi / 4) :=
    hasSeparatedBC_at_ceAngles (by simp [ceV, ceT]) (by simp [ceV', ceT])
      (by simp [ceV, ceT]) (by simp [ceV', ceT]; norm_num)
  have hne : ∃ x ∈ Icc (0 : ℝ) 1, ceV x ≠ 0 :=
    ⟨0, left_mem_Icc.mpr zero_le_one, by linarith [ceV_ge_half 0]⟩
  have hcard : {x ∈ Ioo (0 : ℝ) 1 | ceV x = 0}.ncard = 0 := by
    have hemp : {x ∈ Ioo (0 : ℝ) 1 | ceV x = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x ⟨_, hx0⟩ ↦ by linarith [ceV_ge_half x]
    rw [hemp, Set.ncard_empty]
  have hoff := (offZeroCurveCond_iff (3 * Real.pi / 4) (Real.pi / 4)).mp ceAlphaBeta_off
  have heig : stringEigenvalue cePt (3 * Real.pi / 4) (Real.pi / 4) 0 = 1 := by
    rw [stringEigenvalue_def]
    exact ((ODE.eq_slSeparatedEigenvalue_iff_exists_separated_ncard zero_lt_one hpt_int
      (zeroPot_integrableOn_str 0 1) (by norm_num) hpt_ae hoff.1 hoff.2.1).mpr
      ⟨ceV, ceV', hsol, hbc, hne, hcard⟩).symm
  exact ⟨hsol, hbc, heig⟩

private lemma ceP_eig {c : ℝ} (hc : c ∈ Icc ceCLo ceCHi) :
    stringEigenvalue (ceP c) (3 * Real.pi / 4) (Real.pi / 4) 0 = 1 := by
  have hc_half : 1 / 2 ≤ c := le_trans (by dsimp only [ceCLo]; norm_num) hc.1
  obtain ⟨hp_cd, hp_lb⟩ := ceP_contDiff_and_lb hc
  have hp_int : IntegrableOn (ceP c) (Icc 0 1) := hp_cd.continuous.continuousOn.integrableOn_Icc
  have hp_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (1 / 8 : ℝ) ≤ ceP c t :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hp_lb)
  have hu'_cd : ContDiff ℝ ⊤ (ceU' c) :=
    (contDiff_const.sub (contDiff_const.mul contDiff_id)).mul
      ((contDiff_const.add (contDiff_const.mul ceT_contDiff)).add
        (contDiff_const.mul (ceT_contDiff.pow 3)))
  have hsol : ODE.IsWeightedSLSolOn (ceP c) 0 1 0 1 (ceU c) (ceU' c) := by
    refine ⟨zero_le_one, hp_int, zeroPot_integrableOn_str 0 1,
      (ceU_contDiff c).continuous.continuousOn, hu'_cd.continuous.continuousOn,
      fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_ceU c t)
        hu'_cd.continuous.continuousOn.intervalIntegrable]
      ring
    · have hd : ∀ t : ℝ, HasDerivAt (ceU' c) (((0 : ℝ → ℝ) t - 1 * ceP c t) * ceU c t) t :=
          fun t ↦ by
        refine (hasDerivAt_ceU' c t).congr_deriv ?_
        have hu_ne : ceU c t ≠ 0 := by linarith [ceU_ge_half hc_half t]
        dsimp only [ceP]; simp only [Pi.zero_apply, zero_sub, one_mul]
        rw [neg_mul, div_mul_cancel₀ _ hu_ne]
      have hci : IntervalIntegrable (fun t ↦ ((0 : ℝ → ℝ) t - 1 * ceP c t) * ceU c t)
          volume 0 x :=
        ((continuousOn_const.sub (continuousOn_const.mul hp_cd.continuous.continuousOn)).mul
          (ceU_contDiff c).continuous.continuousOn).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hci]; ring
  have hbc : ODE.HasSeparatedBC (ceU c) (ceU' c) 0 1 (3 * Real.pi / 4) (Real.pi / 4) :=
    hasSeparatedBC_at_ceAngles (by simp [ceU, ceT]) (by simp [ceU', ceT])
      (by simp [ceU, ceT]) (by simp [ceU', ceT]; norm_num)
  have hne : ∃ x ∈ Icc (0 : ℝ) 1, ceU c x ≠ 0 :=
    ⟨0, left_mem_Icc.mpr zero_le_one, by linarith [ceU_ge_half hc_half 0]⟩
  have hcard : {x ∈ Ioo (0 : ℝ) 1 | ceU c x = 0}.ncard = 0 := by
    have hemp : {x ∈ Ioo (0 : ℝ) 1 | ceU c x = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x ⟨_, hx0⟩ ↦ by linarith [ceU_ge_half hc_half x]
    rw [hemp, Set.ncard_empty]
  have hoff := (offZeroCurveCond_iff (3 * Real.pi / 4) (Real.pi / 4)).mp ceAlphaBeta_off
  rw [stringEigenvalue_def]
  exact ((ODE.eq_slSeparatedEigenvalue_iff_exists_separated_ncard zero_lt_one hp_int
    (zeroPot_integrableOn_str 0 1) (by norm_num) hp_ae hoff.1 hoff.2.1).mpr
    ⟨ceU c, ceU' c, hsol, hbc, hne, hcard⟩).symm

private lemma ceF_eq_shifted {c : ℝ} (hc : c ∈ Icc ceCLo ceCHi) (C : ℝ) :
    ceF c = ∫ x in Icc (0 : ℝ) 1,
      ((ceV x - C * ceMu c x) * ((1 / 2 + 9 * ceT x) * ceU c x - ceMu c x * ceV x)) /
        ceMu c x := by
  have hc_half : 1 / 2 ≤ c := le_trans (by dsimp only [ceCLo]; norm_num) hc.1
  let W : ℝ → ℝ := fun x ↦ ceV x * ceU' c x - ceU c x * ceV' x
  let W' : ℝ → ℝ := fun x ↦ (1 / 2 + 9 * ceT x) * ceU c x - ceMu c x * ceV x
  have hdW : ∀ x : ℝ, HasDerivAt W (W' x) x := fun x ↦ by
    have h1 := (hasDerivAt_ceV x).mul (hasDerivAt_ceU' c x)
    have h2 := (hasDerivAt_ceU c x).mul (hasDerivAt_ceV' x)
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [W']
    ring
  have hW'_cont : Continuous W' :=
    ((continuous_const.add (continuous_const.mul ceT_contDiff.continuous)).mul
      (ceU_contDiff c).continuous).sub
      ((ceMu_contDiff c).continuous.mul ceV_contDiff.continuous)
  have hW'_int0 : ∫ x in Icc (0 : ℝ) 1, W' x = 0 := by
    have hiv := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun x _ ↦ hdW x) hW'_cont.continuousOn.intervalIntegrable
    have hW0 : W 0 = 0 := by simp [W, ceV, ceV', ceU, ceU', ceT]
    have hW1 : W 1 = 0 := by simp [W, ceV, ceV', ceU, ceU', ceT]
    rw [hW0, hW1, sub_zero] at hiv
    rwa [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hf_int : IntegrableOn (fun x ↦ (cePt x / ceP c x - 1) * ceV x ^ 2) (Icc 0 1) := by
    obtain ⟨hpt_cd, _⟩ := cePt_contDiff_and_lb
    obtain ⟨hp_cd, hp_lb⟩ := ceP_contDiff_and_lb hc
    have hcon : ContinuousOn (fun x ↦ (cePt x / ceP c x - 1) * ceV x ^ 2) (Icc 0 1) :=
      (((hpt_cd.continuous.continuousOn.div hp_cd.continuous.continuousOn
        fun x hx ↦ (by linarith [hp_lb x hx] : ceP c x ≠ 0)).sub continuousOn_const).mul
        (ceV_contDiff.continuous.continuousOn.pow 2))
    exact hcon.integrableOn_Icc
  have hcongr : ∫ x in Icc (0 : ℝ) 1, ((cePt x / ceP c x - 1) * ceV x ^ 2 - C * W' x) =
      ∫ x in Icc (0 : ℝ) 1,
        ((ceV x - C * ceMu c x) * ((1 / 2 + 9 * ceT x) * ceU c x - ceMu c x * ceV x)) /
          ceMu c x := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    have hv_ne : ceV x ≠ 0 := by linarith [ceV_ge_half x]
    have hu_ne : ceU c x ≠ 0 := by linarith [ceU_ge_half hc_half x]
    have hmu_ne : ceMu c x ≠ 0 := by linarith [ceMu_ge_quarter hc hx]
    dsimp only [cePt, ceP, W']
    field_simp [hv_ne, hu_ne, hmu_ne]
  rw [integral_sub hf_int (hW'_cont.continuousOn.integrableOn_Icc.const_mul C),
    integral_const_mul, hW'_int0, mul_zero, sub_zero] at hcongr
  exact hcongr

private lemma ceF_cLo_neg : ceF ceCLo < 0 := by
  have hc_mem : ceCLo ∈ Icc ceCLo ceCHi := ⟨le_rfl, by dsimp only [ceCLo, ceCHi]; norm_num⟩
  let C_lo : ℝ := 44232 / 63115
  let q1n : ℝ → ℝ := fun t ↦ 136411 / 38840 - 214797 / 50492 * t + 2476992 / 63115 * t ^ 2
  let q2b : ℝ → ℝ := fun t ↦
    (2923 / 1216) * (1 - 4 * t) ^ 4 +
      4 * (2923 / 1024) * (4 * t) * (1 - 4 * t) ^ 3 +
      6 * (324637 / 116736) * (4 * t) ^ 2 * (1 - 4 * t) ^ 2 +
      4 * (9657 / 4864) * (4 * t) ^ 3 * (1 - 4 * t) +
      (2747 / 19456) * (4 * t) ^ 4
  let g : ℝ → ℝ := fun x ↦
    ((ceV x - C_lo * ceMu ceCLo x) *
      ((1 / 2 + 9 * ceT x) * ceU ceCLo x - ceMu ceCLo x * ceV x)) / ceMu ceCLo x
  have hid : ∀ x : ℝ,
      (ceV x - C_lo * ceMu ceCLo x) *
          ((1 / 2 + 9 * ceT x) * ceU ceCLo x - ceMu ceCLo x * ceV x) =
        -((ceT x - 1 / 8) ^ 2 * q1n (ceT x) * q2b (ceT x)) := fun x ↦ by
    dsimp only [ceV, ceU, ceMu, ceCLo, C_lo, q1n, q2b]
    ring
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have hnum : Continuous fun x ↦
        (ceV x - C_lo * ceMu ceCLo x) *
          ((1 / 2 + 9 * ceT x) * ceU ceCLo x - ceMu ceCLo x * ceV x) :=
      (ceV_contDiff.continuous.sub (continuous_const.mul (ceMu_contDiff ceCLo).continuous)).mul
        (((continuous_const.add (continuous_const.mul ceT_contDiff.continuous)).mul
          (ceU_contDiff ceCLo).continuous).sub
          ((ceMu_contDiff ceCLo).continuous.mul ceV_contDiff.continuous))
    exact hnum.continuousOn.div (ceMu_contDiff ceCLo).continuous.continuousOn fun x hx ↦
      by linarith [ceMu_ge_quarter hc_mem hx]
  have hneg_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ -g x := fun x hx ↦ by
    have ht := ceT_mem_Icc hx
    have hq1 : 0 < q1n (ceT x) := by dsimp only [q1n]; nlinarith [ht.1, ht.2, sq_nonneg (ceT x)]
    have hq2 : 0 < q2b (ceT x) := by
      have hs0 : 0 ≤ 4 * ceT x := by linarith [ht.1]
      have hs1 : 0 ≤ 1 - 4 * ceT x := by linarith [ht.2]
      have hpart : (1 - 4 * ceT x) ^ 4 + 4 * (4 * ceT x) * (1 - 4 * ceT x) ^ 3 +
          6 * (4 * ceT x) ^ 2 * (1 - 4 * ceT x) ^ 2 +
          4 * (4 * ceT x) ^ 3 * (1 - 4 * ceT x) + (4 * ceT x) ^ 4 = 1 := by ring
      have hge : 2747 / 19456 ≤ q2b (ceT x) := by
        dsimp only [q2b]
        nlinarith [pow_nonneg hs1 4, mul_nonneg hs0 (pow_nonneg hs1 3),
          mul_nonneg (pow_nonneg hs0 2) (pow_nonneg hs1 2),
          mul_nonneg (pow_nonneg hs0 3) hs1, pow_nonneg hs0 4, hpart]
      linarith
    have hnum_np : (ceV x - C_lo * ceMu ceCLo x) *
        ((1 / 2 + 9 * ceT x) * ceU ceCLo x - ceMu ceCLo x * ceV x) ≤ 0 := by
      rw [hid x]
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (sq_nonneg _) hq1.le) hq2.le)
    have hmu_pos : 0 < ceMu ceCLo x := by linarith [ceMu_ge_quarter hc_mem hx]
    dsimp only [g]
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hnum_np hmu_pos.le)
  have hneg_pos0 : 0 < -g 0 := by
    have h0 : -g 0 = ((1 / 8 : ℝ) ^ 2 * q1n 0 * q2b 0) / ceMu ceCLo 0 := by
      dsimp only [g]
      have h := hid 0
      simp only [ceT, zero_mul, zero_sub] at h ⊢
      rw [h]; ring
    rw [h0]
    have hq10 : 0 < q1n 0 := by dsimp only [q1n]; norm_num
    have hq20 : 0 < q2b 0 := by dsimp only [q2b]; norm_num
    have hmu0 : 0 < ceMu ceCLo 0 :=
      by linarith [ceMu_ge_quarter hc_mem (left_mem_Icc.mpr zero_le_one)]
    exact div_pos (mul_pos (mul_pos (by norm_num) hq10) hq20) hmu0
  have hpos_int : 0 < ∫ x in Icc (0 : ℝ) 1, -g x :=
    setIntegral_pos_of_continuousOn_nonneg_of_pos hg_cont.neg hneg_nn
      (left_mem_Icc.mpr zero_le_one) hneg_pos0
  rw [integral_neg] at hpos_int
  have hfeq : ceF ceCLo = ∫ x in Icc (0 : ℝ) 1, g x := ceF_eq_shifted hc_mem C_lo
  linarith

private lemma ceF_cHi_pos : 0 < ceF ceCHi := by
  have hc_mem : ceCHi ∈ Icc ceCLo ceCHi := ⟨by dsimp only [ceCLo, ceCHi]; norm_num, le_rfl⟩
  let C_hi : ℝ := 15375 / 28888
  let q1n : ℝ → ℝ := fun t ↦ 61273 / 14444 - 16983 / 14444 * t + 107625 / 3611 * t ^ 2
  let q2n : ℝ → ℝ := fun t ↦ 269 / 250 + 2731 / 50 * t ^ 2 + 531 / 10 * t ^ 3 + 33 * t ^ 4
  let g : ℝ → ℝ := fun x ↦
    ((ceV x - C_hi * ceMu ceCHi x) *
      ((1 / 2 + 9 * ceT x) * ceU ceCHi x - ceMu ceCHi x * ceV x)) / ceMu ceCHi x
  have hid : ∀ x : ℝ,
      (ceV x - C_hi * ceMu ceCHi x) *
          ((1 / 2 + 9 * ceT x) * ceU ceCHi x - ceMu ceCHi x * ceV x) =
        (ceT x - 1 / 5) ^ 2 * q1n (ceT x) * q2n (ceT x) := fun x ↦ by
    dsimp only [ceV, ceU, ceMu, ceCHi, C_hi, q1n, q2n]
    ring
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have hnum : Continuous fun x ↦
        (ceV x - C_hi * ceMu ceCHi x) *
          ((1 / 2 + 9 * ceT x) * ceU ceCHi x - ceMu ceCHi x * ceV x) :=
      (ceV_contDiff.continuous.sub (continuous_const.mul (ceMu_contDiff ceCHi).continuous)).mul
        (((continuous_const.add (continuous_const.mul ceT_contDiff.continuous)).mul
          (ceU_contDiff ceCHi).continuous).sub
          ((ceMu_contDiff ceCHi).continuous.mul ceV_contDiff.continuous))
    exact hnum.continuousOn.div (ceMu_contDiff ceCHi).continuous.continuousOn fun x hx ↦
      by linarith [ceMu_ge_quarter hc_mem hx]
  have hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x := fun x hx ↦ by
    have ht := ceT_mem_Icc hx
    have hq1 : 0 < q1n (ceT x) := by dsimp only [q1n]; nlinarith [ht.1, ht.2, sq_nonneg (ceT x)]
    have hq2 : 0 < q2n (ceT x) := by
      dsimp only [q2n]
      have ht2 : 0 ≤ ceT x ^ 2 := sq_nonneg _
      have ht3 : 0 ≤ ceT x ^ 3 := pow_nonneg ht.1 3
      have ht4 : 0 ≤ ceT x ^ 4 := pow_nonneg ht.1 4
      linarith
    have hmu_pos : 0 < ceMu ceCHi x := by linarith [ceMu_ge_quarter hc_mem hx]
    dsimp only [g]
    rw [hid x]
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hq1.le) hq2.le) hmu_pos.le
  have hpos0 : 0 < g 0 := by
    have h0 : g 0 = ((1 / 5 : ℝ) ^ 2 * q1n 0 * q2n 0) / ceMu ceCHi 0 := by
      dsimp only [g]
      have h := hid 0
      simp only [ceT, zero_mul, zero_sub] at h ⊢
      rw [h]; ring
    rw [h0]
    have hq10 : 0 < q1n 0 := by dsimp only [q1n]; norm_num
    have hq20 : 0 < q2n 0 := by dsimp only [q2n]; norm_num
    have hmu0 : 0 < ceMu ceCHi 0 :=
      by linarith [ceMu_ge_quarter hc_mem (left_mem_Icc.mpr zero_le_one)]
    exact div_pos (mul_pos (mul_pos (by norm_num) hq10) hq20) hmu0
  rw [ceF_eq_shifted hc_mem C_hi]
  exact setIntegral_pos_of_continuousOn_nonneg_of_pos hg_cont hnn (left_mem_Icc.mpr zero_le_one)
    hpos0

private lemma ceF_continuousOn : ContinuousOn ceF (Icc ceCLo ceCHi) := by
  let G : ℝ × ℝ → ℝ := fun z ↦ (cePt z.2 / ceP z.1 z.2 - 1) * ceV z.2 ^ 2
  have hG_cont : ContinuousOn G (Icc ceCLo ceCHi ×ˢ Icc (0 : ℝ) 1) := by
    have ht_cd : Continuous (fun z : ℝ × ℝ ↦ ceT z.2) :=
      ceT_contDiff.continuous.comp continuous_snd
    have hv_cd : Continuous (fun z : ℝ × ℝ ↦ ceV z.2) :=
      ceV_contDiff.continuous.comp continuous_snd
    have hpt_cd : Continuous (fun z : ℝ × ℝ ↦ cePt z.2) :=
      cePt_contDiff_and_lb.1.continuous.comp continuous_snd
    have hu_cd : Continuous (fun z : ℝ × ℝ ↦ ceU z.1 z.2) :=
      ((continuous_const.add ht_cd).add (continuous_fst.mul (ht_cd.pow 2))).add (ht_cd.pow 4)
    have hmu_cd : Continuous (fun z : ℝ × ℝ ↦ ceMu z.1 z.2) :=
      (((continuous_const.mul (continuous_const.sub continuous_fst)).add
        ((continuous_const.mul continuous_fst).mul ht_cd)).sub
        (continuous_const.mul (ht_cd.pow 2))).add (continuous_const.mul (ht_cd.pow 3))
    have hp_cont : ContinuousOn (fun z : ℝ × ℝ ↦ ceP z.1 z.2)
        (Icc ceCLo ceCHi ×ˢ Icc (0 : ℝ) 1) :=
      hmu_cd.continuousOn.div hu_cd.continuousOn fun z hz ↦ by
        have hc_half : 1 / 2 ≤ z.1 := le_trans (by dsimp only [ceCLo]; norm_num) hz.1.1
        linarith [ceU_ge_half hc_half z.2]
    have hp_ne : ∀ z ∈ Icc ceCLo ceCHi ×ˢ Icc (0 : ℝ) 1, ceP z.1 z.2 ≠ 0 := fun z hz ↦
      by linarith [(ceP_contDiff_and_lb hz.1).2 z.2 hz.2]
    exact (((hpt_cd.continuousOn.div hp_cont hp_ne).sub continuousOn_const).mul
      (hv_cd.continuousOn.pow 2))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG_cont
  refine continuousOn_of_dominated (F := fun c x ↦ G (c, x)) (bound := fun _ ↦ M) ?_ ?_
    (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)) ?_
  · intro c hc
    have hsec : ContinuousOn (fun x ↦ G (c, x)) (Icc 0 1) :=
      hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨hc, hx⟩
    exact hsec.aestronglyMeasurable measurableSet_Icc
  · intro c hc
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun x hx ↦ hM (c, x) ⟨hc, hx⟩
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun x hx ↦
      hG_cont.comp (continuousOn_id.prodMk continuousOn_const) fun c hc ↦ ⟨hc, hx⟩

end CounterexampleHelpers

/-- **Explicit `C^∞` counterexample to the literal unweighted Theorem 2.2**: at
`(α, β) = (3π/4, π/4)` (`offZeroCurveCond`), there exist smooth positive densities `p, pt`
with `λ₀(p) = λ₀(pt) * (∫ (pt/p) φ̃₀^2) / (∫ φ̃₀^2)` while `¬ (p =ᵐ (λ̃₀ / λ₀) * pt)`. -/
theorem counterexample_theorem_2_2_unweighted :
    ∃ (p pt : ℝ → ℝ) (α β c_p c_pt : ℝ),
      offZeroCurveCond α β ∧
      0 < c_p ∧ (∀ x ∈ Icc (0 : ℝ) 1, c_p ≤ p x) ∧
      0 < c_pt ∧ (∀ x ∈ Icc (0 : ℝ) 1, c_pt ≤ pt x) ∧
      IntegrableOn p (Icc 0 1) ∧ IntegrableOn pt (Icc 0 1) ∧
      ContDiff ℝ ⊤ p ∧ ContDiff ℝ ⊤ pt ∧
      stringEigenvalue p α β 0 =
        stringEigenvalue pt α β 0 *
          (∫ x in Icc (0 : ℝ) 1, (pt x / p x) * stringEigenfun pt α β 0 x ^ 2) /
          (∫ x in Icc (0 : ℝ) 1, stringEigenfun pt α β 0 x ^ 2) ∧
      ¬ (p =ᵐ[volume.restrict (Icc 0 1)]
        fun x ↦ (stringEigenvalue pt α β 0 / stringEigenvalue p α β 0) * pt x) := by
  have hlo_le_hi : ceCLo ≤ ceCHi := by dsimp only [ceCLo, ceCHi]; norm_num
  have hzero_mem : (0 : ℝ) ∈ Icc (ceF ceCLo) (ceF ceCHi) :=
    ⟨ceF_cLo_neg.le, ceF_cHi_pos.le⟩
  obtain ⟨c, hc_mem, hc_zero⟩ := intermediate_value_Icc hlo_le_hi ceF_continuousOn hzero_mem
  obtain ⟨hpt_cd, hpt_lb⟩ := cePt_contDiff_and_lb
  obtain ⟨hp_cd, hp_lb⟩ := ceP_contDiff_and_lb hc_mem
  obtain ⟨hsol_v, hbc_v, heig_pt⟩ := cePt_sol_and_eig
  have heig_p := ceP_eig hc_mem
  have hpt_int : IntegrableOn cePt (Icc 0 1) := hpt_cd.continuous.continuousOn.integrableOn_Icc
  have hp_int : IntegrableOn (ceP c) (Icc 0 1) := hp_cd.continuous.continuousOn.integrableOn_Icc
  have hpt_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (1 / 4 : ℝ) ≤ cePt t :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hpt_lb)
  have hp_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (1 / 8 : ℝ) ≤ ceP c t :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hp_lb)
  refine ⟨ceP c, cePt, 3 * Real.pi / 4, Real.pi / 4, 1 / 8, 1 / 4, ceAlphaBeta_off,
    by norm_num, hp_lb, by norm_num, hpt_lb, hp_int, hpt_int, hp_cd, hpt_cd, ?_, ?_⟩
  · have hsol_v' : ODE.IsWeightedSLSolOn cePt 0
        (ODE.slSeparatedEigenvalue cePt 0 (3 * Real.pi / 4) (Real.pi / 4) 0 1 0)
        0 1 ceV ceV' := by
      rwa [← stringEigenvalue_def, heig_pt]
    obtain ⟨k, hk_eq, _⟩ := ODE.eqOn_const_mul_slSeparatedEigenfun (n := 0)
      (γ := 3 * Real.pi / 4) (δ := Real.pi / 4) zero_lt_one (by norm_num) hpt_ae hsol_v' hbc_v.1
    have hk_ne : k ≠ 0 := by
      intro hk0
      have hv0 := hk_eq (left_mem_Icc.mpr zero_le_one)
      simp only [ceV, ceT, hk0, zero_mul] at hv0
      norm_num at hv0
    let φ₀ := stringEigenfun cePt (3 * Real.pi / 4) (Real.pi / 4) 0
    have hF_k : ceF c = k ^ 2 * ∫ x in Icc (0 : ℝ) 1, (cePt x / ceP c x - 1) * φ₀ x ^ 2 := by
      have hcongr : ceF c =
          ∫ x in Icc (0 : ℝ) 1, k ^ 2 * ((cePt x / ceP c x - 1) * φ₀ x ^ 2) := by
        refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
        rw [hk_eq hx]; simp only [φ₀, stringEigenfun_def]; ring
      rw [hcongr, integral_const_mul]
    have hint_diff0 : ∫ x in Icc (0 : ℝ) 1, (cePt x / ceP c x - 1) * φ₀ x ^ 2 = 0 := by
      rw [hc_zero] at hF_k
      exact (mul_eq_zero.mp hF_k.symm).resolve_left (pow_ne_zero 2 hk_ne)
    have hφ_cont : ContinuousOn φ₀ (Icc 0 1) :=
      (isWeightedSLSolOn_stringEigenfun hpt_int).continuousOn_left
    have hrat_int : IntegrableOn (fun x ↦ cePt x / ceP c x * φ₀ x ^ 2) (Icc 0 1) :=
      integrableOn_mul_continuousOn_Icc_str (div_integrableOn_of_ae_lb hp_int hpt_int
        (by norm_num) hp_ae) (hφ_cont.pow 2)
    have hsq_int : IntegrableOn (fun x ↦ φ₀ x ^ 2) (Icc 0 1) :=
      (hφ_cont.pow 2).integrableOn_Icc
    have hrew : (fun x ↦ (cePt x / ceP c x - 1) * φ₀ x ^ 2) =
        fun x ↦ cePt x / ceP c x * φ₀ x ^ 2 - φ₀ x ^ 2 := by
      ext x; ring
    rw [hrew, integral_sub hrat_int hsq_int, sub_eq_zero] at hint_diff0
    have hsq_pos : 0 < ∫ x in Icc (0 : ℝ) 1, φ₀ x ^ 2 :=
      setIntegral_stringEigenfun_sq_pos hpt_int (by norm_num) hpt_ae
    rw [heig_p, heig_pt, one_mul, hint_diff0, div_self hsq_pos.ne']
  · intro hae
    have hae' : ceP c =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] cePt := by
      filter_upwards [hae] with x hx
      simpa only [heig_pt, heig_p, div_one, one_mul] using hx
    have heq_on := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae'
      hp_cd.continuous.continuousOn hpt_cd.continuous.continuousOn
    have h0 := heq_on (left_mem_Icc.mpr zero_le_one)
    have hc_eq : c = 3 / 4 := by
      dsimp only [ceP, ceMu, ceU, cePt, ceV, ceT] at h0
      norm_num at h0
      linarith
    have hhalf := heq_on (x := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hc_eq] at hhalf
    dsimp only [ceP, ceMu, ceU, cePt, ceV, ceT] at hhalf
    norm_num at hhalf

end Theorem22AndCounterexample

/-! ### 3. Remark 1, Example 1, Theorem 2.3, and Remark 2 -/

section Remark1Example1Theorem23

/-- **Remark 1**: on the zero curve `zeroCurveCond α β`, `λ₀(p, α, β) = 0` for every positive
density `p`, so first-eigenvalue uniqueness fails: `p₁ ≡ 1` and `p₂ ≡ 2` satisfy
`λ₀(p₁) = λ₀(p₂) = 0 = λ₀(p₂) * max (p₂ / p₁) = λ₀(p₂) * min (p₂ / p₁)` yet `p₁ ≠ᵐ p₂`. -/
theorem remark_1_nonuniqueness {α β : ℝ} (hcurve : zeroCurveCond α β) :
    ∃ p₁ p₂ : ℝ → ℝ,
      ContinuousOn p₁ (Icc 0 1) ∧ ContinuousOn p₂ (Icc 0 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (1 : ℝ) ≤ p₁ x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (1 : ℝ) ≤ p₂ x) ∧
      stringEigenvalue p₁ α β 0 = 0 ∧
      stringEigenvalue p₂ α β 0 = 0 ∧
      stringEigenvalue p₁ α β 0 =
        stringEigenvalue p₂ α β 0 * sSup ((fun x ↦ p₂ x / p₁ x) '' Icc 0 1) ∧
      stringEigenvalue p₁ α β 0 =
        stringEigenvalue p₂ α β 0 * sInf ((fun x ↦ p₂ x / p₁ x) '' Icc 0 1) ∧
      ¬ (p₁ =ᵐ[volume.restrict (Icc 0 1)] p₂) := by
  let p₁ : ℝ → ℝ := fun _ ↦ 1
  let p₂ : ℝ → ℝ := fun _ ↦ 2
  have h1_int : IntegrableOn p₁ (Icc 0 1) := integrableOn_const (hs := measure_Icc_lt_top.ne)
  have h2_int : IntegrableOn p₂ (Icc 0 1) := integrableOn_const (hs := measure_Icc_lt_top.ne)
  have h1_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (1 : ℝ) ≤ p₁ t :=
    Eventually.of_forall fun _ ↦ le_rfl
  have h2_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (1 : ℝ) ≤ p₂ t :=
    Eventually.of_forall fun _ ↦ by norm_num
  have hl1 : stringEigenvalue p₁ α β 0 = 0 :=
    stringEigenvalue_zero_of_zeroCurveCond h1_int zero_lt_one h1_ae hcurve
  have hl2 : stringEigenvalue p₂ α β 0 = 0 :=
    stringEigenvalue_zero_of_zeroCurveCond h2_int zero_lt_one h2_ae hcurve
  refine ⟨p₁, p₂, continuousOn_const, continuousOn_const, fun _ _ ↦ le_rfl,
    fun _ _ ↦ by norm_num, hl1, hl2, ?_, ?_, ?_⟩
  · rw [hl1, hl2, zero_mul]
  · rw [hl1, hl2, zero_mul]
  · intro hae
    have heq := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae
      continuousOn_const continuousOn_const
    have h0 := heq (left_mem_Icc.mpr zero_le_one)
    norm_num [p₁, p₂] at h0

private lemma offZeroCurveCond_dirichlet : offZeroCurveCond Real.pi 0 := by
  rw [offZeroCurveCond_iff]
  refine ⟨⟨Real.pi_pos, le_rfl⟩, ⟨le_rfl, Real.pi_pos⟩, fun _ _ ↦ ?_⟩
  simp only [Real.cos_pi, Real.cos_zero, sub_zero, Real.sin_pi]
  norm_num

/-- **Example 1, Corollary 1**: for Dirichlet boundary conditions `(π, 0)`, if `p` is continuous
and bounded below by `0 < c_p` on `[0, 1]` and `λ₀(p, π, 0) = π^2 * max_{[0,1]} p⁻¹`, then
`p x = π^2 / λ₀(p, π, 0)` on `[0, 1]`. -/
theorem example_1_corollary_1 {p : ℝ → ℝ} {c_p : ℝ}
    (hp : ContinuousOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ x ∈ Icc (0 : ℝ) 1, c_p ≤ p x)
    (heq : stringEigenvalue p Real.pi 0 0 =
      Real.pi ^ 2 * sSup ((fun x ↦ (p x)⁻¹) '' Icc 0 1)) :
    EqOn p (fun _ ↦ Real.pi ^ 2 / stringEigenvalue p Real.pi 0 0) (Icc 0 1) := by
  have hext : stringEigenvalue p Real.pi 0 0 =
      stringEigenvalue (1 : ℝ → ℝ) Real.pi 0 0 *
        sSup ((fun x ↦ (1 : ℝ → ℝ) x / p x) '' Icc 0 1) := by
    rw [stringEigenvalue_one_dirichlet_zero]
    simpa only [Pi.one_apply, one_div] using heq
  have hres := theorem_2_1 hp continuousOn_const hc_p hp_lb zero_lt_one (fun _ _ ↦ le_rfl)
    offZeroCurveCond_dirichlet (Or.inl hext)
  simpa only [show (fun _ : ℝ ↦ (1 : ℝ)) = (1 : ℝ → ℝ) from rfl,
    stringEigenvalue_one_dirichlet_zero, Pi.one_apply, mul_one] using hres

/-- **Example 1, Corollary 2 (`L¹` form)**: for Dirichlet boundary conditions `(π, 0)`, if
`0 < c_p ≤ᵐ p` on `[0, 1]` and `λ₀(p, π, 0) = 2 π^2 ∫₀¹ p(x)⁻¹ sin²(π x) dx`, then
`p =ᵐ π^2 / λ₀(p, π, 0)` on `[0, 1]`. -/
theorem example_1_corollary_2 {p : ℝ → ℝ} {c_p : ℝ}
    (hp : IntegrableOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t)
    (heq : stringEigenvalue p Real.pi 0 0 =
      2 * Real.pi ^ 2 * ∫ x in Icc (0 : ℝ) 1, (p x)⁻¹ * Real.sin (Real.pi * x) ^ 2) :
    p =ᵐ[volume.restrict (Icc 0 1)]
      fun _ ↦ Real.pi ^ 2 / stringEigenvalue p Real.pi 0 0 := by
  have h1_int : IntegrableOn (1 : ℝ → ℝ) (Icc 0 1) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have h1_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (1 : ℝ) ≤ (1 : ℝ → ℝ) t :=
    Eventually.of_forall fun _ ↦ le_rfl
  have hnorm : ∫ x in Icc (0 : ℝ) 1, stringEigenfun 1 Real.pi 0 0 x ^ 2 = 1 := by
    simpa only [Pi.one_apply, one_mul] using
      setIntegral_weight_mul_stringEigenfun_sq (α := Real.pi) (β := 0) (n := 0)
        h1_int zero_lt_one h1_ae
  have hint_eq : ∫ x in Icc (0 : ℝ) 1,
      ((1 : ℝ) / p x) * stringEigenfun 1 Real.pi 0 0 x ^ 2 =
      2 * ∫ x in Icc (0 : ℝ) 1, (p x)⁻¹ * Real.sin (Real.pi * x) ^ 2 := by
    have hcongr : ∫ x in Icc (0 : ℝ) 1,
        ((1 : ℝ) / p x) * stringEigenfun 1 Real.pi 0 0 x ^ 2 =
        ∫ x in Icc (0 : ℝ) 1, 2 * ((p x)⁻¹ * Real.sin (Real.pi * x) ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      rw [stringEigenfun_one_dirichlet_zero_eq hx, mul_pow, Real.sq_sqrt zero_le_two, one_div]
      ring
    rw [hcongr, integral_const_mul]
  have heq_const : stringEigenvalue p Real.pi 0 0 =
      stringEigenvalue (fun _ ↦ (1 : ℝ)) Real.pi 0 0 *
        (∫ x in Icc (0 : ℝ) 1, ((1 : ℝ) / p x) *
          stringEigenfun (fun _ ↦ (1 : ℝ)) Real.pi 0 0 x ^ 2) /
        ∫ x in Icc (0 : ℝ) 1, stringEigenfun (fun _ ↦ (1 : ℝ)) Real.pi 0 0 x ^ 2 := by
    have hfun1 : (fun _ : ℝ ↦ (1 : ℝ)) = (1 : ℝ → ℝ) := rfl
    rw [hfun1, stringEigenvalue_one_dirichlet_zero, hnorm, div_one, hint_eq]
    linear_combination heq
  have hlam_pos : 0 < stringEigenvalue (fun _ ↦ (1 : ℝ)) Real.pi 0 0 := by
    change 0 < stringEigenvalue 1 Real.pi 0 0
    rw [stringEigenvalue_one_dirichlet_zero]
    exact sq_pos_of_pos Real.pi_pos
  have hae := theorem_2_2_const_ref_stringEigenfun hp hc_p hp_lb zero_lt_one
    ⟨Real.pi_pos, le_rfl⟩ ⟨le_rfl, Real.pi_pos⟩ hlam_pos heq_const
  simpa only [show (fun _ : ℝ ↦ (1 : ℝ)) = (1 : ℝ → ℝ) from rfl,
    stringEigenvalue_one_dirichlet_zero, mul_one] using hae

/-- Continuous-density pointwise corollary of `example_1_corollary_2`. -/
theorem example_1_corollary_2_continuousOn {p : ℝ → ℝ} {c_p : ℝ}
    (hp : ContinuousOn p (Icc 0 1)) (hc_p : 0 < c_p)
    (hp_lb : ∀ x ∈ Icc (0 : ℝ) 1, c_p ≤ p x)
    (heq : stringEigenvalue p Real.pi 0 0 =
      2 * Real.pi ^ 2 * ∫ x in Icc (0 : ℝ) 1, (p x)⁻¹ * Real.sin (Real.pi * x) ^ 2) :
    EqOn p (fun _ ↦ Real.pi ^ 2 / stringEigenvalue p Real.pi 0 0) (Icc 0 1) := by
  have hp_ae : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hp_lb)
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one
    (example_1_corollary_2 hp.integrableOn_Icc hc_p hp_ae heq) hp continuousOn_const

private lemma ae_eq_of_stringEigenvalue_nth_rayleigh_const_sign {p pt : ℝ → ℝ} {α β c_p c_pt : ℝ}
    {n : ℕ}
    (hp : IntegrableOn p (Icc 0 1)) (hpt : IntegrableOn pt (Icc 0 1))
    (hc_p : 0 < c_p) (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t)
    (hc_pt : 0 < c_pt) (hpt_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_pt ≤ pt t)
    (hne_lam : stringEigenvalue p α β n ≠ 0)
    (hray : stringEigenvalue p α β n =
      stringEigenvalue pt α β n *
        (∫ x in Icc (0 : ℝ) 1, (pt x / p x) * stringEigenfun pt α β n x ^ 2) /
        ∫ x in Icc (0 : ℝ) 1, stringEigenfun pt α β n x ^ 2)
    (hsign :
      (∀ᵐ x ∂volume.restrict (Icc 0 1),
        pt x / p x ≤ stringEigenvalue p α β n / stringEigenvalue pt α β n) ∨
      (∀ᵐ x ∂volume.restrict (Icc 0 1),
        stringEigenvalue p α β n / stringEigenvalue pt α β n ≤ pt x / p x)) :
    p =ᵐ[volume.restrict (Icc 0 1)]
      fun x ↦ (stringEigenvalue pt α β n / stringEigenvalue p α β n) * pt x := by
  have hα : α ∈ Ioc 0 Real.pi := (stringEigenvalue_ne_zero_mem_bc hne_lam).1
  have hlamt_ne : stringEigenvalue pt α β n ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_div] at hray
    exact hne_lam hray
  let φ := stringEigenfun pt α β n
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    (isWeightedSLSolOn_stringEigenfun hpt).continuousOn_left
  have hD_pos : 0 < ∫ x in Icc (0 : ℝ) 1, φ x ^ 2 :=
    setIntegral_stringEigenfun_sq_pos hpt hc_pt hpt_lb
  have hrat_int : IntegrableOn (fun x ↦ (pt x / p x) * φ x ^ 2) (Icc 0 1) :=
    integrableOn_mul_continuousOn_Icc_str (div_integrableOn_of_ae_lb hp hpt hc_p hp_lb)
      (hφ_cont.pow 2)
  have hsq_int : IntegrableOn (fun x ↦ φ x ^ 2) (Icc 0 1) := (hφ_cont.pow 2).integrableOn_Icc
  have hmul_eq : stringEigenvalue p α β n * ∫ x in Icc (0 : ℝ) 1, φ x ^ 2 =
      stringEigenvalue pt α β n * ∫ x in Icc (0 : ℝ) 1, (pt x / p x) * φ x ^ 2 :=
    (eq_div_iff hD_pos.ne').mp hray
  have hint0 : ∫ x in Icc (0 : ℝ) 1,
      (stringEigenvalue p α β n - stringEigenvalue pt α β n * (pt x / p x)) * φ x ^ 2 = 0 := by
    have hpt_rew : ∀ x,
        (stringEigenvalue p α β n - stringEigenvalue pt α β n * (pt x / p x)) * φ x ^ 2 =
        stringEigenvalue p α β n * φ x ^ 2 -
          stringEigenvalue pt α β n * ((pt x / p x) * φ x ^ 2) := fun _ ↦ by ring
    simp_rw [hpt_rew]
    rw [integral_sub (hsq_int.const_mul _) (hrat_int.const_mul _),
      integral_const_mul, integral_const_mul, hmul_eq, sub_self]
  have hf_int : IntegrableOn
      (fun x ↦ (stringEigenvalue p α β n - stringEigenvalue pt α β n * (pt x / p x)) * φ x ^ 2)
      (Icc 0 1) := by
    have hpt_rew : (fun x ↦
        (stringEigenvalue p α β n - stringEigenvalue pt α β n * (pt x / p x)) * φ x ^ 2) =
        fun x ↦ stringEigenvalue p α β n * φ x ^ 2 -
          stringEigenvalue pt α β n * ((pt x / p x) * φ x ^ 2) := funext fun _ ↦ by ring
    rw [hpt_rew]
    exact (hsq_int.const_mul _).sub (hrat_int.const_mul _)
  have hae_prod0 : (fun x ↦
      (stringEigenvalue p α β n - stringEigenvalue pt α β n * (pt x / p x)) * φ x ^ 2)
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
    have hconst_sign :
        (∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
          0 ≤ (stringEigenvalue p α β n - stringEigenvalue pt α β n * (pt x / p x)) *
            φ x ^ 2) ∨
        (∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
          0 ≤ -((stringEigenvalue p α β n - stringEigenvalue pt α β n * (pt x / p x)) *
            φ x ^ 2)) := by
      rcases hsign with hle | hge
      · rcases le_total 0 (stringEigenvalue pt α β n) with hpos | hneg
        · left
          filter_upwards [hle] with x hx
          have hm := mul_le_mul_of_nonneg_left hx hpos
          rw [mul_div_cancel₀ _ hlamt_ne] at hm
          exact mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg _)
        · right
          filter_upwards [hle] with x hx
          have hm := mul_le_mul_of_nonpos_left hx hneg
          rw [mul_div_cancel₀ _ hlamt_ne] at hm
          have h1 : 0 ≤ stringEigenvalue pt α β n * (pt x / p x) - stringEigenvalue p α β n :=
            sub_nonneg.mpr hm
          have h2 := mul_nonneg h1 (sq_nonneg (φ x))
          linarith
      · rcases le_total 0 (stringEigenvalue pt α β n) with hpos | hneg
        · right
          filter_upwards [hge] with x hx
          have hm := mul_le_mul_of_nonneg_left hx hpos
          rw [mul_div_cancel₀ _ hlamt_ne] at hm
          have h1 : 0 ≤ stringEigenvalue pt α β n * (pt x / p x) - stringEigenvalue p α β n :=
            sub_nonneg.mpr hm
          have h2 := mul_nonneg h1 (sq_nonneg (φ x))
          linarith
        · left
          filter_upwards [hge] with x hx
          have hm := mul_le_mul_of_nonpos_left hx hneg
          rw [mul_div_cancel₀ _ hlamt_ne] at hm
          exact mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg _)
    rcases hconst_sign with hnn | hnp
    · exact (integral_eq_zero_iff_of_nonneg_ae hnn hf_int).mp hint0
    · have hint_neg0 : ∫ x in Icc (0 : ℝ) 1,
          -((stringEigenvalue p α β n - stringEigenvalue pt α β n * (pt x / p x)) * φ x ^ 2) =
          0 := by rw [integral_neg, hint0, neg_zero]
      have hneg_ae := (integral_eq_zero_iff_of_nonneg_ae hnp hf_int.neg).mp hint_neg0
      filter_upwards [hneg_ae] with x hx
      exact neg_eq_zero.mp hx
  have hφ_ae_ne : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), φ x ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
    have heq_set : {a | ¬ (a ∈ Icc (0 : ℝ) 1 → φ a ≠ 0)} =
        {x ∈ Icc (0 : ℝ) 1 | φ x = 0} := by
      ext x; simp [and_assoc]
    rw [heq_set]
    exact measure_setOf_stringEigenfun_eq_zero hpt hc_pt hpt_lb hα
  filter_upwards [hae_prod0, hφ_ae_ne, hp_lb] with x hx_prod hx_φ hpx
  have hx_diff : stringEigenvalue p α β n - stringEigenvalue pt α β n * (pt x / p x) = 0 :=
    (mul_eq_zero.mp hx_prod).resolve_right (pow_ne_zero 2 hx_φ)
  have hpx_ne : p x ≠ 0 := (hc_p.trans_le hpx).ne'
  have hmul : stringEigenvalue p α β n * p x = stringEigenvalue pt α β n * pt x := by
    have h1 : stringEigenvalue p α β n = stringEigenvalue pt α β n * (pt x / p x) :=
      sub_eq_zero.mp hx_diff
    calc stringEigenvalue p α β n * p x
        = stringEigenvalue pt α β n * (pt x / p x) * p x := by rw [← h1]
      _ = stringEigenvalue pt α β n * pt x := by field_simp [hpx_ne]
  field_simp [hne_lam]
  linarith

/-- **Theorem 2.3 (`EReal` essential-supremum `L¹` form)**: for any mode `n : ℕ` with
`λ_n(p) ≠ 0`, if `λ_n = λ̃_n * (∫ (pt / p) φ̃_n^2) / (∫ φ̃_n^2)` and
`λ_n / λ̃_n = essSup (pt / p)` on `Icc 0 1`, then `p =ᵐ (λ̃_n / λ_n) * pt`. -/
theorem theorem_2_3_ae {p pt : ℝ → ℝ} {α β c_p c_pt : ℝ} {n : ℕ}
    (hp : IntegrableOn p (Icc 0 1)) (hpt : IntegrableOn pt (Icc 0 1))
    (hc_p : 0 < c_p) (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t)
    (hc_pt : 0 < c_pt) (hpt_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_pt ≤ pt t)
    (hne_lam : stringEigenvalue p α β n ≠ 0)
    (hray : stringEigenvalue p α β n =
      stringEigenvalue pt α β n *
        (∫ x in Icc (0 : ℝ) 1, (pt x / p x) * stringEigenfun pt α β n x ^ 2) /
        ∫ x in Icc (0 : ℝ) 1, stringEigenfun pt α β n x ^ 2)
    (hext : ((stringEigenvalue p α β n / stringEigenvalue pt α β n : ℝ) : EReal) =
      essSup (fun x ↦ (pt x / p x : EReal)) (volume.restrict (Icc 0 1))) :
    p =ᵐ[volume.restrict (Icc 0 1)]
      fun x ↦ (stringEigenvalue pt α β n / stringEigenvalue p α β n) * pt x := by
  have hae : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
      pt x / p x ≤ stringEigenvalue p α β n / stringEigenvalue pt α β n :=
    (hext ▸ ae_le_essSup).mono fun _ hx ↦ EReal.coe_le_coe_iff.mp hx
  exact ae_eq_of_stringEigenvalue_nth_rayleigh_const_sign hp hpt hc_p hp_lb hc_pt hpt_lb hne_lam
    hray (Or.inl hae)

/-- **Theorem 2.3 (continuous densities, pointwise `EqOn`)**: for any mode `n : ℕ` with
`λ_n(p) ≠ 0`, if `λ_n = λ̃_n * (∫ (pt / p) φ̃_n^2) / (∫ φ̃_n^2)` and
`λ_n = λ̃_n * max_{[0,1]} (pt / p)`, then `p x = (λ̃_n / λ_n) * pt x` on `[0, 1]`. -/
theorem theorem_2_3 {p pt : ℝ → ℝ} {α β c_p c_pt : ℝ} {n : ℕ}
    (hp : ContinuousOn p (Icc 0 1)) (hpt : ContinuousOn pt (Icc 0 1))
    (hc_p : 0 < c_p) (hp_lb : ∀ x ∈ Icc (0 : ℝ) 1, c_p ≤ p x)
    (hc_pt : 0 < c_pt) (hpt_lb : ∀ x ∈ Icc (0 : ℝ) 1, c_pt ≤ pt x)
    (hne_lam : stringEigenvalue p α β n ≠ 0)
    (hray : stringEigenvalue p α β n =
      stringEigenvalue pt α β n *
        (∫ x in Icc (0 : ℝ) 1, (pt x / p x) * stringEigenfun pt α β n x ^ 2) /
        ∫ x in Icc (0 : ℝ) 1, stringEigenfun pt α β n x ^ 2)
    (hext : stringEigenvalue p α β n =
      stringEigenvalue pt α β n * sSup ((fun x ↦ pt x / p x) '' Icc 0 1)) :
    EqOn p (fun x ↦ (stringEigenvalue pt α β n / stringEigenvalue p α β n) * pt x) (Icc 0 1) := by
  have hp_ae : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hp_lb)
  have hpt_ae : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_pt ≤ pt t :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hpt_lb)
  have hlamt_ne : stringEigenvalue pt α β n ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hext
    exact hne_lam hext
  have hdiv_cont : ContinuousOn (fun x ↦ pt x / p x) (Icc 0 1) :=
    hpt.div hp fun x hx ↦ (hc_p.trans_le (hp_lb x hx)).ne'
  have hcomp : IsCompact ((fun x ↦ pt x / p x) '' Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn hdiv_cont
  have hsup_eq : sSup ((fun x ↦ pt x / p x) '' Icc 0 1) =
      stringEigenvalue p α β n / stringEigenvalue pt α β n :=
    (eq_div_iff_mul_eq hlamt_ne).mpr (by linarith)
  have hae_le : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
      pt x / p x ≤ stringEigenvalue p α β n / stringEigenvalue pt α β n := by
    rw [← hsup_eq, ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun x hx ↦ le_csSup hcomp.bddAbove ⟨x, hx, rfl⟩
  have hae := ae_eq_of_stringEigenvalue_nth_rayleigh_const_sign hp.integrableOn_Icc
    hpt.integrableOn_Icc hc_p hp_ae hc_pt hpt_ae hne_lam hray (Or.inl hae_le)
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae hp (continuousOn_const.mul hpt)

/-- **Remark 2 (`EReal` essential-infimum `L¹` form)**: replacing `essSup` with `essInf` in
`theorem_2_3_ae` likewise forces `p =ᵐ (λ̃_n / λ_n) * pt`. -/
theorem remark_2_min_ae {p pt : ℝ → ℝ} {α β c_p c_pt : ℝ} {n : ℕ}
    (hp : IntegrableOn p (Icc 0 1)) (hpt : IntegrableOn pt (Icc 0 1))
    (hc_p : 0 < c_p) (hp_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t)
    (hc_pt : 0 < c_pt) (hpt_lb : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_pt ≤ pt t)
    (hne_lam : stringEigenvalue p α β n ≠ 0)
    (hray : stringEigenvalue p α β n =
      stringEigenvalue pt α β n *
        (∫ x in Icc (0 : ℝ) 1, (pt x / p x) * stringEigenfun pt α β n x ^ 2) /
        ∫ x in Icc (0 : ℝ) 1, stringEigenfun pt α β n x ^ 2)
    (hext : ((stringEigenvalue p α β n / stringEigenvalue pt α β n : ℝ) : EReal) =
      essInf (fun x ↦ (pt x / p x : EReal)) (volume.restrict (Icc 0 1))) :
    p =ᵐ[volume.restrict (Icc 0 1)]
      fun x ↦ (stringEigenvalue pt α β n / stringEigenvalue p α β n) * pt x := by
  have hae : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
      stringEigenvalue p α β n / stringEigenvalue pt α β n ≤ pt x / p x :=
    (hext ▸ ae_essInf_le).mono fun _ hx ↦ EReal.coe_le_coe_iff.mp hx
  exact ae_eq_of_stringEigenvalue_nth_rayleigh_const_sign hp hpt hc_p hp_lb hc_pt hpt_lb hne_lam
    hray (Or.inr hae)

/-- **Remark 2 (continuous densities, pointwise `EqOn`)**: replacing `sSup` with `sInf` in
`theorem_2_3` likewise forces `p x = (λ̃_n / λ_n) * pt x` on `[0, 1]`. -/
theorem remark_2_min {p pt : ℝ → ℝ} {α β c_p c_pt : ℝ} {n : ℕ}
    (hp : ContinuousOn p (Icc 0 1)) (hpt : ContinuousOn pt (Icc 0 1))
    (hc_p : 0 < c_p) (hp_lb : ∀ x ∈ Icc (0 : ℝ) 1, c_p ≤ p x)
    (hc_pt : 0 < c_pt) (hpt_lb : ∀ x ∈ Icc (0 : ℝ) 1, c_pt ≤ pt x)
    (hne_lam : stringEigenvalue p α β n ≠ 0)
    (hray : stringEigenvalue p α β n =
      stringEigenvalue pt α β n *
        (∫ x in Icc (0 : ℝ) 1, (pt x / p x) * stringEigenfun pt α β n x ^ 2) /
        ∫ x in Icc (0 : ℝ) 1, stringEigenfun pt α β n x ^ 2)
    (hext : stringEigenvalue p α β n =
      stringEigenvalue pt α β n * sInf ((fun x ↦ pt x / p x) '' Icc 0 1)) :
    EqOn p (fun x ↦ (stringEigenvalue pt α β n / stringEigenvalue p α β n) * pt x) (Icc 0 1) := by
  have hp_ae : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_p ≤ p t :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hp_lb)
  have hpt_ae : ∀ᵐ t ∂volume.restrict (Icc 0 1), c_pt ≤ pt t :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hpt_lb)
  have hlamt_ne : stringEigenvalue pt α β n ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hext
    exact hne_lam hext
  have hdiv_cont : ContinuousOn (fun x ↦ pt x / p x) (Icc 0 1) :=
    hpt.div hp fun x hx ↦ (hc_p.trans_le (hp_lb x hx)).ne'
  have hcomp : IsCompact ((fun x ↦ pt x / p x) '' Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn hdiv_cont
  have hinf_eq : sInf ((fun x ↦ pt x / p x) '' Icc 0 1) =
      stringEigenvalue p α β n / stringEigenvalue pt α β n :=
    (eq_div_iff_mul_eq hlamt_ne).mpr (by linarith)
  have hae_ge : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
      stringEigenvalue p α β n / stringEigenvalue pt α β n ≤ pt x / p x := by
    rw [← hinf_eq, ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun x hx ↦ csInf_le hcomp.bddBelow ⟨x, hx, rfl⟩
  have hae := ae_eq_of_stringEigenvalue_nth_rayleigh_const_sign hp.integrableOn_Icc
    hpt.integrableOn_Icc hc_p hp_ae hc_pt hpt_ae hne_lam hray (Or.inr hae_ge)
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae hp (continuousOn_const.mul hpt)

end Remark1Example1Theorem23

end Papers.arxiv_2008_13035
