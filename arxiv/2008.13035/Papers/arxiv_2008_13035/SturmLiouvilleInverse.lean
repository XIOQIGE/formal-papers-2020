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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 1 Sturm–Liouville Inverse Theorems for `arXiv:2008.13035v1`

Formalizes the Section 1 inverse uniqueness theorems for `L(q, γ, δ)` on `(0, π)` cited in
*On Ambarzumyan-type Inverse Problems of Vibrating String Equations* (`arXiv:2008.13035v1`):

1. **Theorem 1.1 (Yurko 2013) ground-mode Rayleigh uniqueness** (`theorem_1_2_yurko`,
   `theorem_1_2_yurko_slEigenfun`), with repaired `q - q̃` sign and `(0, π)` inner product.
2. **Theorem 1.2 (Ashrafyan 2018) essential-extremum uniqueness** (`theorem_1_3_ashrafyan_ereal`,
   `theorem_1_3_ashrafyan`), with repaired `q - q̃` sign.
3. **Explicit `C^∞` counterexamples** (`counterexample_theorem_1_2_sign`,
   `counterexample_theorem_1_3_sign`) showing that the printed `\hat q = \tilde q - q` sign in
   Theorems 1.1 and 1.2 fails for smooth non-constant potentials.

## Main declarations

* `Papers.arxiv_2008_13035.theorem_1_2_yurko`,
  `Papers.arxiv_2008_13035.theorem_1_2_yurko_slEigenfun`,
  `Papers.arxiv_2008_13035.theorem_1_3_ashrafyan_ereal`,
  `Papers.arxiv_2008_13035.theorem_1_3_ashrafyan`,
  `Papers.arxiv_2008_13035.counterexample_theorem_1_2_sign`,
  `Papers.arxiv_2008_13035.counterexample_theorem_1_3_sign`.

## Source correspondence

* `On_Ambarzumyan_type_inverse.tex` (Section 1, Theorem 1.1 and Theorem 1.2, lines 80–100).
  See `README.md` (`## Formalization Notes`) for details on the sign and domain adjustments.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2008_13035

private lemma unitWeight_integrableOn_sl (a b : ℝ) : IntegrableOn (1 : ℝ → ℝ) (Icc a b) :=
  integrableOn_const (hs := measure_Icc_lt_top.ne)

private lemma unitWeight_ae_lb_sl (a b : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc a b), (1 : ℝ) ≤ (1 : ℝ → ℝ) t :=
  Eventually.of_forall fun _ ↦ le_rfl

private lemma zeroPot_integrableOn_sl (a b : ℝ) : IntegrableOn (0 : ℝ → ℝ) (Icc a b) :=
  integrableOn_zero

/-- **Theorem 1.1 (Yurko 2013, repaired sign `q - q̃` and domain `(0, π)`)**:
if any nontrivial ground eigenfunction `(φ̃₀, φ̃₀')` of `L(q̃, γ, δ)` at `μ̃₀` satisfies
`μ₀ - μ̃₀ = (∫ x in Icc 0 π, (q x - q̃ x) * φ̃₀ x ^ 2) / (∫ x in Icc 0 π, φ̃₀ x ^ 2)`,
then `q =ᵐ q̃ + (μ₀ - μ̃₀)` on `Icc 0 π`. -/
theorem theorem_1_2_yurko {q qt φt₀ φt₀' : ℝ → ℝ} {γ δ : ℝ}
    (hq : IntegrableOn q (Icc 0 Real.pi)) (hqt : IntegrableOn qt (Icc 0 Real.pi))
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi)
    (hsol : ODE.IsWeightedSLSolOn 1 qt (slEigenvalue qt γ δ 0) 0 Real.pi φt₀ φt₀')
    (hbc : ODE.HasSeparatedBC φt₀ φt₀' 0 Real.pi γ δ)
    (hne : ∃ x ∈ Icc 0 Real.pi, φt₀ x ≠ 0)
    (heq : slEigenvalue q γ δ 0 - slEigenvalue qt γ δ 0 =
      (∫ x in Icc 0 Real.pi, (q x - qt x) * φt₀ x ^ 2) /
        ∫ x in Icc 0 Real.pi, φt₀ x ^ 2) :
    q =ᵐ[volume.restrict (Icc 0 Real.pi)]
      fun x ↦ qt x + (slEigenvalue q γ δ 0 - slEigenvalue qt γ δ 0) := by
  have hsol' : ODE.IsWeightedSLSolOn 1 qt (ODE.slSeparatedEigenvalue 1 qt γ δ 0 Real.pi 0)
      0 Real.pi φt₀ φt₀' := by
    rwa [← slEigenvalue_def]
  obtain ⟨c, hφ_eq, _⟩ := ODE.eqOn_const_mul_slSeparatedEigenfun (n := 0) (γ := γ) (δ := δ)
    Real.pi_pos zero_lt_one (unitWeight_ae_lb_sl 0 Real.pi) hsol' hbc.1
  have hc_ne : c ≠ 0 := by
    intro hc0
    obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
    exact hx₀_ne (by simpa only [hc0, zero_mul] using hφ_eq hx₀)
  have hnorm : ∫ x in Icc 0 Real.pi, slEigenfun qt γ δ 0 x ^ 2 = 1 :=
    setIntegral_slEigenfun_sq hqt
  have hden : ∫ x in Icc 0 Real.pi, φt₀ x ^ 2 = c ^ 2 := by
    have hcongr : ∫ x in Icc 0 Real.pi, φt₀ x ^ 2 =
        ∫ x in Icc 0 Real.pi, c ^ 2 * slEigenfun qt γ δ 0 x ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      rw [hφ_eq hx, slEigenfun_def]; ring
    rw [hcongr, integral_const_mul, hnorm, mul_one]
  have hnum : ∫ x in Icc 0 Real.pi, (q x - qt x) * φt₀ x ^ 2 =
      c ^ 2 * ∫ x in Icc 0 Real.pi, (q x - qt x) * slEigenfun qt γ δ 0 x ^ 2 := by
    have hcongr : ∫ x in Icc 0 Real.pi, (q x - qt x) * φt₀ x ^ 2 =
        ∫ x in Icc 0 Real.pi, c ^ 2 * ((q x - qt x) * slEigenfun qt γ δ 0 x ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      rw [hφ_eq hx, slEigenfun_def]; ring
    rw [hcongr, integral_const_mul]
  have heq_std : slEigenvalue q γ δ 0 - slEigenvalue qt γ δ 0 =
      ∫ x in Icc 0 Real.pi, (q x - qt x) * slEigenfun qt γ δ 0 x ^ 2 := by
    rw [heq, hnum, hden, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc_ne)]
  have hφt_cont : ContinuousOn (ODE.slSeparatedEigenfun 1 qt γ δ 0 Real.pi 0)
      (Icc 0 Real.pi) :=
    (ODE.isWeightedSLSolOn_slSeparatedEigenfun Real.pi_pos
      (unitWeight_integrableOn_sl 0 Real.pi) hqt).continuousOn_left
  have hint_prod : IntegrableOn
      (fun x ↦ (q x - qt x) * ODE.slSeparatedEigenfun 1 qt γ δ 0 Real.pi 0 x ^ 2)
      (Icc 0 Real.pi) := by
    have hsq := hφt_cont.pow 2
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hsq
    refine ((hq.sub hqt).norm.mul_const (max M 0)).mono'
      ((hq.sub hqt).aestronglyMeasurable.mul
        (hsq.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left M 0)) (norm_nonneg _)
  have hint_sq : IntegrableOn
      (fun x ↦ (slEigenvalue q γ δ 0 - slEigenvalue qt γ δ 0) *
        ODE.slSeparatedEigenfun 1 qt γ δ 0 Real.pi 0 x ^ 2)
      (Icc 0 Real.pi) :=
    (hφt_cont.pow 2).integrableOn_Icc.const_mul _
  have hpic_eq : ∫ x in Icc 0 Real.pi,
      ((q x - ODE.slSeparatedEigenvalue 1 q γ δ 0 Real.pi 0 * (1 : ℝ → ℝ) x) -
        (qt x - ODE.slSeparatedEigenvalue 1 qt γ δ 0 Real.pi 0 * (1 : ℝ → ℝ) x)) *
        ODE.slSeparatedEigenfun 1 qt γ δ 0 Real.pi 0 x ^ 2 = 0 := by
    have hpt : ∀ x,
        ((q x - ODE.slSeparatedEigenvalue 1 q γ δ 0 Real.pi 0 * (1 : ℝ → ℝ) x) -
          (qt x - ODE.slSeparatedEigenvalue 1 qt γ δ 0 Real.pi 0 * (1 : ℝ → ℝ) x)) *
          ODE.slSeparatedEigenfun 1 qt γ δ 0 Real.pi 0 x ^ 2 =
        (q x - qt x) * ODE.slSeparatedEigenfun 1 qt γ δ 0 Real.pi 0 x ^ 2 -
          (slEigenvalue q γ δ 0 - slEigenvalue qt γ δ 0) *
            ODE.slSeparatedEigenfun 1 qt γ δ 0 Real.pi 0 x ^ 2 := fun x ↦ by
      simp only [slEigenvalue_def, Pi.one_apply, mul_one]; ring
    simp_rw [hpt, integral_sub hint_prod hint_sq, integral_const_mul]
    simp_rw [slEigenfun_def] at heq_std hnorm
    rw [heq_std, hnorm, mul_one, sub_self]
  have hae := ODE.ae_eq_of_slSeparatedEigenvalue_zero_rayleigh_eq Real.pi_pos
    (unitWeight_integrableOn_sl 0 Real.pi) hq (unitWeight_integrableOn_sl 0 Real.pi) hqt
    zero_lt_one (unitWeight_ae_lb_sl 0 Real.pi) zero_lt_one (unitWeight_ae_lb_sl 0 Real.pi)
    hγ hδ hpic_eq
  filter_upwards [hae] with x hx
  simp only [slEigenvalue_def, Pi.one_apply, mul_one] at hx ⊢
  linarith

/-- Specialized form of `theorem_1_2_yurko` at the canonical `L^2(0, π)`-normalized ground
eigenfunction `slEigenfun qt γ δ 0`. -/
theorem theorem_1_2_yurko_slEigenfun {q qt : ℝ → ℝ} {γ δ : ℝ}
    (hq : IntegrableOn q (Icc 0 Real.pi)) (hqt : IntegrableOn qt (Icc 0 Real.pi))
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi)
    (heq : slEigenvalue q γ δ 0 - slEigenvalue qt γ δ 0 =
      (∫ x in Icc 0 Real.pi, (q x - qt x) * slEigenfun qt γ δ 0 x ^ 2) /
        ∫ x in Icc 0 Real.pi, slEigenfun qt γ δ 0 x ^ 2) :
    q =ᵐ[volume.restrict (Icc 0 Real.pi)]
      fun x ↦ qt x + (slEigenvalue q γ δ 0 - slEigenvalue qt γ δ 0) := by
  have hne : ∃ x ∈ Icc 0 Real.pi, slEigenfun qt γ δ 0 x ≠ 0 :=
    ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      (slEigenfun_pos_of_mem_Ioo hqt hγ hδ
        ⟨half_pos Real.pi_pos, by linarith [Real.pi_pos]⟩).ne'⟩
  exact theorem_1_2_yurko hq hqt hγ hδ (isWeightedSLSolOn_slEigenfun hqt)
    (hasSeparatedBC_slEigenfun hqt hγ hδ) hne heq

/-- **Theorem 1.2 (Ashrafyan 2018, unconditional `EReal` form with repaired `q - q̃` sign)**:
if `μ₀ - μ̃₀ = essInf (q - q̃)` or `μ₀ - μ̃₀ = essSup (q - q̃)` on `Icc 0 π`, then
`q =ᵐ q̃ + (μ₀ - μ̃₀)` on `Icc 0 π`. -/
theorem theorem_1_3_ashrafyan_ereal {q qt : ℝ → ℝ} {γ δ : ℝ}
    (hq : IntegrableOn q (Icc 0 Real.pi)) (hqt : IntegrableOn qt (Icc 0 Real.pi))
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi)
    (hext : ((slEigenvalue q γ δ 0 - slEigenvalue qt γ δ 0 : ℝ) : EReal) =
        essInf (fun x ↦ (q x - qt x : EReal)) (volume.restrict (Icc 0 Real.pi)) ∨
      ((slEigenvalue q γ δ 0 - slEigenvalue qt γ δ 0 : ℝ) : EReal) =
        essSup (fun x ↦ (q x - qt x : EReal)) (volume.restrict (Icc 0 Real.pi))) :
    q =ᵐ[volume.restrict (Icc 0 Real.pi)]
      fun x ↦ qt x + (slEigenvalue q γ δ 0 - slEigenvalue qt γ δ 0) := by
  have hsign :
      (fun x ↦ qt x - ODE.slSeparatedEigenvalue 1 qt γ δ 0 Real.pi 0 * (1 : ℝ → ℝ) x)
        ≤ᵐ[volume.restrict (Icc 0 Real.pi)]
        (fun x ↦ q x - ODE.slSeparatedEigenvalue 1 q γ δ 0 Real.pi 0 * (1 : ℝ → ℝ) x) ∨
      (fun x ↦ q x - ODE.slSeparatedEigenvalue 1 q γ δ 0 Real.pi 0 * (1 : ℝ → ℝ) x)
        ≤ᵐ[volume.restrict (Icc 0 Real.pi)]
        fun x ↦ qt x - ODE.slSeparatedEigenvalue 1 qt γ δ 0 Real.pi 0 * (1 : ℝ → ℝ) x := by
    rcases hext with hinf | hsup
    · left
      have hae : ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi),
          ((slEigenvalue q γ δ 0 - slEigenvalue qt γ δ 0 : ℝ) : EReal) ≤ (q x - qt x : EReal) :=
        hinf ▸ ae_essInf_le
      filter_upwards [hae] with x hx
      have hx' := EReal.coe_le_coe_iff.mp hx
      simp only [slEigenvalue_def, Pi.one_apply, mul_one] at hx' ⊢
      linarith
    · right
      have hae : ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi),
          (q x - qt x : EReal) ≤ ((slEigenvalue q γ δ 0 - slEigenvalue qt γ δ 0 : ℝ) : EReal) :=
        hsup ▸ ae_le_essSup
      filter_upwards [hae] with x hx
      have hx' := EReal.coe_le_coe_iff.mp hx
      simp only [slEigenvalue_def, Pi.one_apply, mul_one] at hx' ⊢
      linarith
  have hae := ODE.ae_eq_of_slSeparatedEigenvalue_zero_const_sign Real.pi_pos
    (unitWeight_integrableOn_sl 0 Real.pi) hq (unitWeight_integrableOn_sl 0 Real.pi) hqt
    zero_lt_one (unitWeight_ae_lb_sl 0 Real.pi) zero_lt_one (unitWeight_ae_lb_sl 0 Real.pi)
    hγ hδ hsign
  filter_upwards [hae] with x hx
  simp only [slEigenvalue_def, Pi.one_apply, mul_one] at hx ⊢
  linarith

/-- **Theorem 1.2 (real-valued extremal form)**: when `q - q̃` satisfies `μ₀ - μ̃₀ ≤ᵐ q - q̃` or
`q - q̃ ≤ᵐ μ₀ - μ̃₀` on `Icc 0 π`, `q =ᵐ q̃ + (μ₀ - μ̃₀)` on `Icc 0 π`. -/
theorem theorem_1_3_ashrafyan {q qt : ℝ → ℝ} {γ δ : ℝ}
    (hq : IntegrableOn q (Icc 0 Real.pi)) (hqt : IntegrableOn qt (Icc 0 Real.pi))
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi)
    (hext : (∀ᵐ x ∂volume.restrict (Icc 0 Real.pi),
        slEigenvalue q γ δ 0 - slEigenvalue qt γ δ 0 ≤ q x - qt x) ∨
      (∀ᵐ x ∂volume.restrict (Icc 0 Real.pi),
        q x - qt x ≤ slEigenvalue q γ δ 0 - slEigenvalue qt γ δ 0)) :
    q =ᵐ[volume.restrict (Icc 0 Real.pi)]
      fun x ↦ qt x + (slEigenvalue q γ δ 0 - slEigenvalue qt γ δ 0) := by
  have hsign :
      (fun x ↦ qt x - ODE.slSeparatedEigenvalue 1 qt γ δ 0 Real.pi 0 * (1 : ℝ → ℝ) x)
        ≤ᵐ[volume.restrict (Icc 0 Real.pi)]
        (fun x ↦ q x - ODE.slSeparatedEigenvalue 1 q γ δ 0 Real.pi 0 * (1 : ℝ → ℝ) x) ∨
      (fun x ↦ q x - ODE.slSeparatedEigenvalue 1 q γ δ 0 Real.pi 0 * (1 : ℝ → ℝ) x)
        ≤ᵐ[volume.restrict (Icc 0 Real.pi)]
        fun x ↦ qt x - ODE.slSeparatedEigenvalue 1 qt γ δ 0 Real.pi 0 * (1 : ℝ → ℝ) x := by
    rcases hext with hlo | hhi
    · left
      filter_upwards [hlo] with x hx
      simp only [slEigenvalue_def, Pi.one_apply, mul_one] at hx ⊢
      linarith
    · right
      filter_upwards [hhi] with x hx
      simp only [slEigenvalue_def, Pi.one_apply, mul_one] at hx ⊢
      linarith
  have hae := ODE.ae_eq_of_slSeparatedEigenvalue_zero_const_sign Real.pi_pos
    (unitWeight_integrableOn_sl 0 Real.pi) hq (unitWeight_integrableOn_sl 0 Real.pi) hqt
    zero_lt_one (unitWeight_ae_lb_sl 0 Real.pi) zero_lt_one (unitWeight_ae_lb_sl 0 Real.pi)
    hγ hδ hsign
  filter_upwards [hae] with x hx
  simp only [slEigenvalue_def, Pi.one_apply, mul_one] at hx ⊢
  linarith

private lemma neumann_zero_slEigenvalue_eq :
    slEigenvalue 0 (Real.pi / 2) (Real.pi / 2) 0 = 0 := by
  rw [slEigenvalue_def]
  have hsol : ODE.IsWeightedSLSolOn 1 (0 : ℝ → ℝ) 0 0 Real.pi (fun _ ↦ 1) (fun _ ↦ 0) := by
    refine ⟨Real.pi_pos.le, unitWeight_integrableOn_sl 0 Real.pi,
      zeroPot_integrableOn_sl 0 Real.pi, continuousOn_const, continuousOn_const,
      fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · simp only [intervalIntegral.integral_zero, add_zero]
    · simp only [Pi.zero_apply, zero_mul, sub_zero, intervalIntegral.integral_zero, add_zero]
  have hbc : ODE.HasSeparatedBC (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ))
      0 Real.pi (Real.pi / 2) (Real.pi / 2) := by
    refine ⟨?_, ?_⟩ <;> simp [Real.cos_pi_div_two]
  have hne : ∃ x ∈ Icc 0 Real.pi, (fun _ ↦ (1 : ℝ)) x ≠ 0 :=
    ⟨0, left_mem_Icc.mpr Real.pi_pos.le, one_ne_zero⟩
  have hcard : {x ∈ Ioo 0 Real.pi | (1 : ℝ) = 0}.ncard = 0 := by
    have hemp : {x ∈ Ioo 0 Real.pi | (1 : ℝ) = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, h1⟩ ↦ one_ne_zero h1
    rw [hemp, Set.ncard_empty]
  have hγ : Real.pi / 2 ∈ Ioc 0 Real.pi := ⟨half_pos Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hδ : Real.pi / 2 ∈ Ico 0 Real.pi := ⟨(half_pos Real.pi_pos).le, by linarith [Real.pi_pos]⟩
  exact ((ODE.eq_slSeparatedEigenvalue_iff_exists_separated_ncard Real.pi_pos
    (unitWeight_integrableOn_sl 0 Real.pi) (zeroPot_integrableOn_sl 0 Real.pi) zero_lt_one
    (unitWeight_ae_lb_sl 0 Real.pi) hγ hδ).mpr ⟨fun _ ↦ 1, fun _ ↦ 0, hsol, hbc, hne, hcard⟩).symm

private lemma neumann_cos2_isWeightedSLSolOn (μ₀ : ℝ) :
    let u : ℝ → ℝ := fun x ↦ 2 + Real.cos (2 * x)
    let q : ℝ → ℝ := fun x ↦ μ₀ + (-4 * Real.cos (2 * x)) / u x
    ContDiff ℝ ⊤ q ∧
    IntegrableOn q (Icc 0 Real.pi) ∧
    slEigenvalue q (Real.pi / 2) (Real.pi / 2) 0 = μ₀ ∧
    (∀ x ∈ Ioo 0 (Real.pi / 4), q x < μ₀) := by
  intro u q
  let u' : ℝ → ℝ := fun x ↦ -2 * Real.sin (2 * x)
  have hu_pos : ∀ x : ℝ, 1 ≤ u x := fun x ↦ by
    dsimp only [u]; linarith [Real.neg_one_le_cos (2 * x)]
  have hu_ne : ∀ x : ℝ, u x ≠ 0 := fun x ↦ (by linarith [hu_pos x] : 0 < u x).ne'
  have hu_smooth : ContDiff ℝ ⊤ u :=
    contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hq_smooth : ContDiff ℝ ⊤ q :=
    contDiff_const.add
      ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div
        hu_smooth hu_ne)
  have hq_int : IntegrableOn q (Icc 0 Real.pi) :=
    hq_smooth.continuous.continuousOn.integrableOn_Icc
  have hsol : ODE.IsWeightedSLSolOn 1 q μ₀ 0 Real.pi u u' := by
    refine ⟨Real.pi_pos.le, unitWeight_integrableOn_sl 0 Real.pi, hq_int,
      hu_smooth.continuous.continuousOn, ?_, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · exact (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn
    · have hd : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t ↦ by
        have h2 : HasDerivAt (fun r ↦ 2 * r) 2 t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul 2
        exact ((hasDerivAt_const t (2 : ℝ)).add
          ((Real.hasDerivAt_cos (2 * t)).comp t h2)).congr_deriv (by dsimp only [u']; ring)
      have hint : IntervalIntegrable u' volume 0 x :=
        (continuous_const.mul
          (Real.continuous_sin.comp
            (continuous_const.mul continuous_id))).continuousOn.intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hint]; ring
    · have hd : ∀ t : ℝ, HasDerivAt u' ((q t - μ₀ * (1 : ℝ → ℝ) t) * u t) t := fun t ↦ by
        have h2 : HasDerivAt (fun r ↦ 2 * r) 2 t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul 2
        have hbase := ((Real.hasDerivAt_sin (2 * t)).comp t h2).const_mul (-2)
        refine hbase.congr_deriv ?_
        dsimp only [q]
        simp only [Pi.one_apply, mul_one, add_sub_cancel_left]
        rw [div_mul_cancel₀ _ (hu_ne t)]
        ring
      have hint : IntervalIntegrable (fun t ↦ (q t - μ₀ * (1 : ℝ → ℝ) t) * u t) volume 0 x := by
        have hcont : Continuous fun t ↦ (q t - μ₀ * (1 : ℝ → ℝ) t) * u t :=
          (hq_smooth.continuous.sub (continuous_const.mul continuous_const)).mul
            hu_smooth.continuous
        exact hcont.continuousOn.intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hint]; ring
  have hbc : ODE.HasSeparatedBC u u' 0 Real.pi (Real.pi / 2) (Real.pi / 2) := by
    refine ⟨?_, ?_⟩
    · dsimp only [u, u']; simp [Real.cos_pi_div_two]
    · dsimp only [u, u']; simp [Real.cos_pi_div_two]
  have hne : ∃ x ∈ Icc 0 Real.pi, u x ≠ 0 :=
    ⟨0, left_mem_Icc.mpr Real.pi_pos.le, hu_ne 0⟩
  have hcard : {x ∈ Ioo 0 Real.pi | u x = 0}.ncard = 0 := by
    have hemp : {x ∈ Ioo 0 Real.pi | u x = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x ⟨_, hx0⟩ ↦ hu_ne x hx0
    rw [hemp, Set.ncard_empty]
  have hγ : Real.pi / 2 ∈ Ioc 0 Real.pi := ⟨half_pos Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hδ : Real.pi / 2 ∈ Ico 0 Real.pi := ⟨(half_pos Real.pi_pos).le, by linarith [Real.pi_pos]⟩
  have heig : slEigenvalue q (Real.pi / 2) (Real.pi / 2) 0 = μ₀ := by
    rw [slEigenvalue_def]
    exact ((ODE.eq_slSeparatedEigenvalue_iff_exists_separated_ncard Real.pi_pos
      (unitWeight_integrableOn_sl 0 Real.pi) hq_int zero_lt_one (unitWeight_ae_lb_sl 0 Real.pi)
      hγ hδ).mpr ⟨u, u', hsol, hbc, hne, hcard⟩).symm
  refine ⟨hq_smooth, hq_int, heig, fun x hx ↦ ?_⟩
  have hcos_pos : 0 < Real.cos (2 * x) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
  have hu_pos' : 0 < u x := by linarith [hu_pos x]
  have hneg : (-4 * Real.cos (2 * x)) / u x < 0 := div_neg_of_neg_of_pos (by linarith) hu_pos'
  dsimp only [q]
  linarith

private lemma not_ae_eq_of_lt_on_Ioo {q : ℝ → ℝ} {c : ℝ}
    (hlt : ∀ x ∈ Ioo 0 (Real.pi / 4), q x < c) :
    ¬ (q =ᵐ[volume.restrict (Icc 0 Real.pi)] fun _ ↦ c) := by
  intro hae
  have hsub : Ioo 0 (Real.pi / 4) ⊆ Icc 0 Real.pi := fun x hx ↦
    ⟨hx.1.le, hx.2.le.trans (by linarith [Real.pi_pos])⟩
  have hae_ioo : q =ᵐ[volume.restrict (Ioo 0 (Real.pi / 4))] fun _ ↦ c :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hae
  have hemp : (∀ᵐ x ∂volume.restrict (Ioo 0 (Real.pi / 4)), False) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ioo] with x hx heq
    exact (hlt x hx).ne heq
  have hemp' : volume.restrict (Ioo 0 (Real.pi / 4)) {x | ¬ False} = 0 := ae_iff.mp hemp
  have hzero : volume (Ioo 0 (Real.pi / 4)) = 0 := by
    simpa [Measure.restrict_apply_univ] using hemp'
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hzero
  linarith [Real.pi_pos]

/-- Explicit `C^∞` counterexample to the printed `\hat q = \tilde q - q` sign in Theorem 1.1
on `(0, π)`: taking `q̃ ≡ 0`, `(γ, δ) = (π/2, π/2)`, `u(x) = 2 + cos(2x)`,
`q(x) = μ₀ + u''(x)/u(x)` with `μ₀ = -(∫_0^π (u'/u)^2)/(2π)` satisfies
`μ₀ - μ̃₀ = (∫_0^π (q̃ - q) φ̃₀^2) / (∫_0^π φ̃₀^2)` while `q` is non-constant on `(0, π)`. -/
theorem counterexample_theorem_1_2_sign :
    ∃ (q qt : ℝ → ℝ) (γ : ℝ) (δ : ℝ),
      γ ∈ Ioc 0 Real.pi ∧ δ ∈ Ico 0 Real.pi ∧
      IntegrableOn q (Icc 0 Real.pi) ∧ IntegrableOn qt (Icc 0 Real.pi) ∧
      ContDiff ℝ ⊤ q ∧ ContDiff ℝ ⊤ qt ∧
      slEigenvalue q γ δ 0 - slEigenvalue qt γ δ 0 =
        (∫ x in Icc 0 Real.pi, (qt x - q x) * slEigenfun qt γ δ 0 x ^ 2) /
          (∫ x in Icc 0 Real.pi, slEigenfun qt γ δ 0 x ^ 2) ∧
      ¬ (q =ᵐ[volume.restrict (Icc 0 Real.pi)]
        fun x ↦ qt x + (slEigenvalue q γ δ 0 - slEigenvalue qt γ δ 0)) := by
  let u : ℝ → ℝ := fun x ↦ 2 + Real.cos (2 * x)
  let u' : ℝ → ℝ := fun x ↦ -2 * Real.sin (2 * x)
  let u'' : ℝ → ℝ := fun x ↦ -4 * Real.cos (2 * x)
  let I : ℝ := ∫ x in (0 : ℝ)..Real.pi, (u' x / u x) ^ 2
  let μ₀ : ℝ := -I / (2 * Real.pi)
  let q : ℝ → ℝ := fun x ↦ μ₀ + u'' x / u x
  have hu_pos : ∀ x : ℝ, 1 ≤ u x := fun x ↦ by
    dsimp only [u]; linarith [Real.neg_one_le_cos (2 * x)]
  have hu_ne : ∀ x : ℝ, u x ≠ 0 := fun x ↦ (by linarith [hu_pos x] : 0 < u x).ne'
  have hu_cont : Continuous u :=
    continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hu'_cont : Continuous u' :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hu''_cont : Continuous u'' :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  obtain ⟨hq_smooth, hq_int, heig, hq_lt⟩ := neumann_cos2_isWeightedSLSolOn μ₀
  have hI_pos : 0 < I := by
    have hcont : Continuous fun x ↦ (u' x / u x) ^ 2 := (hu'_cont.div hu_cont hu_ne).pow 2
    have hci : IntervalIntegrable (fun x ↦ (u' x / u x) ^ 2) volume 0 Real.pi :=
      hcont.continuousOn.intervalIntegrable
    have hsub_pos : 0 < ∫ x in (Real.pi / 6)..(Real.pi / 3), (u' x / u x) ^ 2 := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        hcont.continuousOn.intervalIntegrable (fun x hx ↦ ?_) (by linarith [Real.pi_pos])
      have hsin : Real.sin (2 * x) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1, Real.pi_pos])
          (by linarith [hx.2, Real.pi_pos])).ne'
      exact sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) hsin) (hu_ne x))
    have hle : (∫ x in (Real.pi / 6)..(Real.pi / 3), (u' x / u x) ^ 2) ≤ I :=
      intervalIntegral.integral_mono_interval
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hci
    exact hsub_pos.trans_le hle
  refine ⟨q, 0, Real.pi / 2, Real.pi / 2, ⟨half_pos Real.pi_pos, by linarith [Real.pi_pos]⟩,
    ⟨(half_pos Real.pi_pos).le, by linarith [Real.pi_pos]⟩, hq_int,
    zeroPot_integrableOn_sl 0 Real.pi, hq_smooth, contDiff_const, ?_, ?_⟩
  · have hqt0 := neumann_zero_slEigenvalue_eq
    have hq0_int : IntegrableOn (0 : ℝ → ℝ) (Icc 0 Real.pi) := zeroPot_integrableOn_sl 0 Real.pi
    have hsol0 : ODE.IsWeightedSLSolOn 1 (0 : ℝ → ℝ)
        (ODE.slSeparatedEigenvalue 1 0 (Real.pi / 2) (Real.pi / 2) 0 Real.pi 0)
        0 Real.pi (fun _ ↦ 1) (fun _ ↦ 0) := by
      rw [← slEigenvalue_def, hqt0]
      refine ⟨Real.pi_pos.le, unitWeight_integrableOn_sl 0 Real.pi, hq0_int,
        continuousOn_const, continuousOn_const, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
      · simp only [intervalIntegral.integral_zero, add_zero]
      · simp only [Pi.zero_apply, zero_mul, sub_zero, intervalIntegral.integral_zero, add_zero]
    have hleft0 : (1 : ℝ) * Real.cos (Real.pi / 2) + (0 : ℝ) * Real.sin (Real.pi / 2) = 0 := by
      simp [Real.cos_pi_div_two]
    obtain ⟨c, hc_eq, _⟩ := ODE.eqOn_const_mul_slSeparatedEigenfun (n := 0)
      (γ := Real.pi / 2) (δ := Real.pi / 2) Real.pi_pos zero_lt_one
      (unitWeight_ae_lb_sl 0 Real.pi) hsol0 hleft0
    have hc_ne : c ≠ 0 := by
      intro hc0
      have := hc_eq (left_mem_Icc.mpr Real.pi_pos.le)
      simp [hc0] at this
    have hφ_const : ∀ x ∈ Icc 0 Real.pi, slEigenfun 0 (Real.pi / 2) (Real.pi / 2) 0 x = c⁻¹ :=
      fun x hx ↦ by
        have h1 : (1 : ℝ) = c * slEigenfun 0 (Real.pi / 2) (Real.pi / 2) 0 x := by
          simpa only [← slEigenfun_def] using hc_eq hx
        field_simp [hc_ne] at h1 ⊢
        linarith
    have hint_ftc : ∫ x in (0 : ℝ)..Real.pi, u'' x / u x = I := by
      have hderiv : ∀ x : ℝ, HasDerivAt (fun t ↦ u' t / u t) (u'' x / u x - (u' x / u x) ^ 2) x :=
        fun x ↦ by
          have h2 : HasDerivAt (fun r ↦ 2 * r) 2 x := by
            simpa only [mul_one] using (hasDerivAt_id' x).const_mul 2
          have hdu : HasDerivAt u (u' x) x :=
            ((hasDerivAt_const x (2 : ℝ)).add
              ((Real.hasDerivAt_cos (2 * x)).comp x h2)).congr_deriv (by dsimp only [u']; ring)
          have hdu' : HasDerivAt u' (u'' x) x :=
            (((Real.hasDerivAt_sin (2 * x)).comp x h2).const_mul (-2)).congr_deriv
              (by dsimp only [u'']; ring)
          refine (hdu'.div hdu (hu_ne x)).congr_deriv ?_
          field_simp [hu_ne x]
      have hci1 : IntervalIntegrable (fun x ↦ u'' x / u x) volume 0 Real.pi :=
        (hu''_cont.div hu_cont hu_ne).continuousOn.intervalIntegrable
      have hci2 : IntervalIntegrable (fun x ↦ (u' x / u x) ^ 2) volume 0 Real.pi :=
        ((hu'_cont.div hu_cont hu_ne).pow 2).continuousOn.intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hderiv x) (hci1.sub hci2)
      rw [intervalIntegral.integral_sub hci1 hci2] at hftc
      have h0_end : u' 0 / u 0 = 0 := by simp [u']
      have hpi_end : u' Real.pi / u Real.pi = 0 := by simp [u']
      rw [h0_end, hpi_end, sub_zero] at hftc
      exact sub_eq_zero.mp hftc
    have hint_neg_q : ∫ x in Icc 0 Real.pi, (0 - q x) = Real.pi * μ₀ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
      have hpt : (fun x ↦ (0 : ℝ) - q x) = fun x ↦ (-μ₀) - u'' x / u x := funext fun x ↦ by
        dsimp only [q]; ring
      rw [hpt, intervalIntegral.integral_sub (f := fun _ ↦ -μ₀) (g := fun x ↦ u'' x / u x)
        intervalIntegrable_const (hu''_cont.div hu_cont hu_ne).continuousOn.intervalIntegrable,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, hint_ftc]
      dsimp only [μ₀]
      field_simp [Real.pi_pos.ne']
      ring
    have hnum : ∫ x in Icc 0 Real.pi, ((0 : ℝ → ℝ) x - q x) *
        slEigenfun 0 (Real.pi / 2) (Real.pi / 2) 0 x ^ 2 = c⁻¹ ^ 2 * (Real.pi * μ₀) := by
      have hcongr : ∫ x in Icc 0 Real.pi, ((0 : ℝ → ℝ) x - q x) *
          slEigenfun 0 (Real.pi / 2) (Real.pi / 2) 0 x ^ 2 =
          ∫ x in Icc 0 Real.pi, c⁻¹ ^ 2 * (0 - q x) := by
        refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
        rw [hφ_const x hx, Pi.zero_apply]; ring
      rw [hcongr, integral_const_mul, hint_neg_q]
    have hden : ∫ x in Icc 0 Real.pi, slEigenfun 0 (Real.pi / 2) (Real.pi / 2) 0 x ^ 2 =
        c⁻¹ ^ 2 * Real.pi := by
      have hcongr : ∫ x in Icc 0 Real.pi, slEigenfun 0 (Real.pi / 2) (Real.pi / 2) 0 x ^ 2 =
          ∫ _ in Icc 0 Real.pi, c⁻¹ ^ 2 := by
        refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
        rw [hφ_const x hx]
      rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Icc, sub_zero,
        max_eq_left Real.pi_pos.le]
      ring
    rw [heig, hqt0, sub_zero, hnum, hden]
    have hc_inv_ne : c⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hc_ne)
    field_simp [hc_inv_ne, Real.pi_pos.ne']
  · rw [heig, neumann_zero_slEigenvalue_eq, sub_zero]
    simpa only [Pi.zero_apply, zero_add] using not_ae_eq_of_lt_on_Ioo hq_lt

/-- Explicit `C^∞` counterexample to the printed `\hat q = \tilde q - q` sign in Theorem 1.2
on `(0, π)`: taking `q̃ ≡ 0`, `(γ, δ) = (π/2, π/2)`, `u(x) = 2 + cos(2x)`,
`q(x) = -2 + u''(x)/u(x)` gives `μ₀ - μ̃₀ = -2 = essInf (q̃ - q)` while `q` is non-constant. -/
theorem counterexample_theorem_1_3_sign :
    ∃ (q qt : ℝ → ℝ) (γ : ℝ) (δ : ℝ),
      γ ∈ Ioc 0 Real.pi ∧ δ ∈ Ico 0 Real.pi ∧
      IntegrableOn q (Icc 0 Real.pi) ∧ IntegrableOn qt (Icc 0 Real.pi) ∧
      ContDiff ℝ ⊤ q ∧ ContDiff ℝ ⊤ qt ∧
      ((slEigenvalue q γ δ 0 - slEigenvalue qt γ δ 0 : ℝ) : EReal) =
        essInf (fun x ↦ (qt x - q x : EReal)) (volume.restrict (Icc 0 Real.pi)) ∧
      ¬ (q =ᵐ[volume.restrict (Icc 0 Real.pi)]
        fun x ↦ qt x + (slEigenvalue q γ δ 0 - slEigenvalue qt γ δ 0)) := by
  let u : ℝ → ℝ := fun x ↦ 2 + Real.cos (2 * x)
  let q : ℝ → ℝ := fun x ↦ (-2 : ℝ) + (-4 * Real.cos (2 * x)) / u x
  obtain ⟨hq_smooth, hq_int, heig, hq_lt⟩ := neumann_cos2_isWeightedSLSolOn (-2)
  refine ⟨q, 0, Real.pi / 2, Real.pi / 2, ⟨half_pos Real.pi_pos, by linarith [Real.pi_pos]⟩,
    ⟨(half_pos Real.pi_pos).le, by linarith [Real.pi_pos]⟩, hq_int,
    zeroPot_integrableOn_sl 0 Real.pi, hq_smooth, contDiff_const, ?_, ?_⟩
  · have hqt0 := neumann_zero_slEigenvalue_eq
    rw [heig, hqt0, sub_zero]
    refine le_antisymm ?_ ?_
    · refine le_essInf_of_ae_le ((-2 : ℝ) : EReal) (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      dsimp only [q, u]
      have hc_ge : -1 ≤ Real.cos (2 * x) := Real.neg_one_le_cos (2 * x)
      have hden_pos : 0 < 2 + Real.cos (2 * x) := by linarith
      have hquot : -4 ≤ 4 * Real.cos (2 * x) / (2 + Real.cos (2 * x)) := by
        rw [le_div_iff₀ hden_pos]; linarith
      have hneg_eq : -((-4 * Real.cos (2 * x)) / (2 + Real.cos (2 * x))) =
          4 * Real.cos (2 * x) / (2 + Real.cos (2 * x)) := by ring
      simp only [Pi.zero_apply, zero_sub]
      linarith [hquot, hneg_eq]
    · by_contra! hlt
      let m : ℝ := if essInf (fun x ↦ ((0 : ℝ → ℝ) x - q x : EReal))
          (volume.restrict (Icc 0 Real.pi)) = ⊤ then 0
        else (((essInf (fun x ↦ ((0 : ℝ → ℝ) x - q x : EReal))
          (volume.restrict (Icc 0 Real.pi))).toReal) + (-2)) / 2
      have hm_lt : (m : EReal) < essInf (fun x ↦ ((0 : ℝ → ℝ) x - q x : EReal))
          (volume.restrict (Icc 0 Real.pi)) := by
        by_cases htop : essInf (fun x ↦ ((0 : ℝ → ℝ) x - q x : EReal))
            (volume.restrict (Icc 0 Real.pi)) = ⊤
        · rw [htop]; exact EReal.coe_lt_top m
        · have hbot : essInf (fun x ↦ ((0 : ℝ → ℝ) x - q x : EReal))
              (volume.restrict (Icc 0 Real.pi)) ≠ ⊥ := by
            intro hb
            rw [hb] at hlt
            exact not_lt_bot hlt
          have hr : (-2 : ℝ) < (essInf (fun x ↦ ((0 : ℝ → ℝ) x - q x : EReal))
              (volume.restrict (Icc 0 Real.pi))).toReal := by
            rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal htop hbot]
            exact hlt
          have hmr : m < (essInf (fun x ↦ ((0 : ℝ → ℝ) x - q x : EReal))
              (volume.restrict (Icc 0 Real.pi))).toReal := by
            dsimp only [m]; simp only [htop, ↓reduceIte]; linarith
          calc (m : EReal)
              < ((essInf (fun x ↦ ((0 : ℝ → ℝ) x - q x : EReal))
                  (volume.restrict (Icc 0 Real.pi))).toReal : EReal) :=
                EReal.coe_lt_coe_iff.mpr hmr
            _ = essInf (fun x ↦ ((0 : ℝ → ℝ) x - q x : EReal))
                  (volume.restrict (Icc 0 Real.pi)) := EReal.coe_toReal htop hbot
      have hm_gt : (-2 : ℝ) < m := by
        by_cases htop : essInf (fun x ↦ ((0 : ℝ → ℝ) x - q x : EReal))
            (volume.restrict (Icc 0 Real.pi)) = ⊤
        · dsimp only [m]; simp only [htop, ↓reduceIte]; norm_num
        · dsimp only [m]; simp only [htop, ↓reduceIte]
          have hbot : essInf (fun x ↦ ((0 : ℝ → ℝ) x - q x : EReal))
              (volume.restrict (Icc 0 Real.pi)) ≠ ⊥ := by
            intro hb
            rw [hb] at hlt
            exact not_lt_bot hlt
          have hr : (-2 : ℝ) < (essInf (fun x ↦ ((0 : ℝ → ℝ) x - q x : EReal))
              (volume.restrict (Icc 0 Real.pi))).toReal := by
            rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal htop hbot]
            exact hlt
          linarith
      have hae_lt : ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi), m < (0 : ℝ → ℝ) x - q x :=
        (ae_lt_of_lt_essInf hm_lt).mono fun _ hx ↦ EReal.coe_lt_coe_iff.mp hx
      have hnegq_cont : Continuous (fun x ↦ (0 : ℝ → ℝ) x - q x) :=
        continuous_zero.sub hq_smooth.continuous
      have hval_pi2 : (0 : ℝ → ℝ) (Real.pi / 2) - q (Real.pi / 2) = -2 := by
        dsimp only [q, u]
        simp only [Pi.zero_apply, zero_sub, show 2 * (Real.pi / 2) = Real.pi by ring,
          Real.cos_pi]
        norm_num
      obtain ⟨δ', hδ'_pos, hδ'_ball⟩ := Metric.continuousAt_iff.mp
        hnegq_cont.continuousAt ((m - (-2)) / 2) (by linarith)
      let r := min (Real.pi / 4) (δ' / 2)
      have hr_pos : 0 < r := lt_min (by linarith [Real.pi_pos]) (by linarith)
      let S := Ioo (Real.pi / 2 - r) (Real.pi / 2 + r)
      have hS_sub : S ⊆ Icc 0 Real.pi := fun x hx ↦
        ⟨by linarith [hx.1, min_le_left (Real.pi / 4) (δ' / 2), Real.pi_pos],
          by linarith [hx.2, min_le_left (Real.pi / 4) (δ' / 2), Real.pi_pos]⟩
      have hae_S : ∀ᵐ x ∂volume.restrict S, False := by
        have hae' : ∀ᵐ x ∂volume.restrict S, m < (0 : ℝ → ℝ) x - q x :=
          ae_mono (Measure.restrict_mono hS_sub le_rfl) hae_lt
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hae'] with x hx hmx
        have hdist : dist x (Real.pi / 2) < δ' := by
          rw [Real.dist_eq, abs_lt]
          have hr2 : r ≤ δ' / 2 := min_le_right _ _
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hclose := hδ'_ball hdist
        rw [hval_pi2, Real.dist_eq, abs_lt] at hclose
        linarith
      have hS_zero : volume S = 0 := by
        have hS' : volume.restrict S {x | ¬ False} = 0 := ae_iff.mp hae_S
        simpa [Measure.restrict_apply_univ] using hS'
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hS_zero
      linarith
  · rw [heig, neumann_zero_slEigenvalue_eq, sub_zero]
    simpa only [Pi.zero_apply, zero_add] using not_ae_eq_of_lt_on_Ioo hq_lt

end Papers.arxiv_2008_13035
