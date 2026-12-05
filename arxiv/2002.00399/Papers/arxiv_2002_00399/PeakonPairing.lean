/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Holmes, Rajan Puri, "Non-uniqueness
   for the ab-family of equations", arXiv:2002.00399v1, https://arxiv.org/abs/2002.00399v1
   (published in Journal of Mathematical Analysis and Applications 493 (2021), 124563,
   https://doi.org/10.1016/j.jmaa.2020.124563). Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_00399.Defs

import TauCeti.Analysis.Calculus.LineDeriv.Basic

/-!
# Spatial Weak Derivatives and Distributional Pairings of Peakon Profiles

This module formalizes the spatial weak derivatives, `L^p(ℝ)` integrability, and exact
distributional pairings against `(1 - ∂_x²) ψ` for single-peakon and two-peakon profiles under the
nonlocal cubic `ab`-family spatial operator of *Non-uniqueness for the ab-family of equations* by
John Holmes and Rajan Puri (`arXiv:2002.00399v1`).

## Main declarations

- `Papers.arxiv_2002_00399.peakonProfileDeriv`, `Papers.arxiv_2002_00399.twoPeakonProfileDeriv`,
  `Papers.arxiv_2002_00399.integrable_peakonProfile`, `Papers.arxiv_2002_00399.memLp_peakonProfile`,
  `Papers.arxiv_2002_00399.memLp_peakonProfile_three`,
  `Papers.arxiv_2002_00399.memLp_peakonProfileDeriv`,
  `Papers.arxiv_2002_00399.memLp_peakonProfileDeriv_three`,
  `Papers.arxiv_2002_00399.hasWeakLineDerivOn_peakonProfile`,
  `Papers.arxiv_2002_00399.memLp_twoPeakonProfile_three`,
  `Papers.arxiv_2002_00399.memLp_twoPeakonProfileDeriv_three`,
  `Papers.arxiv_2002_00399.hasWeakLineDerivOn_twoPeakonProfile`: spatial weak derivatives and
  `L^p(ℝ)` membership of single-peakon and two-peakon profiles.
- `Papers.arxiv_2002_00399.memLpToDistr_peakonProfile_apply_sub_lineDerivOp_two`,
  `Papers.arxiv_2002_00399.memLpToDistr_twoPeakonProfile_apply_sub_lineDerivOp_two`,
  `Papers.arxiv_2002_00399.abSpatialOp_peakonProfile_apply_sub_lineDerivOp_two`,
  `Papers.arxiv_2002_00399.abSpatialOp_twoPeakonProfile_apply_sub_lineDerivOp_two`: exact
  distributional pairings of peakon profiles and the nonlocal cubic operator against
  `(1 - ∂_x²) ψ`, valid across all relative peak positions (including coincident peaks
  `q₁(t) = q₂(t)`).

## Source correspondence

- `ab-family-illposedness_submitted.tex`:
  - Section 2, Lemma 2.1, Eqs. (7)–(8) (lines 195–208):
    `Papers.arxiv_2002_00399.peakonProfileDeriv`,
    `Papers.arxiv_2002_00399.twoPeakonProfileDeriv`,
    `Papers.arxiv_2002_00399.hasWeakLineDerivOn_peakonProfile`,
    `Papers.arxiv_2002_00399.hasWeakLineDerivOn_twoPeakonProfile`,
    `Papers.arxiv_2002_00399.memLpToDistr_twoPeakonProfile_apply_sub_lineDerivOp_two`,
    `Papers.arxiv_2002_00399.abSpatialOp_twoPeakonProfile_apply_sub_lineDerivOp_two`.
-/

public noncomputable section

namespace Papers.arxiv_2002_00399

open MeasureTheory Filter TopologicalSpace
open scoped ContDiff ENNReal Topology SchwartzMap LineDeriv

/-! ## 1. Spatial Weak Derivatives and `L^p` Membership of Peakons -/

/-- Spatial weak derivative `x ↦ -sgn(x - q) c exp(-|x - q|)` of a single peakon profile. -/
def peakonProfileDeriv (c q x : ℝ) : ℝ := -ODE.scalarSgn (x - q) * peakonProfile c q x

theorem peakonProfileDeriv_def (c q x : ℝ) :
    peakonProfileDeriv c q x = -ODE.scalarSgn (x - q) * peakonProfile c q x := by rfl

@[simp]
theorem peakonProfileDeriv_zero_left (q x : ℝ) : peakonProfileDeriv 0 q x = 0 := by
  simp [peakonProfileDeriv_def]

@[simp]
theorem peakonProfileDeriv_self (c q : ℝ) : peakonProfileDeriv c q q = 0 := by
  simp [peakonProfileDeriv_def]

/-- Spatial reflection anti-symmetry `peakonProfileDeriv c q (-x) = -peakonProfileDeriv c (-q) x`.
-/
theorem peakonProfileDeriv_neg_x (c q x : ℝ) :
    peakonProfileDeriv c q (-x) = -peakonProfileDeriv c (-q) x := by
  rw [peakonProfileDeriv_def, peakonProfileDeriv_def, peakonProfile_neg_x,
    show -x - q = -(x - -q) by ring, ODE.scalarSgn_neg]
  ring

/-- Spatial weak derivative of the two-peakon ansatz `Papers.arxiv_2002_00399.twoPeakonProfile`. -/
def twoPeakonProfileDeriv (q₁ q₂ p₁ p₂ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  peakonProfileDeriv (p₁ t) (q₁ t) x + peakonProfileDeriv (p₂ t) (q₂ t) x

theorem twoPeakonProfileDeriv_def (q₁ q₂ p₁ p₂ : ℝ → ℝ) (x t : ℝ) :
    twoPeakonProfileDeriv q₁ q₂ p₁ p₂ x t =
      peakonProfileDeriv (p₁ t) (q₁ t) x + peakonProfileDeriv (p₂ t) (q₂ t) x := by rfl

/-- Symmetry of `Papers.arxiv_2002_00399.twoPeakonProfileDeriv` under exchanging `(q₁, p₁)` and
`(q₂, p₂)`. -/
theorem twoPeakonProfileDeriv_comm (q₁ q₂ p₁ p₂ : ℝ → ℝ) (x t : ℝ) :
    twoPeakonProfileDeriv q₁ q₂ p₁ p₂ x t = twoPeakonProfileDeriv q₂ q₁ p₂ p₁ x t := add_comm _ _

private lemma continuous_peakonProfile (c q : ℝ) : Continuous (peakonProfile c q) := by
  have heq : peakonProfile c q = fun x ↦ c * Real.exp (-|x - q|) := funext (peakonProfile_def c q)
  rw [heq]; fun_prop

/-- Measurability of the real signum function `ODE.scalarSgn`. -/
@[fun_prop]
theorem measurable_scalarSgn : Measurable ODE.scalarSgn := by
  have heq : ODE.scalarSgn = fun x : ℝ ↦ if 0 < x then 1 else if x < 0 then -1 else 0 :=
    funext ODE.scalarSgn_def
  rw [heq]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private lemma aestronglyMeasurable_peakonProfileDeriv (c q : ℝ) :
    AEStronglyMeasurable (peakonProfileDeriv c q) volume := by
  have heq : peakonProfileDeriv c q = fun x ↦ -ODE.scalarSgn (x - q) * peakonProfile c q x :=
    funext (peakonProfileDeriv_def c q)
  rw [heq]
  exact ((measurable_scalarSgn.comp (measurable_id.sub measurable_const)).neg.mul
    (continuous_peakonProfile c q).measurable).aestronglyMeasurable

private lemma ae_ne (q : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ q := ae_iff.mpr (by simp)

private lemma peakonProfile_of_le (c : ℝ) {q x : ℝ} (hx : x ≤ q) :
    peakonProfile c q x = c * Real.exp (x - q) := by
  rw [peakonProfile_def, abs_of_nonpos (sub_nonpos.mpr hx), neg_neg]

private lemma peakonProfile_of_ge (c : ℝ) {q x : ℝ} (hx : q ≤ x) :
    peakonProfile c q x = c * Real.exp (-(x - q)) := by
  rw [peakonProfile_def, abs_of_nonneg (sub_nonneg.mpr hx)]

private lemma peakonProfileDeriv_of_lt (c : ℝ) {q x : ℝ} (hx : x < q) :
    peakonProfileDeriv c q x = c * Real.exp (x - q) := by
  rw [peakonProfileDeriv_def, ODE.scalarSgn_of_neg (sub_neg.mpr hx), peakonProfile_of_le c hx.le]
  ring

private lemma peakonProfileDeriv_of_gt (c : ℝ) {q x : ℝ} (hx : q < x) :
    peakonProfileDeriv c q x = -(c * Real.exp (-(x - q))) := by
  rw [peakonProfileDeriv_def, ODE.scalarSgn_of_pos (sub_pos.mpr hx), peakonProfile_of_ge c hx.le]
  ring

private lemma norm_peakonProfile_le (c q x : ℝ) : ‖peakonProfile c q x‖ ≤ |c| := by
  rw [peakonProfile_def, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg c)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))

private lemma norm_peakonProfileDeriv_le (c q x : ℝ) :
    ‖peakonProfileDeriv c q x‖ ≤ ‖peakonProfile c q x‖ := by
  rw [peakonProfileDeriv_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg]
  exact mul_le_of_le_one_left (abs_nonneg _) (ODE.abs_scalarSgn_le_one (x - q))

/-- Every single-peakon profile `x ↦ c exp(-|x - q|)` is Bochner integrable on `ℝ`. -/
theorem integrable_peakonProfile (c q : ℝ) : Integrable (peakonProfile c q) volume := by
  have hleft : IntegrableOn (peakonProfile 1 q) (Set.Iic q) volume := by
    refine IntegrableOn.congr_fun ((integrableOn_exp_Iic q).const_mul (Real.exp (-q)))
      (fun x hx ↦ ?_) measurableSet_Iic
    rw [peakonProfile_of_le 1 hx, one_mul, ← Real.exp_add, add_comm, ← sub_eq_add_neg]
  have hright : IntegrableOn (peakonProfile 1 q) (Set.Ioi q) volume := by
    refine IntegrableOn.congr_fun ((integrableOn_exp_neg_Ioi q).const_mul (Real.exp q))
      (fun x hx ↦ ?_) measurableSet_Ioi
    rw [peakonProfile_of_ge 1 hx.out.le, one_mul, ← Real.exp_add]
    congr 1; ring
  have h1 : Integrable (peakonProfile 1 q) volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := q), integrableOn_union]
    exact ⟨hleft, hright⟩
  have heq : peakonProfile c q = fun x ↦ c * peakonProfile 1 q x := by
    ext x; simp [peakonProfile_def]
  rw [heq]
  exact h1.const_mul c

/-- Every single-peakon profile belongs to `L^p(ℝ)` for all `1 ≤ p ≤ ∞`. -/
theorem memLp_peakonProfile (c q : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MemLp (peakonProfile c q) p volume := by
  have h1 : MemLp (peakonProfile 1 q) p volume := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · refine memLp_top_of_bound (continuous_peakonProfile 1 q).aestronglyMeasurable 1
        (.of_forall fun x ↦ ?_)
      simpa using norm_peakonProfile_le 1 q x
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      have hmeas : AEStronglyMeasurable (peakonProfile 1 q) volume :=
        (continuous_peakonProfile 1 q).aestronglyMeasurable
      rw [← integrable_norm_rpow_iff hmeas hp0 hp_top]
      have hp_real : 1 ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hp_top hp
      have hmeas_pow : AEStronglyMeasurable (fun x ↦ ‖peakonProfile 1 q x‖ ^ p.toReal) volume :=
        ((continuous_peakonProfile 1 q).norm.rpow_const
          fun _ ↦ Or.inr (zero_le_one.trans hp_real)).aestronglyMeasurable
      refine (integrable_peakonProfile 1 q).mono' hmeas_pow (.of_forall fun x ↦ ?_)
      have hpos : 0 ≤ peakonProfile 1 q x := by
        rw [peakonProfile_def, one_mul]; exact (Real.exp_pos _).le
      have hle1 : peakonProfile 1 q x ≤ 1 := by
        have h := norm_peakonProfile_le 1 q x
        rwa [Real.norm_eq_abs, abs_of_nonneg hpos, abs_one] at h
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_of_nonneg hpos]
      simpa using Real.rpow_le_rpow_of_exponent_ge' hpos hle1 zero_le_one hp_real
  have heq : peakonProfile c q = fun x ↦ c * peakonProfile 1 q x := by
    ext x; simp [peakonProfile_def]
  rw [heq]
  exact h1.const_mul c

/-- Every single-peakon profile belongs to `L³(ℝ)`. -/
theorem memLp_peakonProfile_three (c q : ℝ) : MemLp (peakonProfile c q) 3 volume :=
  memLp_peakonProfile c q (by norm_num)

/-- The spatial weak derivative `Papers.arxiv_2002_00399.peakonProfileDeriv` belongs to `L^p(ℝ)`
for `1 ≤ p`. -/
theorem memLp_peakonProfileDeriv (c q : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MemLp (peakonProfileDeriv c q) p volume :=
  (memLp_peakonProfile c q hp).mono (aestronglyMeasurable_peakonProfileDeriv c q)
    (.of_forall (norm_peakonProfileDeriv_le c q))

/-- The spatial weak derivative `Papers.arxiv_2002_00399.peakonProfileDeriv` belongs to `L³(ℝ)`. -/
theorem memLp_peakonProfileDeriv_three (c q : ℝ) : MemLp (peakonProfileDeriv c q) 3 volume :=
  memLp_peakonProfileDeriv c q (by norm_num)

/-- `Papers.arxiv_2002_00399.peakonProfileDeriv c q` is the weak spatial derivative of
`Papers.arxiv_2002_00399.peakonProfile c q` on `ℝ`. -/
theorem hasWeakLineDerivOn_peakonProfile (c q : ℝ) :
    TauCeti.HasWeakLineDerivOn volume ⊤ (peakonProfile c q) (peakonProfileDeriv c q) 1 := by
  have hu_int : Integrable (peakonProfile c q) volume := integrable_peakonProfile c q
  have hux_int : Integrable (peakonProfileDeriv c q) volume :=
    memLp_one_iff_integrable.mp (memLp_peakonProfileDeriv c q le_rfl)
  rw [TauCeti.hasWeakLineDerivOn_iff (hu_int.locallyIntegrable.locallyIntegrableOn _)
    (hux_int.locallyIntegrable.locallyIntegrableOn _)]
  intro φ hφ hφc _
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφ_line : ∀ x, lineDeriv ℝ φ x 1 = deriv φ x := fun x ↦ by
    rw [(hφd x).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]
  have hi1 : Integrable (fun x ↦ lineDeriv ℝ φ x 1 • peakonProfile c q x) volume := by
    have hcd : Continuous fun x ↦ lineDeriv ℝ φ x 1 := by
      simp_rw [hφ_line]; exact hφ.continuous_deriv (by simp)
    have hcs : HasCompactSupport fun x ↦ lineDeriv ℝ φ x 1 := by
      simp_rw [hφ_line]; exact hφc.deriv
    obtain ⟨x₁, hx₁⟩ := hcd.norm.exists_forall_ge_of_hasCompactSupport hcs.norm
    exact hu_int.smul_of_top_right
      (hcs.memLp_of_bound hcd.aestronglyMeasurable ‖lineDeriv ℝ φ x₁ 1‖ (.of_forall hx₁))
  have hi2 : Integrable (fun x ↦ φ x • peakonProfileDeriv c q x) volume := by
    obtain ⟨x₂, hx₂⟩ := hφ.continuous.norm.exists_forall_ge_of_hasCompactSupport hφc.norm
    exact hux_int.smul_of_top_right
      (hφc.memLp_of_bound hφ.continuous.aestronglyMeasurable ‖φ x₂‖ (.of_forall hx₂))
  suffices hsum : (∫ x, (lineDeriv ℝ φ x 1 • peakonProfile c q x +
      φ x • peakonProfileDeriv c q x)) = 0 by
    rw [integral_add hi1 hi2] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  have hint : Integrable (fun x ↦ lineDeriv ℝ φ x 1 • peakonProfile c q x +
      φ x • peakonProfileDeriv c q x) volume := hi1.add hi2
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := q) hint.integrableOn hint.integrableOn]
  let fL : ℝ → ℝ := fun x ↦ φ x * (c * Real.exp (x - q))
  let fL' : ℝ → ℝ := fun x ↦ deriv φ x * (c * Real.exp (x - q)) + φ x * (c * Real.exp (x - q))
  have hfL_deriv : ∀ x, HasDerivAt fL (fL' x) x := fun x ↦ by
    have hexp : HasDerivAt (fun y ↦ c * Real.exp (y - q)) (c * Real.exp (x - q)) x :=
      ((((hasDerivAt_id' x).sub_const q).exp).const_mul c).congr_deriv (by ring)
    exact (hφd x).hasDerivAt.mul hexp
  have hfL_cs : HasCompactSupport fL := hφc.mul_right
  have hfL_bot : Tendsto fL atBot (𝓝 0) := by
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hfL_cs
    exact (hfL_cs.filter_mono atBot_le_cocompact).tendsto
  have hIic_ae : ∀ᵐ x ∂volume, x ∈ Set.Iic q →
      lineDeriv ℝ φ x 1 • peakonProfile c q x + φ x • peakonProfileDeriv c q x = fL' x := by
    filter_upwards [ae_ne q] with x hxne hxle
    have hxlt : x < q := lt_of_le_of_ne hxle hxne
    simp only [fL', hφ_line, smul_eq_mul, peakonProfile_of_le c hxle,
      peakonProfileDeriv_of_lt c hxlt]
  have hIic_int : IntegrableOn fL' (Set.Iic q) volume :=
    hint.integrableOn.congr_fun_ae (ae_restrict_iff' measurableSet_Iic |>.mpr hIic_ae)
  have hIic_val : (∫ x in Set.Iic q,
      (lineDeriv ℝ φ x 1 • peakonProfile c q x + φ x • peakonProfileDeriv c q x)) = φ q * c := by
    rw [setIntegral_congr_ae measurableSet_Iic hIic_ae,
      integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ ↦ hfL_deriv x) hIic_int hfL_bot]
    simp [fL]
  let fR : ℝ → ℝ := fun x ↦ φ x * (c * Real.exp (-(x - q)))
  let fR' : ℝ → ℝ := fun x ↦ deriv φ x * (c * Real.exp (-(x - q))) +
    φ x * -(c * Real.exp (-(x - q)))
  have hfR_deriv : ∀ x, HasDerivAt fR (fR' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ -(y - q)) (-1) x :=
      (((hasDerivAt_id x).sub_const q).fun_neg).congr_deriv (by ring)
    have hexp : HasDerivAt (fun y ↦ c * Real.exp (-(y - q))) (-(c * Real.exp (-(x - q)))) x :=
      ((h1.exp).const_mul c).congr_deriv (by ring)
    exact (hφd x).hasDerivAt.mul hexp
  have hfR_cs : HasCompactSupport fR := hφc.mul_right
  have hfR_top : Tendsto fR atTop (𝓝 0) := by
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hfR_cs
    exact (hfR_cs.filter_mono atTop_le_cocompact).tendsto
  have hIoi_eq : Set.EqOn
      (fun x ↦ lineDeriv ℝ φ x 1 • peakonProfile c q x + φ x • peakonProfileDeriv c q x)
      fR' (Set.Ioi q) := fun x hx ↦ by
    simp only [fR', hφ_line, smul_eq_mul, peakonProfile_of_ge c hx.out.le,
      peakonProfileDeriv_of_gt c hx]
  have hIoi_int : IntegrableOn fR' (Set.Ioi q) volume :=
    hint.integrableOn.congr_fun hIoi_eq measurableSet_Ioi
  have hIoi_val : (∫ x in Set.Ioi q,
      (lineDeriv ℝ φ x 1 • peakonProfile c q x + φ x • peakonProfileDeriv c q x)) =
      -(φ q * c) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hIoi_eq,
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hfR_deriv x) hIoi_int hfR_top]
    simp [fR]
  rw [hIic_val, hIoi_val, add_neg_cancel]

/-- At each time `t`, the two-peakon profile belongs to `L³(ℝ)`. -/
theorem memLp_twoPeakonProfile_three (q₁ q₂ p₁ p₂ : ℝ → ℝ) (t : ℝ) :
    MemLp (fun x ↦ twoPeakonProfile q₁ q₂ p₁ p₂ x t) 3 volume := by
  have heq : (fun x ↦ twoPeakonProfile q₁ q₂ p₁ p₂ x t) =
      peakonProfile (p₁ t) (q₁ t) + peakonProfile (p₂ t) (q₂ t) :=
    funext fun x ↦ twoPeakonProfile_def q₁ q₂ p₁ p₂ x t
  rw [heq]
  exact (memLp_peakonProfile_three (p₁ t) (q₁ t)).add (memLp_peakonProfile_three (p₂ t) (q₂ t))

/-- At each time `t`, the two-peakon spatial weak derivative belongs to `L³(ℝ)`. -/
theorem memLp_twoPeakonProfileDeriv_three (q₁ q₂ p₁ p₂ : ℝ → ℝ) (t : ℝ) :
    MemLp (fun x ↦ twoPeakonProfileDeriv q₁ q₂ p₁ p₂ x t) 3 volume := by
  have heq : (fun x ↦ twoPeakonProfileDeriv q₁ q₂ p₁ p₂ x t) =
      peakonProfileDeriv (p₁ t) (q₁ t) + peakonProfileDeriv (p₂ t) (q₂ t) :=
    funext fun x ↦ twoPeakonProfileDeriv_def q₁ q₂ p₁ p₂ x t
  rw [heq]
  exact (memLp_peakonProfileDeriv_three (p₁ t) (q₁ t)).add
    (memLp_peakonProfileDeriv_three (p₂ t) (q₂ t))

/-- At each time `t`, `Papers.arxiv_2002_00399.twoPeakonProfileDeriv` is the spatial weak
derivative of `Papers.arxiv_2002_00399.twoPeakonProfile` on `ℝ`. -/
theorem hasWeakLineDerivOn_twoPeakonProfile (q₁ q₂ p₁ p₂ : ℝ → ℝ) (t : ℝ) :
    TauCeti.HasWeakLineDerivOn volume ⊤ (fun x ↦ twoPeakonProfile q₁ q₂ p₁ p₂ x t)
      (fun x ↦ twoPeakonProfileDeriv q₁ q₂ p₁ p₂ x t) 1 := by
  have hu : (fun x ↦ twoPeakonProfile q₁ q₂ p₁ p₂ x t) =
      peakonProfile (p₁ t) (q₁ t) + peakonProfile (p₂ t) (q₂ t) :=
    funext fun x ↦ twoPeakonProfile_def q₁ q₂ p₁ p₂ x t
  have hux : (fun x ↦ twoPeakonProfileDeriv q₁ q₂ p₁ p₂ x t) =
      peakonProfileDeriv (p₁ t) (q₁ t) + peakonProfileDeriv (p₂ t) (q₂ t) :=
    funext fun x ↦ twoPeakonProfileDeriv_def q₁ q₂ p₁ p₂ x t
  rw [hu, hux]
  exact (hasWeakLineDerivOn_peakonProfile (p₁ t) (q₁ t)).add
    (hasWeakLineDerivOn_peakonProfile (p₂ t) (q₂ t))

/-! ## 2. Exact Distributional Pairings on `(1 - ∂_x²) ψ` -/

private lemma schwartz_hasDerivAt (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasDerivAt (ψ : ℝ → ℂ) (∂_{(1 : ℝ)} ψ x) x := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  exact ψ.differentiableAt.hasDerivAt

private lemma schwartz_tendsto_atBot (ψ : 𝓢(ℝ, ℂ)) : Tendsto (ψ : ℝ → ℂ) atBot (𝓝 0) :=
  ψ.tendsto_cocompact.mono_left atBot_le_cocompact

private lemma schwartz_tendsto_atTop (ψ : 𝓢(ℝ, ℂ)) : Tendsto (ψ : ℝ → ℂ) atTop (𝓝 0) :=
  ψ.tendsto_cocompact.mono_left atTop_le_cocompact

private lemma tendsto_exp_sub_atBot (q : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.exp (x - q)) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right atBot (-q) tendsto_id)

private lemma tendsto_exp_neg_sub_atTop (q : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.exp (-(x - q))) atTop (𝓝 0) := by
  have heq : (fun x : ℝ ↦ Real.exp (-(x - q))) = fun x : ℝ ↦ Real.exp (-x + q) :=
    funext fun _ ↦ by ring_nf
  rw [heq]
  exact Real.tendsto_exp_atBot.comp
    (tendsto_atBot_add_const_right atTop q tendsto_neg_atTop_atBot)

/-- Pairing the tempered distribution of a single peakon `x ↦ c exp(-|x - q|)` against
`(1 - ∂_x²) ψ` extracts the scaled point evaluation `2 c ψ(q)`. -/
theorem memLpToDistr_peakonProfile_apply_sub_lineDerivOp_two (c q : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    memLpToDistr (memLp_peakonProfile_three c q) (ψ - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ)) =
      2 * (c : ℂ) * ψ q := by
  set φ : 𝓢(ℝ, ℂ) := ψ - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ)
  rw [memLpToDistr_apply]
  have hint := integrable_schwartz_mul_memLp (memLp_peakonProfile_three c q) φ
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := q) hint.integrableOn hint.integrableOn]
  let fL : ℝ → ℂ := fun x ↦ ((c * Real.exp (x - q) : ℝ) : ℂ) * (ψ x - ∂_{(1 : ℝ)} ψ x)
  let fL' : ℝ → ℂ := fun x ↦ φ x * ((c * Real.exp (x - q) : ℝ) : ℂ)
  have hfL_deriv : ∀ x, HasDerivAt fL (fL' x) x := fun x ↦ by
    have hexp : HasDerivAt (fun y : ℝ ↦ ((c * Real.exp (y - q) : ℝ) : ℂ))
        ((c * Real.exp (x - q) : ℝ) : ℂ) x :=
      (((((hasDerivAt_id' x).sub_const q).exp).const_mul c).ofReal_comp).congr_deriv
        (by push_cast; ring)
    have hψ' := (schwartz_hasDerivAt ψ x).fun_sub (schwartz_hasDerivAt (∂_{(1 : ℝ)} ψ) x)
    exact (hexp.mul hψ').congr_deriv (by simp only [fL', φ, sub_apply]; ring)
  have hfL_bot : Tendsto fL atBot (𝓝 0) := by
    have hc0 : Tendsto (fun x : ℝ ↦ ((c * Real.exp (x - q) : ℝ) : ℂ)) atBot (𝓝 0) := by
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa using tendsto_const_nhds.mul (tendsto_exp_sub_atBot q) :
          Tendsto (fun x : ℝ ↦ c * Real.exp (x - q)) atBot (𝓝 0))
    simpa [fL] using hc0.mul
      ((schwartz_tendsto_atBot ψ).sub (schwartz_tendsto_atBot (∂_{(1 : ℝ)} ψ)))
  have hIic_eq : Set.EqOn (fun x ↦ φ x * (peakonProfile c q x : ℂ)) fL' (Set.Iic q) :=
    fun x hx ↦ by simp [fL', peakonProfile_of_le c hx]
  have hIic_val : (∫ x in Set.Iic q, φ x * (peakonProfile c q x : ℂ)) =
      (c : ℂ) * (ψ q - ∂_{(1 : ℝ)} ψ q) := by
    rw [setIntegral_congr_fun measurableSet_Iic hIic_eq,
      integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ ↦ hfL_deriv x)
        (hint.integrableOn.congr_fun hIic_eq measurableSet_Iic) hfL_bot]
    simp [fL]
  let fR : ℝ → ℂ := fun x ↦ -((c * Real.exp (-(x - q)) : ℝ) : ℂ) * (ψ x + ∂_{(1 : ℝ)} ψ x)
  let fR' : ℝ → ℂ := fun x ↦ φ x * ((c * Real.exp (-(x - q)) : ℝ) : ℂ)
  have hfR_deriv : ∀ x, HasDerivAt fR (fR' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y - q)) (-1) x :=
      (((hasDerivAt_id x).sub_const q).fun_neg).congr_deriv (by ring)
    have hexp : HasDerivAt (fun y : ℝ ↦ -((c * Real.exp (-(y - q)) : ℝ) : ℂ))
        ((c * Real.exp (-(x - q)) : ℝ) : ℂ) x :=
      ((((h1.exp).const_mul c).ofReal_comp).fun_neg).congr_deriv (by push_cast; ring)
    have hψ' := (schwartz_hasDerivAt ψ x).fun_add (schwartz_hasDerivAt (∂_{(1 : ℝ)} ψ) x)
    exact (hexp.mul hψ').congr_deriv (by simp only [fR', φ, sub_apply]; ring)
  have hfR_top : Tendsto fR atTop (𝓝 0) := by
    have hc0 : Tendsto (fun x : ℝ ↦ -((c * Real.exp (-(x - q)) : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (by simpa using tendsto_const_nhds.mul (tendsto_exp_neg_sub_atTop q) :
            Tendsto (fun x : ℝ ↦ c * Real.exp (-(x - q))) atTop (𝓝 0))).neg
    simpa [fR] using hc0.mul
      ((schwartz_tendsto_atTop ψ).add (schwartz_tendsto_atTop (∂_{(1 : ℝ)} ψ)))
  have hIoi_eq : Set.EqOn (fun x ↦ φ x * (peakonProfile c q x : ℂ)) fR' (Set.Ioi q) :=
    fun x hx ↦ by simp [fR', peakonProfile_of_ge c hx.out.le]
  have hIoi_val : (∫ x in Set.Ioi q, φ x * (peakonProfile c q x : ℂ)) =
      (c : ℂ) * (ψ q + ∂_{(1 : ℝ)} ψ q) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hIoi_eq,
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hfR_deriv x)
        (hint.integrableOn.congr_fun hIoi_eq measurableSet_Ioi) hfR_top]
    simp [fR]
  rw [hIic_val, hIoi_val]; ring

/-- Pairing the tempered distribution of a two-peakon profile against `(1 - ∂_x²) ψ` extracts
`2 p₁(t) ψ(q₁(t)) + 2 p₂(t) ψ(q₂(t))`. -/
theorem memLpToDistr_twoPeakonProfile_apply_sub_lineDerivOp_two
    (q₁ q₂ p₁ p₂ : ℝ → ℝ) (t : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    memLpToDistr (memLp_twoPeakonProfile_three q₁ q₂ p₁ p₂ t)
      (ψ - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ)) =
      2 * (p₁ t : ℂ) * ψ (q₁ t) + 2 * (p₂ t : ℂ) * ψ (q₂ t) := by
  have hcongr := memLpToDistr_congr_ae (memLp_twoPeakonProfile_three q₁ q₂ p₁ p₂ t)
    ((memLp_peakonProfile_three (p₁ t) (q₁ t)).add (memLp_peakonProfile_three (p₂ t) (q₂ t)))
    (.of_forall fun x ↦ twoPeakonProfile_def q₁ q₂ p₁ p₂ x t)
  rw [hcongr, memLpToDistr_add (memLp_peakonProfile_three (p₁ t) (q₁ t))
    (memLp_peakonProfile_three (p₂ t) (q₂ t)), add_apply,
    memLpToDistr_peakonProfile_apply_sub_lineDerivOp_two,
    memLpToDistr_peakonProfile_apply_sub_lineDerivOp_two]

private def abPolyP (b u v : ℝ) : ℝ := (3 - b) / 3 * u ^ 3 + (b - 2) / 2 * u * v ^ 2

private def abPolyQ (a u v : ℝ) : ℝ := -(u ^ 2 * v) + a * v ^ 3

private def abAntideriv (a b : ℝ) (ψ : 𝓢(ℝ, ℂ)) (u v : ℝ → ℝ) (x : ℝ) : ℂ :=
  (abPolyP b (u x) (v x) : ℂ) * ψ x + (abPolyQ a (u x) (v x) : ℂ) * ∂_{(1 : ℝ)} ψ x

private def abIntegrand (a b : ℝ) (ψ : 𝓢(ℝ, ℂ)) (u v : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((u x ^ 2 * v x - a * v x ^ 3 : ℝ) : ℂ) * (ψ x - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) x) -
    ((b / 3 * u x ^ 3 + (6 - 6 * a - b) / 2 * u x * v x ^ 2 : ℝ) : ℂ) * ∂_{(1 : ℝ)} ψ x +
    (((2 * a + b - 2) / 2 * v x ^ 3 : ℝ) : ℂ) * ψ x

private lemma abSpatialOp_eq_integral_abIntegrand (a b : ℝ) {u ux : ℝ → ℝ}
    (hu : MemLp u 3 volume) (hux : MemLp ux 3 volume) (ψ : 𝓢(ℝ, ℂ)) :
    Integrable (abIntegrand a b ψ u ux) volume ∧
      abSpatialOp a b hu hux (ψ - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ)) =
        ∫ x : ℝ, abIntegrand a b ψ u ux x := by
  set φ : 𝓢(ℝ, ℂ) := ψ - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ)
  have hi1 : Integrable (fun x : ℝ ↦ ((u x ^ 2 * ux x - a * ux x ^ 3 : ℝ) : ℂ) *
      (ψ x - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) x)) volume := by
    have h := (integrable_schwartz_mul_memLp (memLp_one_sq_mul hu hux) φ).sub
      ((integrable_schwartz_mul_memLp (memLp_one_cube hux) φ).const_mul (a : ℂ))
    exact h.congr (.of_forall fun x ↦ by simp only [φ, sub_apply, Pi.sub_apply]; push_cast; ring)
  have hi2 : Integrable (fun x : ℝ ↦
      ((b / 3 * u x ^ 3 + (6 - 6 * a - b) / 2 * u x * ux x ^ 2 : ℝ) : ℂ) *
        ∂_{(1 : ℝ)} ψ x) volume := by
    have h := ((integrable_schwartz_mul_memLp (memLp_one_cube hu) (∂_{(1 : ℝ)} ψ)).const_mul
      ((b / 3 : ℝ) : ℂ)).add
      ((integrable_schwartz_mul_memLp (memLp_one_mul_sq hu hux) (∂_{(1 : ℝ)} ψ)).const_mul
        (((6 - 6 * a - b) / 2 : ℝ) : ℂ))
    exact h.congr (.of_forall fun x ↦ by simp only [Pi.add_apply]; push_cast; ring)
  have hi3 : Integrable (fun x : ℝ ↦
      (((2 * a + b - 2) / 2 * ux x ^ 3 : ℝ) : ℂ) * ψ x) volume := by
    have h := (integrable_schwartz_mul_memLp (memLp_one_cube hux) ψ).const_mul
      (((2 * a + b - 2) / 2 : ℝ) : ℂ)
    exact h.congr (.of_forall fun x ↦ by push_cast; ring)
  have hi12 : Integrable (fun x : ℝ ↦
      ((u x ^ 2 * ux x - a * ux x ^ 3 : ℝ) : ℂ) * (ψ x - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) x) -
        ((b / 3 * u x ^ 3 + (6 - 6 * a - b) / 2 * u x * ux x ^ 2 : ℝ) : ℂ) *
          ∂_{(1 : ℝ)} ψ x) volume := hi1.sub hi2
  refine ⟨hi12.add hi3, ?_⟩
  rw [abSpatialOp_apply_sub_lineDerivOp_two, ← integral_sub hi1 hi2, ← integral_add hi12 hi3]
  rfl

private lemma hasDerivAt_abAntideriv (a b : ℝ) (ψ : 𝓢(ℝ, ℂ)) {u v : ℝ → ℝ} {x : ℝ}
    (hu : HasDerivAt u (v x) x) (hv : HasDerivAt v (u x) x) :
    HasDerivAt (abAntideriv a b ψ u v) (abIntegrand a b ψ u v x) x := by
  have hu3 : HasDerivAt (fun y ↦ u y ^ 3) (3 * u x ^ 2 * v x) x :=
    (hu.fun_pow 3).congr_deriv (by push_cast; ring)
  have hv3 : HasDerivAt (fun y ↦ v y ^ 3) (3 * v x ^ 2 * u x) x :=
    (hv.fun_pow 3).congr_deriv (by push_cast; ring)
  have huv2 : HasDerivAt (fun y ↦ (b - 2) / 2 * u y * v y ^ 2)
      ((b - 2) / 2 * (v x * v x ^ 2 + u x * (2 * v x * u x))) x := by
    have hv2 : HasDerivAt (fun y ↦ v y ^ 2) (2 * v x * u x) x :=
      (hv.fun_pow 2).congr_deriv (by push_cast; ring)
    exact ((hu.const_mul ((b - 2) / 2)).mul hv2).congr_deriv (by ring)
  have hu2v : HasDerivAt (fun y ↦ -(u y ^ 2 * v y))
      (-((2 * u x * v x) * v x + u x ^ 2 * u x)) x := by
    have hu2 : HasDerivAt (fun y ↦ u y ^ 2) (2 * u x * v x) x :=
      (hu.fun_pow 2).congr_deriv (by push_cast; ring)
    exact (hu2.mul hv).fun_neg
  have hP : HasDerivAt (fun y ↦ (abPolyP b (u y) (v y) : ℂ))
      ((((3 - b) / 3 * (3 * u x ^ 2 * v x) +
        (b - 2) / 2 * (v x * v x ^ 2 + u x * (2 * v x * u x)) : ℝ) : ℂ)) x :=
    ((hu3.const_mul ((3 - b) / 3)).fun_add huv2).ofReal_comp
  have hQ : HasDerivAt (fun y ↦ (abPolyQ a (u y) (v y) : ℂ))
      (((-((2 * u x * v x) * v x + u x ^ 2 * u x) + a * (3 * v x ^ 2 * u x) : ℝ) : ℂ)) x :=
    (hu2v.fun_add (hv3.const_mul a)).ofReal_comp
  exact ((hP.mul (schwartz_hasDerivAt ψ x)).fun_add
    (hQ.mul (schwartz_hasDerivAt (∂_{(1 : ℝ)} ψ) x))).congr_deriv (by
      simp only [abIntegrand, abPolyP, abPolyQ]; push_cast; ring)

private lemma tendsto_abAntideriv_zero (a b : ℝ) (ψ : 𝓢(ℝ, ℂ)) {u v : ℝ → ℝ} {l : Filter ℝ}
    (hu : Tendsto u l (𝓝 0)) (hv : Tendsto v l (𝓝 0))
    (hψ : Tendsto (ψ : ℝ → ℂ) l (𝓝 0))
    (hdψ : Tendsto ((∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) l (𝓝 0)) :
    Tendsto (abAntideriv a b ψ u v) l (𝓝 0) := by
  have hPc : Continuous (fun p : ℝ × ℝ ↦ (abPolyP b p.1 p.2 : ℂ)) := by
    unfold abPolyP; fun_prop
  have hQc : Continuous (fun p : ℝ × ℝ ↦ (abPolyQ a p.1 p.2 : ℂ)) := by
    unfold abPolyQ; fun_prop
  have hP0 : Tendsto (fun x ↦ (abPolyP b (u x) (v x) : ℂ)) l (𝓝 0) := by
    have h := (hPc.tendsto (0, 0)).comp (hu.prodMk_nhds hv)
    simpa [Function.comp_def, abPolyP] using h
  have hQ0 : Tendsto (fun x ↦ (abPolyQ a (u x) (v x) : ℂ)) l (𝓝 0) := by
    have h := (hQc.tendsto (0, 0)).comp (hu.prodMk_nhds hv)
    simpa [Function.comp_def, abPolyQ] using h
  unfold abAntideriv
  simpa using (hP0.mul hψ).add (hQ0.mul hdψ)

private lemma abSpatialOp_twoPeakonProfile_of_lt (a b : ℝ) {q₁ q₂ : ℝ} (hq : q₁ < q₂)
    (p₁ p₂ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    abSpatialOp a b
      (memLp_twoPeakonProfile_three (fun _ ↦ q₁) (fun _ ↦ q₂) (fun _ ↦ p₁) (fun _ ↦ p₂) 0)
      (memLp_twoPeakonProfileDeriv_three (fun _ ↦ q₁) (fun _ ↦ q₂) (fun _ ↦ p₁) (fun _ ↦ p₂) 0)
      (ψ - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ)) =
      -(2 * (twoPeakonP1RHS b q₁ q₂ p₁ p₂ : ℂ) * ψ q₁ +
        2 * ((p₁ * twoPeakonQ1RHS a q₁ q₂ p₁ p₂ : ℝ) : ℂ) * ∂_{(1 : ℝ)} ψ q₁ +
        2 * (twoPeakonP2RHS b q₁ q₂ p₁ p₂ : ℂ) * ψ q₂ +
        2 * ((p₂ * twoPeakonQ2RHS a q₁ q₂ p₁ p₂ : ℝ) : ℂ) * ∂_{(1 : ℝ)} ψ q₂) := by
  set u := fun x ↦ twoPeakonProfile (fun _ ↦ q₁) (fun _ ↦ q₂) (fun _ ↦ p₁) (fun _ ↦ p₂) x 0
  set ux := fun x ↦ twoPeakonProfileDeriv (fun _ ↦ q₁) (fun _ ↦ q₂) (fun _ ↦ p₁) (fun _ ↦ p₂) x 0
  obtain ⟨hint, heq_op⟩ := abSpatialOp_eq_integral_abIntegrand a b
    (memLp_twoPeakonProfile_three (fun _ ↦ q₁) (fun _ ↦ q₂) (fun _ ↦ p₁) (fun _ ↦ p₂) 0)
    (memLp_twoPeakonProfileDeriv_three (fun _ ↦ q₁) (fun _ ↦ q₂) (fun _ ↦ p₁) (fun _ ↦ p₂) 0) ψ
  rw [heq_op, ← intervalIntegral.integral_Iic_add_Ioi (b := q₂) hint.integrableOn hint.integrableOn,
    ← Set.Iic_union_Ioc_eq_Iic hq.le,
    setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint.integrableOn
      hint.integrableOn]
  -- Left region (-∞, q₁]
  let uL : ℝ → ℝ := fun x ↦ p₁ * Real.exp (x - q₁) + p₂ * Real.exp (x - q₂)
  have huL_deriv : ∀ x, HasDerivAt uL (uL x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ p₁ * Real.exp (y - q₁)) (p₁ * Real.exp (x - q₁)) x :=
      ((((hasDerivAt_id' x).sub_const q₁).exp).const_mul p₁).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y ↦ p₂ * Real.exp (y - q₂)) (p₂ * Real.exp (x - q₂)) x :=
      ((((hasDerivAt_id' x).sub_const q₂).exp).const_mul p₂).congr_deriv (by ring)
    exact h1.fun_add h2
  have huL_bot : Tendsto uL atBot (𝓝 0) := by
    simpa [uL] using (tendsto_const_nhds.mul (tendsto_exp_sub_atBot q₁)).add
      (tendsto_const_nhds.mul (tendsto_exp_sub_atBot q₂))
  have hFL_bot : Tendsto (abAntideriv a b ψ uL uL) atBot (𝓝 0) :=
    tendsto_abAntideriv_zero a b ψ huL_bot huL_bot (schwartz_tendsto_atBot ψ)
      (schwartz_tendsto_atBot (∂_{(1 : ℝ)} ψ))
  have hL_ae : ∀ᵐ x ∂volume, x ∈ Set.Iic q₁ →
      abIntegrand a b ψ u ux x = abIntegrand a b ψ uL uL x := by
    filter_upwards [ae_ne q₁] with x hxne hxle
    have hx1 : x < q₁ := lt_of_le_of_ne hxle hxne
    have hx2 : x < q₂ := hx1.trans hq
    have hu_eq : u x = uL x := by
      simp [u, uL, twoPeakonProfile_def, peakonProfile_of_le _ hx1.le, peakonProfile_of_le _ hx2.le]
    have hux_eq : ux x = uL x := by
      simp [ux, uL, twoPeakonProfileDeriv_def, peakonProfileDeriv_of_lt _ hx1,
        peakonProfileDeriv_of_lt _ hx2]
    simp only [abIntegrand, hu_eq, hux_eq]
  have hL_int : IntegrableOn (abIntegrand a b ψ uL uL) (Set.Iic q₁) volume :=
    hint.integrableOn.congr_fun_ae (ae_restrict_iff' measurableSet_Iic |>.mpr hL_ae)
  have hL_val : (∫ x in Set.Iic q₁, abIntegrand a b ψ u ux x) =
      abAntideriv a b ψ uL uL q₁ := by
    rw [setIntegral_congr_ae measurableSet_Iic hL_ae,
      integral_Iic_of_hasDerivAt_of_tendsto'
        (fun x _ ↦ hasDerivAt_abAntideriv a b ψ (huL_deriv x) (huL_deriv x)) hL_int hFL_bot,
      sub_zero]
  -- Middle region [q₁, q₂]
  let uM : ℝ → ℝ := fun x ↦ p₁ * Real.exp (-(x - q₁)) + p₂ * Real.exp (x - q₂)
  let vM : ℝ → ℝ := fun x ↦ -(p₁ * Real.exp (-(x - q₁))) + p₂ * Real.exp (x - q₂)
  have huM_deriv : ∀ x, HasDerivAt uM (vM x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ -(y - q₁)) (-1) x :=
      (((hasDerivAt_id' x).sub_const q₁).fun_neg).congr_deriv (by ring)
    have he1 : HasDerivAt (fun y ↦ p₁ * Real.exp (-(y - q₁))) (-(p₁ * Real.exp (-(x - q₁)))) x :=
      ((h1.exp).const_mul p₁).congr_deriv (by ring)
    have he2 : HasDerivAt (fun y ↦ p₂ * Real.exp (y - q₂)) (p₂ * Real.exp (x - q₂)) x :=
      ((((hasDerivAt_id' x).sub_const q₂).exp).const_mul p₂).congr_deriv (by ring)
    exact he1.fun_add he2
  have hvM_deriv : ∀ x, HasDerivAt vM (uM x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ -(y - q₁)) (-1) x :=
      (((hasDerivAt_id' x).sub_const q₁).fun_neg).congr_deriv (by ring)
    have he1 : HasDerivAt (fun y ↦ -(p₁ * Real.exp (-(y - q₁)))) (p₁ * Real.exp (-(x - q₁))) x :=
      (((h1.exp).const_mul p₁).fun_neg).congr_deriv (by ring)
    have he2 : HasDerivAt (fun y ↦ p₂ * Real.exp (y - q₂)) (p₂ * Real.exp (x - q₂)) x :=
      ((((hasDerivAt_id' x).sub_const q₂).exp).const_mul p₂).congr_deriv (by ring)
    exact he1.fun_add he2
  have hM_ae : ∀ᵐ x ∂volume, x ∈ Set.Ioc q₁ q₂ →
      abIntegrand a b ψ u ux x = abIntegrand a b ψ uM vM x := by
    filter_upwards [ae_ne q₂] with x hxne hxmem
    have hx1 : q₁ < x := hxmem.1
    have hx2 : x < q₂ := lt_of_le_of_ne hxmem.2 hxne
    have hu_eq : u x = uM x := by
      simp [u, uM, twoPeakonProfile_def, peakonProfile_of_ge _ hx1.le, peakonProfile_of_le _ hx2.le]
    have hux_eq : ux x = vM x := by
      simp [ux, vM, twoPeakonProfileDeriv_def, peakonProfileDeriv_of_gt _ hx1,
        peakonProfileDeriv_of_lt _ hx2]
    simp only [abIntegrand, hu_eq, hux_eq]
  have hM_int : IntegrableOn (abIntegrand a b ψ uM vM) (Set.Ioc q₁ q₂) volume :=
    hint.integrableOn.congr_fun_ae (ae_restrict_iff' measurableSet_Ioc |>.mpr hM_ae)
  have hM_val : (∫ x in Set.Ioc q₁ q₂, abIntegrand a b ψ u ux x) =
      abAntideriv a b ψ uM vM q₂ - abAntideriv a b ψ uM vM q₁ := by
    rw [setIntegral_congr_ae measurableSet_Ioc hM_ae, ← intervalIntegral.integral_of_le hq.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_abAntideriv a b ψ (huM_deriv x) (hvM_deriv x))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hq.le).mpr hM_int)
  -- Right region (q₂, +∞)
  let uR : ℝ → ℝ := fun x ↦ p₁ * Real.exp (-(x - q₁)) + p₂ * Real.exp (-(x - q₂))
  let vR : ℝ → ℝ := fun x ↦ -uR x
  have huR_deriv : ∀ x, HasDerivAt uR (vR x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ -(y - q₁)) (-1) x :=
      (((hasDerivAt_id x).sub_const q₁).fun_neg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y ↦ -(y - q₂)) (-1) x :=
      (((hasDerivAt_id x).sub_const q₂).fun_neg).congr_deriv (by ring)
    have he1 : HasDerivAt (fun y ↦ p₁ * Real.exp (-(y - q₁))) (-(p₁ * Real.exp (-(x - q₁)))) x :=
      ((h1.exp).const_mul p₁).congr_deriv (by ring)
    have he2 : HasDerivAt (fun y ↦ p₂ * Real.exp (-(y - q₂))) (-(p₂ * Real.exp (-(x - q₂)))) x :=
      ((h2.exp).const_mul p₂).congr_deriv (by ring)
    exact (he1.fun_add he2).congr_deriv (by simp [vR, uR]; ring)
  have hvR_deriv : ∀ x, HasDerivAt vR (uR x) x := fun x ↦
    (huR_deriv x).fun_neg.congr_deriv (by simp [vR])
  have huR_top : Tendsto uR atTop (𝓝 0) := by
    simpa [uR] using (tendsto_const_nhds.mul (tendsto_exp_neg_sub_atTop q₁)).add
      (tendsto_const_nhds.mul (tendsto_exp_neg_sub_atTop q₂))
  have hvR_top : Tendsto vR atTop (𝓝 0) := by simpa [vR] using huR_top.neg
  have hFR_top : Tendsto (abAntideriv a b ψ uR vR) atTop (𝓝 0) :=
    tendsto_abAntideriv_zero a b ψ huR_top hvR_top (schwartz_tendsto_atTop ψ)
      (schwartz_tendsto_atTop (∂_{(1 : ℝ)} ψ))
  have hR_eq : Set.EqOn (abIntegrand a b ψ u ux) (abIntegrand a b ψ uR vR) (Set.Ioi q₂) :=
    fun x hx ↦ by
      have hx2 : q₂ < x := hx
      have hx1 : q₁ < x := hq.trans hx2
      have hu_eq : u x = uR x := by
        simp [u, uR, twoPeakonProfile_def, peakonProfile_of_ge _ hx1.le,
          peakonProfile_of_ge _ hx2.le]
      have hux_eq : ux x = vR x := by
        simp [ux, vR, uR, twoPeakonProfileDeriv_def, peakonProfileDeriv_of_gt _ hx1,
          peakonProfileDeriv_of_gt _ hx2]
        ring
      simp only [abIntegrand, hu_eq, hux_eq]
  have hR_int : IntegrableOn (abIntegrand a b ψ uR vR) (Set.Ioi q₂) volume :=
    hint.integrableOn.congr_fun hR_eq measurableSet_Ioi
  have hR_val : (∫ x in Set.Ioi q₂, abIntegrand a b ψ u ux x) =
      -abAntideriv a b ψ uR vR q₂ := by
    rw [setIntegral_congr_fun measurableSet_Ioi hR_eq,
      integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun x _ ↦ hasDerivAt_abAntideriv a b ψ (huR_deriv x) (hvR_deriv x)) hR_int hFR_top,
      zero_sub]
  -- Combine all 3 regions and simplify boundary jumps
  rw [hL_val, hM_val, hR_val]
  have habs : |q₁ - q₂| = q₂ - q₁ := by rw [abs_of_neg (sub_neg.mpr hq)]; ring
  have he2 : Real.exp (-(q₂ - q₁)) ^ 2 = Real.exp (-2 * (q₂ - q₁)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hq1_sub : q₁ - q₂ = -(q₂ - q₁) := by ring
  rw [twoPeakonP1RHS_def, twoPeakonP2RHS_def, twoPeakonQ1RHS_def, twoPeakonQ2RHS_def,
    ODE.scalarSgn_of_pos (sub_pos.mpr hq), ODE.scalarSgn_of_neg (sub_neg.mpr hq), habs]
  simp only [abAntideriv, abPolyP, abPolyQ, uL, uM, vM, uR, vR, sub_self, neg_zero,
    Real.exp_zero, mul_one, hq1_sub]
  push_cast [← he2]
  ring

/-- Pairing the nonlocal `ab`-operator of a single peakon `x ↦ c exp(-|x - q|)` against
`(1 - ∂_x²) ψ` yields `-2 (1 - a) c³ ∂_x ψ(q)`. -/
theorem abSpatialOp_peakonProfile_apply_sub_lineDerivOp_two (a b c q : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    abSpatialOp a b (memLp_peakonProfile_three c q) (memLp_peakonProfileDeriv_three c q)
      (ψ - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ)) = -2 * ((1 - a) * c ^ 3 : ℂ) * ∂_{(1 : ℝ)} ψ q := by
  have hcongr := abSpatialOp_congr_ae a b
    (memLp_peakonProfile_three c q)
    (memLp_twoPeakonProfile_three (fun _ ↦ q) (fun _ ↦ q + 1) (fun _ ↦ c) (fun _ ↦ 0) 0)
    (memLp_peakonProfileDeriv_three c q)
    (memLp_twoPeakonProfileDeriv_three (fun _ ↦ q) (fun _ ↦ q + 1) (fun _ ↦ c) (fun _ ↦ 0) 0)
    (.of_forall fun x ↦ by simp [twoPeakonProfile_def])
    (.of_forall fun x ↦ by simp [twoPeakonProfileDeriv_def])
  rw [hcongr, abSpatialOp_twoPeakonProfile_of_lt a b (lt_add_one q) c 0 ψ,
    twoPeakonP1RHS_def, twoPeakonP2RHS_def, twoPeakonQ1RHS_def, twoPeakonQ2RHS_def]
  push_cast
  ring

/-- Universal distributional pairing formula for `Papers.arxiv_2002_00399.abSpatialOp` on any
two-peakon
profile against `(1 - ∂_x²) ψ`, valid for all relative positions `q₁(t)` and `q₂(t)` (including
collision `q₁(t) = q₂(t)`). -/
theorem abSpatialOp_twoPeakonProfile_apply_sub_lineDerivOp_two
    (a b : ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ) (t : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    abSpatialOp a b (memLp_twoPeakonProfile_three q₁ q₂ p₁ p₂ t)
      (memLp_twoPeakonProfileDeriv_three q₁ q₂ p₁ p₂ t)
      (ψ - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ)) =
      -(2 * (twoPeakonP1RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t) : ℂ) * ψ (q₁ t) +
        2 * ((p₁ t * twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) : ℝ) : ℂ) *
          ∂_{(1 : ℝ)} ψ (q₁ t) +
        2 * (twoPeakonP2RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t) : ℂ) * ψ (q₂ t) +
        2 * ((p₂ t * twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) : ℝ) : ℂ) *
          ∂_{(1 : ℝ)} ψ (q₂ t)) := by
  rcases lt_trichotomy (q₁ t) (q₂ t) with hlt | heq | hgt
  · have hcongr := abSpatialOp_congr_ae a b
      (memLp_twoPeakonProfile_three q₁ q₂ p₁ p₂ t)
      (memLp_twoPeakonProfile_three (fun _ ↦ q₁ t) (fun _ ↦ q₂ t) (fun _ ↦ p₁ t) (fun _ ↦ p₂ t) 0)
      (memLp_twoPeakonProfileDeriv_three q₁ q₂ p₁ p₂ t)
      (memLp_twoPeakonProfileDeriv_three (fun _ ↦ q₁ t) (fun _ ↦ q₂ t) (fun _ ↦ p₁ t)
        (fun _ ↦ p₂ t) 0)
      (.of_forall fun _ ↦ by simp only [twoPeakonProfile_def])
      (.of_forall fun _ ↦ by simp only [twoPeakonProfileDeriv_def])
    rw [hcongr]
    exact abSpatialOp_twoPeakonProfile_of_lt a b hlt (p₁ t) (p₂ t) ψ
  · have hcongr := abSpatialOp_congr_ae a b
      (memLp_twoPeakonProfile_three q₁ q₂ p₁ p₂ t)
      (memLp_peakonProfile_three (p₁ t + p₂ t) (q₁ t))
      (memLp_twoPeakonProfileDeriv_three q₁ q₂ p₁ p₂ t)
      (memLp_peakonProfileDeriv_three (p₁ t + p₂ t) (q₁ t))
      (.of_forall fun x ↦ by
        simp only [twoPeakonProfile_def, peakonProfile_def, heq]; ring)
      (.of_forall fun x ↦ by
        simp only [twoPeakonProfileDeriv_def, peakonProfileDeriv_def, peakonProfile_def, heq]; ring)
    rw [hcongr, abSpatialOp_peakonProfile_apply_sub_lineDerivOp_two, heq,
      twoPeakonP1RHS_def, twoPeakonP2RHS_def, twoPeakonQ1RHS_def, twoPeakonQ2RHS_def]
    simp only [sub_self, ODE.scalarSgn_zero, abs_zero, neg_zero, mul_zero, Real.exp_zero, mul_one,
      zero_mul]
    push_cast
    ring
  · have hcongr := abSpatialOp_congr_ae a b
      (memLp_twoPeakonProfile_three q₁ q₂ p₁ p₂ t)
      (memLp_twoPeakonProfile_three (fun _ ↦ q₂ t) (fun _ ↦ q₁ t) (fun _ ↦ p₂ t) (fun _ ↦ p₁ t) 0)
      (memLp_twoPeakonProfileDeriv_three q₁ q₂ p₁ p₂ t)
      (memLp_twoPeakonProfileDeriv_three (fun _ ↦ q₂ t) (fun _ ↦ q₁ t) (fun _ ↦ p₂ t)
        (fun _ ↦ p₁ t) 0)
      (.of_forall fun x ↦ by
        dsimp only; rw [twoPeakonProfile_comm]; simp only [twoPeakonProfile_def])
      (.of_forall fun x ↦ by
        dsimp only; rw [twoPeakonProfileDeriv_comm]; simp only [twoPeakonProfileDeriv_def])
    rw [hcongr, abSpatialOp_twoPeakonProfile_of_lt a b hgt (p₂ t) (p₁ t) ψ]
    have hQ1 : twoPeakonQ1RHS a (q₂ t) (q₁ t) (p₂ t) (p₁ t) =
        twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) := by
      rw [twoPeakonQ1RHS_def, twoPeakonQ2RHS_def, abs_sub_comm]; ring
    have hQ2 : twoPeakonQ2RHS a (q₂ t) (q₁ t) (p₂ t) (p₁ t) =
        twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) := by
      rw [twoPeakonQ1RHS_def, twoPeakonQ2RHS_def, abs_sub_comm]; ring
    have hP1 : twoPeakonP1RHS b (q₂ t) (q₁ t) (p₂ t) (p₁ t) =
        twoPeakonP2RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t) := by
      rw [twoPeakonP1RHS_def, twoPeakonP2RHS_def, abs_sub_comm]; ring
    have hP2 : twoPeakonP2RHS b (q₂ t) (q₁ t) (p₂ t) (p₁ t) =
        twoPeakonP1RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t) := by
      rw [twoPeakonP1RHS_def, twoPeakonP2RHS_def, abs_sub_comm]; ring
    rw [hQ1, hQ2, hP1, hP2]
    ring

/-- Time derivative of the spatial Helmholtz pairing `2 p₁(t) ψ(q₁(t)) + 2 p₂(t) ψ(q₂(t))` along a
solution of `Papers.arxiv_2002_00399.IsTwoPeakonODESol`. -/
theorem hasDerivAt_twoPeakon_schwartz_pairing {a b : ℝ} {I : Set ℝ} {q₁ q₂ p₁ p₂ : ℝ → ℝ}
    (hode : IsTwoPeakonODESol a b I q₁ q₂ p₁ p₂) (ψ : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ 2 * (p₁ s : ℂ) * ψ (q₁ s) + 2 * (p₂ s : ℂ) * ψ (q₂ s))
      (2 * (twoPeakonP1RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t) : ℂ) * ψ (q₁ t) +
        2 * ((p₁ t * twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) : ℝ) : ℂ) * ∂_{(1 : ℝ)} ψ (q₁ t) +
        2 * (twoPeakonP2RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t) : ℂ) * ψ (q₂ t) +
        2 * ((p₂ t * twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) : ℝ) : ℂ) * ∂_{(1 : ℝ)} ψ (q₂ t))
      t := by
  obtain ⟨hdq1, hdq2, hdp1, hdp2⟩ := isTwoPeakonODESol_iff.mp hode t ht
  have hψ1 := (schwartz_hasDerivAt ψ (q₁ t)).scomp t hdq1
  have hψ2 := (schwartz_hasDerivAt ψ (q₂ t)).scomp t hdq2
  exact (((hdp1.ofReal_comp.const_mul (2 : ℂ)).mul hψ1).fun_add
    ((hdp2.ofReal_comp.const_mul (2 : ℂ)).mul hψ2)).congr_deriv
    (by simp only [Function.comp_apply, Complex.real_smul]; push_cast; ring)

/-- For any two distinct points `x₁ ≠ x₂` in `ℝ`, there exist Schwartz test functions
`ψ₀, ψ₁ : 𝓢(ℝ, ℂ)` isolating the 0-jet and 1-jet at `x₁` while vanishing in a neighborhood of
`x₂`. -/
theorem exists_schwartz_jet_nhds {x₁ x₂ : ℝ} (hne : x₁ ≠ x₂) :
    ∃ ψ₀ ψ₁ : 𝓢(ℝ, ℂ),
      (∀ᶠ y in 𝓝 x₁, ψ₀ y = 1) ∧
      (∀ᶠ y in 𝓝 x₁, (∂_{(1 : ℝ)} ψ₀ : 𝓢(ℝ, ℂ)) y = 0) ∧
      (∀ᶠ y in 𝓝 x₂, ψ₀ y = 0) ∧
      (∀ᶠ y in 𝓝 x₂, (∂_{(1 : ℝ)} ψ₀ : 𝓢(ℝ, ℂ)) y = 0) ∧
      (∀ᶠ y in 𝓝 x₁, ψ₁ y = ((y - x₁ : ℝ) : ℂ)) ∧
      (∀ᶠ y in 𝓝 x₁, (∂_{(1 : ℝ)} ψ₁ : 𝓢(ℝ, ℂ)) y = 1) ∧
      (∀ᶠ y in 𝓝 x₂, ψ₁ y = 0) ∧
      (∀ᶠ y in 𝓝 x₂, (∂_{(1 : ℝ)} ψ₁ : 𝓢(ℝ, ℂ)) y = 0) := by
  let r : ℝ := dist x₁ x₂ / 2
  have hr : 0 < r := half_pos (dist_pos.mpr hne)
  let χ : ContDiffBump x₁ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hχ_ball1 : ∀ y ∈ Metric.ball x₁ (r / 2), (χ : ℝ → ℝ) y = 1 :=
    fun y hy ↦ χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have hχ_ball2 : ∀ y ∈ Metric.ball x₂ r, (χ : ℝ → ℝ) y = 0 := by
    intro y hy
    apply χ.zero_of_le_dist
    have htri : dist x₁ x₂ ≤ dist y x₁ + dist y x₂ := by
      simpa [dist_comm] using dist_triangle x₁ y x₂
    have hyr : dist y x₂ < r := Metric.mem_ball.mp hy
    change r ≤ dist y x₁
    linarith [show dist x₁ x₂ = 2 * r by simp [r]; ring]
  let f₀ : ℝ → ℂ := fun x ↦ (χ x : ℂ)
  let f₁ : ℝ → ℂ := fun x ↦ ((x - x₁ : ℝ) : ℂ) * (χ x : ℂ)
  have hf₀_smooth : ContDiff ℝ ∞ f₀ := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hf₁_smooth : ContDiff ℝ ∞ f₁ :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)).mul hf₀_smooth
  have hf₀_cs : HasCompactSupport f₀ := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf₁_cs : HasCompactSupport f₁ := hf₀_cs.mul_left
  let ψ₀ : 𝓢(ℝ, ℂ) := hf₀_cs.toSchwartzMap hf₀_smooth
  let ψ₁ : 𝓢(ℝ, ℂ) := hf₁_cs.toSchwartzMap hf₁_smooth
  have hψ₀_coe : (ψ₀ : ℝ → ℂ) = f₀ := rfl
  have hψ₁_coe : (ψ₁ : ℝ → ℂ) = f₁ := rfl
  have hb1 : Metric.ball x₁ (r / 2) ∈ 𝓝 x₁ := Metric.ball_mem_nhds x₁ (half_pos hr)
  have hb2 : Metric.ball x₂ r ∈ 𝓝 x₂ := Metric.ball_mem_nhds x₂ hr
  have hf₀_eq1 : ∀ y ∈ Metric.ball x₁ (r / 2), (ψ₀ : ℝ → ℂ) y = 1 :=
    fun y hy ↦ by simp [hψ₀_coe, f₀, hχ_ball1 y hy]
  have hf₀_eq2 : ∀ y ∈ Metric.ball x₂ r, (ψ₀ : ℝ → ℂ) y = 0 :=
    fun y hy ↦ by simp [hψ₀_coe, f₀, hχ_ball2 y hy]
  have hf₁_eq1 : ∀ y ∈ Metric.ball x₁ (r / 2), (ψ₁ : ℝ → ℂ) y = ((y - x₁ : ℝ) : ℂ) :=
    fun y hy ↦ by simp [hψ₁_coe, f₁, hχ_ball1 y hy]
  have hf₁_eq2 : ∀ y ∈ Metric.ball x₂ r, (ψ₁ : ℝ → ℂ) y = 0 :=
    fun y hy ↦ by simp [hψ₁_coe, f₁, hχ_ball2 y hy]
  refine ⟨ψ₀, ψ₁,
    Filter.eventually_of_mem hb1 hf₀_eq1,
    Filter.eventually_of_mem hb1 fun y hy ↦ (schwartz_hasDerivAt ψ₀ y).unique
      ((hasDerivAt_const y (1 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) hf₀_eq1)),
    Filter.eventually_of_mem hb2 hf₀_eq2,
    Filter.eventually_of_mem hb2 fun y hy ↦ (schwartz_hasDerivAt ψ₀ y).unique
      ((hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) hf₀_eq2)),
    Filter.eventually_of_mem hb1 hf₁_eq1,
    Filter.eventually_of_mem hb1 fun y hy ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ ((x - x₁ : ℝ) : ℂ)) 1 y := by
        simpa using ((hasDerivAt_id y).sub_const x₁).ofReal_comp
      exact (schwartz_hasDerivAt ψ₁ y).unique
        (hd.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) hf₁_eq1)),
    Filter.eventually_of_mem hb2 hf₁_eq2,
    Filter.eventually_of_mem hb2 fun y hy ↦ (schwartz_hasDerivAt ψ₁ y).unique
      ((hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) hf₁_eq2))⟩

end Papers.arxiv_2002_00399
