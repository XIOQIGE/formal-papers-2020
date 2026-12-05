/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swapnil Yadav, Kazi Alam, K. A. Muttalib,
   Dong Wang, "Nonmonotonic confining potential and eigenvalue density transition for
   generalized random matrix model", arXiv:2010.08856 (v1), https://arxiv.org/abs/2010.08856v1,
   DOI: https://doi.org/10.1103/PhysRevE.103.042137. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_08856.Defs
public import Papers.arxiv_2010_08856.JoukowskyContours

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Riemann--Hilbert Problem, Sokhotski--Plemelj Jump, and Integral Equations

Section 2 (`betaensembles_version3.tex` lines 142--243) and Appendix B (lines 633--740) of
`arXiv:2010.08856v1`: complex transform asymptotics, RH jump equivalence, Cauchy integrals,
radial Sokhotski--Plemelj limits on `sphere 0 1`, conjugate-symmetry reductions, and
Eqs. (2.14)--(2.17), (B7)--(B16).
-/

public section

noncomputable section

open Bornology Complex Filter MeasureTheory Real Set
open scoped ComplexConjugate Interval NNReal Topology

namespace Papers.arxiv_2010_08856

/-! ### 1. Complex Transform and Joukowsky Asymptotics (§2, App. B) -/

private lemma norm_integral_le_bound_mul_univ {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℂ} {s : Set ℝ} (hs : μ sᶜ = 0) (hm : AEStronglyMeasurable f μ)
    {B : ℝ} (hb : ∀ x ∈ s, ‖f x‖ ≤ B) : ‖∫ x, f x ∂μ‖ ≤ B * μ.real univ :=
  have h_ae : ∀ᵐ x ∂μ, x ∈ s := ae_iff.mpr hs
  (norm_integral_le_integral_norm _).trans ((integral_mono_ae (Integrable.of_bound hm B
    (h_ae.mono hb)).norm (integrable_const B) (h_ae.mono hb)).trans_eq (by simp [mul_comm]))

private lemma aestronglyMeasurable_theta_integrand {θ a b : ℝ} (hθ : 0 ≤ θ) (ha : 0 ≤ a)
    {μ : Measure ℝ} (hsupp : μ (Icc a b)ᶜ = 0) (c w : ℂ) :
    AEStronglyMeasurable (fun x : ℝ ↦ c / (w - (x : ℂ) ^ (θ : ℂ))) μ :=
  (measurable_const.div (measurable_const.sub (Complex.continuous_ofReal.measurable.comp
    (continuous_rpow_const hθ).measurable))).aestronglyMeasurable.congr
    ((ae_iff.mpr hsupp).mono fun x hx ↦ by
      change c / (w - ((x ^ θ : ℝ) : ℂ)) = _; rw [Complex.ofReal_cpow (ha.trans hx.1) θ])

private lemma tendsto_sub_const_atTop {α : Type*} {f : α → ℝ} {l : Filter α}
    (hf : Tendsto f l atTop) (C : ℝ) : Tendsto (fun x ↦ f x - C) l atTop :=
  tendsto_atTop.mpr fun M ↦ (tendsto_atTop.mp hf (M + C)).mono fun _ hx ↦ by linarith

private lemma tendsto_div_sub_integral_cobounded {s : Set ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ sᶜ = 0) {g : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ x ∈ s, ‖g x‖ ≤ C)
    {w : ℂ → ℂ} (hw : Tendsto (fun z ↦ ‖w z‖) (cobounded ℂ) atTop)
    (hm : ∀ᶠ z in cobounded ℂ, AEStronglyMeasurable (fun x ↦ w z / (w z - g x)) μ) :
    Tendsto (fun z ↦ ∫ x, w z / (w z - g x) ∂μ) (cobounded ℂ) (𝓝 ((μ.real univ : ℝ) : ℂ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun z ↦ C / (‖w z‖ - C) * μ.real univ) (cobounded ℂ) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := C)).div_atTop
      (tendsto_sub_const_atTop hw C)).mul tendsto_const_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hw.eventually_ge_atTop (2 * C + 1), hm] with z hz hmz
  have hsp : 0 < ‖w z‖ - C := by linarith
  have hden x (hx : x ∈ s) : ‖w z‖ - C ≤ ‖w z - g x‖ := by
    linarith [norm_sub_norm_le (w z) (g x), hg x hx]
  have hint : Integrable (fun x ↦ w z / (w z - g x)) μ := Integrable.of_bound hmz 2
    ((ae_iff.mpr hsupp).mono fun x hx ↦ by
      rw [norm_div, div_le_iff₀ (hsp.trans_le (hden x hx))]; nlinarith [hden x hx])
  rw [← show (∫ _ : ℝ, (1 : ℂ) ∂μ) = ((μ.real univ : ℝ) : ℂ) by simp [Complex.real_smul],
    ← integral_sub hint (integrable_const 1)]
  refine norm_integral_le_bound_mul_univ hsupp (hmz.sub aestronglyMeasurable_const) fun x hx ↦ ?_
  rw [Pi.sub_apply, show w z / (w z - g x) - 1 = g x / (w z - g x) by
    field_simp [norm_pos_iff.mp (hsp.trans_le (hden x hx))]; ring, norm_div]
  exact div_le_div₀ hC (hg x hx) hsp (hden x hx)

/-- Finite-measure far-field limit `z * stieltjesTransform μ z → μ(ℝ)` as `‖z‖ → ∞`. -/
theorem tendsto_mul_stieltjesTransform_cobounded {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Icc a b)ᶜ = 0) :
    Tendsto (fun z : ℂ ↦ z * stieltjesTransform μ z) (cobounded ℂ) (𝓝 ((μ.real univ : ℝ) : ℂ)) :=
  (tendsto_div_sub_integral_cobounded hsupp (le_max_of_le_left (abs_nonneg a)) (fun x hx ↦ by
    rw [Complex.norm_real, norm_eq_abs]; exact abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
        by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩)
    tendsto_norm_cobounded_atTop (Eventually.of_forall fun _ ↦ (measurable_const.div
      (measurable_const.sub Complex.continuous_ofReal.measurable)).aestronglyMeasurable)).congr
    fun z ↦ by rw [stieltjesTransform_def, ← integral_const_mul]; simp_rw [← div_eq_mul_inv]

/-- Probability-measure specialization of `tendsto_mul_stieltjesTransform_cobounded`. -/
theorem tendsto_mul_stieltjesTransform_cobounded_prob {a b : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) :
    Tendsto (fun z : ℂ ↦ z * stieltjesTransform μ z) (cobounded ℂ) (𝓝 1) := by
  simpa using tendsto_mul_stieltjesTransform_cobounded hsupp

/-- Finite-measure limit `z * thetaStieltjesTransform θ μ z → θ * μ(ℝ)` as `‖z‖ → ∞`. -/
theorem tendsto_mul_thetaStieltjesTransform_cobounded_finite {θ a b : ℝ} (hθ : 0 < θ) (ha : 0 ≤ a)
    (hab : a ≤ b) {μ : Measure ℝ} [IsFiniteMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) :
    Tendsto (fun z : ℂ ↦ z * thetaStieltjesTransform θ μ z) (cobounded ℂ)
      (𝓝 ((θ : ℂ) * ((μ.real univ : ℝ) : ℂ))) := by
  refine ((tendsto_const_nhds (x := (θ : ℂ))).mul (tendsto_div_sub_integral_cobounded hsupp
    (rpow_nonneg (ha.trans hab) θ) (fun x hx ↦ by
      rw [Complex.norm_cpow_real, Complex.norm_real, norm_of_nonneg (ha.trans hx.1)]
      exact rpow_le_rpow (ha.trans hx.1) hx.2 hθ.le)
    (((tendsto_rpow_atTop hθ).comp tendsto_norm_cobounded_atTop).congr
      fun z ↦ (Complex.norm_cpow_real z θ).symm) (Eventually.of_forall fun z ↦
      aestronglyMeasurable_theta_integrand hθ.le ha hsupp (z ^ (θ : ℂ)) (z ^ (θ : ℂ))))).congr'
    ((eventually_ne_cobounded (0 : ℂ)).mono fun z hz0 ↦ ?_)
  have hpow : z * z ^ ((θ : ℂ) - 1) = z ^ (θ : ℂ) := by
    simpa [Complex.cpow_one] using (Complex.cpow_add 1 ((θ : ℂ) - 1) hz0).symm
  dsimp only; rw [thetaStieltjesTransform_def, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [← hpow]; ring)

/-- For `1 ≤ θ`, `0 ≤ a ≤ b`, probability `μ` on `[a, b]`, `z * thetaStieltjesTransform → θ`. -/
theorem tendsto_mul_thetaStieltjesTransform_cobounded {θ a b : ℝ} (hθ : 1 ≤ θ) (ha : 0 ≤ a)
    (hab : a ≤ b) {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) :
    Tendsto (fun z : ℂ ↦ z * thetaStieltjesTransform θ μ z) (cobounded ℂ) (𝓝 (θ : ℂ)) := by
  simpa using tendsto_mul_thetaStieltjesTransform_cobounded_finite (by linarith) ha hab hsupp

/-- Sector restriction of `tendsto_mul_thetaStieltjesTransform_cobounded`. -/
theorem tendsto_mul_thetaStieltjesTransform_sector {θ a b : ℝ} (hθ : 1 ≤ θ) (ha : 0 ≤ a)
    (hab : a ≤ b) {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) :
    Tendsto (fun z : ℂ ↦ z * thetaStieltjesTransform θ μ z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | |Complex.arg z| < Real.pi / (2 * θ)}) (𝓝 (θ : ℂ)) :=
  (tendsto_mul_thetaStieltjesTransform_cobounded hθ ha hab hsupp).mono_left inf_le_left

/-- For `1 < θ`, `0 < a`, finite `μ` on `[a, b]`, `thetaStieltjesTransform θ μ z → 0` at `0`. -/
theorem tendsto_thetaStieltjesTransform_zero {θ a b : ℝ} (hθ : 1 < θ) (ha : 0 < a)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) :
    Tendsto (thetaStieltjesTransform θ μ) (𝓝 0) (𝓝 0) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ; rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun z : ℂ ↦ 2 * θ / a ^ θ * ‖z‖ ^ (θ - 1) * μ.real univ) (𝓝 0) (𝓝 0) :=
    by simpa using ((tendsto_const_nhds (x := 2 * θ / a ^ θ)).mul ((continuous_norm.tendsto'
      (0 : ℂ) 0 norm_zero).rpow_const_nhds_zero (sub_pos.mpr hθ))).mul tendsto_const_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ)
    (rpow_pos_of_pos (half_pos (rpow_pos_of_pos ha θ)) (1 / θ))] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz; rw [thetaStieltjesTransform_def]
  have hzθ : ‖z ^ (θ : ℂ)‖ ≤ a ^ θ / 2 := by
    rw [Complex.norm_cpow_real]; exact (rpow_le_rpow (norm_nonneg z) hz.le hθ0.le).trans_eq
      (by rw [← rpow_mul (by positivity), one_div_mul_cancel hθ0.ne', rpow_one])
  refine norm_integral_le_bound_mul_univ hsupp (aestronglyMeasurable_theta_integrand hθ0.le
    ha.le hsupp _ _) fun x hx ↦ ?_
  have hxθ : a ^ θ ≤ ‖(x : ℂ) ^ (θ : ℂ)‖ := by
    simpa [Complex.norm_cpow_real, norm_of_nonneg (ha.le.trans hx.1)] using
      rpow_le_rpow ha.le hx.1 hθ0.le
  have hden : a ^ θ / 2 ≤ ‖z ^ (θ : ℂ) - (x : ℂ) ^ (θ : ℂ)‖ := by
    linarith [norm_sub_norm_le ((x : ℂ) ^ (θ : ℂ)) (z ^ (θ : ℂ)),
      norm_sub_rev (z ^ (θ : ℂ)) ((x : ℂ) ^ (θ : ℂ))]
  rw [norm_div, norm_mul, Complex.norm_real, norm_of_nonneg hθ0.le,
    show (θ : ℂ) - 1 = ((θ - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real,
    div_eq_mul_inv (θ * ‖z‖ ^ (θ - 1))]
  exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) (by positivity)).trans_eq
    (by ring)

/-- Slit-plane restriction of `tendsto_thetaStieltjesTransform_zero` (`1 < θ`, `0 < a`). -/
theorem tendsto_thetaStieltjesTransform_zero_of_pos {θ a b : ℝ} (hθ : 1 < θ) (ha : 0 < a)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) :
    Tendsto (thetaStieltjesTransform θ μ) (𝓝[Complex.slitPlane] 0) (𝓝 0) :=
  (tendsto_thetaStieltjesTransform_zero hθ ha hsupp).mono_left nhdsWithin_le_nhds

private lemma tendsto_joukowsky_cobounded {J : ℂ → ℂ} {c : ℝ} (hc : c ≠ 0)
    (hJ : Tendsto (fun s : ℂ ↦ J s / ((c : ℂ) * s)) (cobounded ℂ) (𝓝 1)) :
    Tendsto J (cobounded ℂ) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have hcs : Tendsto (fun s : ℂ ↦ ‖(c : ℂ) * s‖) (cobounded ℂ) atTop := by
    simpa [norm_mul] using Tendsto.pos_mul_atTop
      (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hc)) tendsto_const_nhds
      tendsto_norm_cobounded_atTop
  exact (Tendsto.pos_mul_atTop one_pos (by simpa using hJ.norm) hcs).congr'
    ((hcs.eventually_ne_atTop 0).mono fun s hs ↦ by
      dsimp only; rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, div_mul_cancel₀ _ hs])

/-- Hard-edge `N(s) = G(J_c(s)) * J_c(s) → 1` as `‖s‖ → ∞` (for `c ≠ 0`). -/
theorem tendsto_hardEdge_N_cobounded {c : ℝ} (hc : c ≠ 0) (θ : ℝ) {a b : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) :
    Tendsto (fun s : ℂ ↦ stieltjesTransform μ (hardEdgeJoukowsky c θ s) *
      hardEdgeJoukowsky c θ s) (cobounded ℂ) (𝓝 1) :=
  ((tendsto_mul_stieltjesTransform_cobounded_prob hsupp).comp
    (tendsto_joukowsky_cobounded hc (hardEdgeJoukowsky_tendsto_cobounded hc θ))).congr
    fun _ ↦ mul_comm _ _

/-- Soft-edge `N_s(s) = G_s(J_{c₁, c₀}(s)) * J_{c₁, c₀}(s) → 1` as `‖s‖ → ∞` (`c₁ ≠ 0`). -/
theorem tendsto_softEdge_N_cobounded {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₀ θ : ℝ) {a b : ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) :
    Tendsto (fun s : ℂ ↦ stieltjesTransform μ (softEdgeJoukowsky c₁ c₀ θ s) *
      softEdgeJoukowsky c₁ c₀ θ s) (cobounded ℂ) (𝓝 1) :=
  ((tendsto_mul_stieltjesTransform_cobounded_prob hsupp).comp
    (tendsto_joukowsky_cobounded hc₁ (softEdgeJoukowsky_tendsto_cobounded hc₁ c₀ θ))).congr
    fun _ ↦ mul_comm _ _

private lemma tendsto_cpow_inv_cobounded {c θ : ℝ} (hc : c ≠ 0) (hθ : 0 < θ) (J : ℂ → ℂ)
    (hJ : Tendsto (fun s : ℂ ↦ s ^ ((1 : ℂ) / (θ : ℂ)) * J s)
      (𝓝[{s : ℂ | s ∉ Complex.ofReal '' Icc (-1 : ℝ) 0}] 0) (𝓝 (c : ℂ))) :
    Tendsto J (𝓝[{s : ℂ | s ∉ Complex.ofReal '' Icc (-1 : ℝ) 0}] 0) (cobounded ℂ) := by
  set S : Set ℂ := {s : ℂ | s ∉ Complex.ofReal '' Icc (-1 : ℝ) 0}
  rw [← tendsto_norm_atTop_iff_cobounded]
  have hid : Tendsto (fun s : ℂ ↦ ‖s‖) (𝓝[S] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hs ↦ norm_pos_iff.mpr fun h0 ↦
        hs ⟨0, ⟨by norm_num, le_rfl⟩, h0.symm⟩⟩
  have hpow : Tendsto (fun s : ℂ ↦ ‖s ^ ((1 : ℂ) / (θ : ℂ))‖⁻¹) (𝓝[S] 0) atTop :=
    ((tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr (one_div_pos.mpr hθ))).comp hid).congr
      fun s ↦ by simp only [Function.comp_apply, show (1 : ℂ) / (θ : ℂ) = ((1 / θ : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_cpow_real, rpow_neg (norm_nonneg s)]
  refine (Tendsto.pos_mul_atTop (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hc)) hJ.norm
    hpow).congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  have hne : s ^ ((1 : ℂ) / (θ : ℂ)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr
    (Or.inl fun h0 ↦ hs ⟨0, ⟨by norm_num, le_rfl⟩, h0.symm⟩)
  dsimp only; rw [norm_mul, mul_comm ‖s ^ _‖, mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), mul_one]

/-- Hard-edge `N(0) = θ`: `G̃(J_c(s)) * J_c(s) → θ` as `s → 0` away from `[-1, 0]` (line 190). -/
theorem tendsto_hardEdge_N_zero {c : ℝ} (hc : c ≠ 0) {θ a b : ℝ} (hθ : 1 ≤ θ) (ha : 0 ≤ a)
    (hab : a ≤ b) {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) :
    Tendsto (fun s : ℂ ↦ thetaStieltjesTransform θ μ (hardEdgeJoukowsky c θ s) *
      hardEdgeJoukowsky c θ s)
      (𝓝[{s : ℂ | s ∉ Complex.ofReal '' Icc (-1 : ℝ) 0}] 0) (𝓝 (θ : ℂ)) :=
  ((tendsto_mul_thetaStieltjesTransform_cobounded hθ ha hab hsupp).comp
    (tendsto_cpow_inv_cobounded hc (by linarith) _ (hardEdgeJoukowsky_tendsto_zero c θ))).congr
    fun _ ↦ mul_comm _ _

/-- Soft-edge `N_s(0) = θ`: `G̃_s(J_{c₁, c₀}(s)) * J_{c₁, c₀}(s) → θ` (`s → 0`, line 681). -/
theorem tendsto_softEdge_N_zero (c₁ : ℝ) {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {θ a b : ℝ} (hθ : 1 ≤ θ)
    (ha : 0 ≤ a) (hab : a ≤ b) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Icc a b)ᶜ = 0) :
    Tendsto (fun s : ℂ ↦ thetaStieltjesTransform θ μ (softEdgeJoukowsky c₁ c₀ θ s) *
      softEdgeJoukowsky c₁ c₀ θ s)
      (𝓝[{s : ℂ | s ∉ Complex.ofReal '' Icc (-1 : ℝ) 0}] 0) (𝓝 (θ : ℂ)) :=
  ((tendsto_mul_thetaStieltjesTransform_cobounded hθ ha hab hsupp).comp
    (tendsto_cpow_inv_cobounded hc₀ (by linarith) _ (softEdgeJoukowsky_tendsto_zero c₁ c₀ θ))).congr
    fun _ ↦ mul_comm _ _

private lemma tendsto_softEdgeJoukowsky_neg_one (c₁ c₀ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (softEdgeJoukowsky c₁ c₀ θ) (𝓝 (-1 : ℂ)) (𝓝 0) := by
  have hdiv : Tendsto (fun s : ℂ ↦ ‖(s + 1) / s‖) (𝓝 (-1 : ℂ)) (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_id.add (tendsto_const_nhds (x := (1 : ℂ)))).mul
      (tendsto_id.inv₀ (by norm_num : (-1 : ℂ) ≠ 0))).norm
  have hpow : Tendsto (fun s : ℂ ↦ ((s + 1) / s) ^ ((1 : ℂ) / (θ : ℂ))) (𝓝 (-1 : ℂ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| (hdiv.rpow_const_nhds_zero
      (one_div_pos.mpr hθ)).congr fun s ↦ by
      rw [show (1 : ℂ) / (θ : ℂ) = ((1 / θ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real]
  rw [show softEdgeJoukowsky c₁ c₀ θ = fun s ↦ ((c₁ : ℂ) * s + (c₀ : ℂ)) *
      ((s + 1) / s) ^ ((1 : ℂ) / (θ : ℂ)) from funext (softEdgeJoukowsky_def c₁ c₀ θ)]
  simpa using (((tendsto_const_nhds (x := (c₁ : ℂ))).mul tendsto_id).add
    (tendsto_const_nhds (x := (c₀ : ℂ)))).mul hpow

/-- Soft-edge inner boundary condition `N_s(-1) = 0` (`1 < θ`, `0 < a`, line 681). -/
theorem tendsto_softEdge_N_neg_one (c₁ c₀ : ℝ) {θ a b : ℝ} (hθ : 1 < θ) (ha : 0 < a)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) :
    Tendsto (fun s : ℂ ↦ thetaStieltjesTransform θ μ (softEdgeJoukowsky c₁ c₀ θ s) *
      softEdgeJoukowsky c₁ c₀ θ s) (𝓝 (-1 : ℂ)) (𝓝 0) := by
  have hJ := tendsto_softEdgeJoukowsky_neg_one c₁ c₀ (zero_lt_one.trans hθ)
  simpa using ((tendsto_thetaStieltjesTransform_zero hθ ha hsupp).comp hJ).mul hJ

/-- Soft-edge outer transform vanishing at `s = -1` when `0 < a`. -/
theorem tendsto_softEdge_stieltjes_neg_one (c₁ c₀ : ℝ) {θ a b : ℝ} (hθ : 0 < θ) (ha : 0 < a)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hsupp : μ (Icc a b)ᶜ = 0) :
    Tendsto (fun s : ℂ ↦ stieltjesTransform μ (softEdgeJoukowsky c₁ c₀ θ s) *
      softEdgeJoukowsky c₁ c₀ θ s) (𝓝 (-1 : ℂ)) (𝓝 0) := by
  have h_bdd : ∀ᶠ z : ℂ in 𝓝 0, ‖stieltjesTransform μ z‖ ≤ 2 / a * μ.real univ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos ha)] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz; rw [stieltjesTransform_def]
    refine norm_integral_le_bound_mul_univ hsupp ((measurable_const.sub
      Complex.continuous_ofReal.measurable).inv).aestronglyMeasurable fun x hx ↦ ?_
    have hxn : a ≤ ‖(x : ℂ)‖ := by simpa [norm_of_nonneg (ha.le.trans hx.1)] using hx.1
    change ‖(z - (x : ℂ))⁻¹‖ ≤ 2 / a; rw [norm_inv, show 2 / a = (a / 2)⁻¹ by ring]
    exact inv_anti₀ (half_pos ha) (by linarith [norm_sub_norm_le (x : ℂ) z, norm_sub_rev z (x : ℂ)])
  have hlim : Tendsto (fun z : ℂ ↦ 2 / a * μ.real univ * ‖z‖) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (continuous_norm.tendsto' (0 : ℂ) 0 norm_zero)
  exact (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (h_bdd.mono fun z hz ↦ (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right hz (norm_nonneg z))) hlim)).comp
    (tendsto_softEdgeJoukowsky_neg_one c₁ c₀ hθ)

/-! ### 2. RH Jump Equivalence and Cauchy Integral Representations -/

/-- Exact RH jump algebraic reduction (Eqs. (2.8), (2.12), (B7), (B11)). -/
theorem rh_jump_reduction_iff (Np₁ Nm₁ Np₂ Nm₂ f V'x γ : ℂ)
    (hf : f = Np₁ + Nm₁) (hdiff : Np₁ - Nm₂ + Nm₁ - Np₂ = 0) :
    Np₂ + Nm₂ = f ∧ (Np₁ + γ * Nm₁ + Nm₂ + γ * Np₂ = 2 * V'x ↔
      (1 - γ) * (Np₁ + Nm₂) + 2 * γ * f = 2 * V'x) := by
  have hsum2 : Np₂ + Nm₂ = f := by linear_combination -hdiff - hf
  rw [show Np₁ + γ * Nm₁ + Nm₂ + γ * Np₂ = (1 - γ) * (Np₁ + Nm₂) + 2 * γ * f by
    linear_combination -γ * hf + γ * hsum2]; exact ⟨hsum2, Iff.rfl⟩

/-- Outer Cauchy integral representation on the unit circle (`s ∉ sphere 0 1`), Eq. (2.10). -/
def circleCauchyOuter (φ : ℂ → ℂ) (s : ℂ) : ℂ :=
  1 - (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1), φ z / (z - s))

theorem circleCauchyOuter_def (φ : ℂ → ℂ) (s : ℂ) : circleCauchyOuter φ s =
    1 - (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1), φ z / (z - s)) := by rfl

/-- Inner Cauchy integral representation on the unit circle (`s ∈ ball 0 1`), Eq. (2.10). -/
def circleCauchyInner (φ : ℂ → ℂ) (s : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1), φ z / (z - s)) - 1

theorem circleCauchyInner_def (φ : ℂ → ℂ) (s : ℂ) : circleCauchyInner φ s =
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1), φ z / (z - s)) - 1 := by rfl

/-- Far-field normalization of `circleCauchyOuter`: as `‖s‖ → ∞`, `circleCauchyOuter φ s → 1`. -/
theorem circleCauchyOuter_tendsto_cobounded {φ : ℂ → ℂ} (hφ : CircleIntegrable φ 0 1) :
    Tendsto (circleCauchyOuter φ) (cobounded ℂ) (𝓝 1) := by
  set M : ℝ := ∫ θ in (0 : ℝ)..2 * Real.pi, ‖φ (circleMap 0 1 θ)‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun s : ℂ ↦ (2 * Real.pi)⁻¹ * ((‖s‖ - 1)⁻¹ * M)) (cobounded ℂ) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 * Real.pi)⁻¹)).mul ((tendsto_sub_const_atTop
      tendsto_norm_cobounded_atTop 1).inv_tendsto_atTop.mul tendsto_const_nhds)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_cobounded_le_norm 2] with s hs
  have hs' : s ∉ Metric.sphere (0 : ℂ) |1| := by rw [abs_one, mem_sphere_zero_iff_norm]; linarith
  have hintL : IntervalIntegrable
      (fun θ ↦ ‖deriv (circleMap 0 1) θ * (φ (circleMap 0 1 θ) / (circleMap 0 1 θ - s))‖)
      volume 0 (2 * Real.pi) :=
    ((hφ.sub_zpow_smul (-1) hs').out.congr_ae (Eventually.of_forall fun θ ↦ by
      simp [div_eq_mul_inv, mul_comm])).norm
  rw [circleCauchyOuter_def, sub_sub_cancel_left, norm_neg, norm_mul, norm_inv, norm_mul,
    norm_mul, Complex.norm_ofNat, Complex.norm_real, norm_of_nonneg pi_pos.le, Complex.norm_I,
    mul_one, circleIntegral]
  refine mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_integral_norm
    two_pi_pos.le).trans ((intervalIntegral.integral_mono_on two_pi_pos.le
      (by simpa [smul_eq_mul] using hintL) (hφ.norm.const_mul _)
      fun θ _ ↦ ?_).trans_eq (intervalIntegral.integral_const_mul _ _))) (inv_nonneg.mpr
      two_pi_pos.le)
  have hden : ‖s‖ - 1 ≤ ‖circleMap 0 1 θ - s‖ := by
    linarith [norm_sub_norm_le s (circleMap 0 1 θ), norm_sub_rev (circleMap 0 1 θ) s,
      show ‖circleMap 0 1 θ‖ = 1 by simp]
  rw [smul_eq_mul, norm_mul, deriv_circleMap, norm_mul, Complex.norm_I, mul_one,
    norm_circleMap_zero, abs_one, one_mul, norm_div, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) hden) (norm_nonneg _)

/-- Equivalence between `N(0) = θ` and the contour normalization Eq. (2.11). -/
theorem circleCauchyInner_zero_eq_iff (φ : ℂ → ℂ) (θ : ℝ) : circleCauchyInner φ 0 = (θ : ℂ) ↔
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1), φ z / z) = 1 + (θ : ℂ) := by
  rw [circleCauchyInner_def]; simp only [sub_zero]; rw [sub_eq_iff_eq_add, add_comm]

/-- Equivalence between `N_s(0) = θ` and the first contour normalization Eq. (B10). -/
theorem contourCauchyInner_zero_eq_iff (γ : ℝ → ℂ) (a b : ℝ) (φ : ℂ → ℂ) (θ : ℝ) :
    contourCauchyIntegral γ a b φ 0 - 1 = (θ : ℂ) ↔
      (2 * Real.pi * Complex.I)⁻¹ * (∫ t in a..b, φ (γ t) * deriv γ t / γ t) = 1 + (θ : ℂ) := by
  rw [contourCauchyIntegral_def]; simp only [sub_zero]; rw [sub_eq_iff_eq_add, add_comm]

/-- Equivalence between `N_s(-1) = 0` and the second contour normalization Eq. (B10). -/
theorem contourCauchyInner_neg_one_eq_zero_iff (γ : ℝ → ℂ) (a b : ℝ) (φ : ℂ → ℂ) :
    contourCauchyIntegral γ a b φ (-1) - 1 = 0 ↔
      (2 * Real.pi * Complex.I)⁻¹ * (∫ t in a..b, φ (γ t) * deriv γ t / (γ t + 1)) = 1 := by
  rw [contourCauchyIntegral_def]; simp only [sub_neg_eq_add, sub_eq_zero]

/-! ### 3. Sokhotski--Plemelj Radial Limits on the Unit Circle -/

private lemma conj_eq_inv_of_mem_sphere {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    starRingEnd ℂ z = z⁻¹ := eq_inv_of_mul_eq_one_right <| by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp hz, one_pow,
    Complex.ofReal_one]

private lemma sphere_sub_real_mul_ge {z z₀ : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1)
    (hz₀ : z₀ ∈ Metric.sphere (0 : ℂ) 1) {r : ℝ} (hr1 : (1 / 2 : ℝ) ≤ r) :
    (1 / 2 : ℝ) * ‖z - z₀‖ ≤ ‖z - (r : ℂ) * z₀‖ := by
  rw [mem_sphere_zero_iff_norm] at hz hz₀
  have hns (w : ℂ) (hw : ‖w‖ = 1) : w.re ^ 2 + w.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq, hw] using Complex.normSq_eq_norm_sq w
  have hsq : ‖z - (r : ℂ) * z₀‖ ^ 2 = (1 - r) ^ 2 + r * ‖z - z₀‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linear_combination (1 - r) * hns z hz + (r ^ 2 - r) * hns z₀ hz₀
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_; rw [hsq, mul_pow]
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : ((1 / 2 : ℝ) ^ 2) ≤ r)
    (sq_nonneg ‖z - z₀‖), sq_nonneg (1 - r)]

private lemma lipschitz_sub_integrand_bound {K : ℝ≥0} {φ : ℂ → ℂ}
    (hφ : LipschitzOnWith K φ (Metric.sphere (0 : ℂ) 1)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.sphere (0 : ℂ) 1) {r : ℝ} (hr1 : (1 / 2 : ℝ) ≤ r) (θ : ℝ) :
    ‖deriv (circleMap 0 1) θ *
        ((φ (circleMap 0 1 θ) - φ z₀) / (circleMap 0 1 θ - (r : ℂ) * z₀))‖ ≤ 2 * (K : ℝ) := by
  have hz := circleMap_mem_sphere 0 zero_le_one θ
  rw [norm_mul, deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_one,
    one_mul, norm_div]
  by_cases hzz₀ : circleMap 0 1 θ = z₀
  · simp [hzz₀]
  have hnz : 0 < ‖circleMap 0 1 θ - z₀‖ := norm_sub_pos_iff.mpr hzz₀
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) (sphere_sub_real_mul_ge hz hz₀ hr1))]
  have hlip : ‖φ (circleMap 0 1 θ) - φ z₀‖ ≤ (K : ℝ) * ‖circleMap 0 1 θ - z₀‖ := by
    simpa [dist_eq_norm] using hφ.dist_le_mul _ hz z₀ hz₀
  have hge : ‖circleMap 0 1 θ - z₀‖ ≤ 2 * ‖circleMap 0 1 θ - (r : ℂ) * z₀‖ := by
    linarith [sphere_sub_real_mul_ge hz hz₀ hr1]
  exact (hlip.trans (mul_le_mul_of_nonneg_left hge K.coe_nonneg)).trans_eq (by ring)

private lemma tendsto_circleIntegral_lipschitz_sub_radial {K : ℝ≥0} {φ : ℂ → ℂ}
    (hφ : LipschitzOnWith K φ (Metric.sphere (0 : ℂ) 1)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.sphere (0 : ℂ) 1) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl1 : Tendsto (fun r : ℝ ↦ r) l (𝓝 1)) (hl_ne : ∀ᶠ r in l, r ≠ 1) :
    Tendsto (fun r : ℝ ↦ ∮ z in C(0, 1), (φ z - φ z₀) / (z - (r : ℂ) * z₀)) l
      (𝓝 (∮ z in C(0, 1), (φ z - φ z₀) / (z - z₀))) := by
  have hl_ge := hl1.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  simpa only [circleIntegral, smul_eq_mul] using
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * (K : ℝ))
      ((hl_ge.and hl_ne).mono fun r ⟨_, hr1⟩ ↦ Continuous.aestronglyMeasurable <| by
        have hden : ∀ θ : ℝ, circleMap 0 1 θ - (r : ℂ) * z₀ ≠ 0 := fun θ heq ↦ hr1 <| by
          have hn := congr_arg norm (sub_eq_zero.mp heq)
          rw [norm_mul, Complex.norm_real, norm_of_nonneg (by linarith),
            mem_sphere_zero_iff_norm.mp hz₀, mul_one,
            mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 zero_le_one θ)] at hn
          exact hn.symm
        simp only [deriv_circleMap]
        exact ((continuous_circleMap 0 1).mul continuous_const).mul
          (((hφ.continuousOn.comp_continuous (continuous_circleMap 0 1)
            (circleMap_mem_sphere 0 zero_le_one)).sub continuous_const).div
            ((continuous_circleMap 0 1).sub continuous_const) hden))
      (hl_ge.mono fun _ hr12 ↦ Eventually.of_forall fun θ _ ↦
        lipschitz_sub_integrand_bound hφ hz₀ hr12 θ)
      intervalIntegrable_const (Eventually.of_forall fun θ _ ↦ by
        by_cases hzz₀ : circleMap 0 1 θ = z₀
        · simp only [hzz₀, sub_self, zero_div, mul_zero]; exact tendsto_const_nhds
        · have ht : Tendsto (fun r : ℝ ↦ (r : ℂ) * z₀) l (𝓝 z₀) := by
            simpa using ((Complex.continuous_ofReal.tendsto 1).comp hl1).mul tendsto_const_nhds
          simpa only [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_const_nhds.mul
            ((tendsto_const_nhds.sub ht).inv₀ (by simpa [sub_ne_zero] using hzz₀))))

private lemma circleIntegrable_lipschitz_sub {K : ℝ≥0} {φ : ℂ → ℂ}
    (hφ : LipschitzOnWith K φ (Metric.sphere (0 : ℂ) 1)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.sphere (0 : ℂ) 1) :
    CircleIntegrable (fun z ↦ (φ z - φ z₀) / (z - z₀)) 0 1 := by
  have hm : AEStronglyMeasurable (fun θ : ℝ ↦ deriv (circleMap 0 1) θ *
      ((φ (circleMap 0 1 θ) - φ z₀) / (circleMap 0 1 θ - z₀)))
      (volume.restrict (Ι 0 (2 * Real.pi))) := by
    simp_rw [deriv_circleMap]
    exact (((continuous_circleMap 0 1).mul continuous_const).measurable.mul
      (((hφ.continuousOn.comp_continuous (continuous_circleMap 0 1)
        (circleMap_mem_sphere 0 zero_le_one)).measurable.sub measurable_const).div
        ((continuous_circleMap 0 1).measurable.sub measurable_const))).aestronglyMeasurable
  have : IsFiniteMeasure (volume.restrict (Ι 0 (2 * Real.pi))) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_uIoc]; exact ENNReal.ofReal_ne_top)
  rw [circleIntegrable_iff 1]; simpa only [smul_eq_mul] using intervalIntegrable_iff.mpr
    (Integrable.of_bound hm (2 * (K : ℝ)) (Eventually.of_forall fun θ ↦ by
      simpa using lipschitz_sub_integrand_bound hφ hz₀ (by norm_num : (1 / 2 : ℝ) ≤ 1) θ))

private lemma tendsto_circleIntegral_radial {K : ℝ≥0} {φ : ℂ → ℂ}
    (hφ : LipschitzOnWith K φ (Metric.sphere (0 : ℂ) 1)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.sphere (0 : ℂ) 1) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl1 : Tendsto (fun r : ℝ ↦ r) l (𝓝 1)) (hl_pos : ∀ᶠ r : ℝ in l, 0 ≤ r)
    (hl_ne : ∀ᶠ r : ℝ in l, r ≠ 1) {c : ℂ}
    (hc : ∀ᶠ r : ℝ in l, (∮ z in C(0, 1), (z - (r : ℂ) * z₀)⁻¹) = c) :
    Tendsto (fun r : ℝ ↦ ∮ z in C(0, 1), φ z / (z - (r : ℂ) * z₀)) l
      (𝓝 ((∮ z in C(0, 1), (φ z - φ z₀) / (z - z₀)) + φ z₀ * c)) := by
  have hev : (fun r : ℝ ↦ ∮ z in C(0, 1), φ z / (z - (r : ℂ) * z₀)) =ᶠ[l]
      fun r : ℝ ↦ (∮ z in C(0, 1), (φ z - φ z₀) / (z - (r : ℂ) * z₀)) + φ z₀ * c := by
    filter_upwards [hl_pos, hl_ne, hc] with r hr0 hr1 hcr
    have hs : (r : ℂ) * z₀ ∉ Metric.sphere (0 : ℂ) |1| := by
      rw [abs_one, mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
        mem_sphere_zero_iff_norm.mp hz₀, mul_one, norm_of_nonneg hr0]; exact hr1
    have h1 : CircleIntegrable (fun z ↦ (φ z - φ z₀) / (z - (r : ℂ) * z₀)) 0 1 := by
      simp_rw [div_eq_inv_mul]; exact ((hφ.continuousOn.circleIntegrable zero_le_one).sub
        (circleIntegrable_const _ _ _)).continuousOn_smul ((continuousOn_id.sub
          continuousOn_const).inv₀ fun z hz ↦ sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hs))
    have h2 : CircleIntegrable (fun z ↦ φ z₀ * (z - (r : ℂ) * z₀)⁻¹) 0 1 :=
      ((circleIntegrable_sub_inv_iff (c := 0) (w := (r : ℂ) * z₀) (R := 1)).mpr
        (Or.inr hs)).const_smul (a := φ z₀)
    rw [show (fun z ↦ φ z / (z - (r : ℂ) * z₀)) = fun z ↦ (φ z - φ z₀) / (z - (r : ℂ) * z₀) +
        φ z₀ * (z - (r : ℂ) * z₀)⁻¹ from funext fun _ ↦ by ring,
      circleIntegral.integral_add h1 h2, circleIntegral.integral_const_mul, hcr]
  rw [tendsto_congr' hev]
  exact (tendsto_circleIntegral_lipschitz_sub_radial hφ hz₀ hl1 hl_ne).add tendsto_const_nhds

/-- Inner radial Sokhotski--Plemelj formula on the unit circle (`r → 1⁻`). -/
theorem tendsto_circleCauchyInner_radial {K : ℝ≥0} {φ : ℂ → ℂ}
    (hφ : LipschitzOnWith K φ (Metric.sphere (0 : ℂ) 1)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.sphere (0 : ℂ) 1) :
    Tendsto (fun r : ℝ ↦ circleCauchyInner φ ((r : ℂ) * z₀)) (𝓝[<] 1) (𝓝 (φ z₀ - 1 +
      (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1), (φ z - φ z₀) / (z - z₀)))) := by
  have hi := tendsto_circleIntegral_radial hφ hz₀ (tendsto_id.mono_left nhdsWithin_le_nhds)
    (Eventually.mono (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)) fun _ h ↦ h.1.le)
    (eventually_nhdsWithin_of_forall fun _ h ↦ h.ne)
    (Eventually.mono (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)) fun r hr ↦
      circleIntegral.integral_sub_inv_of_mem_ball (by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          mem_sphere_zero_iff_norm.mp hz₀, mul_one, norm_of_nonneg hr.1.le]; exact hr.2))
  have hlim : (2 * Real.pi * Complex.I)⁻¹ * ((∮ z in C(0, 1), (φ z - φ z₀) / (z - z₀)) +
        φ z₀ * (2 * Real.pi * Complex.I)) - 1 =
      φ z₀ - 1 + (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1), (φ z - φ z₀) / (z - z₀)) := by
    rw [mul_add, mul_left_comm, inv_mul_cancel₀ (by simp [pi_ne_zero]), mul_one]; ring
  simpa only [circleCauchyInner_def, hlim] using ((tendsto_const_nhds
    (x := (2 * Real.pi * Complex.I)⁻¹)).mul hi).sub (tendsto_const_nhds (x := (1 : ℂ)))

/-- Outer radial Sokhotski--Plemelj formula on the unit circle (`r → 1⁺`). -/
theorem tendsto_circleCauchyOuter_radial {K : ℝ≥0} {φ : ℂ → ℂ}
    (hφ : LipschitzOnWith K φ (Metric.sphere (0 : ℂ) 1)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.sphere (0 : ℂ) 1) :
    Tendsto (fun r : ℝ ↦ circleCauchyOuter φ ((r : ℂ) * z₀)) (𝓝[>] 1) (𝓝 (1 -
      (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1), (φ z - φ z₀) / (z - z₀)))) := by
  have ho : Tendsto (fun r : ℝ ↦ ∮ z in C(0, 1), φ z / (z - (r : ℂ) * z₀)) (𝓝[>] 1)
      (𝓝 ((∮ z in C(0, 1), (φ z - φ z₀) / (z - z₀)) + φ z₀ * 0)) :=
    tendsto_circleIntegral_radial hφ hz₀ (tendsto_id.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ h ↦ (zero_lt_one.trans (mem_Ioi.mp h)).le)
      (eventually_nhdsWithin_of_forall fun _ h ↦ (mem_Ioi.mp h).ne')
      (eventually_nhdsWithin_of_forall fun r hr ↦ DiffContOnCl.circleIntegral_eq_zero zero_le_one
        (((differentiableOn_id.sub (differentiableOn_const ((r : ℂ) * z₀))).inv fun z hz ↦
          sub_ne_zero.mpr fun h ↦ by
            have hn : ‖(r : ℂ) * z₀‖ ≤ 1 := by simpa [← h] using hz
            rw [norm_mul, Complex.norm_real, mem_sphere_zero_iff_norm.mp hz₀, mul_one,
              norm_of_nonneg (zero_lt_one.trans (mem_Ioi.mp hr)).le] at hn
            linarith [mem_Ioi.mp hr]).mono Metric.closure_ball_subset_closedBall).diffContOnCl)
  simpa only [circleCauchyOuter_def, mul_zero, add_zero] using (tendsto_const_nhds
    (x := (1 : ℂ))).sub ((tendsto_const_nhds (x := (2 * Real.pi * Complex.I)⁻¹)).mul ho)

/-- Sokhotski--Plemelj sum rule (Eq. (2.9)): `N_out(z₀) + N_in(z₀) = φ(z₀)`. -/
theorem circleCauchyOuter_add_inner_radial {K : ℝ≥0} {φ : ℂ → ℂ}
    (hφ : LipschitzOnWith K φ (Metric.sphere (0 : ℂ) 1)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.sphere (0 : ℂ) 1) :
    (1 - (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1), (φ z - φ z₀) / (z - z₀))) +
      (φ z₀ - 1 + (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1), (φ z - φ z₀) / (z - z₀))) =
        φ z₀ ∧
    Tendsto (fun r : ℝ ↦ circleCauchyOuter φ (((2 - r : ℝ) : ℂ) * z₀) +
      circleCauchyInner φ ((r : ℂ) * z₀)) (𝓝[<] 1) (𝓝 (φ z₀)) := by
  refine ⟨by ring, ?_⟩
  have hsub : Tendsto (fun r : ℝ ↦ 2 - r) (𝓝[<] 1) (𝓝 1) := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using ((tendsto_const_nhds (x := (2 : ℝ))).sub
      (tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1))).mono_left nhdsWithin_le_nhds
  have h2r : Tendsto (fun r : ℝ ↦ 2 - r) (𝓝[<] 1) (𝓝[>] 1) := tendsto_nhdsWithin_iff.mpr
    ⟨hsub, eventually_nhdsWithin_of_forall fun _ hr ↦ mem_Ioi.mpr (by linarith [mem_Iio.mp hr])⟩
  have hsum := ((tendsto_circleCauchyOuter_radial hφ hz₀).comp h2r).add
    (tendsto_circleCauchyInner_radial hφ hz₀)
  rwa [show (1 - (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1), (φ z - φ z₀) / (z - z₀))) +
      (φ z₀ - 1 + (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1), (φ z - φ z₀) / (z - z₀))) =
      φ z₀ by ring] at hsum

private lemma circleMap_sub_inv_conj_sum {w z : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1)
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) (hne : w ≠ z) :
    w * Complex.I / (w - z) +
      starRingEnd ℂ w * Complex.I / (starRingEnd ℂ w - starRingEnd ℂ z) = Complex.I := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [conj_eq_inv_of_mem_sphere hw, conj_eq_inv_of_mem_sphere hz]
  field_simp [hw0, hz0, sub_ne_zero.mpr hne, sub_ne_zero.mpr (fun h ↦ hne (inv_inj.mp h))]; ring

private lemma circleMap_two_pi_sub (θ : ℝ) :
    circleMap 0 1 (2 * Real.pi - θ) = starRingEnd ℂ (circleMap 0 1 θ) := by
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_ofNat, sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I,
    one_div, ← Complex.exp_neg, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring_nf

/-- Conjugate-pair outer Plemelj sum on the unit circle: for conjugate-symmetric Lipschitz `φ` on
`sphere 0 1`, `N_out(z₀) + N_out(conj z₀) = 2 + φ z₀ - π⁻¹ ∫_0^π φ(e^{iθ}) dθ`. -/
theorem circleCauchyOuter_add_conj_radial {K : ℝ≥0} {φ : ℂ → ℂ}
    (hφ : LipschitzOnWith K φ (Metric.sphere (0 : ℂ) 1))
    (hconj : ∀ z ∈ Metric.sphere (0 : ℂ) 1, φ (starRingEnd ℂ z) = φ z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.sphere (0 : ℂ) 1) :
    (1 - (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1), (φ z - φ z₀) / (z - z₀))) +
      (1 - (2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C(0, 1), (φ z - φ (starRingEnd ℂ z₀)) / (z - starRingEnd ℂ z₀))) =
      2 + φ z₀ - (Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..Real.pi, φ (circleMap 0 1 θ)) ∧
    Tendsto (fun r : ℝ ↦ circleCauchyOuter φ ((r : ℂ) * z₀) +
      circleCauchyOuter φ ((r : ℂ) * starRingEnd ℂ z₀)) (𝓝[>] 1)
      (𝓝 (2 + φ z₀ - (Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..Real.pi, φ (circleMap 0 1 θ)))) := by
  have hz₀_bar : starRingEnd ℂ z₀ ∈ Metric.sphere (0 : ℂ) 1 := by
    simpa [mem_sphere_zero_iff_norm] using hz₀
  have hint1 := circleIntegrable_lipschitz_sub hφ hz₀
  have hint2 := circleIntegrable_lipschitz_sub hφ hz₀_bar
  set H : ℝ → ℂ := fun θ ↦ deriv (circleMap 0 1) θ *
    ((φ (circleMap 0 1 θ) - φ z₀) / (circleMap 0 1 θ - z₀) +
      (φ (circleMap 0 1 θ) - φ (starRingEnd ℂ z₀)) / (circleMap 0 1 θ - starRingEnd ℂ z₀))
  have hsum : IntervalIntegrable H volume 0 (2 * Real.pi) :=
    (hint1.out.add hint2.out).congr fun θ _ ↦ by simp only [H, smul_eq_mul]; ring
  have hpi : Real.pi ∈ uIcc 0 (2 * Real.pi) :=
    mem_uIcc.mpr (Or.inl ⟨pi_pos.le, by linarith [pi_pos]⟩)
  have hH1 := hsum.mono_set (uIcc_subset_uIcc_left hpi)
  have hH2 := hsum.mono_set (uIcc_subset_uIcc_right hpi)
  have h_eq : ∀ᵐ θ : ℝ ∂volume, θ ∈ Ι (0 : ℝ) Real.pi →
      H θ + H (2 * Real.pi - θ) = (2 * Complex.I) * (φ (circleMap 0 1 θ) - φ z₀) :=
    ((((countable_singleton z₀).preimage_circleMap 0 one_ne_zero).ae_notMem volume).and
      (((countable_singleton (starRingEnd ℂ z₀)).preimage_circleMap 0
        one_ne_zero).ae_notMem volume)).mono fun θ ⟨hne1, hne2⟩ _ ↦ by
      have hw := circleMap_mem_sphere 0 zero_le_one θ
      have h1 := circleMap_sub_inv_conj_sum hw hz₀ hne1
      have h2 := circleMap_sub_inv_conj_sum hw hz₀_bar hne2; rw [Complex.conj_conj] at h2
      simp only [H, deriv_circleMap, circleMap_two_pi_sub, hconj _ hz₀, hconj _ hw]
      linear_combination (φ (circleMap 0 1 θ) - φ z₀) * h1 + (φ (circleMap 0 1 θ) - φ z₀) * h2
  have h_ci : (∮ z in C(0, 1), (φ z - φ z₀) / (z - z₀)) +
      (∮ z in C(0, 1), (φ z - φ (starRingEnd ℂ z₀)) / (z - starRingEnd ℂ z₀)) =
      (2 * Complex.I) * ((∫ θ in (0 : ℝ)..Real.pi, φ (circleMap 0 1 θ)) -
        (Real.pi : ℂ) * φ z₀) := by
    have hH2' : IntervalIntegrable (fun θ ↦ H (2 * Real.pi - θ)) volume 0 Real.pi := by
      simpa [two_mul] using (hH2.comp_sub_left (2 * Real.pi)).symm
    have hcont : Continuous fun θ : ℝ ↦ φ (circleMap 0 1 θ) := hφ.continuousOn.comp_continuous
      (continuous_circleMap 0 1) (circleMap_mem_sphere 0 zero_le_one)
    rw [← circleIntegral.integral_add hint1 hint2]; change (∫ θ in (0 : ℝ)..2 * Real.pi, H θ) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals hH1 hH2,
      show ∫ θ in Real.pi..(2 * Real.pi), H θ = ∫ u in (0 : ℝ)..Real.pi, H (2 * Real.pi - u) by
        rw [intervalIntegral.integral_comp_sub_left H (2 * Real.pi)]; simp [two_mul],
      ← intervalIntegral.integral_add hH1 hH2', intervalIntegral.integral_congr_ae h_eq,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hcont.intervalIntegrable 0 Real.pi) intervalIntegrable_const]
    simp [Complex.real_smul]
  suffices h_alg : _ from ⟨h_alg, h_alg ▸ ((tendsto_circleCauchyOuter_radial hφ hz₀).add
    (tendsto_circleCauchyOuter_radial hφ hz₀_bar))⟩
  rw [show ∀ a b c : ℂ, (1 - c * a) + (1 - c * b) = 2 - c * (a + b) from fun _ _ _ ↦ by ring,
    h_ci]; field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero, Complex.I_ne_zero]; ring

/-! ### 4. Conjugate-Symmetry Contour Reduction & Integral/Density Equations -/

/-- Complex conjugation commutes with real differentiation along `h : ℝ → ℂ`. -/
theorem deriv_conj_comp (h : ℝ → ℂ) (x : ℝ) :
    deriv (fun u ↦ starRingEnd ℂ (h u)) x = starRingEnd ℂ (deriv h x) := by
  by_cases hd : DifferentiableAt ℝ h x
  · exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv
  · have hd2 : ¬DifferentiableAt ℝ (fun u ↦ starRingEnd ℂ (h u)) x := fun h' ↦ hd <| by
      simpa only [Function.comp_def, Complex.conjCLE_apply, Complex.conj_conj] using
        (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x h'.hasDerivAt).differentiableAt
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd2, map_zero]

private lemma intervalIntegrable_mul_deriv_of_contDiffOn {a b : ℝ} {h k : ℝ → ℂ}
    (hh : ContDiffOn ℝ 1 h (uIcc a b)) (hk : ContinuousOn k (uIcc a b)) :
    IntervalIntegrable (fun x ↦ k x * deriv h x) volume a b := by
  rcases eq_or_ne a b with rfl | hab
  · exact IntervalIntegrable.refl
  refine (hk.mul (hh.continuousOn_derivWithin (uniqueDiffOn_Icc (min_lt_max.mpr hab))
    le_rfl)).intervalIntegrable.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (((toFinite ({min a b, max a b} : Set ℝ)).countable.ae_notMem volume).mono
        fun x hx hmem ↦ ?_))
  have hcc := uIoc_subset_uIcc hmem; rw [uIcc, mem_Icc] at hcc; dsimp only [Pi.mul_apply]
  rw [derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne hcc.1
    (fun h ↦ hx (Or.inl h.symm)), lt_of_le_of_ne hcc.2 (fun h ↦ hx (Or.inr h))⟩)
    (by rw [uIcc]; exact Ioo_subset_Icc_self))]

/-- Conjugate-symmetric kernel contour reduction. -/
theorem contour_symmetric_conj_eq_two_I_mul_im {a b : ℝ} {f : ℝ → ℝ} {h : ℝ → ℂ} {g : ℂ → ℂ}
    (hconj : ∀ x ∈ uIcc a b, g (starRingEnd ℂ (h x)) = starRingEnd ℂ (g (h x)))
    (hint1 : IntervalIntegrable (fun x ↦ (f x : ℂ) * g (h x) * deriv h x) volume a b)
    (hint2 : IntervalIntegrable (fun x ↦ (f x : ℂ) * g (starRingEnd ℂ (h x)) *
      deriv (fun u ↦ starRingEnd ℂ (h u)) x) volume a b) :
    -(∫ x in a..b, (f x : ℂ) * g (h x) * deriv h x) +
        (∫ x in a..b, (f x : ℂ) * g (starRingEnd ℂ (h x)) *
          deriv (fun u ↦ starRingEnd ℂ (h u)) x) =
      2 * Complex.I * ((∫ x in a..b, f x * (g (starRingEnd ℂ (h x)) *
        deriv (fun u ↦ starRingEnd ℂ (h u)) x).im : ℝ) : ℂ) := by
  rw [add_comm, ← sub_eq_add_neg, ← intervalIntegral.integral_sub hint2 hint1,
    ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  set W : ℂ := g (starRingEnd ℂ (h x)) * deriv (fun u ↦ starRingEnd ℂ (h u)) x
  have hW : g (h x) * deriv h x = starRingEnd ℂ W := by
    simp only [W, map_mul, hconj x hx, deriv_conj_comp, Complex.conj_conj]
  have hid : W - starRingEnd ℂ W = 2 * Complex.I * ((W.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [mul_assoc (f x : ℂ), mul_assoc (f x : ℂ), hW, ← mul_sub, hid]; push_cast; ring

/-- `C¹` off-contour version of `contour_symmetric_conj_eq_two_I_mul_im`. -/
theorem contour_symmetric_conj_of_contDiffOn {a b : ℝ} {f : ℝ → ℝ} {h : ℝ → ℂ} {g : ℂ → ℂ}
    (hh : ContDiffOn ℝ 1 h (uIcc a b)) (hf : ContinuousOn f (uIcc a b))
    (hg1 : ContinuousOn (fun x ↦ g (h x)) (uIcc a b))
    (hg2 : ContinuousOn (fun x ↦ g (starRingEnd ℂ (h x))) (uIcc a b))
    (hconj : ∀ x ∈ uIcc a b, g (starRingEnd ℂ (h x)) = starRingEnd ℂ (g (h x))) :
    -(∫ x in a..b, (f x : ℂ) * g (h x) * deriv h x) +
        (∫ x in a..b, (f x : ℂ) * g (starRingEnd ℂ (h x)) *
          deriv (fun u ↦ starRingEnd ℂ (h u)) x) =
      2 * Complex.I * ((∫ x in a..b, f x * (g (starRingEnd ℂ (h x)) *
        deriv (fun u ↦ starRingEnd ℂ (h u)) x).im : ℝ) : ℂ) := by
  have hch : ContDiffOn ℝ 1 (fun u ↦ starRingEnd ℂ (h u)) (uIcc a b) :=
    Complex.conjCLE.contDiff.comp_contDiffOn hh
  have hi1 := intervalIntegrable_mul_deriv_of_contDiffOn hh
    ((Complex.continuous_ofReal.comp_continuousOn hf).mul hg1)
  have hi2 := intervalIntegrable_mul_deriv_of_contDiffOn hch
    ((Complex.continuous_ofReal.comp_continuousOn hf).mul hg2)
  exact contour_symmetric_conj_eq_two_I_mul_im hconj
    (by simpa [Pi.mul_apply] using hi1) (by simpa [Pi.mul_apply] using hi2)

/-- Conjugate-antisymmetric kernel contour reduction. -/
theorem contour_antisymmetric_conj_eq_two_mul_re {a b : ℝ} {f : ℝ → ℝ} {h : ℝ → ℂ} {g : ℂ → ℂ}
    (hconj : ∀ x ∈ uIcc a b, g (starRingEnd ℂ (h x)) = -starRingEnd ℂ (g (h x)))
    (hint1 : IntervalIntegrable (fun x ↦ (f x : ℂ) * g (h x) * deriv h x) volume a b)
    (hint2 : IntervalIntegrable (fun x ↦ (f x : ℂ) * g (starRingEnd ℂ (h x)) *
      deriv (fun u ↦ starRingEnd ℂ (h u)) x) volume a b) :
    -(∫ x in a..b, (f x : ℂ) * g (h x) * deriv h x) +
        (∫ x in a..b, (f x : ℂ) * g (starRingEnd ℂ (h x)) *
          deriv (fun u ↦ starRingEnd ℂ (h u)) x) =
      2 * ((∫ x in a..b, f x * (-(g (h x) * deriv h x).re) : ℝ) : ℂ) := by
  rw [add_comm, ← sub_eq_add_neg, ← intervalIntegral.integral_sub hint2 hint1,
    ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  set U : ℂ := g (h x) * deriv h x
  have hW : g (starRingEnd ℂ (h x)) * deriv (fun u ↦ starRingEnd ℂ (h u)) x =
      -starRingEnd ℂ U := by simp only [U, map_mul, hconj x hx, deriv_conj_comp, neg_mul]
  have hid : U + starRingEnd ℂ U = 2 * ((U.re : ℝ) : ℂ) := by apply Complex.ext <;> simp; ring
  rw [mul_assoc (f x : ℂ), mul_assoc (f x : ℂ), hW,
    show (f x : ℂ) * -starRingEnd ℂ U - (f x : ℂ) * U = -(f x : ℂ) * (U + starRingEnd ℂ U) by ring,
    hid]; push_cast; ring

/-- `C¹` off-contour version of `contour_antisymmetric_conj_eq_two_mul_re`. -/
theorem contour_antisymmetric_conj_of_contDiffOn {a b : ℝ} {f : ℝ → ℝ} {h : ℝ → ℂ} {g : ℂ → ℂ}
    (hh : ContDiffOn ℝ 1 h (uIcc a b)) (hf : ContinuousOn f (uIcc a b))
    (hg1 : ContinuousOn (fun x ↦ g (h x)) (uIcc a b))
    (hg2 : ContinuousOn (fun x ↦ g (starRingEnd ℂ (h x))) (uIcc a b))
    (hconj : ∀ x ∈ uIcc a b, g (starRingEnd ℂ (h x)) = -starRingEnd ℂ (g (h x))) :
    -(∫ x in a..b, (f x : ℂ) * g (h x) * deriv h x) +
        (∫ x in a..b, (f x : ℂ) * g (starRingEnd ℂ (h x)) *
          deriv (fun u ↦ starRingEnd ℂ (h u)) x) =
      2 * ((∫ x in a..b, f x * (-(g (h x) * deriv h x).re) : ℝ) : ℂ) := by
  have hch : ContDiffOn ℝ 1 (fun u ↦ starRingEnd ℂ (h u)) (uIcc a b) :=
    Complex.conjCLE.contDiff.comp_contDiffOn hh
  have hi1 := intervalIntegrable_mul_deriv_of_contDiffOn hh
    ((Complex.continuous_ofReal.comp_continuousOn hf).mul hg1)
  have hi2 := intervalIntegrable_mul_deriv_of_contDiffOn hch
    ((Complex.continuous_ofReal.comp_continuousOn hf).mul hg2)
  exact contour_antisymmetric_conj_eq_two_mul_re hconj
    (by simpa [Pi.mul_apply] using hi1) (by simpa [Pi.mul_apply] using hi2)

/-- Off-contour `C¹` reduction for the integral-equation kernel (Eqs. (2.14)--(2.15),
(B13)--(B14)). -/
theorem contour_hardEdgeKernelPhi_offContour {a b : ℝ} {f : ℝ → ℝ} {h : ℝ → ℂ} {s : ℂ}
    (hh : ContDiffOn ℝ 1 h (uIcc a b)) (hf : ContinuousOn f (uIcc a b))
    (hs : s ∉ h '' uIcc a b) (hs_conj : starRingEnd ℂ s ∉ h '' uIcc a b) :
    let I := -(∫ x in a..b, (f x : ℂ) * ((s - h x)⁻¹ + (starRingEnd ℂ s - h x)⁻¹) *
        deriv h x) +
      (∫ x in a..b, (f x : ℂ) * ((s - starRingEnd ℂ (h x))⁻¹ +
        (starRingEnd ℂ s - starRingEnd ℂ (h x))⁻¹) *
        deriv (fun u ↦ starRingEnd ℂ (h u)) x)
    I = 2 * Complex.I * ((∫ x in a..b, f x * (((s - starRingEnd ℂ (h x))⁻¹ +
      (starRingEnd ℂ s - starRingEnd ℂ (h x))⁻¹) *
      deriv (fun u ↦ starRingEnd ℂ (h u)) x).im : ℝ) : ℂ) ∧
      (2 * Real.pi * Complex.I)⁻¹ * I =
        ((2 * (2 * Real.pi)⁻¹ * ∫ x in a..b, f x * (((s - starRingEnd ℂ (h x))⁻¹ +
          (starRingEnd ℂ s - starRingEnd ℂ (h x))⁻¹) *
          deriv (fun u ↦ starRingEnd ℂ (h u)) x).im : ℝ) : ℂ) := by
  let g : ℂ → ℂ := fun z ↦ (s - z)⁻¹ + (starRingEnd ℂ s - z)⁻¹
  have hg : ∀ x ∈ uIcc a b, g (starRingEnd ℂ (h x)) = starRingEnd ℂ (g (h x)) := fun x _ ↦ by
    simp only [g, map_add, map_inv₀, map_sub, Complex.conj_conj, add_comm]
  have h1 : ∀ x ∈ uIcc a b, s - h x ≠ 0 :=
    fun x hx heq ↦ hs ⟨x, hx, (sub_eq_zero.mp heq).symm⟩
  have h2 : ∀ x ∈ uIcc a b, starRingEnd ℂ s - h x ≠ 0 :=
    fun x hx heq ↦ hs_conj ⟨x, hx, (sub_eq_zero.mp heq).symm⟩
  have h3 : ∀ x ∈ uIcc a b, s - starRingEnd ℂ (h x) ≠ 0 := fun x hx heq ↦
    hs_conj ⟨x, hx, by simpa using (congr_arg (starRingEnd ℂ) (sub_eq_zero.mp heq)).symm⟩
  have h4 : ∀ x ∈ uIcc a b, starRingEnd ℂ s - starRingEnd ℂ (h x) ≠ 0 := fun x hx heq ↦
    hs ⟨x, hx, by simpa using (congr_arg (starRingEnd ℂ) (sub_eq_zero.mp heq)).symm⟩
  have hc_h : ContinuousOn h (uIcc a b) := hh.continuousOn
  have hc_ch : ContinuousOn (fun x ↦ starRingEnd ℂ (h x)) (uIcc a b) :=
    Complex.continuous_conj.comp_continuousOn hc_h
  have hg1 : ContinuousOn (fun x ↦ g (h x)) (uIcc a b) :=
    ((continuousOn_const.sub hc_h).inv₀ h1).add ((continuousOn_const.sub hc_h).inv₀ h2)
  have hg2 : ContinuousOn (fun x ↦ g (starRingEnd ℂ (h x))) (uIcc a b) :=
    ((continuousOn_const.sub hc_ch).inv₀ h3).add ((continuousOn_const.sub hc_ch).inv₀ h4)
  have hres := contour_symmetric_conj_of_contDiffOn hh hf hg1 hg2 hg
  dsimp only [g] at hres
  refine ⟨hres, ?_⟩; rw [hres]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero, Complex.I_ne_zero]

/-- Off-contour `C¹` reduction for the density-inversion kernel (Eqs. (2.17), (B16)). -/
theorem contour_hardEdgeKernelChi_offContour {a b : ℝ} {f : ℝ → ℝ} {h : ℝ → ℂ} {s : ℂ}
    (hh : ContDiffOn ℝ 1 h (uIcc a b)) (hf : ContinuousOn f (uIcc a b))
    (hs : s ∉ h '' uIcc a b) (hs_conj : starRingEnd ℂ s ∉ h '' uIcc a b) :
    let I := -(∫ x in a..b, (f x : ℂ) * ((h x - starRingEnd ℂ s)⁻¹ - (h x - s)⁻¹) *
        deriv h x) +
      (∫ x in a..b, (f x : ℂ) * ((starRingEnd ℂ (h x) - starRingEnd ℂ s)⁻¹ -
        (starRingEnd ℂ (h x) - s)⁻¹) * deriv (fun u ↦ starRingEnd ℂ (h u)) x)
    I = 2 * ((∫ x in a..b, f x *
        (((starRingEnd ℂ s - h x)⁻¹ - (s - h x)⁻¹) * deriv h x).re : ℝ) : ℂ) ∧
      ∀ {y : ℝ}, y ≠ 0 →
        -(2 * Real.pi * Complex.I * (y : ℂ))⁻¹ * ((2 * Real.pi * Complex.I)⁻¹ * I) =
          (((2 * Real.pi ^ 2 * y)⁻¹ * ∫ x in a..b, f x *
            (((starRingEnd ℂ s - h x)⁻¹ - (s - h x)⁻¹) * deriv h x).re : ℝ) : ℂ) := by
  let g : ℂ → ℂ := fun z ↦ (z - starRingEnd ℂ s)⁻¹ - (z - s)⁻¹
  have hg : ∀ x ∈ uIcc a b, g (starRingEnd ℂ (h x)) = -starRingEnd ℂ (g (h x)) := fun x _ ↦ by
    simp only [g, map_sub, map_inv₀, Complex.conj_conj]; ring
  have h1 : ∀ x ∈ uIcc a b, h x - starRingEnd ℂ s ≠ 0 :=
    fun x hx heq ↦ hs_conj ⟨x, hx, sub_eq_zero.mp heq⟩
  have h2 : ∀ x ∈ uIcc a b, h x - s ≠ 0 :=
    fun x hx heq ↦ hs ⟨x, hx, sub_eq_zero.mp heq⟩
  have h3 : ∀ x ∈ uIcc a b, starRingEnd ℂ (h x) - starRingEnd ℂ s ≠ 0 := fun x hx heq ↦
    hs ⟨x, hx, by simpa using congr_arg (starRingEnd ℂ) (sub_eq_zero.mp heq)⟩
  have h4 : ∀ x ∈ uIcc a b, starRingEnd ℂ (h x) - s ≠ 0 := fun x hx heq ↦
    hs_conj ⟨x, hx, by simpa using congr_arg (starRingEnd ℂ) (sub_eq_zero.mp heq)⟩
  have hc_h : ContinuousOn h (uIcc a b) := hh.continuousOn
  have hc_ch : ContinuousOn (fun x ↦ starRingEnd ℂ (h x)) (uIcc a b) :=
    Complex.continuous_conj.comp_continuousOn hc_h
  have hg1 : ContinuousOn (fun x ↦ g (h x)) (uIcc a b) :=
    ((hc_h.sub continuousOn_const).inv₀ h1).sub ((hc_h.sub continuousOn_const).inv₀ h2)
  have hg2 : ContinuousOn (fun x ↦ g (starRingEnd ℂ (h x))) (uIcc a b) :=
    ((hc_ch.sub continuousOn_const).inv₀ h3).sub ((hc_ch.sub continuousOn_const).inv₀ h4)
  have hpt : ∀ x, f x * (-(g (h x) * deriv h x).re) =
      f x * (((starRingEnd ℂ s - h x)⁻¹ - (s - h x)⁻¹) * deriv h x).re := fun x ↦ by
    have hneg_inv (u v : ℂ) : (u - v)⁻¹ = -(v - u)⁻¹ := by rw [← inv_neg, neg_sub]
    have hneg : -g (h x) = (starRingEnd ℂ s - h x)⁻¹ - (s - h x)⁻¹ := by
      simp only [g]; rw [hneg_inv (h x) (starRingEnd ℂ s), hneg_inv (h x) s]; ring
    rw [← hneg]; simp [neg_mul]
  have hres := (contour_antisymmetric_conj_of_contDiffOn hh hf hg1 hg2 hg).trans
    (congr_arg (2 * ·) (congr_arg Complex.ofReal
      (intervalIntegral.integral_congr fun x _ ↦ hpt x)))
  refine ⟨hres, fun {y} hy0 ↦ ?_⟩; rw [hres]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero, Complex.I_ne_zero,
    Complex.ofReal_ne_zero.mpr hy0]
  rw [Complex.I_sq]; ring

private lemma deletedIntegrable_of_contDiffOn {a b y : ℝ} {f : ℝ → ℝ} {h : ℝ → ℂ} {g : ℂ → ℂ}
    (hy : y ∈ Set.Ioo a b) (hh : ContDiffOn ℝ 1 h (Set.Icc a b))
    (hf : ContinuousOn f (Set.Icc a b))
    (hg1 : ContinuousOn (fun x ↦ g (h x)) (Set.Icc a b \ {y}))
    (hg2 : ContinuousOn (fun x ↦ g (starRingEnd ℂ (h x))) (Set.Icc a b \ {y})) :
    (∀ ε ∈ Set.Ioo 0 (min (y - a) (b - y)),
      IntervalIntegrable (fun x ↦ (f x : ℂ) * g (h x) * deriv h x) volume a (y - ε) ∧
      IntervalIntegrable (fun x ↦ (f x : ℂ) * g (h x) * deriv h x) volume (y + ε) b) ∧
    (∀ ε ∈ Set.Ioo 0 (min (y - a) (b - y)),
      IntervalIntegrable (fun x ↦ (f x : ℂ) * g (starRingEnd ℂ (h x)) *
        deriv (fun u ↦ starRingEnd ℂ (h u)) x) volume a (y - ε) ∧
      IntervalIntegrable (fun x ↦ (f x : ℂ) * g (starRingEnd ℂ (h x)) *
        deriv (fun u ↦ starRingEnd ℂ (h u)) x) volume (y + ε) b) := by
  have hch : ContDiffOn ℝ 1 (fun u ↦ starRingEnd ℂ (h u)) (Set.Icc a b) :=
    Complex.conjCLE.contDiff.comp_contDiffOn hh
  have mk_int (u v : ℝ) (huv : u ≤ v) (hau : a ≤ u) (hvb : v ≤ b) (hyuv : y ∉ Set.Icc u v) :
      IntervalIntegrable (fun x ↦ (f x : ℂ) * g (h x) * deriv h x) volume u v ∧
      IntervalIntegrable (fun x ↦ (f x : ℂ) * g (starRingEnd ℂ (h x)) *
        deriv (fun u ↦ starRingEnd ℂ (h u)) x) volume u v := by
    have hsub : uIcc u v ⊆ Set.Icc a b := by
      rw [uIcc_of_le huv]; exact Set.Icc_subset_Icc hau hvb
    have hsub' : uIcc u v ⊆ Set.Icc a b \ {y} := fun x hx ↦
      ⟨hsub hx, fun hxy ↦ hyuv (hxy ▸ (uIcc_of_le huv ▸ hx))⟩
    have hi1 := intervalIntegrable_mul_deriv_of_contDiffOn (hh.mono hsub)
      ((Complex.continuous_ofReal.comp_continuousOn (hf.mono hsub)).mul (hg1.mono hsub'))
    have hi2 := intervalIntegrable_mul_deriv_of_contDiffOn (hch.mono hsub)
      ((Complex.continuous_ofReal.comp_continuousOn (hf.mono hsub)).mul (hg2.mono hsub'))
    exact ⟨by simpa [Pi.mul_apply] using hi1, by simpa [Pi.mul_apply] using hi2⟩
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · have h1 := mk_int a (y - ε) (by linarith [hε.2, min_le_left (y - a) (b - y)]) le_rfl
      (by linarith [hε.1, hy.2]) (fun h ↦ by linarith [h.2, hε.1])
    have h2 := mk_int (y + ε) b (by linarith [hε.2, min_le_right (y - a) (b - y)])
      (by linarith [hy.1, hε.1]) le_rfl (fun h ↦ by linarith [h.1, hε.1])
    exact ⟨h1.1, h2.1⟩
  · have h1 := mk_int a (y - ε) (by linarith [hε.2, min_le_left (y - a) (b - y)]) le_rfl
      (by linarith [hε.1, hy.2]) (fun h ↦ by linarith [h.2, hε.1])
    have h2 := mk_int (y + ε) b (by linarith [hε.2, min_le_right (y - a) (b - y)])
      (by linarith [hy.1, hε.1]) le_rfl (fun h ↦ by linarith [h.1, hε.1])
    exact ⟨h1.2, h2.2⟩

/-- Deleted-interval contour reduction and symmetric Cauchy PV limit for `hardEdgeKernelPhi`
under deleted-interval integrability (satisfied on square-root endpoint contours). -/
theorem contour_hardEdgeKernelPhi_of_deletedIntegrable {a b y : ℝ} {f : ℝ → ℝ} {h : ℝ → ℂ}
    (hy : y ∈ Set.Ioo a b)
    (hint1 : ∀ ε ∈ Set.Ioo 0 (min (y - a) (b - y)),
      IntervalIntegrable (fun x ↦ (f x : ℂ) *
        ((h y - h x)⁻¹ + (starRingEnd ℂ (h y) - h x)⁻¹) * deriv h x) volume a (y - ε) ∧
      IntervalIntegrable (fun x ↦ (f x : ℂ) *
        ((h y - h x)⁻¹ + (starRingEnd ℂ (h y) - h x)⁻¹) * deriv h x) volume (y + ε) b)
    (hint2 : ∀ ε ∈ Set.Ioo 0 (min (y - a) (b - y)),
      IntervalIntegrable (fun x ↦ (f x : ℂ) * ((h y - starRingEnd ℂ (h x))⁻¹ +
        (starRingEnd ℂ (h y) - starRingEnd ℂ (h x))⁻¹) *
        deriv (fun u ↦ starRingEnd ℂ (h u)) x) volume a (y - ε) ∧
      IntervalIntegrable (fun x ↦ (f x : ℂ) * ((h y - starRingEnd ℂ (h x))⁻¹ +
        (starRingEnd ℂ (h y) - starRingEnd ℂ (h x))⁻¹) *
        deriv (fun u ↦ starRingEnd ℂ (h u)) x) volume (y + ε) b) :
    let I : ℝ → ℂ := fun ε ↦
      (-(∫ x in a..(y - ε), (f x : ℂ) * ((h y - h x)⁻¹ + (starRingEnd ℂ (h y) - h x)⁻¹) *
          deriv h x) +
        (∫ x in a..(y - ε), (f x : ℂ) * ((h y - starRingEnd ℂ (h x))⁻¹ +
          (starRingEnd ℂ (h y) - starRingEnd ℂ (h x))⁻¹) *
          deriv (fun u ↦ starRingEnd ℂ (h u)) x)) +
      (-(∫ x in (y + ε)..b, (f x : ℂ) * ((h y - h x)⁻¹ + (starRingEnd ℂ (h y) - h x)⁻¹) *
          deriv h x) +
        (∫ x in (y + ε)..b, (f x : ℂ) * ((h y - starRingEnd ℂ (h x))⁻¹ +
          (starRingEnd ℂ (h y) - starRingEnd ℂ (h x))⁻¹) *
          deriv (fun u ↦ starRingEnd ℂ (h u)) x))
    (∀ ε ∈ Set.Ioo 0 (min (y - a) (b - y)),
      I ε = 2 * Complex.I * (((∫ x in a..(y - ε), f x * hardEdgeKernelPhi h x y) +
        ∫ x in (y + ε)..b, f x * hardEdgeKernelPhi h x y : ℝ) : ℂ)) ∧
    (∀ P : ℝ, Tendsto (fun ε : ℝ ↦ (∫ x in a..(y - ε), f x * hardEdgeKernelPhi h x y) +
        ∫ x in (y + ε)..b, f x * hardEdgeKernelPhi h x y) (𝓝[>] 0) (𝓝 P) →
      Tendsto (fun ε : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ * I ε) (𝓝[>] 0)
        (𝓝 ((2 * (2 * Real.pi)⁻¹ *
          cauchyPVIntegral (fun x ↦ f x * hardEdgeKernelPhi h x y) a b y : ℝ) : ℂ))) := by
  let g : ℂ → ℂ := fun z ↦ (h y - z)⁻¹ + (starRingEnd ℂ (h y) - z)⁻¹
  have hg : ∀ x, g (starRingEnd ℂ (h x)) = starRingEnd ℂ (g (h x)) := fun x ↦ by
    simp only [g, map_add, map_inv₀, map_sub, Complex.conj_conj, add_comm]
  have hid : ∀ ε ∈ Set.Ioo 0 (min (y - a) (b - y)),
      (-(∫ x in a..(y - ε), (f x : ℂ) * g (h x) * deriv h x) +
        (∫ x in a..(y - ε), (f x : ℂ) * g (starRingEnd ℂ (h x)) *
          deriv (fun u ↦ starRingEnd ℂ (h u)) x)) +
      (-(∫ x in (y + ε)..b, (f x : ℂ) * g (h x) * deriv h x) +
        (∫ x in (y + ε)..b, (f x : ℂ) * g (starRingEnd ℂ (h x)) *
          deriv (fun u ↦ starRingEnd ℂ (h u)) x)) =
        2 * Complex.I * (((∫ x in a..(y - ε), f x * hardEdgeKernelPhi h x y) +
          ∫ x in (y + ε)..b, f x * hardEdgeKernelPhi h x y : ℝ) : ℂ) := fun ε hε ↦ by
    have hL := contour_symmetric_conj_eq_two_I_mul_im
      (fun x _ ↦ hg x) (hint1 ε hε).1 (hint2 ε hε).1
    have hR := contour_symmetric_conj_eq_two_I_mul_im
      (fun x _ ↦ hg x) (hint1 ε hε).2 (hint2 ε hε).2
    simp only [g, ← hardEdgeKernelPhi_def] at hL hR
    rw [hL, hR]; push_cast; ring
  refine ⟨hid, fun P hPV ↦ ?_⟩
  have hδ : 0 < min (y - a) (b - y) := lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)
  have hev : (fun ε : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ *
      ((-(∫ x in a..(y - ε), (f x : ℂ) * g (h x) * deriv h x) +
        (∫ x in a..(y - ε), (f x : ℂ) * g (starRingEnd ℂ (h x)) *
          deriv (fun u ↦ starRingEnd ℂ (h u)) x)) +
      (-(∫ x in (y + ε)..b, (f x : ℂ) * g (h x) * deriv h x) +
        (∫ x in (y + ε)..b, (f x : ℂ) * g (starRingEnd ℂ (h x)) *
          deriv (fun u ↦ starRingEnd ℂ (h u)) x)))) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ((2 * (2 * Real.pi)⁻¹ *
        ((∫ x in a..(y - ε), f x * hardEdgeKernelPhi h x y) +
          ∫ x in (y + ε)..b, f x * hardEdgeKernelPhi h x y) : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    rw [hid ε hε]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero, Complex.I_ne_zero]
  rw [cauchyPVIntegral_def, hPV.limUnder_eq]
  exact ((Complex.continuous_ofReal.tendsto _).comp
    (hPV.const_mul (2 * (2 * Real.pi)⁻¹))).congr' hev.symm

/-- `C¹` deleted-interval contour reduction and symmetric Cauchy PV limit for `hardEdgeKernelPhi`
(Eqs. (2.14)--(2.15), (B13)--(B14)), without on-contour integrability assumptions. -/
theorem contour_hardEdgeKernelPhi_eq {a b y : ℝ} {f : ℝ → ℝ} {h : ℝ → ℂ}
    (hy : y ∈ Set.Ioo a b) (hh : ContDiffOn ℝ 1 h (Set.Icc a b))
    (hf : ContinuousOn f (Set.Icc a b))
    (h_ne : ∀ x ∈ Set.Icc a b, x ≠ y → h x ≠ h y ∧ h x ≠ starRingEnd ℂ (h y)) :
    let I : ℝ → ℂ := fun ε ↦
      (-(∫ x in a..(y - ε), (f x : ℂ) * ((h y - h x)⁻¹ + (starRingEnd ℂ (h y) - h x)⁻¹) *
          deriv h x) +
        (∫ x in a..(y - ε), (f x : ℂ) * ((h y - starRingEnd ℂ (h x))⁻¹ +
          (starRingEnd ℂ (h y) - starRingEnd ℂ (h x))⁻¹) *
          deriv (fun u ↦ starRingEnd ℂ (h u)) x)) +
      (-(∫ x in (y + ε)..b, (f x : ℂ) * ((h y - h x)⁻¹ + (starRingEnd ℂ (h y) - h x)⁻¹) *
          deriv h x) +
        (∫ x in (y + ε)..b, (f x : ℂ) * ((h y - starRingEnd ℂ (h x))⁻¹ +
          (starRingEnd ℂ (h y) - starRingEnd ℂ (h x))⁻¹) *
          deriv (fun u ↦ starRingEnd ℂ (h u)) x))
    (∀ ε ∈ Set.Ioo 0 (min (y - a) (b - y)),
      I ε = 2 * Complex.I * (((∫ x in a..(y - ε), f x * hardEdgeKernelPhi h x y) +
        ∫ x in (y + ε)..b, f x * hardEdgeKernelPhi h x y : ℝ) : ℂ)) ∧
    (∀ P : ℝ, Tendsto (fun ε : ℝ ↦ (∫ x in a..(y - ε), f x * hardEdgeKernelPhi h x y) +
        ∫ x in (y + ε)..b, f x * hardEdgeKernelPhi h x y) (𝓝[>] 0) (𝓝 P) →
      Tendsto (fun ε : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ * I ε) (𝓝[>] 0)
        (𝓝 ((2 * (2 * Real.pi)⁻¹ *
          cauchyPVIntegral (fun x ↦ f x * hardEdgeKernelPhi h x y) a b y : ℝ) : ℂ))) := by
  let g : ℂ → ℂ := fun z ↦ (h y - z)⁻¹ + (starRingEnd ℂ (h y) - z)⁻¹
  have hc_h : ContinuousOn h (Set.Icc a b \ {y}) := hh.continuousOn.mono Set.sdiff_subset
  have hc_ch : ContinuousOn (fun x ↦ starRingEnd ℂ (h x)) (Set.Icc a b \ {y}) :=
    Complex.continuous_conj.comp_continuousOn hc_h
  have h1 : ∀ x ∈ Set.Icc a b \ {y}, h y - h x ≠ 0 :=
    fun x hx heq ↦ (h_ne x hx.1 hx.2).1 (sub_eq_zero.mp heq).symm
  have h2 : ∀ x ∈ Set.Icc a b \ {y}, starRingEnd ℂ (h y) - h x ≠ 0 :=
    fun x hx heq ↦ (h_ne x hx.1 hx.2).2 (sub_eq_zero.mp heq).symm
  have h3 : ∀ x ∈ Set.Icc a b \ {y}, h y - starRingEnd ℂ (h x) ≠ 0 := fun x hx heq ↦
    (h_ne x hx.1 hx.2).2 (by simpa using (congr_arg (starRingEnd ℂ) (sub_eq_zero.mp heq)).symm)
  have h4 : ∀ x ∈ Set.Icc a b \ {y}, starRingEnd ℂ (h y) - starRingEnd ℂ (h x) ≠ 0 :=
    fun x hx heq ↦ (h_ne x hx.1 hx.2).1
      (by simpa using (congr_arg (starRingEnd ℂ) (sub_eq_zero.mp heq)).symm)
  have hg1 : ContinuousOn (fun x ↦ g (h x)) (Set.Icc a b \ {y}) :=
    ((continuousOn_const.sub hc_h).inv₀ h1).add ((continuousOn_const.sub hc_h).inv₀ h2)
  have hg2 : ContinuousOn (fun x ↦ g (starRingEnd ℂ (h x))) (Set.Icc a b \ {y}) :=
    ((continuousOn_const.sub hc_ch).inv₀ h3).add ((continuousOn_const.sub hc_ch).inv₀ h4)
  obtain ⟨hint1, hint2⟩ := deletedIntegrable_of_contDiffOn hy hh hf hg1 hg2
  exact contour_hardEdgeKernelPhi_of_deletedIntegrable hy hint1 hint2

/-- Deleted-interval contour reduction and symmetric Cauchy PV limit for `hardEdgeKernelChi`
yielding `densityInversionPVOp h a b f y` under deleted-interval integrability (satisfied on
square-root endpoint contours). -/
theorem contour_hardEdgeKernelChi_of_deletedIntegrable {a b y : ℝ} {f : ℝ → ℝ} {h : ℝ → ℂ}
    (hy : y ∈ Set.Ioo a b) (hy0 : y ≠ 0)
    (hint1 : ∀ ε ∈ Set.Ioo 0 (min (y - a) (b - y)),
      IntervalIntegrable (fun x ↦ (f x : ℂ) *
        ((h x - starRingEnd ℂ (h y))⁻¹ - (h x - h y)⁻¹) * deriv h x) volume a (y - ε) ∧
      IntervalIntegrable (fun x ↦ (f x : ℂ) *
        ((h x - starRingEnd ℂ (h y))⁻¹ - (h x - h y)⁻¹) * deriv h x) volume (y + ε) b)
    (hint2 : ∀ ε ∈ Set.Ioo 0 (min (y - a) (b - y)),
      IntervalIntegrable (fun x ↦ (f x : ℂ) *
        ((starRingEnd ℂ (h x) - starRingEnd ℂ (h y))⁻¹ - (starRingEnd ℂ (h x) - h y)⁻¹) *
        deriv (fun u ↦ starRingEnd ℂ (h u)) x) volume a (y - ε) ∧
      IntervalIntegrable (fun x ↦ (f x : ℂ) *
        ((starRingEnd ℂ (h x) - starRingEnd ℂ (h y))⁻¹ - (starRingEnd ℂ (h x) - h y)⁻¹) *
        deriv (fun u ↦ starRingEnd ℂ (h u)) x) volume (y + ε) b) :
    let I : ℝ → ℂ := fun ε ↦
      (-(∫ x in a..(y - ε), (f x : ℂ) * ((h x - starRingEnd ℂ (h y))⁻¹ - (h x - h y)⁻¹) *
          deriv h x) +
        (∫ x in a..(y - ε), (f x : ℂ) * ((starRingEnd ℂ (h x) - starRingEnd ℂ (h y))⁻¹ -
          (starRingEnd ℂ (h x) - h y)⁻¹) * deriv (fun u ↦ starRingEnd ℂ (h u)) x)) +
      (-(∫ x in (y + ε)..b, (f x : ℂ) * ((h x - starRingEnd ℂ (h y))⁻¹ - (h x - h y)⁻¹) *
          deriv h x) +
        (∫ x in (y + ε)..b, (f x : ℂ) * ((starRingEnd ℂ (h x) - starRingEnd ℂ (h y))⁻¹ -
          (starRingEnd ℂ (h x) - h y)⁻¹) * deriv (fun u ↦ starRingEnd ℂ (h u)) x))
    (∀ ε ∈ Set.Ioo 0 (min (y - a) (b - y)),
      I ε = 2 * (((∫ x in a..(y - ε), f x * hardEdgeKernelChi h x y) +
        ∫ x in (y + ε)..b, f x * hardEdgeKernelChi h x y : ℝ) : ℂ)) ∧
    (∀ P : ℝ, Tendsto (fun ε : ℝ ↦ (∫ x in a..(y - ε), f x * hardEdgeKernelChi h x y) +
        ∫ x in (y + ε)..b, f x * hardEdgeKernelChi h x y) (𝓝[>] 0) (𝓝 P) →
      Tendsto (fun ε : ℝ ↦ -(2 * Real.pi * Complex.I * (y : ℂ))⁻¹ *
        ((2 * Real.pi * Complex.I)⁻¹ * I ε)) (𝓝[>] 0)
        (𝓝 (densityInversionPVOp h a b f y : ℂ))) := by
  let g : ℂ → ℂ := fun z ↦ (z - starRingEnd ℂ (h y))⁻¹ - (z - h y)⁻¹
  have hg : ∀ x, g (starRingEnd ℂ (h x)) = -starRingEnd ℂ (g (h x)) := fun x ↦ by
    simp only [g, map_sub, map_inv₀, Complex.conj_conj]; ring
  have hpt : ∀ x, f x * (-(g (h x) * deriv h x).re) = f x * hardEdgeKernelChi h x y := fun x ↦ by
    have hneg_inv (u v : ℂ) : (u - v)⁻¹ = -(v - u)⁻¹ := by rw [← inv_neg, neg_sub]
    have hneg : -g (h x) = (starRingEnd ℂ (h y) - h x)⁻¹ - (h y - h x)⁻¹ := by
      simp only [g]; rw [hneg_inv (h x) (starRingEnd ℂ (h y)), hneg_inv (h x) (h y)]; ring
    rw [hardEdgeKernelChi_def, ← hneg]; simp [neg_mul]
  have hid : ∀ ε ∈ Set.Ioo 0 (min (y - a) (b - y)),
      (-(∫ x in a..(y - ε), (f x : ℂ) * g (h x) * deriv h x) +
        (∫ x in a..(y - ε), (f x : ℂ) * g (starRingEnd ℂ (h x)) *
          deriv (fun u ↦ starRingEnd ℂ (h u)) x)) +
      (-(∫ x in (y + ε)..b, (f x : ℂ) * g (h x) * deriv h x) +
        (∫ x in (y + ε)..b, (f x : ℂ) * g (starRingEnd ℂ (h x)) *
          deriv (fun u ↦ starRingEnd ℂ (h u)) x)) =
        2 * (((∫ x in a..(y - ε), f x * hardEdgeKernelChi h x y) +
          ∫ x in (y + ε)..b, f x * hardEdgeKernelChi h x y : ℝ) : ℂ) := fun ε hε ↦ by
    have hL := (contour_antisymmetric_conj_eq_two_mul_re
      (fun x _ ↦ hg x) (hint1 ε hε).1 (hint2 ε hε).1).trans
      (congr_arg (2 * ·) (congr_arg Complex.ofReal
        (intervalIntegral.integral_congr fun x _ ↦ hpt x)))
    have hR := (contour_antisymmetric_conj_eq_two_mul_re
      (fun x _ ↦ hg x) (hint1 ε hε).2 (hint2 ε hε).2).trans
      (congr_arg (2 * ·) (congr_arg Complex.ofReal
        (intervalIntegral.integral_congr fun x _ ↦ hpt x)))
    simp only [g] at hL hR
    rw [hL, hR]; push_cast; ring
  refine ⟨hid, fun P hPV ↦ ?_⟩
  have hδ : 0 < min (y - a) (b - y) := lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)
  have hev : (fun ε : ℝ ↦ -(2 * Real.pi * Complex.I * (y : ℂ))⁻¹ *
      ((2 * Real.pi * Complex.I)⁻¹ *
        ((-(∫ x in a..(y - ε), (f x : ℂ) * g (h x) * deriv h x) +
          (∫ x in a..(y - ε), (f x : ℂ) * g (starRingEnd ℂ (h x)) *
            deriv (fun u ↦ starRingEnd ℂ (h u)) x)) +
        (-(∫ x in (y + ε)..b, (f x : ℂ) * g (h x) * deriv h x) +
          (∫ x in (y + ε)..b, (f x : ℂ) * g (starRingEnd ℂ (h x)) *
            deriv (fun u ↦ starRingEnd ℂ (h u)) x))))) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ (((2 * Real.pi ^ 2 * y)⁻¹ *
        ((∫ x in a..(y - ε), f x * hardEdgeKernelChi h x y) +
          ∫ x in (y + ε)..b, f x * hardEdgeKernelChi h x y) : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    rw [hid ε hε]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero, Complex.I_ne_zero,
      Complex.ofReal_ne_zero.mpr hy0]
    rw [Complex.I_sq]; ring
  rw [densityInversionPVOp_def, cauchyPVIntegral_def, hPV.limUnder_eq]
  exact ((Complex.continuous_ofReal.tendsto _).comp
    (hPV.const_mul (2 * Real.pi ^ 2 * y)⁻¹)).congr' hev.symm

/-- `C¹` deleted-interval contour reduction and symmetric Cauchy PV limit for `hardEdgeKernelChi`
yielding `densityInversionPVOp h a b f y` (Eqs. (2.17), (B16)), without on-contour integrability
assumptions. -/
theorem contour_hardEdgeKernelChi_eq {a b y : ℝ} {f : ℝ → ℝ} {h : ℝ → ℂ}
    (hy : y ∈ Set.Ioo a b) (hy0 : y ≠ 0) (hh : ContDiffOn ℝ 1 h (Set.Icc a b))
    (hf : ContinuousOn f (Set.Icc a b))
    (h_ne : ∀ x ∈ Set.Icc a b, x ≠ y → h x ≠ h y ∧ h x ≠ starRingEnd ℂ (h y)) :
    let I : ℝ → ℂ := fun ε ↦
      (-(∫ x in a..(y - ε), (f x : ℂ) * ((h x - starRingEnd ℂ (h y))⁻¹ - (h x - h y)⁻¹) *
          deriv h x) +
        (∫ x in a..(y - ε), (f x : ℂ) * ((starRingEnd ℂ (h x) - starRingEnd ℂ (h y))⁻¹ -
          (starRingEnd ℂ (h x) - h y)⁻¹) * deriv (fun u ↦ starRingEnd ℂ (h u)) x)) +
      (-(∫ x in (y + ε)..b, (f x : ℂ) * ((h x - starRingEnd ℂ (h y))⁻¹ - (h x - h y)⁻¹) *
          deriv h x) +
        (∫ x in (y + ε)..b, (f x : ℂ) * ((starRingEnd ℂ (h x) - starRingEnd ℂ (h y))⁻¹ -
          (starRingEnd ℂ (h x) - h y)⁻¹) * deriv (fun u ↦ starRingEnd ℂ (h u)) x))
    (∀ ε ∈ Set.Ioo 0 (min (y - a) (b - y)),
      I ε = 2 * (((∫ x in a..(y - ε), f x * hardEdgeKernelChi h x y) +
        ∫ x in (y + ε)..b, f x * hardEdgeKernelChi h x y : ℝ) : ℂ)) ∧
    (∀ P : ℝ, Tendsto (fun ε : ℝ ↦ (∫ x in a..(y - ε), f x * hardEdgeKernelChi h x y) +
        ∫ x in (y + ε)..b, f x * hardEdgeKernelChi h x y) (𝓝[>] 0) (𝓝 P) →
      Tendsto (fun ε : ℝ ↦ -(2 * Real.pi * Complex.I * (y : ℂ))⁻¹ *
        ((2 * Real.pi * Complex.I)⁻¹ * I ε)) (𝓝[>] 0)
        (𝓝 (densityInversionPVOp h a b f y : ℂ))) := by
  let g : ℂ → ℂ := fun z ↦ (z - starRingEnd ℂ (h y))⁻¹ - (z - h y)⁻¹
  have hc_h : ContinuousOn h (Set.Icc a b \ {y}) := hh.continuousOn.mono Set.sdiff_subset
  have hc_ch : ContinuousOn (fun x ↦ starRingEnd ℂ (h x)) (Set.Icc a b \ {y}) :=
    Complex.continuous_conj.comp_continuousOn hc_h
  have h1 : ∀ x ∈ Set.Icc a b \ {y}, h x - starRingEnd ℂ (h y) ≠ 0 :=
    fun x hx heq ↦ (h_ne x hx.1 hx.2).2 (sub_eq_zero.mp heq)
  have h2 : ∀ x ∈ Set.Icc a b \ {y}, h x - h y ≠ 0 :=
    fun x hx heq ↦ (h_ne x hx.1 hx.2).1 (sub_eq_zero.mp heq)
  have h3 : ∀ x ∈ Set.Icc a b \ {y}, starRingEnd ℂ (h x) - starRingEnd ℂ (h y) ≠ 0 :=
    fun x hx heq ↦ (h_ne x hx.1 hx.2).1
      (by simpa using congr_arg (starRingEnd ℂ) (sub_eq_zero.mp heq))
  have h4 : ∀ x ∈ Set.Icc a b \ {y}, starRingEnd ℂ (h x) - h y ≠ 0 := fun x hx heq ↦
    (h_ne x hx.1 hx.2).2 (by simpa using congr_arg (starRingEnd ℂ) (sub_eq_zero.mp heq))
  have hg1 : ContinuousOn (fun x ↦ g (h x)) (Set.Icc a b \ {y}) :=
    ((hc_h.sub continuousOn_const).inv₀ h1).sub ((hc_h.sub continuousOn_const).inv₀ h2)
  have hg2 : ContinuousOn (fun x ↦ g (starRingEnd ℂ (h x))) (Set.Icc a b \ {y}) :=
    ((hc_ch.sub continuousOn_const).inv₀ h3).sub ((hc_ch.sub continuousOn_const).inv₀ h4)
  obtain ⟨hint1, hint2⟩ := deletedIntegrable_of_contDiffOn hy hh hf hg1 hg2
  exact contour_hardEdgeKernelChi_of_deletedIntegrable hy hy0 hint1 hint2

/-- Derivation of the repaired integral equation `f y = integralEqRHSOp V' h a b γ f y`. -/
theorem integralEqRHSOp_of_rh_jump {V' f : ℝ → ℝ} {h : ℝ → ℂ} {a b γ y : ℝ}
    (hγ : 1 + γ ≠ 0) {Np₁ Nm₁ Np₂ Nm₂ : ℂ} (hf : (f y : ℂ) = Np₁ + Nm₁)
    (hdiff : Np₁ - Nm₂ + Nm₁ - Np₂ = 0)
    (hsum : Np₁ + (γ : ℂ) * Nm₁ + Nm₂ + (γ : ℂ) * Np₂ = 2 * (V' y : ℂ) * (y : ℂ))
    (hplemelj : Np₁ + Nm₂ = (f y : ℂ) +
      2 * ((1 + (2 * Real.pi)⁻¹ * ∫ x in a..b, f x * hardEdgeKernelPhi h x y : ℝ) : ℂ)) :
    f y = integralEqRHSOp V' h a b γ f y := by
  have hc := (rh_jump_reduction_iff Np₁ Nm₁ Np₂ Nm₂ (f y) (V' y * y) γ hf hdiff).2.mp
    (by linear_combination hsum)
  rw [hplemelj] at hc; push_cast at hc
  have hr : (1 - γ) * (f y + 2 * (1 + (2 * Real.pi)⁻¹ *
      ∫ x in a..b, f x * hardEdgeKernelPhi h x y)) + 2 * γ * f y = 2 * (V' y * y) :=
    Complex.ofReal_inj.mp (by push_cast; linear_combination hc)
  rw [integralEqRHSOp_def, div_mul_eq_mul_div, ← sub_div, eq_div_iff hγ]; linarith

/-- Exact algebraic difference between the repaired and printed integral-equation RHS operators. -/
theorem integralEqRHSOp_sub_printed (V' : ℝ → ℝ) (h : ℝ → ℂ) (a b γ : ℝ) (f : ℝ → ℝ) (y : ℝ)
    (hγ0 : γ ≠ 0) (hγ1 : 1 + γ ≠ 0) :
    integralEqRHSOp V' h a b γ f y - integralEqRHSPrinted V' h a b γ f y =
      ((γ - 1) / (γ * (1 + γ))) * (V' y * y +
        (γ - 1) * (1 + (2 * Real.pi)⁻¹ * ∫ x in a..b, f x * hardEdgeKernelPhi h x y)) := by
  rw [integralEqRHSOp_def, integralEqRHSPrinted_def]; field_simp [hγ0, hγ1]; ring

/-- Exact `γ`-factor discrepancy between the repaired and printed density inversion operators. -/
theorem densityInversionOp_eq_mul_printed (h : ℝ → ℂ) (a b γ : ℝ) (f : ℝ → ℝ) (y : ℝ)
    (hγ : γ ≠ 0) : densityInversionOp h a b f y = γ * densityInversionPrinted h a b γ f y := by
  rw [densityInversionOp_def, densityInversionPrinted_def]; field_simp [hγ]

end Papers.arxiv_2010_08856
