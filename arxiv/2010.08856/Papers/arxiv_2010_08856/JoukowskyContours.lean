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
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hard-Edge and Soft-Edge Joukowsky Transformations and Contour Geometry

Branch-cut regularity, asymptotics, contour reality, conjugate symmetry, positive-root geometry,
and Case-1 counterexamples for `hardEdgeJoukowsky` (§2 Eqs. (2.3)--(2.4), Fig. 1, App. A.2) and
`softEdgeJoukowsky` (App. B Eqs. (B1)--(B3), Fig. 13) of `arXiv:2010.08856v1`.
-/

public section

noncomputable section

open Bornology Complex Filter Real Set
open scoped Topology

namespace Papers.arxiv_2010_08856

/-! ### 1. Branch Cut, Differentiability, and Asymptotics of Hard-Edge Joukowsky -/

private lemma exp_mul_I_eq (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
  rw [mul_comm Complex.I, Complex.exp_mul_I]; simp

private lemma div_add_one_im {s : ℂ} (hs : s ≠ 0) :
    ((s + 1) / s).im = -s.im / Complex.normSq s := by
  rw [show (s + 1) / s = 1 + s⁻¹ by field_simp [hs]]; simp [Complex.inv_im]

private lemma mem_ofReal_Iic_zero_iff {z : ℂ} :
    z ∈ Complex.ofReal '' Set.Iic (0 : ℝ) ↔ z.re ≤ 0 ∧ z.im = 0 :=
  ⟨fun ⟨_, hr, h⟩ ↦ h ▸ ⟨hr, rfl⟩,
    fun ⟨hre, him⟩ ↦ ⟨z.re, hre, Complex.ext rfl (by simpa using him.symm)⟩⟩

private lemma mem_slitPlane_iff_not_mem_ofReal_Iic {z : ℂ} :
    z ∈ Complex.slitPlane ↔ z ∉ Complex.ofReal '' Set.Iic (0 : ℝ) := by
  rw [Complex.mem_slitPlane_iff, mem_ofReal_Iic_zero_iff]
  by_cases h : z.im = 0 <;> simp [h, not_le]

/-- For nonzero `s : ℂ`, `(s + 1) / s` lies on `(-∞, 0]` iff `s ∈ [-1, 0)`. -/
theorem div_add_one_mem_ofReal_Iic_iff {s : ℂ} (hs : s ≠ 0) :
    (s + 1) / s ∈ Complex.ofReal '' Set.Iic (0 : ℝ) ↔
      ∃ t ∈ Set.Ico (-1 : ℝ) 0, s = (t : ℂ) := by
  constructor
  · intro h; rw [mem_ofReal_Iic_zero_iff, div_add_one_im hs] at h
    have him0 : s.im = 0 := by
      linarith [(div_eq_zero_iff.mp h.2).resolve_right (Complex.normSq_pos.mpr hs).ne']
    have hsre : s = (s.re : ℂ) := Complex.ext rfl (by simp [him0])
    have hre0 : s.re ≠ 0 := fun h0 ↦ hs (by rw [hsre, h0, Complex.ofReal_zero])
    have hdiv : (s.re + 1) / s.re ≤ 0 := by have hre := h.1; rw [hsre] at hre; exact_mod_cast hre
    have hneg : s.re < 0 := by
      by_contra! hnn; linarith [div_pos (by linarith : 0 < s.re + 1) (lt_of_le_of_ne hnn hre0.symm)]
    have hge : -1 ≤ s.re := by
      by_contra! hlt; linarith [div_pos_of_neg_of_neg (by linarith : s.re + 1 < 0) hneg]
    exact ⟨s.re, ⟨hge, hneg⟩, hsre⟩
  · rintro ⟨t, ⟨ht1, ht0⟩, rfl⟩
    exact ⟨(t + 1) / t, div_nonpos_of_nonneg_of_nonpos (by linarith) ht0.le, by push_cast; rfl⟩

/-- `(s + 1) / s` lies in the principal slit plane iff `s ∉ [-1, 0]`. -/
theorem div_add_one_mem_slitPlane_iff {s : ℂ} :
    (s + 1) / s ∈ Complex.slitPlane ↔ s ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 0 := by
  by_cases hs : s = 0
  · subst hs; simp [Complex.mem_slitPlane_iff]
  · rw [mem_slitPlane_iff_not_mem_ofReal_Iic, div_add_one_mem_ofReal_Iic_iff hs]
    refine not_congr ⟨fun ⟨t, h, ht⟩ ↦ ⟨t, ⟨h.1, h.2.le⟩, ht.symm⟩, ?_⟩
    rintro ⟨t, ⟨ht1, ht0⟩, rfl⟩; exact ⟨t, ⟨ht1, lt_of_le_of_ne ht0 fun h ↦ hs (by simp [h])⟩, rfl⟩

/-- `hardEdgeJoukowsky c θ` is complex-differentiable on `ℂ \ [-1, 0]`. -/
theorem differentiableOn_hardEdgeJoukowsky (c θ : ℝ) :
    DifferentiableOn ℂ (hardEdgeJoukowsky c θ)
      {s : ℂ | s ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 0} := by
  rw [show hardEdgeJoukowsky c θ = fun s : ℂ ↦
      (c : ℂ) * (s + 1) * ((s + 1) / s) ^ ((1 : ℂ) / (θ : ℂ)) from
    funext fun s ↦ hardEdgeJoukowsky_def c θ s]
  have hs0 : ∀ s ∈ {s : ℂ | s ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 0}, s ≠ 0 :=
    fun s hs h0 ↦ hs ⟨0, ⟨by norm_num, le_rfl⟩, h0.symm⟩
  exact ((differentiableOn_id.add (differentiableOn_const 1)).const_mul (c : ℂ)).mul
    (((differentiableOn_id.add (differentiableOn_const 1)).div differentiableOn_id hs0).cpow_const
      fun _ hs ↦ div_add_one_mem_slitPlane_iff.mpr hs)

private lemma arg_mem_Ioo_of_im_pos {z : ℂ} (hz : 0 < z.im) : z.arg ∈ Set.Ioo 0 Real.pi :=
  ⟨(Complex.arg_nonneg_iff.mpr hz.le).lt_of_ne'
      fun h ↦ by have := (Complex.arg_eq_zero_iff.mp h).2; linarith,
    Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')⟩

private lemma cpow_mul_div_add_one {s : ℂ}
    (hs : s ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 0) (α : ℂ) :
    s ^ α * ((s + 1) / s) ^ α = (s + 1) ^ α := by
  have hs0 : s ≠ 0 := fun h ↦ hs ⟨0, ⟨by norm_num, le_rfl⟩, h.symm⟩
  have hs1 : s + 1 ≠ 0 := fun h ↦
    hs ⟨-1, ⟨le_rfl, by norm_num⟩, by rw [add_eq_zero_iff_eq_neg.mp h]; norm_num⟩
  have hdiv0 : (s + 1) / s ≠ 0 := div_ne_zero hs1 hs0
  have harg : s.arg + ((s + 1) / s).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rcases lt_trichotomy s.im 0 with him | him | him
    · have ha2 := arg_mem_Ioo_of_im_pos
        (by rw [div_add_one_im hs0]; exact div_pos (neg_pos.mpr him) (Complex.normSq_pos.mpr hs0))
      exact ⟨by linarith [Complex.neg_pi_lt_arg s, ha2.1],
        by linarith [Complex.arg_neg_iff.mpr him, ha2.2]⟩
    · have hsre : s = (s.re : ℂ) := Complex.ext rfl (by simp [him])
      have hnot : s.re ∉ Set.Icc (-1 : ℝ) 0 := fun hm ↦ hs ⟨s.re, hm, hsre.symm⟩
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      have hdivpos : 0 < (s.re + 1) / s.re := hnot.elim
        (fun _ ↦ div_pos_of_neg_of_neg (by linarith) (by linarith))
        (fun _ ↦ div_pos (by linarith) (by linarith))
      rw [show (s + 1) / s = (((s.re + 1) / s.re : ℝ) : ℂ) by rw [hsre]; push_cast; rfl,
        Complex.arg_ofReal_of_nonneg hdivpos.le, add_zero]; exact Complex.arg_mem_Ioc s
    · have ha1 := arg_mem_Ioo_of_im_pos him
      have him2 : ((s + 1) / s).im < 0 := by
        rw [div_add_one_im hs0]
        exact div_neg_of_neg_of_pos (neg_neg_of_pos him) (Complex.normSq_pos.mpr hs0)
      exact ⟨by linarith [ha1.1, Complex.neg_pi_lt_arg ((s + 1) / s)],
        by linarith [ha1.2, Complex.arg_neg_iff.mpr him2]⟩
  rw [Complex.cpow_def_of_ne_zero hs0, Complex.cpow_def_of_ne_zero hdiv0,
    Complex.cpow_def_of_ne_zero hs1, ← Complex.exp_add, ← add_mul,
    ← Complex.log_mul hs0 hdiv0 harg, mul_div_cancel₀ _ hs0]

private lemma r_mul_exp_cpow {r a θ : ℝ} (hr : 0 < r) (ha1 : -Real.pi < a) (ha2 : a ≤ Real.pi) :
    ((r : ℂ) * Complex.exp (Complex.I * (a : ℂ))) ^ ((1 : ℂ) / (θ : ℂ)) =
      ((r ^ (1 / θ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((a / θ : ℝ) : ℂ)) := by
  have hne : (r : ℂ) * Complex.exp (Complex.I * (a : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hlog : Complex.log ((r : ℂ) * Complex.exp (Complex.I * (a : ℂ))) =
      (Real.log r : ℂ) + (a : ℂ) * Complex.I := by
    rw [Complex.log_ofReal_mul hr (Complex.exp_ne_zero _), mul_comm Complex.I (a : ℂ),
      Complex.log_exp (by simpa using ha1) (by simpa using ha2), Complex.ofReal_log hr.le]
  rw [Complex.cpow_def_of_ne_zero hne, hlog, add_mul, Complex.exp_add, Real.rpow_def_of_pos hr,
    Complex.ofReal_exp]; congr 2 <;> push_cast <;> ring

private lemma tendsto_one_add_inv_cpow (θ : ℝ) :
    Tendsto (fun s : ℂ ↦ (1 + s⁻¹) ^ ((1 : ℂ) / (θ : ℂ))) (cobounded ℂ) (𝓝 1) := by
  have hlim : Tendsto (fun s : ℂ ↦ 1 + s⁻¹) (cobounded ℂ) (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_inv₀_cobounded (α := ℂ))
  have hcp : Tendsto (fun x : ℂ ↦ x ^ ((1 : ℂ) / (θ : ℂ))) (𝓝 1)
      (𝓝 ((1 : ℂ) ^ ((1 : ℂ) / (θ : ℂ)))) :=
    (continuousAt_cpow_const Complex.one_mem_slitPlane).tendsto
  rw [Complex.one_cpow] at hcp; exact hcp.comp hlim

private lemma tendsto_add_one_nhdsWithin (S : Set ℂ) (θ : ℝ) :
    Tendsto (fun s : ℂ ↦ s + 1) (𝓝[S] 0) (𝓝 1) ∧
      Tendsto (fun s : ℂ ↦ (s + 1) ^ ((1 : ℂ) / (θ : ℂ))) (𝓝[S] 0) (𝓝 1) := by
  have hid : Tendsto (fun s : ℂ ↦ s) (𝓝[S] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun s : ℂ ↦ s + 1) (𝓝[S] 0) (𝓝 1) := by simpa using hid.add tendsto_const_nhds
  have hcp : Tendsto (fun x : ℂ ↦ x ^ ((1 : ℂ) / (θ : ℂ))) (𝓝 1)
      (𝓝 ((1 : ℂ) ^ ((1 : ℂ) / (θ : ℂ)))) :=
    (continuousAt_cpow_const Complex.one_mem_slitPlane).tendsto
  rw [Complex.one_cpow] at hcp; exact ⟨h1, hcp.comp h1⟩

/-- As `‖s‖ → ∞`, `hardEdgeJoukowsky c θ s / ((c : ℂ) * s) → 1`. -/
theorem hardEdgeJoukowsky_tendsto_cobounded {c : ℝ} (hc : c ≠ 0) (θ : ℝ) :
    Tendsto (fun s : ℂ ↦ hardEdgeJoukowsky c θ s / ((c : ℂ) * s)) (cobounded ℂ) (𝓝 1) := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hev : (fun s : ℂ ↦ hardEdgeJoukowsky c θ s / ((c : ℂ) * s)) =ᶠ[cobounded ℂ]
      fun s : ℂ ↦ (1 + s⁻¹) * (1 + s⁻¹) ^ ((1 : ℂ) / (θ : ℂ)) := by
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with s hs0
    rw [hardEdgeJoukowsky_def, show (s + 1) / s = 1 + s⁻¹ by field_simp [hs0]]
    field_simp [hc', hs0]
  rw [tendsto_congr' hev]
  simpa using (by simpa using tendsto_const_nhds.add (tendsto_inv₀_cobounded (α := ℂ)) :
    Tendsto (fun s : ℂ ↦ 1 + s⁻¹) (cobounded ℂ) (𝓝 1)).mul (tendsto_one_add_inv_cpow θ)

/-- As `s → 0` away from `[-1, 0]`, `s ^ (1 / θ) * hardEdgeJoukowsky c θ s → c`. -/
theorem hardEdgeJoukowsky_tendsto_zero (c θ : ℝ) :
    Tendsto (fun s : ℂ ↦ s ^ ((1 : ℂ) / (θ : ℂ)) * hardEdgeJoukowsky c θ s)
      (𝓝[{s : ℂ | s ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 0}] 0) (𝓝 (c : ℂ)) := by
  set S : Set ℂ := {s : ℂ | s ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 0}
  have hev : (fun s : ℂ ↦ s ^ ((1 : ℂ) / (θ : ℂ)) * hardEdgeJoukowsky c θ s) =ᶠ[𝓝[S] 0]
      fun s : ℂ ↦ (c : ℂ) * (s + 1) * (s + 1) ^ ((1 : ℂ) / (θ : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hardEdgeJoukowsky_def, mul_comm (s ^ _), mul_assoc, mul_assoc,
      mul_comm _ (s ^ _), cpow_mul_div_add_one hs, ← mul_assoc]
  rw [tendsto_congr' hev]; obtain ⟨h1, hpow⟩ := tendsto_add_one_nhdsWithin S θ
  simpa using (tendsto_const_nhds.mul h1).mul hpow

/-- Hard-edge Joukowsky endpoint value `J_c(-1) = 0`. -/
theorem hardEdgeJoukowsky_neg_one (c θ : ℝ) : hardEdgeJoukowsky c θ (-1) = 0 := by
  rw [hardEdgeJoukowsky_def]; simp

/-- Hard-edge Joukowsky critical endpoint value `J_c(1 / θ)` for `θ > 0`. -/
theorem hardEdgeJoukowsky_inv_theta (c : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    hardEdgeJoukowsky c θ (1 / (θ : ℂ)) =
      ((c * ((θ + 1) / θ) * (θ + 1) ^ (1 / θ) : ℝ) : ℂ) := by
  have hθ0 : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  rw [hardEdgeJoukowsky_def, show (1 / (θ : ℂ) + 1) / (1 / (θ : ℂ)) = ((θ + 1 : ℝ) : ℂ) by
      push_cast; field_simp [hθ0]; ring,
    show (1 : ℂ) / (θ : ℂ) + 1 = (((θ + 1) / θ : ℝ) : ℂ) by push_cast; field_simp [hθ0]; ring,
    show ((θ + 1 : ℝ) : ℂ) ^ ((1 : ℂ) / (θ : ℂ)) = (((θ + 1) ^ (1 / θ) : ℝ) : ℂ) by
      simpa using (Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ θ + 1) (1 / θ)).symm]
  push_cast; ring

/-- For all `θ > 0`, `J_c(1 / θ)` equals `hardEdgeEndpoint c θ`. -/
theorem hardEdgeJoukowsky_inv_theta_eq_hardEdgeEndpoint (c : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    hardEdgeJoukowsky c θ (1 / (θ : ℂ)) = (hardEdgeEndpoint c θ : ℂ) := by
  rw [hardEdgeJoukowsky_inv_theta c hθ, hardEdgeEndpoint_def]

/-- At `θ = 1`, `hardEdgeEndpoint c 1 = 4 * c`. -/
theorem hardEdgeEndpoint_one (c : ℝ) : hardEdgeEndpoint c 1 = 4 * c := by
  rw [hardEdgeEndpoint_def]; norm_num; ring

/-! ### 2. Hard-Edge Contour Parametrization and Case-1 Disproofs (Eq. (2.4), Fig. 1) -/

private lemma hardEdgeContourRadius_eq_sin_div_aux {θ φ : ℝ}
    (hθ : 1 + θ ≠ 0) (hcos : Real.cos (φ / (1 + θ)) ≠ 0) :
    hardEdgeContourRadius θ φ = Real.sin (φ / (1 + θ)) / Real.sin (θ * φ / (1 + θ)) := by
  rw [hardEdgeContourRadius_def, Real.tan_eq_sin_div_cos,
    show Real.sin φ - Real.cos φ * (Real.sin (φ / (1 + θ)) / Real.cos (φ / (1 + θ))) =
      Real.sin (θ * φ / (1 + θ)) / Real.cos (φ / (1 + θ)) by
    rw [← show φ - φ / (1 + θ) = θ * φ / (1 + θ) by field_simp [hθ]; ring, Real.sin_sub]
    field_simp [hcos]]
  by_cases hsin : Real.sin (θ * φ / (1 + θ)) = 0 <;> [simp [hsin]; field_simp [hcos, hsin]]

private lemma hardEdgeContour_sin_bounds {θ φ : ℝ} (hθ : 1 ≤ θ) (hφ : φ ∈ Set.Ioo 0 Real.pi) :
    φ / (1 + θ) ∈ Set.Ioo 0 Real.pi ∧ θ * φ / (1 + θ) ∈ Set.Ioo 0 Real.pi ∧
      0 < Real.cos (φ / (1 + θ)) := by
  have h1θ : 0 < 1 + θ := by linarith
  have hα_lt : φ / (1 + θ) < Real.pi / 2 := (div_lt_div_of_pos_right hφ.2 h1θ).trans_le
    (div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two (by linarith))
  refine ⟨⟨div_pos hφ.1 h1θ, hα_lt.trans (half_lt_self Real.pi_pos)⟩,
    ⟨div_pos (mul_pos (by linarith) hφ.1) h1θ,
      (div_lt_iff₀ h1θ |>.mpr (by nlinarith [hφ.1])).trans hφ.2⟩,
    Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos hφ.1 h1θ, Real.pi_pos], hα_lt⟩⟩

/-- On `φ ∈ (0, π)` with `1 ≤ θ`, `r(φ) = sin(φ / (1 + θ)) / sin(θ φ / (1 + θ))`. -/
theorem hardEdgeContourRadius_eq_sin_div {θ φ : ℝ} (hθ : 1 ≤ θ) (hφ : φ ∈ Set.Ioo 0 Real.pi) :
    hardEdgeContourRadius θ φ = Real.sin (φ / (1 + θ)) / Real.sin (θ * φ / (1 + θ)) :=
  hardEdgeContourRadius_eq_sin_div_aux (by linarith) (hardEdgeContour_sin_bounds hθ hφ).2.2.ne'

/-- `hardEdgeContourRadius θ φ > 0` for `1 ≤ θ` and `φ ∈ (0, π)`. -/
theorem hardEdgeContourRadius_pos {θ φ : ℝ} (hθ : 1 ≤ θ) (hφ : φ ∈ Set.Ioo 0 Real.pi) :
    0 < hardEdgeContourRadius θ φ := by
  obtain ⟨hα, hβ, _⟩ := hardEdgeContour_sin_bounds hθ hφ
  rw [hardEdgeContourRadius_eq_sin_div hθ hφ]
  exact div_pos (Real.sin_pos_of_mem_Ioo hα) (Real.sin_pos_of_mem_Ioo hβ)

/-- For `θ = 1` and `φ ∈ (0, 2π) \ {π}`, `hardEdgeContourRadius 1 φ = 1`. -/
theorem hardEdgeContourRadius_theta_one {φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 (2 * Real.pi)) (hφπ : φ ≠ Real.pi) :
    hardEdgeContourRadius 1 φ = 1 := by
  have hhalf : φ / 2 ∈ Set.Ioo 0 Real.pi := ⟨half_pos hφ.1, by linarith [hφ.2]⟩
  have hcos : Real.cos (φ / 2) ≠ 0 := fun h ↦ by
    rw [← Real.cos_pi_div_two] at h
    have heq := Real.strictAntiOn_cos.injOn ⟨hhalf.1.le, hhalf.2.le⟩
      ⟨Real.pi_div_two_pos.le, by linarith [Real.pi_pos]⟩ h
    exact hφπ (by linarith)
  rw [hardEdgeContourRadius_eq_sin_div_aux (by norm_num)
    (by simpa [show (1 + 1 : ℝ) = 2 by norm_num] using hcos)]
  simp only [one_add_one_eq_two, one_mul]; exact div_self (Real.sin_pos_of_mem_Ioo hhalf).ne'

/-- For `θ = 1` and `φ ∈ (0, π)`, `hardEdgeContourRadius 1 φ = 1`. -/
theorem hardEdgeContourRadius_theta_one_Ioo {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 Real.pi) :
    hardEdgeContourRadius 1 φ = 1 :=
  hardEdgeContourRadius_theta_one ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩ hφ.2.ne

/-- As `φ → 0⁺`, `r(φ) → 1 / θ` for `θ > 0`. -/
theorem hardEdgeContourRadius_tendsto_zero {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (hardEdgeContourRadius θ) (𝓝[>] 0) (𝓝 (1 / θ)) := by
  have h1θ : 0 < 1 + θ := by linarith
  have hev : hardEdgeContourRadius θ =ᶠ[𝓝[>] 0] fun φ ↦
      (Real.sin (φ / (1 + θ)) / (φ / (1 + θ))) /
        (Real.sin (θ * φ / (1 + θ)) / (θ * φ / (1 + θ))) * (1 / θ) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with φ hφ
    have hcos : 0 < Real.cos (φ / (1 + θ)) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [div_pos hφ.1 h1θ, Real.pi_pos], (div_lt_self hφ.1 (by linarith)).trans hφ.2⟩
    rw [hardEdgeContourRadius_eq_sin_div_aux h1θ.ne' hcos.ne']
    have hφ0 : φ ≠ 0 := hφ.1.ne'; field_simp [hθ.ne', h1θ.ne', hφ0]
  rw [tendsto_congr' hev]
  have hid : Tendsto (fun φ : ℝ ↦ φ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlin (k : ℝ) (hk : 0 < k) : Tendsto (fun φ : ℝ ↦ k * φ / (1 + θ)) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (tendsto_const_nhds.mul hid).div_const (1 + θ))
      (by filter_upwards [self_mem_nhdsWithin] with φ hφ; exact (div_pos (mul_pos hk hφ) h1θ).ne')
  simpa using ((Real.tendsto_sin_div_nhdsNE_zero.comp (by simpa using hlin 1 one_pos)).div
    (Real.tendsto_sin_div_nhdsNE_zero.comp (hlin θ hθ)) one_ne_zero).mul tendsto_const_nhds

/-- As `φ → π⁻`, `r(φ) → 1` for `θ > 0`. -/
theorem hardEdgeContourRadius_tendsto_pi {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (hardEdgeContourRadius θ) (𝓝[<] Real.pi) (𝓝 1) := by
  by_cases hθ1 : θ = 1
  · subst hθ1; exact tendsto_const_nhds.congr' (EventuallyEq.symm <| by
      filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with φ hφ
      exact hardEdgeContourRadius_theta_one_Ioo hφ)
  · have h1θ : 0 < 1 + θ := by linarith
    have hα : Real.pi / (1 + θ) ∈ Set.Ioo 0 Real.pi :=
      ⟨div_pos Real.pi_pos h1θ, div_lt_self Real.pi_pos (by linarith)⟩
    have hcos : Real.cos (Real.pi / (1 + θ)) ≠ 0 := fun h ↦ by
      rw [← Real.cos_pi_div_two] at h
      have heq := Real.strictAntiOn_cos.injOn ⟨hα.1.le, hα.2.le⟩
        ⟨Real.pi_div_two_pos.le, by linarith [Real.pi_pos]⟩ h
      have : (1 + θ : ℝ) = 2 := by field_simp [Real.pi_ne_zero, h1θ.ne'] at heq; linarith
      exact hθ1 (by linarith)
    have htan : Real.tan (Real.pi / (1 + θ)) ≠ 0 := by
      rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero (Real.sin_pos_of_mem_Ioo hα).ne' hcos
    have htan_c : ContinuousAt (fun φ : ℝ ↦ Real.tan (φ / (1 + θ))) Real.pi :=
      (Real.continuousAt_tan.mpr hcos).comp_of_eq (continuous_id.div_const (1 + θ)).continuousAt rfl
    have hcont : ContinuousAt (hardEdgeContourRadius θ) Real.pi := by
      rw [show hardEdgeContourRadius θ = _ from funext fun φ ↦ hardEdgeContourRadius_def θ φ]
      exact htan_c.div (Real.continuous_sin.continuousAt.sub
        (Real.continuous_cos.continuousAt.mul htan_c)) (by simpa using htan)
    simpa [show hardEdgeContourRadius θ Real.pi = 1 by
      rw [hardEdgeContourRadius_def, Real.sin_pi, Real.cos_pi]; simp [htan]]
      using hcont.continuousWithinAt.tendsto

private lemma sin_mul_exp_add_sin (α β : ℝ) :
    (Real.sin α : ℂ) * Complex.exp (Complex.I * ((α + β : ℝ) : ℂ)) + (Real.sin β : ℂ) =
      (Real.sin (α + β) : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, Real.sin_add, Real.cos_add]
    linear_combination -Real.sin β * Real.sin_sq_add_cos_sq α
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im, Real.sin_add]; ring

private lemma hardEdgeContour_add_one_and_div {θ φ : ℝ}
    (hθ : 1 + θ ≠ 0) (hcos : Real.cos (φ / (1 + θ)) ≠ 0)
    (hsinα : Real.sin (φ / (1 + θ)) ≠ 0) (hsinβ : Real.sin (θ * φ / (1 + θ)) ≠ 0) :
    hardEdgeContourUpperPoint θ φ + 1 =
      ((Real.sin φ / Real.sin (θ * φ / (1 + θ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((φ / (1 + θ) : ℝ) : ℂ)) ∧
    (hardEdgeContourUpperPoint θ φ + 1) / hardEdgeContourUpperPoint θ φ =
      ((Real.sin φ / Real.sin (φ / (1 + θ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-(θ * φ / (1 + θ)) : ℝ) : ℂ)) := by
  let α : ℝ := φ / (1 + θ); let β : ℝ := θ * φ / (1 + θ)
  have hsum : α + β = φ := by simp only [α, β]; field_simp [hθ]
  have hβ' : (Real.sin β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinβ
  have hα' : (Real.sin α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinα
  have hadd : hardEdgeContourUpperPoint θ φ + 1 =
      ((Real.sin φ / Real.sin β : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := by
    rw [hardEdgeContourUpperPoint_def, hardEdgeContourRadius_eq_sin_div_aux hθ hcos,
      Complex.ofReal_div (Real.sin α) (Real.sin β), Complex.ofReal_div (Real.sin φ) (Real.sin β),
      ← hsum]; field_simp [hβ']; rw [sin_mul_exp_add_sin]
  refine ⟨hadd, ?_⟩
  rw [hadd, hardEdgeContourUpperPoint_def, hardEdgeContourRadius_eq_sin_div_aux hθ hcos,
    Complex.ofReal_div (Real.sin φ) (Real.sin β), Complex.ofReal_div (Real.sin α) (Real.sin β),
    Complex.ofReal_div (Real.sin φ) (Real.sin α), mul_div_mul_comm,
    show Complex.exp (Complex.I * (α : ℂ)) / Complex.exp (Complex.I * (φ : ℂ)) =
      Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) by
      rw [← Complex.exp_sub]; congr 1; rw [← hsum]; push_cast; ring]
  field_simp [hα', hβ']; rfl

/-- Exact real value of `hardEdgeJoukowsky c θ` along `ν₁` for `1 ≤ θ` and `φ ∈ (0, π)`. -/
theorem hardEdgeJoukowsky_contourUpperPoint (c : ℝ) {θ φ : ℝ} (hθ : 1 ≤ θ)
    (hφ : φ ∈ Set.Ioo 0 Real.pi) :
    hardEdgeJoukowsky c θ (hardEdgeContourUpperPoint θ φ) =
      ((c * (Real.sin φ / Real.sin (θ * φ / (1 + θ))) *
        (Real.sin φ / Real.sin (φ / (1 + θ))) ^ (1 / θ) : ℝ) : ℂ) := by
  obtain ⟨hα, hβ, hcos⟩ := hardEdgeContour_sin_bounds hθ hφ
  have hcpow := r_mul_exp_cpow
    (div_pos (Real.sin_pos_of_mem_Ioo hφ) (Real.sin_pos_of_mem_Ioo hα))
    (a := -(θ * φ / (1 + θ))) (θ := θ) (by linarith [hβ.2]) (by linarith [hβ.1, Real.pi_pos])
  obtain ⟨hadd, hdiv⟩ := hardEdgeContour_add_one_and_div (by linarith) hcos.ne'
    (Real.sin_pos_of_mem_Ioo hα).ne' (Real.sin_pos_of_mem_Ioo hβ).ne'
  rw [hardEdgeJoukowsky_def, hdiv, hadd, hcpow,
    show (-(θ * φ / (1 + θ)) / θ : ℝ) = -(φ / (1 + θ)) by
      field_simp [(by linarith : θ ≠ 0), (by linarith : 1 + θ ≠ 0)],
    mul_assoc (c : ℂ), mul_mul_mul_comm,
    show Complex.exp (Complex.I * ((φ / (1 + θ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((-(φ / (1 + θ)) : ℝ) : ℂ)) = 1 by rw [← Complex.exp_add]; simp,
    mul_one]; push_cast; ring

/-- On the upper contour `ν₁` (`1 ≤ θ`, `φ ∈ (0, π)`), `hardEdgeJoukowsky` is real-valued. -/
theorem hardEdgeJoukowsky_contour_im (c : ℝ) {θ φ : ℝ} (hθ : 1 ≤ θ)
    (hφ : φ ∈ Set.Ioo 0 Real.pi) :
    (hardEdgeJoukowsky c θ (hardEdgeContourUpperPoint θ φ)).im = 0 := by
  rw [hardEdgeJoukowsky_contourUpperPoint c hθ hφ, Complex.ofReal_im]

/-- Exact real part of `hardEdgeJoukowsky` on `ν₁` for `1 ≤ θ` and `φ ∈ (0, π)`. -/
theorem hardEdgeJoukowsky_contour_re (c : ℝ) {θ φ : ℝ} (hθ : 1 ≤ θ)
    (hφ : φ ∈ Set.Ioo 0 Real.pi) :
    (hardEdgeJoukowsky c θ (hardEdgeContourUpperPoint θ φ)).re =
      c * (Real.sin φ / Real.sin (θ * φ / (1 + θ))) *
        (Real.sin φ / Real.sin (φ / (1 + θ))) ^ (1 / θ) := by
  rw [hardEdgeJoukowsky_contourUpperPoint c hθ hφ, Complex.ofReal_re]

/-- For `c > 0`, `1 ≤ θ`, and `φ ∈ (0, π)`, `hardEdgeJoukowsky` maps `ν₁` into `(0, ∞)`. -/
theorem hardEdgeJoukowsky_contour_pos {c θ φ : ℝ} (hc : 0 < c) (hθ : 1 ≤ θ)
    (hφ : φ ∈ Set.Ioo 0 Real.pi) :
    (hardEdgeJoukowsky c θ (hardEdgeContourUpperPoint θ φ)).im = 0 ∧
      0 < (hardEdgeJoukowsky c θ (hardEdgeContourUpperPoint θ φ)).re := by
  obtain ⟨hα, hβ, _⟩ := hardEdgeContour_sin_bounds hθ hφ
  refine ⟨hardEdgeJoukowsky_contour_im c hθ hφ, ?_⟩
  rw [hardEdgeJoukowsky_contour_re c hθ hφ]
  exact mul_pos (mul_pos hc (div_pos (Real.sin_pos_of_mem_Ioo hφ) (Real.sin_pos_of_mem_Ioo hβ)))
    (Real.rpow_pos_of_pos (div_pos (Real.sin_pos_of_mem_Ioo hφ) (Real.sin_pos_of_mem_Ioo hα)) _)

/-- Negating `φ` conjugates `hardEdgeContourPoint θ φ`. -/
theorem hardEdgeContourPoint_neg (θ φ : ℝ) :
    hardEdgeContourPoint θ (-φ) = starRingEnd ℂ (hardEdgeContourPoint θ φ) := by
  rw [hardEdgeContourPoint_def, hardEdgeContourPoint_def, abs_neg, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; congr 2; push_cast; ring

private lemma hardEdgeContourPoint_notMem_Ioo (θ φ : ℝ) :
    hardEdgeContourPoint θ φ ∉ Complex.ofReal '' Set.Ioo (-1 : ℝ) 0 := by
  rintro ⟨t, ht, hEq⟩
  have him : hardEdgeContourRadius θ |φ| * Real.sin φ = 0 := by
    have h0 := congr_arg Complex.im hEq; rw [hardEdgeContourPoint_def, mul_comm Complex.I] at h0
    simpa using h0
  rcases mul_eq_zero.mp him with hr | hsin
  · linarith [Complex.ofReal_eq_zero.mp (by rw [hEq, hardEdgeContourPoint_def, hr]; simp), ht.2]
  · have hsin_abs : Real.sin |φ| = 0 := by
      rcases le_or_gt 0 φ with h | h <;> simp [abs_of_nonneg, abs_of_neg, h, hsin]
    have hcos_ne : Real.cos φ ≠ 0 := fun h ↦ by
      have := Real.sin_sq_add_cos_sq φ; rw [hsin, h] at this; norm_num at this
    by_cases htan : Real.tan (|φ| / (1 + θ)) = 0
    · linarith [Complex.ofReal_eq_zero.mp
        (by rw [hEq, hardEdgeContourPoint_def, hardEdgeContourRadius_def, htan]; simp), ht.2]
    · have hrad : hardEdgeContourRadius θ |φ| = -(Real.cos φ)⁻¹ := by
        rw [hardEdgeContourRadius_def, hsin_abs, Real.cos_abs, zero_sub]; field_simp [htan, hcos_ne]
      have hs : hardEdgeContourPoint θ φ = -1 := by
        rw [hardEdgeContourPoint_def, hrad, exp_mul_I_eq, hsin, Complex.ofReal_zero, zero_mul,
          add_zero, ← Complex.ofReal_mul, neg_mul, inv_mul_cancel₀ hcos_ne]; norm_num
      have htm1 : t = -1 := by exact_mod_cast hEq.trans hs
      linarith [ht.1]

/-- Conjugate symmetry of `hardEdgeJoukowsky` off the open branch cut `(-1, 0)`. -/
theorem hardEdgeJoukowsky_conj {c θ : ℝ} {s : ℂ}
    (hs : s ∉ Complex.ofReal '' Set.Ioo (-1 : ℝ) 0) :
    hardEdgeJoukowsky c θ (starRingEnd ℂ s) = starRingEnd ℂ (hardEdgeJoukowsky c θ s) := by
  by_cases h0 : s = 0
  · subst h0; rw [map_zero, hardEdgeJoukowsky_def]; simp only [zero_add, div_zero]
    by_cases hθ : θ = 0
    · subst hθ; simp
    · rw [one_div, Complex.zero_cpow (inv_ne_zero (Complex.ofReal_ne_zero.mpr hθ))]; simp
  · by_cases h1 : s = -1
    · subst h1; simp [hardEdgeJoukowsky_neg_one]
    · have hcc : s ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 0 := by
        rintro ⟨t, ⟨ht1, ht0⟩, rfl⟩
        rcases eq_or_lt_of_le ht1 with rfl | hgt; · exact h1 (by simp)
        rcases eq_or_lt_of_le ht0 with rfl | hlt; · exact h0 (by simp)
        exact hs ⟨t, ⟨hgt, hlt⟩, rfl⟩
      have harg := Complex.slitPlane_arg_ne_pi (div_add_one_mem_slitPlane_iff.mpr hcc)
      rw [hardEdgeJoukowsky_def, hardEdgeJoukowsky_def, map_mul, map_mul, Complex.conj_ofReal,
        show (starRingEnd ℂ s + 1) / starRingEnd ℂ s = starRingEnd ℂ ((s + 1) / s) by simp,
        Complex.conj_cpow _ _ harg,
        show starRingEnd ℂ ((1 : ℂ) / (θ : ℂ)) = (1 : ℂ) / (θ : ℂ) by simp]; simp

/-- Conjugate symmetry of `hardEdgeJoukowsky` along the contour `ν₁ ∪ ν₂`. -/
theorem hardEdgeJoukowsky_contourPoint_neg (c θ φ : ℝ) :
    hardEdgeJoukowsky c θ (hardEdgeContourPoint θ (-φ)) =
      starRingEnd ℂ (hardEdgeJoukowsky c θ (hardEdgeContourPoint θ φ)) := by
  rw [hardEdgeContourPoint_neg]; exact hardEdgeJoukowsky_conj (hardEdgeContourPoint_notMem_Ioo θ φ)

/-- At `θ = 1`, `hardEdgeJoukowsky c 1` maps the unit circle `e^{iφ}` to `2 c (1 + cos φ)`. -/
theorem hardEdgeJoukowsky_theta_one_exp (c φ : ℝ) :
    hardEdgeJoukowsky c 1 (Complex.exp (Complex.I * (φ : ℂ))) =
      ((2 * c * (1 + Real.cos φ) : ℝ) : ℂ) := by
  rw [hardEdgeJoukowsky_def]; simp only [Complex.ofReal_one, div_one, Complex.cpow_one]
  set w : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hcos : w + w⁻¹ = ((2 * Real.cos φ : ℝ) : ℂ) := by
    rw [show w⁻¹ = Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) by simp [w, ← Complex.exp_neg],
      show w = Complex.exp (Complex.I * (φ : ℂ)) from rfl, exp_mul_I_eq, exp_mul_I_eq,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  calc (c : ℂ) * (w + 1) * ((w + 1) / w) = (c : ℂ) * (w + w⁻¹ + 2) := by field_simp [hw0]; ring
    _ = ((2 * c * (1 + Real.cos φ) : ℝ) : ℂ) := by rw [hcos]; push_cast; ring

/-- Case-1 disproof of nonnegativity of `r(φ)` on `0 < φ < 2π`: `r(5π/3) < 0` at `θ = 2`. -/
theorem refute_hardEdgeContour_radius_nonneg_on_Ioo_two_pi :
    5 * Real.pi / 3 ∈ Set.Ioo 0 (2 * Real.pi) ∧
      hardEdgeContourRadius 2 (5 * Real.pi / 3) < 0 := by
  refine ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
  have h59 : 5 * Real.pi / 3 / (1 + 2) = 5 * Real.pi / 9 := by ring
  have hcos : Real.cos (5 * Real.pi / 3 / (1 + 2)) < 0 := by
    rw [h59]; exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  rw [hardEdgeContourRadius_eq_sin_div_aux (by norm_num) hcos.ne]
  refine div_neg_of_pos_of_neg
    (by rw [h59]; exact Real.sin_pos_of_mem_Ioo ⟨by positivity, by linarith [Real.pi_pos]⟩) ?_
  rw [show 2 * (5 * Real.pi / 3) / (1 + 2) = Real.pi / 9 + Real.pi by ring,
    Real.sin_add_pi, neg_lt_zero]
  exact Real.sin_pos_of_mem_Ioo ⟨by positivity, by linarith [Real.pi_pos]⟩

/-- Case-1 disproof that Eq. (2.4) on `0 < φ < 2π` maps to `ℝ`: at `θ = 2`, `φ = 5π/4`,
`Im J₁(r(φ) e^{iφ}) ≠ 0`. -/
theorem refute_hardEdgeContour_real_on_Ioo_two_pi :
    5 * Real.pi / 4 ∈ Set.Ioo 0 (2 * Real.pi) ∧
      (hardEdgeJoukowsky 1 2 (hardEdgeContourUpperPoint 2 (5 * Real.pi / 4))).im ≠ 0 := by
  refine ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
  set φ : ℝ := 5 * Real.pi / 4
  have hα : φ / (1 + 2) = 5 * Real.pi / 12 := by simp [φ]; ring
  have hβ : 2 * φ / (1 + 2) = 5 * Real.pi / 6 := by simp [φ]; ring
  have hsinα : 0 < Real.sin (φ / (1 + 2)) :=
    by rw [hα]; exact Real.sin_pos_of_mem_Ioo ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hcosα : 0 < Real.cos (φ / (1 + 2)) :=
    by rw [hα]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsinβ : 0 < Real.sin (2 * φ / (1 + 2)) :=
    by rw [hβ]; exact Real.sin_pos_of_mem_Ioo ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hsinφ : Real.sin φ < 0 := by
    rw [show φ = Real.pi / 4 + Real.pi by simp [φ]; ring, Real.sin_add_pi, neg_lt_zero]
    exact Real.sin_pos_of_mem_Ioo ⟨by positivity, by linarith [Real.pi_pos]⟩
  obtain ⟨hadd, hdiv⟩ := hardEdgeContour_add_one_and_div (by norm_num) hcosα.ne' hsinα.ne' hsinβ.ne'
  set v : ℝ := -Real.sin φ / Real.sin (φ / (1 + 2))
  have hv_pos : 0 < v := div_pos (neg_pos.mpr hsinφ) hsinα
  rw [hardEdgeJoukowsky_def, hdiv, hadd,
    show (-(2 * φ / (1 + 2)) : ℝ) = Real.pi / 6 - Real.pi by rw [hβ]; ring,
    Complex.ofReal_sub, mul_sub, Complex.exp_sub, mul_comm Complex.I (Real.pi : ℂ),
    Complex.exp_pi_mul_I, div_neg, div_one,
    show ((Real.sin φ / Real.sin (φ / (1 + 2)) : ℝ) : ℂ) *
        (-Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) =
      (v : ℂ) * Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) by simp only [v]; push_cast; ring,
    r_mul_exp_cpow hv_pos (a := Real.pi / 6) (θ := 2)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    Complex.ofReal_one, one_mul, mul_mul_mul_comm,
    show Complex.exp (Complex.I * ((φ / (1 + 2) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / 6 / 2 : ℝ) : ℂ)) = Complex.I by
      rw [← Complex.exp_add, show Complex.I * ((φ / (1 + 2) : ℝ) : ℂ) +
          Complex.I * ((Real.pi / 6 / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
        by rw [hα]; push_cast; ring, Complex.exp_mul_I]; simp]
  simp only [← Complex.ofReal_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, ne_eq]
  exact mul_ne_zero (div_ne_zero hsinφ.ne hsinβ.ne') (Real.rpow_pos_of_pos hv_pos _).ne'

/-! ### 3. Soft-Edge Joukowsky, Repaired Contours, and Positive Roots (App. B, Fig. 13) -/

/-- `softEdgeJoukowsky c₁ c₀ θ` is complex-differentiable on `ℂ \ [-1, 0]`. -/
theorem differentiableOn_softEdgeJoukowsky (c₁ c₀ θ : ℝ) :
    DifferentiableOn ℂ (softEdgeJoukowsky c₁ c₀ θ)
      {s : ℂ | s ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 0} := by
  rw [show softEdgeJoukowsky c₁ c₀ θ = fun s : ℂ ↦
      ((c₁ : ℂ) * s + (c₀ : ℂ)) * ((s + 1) / s) ^ ((1 : ℂ) / (θ : ℂ)) from
    funext fun s ↦ softEdgeJoukowsky_def c₁ c₀ θ s]
  have hs0 : ∀ s ∈ {s : ℂ | s ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 0}, s ≠ 0 :=
    fun s hs h0 ↦ hs ⟨0, ⟨by norm_num, le_rfl⟩, h0.symm⟩
  exact (((differentiableOn_id.const_mul (c₁ : ℂ)).add (differentiableOn_const (c₀ : ℂ))).mul
    (((differentiableOn_id.add (differentiableOn_const 1)).div differentiableOn_id hs0).cpow_const
      fun _ hs ↦ div_add_one_mem_slitPlane_iff.mpr hs))

/-- Soft-edge Joukowsky endpoint value `J_{c₁, c₀}(-1) = 0` for `θ ≠ 0`. -/
theorem softEdgeJoukowsky_neg_one (c₁ c₀ : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    softEdgeJoukowsky c₁ c₀ θ (-1) = 0 := by
  have h1θ : (1 : ℂ) / (θ : ℂ) ≠ 0 := div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr hθ)
  rw [softEdgeJoukowsky_def, neg_add_cancel, zero_div, Complex.zero_cpow h1θ, mul_zero]

/-- As `‖s‖ → ∞`, `softEdgeJoukowsky c₁ c₀ θ s / s → c₁`. -/
theorem softEdgeJoukowsky_div_tendsto_cobounded (c₁ c₀ θ : ℝ) :
    Tendsto (fun s : ℂ ↦ softEdgeJoukowsky c₁ c₀ θ s / s) (cobounded ℂ) (𝓝 (c₁ : ℂ)) := by
  have hev : (fun s : ℂ ↦ softEdgeJoukowsky c₁ c₀ θ s / s) =ᶠ[cobounded ℂ]
      fun s : ℂ ↦ ((c₁ : ℂ) + (c₀ : ℂ) * s⁻¹) * (1 + s⁻¹) ^ ((1 : ℂ) / (θ : ℂ)) := by
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with s hs0
    rw [softEdgeJoukowsky_def, show (s + 1) / s = 1 + s⁻¹ by field_simp [hs0]]; field_simp [hs0]
  rw [tendsto_congr' hev]
  have hlin : Tendsto (fun s : ℂ ↦ (c₁ : ℂ) + (c₀ : ℂ) * s⁻¹) (cobounded ℂ) (𝓝 (c₁ : ℂ)) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℂ ↦ (c₁ : ℂ)) (cobounded ℂ) (𝓝 (c₁ : ℂ))).add
      (tendsto_const_nhds.mul (tendsto_inv₀_cobounded (α := ℂ)))
  simpa using hlin.mul (tendsto_one_add_inv_cpow θ)

/-- As `‖s‖ → ∞` with `c₁ ≠ 0`, `softEdgeJoukowsky c₁ c₀ θ s / (c₁ * s) → 1`. -/
theorem softEdgeJoukowsky_tendsto_cobounded {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₀ θ : ℝ) :
    Tendsto (fun s : ℂ ↦ softEdgeJoukowsky c₁ c₀ θ s / ((c₁ : ℂ) * s)) (cobounded ℂ) (𝓝 1) := by
  rw [show (fun s : ℂ ↦ softEdgeJoukowsky c₁ c₀ θ s / ((c₁ : ℂ) * s)) =
      fun s : ℂ ↦ (softEdgeJoukowsky c₁ c₀ θ s / s) / (c₁ : ℂ) by ext s; ring]
  simpa [div_self (Complex.ofReal_ne_zero.mpr hc₁)] using
    (softEdgeJoukowsky_div_tendsto_cobounded c₁ c₀ θ).div_const (c₁ : ℂ)

/-- As `s → 0` away from `[-1, 0]`, `s ^ (1 / θ) * softEdgeJoukowsky c₁ c₀ θ s → c₀`. -/
theorem softEdgeJoukowsky_tendsto_zero (c₁ c₀ θ : ℝ) :
    Tendsto (fun s : ℂ ↦ s ^ ((1 : ℂ) / (θ : ℂ)) * softEdgeJoukowsky c₁ c₀ θ s)
      (𝓝[{s : ℂ | s ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 0}] 0) (𝓝 (c₀ : ℂ)) := by
  set S : Set ℂ := {s : ℂ | s ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 0}
  have hev : (fun s : ℂ ↦ s ^ ((1 : ℂ) / (θ : ℂ)) * softEdgeJoukowsky c₁ c₀ θ s) =ᶠ[𝓝[S] 0]
      fun s : ℂ ↦ ((c₁ : ℂ) * s + (c₀ : ℂ)) * (s + 1) ^ ((1 : ℂ) / (θ : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [softEdgeJoukowsky_def, mul_comm (s ^ _), mul_assoc, mul_comm _ (s ^ _),
      cpow_mul_div_add_one hs]
  rw [tendsto_congr' hev]
  have hid : Tendsto (fun s : ℂ ↦ s) (𝓝[S] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlin : Tendsto (fun s : ℂ ↦ (c₁ : ℂ) * s + (c₀ : ℂ)) (𝓝[S] 0) (𝓝 (c₀ : ℂ)) := by
    simpa using (tendsto_const_nhds.mul hid).add
      (tendsto_const_nhds : Tendsto (fun _ : ℂ ↦ (c₀ : ℂ)) (𝓝[S] 0) (𝓝 (c₀ : ℂ)))
  simpa using hlin.mul (tendsto_add_one_nhdsWithin S θ).2

private lemma mobius_denom_pos {r φ : ℝ}
    (hw : (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ≠ 1) :
    0 < r ^ 2 - 2 * r * Real.cos φ + 1 := by
  have hnorm := Complex.normSq_pos.mpr (sub_ne_zero.mpr hw)
  rw [Complex.normSq_apply, exp_mul_I_eq] at hnorm
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero, mul_one] at hnorm
  nlinarith [Real.sin_sq_add_cos_sq φ]

/-- Repaired Möbius inversion formula: `(r e^{iφ} - 1)⁻¹ = x(φ) + i y(φ)`. -/
theorem inv_sub_one_eq_softEdgeContourXY {r φ : ℝ}
    (hw : (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ≠ 1) :
    ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1)⁻¹ =
      (softEdgeContourX r φ : ℂ) + (softEdgeContourY r φ : ℂ) * Complex.I := by
  set D : ℝ := r ^ 2 - 2 * r * Real.cos φ + 1; have hD : D ≠ 0 := (mobius_denom_pos hw).ne'
  rw [softEdgeContourX_def, softEdgeContourY_def, exp_mul_I_eq]
  refine (eq_inv_of_mul_eq_one_left ?_).symm; rw [show r ^ 2 - 2 * r * Real.cos φ + 1 = D from rfl]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero, mul_one]
  · field_simp [hD]; dsimp only [D]; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq φ
  · field_simp [hD]; ring

private lemma mul_exp_ne_one {r φ : ℝ} (hr : 0 < r) (hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hφ0 : φ ≠ 0) : (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ≠ 1 := by
  have hsinφ : Real.sin φ ≠ 0 := fun h ↦ hφ0 ((Real.sin_eq_zero_iff_of_lt_of_lt hφ.1 hφ.2).mp h)
  intro h; have him := congr_arg Complex.im h; rw [exp_mul_I_eq] at him
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.one_im, zero_mul, add_zero, zero_add, mul_one] at him
  exact mul_ne_zero hr.ne' hsinφ him

/-- Repaired quadratic equivalence for the soft-edge contour reality condition. -/
theorem softEdgeContour_im_eq_zero_iff {c₁ c₀ θ φ r : ℝ} (hc₀ : c₀ ≠ 0) (hr : 0 < r)
    (hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi) (hφ0 : φ ≠ 0) (hsin : Real.sin (φ / θ) ≠ 0) :
    (((c₁ : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1)⁻¹ + (c₀ : ℂ)) *
        Complex.exp (Complex.I * ((φ / θ : ℝ) : ℂ))).im = 0 ↔
      softEdgeContourQuadratic c₁ c₀ θ φ r = 0 := by
  have hw := mul_exp_ne_one hr hφ hφ0
  set D : ℝ := r ^ 2 - 2 * r * Real.cos φ + 1; have hD : D ≠ 0 := (mobius_denom_pos hw).ne'
  rw [inv_sub_one_eq_softEdgeContourXY hw, exp_mul_I_eq]
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero,
    zero_add, mul_one]
  rw [softEdgeContourQuadratic_def, softEdgeContourX_def, softEdgeContourY_def]
  have hid : (c₁ * ((r * Real.cos φ - 1) / D) + c₀) * Real.sin (φ / θ) +
      c₁ * (-r * Real.sin φ / D) * Real.cos (φ / θ) = (c₀ * Real.sin (φ / θ) / D) *
        (r ^ 2 + ((c₁ / c₀) * Real.cos φ - (c₁ / c₀) * (Real.sin φ / Real.tan (φ / θ)) -
          2 * Real.cos φ) * r + (1 - c₁ / c₀)) := by
    by_cases hcos : Real.cos (φ / θ) = 0
    · rw [Real.tan_eq_sin_div_cos, hcos, div_zero, div_zero]; field_simp [hc₀, hD]
      simp only [D]; ring
    · rw [Real.tan_eq_sin_div_cos]; field_simp [hc₀, hD, hsin, hcos]; simp only [D]; ring
  rw [hid, mul_eq_zero]; simp [div_ne_zero (mul_ne_zero hc₀ hsin) hD]

/-- Equivalence between `Im J_{c₁, c₀}(s) = 0` on `|(s + 1)/s| = r, arg((s + 1)/s) = φ` and the
repaired soft-edge contour quadratic equation. -/
theorem softEdgeJoukowsky_contour_im_eq_zero_iff {c₁ c₀ θ φ r : ℝ} (hc₀ : c₀ ≠ 0) (hr : 0 < r)
    (hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi) (hφ0 : φ ≠ 0) (hsin : Real.sin (φ / θ) ≠ 0) :
    (softEdgeJoukowsky c₁ c₀ θ
        ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1)⁻¹).im = 0 ↔
      softEdgeContourQuadratic c₁ c₀ θ φ r = 0 := by
  have hw := mul_exp_ne_one hr hφ hφ0
  have hdiv : (((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1)⁻¹ + 1) /
      ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1)⁻¹ =
      (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
    have h0 := sub_ne_zero.mpr hw; field_simp [h0]; ring
  rw [softEdgeJoukowsky_def, hdiv, r_mul_exp_cpow hr (a := φ) (θ := θ) hφ.1 hφ.2.le]
  set Z : ℂ := ((c₁ : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1)⁻¹ + (c₀ : ℂ)) *
    Complex.exp (Complex.I * ((φ / θ : ℝ) : ℂ))
  rw [show ((c₁ : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1)⁻¹ + (c₀ : ℂ)) *
      (((r ^ (1 / θ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((φ / θ : ℝ) : ℂ))) =
      ((r ^ (1 / θ) : ℝ) : ℂ) * Z by simp only [Z]; ring,
    Complex.im_ofReal_mul, mul_eq_zero, or_iff_right (Real.rpow_pos_of_pos hr _).ne']
  exact softEdgeContour_im_eq_zero_iff hc₀ hr hφ hφ0 hsin

private lemma quadratic_roots_split_one {b c : ℝ} (hb : b < -2) (hc : 0 < c) (h1 : 1 + b + c < 0) :
    0 < discrim 1 b c ∧ ∃ r1 r2 : ℝ, 0 < r1 ∧ r1 < 1 ∧ 1 < r2 ∧ r1 * r2 = c ∧
      r1 ^ 2 + b * r1 + c = 0 ∧ r2 ^ 2 + b * r2 + c = 0 ∧ (r1 - 1)⁻¹ < -1 ∧ 0 < (r2 - 1)⁻¹ := by
  have hdisc : 0 < discrim 1 b c := by rw [discrim, mul_one]; nlinarith
  set d := Real.sqrt (discrim 1 b c)
  have hd_sq : d * d = discrim 1 b c := Real.mul_self_sqrt hdisc.le
  have hd_gt : -b - 2 < d := Real.lt_sqrt_of_sq_lt (by rw [discrim, mul_one]; linarith)
  have hd_lt : d < -b := by rw [Real.sqrt_lt' (by linarith), discrim, mul_one]; linarith
  have hq : ∀ r : ℝ, r = (-b + d) / 2 ∨ r = (-b - d) / 2 → r ^ 2 + b * r + c = 0 := fun r hr ↦ by
    linarith [(quadratic_eq_zero_iff one_ne_zero hd_sq.symm r).mpr (by simpa using hr)]
  refine ⟨hdisc, (-b - d) / 2, (-b + d) / 2, by linarith, by linarith, by linarith,
    by rw [discrim, mul_one] at hd_sq; linarith, hq _ (Or.inr rfl), hq _ (Or.inl rfl), ?_,
    inv_pos.mpr (by linarith)⟩
  rw [show (-b - d) / 2 - 1 = -(1 - (-b - d) / 2) by ring, inv_neg, neg_lt_neg_iff]
  exact (one_lt_inv₀ (by linarith)).mpr (by linarith)

/-- Positive discriminant of the `φ → 0` soft-edge critical quadratic for `0 < c₁ < c₀`, `1 < θ`. -/
theorem softEdgeCritical_discrim_pos {c₁ c₀ θ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₀) (hθ : 1 < θ) :
    0 < discrim 1 ((c₁ / c₀) * (1 - θ) - 2) (1 - c₁ / c₀) := by
  have hc₀ := hc₁.trans hc; have hdiv_pos := div_pos hc₁ hc₀
  exact (quadratic_roots_split_one (by nlinarith)
    (sub_pos.mpr ((div_lt_one hc₀).mpr hc)) (by nlinarith)).1

/-- At the `φ → 0` soft-edge critical equation (`0 < c₁ < c₀`, `1 < θ`), there exist two positive
roots `0 < r₁ < 1 < r₂` with product `1 - c₁ / c₀` giving `s_a < -1` and `s_b > 0`. -/
theorem softEdgeCritical_roots_pos {c₁ c₀ θ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₀) (hθ : 1 < θ) :
    ∃ r1 r2 : ℝ, 0 < r1 ∧ r1 < 1 ∧ 1 < r2 ∧ r1 * r2 = 1 - c₁ / c₀ ∧
      r1 ^ 2 + ((c₁ / c₀) * (1 - θ) - 2) * r1 + (1 - c₁ / c₀) = 0 ∧
      r2 ^ 2 + ((c₁ / c₀) * (1 - θ) - 2) * r2 + (1 - c₁ / c₀) = 0 ∧
      (r1 - 1)⁻¹ < -1 ∧ 0 < (r2 - 1)⁻¹ := by
  have hc₀ := hc₁.trans hc; have hdiv_pos := div_pos hc₁ hc₀
  exact (quadratic_roots_split_one (by nlinarith)
    (sub_pos.mpr ((div_lt_one hc₀).mpr hc)) (by nlinarith)).2

private lemma tendsto_softEdgeContourQuadratic_coeff {c₁ c₀ θ : ℝ} (hθ : θ ≠ 0) :
    Tendsto (fun φ : ℝ ↦ (c₁ / c₀) * Real.cos φ -
        (c₁ / c₀) * (Real.sin φ / Real.tan (φ / θ)) - 2 * Real.cos φ)
      (𝓝[≠] 0) (𝓝 ((c₁ / c₀) * (1 - θ) - 2)) := by
  have hid : Tendsto (fun φ : ℝ ↦ φ) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlin : Tendsto (fun φ : ℝ ↦ φ / θ) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hid.div_const θ)
      (by filter_upwards [self_mem_nhdsWithin] with φ hφ
          exact div_ne_zero (Set.mem_compl_singleton_iff.mp hφ) hθ)
  have hratio : Tendsto (fun φ : ℝ ↦ Real.sin φ / Real.tan (φ / θ)) (𝓝[≠] 0) (𝓝 θ) := by
    have hev : (fun φ : ℝ ↦ Real.sin φ / Real.tan (φ / θ)) =ᶠ[𝓝[≠] 0]
        fun φ : ℝ ↦ (Real.sin φ / φ) / (Real.tan (φ / θ) / (φ / θ)) * θ := by
      filter_upwards [self_mem_nhdsWithin] with φ hφ
      have hφ0 : φ ≠ 0 := Set.mem_compl_singleton_iff.mp hφ
      by_cases htan : Real.tan (φ / θ) = 0 <;> [simp [htan]; field_simp [hφ0, hθ, htan]]
    rw [tendsto_congr' hev]; simpa using ((Real.tendsto_sin_div_nhdsNE_zero.div
      (Real.tendsto_tan_div_nhdsNE_zero.comp hlin) one_ne_zero).mul tendsto_const_nhds)
  have hcos : Tendsto Real.cos (𝓝[≠] 0) (𝓝 1) := by
    simpa using (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [show (c₁ / c₀) * (1 - θ) - 2 = (c₁ / c₀) * 1 - (c₁ / c₀) * θ - 2 * 1 by ring]
  exact ((tendsto_const_nhds.mul hcos).sub (tendsto_const_nhds.mul hratio)).sub
    (tendsto_const_nhds.mul hcos)

/-- Limit of `softEdgeContourQuadratic` as `φ → 0` (`φ ≠ 0`). -/
theorem softEdgeContourQuadratic_tendsto_zero {c₁ c₀ θ r : ℝ} (hθ : θ ≠ 0) :
    Tendsto (fun φ ↦ softEdgeContourQuadratic c₁ c₀ θ φ r) (𝓝[≠] 0)
      (𝓝 (r ^ 2 + ((c₁ / c₀) * (1 - θ) - 2) * r + (1 - c₁ / c₀))) := by
  simp only [softEdgeContourQuadratic_def]
  exact (tendsto_const_nhds.add ((tendsto_softEdgeContourQuadratic_coeff hθ).mul
    tendsto_const_nhds)).add tendsto_const_nhds

/-- For small `φ ≠ 0` (`0 < c₁ < c₀`, `1 < θ`), `softEdgeContourQuadratic` has positive
discriminant and two positive roots `0 < r₁ < 1 < r₂` corresponding to `s_a < -1` and `s_b > 0`. -/
theorem softEdgeContourQuadratic_eventually_roots_pos {c₁ c₀ θ : ℝ} (hc₁ : 0 < c₁)
    (hc : c₁ < c₀) (hθ : 1 < θ) :
    ∀ᶠ φ in 𝓝[≠] 0,
      0 < discrim 1 ((c₁ / c₀) * Real.cos φ -
        (c₁ / c₀) * (Real.sin φ / Real.tan (φ / θ)) - 2 * Real.cos φ) (1 - c₁ / c₀) ∧
      ∃ r1 r2 : ℝ, 0 < r1 ∧ r1 < 1 ∧ 1 < r2 ∧ r1 * r2 = 1 - c₁ / c₀ ∧
        softEdgeContourQuadratic c₁ c₀ θ φ r1 = 0 ∧
        softEdgeContourQuadratic c₁ c₀ θ φ r2 = 0 ∧ (r1 - 1)⁻¹ < -1 ∧ 0 < (r2 - 1)⁻¹ := by
  have hc₀ := hc₁.trans hc; have hdiv_pos := div_pos hc₁ hc₀
  have hdiv_lt := (div_lt_one hc₀).mpr hc
  have hlim := tendsto_softEdgeContourQuadratic_coeff (c₁ := c₁) (c₀ := c₀) (by linarith : θ ≠ 0)
  filter_upwards [hlim.eventually (gt_mem_nhds (by nlinarith : (c₁ / c₀) * (1 - θ) - 2 < -2)),
    hlim.eventually (gt_mem_nhds (by nlinarith : (c₁ / c₀) * (1 - θ) - 2 < -(2 - c₁ / c₀)))]
    with φ hφ1 hφ2
  simpa [softEdgeContourQuadratic_def] using
    quadratic_roots_split_one hφ1 (sub_pos.mpr hdiv_lt) (by linarith)

/-- Case-1 disproof of the literal printed `y(φ)` in Eq. (B2) for all `r e^{iφ} ≠ 1`. -/
theorem refute_softEdgeContourYPrinted_general {r φ : ℝ}
    (hw : (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ≠ 1) :
    (softEdgeContourX r φ : ℂ) + (softEdgeContourYPrinted r φ : ℂ) * Complex.I ≠
      ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) - 1)⁻¹ := by
  rw [inv_sub_one_eq_softEdgeContourXY hw]; intro h; have him := congr_arg Complex.im h
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at him
  rw [softEdgeContourYPrinted_def, softEdgeContourY_def,
    div_eq_div_iff (mobius_denom_pos hw).ne' (mobius_denom_pos hw).ne'] at him
  linarith [mul_right_cancel₀ (mobius_denom_pos hw).ne' him]

/-- Concrete Case-1 counterexample to Eq. (B2) at `r = 2`, `φ = π/2`. -/
theorem refute_softEdgeContourYPrinted :
    (softEdgeContourX 2 (Real.pi / 2) : ℂ) +
        (softEdgeContourYPrinted 2 (Real.pi / 2) : ℂ) * Complex.I ≠
      ((2 : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) - 1)⁻¹ := by
  refine refute_softEdgeContourYPrinted_general fun h ↦ ?_
  have him := congr_arg Complex.im h; rw [exp_mul_I_eq] at him; simp at him

/-- Case-1 counterexample to Eq. (B3): at `θ = 2`, `c₁ = 2`, `c₀ = 1`, `φ = π/2`,
`r = (1 + √5) / 2 > 0` solves Eq. (B3), yet `Im J_{2, 1}((r e^{i π/2} - 1)⁻¹) ≠ 0`. -/
theorem refute_softEdgeContourQuadraticPrinted :
    let r : ℝ := (1 + Real.sqrt 5) / 2
    0 < r ∧ softEdgeContourQuadraticPrinted 2 1 2 (Real.pi / 2) r = 0 ∧
      (softEdgeJoukowsky 2 1 2
        (((r : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) - 1)⁻¹)).im ≠ 0 := by
  intro r; have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_sq : r ^ 2 = r + 1 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); dsimp [r]; ring_nf; nlinarith [h5]
  have htan : Real.tan (Real.pi / 2 / 2) = 1 := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]
  refine ⟨hr_pos, by rw [softEdgeContourQuadraticPrinted_def]; simp only [Real.cos_pi_div_two,
    Real.sin_pi_div_two, htan, div_one, mul_zero, zero_sub]; linarith, ?_⟩
  have hφ : Real.pi / 2 ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], half_lt_self Real.pi_pos⟩
  have hsin : Real.sin (Real.pi / 2 / 2) ≠ 0 := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring]
    exact (Real.sin_pos_of_mem_Ioo ⟨by positivity, by linarith [Real.pi_pos]⟩).ne'
  rw [ne_eq, softEdgeJoukowsky_contour_im_eq_zero_iff (by norm_num) hr_pos hφ
    (half_pos Real.pi_pos).ne' hsin, softEdgeContourQuadratic_def]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, htan, div_one, mul_zero, zero_sub,
    mul_one, sub_zero, neg_mul]; linarith

/-- At `φ = π` with `0 < c₁ < c₀`, neither root of Eq. (B3) can be nonnegative (nor positive). -/
theorem refute_softEdgeContourQuadraticPrinted_pi_no_pos_root {c₁ c₀ θ r : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₀) (hr : 0 ≤ r) :
    softEdgeContourQuadraticPrinted c₁ c₀ θ Real.pi r ≠ 0 := by
  have hc₀ := hc₁.trans hc; have hdiv_lt := (div_lt_one hc₀).mpr hc
  rw [softEdgeContourQuadraticPrinted_def, Real.cos_pi, Real.sin_pi, zero_div, sub_zero]
  linarith [show 0 < r ^ 2 + (2 - c₁ / c₀) * r + (1 - c₁ / c₀) by nlinarith]

end Papers.arxiv_2010_08856
