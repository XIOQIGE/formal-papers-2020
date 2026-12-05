module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Zelenko, "Criterion of holomorphy
   with respect to a coupling constant of continuous functions of a perturbed self-adjoint
   operator", arXiv:2012.01070v1, https://arxiv.org/abs/2012.01070v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SokhotskiLimit
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Papers.arxiv_2012_01070.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Borel Transform, Stieltjes Inversion, BTB Density, and `tHrd` (`arXiv:2012.01070`)

Formalization of the Borel-transform, Stieltjes-inversion, and rank-one spectral results in
Section 4 of Leonid Zelenko, *Criterion of holomorphy with respect to a coupling constant of
continuous functions of a perturbed self-adjoint operator* (`arXiv:2012.01070v1`):

- Lorentzian imaginary-part identity `im_borelTransform_add_I_mul` and Stieltjes inversion
  `tendsto_stieltjes_inversion` (with the exact `+π⁻¹` sign).
- **Remark `rBrtr`**: `HasBTBProperty ρ` implies `ρ ≪ volume` with bounded Radon–Nikodym
  density `btbRealDensity ρ` / `btbDensity ρ` in `L∞(ℝ) ∩ L¹(ℝ) ∩ L²(ℝ)`, vanishing a.e. outside
  `ρ.support`, plus Bochner integral and `L²`-norm comparison identities.
- Rank-one perturbation spectral and eigenvalue criteria `mem_spectrum_rankOneUnitPerturb_iff`
  and `exists_eigenvector_rankOneUnitPerturb_iff`.
- **CLI implies BTB (`tHrd`)**: `HasCLIProperty` implies `HasBTBProperty ρ`.
-/

public section

noncomputable section

open scoped ComplexInnerProductSpace ENNReal Topology
open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set

namespace Papers.arxiv_2012_01070

/-! ### Imaginary Part of the Borel Transform and Stieltjes Inversion -/

section StieltjesInversion

private lemma sub_add_I_mul_inv_eq_sokhotskiKernelSub (t x τ : ℝ) :
    ((t : ℂ) - ((x : ℂ) + Complex.I * (τ : ℂ)))⁻¹ = Complex.sokhotskiKernelSub τ (t - x) := by
  rw [Complex.sokhotskiKernelSub_def]; congr 1; push_cast; ring

private lemma norm_sokhotskiKernelSub_le_inv {τ : ℝ} (hτ : 0 < τ) (ω : ℝ) :
    ‖Complex.sokhotskiKernelSub τ ω‖ ≤ τ⁻¹ := by
  rw [Complex.norm_sokhotskiKernelSub_eq]
  refine inv_anti₀ hτ ?_
  calc τ = Real.sqrt (τ ^ 2) := (Real.sqrt_sq hτ.le).symm
    _ ≤ Real.sqrt (ω ^ 2 + τ ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ω))

/-- For `τ > 0` and a finite Borel measure `ρ` on `ℝ`, `t ↦ (t - (x + i τ))⁻¹` is `ρ`-integrable. -/
theorem integrable_borelKernel_add_I_mul (ρ : Measure ℝ) [IsFiniteMeasure ρ] (x : ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun t : ℝ ↦ ((t : ℂ) - ((x : ℂ) + Complex.I * (τ : ℂ)))⁻¹) ρ := by
  have heq : (fun t : ℝ ↦ ((t : ℂ) - ((x : ℂ) + Complex.I * (τ : ℂ)))⁻¹) =
      fun t : ℝ ↦ Complex.sokhotskiKernelSub τ (t - x) :=
    funext fun t ↦ sub_add_I_mul_inv_eq_sokhotskiKernelSub t x τ
  have hcont : Continuous (fun t : ℝ ↦ ((t : ℂ) - ((x : ℂ) + Complex.I * (τ : ℂ)))⁻¹) := by
    rw [heq]
    exact (Complex.continuous_sokhotskiKernelSub hτ.ne').comp (continuous_id.sub continuous_const)
  refine Integrable.of_bound hcont.aestronglyMeasurable τ⁻¹ (.of_forall fun t ↦ ?_)
  rw [sub_add_I_mul_inv_eq_sokhotskiKernelSub]
  exact norm_sokhotskiKernelSub_le_inv hτ (t - x)

/-- Imaginary part of the Borel transform at `x + i τ` (`τ > 0`):
`Im (B ρ (x + i τ)) = ∫ t, τ / ((t - x)² + τ²) ∂ρ`. -/
theorem im_borelTransform_add_I_mul (ρ : Measure ℝ) [IsFiniteMeasure ρ] (x : ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    (borelTransform ρ ((x : ℂ) + Complex.I * (τ : ℂ))).im =
      ∫ t : ℝ, Real.sokhotskiDeltaKernel τ (t - x) ∂ρ := by
  rw [borelTransform_def]
  have hcomm := Complex.imCLM.integral_comp_comm (integrable_borelKernel_add_I_mul ρ x hτ)
  change Complex.imCLM (∫ t : ℝ, ((t : ℂ) - ((x : ℂ) + Complex.I * (τ : ℂ)))⁻¹ ∂ρ) = _
  rw [← hcomm]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  change (((t : ℂ) - ((x : ℂ) + Complex.I * (τ : ℂ)))⁻¹).im = _
  rw [sub_add_I_mul_inv_eq_sokhotskiKernelSub, Complex.im_sokhotskiKernelSub]

private lemma integrable_sokhotskiDeltaKernel_prod (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (a b : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (Function.uncurry fun x t : ℝ ↦ Real.sokhotskiDeltaKernel τ (t - x))
      ((volume.restrict (Set.uIoc a b)).prod ρ) := by
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have hcont : Continuous (Function.uncurry fun x t : ℝ ↦ Real.sokhotskiDeltaKernel τ (t - x)) :=
    (Real.continuous_sokhotskiDeltaKernel hτ.ne').comp (continuous_snd.sub continuous_fst)
  refine Integrable.of_bound hcont.aestronglyMeasurable τ⁻¹ (.of_forall fun p ↦ ?_)
  change ‖Real.sokhotskiDeltaKernel τ (p.2 - p.1)‖ ≤ τ⁻¹
  rw [← Complex.im_sokhotskiKernelSub]
  exact (Complex.abs_im_le_norm _).trans (norm_sokhotskiKernelSub_le_inv hτ (p.2 - p.1))

private lemma intervalIntegral_im_borelTransform_eq (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (a b : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ x in a..b, (borelTransform ρ ((x : ℂ) + Complex.I * (τ : ℂ))).im =
      ∫ t : ℝ, (Real.arctan ((b - t) / τ) - Real.arctan ((a - t) / τ)) ∂ρ := by
  have hcongr : ∫ x in a..b, (borelTransform ρ ((x : ℂ) + Complex.I * (τ : ℂ))).im =
      ∫ x in a..b, ∫ t : ℝ, Real.sokhotskiDeltaKernel τ (t - x) ∂ρ :=
    intervalIntegral.integral_congr fun x _ ↦ im_borelTransform_add_I_mul ρ x hτ
  rw [hcongr, MeasureTheory.intervalIntegral_integral_swap
    (integrable_sokhotskiDeltaKernel_prod ρ a b hτ)]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  calc ∫ x in a..b, Real.sokhotskiDeltaKernel τ (t - x)
      = ∫ x in a..b, Real.sokhotskiDeltaKernel τ (x - t) :=
        intervalIntegral.integral_congr fun x _ ↦ by
          rw [← neg_sub x t, Real.sokhotskiDeltaKernel_neg_right]
    _ = ∫ ω in (a - t)..(b - t), Real.sokhotskiDeltaKernel τ ω :=
        intervalIntegral.integral_comp_sub_right (Real.sokhotskiDeltaKernel τ) t
    _ = Real.arctan ((b - t) / τ) - Real.arctan ((a - t) / τ) :=
        Real.integral_sokhotskiDeltaKernel hτ (a - t) (b - t)

private lemma continuous_arctan_sub_arctan (a b τ : ℝ) :
    Continuous (fun t : ℝ ↦ Real.arctan ((b - t) / τ) - Real.arctan ((a - t) / τ)) :=
  (Real.continuous_arctan.comp ((continuous_const.sub continuous_id).div_const τ)).sub
    (Real.continuous_arctan.comp ((continuous_const.sub continuous_id).div_const τ))

private lemma abs_arctan_sub_arctan_le_pi (u v : ℝ) :
    ‖Real.arctan u - Real.arctan v‖ ≤ Real.pi := by
  rw [Real.norm_eq_abs]
  have hu := (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan u, Real.arctan_lt_pi_div_two u⟩).le
  have hv := (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan v, Real.arctan_lt_pi_div_two v⟩).le
  linarith [abs_sub (Real.arctan u) (Real.arctan v)]

private lemma tendsto_arctan_div_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (fun τ : ℝ ↦ Real.arctan (c / τ)) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  have hdiv : Tendsto (fun τ : ℝ ↦ c / τ) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero
  exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hdiv

private lemma tendsto_arctan_div_neg {c : ℝ} (hc : c < 0) :
    Tendsto (fun τ : ℝ ↦ Real.arctan (c / τ)) (𝓝[>] 0) (𝓝 (-(Real.pi / 2))) := by
  have hdiv : Tendsto (fun τ : ℝ ↦ c / τ) (𝓝[>] 0) atBot := by
    simpa only [div_eq_mul_inv] using
      Filter.Tendsto.const_mul_atTop_of_neg hc tendsto_inv_nhdsGT_zero
  exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp hdiv

/-- **Stieltjes inversion formula** (cf. `rBrtr` in `arXiv:2012.01070v1`, with the
exact `+π⁻¹` sign for `B ρ λ = ∫ (t - λ)⁻¹ ∂ρ`): if `a ≤ b` and `ρ {a} = ρ {b} = 0`, then
`π⁻¹ ∫_a^b Im (B ρ (x + i τ)) dx → ρ((a, b])` as `τ ↓ 0`. -/
theorem tendsto_stieltjes_inversion (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {a b : ℝ} (hab : a ≤ b) (ha : ρ {a} = 0) (hb : ρ {b} = 0) :
    Tendsto
      (fun τ : ℝ ↦
        Real.pi⁻¹ * ∫ x in a..b, (borelTransform ρ ((x : ℂ) + Complex.I * (τ : ℂ))).im)
      (𝓝[>] 0) (𝓝 (ρ.real (Set.Ioc a b))) := by
  let F : ℝ → ℝ → ℝ := fun τ t ↦
    Real.pi⁻¹ * (Real.arctan ((b - t) / τ) - Real.arctan ((a - t) / τ))
  have hcongr : (fun τ : ℝ ↦
      Real.pi⁻¹ * ∫ x in a..b, (borelTransform ρ ((x : ℂ) + Complex.I * (τ : ℂ))).im) =ᶠ[𝓝[>] 0]
      fun τ : ℝ ↦ ∫ t : ℝ, F τ t ∂ρ := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [intervalIntegral_im_borelTransform_eq ρ a b hτ, ← integral_const_mul]
  refine Tendsto.congr' hcongr.symm ?_
  have h_bound : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂ρ, ‖F τ t‖ ≤ (1 : ℝ) :=
    .of_forall fun τ ↦ .of_forall fun t ↦ by
      rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
      calc Real.pi⁻¹ * ‖Real.arctan ((b - t) / τ) - Real.arctan ((a - t) / τ)‖
          ≤ Real.pi⁻¹ * Real.pi := mul_le_mul_of_nonneg_left (abs_arctan_sub_arctan_le_pi _ _)
            (inv_nonneg.mpr Real.pi_pos.le)
        _ = 1 := inv_mul_cancel₀ Real.pi_pos.ne'
  have h_lim : ∀ᵐ t ∂ρ, Tendsto (fun τ ↦ F τ t) (𝓝[>] 0)
      (𝓝 ((Set.Ioc a b).indicator (1 : ℝ → ℝ) t)) := by
    have hna : ∀ᵐ t ∂ρ, t ≠ a :=
      ae_iff.mpr (by simpa only [not_not, Set.ofPred_eq_eq_singleton] using ha)
    have hnb : ∀ᵐ t ∂ρ, t ≠ b :=
      ae_iff.mpr (by simpa only [not_not, Set.ofPred_eq_eq_singleton] using hb)
    filter_upwards [hna, hnb] with t hta htb
    rcases lt_or_gt_of_ne hta with hlt_a | hgt_a
    · have hnot : t ∉ Set.Ioc a b := fun h ↦ not_lt.mpr h.1.le hlt_a
      rw [Set.indicator_of_notMem hnot]
      simpa only [sub_self, mul_zero] using
        ((tendsto_arctan_div_pos (sub_pos.mpr (lt_of_lt_of_le hlt_a hab))).sub
          (tendsto_arctan_div_pos (sub_pos.mpr hlt_a))).const_mul Real.pi⁻¹
    · rcases lt_or_gt_of_ne htb with hlt_b | hgt_b
      · have hmem : t ∈ Set.Ioc a b := ⟨hgt_a, hlt_b.le⟩
        have hmul := ((tendsto_arctan_div_pos (sub_pos.mpr hlt_b)).sub
          (tendsto_arctan_div_neg (sub_neg.mpr hgt_a))).const_mul Real.pi⁻¹
        rw [Set.indicator_of_mem hmem, Pi.one_apply]
        rwa [show Real.pi⁻¹ * (Real.pi / 2 - -(Real.pi / 2)) = 1 by
          rw [sub_neg_eq_add, add_halves, inv_mul_cancel₀ Real.pi_pos.ne']] at hmul
      · have hnot : t ∉ Set.Ioc a b := fun h ↦ not_lt.mpr h.2 hgt_b
        rw [Set.indicator_of_notMem hnot]
        simpa only [sub_self, mul_zero] using
          ((tendsto_arctan_div_neg (sub_neg.mpr hgt_b)).sub
            (tendsto_arctan_div_neg (sub_neg.mpr hgt_a))).const_mul Real.pi⁻¹
  have hF_meas : ∀ᶠ τ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F τ) ρ :=
    .of_forall fun τ ↦
      (continuous_const.mul (continuous_arctan_sub_arctan a b τ)).aestronglyMeasurable
  simpa only [integral_indicator_one measurableSet_Ioc] using
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
      hF_meas h_bound (integrable_const (1 : ℝ)) h_lim

end StieltjesInversion

/-! ### `rBrtr`: BTB Implies Absolute Continuity with `L∞` Density -/

section Remark42BTB

private lemma nonneg_of_borelTransform_bound {ρ : Measure ℝ} {C : ℝ}
    (hC : ∀ z : ℂ, 0 < z.im → ‖borelTransform ρ z‖ ≤ C) : 0 ≤ C :=
  (norm_nonneg _).trans (hC Complex.I (by simp only [Complex.I_im, zero_lt_one]))

/-- Open-interval measure bound from an upper half-plane bound `C` on `borelTransform ρ`. -/
theorem measure_Ioo_le_of_borelTransform_bound (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {C : ℝ} (hC : ∀ z : ℂ, 0 < z.im → ‖borelTransform ρ z‖ ≤ C) (a b : ℝ) :
    ρ (Set.Ioo a b) ≤ ENNReal.ofReal (C / Real.pi) * volume (Set.Ioo a b) := by
  rcases le_or_gt a b with hab | hba
  · have hC0 : 0 ≤ C := nonneg_of_borelTransform_bound hC
    have hupper : ∀ τ : ℝ, 0 < τ →
        ∫ t in Set.Ioo a b, (Real.arctan ((b - t) / τ) - Real.arctan ((a - t) / τ)) ∂ρ ≤
          (b - a) * C := fun τ hτ ↦ by
      have hint_arctan := Integrable.of_bound
        (continuous_arctan_sub_arctan a b τ).aestronglyMeasurable (μ := ρ) Real.pi
        (.of_forall fun t ↦ abs_arctan_sub_arctan_le_pi _ _)
      have hle_full : ∫ t in Set.Ioo a b,
            (Real.arctan ((b - t) / τ) - Real.arctan ((a - t) / τ)) ∂ρ ≤
          ∫ x in a..b, (borelTransform ρ ((x : ℂ) + Complex.I * (τ : ℂ))).im := by
        rw [intervalIntegral_im_borelTransform_eq ρ a b hτ]
        exact setIntegral_le_integral hint_arctan (.of_forall fun t ↦
          sub_nonneg.mpr (Real.arctan_mono
            (div_le_div_of_nonneg_right (sub_le_sub_right hab t) hτ.le)))
      have hint_im : IntervalIntegrable
          (fun x : ℝ ↦ (borelTransform ρ ((x : ℂ) + Complex.I * (τ : ℂ))).im) volume a b := by
        rw [intervalIntegrable_iff]
        exact (integrable_sokhotskiDeltaKernel_prod ρ a b hτ).integral_prod_left.congr
          (.of_forall fun x ↦ (im_borelTransform_add_I_mul ρ x hτ).symm)
      have hle_C : ∫ x in a..b, (borelTransform ρ ((x : ℂ) + Complex.I * (τ : ℂ))).im ≤
          (b - a) * C := by
        have h := intervalIntegral.integral_mono_on hab hint_im intervalIntegrable_const
          fun x _ ↦ (Complex.im_le_norm _).trans (hC _ (by
            simp only [add_im, ofReal_im, mul_im, I_re, zero_mul, I_im, ofReal_re, one_mul,
              zero_add]; exact hτ))
        simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
      exact hle_full.trans hle_C
    have htend : Tendsto
        (fun τ : ℝ ↦
          ∫ t in Set.Ioo a b, (Real.arctan ((b - t) / τ) - Real.arctan ((a - t) / τ)) ∂ρ)
        (𝓝[>] 0) (𝓝 (ρ.real (Set.Ioo a b) * Real.pi)) := by
      have h_lim : ∀ᵐ t ∂(ρ.restrict (Set.Ioo a b)),
          Tendsto (fun τ : ℝ ↦ Real.arctan ((b - t) / τ) - Real.arctan ((a - t) / τ))
            (𝓝[>] 0) (𝓝 Real.pi) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hsub := (tendsto_arctan_div_pos (sub_pos.mpr ht.2)).sub
          (tendsto_arctan_div_neg (sub_neg.mpr ht.1))
        rwa [show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring] at hsub
      simpa only [setIntegral_const, smul_eq_mul] using
        MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ Real.pi)
          (.of_forall fun τ ↦ (continuous_arctan_sub_arctan a b τ).aestronglyMeasurable)
          (.of_forall fun τ ↦ .of_forall fun t ↦ abs_arctan_sub_arctan_le_pi _ _)
          (integrable_const Real.pi) h_lim
    have hreal : ρ.real (Set.Ioo a b) ≤ (C / Real.pi) * (b - a) := by
      have hmul := le_of_tendsto htend
        (by filter_upwards [self_mem_nhdsWithin] with τ hτ; exact hupper τ hτ)
      linarith [(le_div_iff₀ Real.pi_pos).mpr hmul,
        show (b - a) * C / Real.pi = (C / Real.pi) * (b - a) by ring]
    rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (div_nonneg hC0 Real.pi_pos.le),
      ← ENNReal.ofReal_toReal (measure_ne_top ρ (Set.Ioo a b))]
    exact ENNReal.ofReal_le_ofReal hreal
  · rw [Set.Ioo_eq_empty (not_lt.mpr hba.le), measure_empty]; exact zero_le

private lemma measure_le_of_isOpen_ordConnected {ρ : Measure ℝ} {c : ℝ≥0∞}
    (hIoo : ∀ a b : ℝ, ρ (Set.Ioo a b) ≤ c * volume (Set.Ioo a b))
    {J : Set ℝ} (hopen : IsOpen J) (hord : J.OrdConnected) :
    ρ J ≤ c * volume J := by
  let s : ℕ → Set ℝ := fun n ↦ J ∩ Set.Ioo (-(n : ℝ)) (n : ℝ)
  have hmono : Monotone s := fun m n hmn x hx ↦
    ⟨hx.1, lt_of_le_of_lt (neg_le_neg (Nat.cast_le.mpr hmn)) hx.2.1,
      lt_of_lt_of_le hx.2.2 (Nat.cast_le.mpr hmn)⟩
  have hunion : ⋃ n : ℕ, s n = J := by
    ext x; simp only [Set.mem_iUnion, s, Set.mem_inter_iff, Set.mem_Ioo]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦
      let ⟨n, hn⟩ := exists_nat_gt |x|; ⟨n, hx, (abs_lt.mp hn).1, (abs_lt.mp hn).2⟩⟩
  rw [← hunion, hmono.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  have hle_n : ρ (s n) ≤ c * volume (s n) := by
    rcases (s n).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, measure_empty]; exact zero_le
    · have hbdd : Bornology.IsBounded (s n) :=
        (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := n)).subset fun x hx ↦ by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact (abs_lt.mpr hx.2).le
      have hsn_open : IsOpen (s n) := hopen.inter isOpen_Ioo
      have hEq : s n = Set.Ioo (sInf (s n)) (sSup (s n)) := by
        ext y
        constructor
        · intro hy
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hsn_open y hy
          have hlo : y - ε / 2 ∈ s n := hball (by
            rw [Metric.mem_ball, Real.dist_eq, show y - ε / 2 - y = -(ε / 2) by ring,
              abs_neg, abs_of_pos (half_pos hε)]; linarith)
          have hhi : y + ε / 2 ∈ s n := hball (by
            rw [Metric.mem_ball, Real.dist_eq, show y + ε / 2 - y = ε / 2 by ring,
              abs_of_pos (half_pos hε)]; linarith)
          exact ⟨lt_of_le_of_lt (csInf_le hbdd.bddBelow hlo) (by linarith),
            lt_of_lt_of_le (by linarith) (le_csSup hbdd.bddAbove hhi)⟩
        · rintro ⟨hlo, hhi⟩
          obtain ⟨u, huS, huy⟩ := (csInf_lt_iff hbdd.bddBelow hne).mp hlo
          obtain ⟨v, hvS, hyv⟩ := (lt_csSup_iff hbdd.bddAbove hne).mp hhi
          exact (hord.inter Set.ordConnected_Ioo).out huS hvS ⟨huy.le, hyv.le⟩
      rw [hEq]; exact hIoo (sInf (s n)) (sSup (s n))
  exact hle_n.trans (by gcongr; exact Set.subset_iUnion s n)

private lemma measure_le_of_isOpen {ρ : Measure ℝ} {c : ℝ≥0∞}
    (hIoo : ∀ a b : ℝ, ρ (Set.Ioo a b) ≤ c * volume (Set.Ioo a b))
    {U : Set ℝ} (hU : IsOpen U) : ρ U ≤ c * volume U := by
  let 𝒞 : Set (Set ℝ) := (fun q : ℚ ↦ connectedComponentIn U (q : ℝ)) '' {q : ℚ | (q : ℝ) ∈ U}
  have h𝒞_count : 𝒞.Countable := (Set.to_countable _).image _
  have h𝒞_union : ⋃₀ 𝒞 = U := by
    ext x
    refine ⟨fun ⟨_, ⟨q, _, rfl⟩, hx⟩ ↦ connectedComponentIn_subset U (q : ℝ) hx, fun hxU ↦ ?_⟩
    obtain ⟨q, hqC⟩ := Rat.denseRange_cast.exists_mem_open hU.connectedComponentIn
      ⟨x, mem_connectedComponentIn hxU⟩
    exact ⟨connectedComponentIn U (q : ℝ), ⟨q, connectedComponentIn_subset U x hqC, rfl⟩,
      (connectedComponentIn_eq hqC).symm ▸ mem_connectedComponentIn hxU⟩
  have h𝒞_disj : 𝒞.PairwiseDisjoint id := by
    rintro C₁ ⟨q₁, _, rfl⟩ C₂ ⟨q₂, _, rfl⟩ hne
    rw [Function.onFun, id_eq, id_eq, Set.disjoint_left]
    intro y hy₁ hy₂
    exact hne ((connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₂).symm)
  have h𝒞_meas : ∀ C ∈ 𝒞, MeasurableSet C := by
    rintro C ⟨q, _, rfl⟩; exact hU.connectedComponentIn.measurableSet
  rw [← h𝒞_union, MeasureTheory.measure_sUnion h𝒞_count h𝒞_disj h𝒞_meas,
    MeasureTheory.measure_sUnion h𝒞_count h𝒞_disj h𝒞_meas, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun C ↦ ?_
  obtain ⟨q, _, hq⟩ := C.2; rw [← hq]
  exact measure_le_of_isOpen_ordConnected hIoo hU.connectedComponentIn
    isPreconnected_connectedComponentIn.ordConnected

/-- Global measure domination from an upper half-plane bound `C` on `borelTransform ρ`:
for every `E : Set ℝ`, `ρ E ≤ ENNReal.ofReal (C / π) * volume E`. -/
theorem measure_le_of_borelTransform_bound (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {C : ℝ} (hC : ∀ z : ℂ, 0 < z.im → ‖borelTransform ρ z‖ ≤ C) (E : Set ℝ) :
    ρ E ≤ ENNReal.ofReal (C / Real.pi) * volume E := by
  let c : ℝ≥0∞ := ENNReal.ofReal (C / Real.pi)
  have hreg : (c • (volume : Measure ℝ)).OuterRegular :=
    Measure.OuterRegular.smul volume ENNReal.ofReal_ne_top
  have hopen : ∀ U : Set ℝ, IsOpen U → ρ U ≤ (c • (volume : Measure ℝ)) U := fun U hU ↦ by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact measure_le_of_isOpen (measure_Ioo_le_of_borelTransform_bound ρ hC) hU
  calc ρ E ≤ ⨅ (U : Set ℝ) (_ : E ⊆ U) (_ : IsOpen U), (c • (volume : Measure ℝ)) U :=
        le_iInf fun U ↦ le_iInf fun hEU ↦ le_iInf fun hU ↦ (measure_mono hEU).trans (hopen U hU)
    _ = (c • (volume : Measure ℝ)) E := (@Set.measure_eq_iInf_isOpen _ _ _ E (c • volume) hreg).symm
    _ = c * volume E := by rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Measure-order domination `ρ ≤ ENNReal.ofReal (C / π) • volume`. -/
theorem measure_le_smul_volume_of_borelTransform_bound (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {C : ℝ} (hC : ∀ z : ℂ, 0 < z.im → ‖borelTransform ρ z‖ ≤ C) :
    ρ ≤ ENNReal.ofReal (C / Real.pi) • (volume : Measure ℝ) :=
  Measure.le_iff'.mpr fun E ↦ by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact measure_le_of_borelTransform_bound ρ hC E

/-- **`rBrtr`, absolute continuity**: `HasBTBProperty ρ` implies `ρ ≪ volume`. -/
theorem absolutelyContinuous_of_hasBTBProperty (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) : ρ ≪ volume := by
  obtain ⟨C, hC⟩ := (hasBTBProperty_iff ρ).mp hBTB
  refine Measure.AbsolutelyContinuous.mk fun E _ hE0 ↦ ?_
  have hle := measure_le_of_borelTransform_bound ρ hC E
  rw [hE0, mul_zero] at hle
  exact le_antisymm hle zero_le

/-- Radon–Nikodym representation `ρ = volume.withDensity (ρ.rnDeriv volume)` under BTB. -/
theorem withDensity_rnDeriv_eq_of_hasBTBProperty (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) : ρ = volume.withDensity (ρ.rnDeriv volume) :=
  (Measure.withDensity_rnDeriv_eq ρ volume (absolutelyContinuous_of_hasBTBProperty ρ hBTB)).symm

/-- Essential upper bound on the `ℝ≥0∞`-valued Radon–Nikodym derivative `ρ.rnDeriv volume`. -/
theorem ae_rnDeriv_le_of_borelTransform_bound (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {C : ℝ} (hC : ∀ z : ℂ, 0 < z.im → ‖borelTransform ρ z‖ ≤ C) :
    ρ.rnDeriv volume ≤ᵐ[volume] fun _ : ℝ ↦ ENNReal.ofReal (C / Real.pi) :=
  MeasureTheory.ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (Measure.measurable_rnDeriv ρ volume) fun s _ _ ↦ by
      rw [setLIntegral_const]
      exact (Measure.setLIntegral_rnDeriv_le s).trans (measure_le_of_borelTransform_bound ρ hC s)

/-- Real-valued Radon–Nikodym density `ρ̃(t) = (dρ / dλ)(t)` in `ℝ`. -/
def btbRealDensity (ρ : Measure ℝ) : ℝ → ℝ := fun t ↦ (ρ.rnDeriv volume t).toReal

theorem btbRealDensity_def (ρ : Measure ℝ) (t : ℝ) :
    btbRealDensity ρ t = (ρ.rnDeriv volume t).toReal := by rw [btbRealDensity]

/-- Complex-valued Radon–Nikodym density `ρ̃(t) = ((dρ / dλ)(t) : ℂ)` in `ℂ`. -/
def btbDensity (ρ : Measure ℝ) : ℝ → ℂ := fun t ↦ (btbRealDensity ρ t : ℂ)

theorem btbDensity_def (ρ : Measure ℝ) (t : ℝ) :
    btbDensity ρ t = ((ρ.rnDeriv volume t).toReal : ℂ) := by rw [btbDensity, btbRealDensity]

theorem btbDensity_eq_ofReal_btbRealDensity (ρ : Measure ℝ) (t : ℝ) :
    btbDensity ρ t = (btbRealDensity ρ t : ℂ) := by rw [btbDensity]

theorem btbRealDensity_nonneg (ρ : Measure ℝ) (t : ℝ) : 0 ≤ btbRealDensity ρ t := by
  rw [btbRealDensity_def]; exact ENNReal.toReal_nonneg

theorem ae_nonneg_btbRealDensity (ρ : Measure ℝ) : 0 ≤ᵐ[volume] btbRealDensity ρ :=
  .of_forall (btbRealDensity_nonneg ρ)

theorem measurable_btbRealDensity (ρ : Measure ℝ) : Measurable (btbRealDensity ρ) := by
  rw [show btbRealDensity ρ = fun t ↦ (ρ.rnDeriv volume t).toReal from
    funext (btbRealDensity_def ρ)]
  exact (Measure.measurable_rnDeriv ρ volume).ennreal_toReal

theorem measurable_btbDensity (ρ : Measure ℝ) : Measurable (btbDensity ρ) := by
  rw [show btbDensity ρ = fun t ↦ (btbRealDensity ρ t : ℂ) from
    funext (btbDensity_eq_ofReal_btbRealDensity ρ)]
  exact Complex.continuous_ofReal.measurable.comp (measurable_btbRealDensity ρ)

theorem ae_btbRealDensity_le_of_borelTransform_bound (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {C : ℝ} (hC : ∀ z : ℂ, 0 < z.im → ‖borelTransform ρ z‖ ≤ C) :
    ∀ᵐ t ∂volume, btbRealDensity ρ t ≤ C / Real.pi := by
  have hC0 : 0 ≤ C / Real.pi := div_nonneg (nonneg_of_borelTransform_bound hC) Real.pi_pos.le
  filter_upwards [ae_rnDeriv_le_of_borelTransform_bound ρ hC] with t ht
  rw [btbRealDensity_def]; exact ENNReal.toReal_le_of_le_ofReal hC0 ht

/-- **`rBrtr`, real `L∞` bound**: `btbRealDensity ρ ∈ L∞(ℝ)`. -/
theorem memLp_btbRealDensity_top_of_hasBTBProperty (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) : MemLp (btbRealDensity ρ) ∞ volume := by
  obtain ⟨C, hC⟩ := (hasBTBProperty_iff ρ).mp hBTB
  refine memLp_top_of_bound (measurable_btbRealDensity ρ).aestronglyMeasurable (C / Real.pi) ?_
  filter_upwards [ae_btbRealDensity_le_of_borelTransform_bound ρ hC] with t ht
  rwa [Real.norm_of_nonneg (btbRealDensity_nonneg ρ t)]

/-- **`rBrtr`, complex `L∞` bound**: `btbDensity ρ ∈ L∞(ℝ)`. -/
theorem memLp_btbDensity_top_of_hasBTBProperty (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) : MemLp (btbDensity ρ) ∞ volume := by
  obtain ⟨C, hC⟩ := (hasBTBProperty_iff ρ).mp hBTB
  refine memLp_top_of_bound (measurable_btbDensity ρ).aestronglyMeasurable (C / Real.pi) ?_
  filter_upwards [ae_btbRealDensity_le_of_borelTransform_bound ρ hC] with t ht
  rwa [btbDensity_eq_ofReal_btbRealDensity, Complex.norm_real,
    Real.norm_of_nonneg (btbRealDensity_nonneg ρ t)]

/-- **`rBrtr` (`arXiv:2012.01070v1`)**: `HasBTBProperty ρ` implies `ρ ≪ volume` and
`btbDensity ρ ∈ L∞(ℝ)`. -/
theorem HasBTBProperty.absolutelyContinuous_and_memLp_rnDeriv_top {ρ : Measure ℝ}
    [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) :
    ρ ≪ volume ∧ MemLp (btbDensity ρ) ∞ volume :=
  ⟨absolutelyContinuous_of_hasBTBProperty ρ hBTB, memLp_btbDensity_top_of_hasBTBProperty ρ hBTB⟩

/-- Outside `ρ.support`, `btbRealDensity ρ` vanishes Lebesgue-almost everywhere. -/
theorem ae_btbRealDensity_eq_zero_of_notMem_support (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    ∀ᵐ t ∂volume, t ∉ ρ.support → btbRealDensity ρ t = 0 := by
  have hsupp : ∀ᵐ t ∂ρ, t ∈ ρ.support := ae_iff.mpr ρ.measure_compl_support
  filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ := ρ) (ν := volume) hsupp] with t ht hnot
  have h0 : ρ.rnDeriv volume t = 0 := by by_contra hne; exact hnot (ht hne)
  rw [btbRealDensity_def, h0, ENNReal.toReal_zero]

/-- Outside `ρ.support`, `btbDensity ρ` vanishes Lebesgue-almost everywhere. -/
theorem ae_btbDensity_eq_zero_of_notMem_support (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    ∀ᵐ t ∂volume, t ∉ ρ.support → btbDensity ρ t = 0 := by
  filter_upwards [ae_btbRealDensity_eq_zero_of_notMem_support ρ] with t ht hnot
  rw [btbDensity_eq_ofReal_btbRealDensity, ht hnot, Complex.ofReal_zero]

/-- For any finite Borel measure `ρ` on `ℝ`, `btbRealDensity ρ` is Lebesgue integrable. -/
theorem integrable_btbRealDensity (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    Integrable (btbRealDensity ρ) volume := by
  have h := Measure.integrableOn_toReal_rnDeriv (μ := ρ) (ν := volume) (s := Set.univ)
    (measure_ne_top ρ Set.univ)
  rw [integrableOn_univ] at h
  exact h.congr (.of_forall fun t ↦ (btbRealDensity_def ρ t).symm)

/-- For any finite Borel measure `ρ` on `ℝ`, `btbDensity ρ` is Lebesgue integrable. -/
theorem integrable_btbDensity (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    Integrable (btbDensity ρ) volume :=
  (Complex.ofRealCLM.integrable_comp (integrable_btbRealDensity ρ)).congr
    (.of_forall fun t ↦ (btbDensity_eq_ofReal_btbRealDensity ρ t).symm)

/-- Under `HasBTBProperty ρ`, `btbRealDensity ρ ∈ L²(ℝ)`. -/
theorem memLp_btbRealDensity_two_of_hasBTBProperty (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) : MemLp (btbRealDensity ρ) 2 volume := by
  obtain ⟨C, hC⟩ := (hasBTBProperty_iff ρ).mp hBTB
  have hmeas : AEStronglyMeasurable (btbRealDensity ρ) volume :=
    (measurable_btbRealDensity ρ).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  refine ((integrable_btbRealDensity ρ).norm.const_mul (C / Real.pi)).mono'
    ((measurable_btbRealDensity ρ).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_btbRealDensity_le_of_borelTransform_bound ρ hC] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _), sq, Real.norm_of_nonneg (btbRealDensity_nonneg ρ t)]
  exact mul_le_mul_of_nonneg_right ht (btbRealDensity_nonneg ρ t)

/-- Under `HasBTBProperty ρ`, `btbDensity ρ ∈ L²(ℝ)`. -/
theorem memLp_btbDensity_two_of_hasBTBProperty (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) : MemLp (btbDensity ρ) 2 volume := by
  have hreal := memLp_btbRealDensity_two_of_hasBTBProperty ρ hBTB
  refine (memLp_two_iff_integrable_sq_norm (measurable_btbDensity ρ).aestronglyMeasurable).mpr ?_
  exact ((memLp_two_iff_integrable_sq_norm hreal.aestronglyMeasurable).mp hreal).congr
    (.of_forall fun t ↦ by dsimp only; rw [btbDensity_eq_ofReal_btbRealDensity, Complex.norm_real])

/-- Change of measure for Bochner integrals: `∫ t, f t ∂ρ = ∫ t, f t * btbDensity ρ t ∂volume`. -/
theorem integral_eq_integral_mul_btbDensity (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) (f : ℝ → ℂ) :
    ∫ t : ℝ, f t ∂ρ = ∫ t : ℝ, f t * btbDensity ρ t ∂volume := by
  rw [← MeasureTheory.integral_rnDeriv_smul (absolutelyContinuous_of_hasBTBProperty ρ hBTB)]
  exact integral_congr_ae (.of_forall fun t ↦ by
    dsimp only; rw [Complex.real_smul, btbDensity_def, mul_comm])

/-- Integrability equivalence against `ρ` and `btbDensity ρ • volume`. -/
theorem integrable_iff_integrable_mul_btbDensity (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) (f : ℝ → ℂ) :
    Integrable f ρ ↔ Integrable (fun t : ℝ ↦ f t * btbDensity ρ t) volume := by
  rw [← MeasureTheory.integrable_rnDeriv_smul_iff (absolutelyContinuous_of_hasBTBProperty ρ hBTB),
    show (fun t : ℝ ↦ (ρ.rnDeriv volume t).toReal • f t) = fun t : ℝ ↦ f t * btbDensity ρ t from
      funext fun t ↦ by rw [Complex.real_smul, btbDensity_def, mul_comm]]

/-- `L²` seminorm comparison `eLpNorm f 2 ρ ≤ √(C / π) * eLpNorm f 2 volume`. -/
theorem eLpNorm_two_le_of_borelTransform_bound (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {C : ℝ} (hC : ∀ z : ℂ, 0 < z.im → ‖borelTransform ρ z‖ ≤ C) (f : ℝ → ℂ) :
    eLpNorm f 2 ρ ≤ ENNReal.ofReal (Real.sqrt (C / Real.pi)) * eLpNorm f 2 volume := by
  have hC0 : 0 ≤ C / Real.pi := div_nonneg (nonneg_of_borelTransform_bound hC) Real.pi_pos.le
  have h1 := MeasureTheory.eLpNorm_mono_measure (p := 2) f
    (measure_le_smul_volume_of_borelTransform_bound ρ hC)
  have h2 := MeasureTheory.eLpNorm_smul_measure_le (ENNReal.ofReal (C / Real.pi)) f 2 volume
  have hpow : (ENNReal.ofReal (C / Real.pi)) ^ (1 / (2 : ℝ≥0∞)).toReal =
      ENNReal.ofReal (Real.sqrt (C / Real.pi)) := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← one_div,
      ENNReal.ofReal_rpow_of_nonneg hC0 (by positivity), Real.sqrt_eq_rpow]
  rw [smul_eq_mul, hpow] at h2
  exact h1.trans h2

/-- Under `HasBTBProperty ρ`, every `f ∈ L²(ℝ)` belongs to `L²(ℝ, ρ)`. -/
theorem memLp_two_of_memLp_two_volume (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) {f : ℝ → ℂ} (hf : MemLp f 2 volume) : MemLp f 2 ρ := by
  obtain ⟨C, hC⟩ := (hasBTBProperty_iff ρ).mp hBTB
  exact lt_of_le_of_lt (eLpNorm_two_le_of_borelTransform_bound ρ hC f)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- `L²` energy identity in terms of `btbRealDensity ρ`. -/
theorem lintegral_enorm_sq_eq_lintegral_btbRealDensity (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) {f : ℝ → ℂ} (hf : AEMeasurable f volume) :
    ∫⁻ t : ℝ, ‖f t‖ₑ ^ 2 ∂ρ =
      ∫⁻ t : ℝ, ENNReal.ofReal (btbRealDensity ρ t) * ‖f t‖ₑ ^ 2 ∂volume := by
  rw [← MeasureTheory.lintegral_rnDeriv_mul (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
    (hf.eNorm.pow_const 2)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top ρ volume] with t ht
  rw [btbRealDensity_def, ENNReal.ofReal_toReal ht.ne]

end Remark42BTB

/-! ### Rank-One Perturbation Spectrum and the CLI-to-BTB Criterion (`tHrd`) -/

section RankOneSpectrumAndTheorem410

private lemma exists_resolvent_multIdOp (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) {lam : ℂ} (hlam : lam ∉ spectrum ℂ (multIdOp ρ hcomp)) :
    ∃ R : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ,
      (multIdOp ρ hcomp - lam • (1 : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ)) * R = 1 ∧
      R * (multIdOp ρ hcomp - lam • (1 : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ)) = 1 ∧
      ⟪unitConstLp ρ, R (unitConstLp ρ)⟫_ℂ = borelTransform ρ lam := by
  have hK_closed : IsClosed (((↑) : ℝ → ℂ) '' ρ.support) :=
    (hcomp.image Complex.continuous_ofReal).isClosed
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl lam
    (by rwa [← spectrum_multIdOp ρ hcomp])
  have hdist_ae : ∀ᵐ t : ℝ ∂ρ, δ ≤ ‖(t : ℂ) - lam‖ := by
    filter_upwards [ae_iff.mpr ρ.measure_compl_support] with t ht
    have hmem : t ∈ ρ.support := by simpa only [Set.mem_compl_iff, not_not] using ht
    by_contra hlt; rw [not_le, ← dist_eq_norm] at hlt; exact hball hlt ⟨t, hmem, rfl⟩
  have hne_ae : ∀ᵐ t : ℝ ∂ρ, (t : ℂ) - lam ≠ 0 := by
    filter_upwards [hdist_ae] with t ht h0; rw [h0, norm_zero] at ht; exact not_le.mpr hδ ht
  have hmem : MemLp (fun t : ℝ ↦ ((t : ℂ) - lam)⁻¹) ∞ ρ :=
    memLp_top_of_bound
      ((Complex.continuous_ofReal.sub continuous_const).measurable.inv.aestronglyMeasurable) δ⁻¹
      (by filter_upwards [hdist_ae] with t ht; simpa only [norm_inv] using inv_anti₀ hδ ht)
  let R : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ := Lp.multiplicationOperator (hmem.toLp _)
  refine ⟨R, ?_, ?_, ?_⟩
  · ext f
    filter_upwards [Lp.coeFn_sub (multIdOp ρ hcomp (R f)) (lam • R f), Lp.coeFn_smul lam (R f),
      multIdOp_ae ρ hcomp (R f), Lp.multiplicationOperator_ae (hmem.toLp _) f, hmem.coeFn_toLp,
      hne_ae] with t hsub hsmul hARf hRf hinv hne
    have hlhs : (((multIdOp ρ hcomp - lam • (1 : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ)) * R) f : ℝ → ℂ) =
        ⇑(multIdOp ρ hcomp (R f) - lam • R f) := by congr 1
    rw [hlhs, show ((1 : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) f : ℝ → ℂ) = ⇑f from rfl, hsub, Pi.sub_apply,
      hsmul, Pi.smul_apply, smul_eq_mul, hARf, hRf, hinv]
    change (t : ℂ) * (((t : ℂ) - lam)⁻¹ * f t) - lam * (((t : ℂ) - lam)⁻¹ * f t) = f t
    rw [show (t : ℂ) * (((t : ℂ) - lam)⁻¹ * f t) - lam * (((t : ℂ) - lam)⁻¹ * f t) =
      ((t : ℂ) - lam) * ((t : ℂ) - lam)⁻¹ * f t by ring, mul_inv_cancel₀ hne, one_mul]
  · ext f
    filter_upwards [Lp.multiplicationOperator_ae (hmem.toLp _) (multIdOp ρ hcomp f - lam • f),
      Lp.coeFn_sub (multIdOp ρ hcomp f) (lam • f), Lp.coeFn_smul lam f, multIdOp_ae ρ hcomp f,
      hmem.coeFn_toLp, hne_ae] with t hR hsub hsmul hAf hinv hne
    have hlhs : ((R * (multIdOp ρ hcomp - lam • (1 : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ))) f : ℝ → ℂ) =
        ⇑(R (multIdOp ρ hcomp f - lam • f)) := by congr 1
    rw [hlhs, show ((1 : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) f : ℝ → ℂ) = ⇑f from rfl, hR, hsub, Pi.sub_apply,
      hsmul, Pi.smul_apply, smul_eq_mul, hAf, hinv]
    change ((t : ℂ) - lam)⁻¹ * ((t : ℂ) * f t - lam * f t) = f t
    rw [show ((t : ℂ) - lam)⁻¹ * ((t : ℂ) * f t - lam * f t) =
      ((t : ℂ) - lam)⁻¹ * ((t : ℂ) - lam) * f t by ring, inv_mul_cancel₀ hne, one_mul]
  · rw [L2.inner_def, borelTransform_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_unitConstLp ρ, Lp.multiplicationOperator_ae (hmem.toLp _) (unitConstLp ρ),
      hmem.coeFn_toLp] with t hg hRg hinv
    rw [hRg, hinv, hg, smul_eq_mul, mul_one, RCLike.inner_apply, map_one, mul_one]

private lemma exists_eigenvector_of_one_add_mul_borelTransform_eq_zero
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    {γ lam : ℂ} (hlam : lam ∉ spectrum ℂ (multIdOp ρ hcomp))
    (hroot : 1 + γ * borelTransform ρ lam = 0) :
    ∃ f : Lp ℂ 2 ρ, f ≠ 0 ∧ (multIdOp ρ hcomp + γ • rankOneUnitPerturb ρ) f = lam • f := by
  set A := multIdOp ρ hcomp; set B := rankOneUnitPerturb ρ; set g := unitConstLp ρ
  obtain ⟨R, hAR, _, hRg⟩ := exists_resolvent_multIdOp ρ hcomp hlam
  refine ⟨R g, ?_, ?_⟩
  · intro h0
    have hB0 : borelTransform ρ lam = 0 := by rw [← hRg, h0, inner_zero_right]
    rw [hB0, mul_zero, add_zero] at hroot; exact one_ne_zero hroot
  · have hARg : A (R g) - lam • R g = g := by
      have := congrArg (fun S : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ ↦ S g) hAR
      simpa only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self] using this
    refine sub_eq_zero.mp ?_
    rw [add_apply, smul_apply, rankOneUnitPerturb_apply, hRg, smul_smul]
    calc A (R g) + (γ * borelTransform ρ lam) • g - lam • R g
        = (A (R g) - lam • R g) + (γ * borelTransform ρ lam) • g := by abel
      _ = (1 + γ * borelTransform ρ lam) • g := by rw [hARg, add_smul, one_smul]
      _ = 0 := by rw [hroot, zero_smul]

private lemma mem_spectrum_of_exists_eigenvector {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {T : H →L[ℂ] H} {lam : ℂ}
    (heig : ∃ f : H, f ≠ 0 ∧ T f = lam • f) : lam ∈ spectrum ℂ T := by
  rcases heig with ⟨f, hf_ne, hfeig⟩
  intro hunit
  obtain ⟨S, hSL⟩ := hunit.exists_left_inv
  have hker : (algebraMap ℂ (H →L[ℂ] H) lam - T) f = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self, hfeig, sub_self]
  have hSf : S ((algebraMap ℂ (H →L[ℂ] H) lam - T) f) = f := by
    change (S * (algebraMap ℂ (H →L[ℂ] H) lam - T)) f = f; rw [hSL, one_apply_eq_self]
  rw [hker, map_zero] at hSf; exact hf_ne hSf.symm

/-- **Rank-one perturbation spectral criterion** (Arazy–Zelenko, cited in `tHrd`):
for `lam ∉ spectrum ℂ (multIdOp ρ hcomp)`,
`lam ∈ spectrum ℂ (multIdOp ρ hcomp + γ • rankOneUnitPerturb ρ)` iff
`1 + γ * borelTransform ρ lam = 0`. -/
theorem mem_spectrum_rankOneUnitPerturb_iff (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (γ lam : ℂ) (hlam : lam ∉ spectrum ℂ (multIdOp ρ hcomp)) :
    lam ∈ spectrum ℂ (multIdOp ρ hcomp + γ • rankOneUnitPerturb ρ) ↔
      1 + γ * borelTransform ρ lam = 0 := by
  set A := multIdOp ρ hcomp; set B := rankOneUnitPerturb ρ; set g := unitConstLp ρ
  refine ⟨fun hmem ↦ ?_, fun hroot ↦ mem_spectrum_of_exists_eigenvector
    (exists_eigenvector_of_one_add_mul_borelTransform_eq_zero ρ hcomp hlam hroot)⟩
  obtain ⟨R, hAR, hRA, hRg⟩ := exists_resolvent_multIdOp ρ hcomp hlam
  set T : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ := A + γ • B - lam • 1
  have hT_neg : algebraMap ℂ (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) lam - (A + γ • B) = -T := by
    rw [Algebra.algebraMap_eq_smul_one]
    change lam • (1 : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) - (A + γ • B) = -(A + γ • B - lam • 1); abel
  have hAR_app : ∀ f : Lp ℂ 2 ρ, (A - lam • 1) (R f) = f := fun f ↦ by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using
      congrArg (fun S : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ ↦ S f) hAR
  have hRA_app : ∀ f : Lp ℂ 2 ρ, R ((A - lam • 1) f) = f := fun f ↦ by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using
      congrArg (fun S : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ ↦ S f) hRA
  have hT_app : ∀ f : Lp ℂ 2 ρ, T f = (A - lam • 1) f + (γ * ⟪g, f⟫_ℂ) • g := fun f ↦ by
    change (A + γ • B - lam • 1) f = _
    rw [sub_apply, add_apply, smul_apply, smul_apply, one_apply_eq_self, sub_apply,
      smul_apply, one_apply_eq_self, rankOneUnitPerturb_apply, mul_smul]; abel
  by_contra hd
  set d : ℂ := 1 + γ * borelTransform ρ lam
  set u : Lp ℂ 2 ρ := R g; set v : Lp ℂ 2 ρ := (ContinuousLinearMap.adjoint R) g
  set Q : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ := R - (γ * d⁻¹) • rankOne ℂ u v
  have hTQ : T * Q = 1 := by
    ext1 f; rw [mul_apply_eq_comp, one_apply_eq_self]
    have hQf : Q f = R f - (γ * d⁻¹ * ⟪g, R f⟫_ℂ) • u := by
      change (R - (γ * d⁻¹) • rankOne ℂ u v) f = _
      rw [sub_apply, smul_apply, rankOne_apply, ContinuousLinearMap.adjoint_inner_left, smul_smul]
    rw [hT_app, hQf, map_sub, map_smul, hAR_app, hAR_app, inner_sub_right, inner_smul_right, hRg]
    have hcoeff : -(γ * d⁻¹ * ⟪g, R f⟫_ℂ) +
        γ * (⟪g, R f⟫_ℂ - γ * d⁻¹ * ⟪g, R f⟫_ℂ * borelTransform ρ lam) = 0 := by
      have : -(γ * d⁻¹ * ⟪g, R f⟫_ℂ) +
          γ * (⟪g, R f⟫_ℂ - γ * d⁻¹ * ⟪g, R f⟫_ℂ * borelTransform ρ lam) =
          γ * ⟪g, R f⟫_ℂ * (1 - d⁻¹ * d) := by
        change _ = γ * ⟪g, R f⟫_ℂ * (1 - d⁻¹ * (1 + γ * borelTransform ρ lam)); ring
      rw [this, inv_mul_cancel₀ hd, sub_self, mul_zero]
    calc f - (γ * d⁻¹ * ⟪g, R f⟫_ℂ) • g +
          (γ * (⟪g, R f⟫_ℂ - γ * d⁻¹ * ⟪g, R f⟫_ℂ * borelTransform ρ lam)) • g
        = f + (-(γ * d⁻¹ * ⟪g, R f⟫_ℂ) +
            γ * (⟪g, R f⟫_ℂ - γ * d⁻¹ * ⟪g, R f⟫_ℂ * borelTransform ρ lam)) • g := by
          rw [add_smul, neg_smul, sub_eq_add_neg, add_assoc]
      _ = f := by rw [hcoeff, zero_smul, add_zero]
  have hQT : Q * T = 1 := by
    ext1 f; rw [mul_apply_eq_comp, one_apply_eq_self]
    have hRTf : R (T f) = f + (γ * ⟪g, f⟫_ℂ) • u := by rw [hT_app, map_add, map_smul, hRA_app]
    have hvTf : ⟪v, T f⟫_ℂ = ⟪g, f⟫_ℂ * d := by
      rw [ContinuousLinearMap.adjoint_inner_left, hRTf, inner_add_right, inner_smul_right, hRg]
      ring
    change (R - (γ * d⁻¹) • rankOne ℂ u v) (T f) = f
    rw [sub_apply, smul_apply, rankOne_apply, hRTf, hvTf, smul_smul]
    have hcoeff : γ * ⟪g, f⟫_ℂ - γ * d⁻¹ * (⟪g, f⟫_ℂ * d) = 0 := by
      rw [show γ * d⁻¹ * (⟪g, f⟫_ℂ * d) = γ * ⟪g, f⟫_ℂ * (d⁻¹ * d) by ring,
        inv_mul_cancel₀ hd, mul_one, sub_self]
    calc f + (γ * ⟪g, f⟫_ℂ) • u - (γ * d⁻¹ * (⟪g, f⟫_ℂ * d)) • u
        = f + (γ * ⟪g, f⟫_ℂ - γ * d⁻¹ * (⟪g, f⟫_ℂ * d)) • u := by rw [sub_smul, add_sub_assoc]
      _ = f := by rw [hcoeff, zero_smul, add_zero]
  have hnegTQ : (-T) * (-Q) = 1 := by
    ext1 f; rw [mul_apply_eq_comp, neg_apply, neg_apply, map_neg, neg_neg]
    exact congrArg (fun L : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ ↦ L f) hTQ
  have hnegQT : (-Q) * (-T) = 1 := by
    ext1 f; rw [mul_apply_eq_comp, neg_apply, neg_apply, map_neg, neg_neg]
    exact congrArg (fun L : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ ↦ L f) hQT
  exact (spectrum.mem_iff.mp hmem) ⟨⟨-T, -Q, hnegTQ, hnegQT⟩, hT_neg.symm⟩

/-- **Rank-one perturbation eigenvalue criterion** (equation `roots` in `tHrd`):
for `lam ∉ spectrum ℂ (multIdOp ρ hcomp)`, `lam` is an eigenvalue of
`multIdOp ρ hcomp + γ • rankOneUnitPerturb ρ` iff `1 + γ * borelTransform ρ lam = 0`. -/
theorem exists_eigenvector_rankOneUnitPerturb_iff (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (γ lam : ℂ) (hlam : lam ∉ spectrum ℂ (multIdOp ρ hcomp)) :
    (∃ f : Lp ℂ 2 ρ, f ≠ 0 ∧ (multIdOp ρ hcomp + γ • rankOneUnitPerturb ρ) f = lam • f) ↔
      1 + γ * borelTransform ρ lam = 0 :=
  ⟨fun heig ↦ (mem_spectrum_rankOneUnitPerturb_iff ρ hcomp γ lam hlam).mp
      (mem_spectrum_of_exists_eigenvector heig),
    exists_eigenvector_of_one_add_mul_borelTransform_eq_zero ρ hcomp hlam⟩

/-- **CLI implies BTB (`tHrd` in `arXiv:2012.01070v1`)**: If the pair
`(multIdOp ρ hcomp, rankOneUnitPerturb ρ)` has the Complex Local Isospectrality (CLI) property,
then the spectral measure `ρ` has the Borel Transform Boundedness (BTB) property. -/
theorem hasBTBProperty_of_hasCLIProperty (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support)
    (hCLI : HasCLIProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ)) :
    HasBTBProperty ρ := by
  obtain ⟨δ, hδ, hspec⟩ := (hasCLIProperty_iff _ _).mp hCLI
  by_contra hBTB
  rw [hasBTBProperty_iff] at hBTB
  push Not at hBTB
  obtain ⟨lam, hlam_im, hlam_norm⟩ := hBTB δ⁻¹
  have hB_ne : borelTransform ρ lam ≠ 0 := norm_pos_iff.mp (lt_trans (inv_pos.mpr hδ) hlam_norm)
  have hlam_not : lam ∉ spectrum ℂ (multIdOp ρ hcomp) := by
    rw [spectrum_multIdOp ρ hcomp]
    rintro ⟨r, -, rfl⟩
    simp only [Complex.ofReal_im, lt_self_iff_false] at hlam_im
  let γ : ℂ := -(borelTransform ρ lam)⁻¹
  have hγ_ball : γ ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_inv]
    calc ‖borelTransform ρ lam‖⁻¹ < (δ⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr hδ) hlam_norm
      _ = δ := inv_inv δ
  have hroot : 1 + γ * borelTransform ρ lam = 0 := by
    change 1 + -(borelTransform ρ lam)⁻¹ * borelTransform ρ lam = 0
    rw [neg_mul, inv_mul_cancel₀ hB_ne, add_neg_cancel]
  have hlam_mem : lam ∈ spectrum ℂ (multIdOp ρ hcomp + γ • rankOneUnitPerturb ρ) :=
    (mem_spectrum_rankOneUnitPerturb_iff ρ hcomp γ lam hlam_not).mpr hroot
  rw [hspec γ hγ_ball] at hlam_mem
  exact hlam_not hlam_mem

end RankOneSpectrumAndTheorem410

end Papers.arxiv_2012_01070
