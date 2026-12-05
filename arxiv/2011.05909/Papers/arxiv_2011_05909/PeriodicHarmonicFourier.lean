module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangchi Chen, "Directed harmonic currents
   near non-hyperbolic linearized singularities", arXiv:2011.05909v1,
   https://arxiv.org/abs/2011.05909, DOI: https://doi.org/10.1017/etds.2022.46. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05909.HarmonicPrimitives

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# Periodic Harmonic Fourier–Laplace Expansions on Half-Planes and Strips

This module proves the Fourier–Laplace series expansions, horizontal period-integral identities,
and zero-mode nonnegativity theorems for `2πb`-periodic harmonic functions on neighborhoods of the
closed upper half-plane and of horizontal strips `{z : ℂ | z.im ∈ [0, C]}`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_05909.periodic_harmonic_upperHalfPlane_explicit`,
  `Papers.arxiv_2011_05909.periodic_harmonic_upperHalfPlane`: Fourier–Laplace expansion,
  horizontal period-integral formula, and zero-mode nonnegativity for `2πb`-periodic harmonic
  functions on a neighborhood of `{z : ℂ | 0 ≤ z.im}`.
* `Papers.arxiv_2011_05909.periodic_harmonic_strip_explicit`,
  `Papers.arxiv_2011_05909.periodic_harmonic_strip`: Fourier–Laplace expansion, horizontal
  period-integral formula, and boundary zero-mode nonnegativity for `2πb`-periodic harmonic
  functions on a neighborhood of `{z : ℂ | z.im ∈ [0, C]}` (`C > 0`).
* `Papers.arxiv_2011_05909.integral_Ioo_periodic_eq`: bridge identifying the set integral over
  `Set.Ioo 0 (2πb)` with the interval integral `∫ u in 0..(2πb)` along horizontal lines.

## Source correspondence

* `lelong.tex`, Section 4 (`Lemma 4.1 \label{lem:periodic}`,
  lines 468–498): `periodic_harmonic_upperHalfPlane_explicit`,
  `periodic_harmonic_upperHalfPlane`.
* `lelong.tex`, Section 6 (`Lemma 6.1`, lines 946–960):
  `periodic_harmonic_strip_explicit`, `periodic_harmonic_strip`.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set
open scoped Real Topology ENNReal Interval

namespace Papers.arxiv_2011_05909

private theorem fourier_laurent_core {b : ℕ} (hb : 1 ≤ b) {δ : ℝ} (hδ : 0 < δ)
    {Vim : Set ℝ} (hVim_open : IsOpen Vim) {r : ℝ} (hr_nonneg : 0 ≤ r) (hr_lt_one : r < 1)
    (hq_maps : ∀ z : ℂ, z.im ∈ Vim →
      Function.Periodic.qParam (2 * Real.pi * (b : ℝ)) z ∈
        eball (0 : ℂ) (ENNReal.ofReal (Real.exp (δ / (b : ℝ)))) \ closedBall (0 : ℂ) r)
    (hinv_maps : ∀ q ∈
      eball (0 : ℂ) (ENNReal.ofReal (Real.exp (δ / (b : ℝ)))) \ closedBall (0 : ℂ) r,
      (Function.Periodic.invQParam (2 * Real.pi * (b : ℝ)) q).im ∈ Vim)
    {U : Set ℂ} {F : ℂ → ℝ} (hF : HarmonicOnNhd F U)
    (Itarget : Set ℝ) (h0_target : (0 : ℝ) ∈ Itarget) (hItarget_sub : Itarget ⊆ Vim)
    (hTarget_U : {z : ℂ | z.im ∈ Itarget} ⊆ U)
    (hTarget_conn : ∀ v ∈ Itarget, [[(0 : ℝ), v]] ⊆ Itarget)
    (hF_per0 : F ((2 * Real.pi * (b : ℝ) : ℝ) : ℂ) = F 0)
    {g_per : ℂ → ℂ}
    (hg_per_period : Function.Periodic g_per (2 * Real.pi * (b : ℝ) : ℝ))
    (hg_per_holo : DifferentiableOn ℂ g_per {z : ℂ | z.im ∈ Vim})
    (hg_per_eq : ∀ z : ℂ, z.im ∈ Itarget → g_per z = complexWirtingerGrad F z) :
    ∃ (a₀ b₀_raw : ℝ) (a b_coeff : {k : ℤ // k ≠ 0} → ℝ),
      (∀ u : ℝ, ∀ v ∈ Itarget,
        HasSum (periodicFourierTerm b a b_coeff u v)
          (F ((u : ℂ) + (v : ℂ) * Complex.I) - (a₀ + b₀_raw * v))) ∧
      (∀ v ∈ Itarget,
        ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)), F ((u : ℂ) + (v : ℂ) * Complex.I) =
          2 * Real.pi * (b : ℝ) * (a₀ + b₀_raw * v)) := by
  let P : ℝ := 2 * Real.pi * (b : ℝ)
  have hb_pos : (0 : ℝ) < b := by positivity
  have hb_ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hP_pos : 0 < P := by positivity
  have hP_ne : P ≠ 0 := hP_pos.ne'
  let R₀ : ℝ := Real.exp (δ / (b : ℝ))
  have hR₀_pos : 0 < R₀ := Real.exp_pos _
  have h1_lt_R₀ : (1 : ℝ) < R₀ := Real.one_lt_exp_iff.mpr (div_pos hδ hb_pos)
  let G : ℂ → ℂ := Function.Periodic.cuspFunction P g_per
  have hV_open : IsOpen {z : ℂ | z.im ∈ Vim} := hVim_open.preimage Complex.continuous_im
  have hG_diff : DifferentiableOn ℂ G (eball 0 (ENNReal.ofReal R₀) \ closedBall 0 r) := by
    intro q hq
    have hq_ne : q ≠ 0 := fun h0 ↦ hq.2 (by simp [h0, hr_nonneg])
    have hz_im : (Function.Periodic.invQParam P q).im ∈ Vim := hinv_maps q hq
    have hd_z : DifferentiableAt ℂ g_per (Function.Periodic.invQParam P q) :=
      (hg_per_holo _ hz_im).differentiableAt (hV_open.mem_nhds hz_im)
    have hd_cusp := Function.Periodic.differentiableAt_cuspFunction hP_ne hg_per_period hd_z
    rw [Function.Periodic.qParam_right_inv hP_ne hq_ne] at hd_cusp
    exact hd_cusp.differentiableWithinAt
  have h1_lt_eR₀ : ENNReal.ofReal 1 < ENNReal.ofReal R₀ :=
    (ENNReal.ofReal_lt_ofReal_iff hR₀_pos).mpr h1_lt_R₀
  let c_coeff : ℤ → ℂ := TauCeti.circleLaurentCoeff G 0 1
  have hL : TauCeti.HasLaurentSeriesOnAnnulus G c_coeff 0 r (ENNReal.ofReal R₀) :=
    hG_diff.hasLaurentSeriesOnAnnulus hr_nonneg hr_lt_one h1_lt_eR₀
  have hq_norm : ∀ z : ℂ, ‖Function.Periodic.qParam P z‖ = Real.exp (-z.im / (b : ℝ)) := by
    intro z; rw [Function.Periodic.norm_qParam]; congr 1; simp only [P]
    field_simp [Real.pi_ne_zero, hb_pos.ne']
  have h_hasSum_g : ∀ z : ℂ, z.im ∈ Vim →
      HasSum (fun n : ℤ ↦ Function.Periodic.qParam P z ^ n * c_coeff n) (g_per z) := by
    intro z hz
    have hs := hL.hasSum (hq_maps z hz)
    have hcusp : G (Function.Periodic.qParam P z) = g_per z :=
      Function.Periodic.eq_cuspFunction hP_ne hg_per_period z
    change HasSum (fun n ↦ (Function.Periodic.qParam P z - 0) ^ n • c_coeff n)
      (G (Function.Periodic.qParam P z)) at hs
    rw [hcusp] at hs
    exact hs.congr_fun fun n ↦ by simp [smul_eq_mul]
  have h_bound : ∀ v ∈ Itarget, ∃ B : ℤ → ℝ, Summable B ∧
      ∀ n : ℤ, ∀ z : ℂ, z.im ∈ [[(0 : ℝ), v]] →
        ‖Function.Periodic.qParam P z ^ n * c_coeff n‖ ≤ B n := by
    intro v hv
    let v_lo : ℝ := min 0 v
    let v_hi : ℝ := max 0 v
    have hv_lo_mem : v_lo ∈ Vim := by
      rcases min_choice 0 v with h0 | h1
      · simpa [v_lo, h0] using hItarget_sub h0_target
      · simpa [v_lo, h1] using hItarget_sub hv
    have hv_hi_mem : v_hi ∈ Vim := by
      rcases max_choice 0 v with h0 | h1
      · simpa [v_hi, h0] using hItarget_sub h0_target
      · simpa [v_hi, h1] using hItarget_sub hv
    let r' : ℝ := Real.exp (-v_hi / (b : ℝ))
    let R' : ℝ := Real.exp (-v_lo / (b : ℝ))
    have hrr' : r < r' := by
      have hm := (hq_maps ((v_hi : ℂ) * Complex.I) (by simpa using hv_hi_mem)).2
      rw [mem_closedBall, dist_zero_right, not_le, hq_norm] at hm; simpa [r'] using hm
    have hr'R' : r' ≤ R' :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [min_le_max (a := 0) (b := v)])
        hb_pos.le)
    have hR'R₀ : ENNReal.ofReal R' < ENNReal.ofReal R₀ := by
      have hm := (hq_maps ((v_lo : ℂ) * Complex.I) (by simpa using hv_lo_mem)).1
      rwa [mem_eball, edist_dist, dist_zero_right, hq_norm,
        (by simp : ((v_lo : ℂ) * Complex.I).im = v_lo)] at hm
    obtain ⟨B, hB_sum, hB⟩ := hL.exists_summable_norm_bound_on_closedAnnulus hrr' hr'R' hR'R₀
    refine ⟨B, hB_sum, fun n z hz_im ↦ ?_⟩
    have hz_uIcc : z.im ∈ Icc v_lo v_hi := by simpa [uIcc, v_lo, v_hi] using hz_im
    have hq_mem : Function.Periodic.qParam P z ∈ closedBall (0 : ℂ) R' \ ball (0 : ℂ) r' := by
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall, dist_zero_right, hq_norm]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hz_uIcc.1]) hb_pos.le)
      · rw [mem_ball, dist_zero_right, not_lt, hq_norm]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hz_uIcc.2]) hb_pos.le)
    simpa [smul_eq_mul] using hB n _ hq_mem
  obtain ⟨B₀, hB₀_sum, hB₀⟩ := h_bound 0 h0_target
  have hc0_re : (c_coeff 0).re = 0 := by
    have hsum_P : HasSum
        (fun n : ℤ ↦ ∫ x in (0 : ℝ)..P, Function.Periodic.qParam P (x : ℂ) ^ n * c_coeff n)
        (∫ x in (0 : ℝ)..P, g_per (x : ℂ)) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun n _ ↦ B₀ n) (fun n ↦ Continuous.aestronglyMeasurable (by
          have hne : ∀ x : ℝ, Function.Periodic.qParam P (x : ℂ) ≠ 0 :=
            fun x ↦ Function.Periodic.qParam_ne_zero (x : ℂ)
          exact ((Function.Periodic.continuous_qParam (h := P)).comp Complex.continuous_ofReal
            |>.zpow₀ n fun x ↦ Or.inl (hne x)).mul continuous_const))
        (fun n ↦ Filter.Eventually.of_forall fun x _ ↦ hB₀ n (x : ℂ) (by simp))
        (Filter.Eventually.of_forall fun _ _ ↦ hB₀_sum)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun x _ ↦
          h_hasSum_g (x : ℂ) (by simpa using hItarget_sub h0_target))
    have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    have hq_exp : ∀ (n : ℤ) (x : ℝ), Function.Periodic.qParam P (x : ℂ) ^ n =
        Complex.exp (Complex.I * (n : ℂ) * (x : ℂ) / (b : ℝ)) := by
      intro n x; rw [Function.Periodic.qParam, ← Complex.exp_int_mul]; congr 1
      simp only [P]; push_cast; field_simp [hb_ne, hpi_ne]
    have hsingle : HasSum
        (fun n : ℤ ↦ ∫ x in (0 : ℝ)..P, Function.Periodic.qParam P (x : ℂ) ^ n * c_coeff n)
        ((P : ℂ) * c_coeff 0) := by
      refine (hasSum_ite_eq (0 : ℤ) ((P : ℂ) * c_coeff 0)).congr_fun fun n ↦ ?_
      rw [intervalIntegral.integral_mul_const]
      split_ifs with hn
      · subst hn; simp
      · simp_rw [hq_exp n]; rw [integral_exp_int_mul_period hb hn, zero_mul]
    have hint_eq : ∫ x in (0 : ℝ)..P, g_per (x : ℂ) = (P : ℂ) * c_coeff 0 :=
      hsum_P.unique hsingle
    have hre_wedge : (∫ x in (0 : ℝ)..P, g_per (x : ℂ)).re = F (P : ℂ) - F 0 := by
      have hcongr : ∫ x in (0 : ℝ)..P, g_per (x : ℂ) =
          Complex.wedgeIntegral 0 (P : ℂ) (complexWirtingerGrad F) := by
        simp only [Complex.wedgeIntegral, zero_re, zero_im, ofReal_re, ofReal_im,
          intervalIntegral.integral_same, smul_zero, add_zero, ofReal_zero, zero_mul]
        exact intervalIntegral.integral_congr fun x _ ↦
          hg_per_eq (x : ℂ) (by simpa using h0_target)
      rw [hcongr]
      exact wedgeIntegral_complexWirtingerGrad_re hF
        (fun x _ ↦ hTarget_U (by simpa using h0_target))
        (fun y hy ↦ hTarget_U (by
          have hy0 : y = 0 := by simpa using hy
          simpa [hy0] using h0_target))
    have hPc0 : P * (c_coeff 0).re = 0 := by
      have := congrArg Complex.re hint_eq
      rw [hre_wedge, hF_per0, sub_self] at this
      simpa using this.symm
    exact (mul_eq_zero.mp hPc0).resolve_left hP_ne
  let d : {k : ℤ // k ≠ 0} → ℂ := fun m ↦
    ((b : ℂ) / (Complex.I * ((-m.1 : ℤ) : ℂ))) * c_coeff (-m.1)
  have hd_summable : Summable (fun m : {k : ℤ // k ≠ 0} ↦ ‖d m‖) := by
    have hsum1 := hL.summable_norm_mul_zpow hr_lt_one h1_lt_eR₀
    have hsum_neg : Summable (fun m : {k : ℤ // k ≠ 0} ↦ (b : ℝ) * ‖c_coeff (-m.1)‖) := by
      have hinj : Function.Injective (fun m : {k : ℤ // k ≠ 0} ↦ -m.1) :=
        fun m₁ m₂ h ↦ Subtype.ext (neg_inj.mp h)
      exact ((hsum1.comp_injective hinj).congr fun m ↦ by simp).mul_left (b : ℝ)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum_neg
    have hm1 : (1 : ℝ) ≤ ‖((-m.1 : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs (neg_ne_zero.mpr m.2)
    simp only [d, norm_mul, norm_div, Complex.norm_natCast, norm_I, one_mul]
    exact mul_le_mul_of_nonneg_right (div_le_self (Nat.cast_nonneg b) hm1) (norm_nonneg _)
  have hd_re_sum : Summable (fun m : {k : ℤ // k ≠ 0} ↦ (d m).re) :=
    Summable.of_norm_bounded (g := fun m ↦ ‖d m‖) hd_summable
      fun m ↦ Complex.abs_re_le_norm (d m)
  let a₀ : ℝ := F 0 - ∑' m : {k : ℤ // k ≠ 0}, (d m).re
  let b₀_raw : ℝ := -(c_coeff 0).im
  let a : {k : ℤ // k ≠ 0} → ℝ := fun m ↦ (d m).re
  let b_coeff : {k : ℤ // k ≠ 0} → ℝ := fun m ↦ (d m).im
  have hmain : ∀ u : ℝ, ∀ v ∈ Itarget,
      HasSum (periodicFourierTerm b a b_coeff u v)
        (F ((u : ℂ) + (v : ℂ) * Complex.I) - (a₀ + b₀_raw * v)) := by
    intro u v hv
    obtain ⟨Bv, hBv_sum, hBv⟩ := h_bound v hv
    have hsum_h : HasSum
        (fun n : ℤ ↦ ∫ x in (0 : ℝ)..u, Function.Periodic.qParam P (x : ℂ) ^ n * c_coeff n)
        (∫ x in (0 : ℝ)..u, g_per (x : ℂ)) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun n _ ↦ B₀ n) (fun n ↦ Continuous.aestronglyMeasurable (by
          have hne : ∀ x : ℝ, Function.Periodic.qParam P (x : ℂ) ≠ 0 :=
            fun x ↦ Function.Periodic.qParam_ne_zero (x : ℂ)
          exact ((Function.Periodic.continuous_qParam (h := P)).comp Complex.continuous_ofReal
            |>.zpow₀ n fun x ↦ Or.inl (hne x)).mul continuous_const))
        (fun n ↦ Filter.Eventually.of_forall fun x _ ↦ hB₀ n (x : ℂ) (by simp))
        (Filter.Eventually.of_forall fun _ _ ↦ hB₀_sum)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun x _ ↦
          h_hasSum_g (x : ℂ) (by simpa using hItarget_sub h0_target))
    have hsum_v : HasSum
        (fun n : ℤ ↦ ∫ y in (0 : ℝ)..v,
          Function.Periodic.qParam P ((u : ℂ) + (y : ℂ) * Complex.I) ^ n * c_coeff n)
        (∫ y in (0 : ℝ)..v, g_per ((u : ℂ) + (y : ℂ) * Complex.I)) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun n _ ↦ Bv n) (fun n ↦ Continuous.aestronglyMeasurable (by
          have hne : ∀ y : ℝ, Function.Periodic.qParam P ((u : ℂ) + (y : ℂ) * Complex.I) ≠ 0 :=
            fun y ↦ Function.Periodic.qParam_ne_zero _
          have hcont_line : Continuous (fun y : ℝ ↦ (u : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
          exact ((Function.Periodic.continuous_qParam (h := P)).comp hcont_line
            |>.zpow₀ n fun y ↦ Or.inl (hne y)).mul continuous_const))
        (fun n ↦ Filter.Eventually.of_forall fun y hy ↦
          hBv n _ (by simpa using uIoc_subset_uIcc hy))
        (Filter.Eventually.of_forall fun _ _ ↦ hBv_sum)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun y hy ↦ h_hasSum_g _ (by
          simpa using hItarget_sub (hTarget_conn v hv (uIoc_subset_uIcc hy))))
    have hsum_wedge : HasSum
        (fun n : ℤ ↦ (Complex.wedgeIntegral 0 ((u : ℂ) + (v : ℂ) * Complex.I)
          (fun z ↦ Function.Periodic.qParam P z ^ n) * c_coeff n).re)
        (F ((u : ℂ) + (v : ℂ) * Complex.I) - F 0) := by
      have hcomb := Complex.reCLM.hasSum (hsum_h.add (hsum_v.const_smul Complex.I))
      have hrhs : (Complex.wedgeIntegral 0 ((u : ℂ) + (v : ℂ) * Complex.I) g_per).re =
          F ((u : ℂ) + (v : ℂ) * Complex.I) - F 0 := by
        have hcongr : Complex.wedgeIntegral 0 ((u : ℂ) + (v : ℂ) * Complex.I) g_per =
            Complex.wedgeIntegral 0 ((u : ℂ) + (v : ℂ) * Complex.I)
              (complexWirtingerGrad F) := by
          simp only [Complex.wedgeIntegral, zero_re, zero_im, ofReal_zero, zero_mul, add_zero,
            add_re, mul_re, I_re, ofReal_im, I_im, mul_one, add_im, mul_im, ofReal_re, zero_add]
          congr 1
          · exact intervalIntegral.integral_congr fun x _ ↦
              hg_per_eq (x : ℂ) (by simpa using h0_target)
          · congr 1
            exact intervalIntegral.integral_congr fun y hy ↦
              hg_per_eq _ (by simpa using hTarget_conn v hv hy)
        rw [hcongr]
        exact wedgeIntegral_complexWirtingerGrad_re hF
          (fun x _ ↦ hTarget_U (by simpa using h0_target))
          (fun y hy ↦ hTarget_U (by
            have hy' : y ∈ [[(0 : ℝ), v]] := by simpa using hy
            simpa using hTarget_conn v hv hy'))
      have hrhs_val : Complex.reCLM
          ((∫ x in (0 : ℝ)..u, g_per (x : ℂ)) +
            Complex.I • ∫ y in (0 : ℝ)..v, g_per ((u : ℂ) + (y : ℂ) * Complex.I)) =
          F ((u : ℂ) + (v : ℂ) * Complex.I) - F 0 := by
        rw [← hrhs, Complex.reCLM_apply]
        congr 1
        simp only [Complex.wedgeIntegral, zero_re, zero_im, ofReal_zero, zero_mul, mul_zero,
          add_zero, add_re, mul_re, I_re, ofReal_im, I_im, mul_one, add_im, mul_im, ofReal_re,
          zero_add, sub_zero]
      rw [hrhs_val] at hcomb
      refine hcomb.congr_fun fun n ↦ ?_
      change ((Complex.wedgeIntegral 0 ((u : ℂ) + (v : ℂ) * Complex.I)
          (fun z ↦ Function.Periodic.qParam P z ^ n) * c_coeff n).re) =
        ((∫ x in (0 : ℝ)..u, Function.Periodic.qParam P (x : ℂ) ^ n * c_coeff n) +
          Complex.I • ∫ y in (0 : ℝ)..v,
            Function.Periodic.qParam P ((u : ℂ) + (y : ℂ) * Complex.I) ^ n * c_coeff n).re
      congr 1
      simp only [Complex.wedgeIntegral, zero_re, zero_im, ofReal_zero, zero_mul, mul_zero,
        add_zero, add_re, mul_re, I_re, ofReal_im, I_im, mul_one, add_im, mul_im, ofReal_re,
        zero_add, intervalIntegral.integral_mul_const, smul_eq_mul, sub_zero]
      ring
    have hsub0 := hasSum_subtype_ne_zero hsum_wedge
    have hterm0 : (Complex.wedgeIntegral 0 ((u : ℂ) + (v : ℂ) * Complex.I)
        (fun z ↦ Function.Periodic.qParam P z ^ (0 : ℤ)) * c_coeff 0).re = b₀_raw * v := by
      rw [wedgeIntegral_qParam_zpow hb 0 u v]; simp [b₀_raw, hc0_re, mul_re]; ring
    rw [hterm0] at hsub0
    let negEquiv : {k : ℤ // k ≠ 0} ≃ {k : ℤ // k ≠ 0} :=
      { toFun := fun m ↦ ⟨-m.1, neg_ne_zero.mpr m.2⟩
        invFun := fun m ↦ ⟨-m.1, neg_ne_zero.mpr m.2⟩
        left_inv := fun m ↦ Subtype.ext (neg_neg m.1)
        right_inv := fun m ↦ Subtype.ext (neg_neg m.1) }
    have hadded := (negEquiv.hasSum_iff.mpr hsub0).add hd_re_sum.hasSum
    have hrhs_eq : F ((u : ℂ) + (v : ℂ) * Complex.I) - F 0 - b₀_raw * v +
        ∑' m : {k : ℤ // k ≠ 0}, (d m).re =
        F ((u : ℂ) + (v : ℂ) * Complex.I) - (a₀ + b₀_raw * v) := by simp only [a₀]; ring
    rw [hrhs_eq] at hadded
    refine hadded.congr_fun fun m ↦ ?_
    symm
    change ((Complex.wedgeIntegral 0 ((u : ℂ) + (v : ℂ) * Complex.I)
        (fun z ↦ Function.Periodic.qParam P z ^ (-m.1)) * c_coeff (-m.1)).re) + (d m).re =
      periodicFourierTerm b a b_coeff u v m
    rw [wedgeIntegral_qParam_zpow hb (-m.1) u v, ite_eq_right (neg_ne_zero.mpr m.2)]
    have hdm : ((b : ℂ) / (Complex.I * ((-m.1 : ℤ) : ℂ))) *
        (Complex.exp (Complex.I * ((-m.1 : ℤ) : ℂ) *
          ((u : ℂ) + (v : ℂ) * Complex.I) / (b : ℂ)) - 1) * c_coeff (-m.1) =
        d m * Complex.exp ((((m.1 : ℝ) * v / (b : ℝ) : ℝ) : ℂ) -
          (((m.1 : ℝ) * u / (b : ℝ) : ℝ) : ℂ) * Complex.I) - d m := by
      have hexp_arg : Complex.I * ((-m.1 : ℤ) : ℂ) *
          ((u : ℂ) + (v : ℂ) * Complex.I) / (b : ℂ) =
          (((m.1 : ℝ) * v / (b : ℝ) : ℝ) : ℂ) -
            (((m.1 : ℝ) * u / (b : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        calc
          Complex.I * -(m.1 : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I) / (b : ℂ)
            = -(Complex.I * Complex.I) * ((m.1 : ℂ) * (v : ℂ) / (b : ℂ)) -
                ((m.1 : ℂ) * (u : ℂ) / (b : ℂ)) * Complex.I := by ring
          _ = (m.1 : ℂ) * (v : ℂ) / (b : ℂ) -
                ((m.1 : ℂ) * (u : ℂ) / (b : ℂ)) * Complex.I := by rw [Complex.I_mul_I]; ring
      rw [hexp_arg]; simp only [d]; ring
    rw [hdm, sub_re, sub_add_cancel, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp]
    have hexp_neg : Complex.exp (-((((m.1 : ℝ) * u / (b : ℝ) : ℝ) : ℂ) * Complex.I)) =
        (Real.cos ((m.1 : ℝ) * u / (b : ℝ)) : ℂ) -
          (Real.sin ((m.1 : ℝ) * u / (b : ℝ)) : ℂ) * Complex.I := by
      have : -((((m.1 : ℝ) * u / (b : ℝ) : ℝ) : ℂ) * Complex.I) =
          (((-((m.1 : ℝ) * u / (b : ℝ)) : ℝ)) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
    rw [hexp_neg]
    simp only [periodicFourierTerm_apply, a, b_coeff, mul_re, mul_im, sub_re, sub_im, ofReal_re,
      ofReal_im, I_re, I_im]; ring
  refine ⟨a₀, b₀_raw, a, b_coeff, hmain, fun v hv ↦ ?_⟩
  let ρ_v : ℝ := Real.exp (-v / (b : ℝ))
  have hr_ρv : r < ρ_v := by
    have hm := (hq_maps ((v : ℂ) * Complex.I) (by simpa using hItarget_sub hv)).2
    rw [mem_closedBall, dist_zero_right, not_le, hq_norm] at hm; simpa [ρ_v] using hm
  have hρv_R₀ : ENNReal.ofReal ρ_v < ENNReal.ofReal R₀ := by
    have hm := (hq_maps ((v : ℂ) * Complex.I) (by simpa using hItarget_sub hv)).1
    rwa [mem_eball, edist_dist, dist_zero_right, hq_norm,
      (by simp : ((v : ℂ) * Complex.I).im = v)] at hm
  have hsum_ρv : Summable (fun m : {k : ℤ // k ≠ 0} ↦
      (2 * (b : ℝ)) * (‖c_coeff (-m.1)‖ * ρ_v ^ (-m.1))) := by
    have hinj : Function.Injective (fun m : {k : ℤ // k ≠ 0} ↦ -m.1) :=
      fun m₁ m₂ h ↦ Subtype.ext (neg_inj.mp h)
    exact ((hL.summable_norm_mul_zpow hr_ρv hρv_R₀).comp_injective hinj).mul_left (2 * (b : ℝ))
  have hsum_int : HasSum
      (fun m : {k : ℤ // k ≠ 0} ↦ ∫ u in (0 : ℝ)..P, periodicFourierTerm b a b_coeff u v m)
      (∫ u in (0 : ℝ)..P,
        (F ((u : ℂ) + (v : ℂ) * Complex.I) - (a₀ + b₀_raw * v))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ ↦ (2 * (b : ℝ)) * (‖c_coeff (-m.1)‖ * ρ_v ^ (-m.1)))
      (fun m ↦ Continuous.aestronglyMeasurable (by simp only [periodicFourierTerm_apply]; fun_prop))
      (fun m ↦ Filter.Eventually.of_forall fun u _ ↦ ?_)
      (Filter.Eventually.of_forall fun _ _ ↦ hsum_ρv)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun u _ ↦ hmain u v hv)
    have hdm_le : ‖d m‖ ≤ (b : ℝ) * ‖c_coeff (-m.1)‖ := by
      have hm1 : (1 : ℝ) ≤ ‖((-m.1 : ℤ) : ℂ)‖ := by
        rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs (neg_ne_zero.mpr m.2)
      simp only [d, norm_mul, norm_div, Complex.norm_natCast, norm_I, one_mul]
      exact mul_le_mul_of_nonneg_right (div_le_self (Nat.cast_nonneg b) hm1) (norm_nonneg _)
    have hexp_eq : Real.exp ((m.1 : ℝ) * v / (b : ℝ)) = ρ_v ^ (-m.1) := by
      apply Complex.ofReal_injective
      push_cast
      simp only [ρ_v, Complex.ofReal_exp, ← Complex.exp_int_mul]
      congr 1; push_cast; ring
    have ha_le : |a m| ≤ (b : ℝ) * ‖c_coeff (-m.1)‖ :=
      (Complex.abs_re_le_norm (d m)).trans hdm_le
    have hb_le : |b_coeff m| ≤ (b : ℝ) * ‖c_coeff (-m.1)‖ :=
      (Complex.abs_im_le_norm (d m)).trans hdm_le
    have hcos : |Real.cos ((m.1 : ℝ) * u / (b : ℝ))| ≤ 1 := Real.abs_cos_le_one _
    have hsin : |Real.sin ((m.1 : ℝ) * u / (b : ℝ))| ≤ 1 := Real.abs_sin_le_one _
    have hexp_pos : 0 ≤ Real.exp ((m.1 : ℝ) * v / (b : ℝ)) := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, periodicFourierTerm_apply]
    calc
      |a m * Real.exp ((m.1 : ℝ) * v / (b : ℝ)) * Real.cos ((m.1 : ℝ) * u / (b : ℝ)) +
          b_coeff m * Real.exp ((m.1 : ℝ) * v / (b : ℝ)) *
            Real.sin ((m.1 : ℝ) * u / (b : ℝ))|
        ≤ |a m * Real.exp ((m.1 : ℝ) * v / (b : ℝ)) * Real.cos ((m.1 : ℝ) * u / (b : ℝ))| +
            |b_coeff m * Real.exp ((m.1 : ℝ) * v / (b : ℝ)) *
              Real.sin ((m.1 : ℝ) * u / (b : ℝ))| :=
          abs_add_le _ _
      _ = (|a m| * |Real.cos ((m.1 : ℝ) * u / (b : ℝ))| +
            |b_coeff m| * |Real.sin ((m.1 : ℝ) * u / (b : ℝ))|) *
            Real.exp ((m.1 : ℝ) * v / (b : ℝ)) := by
            simp only [abs_mul, abs_of_nonneg hexp_pos]; ring
      _ ≤ ((b : ℝ) * ‖c_coeff (-m.1)‖ * 1 + (b : ℝ) * ‖c_coeff (-m.1)‖ * 1) *
            Real.exp ((m.1 : ℝ) * v / (b : ℝ)) := by gcongr
      _ = (2 * (b : ℝ)) * (‖c_coeff (-m.1)‖ * ρ_v ^ (-m.1)) := by rw [hexp_eq]; ring
  have hterm_zero : ∀ m : {k : ℤ // k ≠ 0},
      ∫ u in (0 : ℝ)..P, periodicFourierTerm b a b_coeff u v m = 0 := by
    intro m; simp only [periodicFourierTerm_apply]
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_int_mul_period hb m.2, integral_sin_int_mul_period hb m.2, mul_zero,
      mul_zero, add_zero]
  simp_rw [hterm_zero] at hsum_int
  have hint_diff_zero : ∫ u in (0 : ℝ)..P,
      (F ((u : ℂ) + (v : ℂ) * Complex.I) - (a₀ + b₀_raw * v)) = 0 :=
    hsum_int.unique hasSum_zero
  have hint_F : IntervalIntegrable (fun u : ℝ ↦ F ((u : ℂ) + (v : ℂ) * Complex.I)) volume 0 P := by
    have hF_cont : ContinuousOn F U := fun z hz ↦
      ((hF z hz).1.continuousAt).continuousWithinAt
    exact (hF_cont.comp (by fun_prop) fun u _ ↦ hTarget_U (by simpa using hv)).intervalIntegrable
  rw [intervalIntegral.integral_sub hint_F intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, sub_eq_zero] at hint_diff_zero
  exact hint_diff_zero

private theorem exists_delta_strip_subset {P C : ℝ} (hP : 0 < P) (hC : 0 ≤ C)
    {U : Set ℂ} (hU : IsOpen U) (hK : Icc 0 P ×ℂ Icc 0 C ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ δ < P / 3 ∧ Ioo (-δ) (P + δ) ×ℂ Ioo (-δ) (C + δ) ⊆ U := by
  have hcomp : IsCompact (Icc 0 P ×ℂ Icc 0 C) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨ε, hε, hthick⟩ := hcomp.exists_thickening_subset_open hU hK
  let δ : ℝ := min (ε / 3) (P / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨δ, hδ, lt_of_le_of_lt (min_le_right _ _) (by linarith), fun z hz ↦ hthick ?_⟩
  rw [mem_thickening_iff]
  let u' : ℝ := max 0 (min z.re P)
  let v' : ℝ := max 0 (min z.im C)
  refine ⟨(u' : ℂ) + (v' : ℂ) * Complex.I, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · simp only [mem_preimage, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
      exact ⟨le_max_left _ _, max_le hP.le (min_le_right _ _)⟩
    · simp only [mem_preimage, add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im,
        mul_one, add_zero, zero_add]
      exact ⟨le_max_left _ _, max_le hC (min_le_right _ _)⟩
  · have hz1 : -δ < z.re ∧ z.re < P + δ := hz.1
    have hz2 : -δ < z.im ∧ z.im < C + δ := hz.2
    have hu_abs : |z.re - u'| < δ := by
      simp only [u']; grind
    have hv_abs : |z.im - v'| < δ := by
      simp only [v']; grind
    have hdist : dist z ((u' : ℂ) + (v' : ℂ) * Complex.I) ≤ |z.re - u'| + |z.im - v'| := by
      rw [dist_eq_norm]
      have hdecomp : z - ((u' : ℂ) + (v' : ℂ) * Complex.I) =
          ((z.re - u' : ℝ) : ℂ) + ((z.im - v' : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hdecomp]
      calc
        ‖((z.re - u' : ℝ) : ℂ) + ((z.im - v' : ℝ) : ℂ) * Complex.I‖
          ≤ ‖((z.re - u' : ℝ) : ℂ)‖ + ‖((z.im - v' : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |z.re - u'| + |z.im - v'| := by
              rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real]
              simp only [Real.norm_eq_abs]
    have hδ_le : δ ≤ ε / 3 := min_le_left _ _
    linarith

private theorem periodic_extension_on_strip {b : ℕ} (hb : 1 ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (hδP : δ < (2 * Real.pi * (b : ℝ)) / 3)
    {Vim Iopen Itarget : Set ℝ} (hVim_open : IsOpen Vim) (hVim_conv : Convex ℝ Vim)
    (hIopen_open : IsOpen Iopen) (hIopen_sub : Iopen ⊆ Itarget) (hItarget_sub : Itarget ⊆ Vim)
    (h0_target : (0 : ℝ) ∈ Itarget) {v₀ : ℝ} (hv₀ : v₀ ∈ Iopen)
    (hdense : ∀ v ∈ Itarget, ∃ seq : ℕ → ℝ, (∀ n, seq n ∈ Iopen) ∧ Tendsto seq atTop (𝓝 v))
    {U : Set ℂ} (hU : IsOpen U) (hS_U : Ioo (-δ) (2 * Real.pi * (b : ℝ) + δ) ×ℂ Vim ⊆ U)
    (hTarget_U : {z : ℂ | z.im ∈ Itarget} ⊆ U)
    {F : ℂ → ℝ} (hF : HarmonicOnNhd F U)
    (hper : ∀ u : ℝ, ∀ v ∈ Iopen,
      F (((u + 2 * Real.pi * (b : ℝ) : ℝ) : ℂ) + (v : ℂ) * Complex.I) =
        F ((u : ℂ) + (v : ℂ) * Complex.I)) :
    F ((2 * Real.pi * (b : ℝ) : ℝ) : ℂ) = F 0 ∧
      ∃ g_per : ℂ → ℂ,
        Function.Periodic g_per (2 * Real.pi * (b : ℝ) : ℝ) ∧
        DifferentiableOn ℂ g_per {z : ℂ | z.im ∈ Vim} ∧
        ∀ z : ℂ, z.im ∈ Itarget → g_per z = complexWirtingerGrad F z := by
  let P : ℝ := 2 * Real.pi * (b : ℝ)
  have hP_pos : 0 < P := by positivity
  let g : ℂ → ℂ := complexWirtingerGrad F
  have hg_diff_U : DifferentiableOn ℂ g U := differentiableOn_complexWirtingerGrad hF
  have hg_per_open : ∀ z : ℂ, z.im ∈ Iopen → g (z + (P : ℂ)) = g z := by
    intro z hz
    have hopen_set : IsOpen {w : ℂ | w.im ∈ Iopen} := hIopen_open.preimage Complex.continuous_im
    have hev : (fun w ↦ F (w + (P : ℂ))) =ᶠ[𝓝 z] F := by
      filter_upwards [hopen_set.mem_nhds hz] with w hw
      have h1 : w + (P : ℂ) =
          ((w.re + 2 * Real.pi * (b : ℝ) : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [P]
      have h2 : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (re_add_im w).symm
      rw [h1]
      exact (hper w.re w.im hw).trans (congrArg F h2.symm)
    have hfd1 : fderiv ℝ (fun w ↦ F (w + (P : ℂ))) z = fderiv ℝ F z := hev.fderiv_eq
    have hfd2 : fderiv ℝ (fun w ↦ F (w + (P : ℂ))) z = fderiv ℝ F (z + (P : ℂ)) := by
      have hd : DifferentiableAt ℝ F (z + (P : ℂ)) :=
        (hF _ (hTarget_U (by simpa using hIopen_sub hz))).1.differentiableAt two_ne_zero
      exact (hd.hasFDerivAt.comp z ((hasFDerivAt_id z).add_const (P : ℂ))).fderiv
    simp only [g, complexWirtingerGrad_def, ← hfd2, hfd1]
  have hW_open : IsOpen (Ioo (-δ) δ ×ℂ Vim) := isOpen_Ioo.reProdIm hVim_open
  have hW_conn : IsPreconnected (Ioo (-δ) δ ×ℂ Vim) :=
    (convex_reProdIm (convex_Ioo (-δ) δ) hVim_conv).isPreconnected
  have hg_perW : ∀ z ∈ Ioo (-δ) δ ×ℂ Vim, g (z + (P : ℂ)) = g z := by
    have ha1 : AnalyticOnNhd ℂ (fun z ↦ g (z + (P : ℂ))) (Ioo (-δ) δ ×ℂ Vim) := by
      refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hW_open
      have hzS : z + (P : ℂ) ∈ Ioo (-δ) (P + δ) ×ℂ Vim := by
        refine ⟨⟨?_, ?_⟩, by simpa using hz.2⟩
        · simp only [add_re, ofReal_re]; linarith [hz.1.1]
        · simp only [add_re, ofReal_re]; linarith [hz.1.2]
      exact ((hg_diff_U.mono hS_U _ hzS).differentiableAt
        ((isOpen_Ioo.reProdIm hVim_open).mem_nhds hzS)).comp z
        (differentiableAt_id.add_const _) |>.differentiableWithinAt
    have hW_sub_S : Ioo (-δ) δ ×ℂ Vim ⊆ Ioo (-δ) (P + δ) ×ℂ Vim :=
      fun z hz ↦ ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩
    have ha2 : AnalyticOnNhd ℂ g (Ioo (-δ) δ ×ℂ Vim) :=
      (hg_diff_U.mono (hW_sub_S.trans hS_U)).analyticOnNhd hW_open
    let z₀ : ℂ := (v₀ : ℂ) * Complex.I
    have hz0 : z₀ ∈ Ioo (-δ) δ ×ℂ Vim :=
      ⟨⟨by simp [z₀]; linarith, by simp [z₀]; linarith⟩,
        by simpa [z₀] using hItarget_sub (hIopen_sub hv₀)⟩
    have hev0 : (fun z ↦ g (z + (P : ℂ))) =ᶠ[𝓝 z₀] g := by
      filter_upwards [(hIopen_open.preimage Complex.continuous_im).mem_nhds
        (by simpa [z₀] using hv₀)] with z hz
      exact hg_per_open z hz
    exact ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hW_conn hz0 hev0
  obtain ⟨hg_per_period, hg_per_holo⟩ :=
    periodic_glued_holomorphic hP_pos hδ hδP hVim_open (hg_diff_U.mono hS_U) hg_perW
  let g_per : ℂ → ℂ := fun z ↦ g (z - (⌊z.re / P⌋ : ℂ) * (P : ℂ))
  have hg_per_eq_open : ∀ z : ℂ, z.im ∈ Iopen → g_per z = g z := by
    classical
    let g_aux : ℂ → ℂ := fun w ↦ if w.im ∈ Iopen then g w else 0
    have hper_aux : Function.Periodic g_aux (P : ℂ) := by
      intro w
      have him : (w + (P : ℂ)).im = w.im := by simp
      simp only [g_aux, him]
      split_ifs with hw
      · exact hg_per_open w hw
      · rfl
    intro z hz
    have hint := hper_aux.int_mul (-⌊z.re / P⌋) z
    have him' : (z - (⌊z.re / P⌋ : ℂ) * (P : ℂ)).im = z.im := by simp
    simp only [g_aux, Int.cast_neg, neg_mul, ← sub_eq_add_neg, him', hz, ↓reduceIte] at hint
    exact hint
  have hg_per_eq : ∀ z : ℂ, z.im ∈ Itarget → g_per z = g z := by
    intro z hz
    obtain ⟨seq, hseq_mem, hseq_tend⟩ := hdense z.im hz
    let zseq : ℕ → ℂ := fun n ↦ (z.re : ℂ) + (seq n : ℂ) * Complex.I
    have hztend : Tendsto zseq atTop (𝓝 z) := by
      simpa [zseq, re_add_im] using (tendsto_const_nhds (x := (z.re : ℂ))).add
        ((Complex.continuous_ofReal.tendsto _ |>.comp hseq_tend).mul_const Complex.I)
    have hc1 : ContinuousAt g_per z :=
      (hg_per_holo z (hItarget_sub hz)).differentiableAt
        ((hVim_open.preimage Complex.continuous_im).mem_nhds (hItarget_sub hz)) |>.continuousAt
    have hc2 : ContinuousAt g z :=
      (hg_diff_U z (hTarget_U hz)).differentiableAt (hU.mem_nhds (hTarget_U hz)) |>.continuousAt
    refine tendsto_nhds_unique (hc1.tendsto.comp hztend)
      ((hc2.tendsto.comp hztend).congr fun n ↦ ?_)
    exact (hg_per_eq_open (zseq n) (by simpa [zseq] using hseq_mem n)).symm
  refine ⟨?_, g_per, hg_per_period, hg_per_holo, hg_per_eq⟩
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := hdense 0 h0_target
  have hF_cont : ContinuousOn F U := fun z hz ↦ ((hF z hz).1.continuousAt).continuousWithinAt
  have hP_mem : (P : ℂ) ∈ U := hTarget_U (by simpa using h0_target)
  have h0_mem : (0 : ℂ) ∈ U := hTarget_U (by simpa using h0_target)
  have ht1 : Tendsto (fun n : ℕ ↦ F ((P : ℂ) + (seq n : ℂ) * Complex.I))
      atTop (𝓝 (F (P : ℂ))) := by
    refine (hF_cont.continuousAt (hU.mem_nhds hP_mem)).tendsto.comp ?_
    simpa using (tendsto_const_nhds (x := (P : ℂ))).add
      ((Complex.continuous_ofReal.tendsto 0 |>.comp hseq_tend).mul_const Complex.I)
  have ht2 : Tendsto (fun n : ℕ ↦ F ((seq n : ℂ) * Complex.I)) atTop (𝓝 (F 0)) := by
    refine (hF_cont.continuousAt (hU.mem_nhds h0_mem)).tendsto.comp ?_
    simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp hseq_tend).mul_const Complex.I
  refine tendsto_nhds_unique ht1 (ht2.congr fun n ↦ ?_)
  have h1 : (P : ℂ) + (seq n : ℂ) * Complex.I =
      ((0 + 2 * Real.pi * (b : ℝ) : ℝ) : ℂ) + (seq n : ℂ) * Complex.I := by simp [P]
  have h2 : (seq n : ℂ) * Complex.I = ((0 : ℝ) : ℂ) + (seq n : ℂ) * Complex.I := by simp
  exact (congrArg F h2).trans ((hper 0 (seq n) (hseq_mem n)).symm.trans (congrArg F h1.symm))

/-- Explicit zero-mode Fourier–Laplace expansion of a `2πb`-periodic harmonic function on an open
neighborhood of the closed upper half-plane `{z : ℂ | 0 ≤ z.im}`, expressing the constant and
linear coefficients via `periodicZeroModeA0` and `periodicZeroModeB0`. -/
theorem periodic_harmonic_upperHalfPlane_explicit {b : ℕ} (hb : 1 ≤ b) {U : Set ℂ}
    (hU : IsOpen U) (hUH : {z : ℂ | 0 ≤ z.im} ⊆ U) {F : ℂ → ℝ} (hF : HarmonicOnNhd F U)
    (hper : ∀ u v : ℝ, 0 < v →
      F (((u + 2 * Real.pi * (b : ℝ) : ℝ) : ℂ) + (v : ℂ) * Complex.I) =
        F ((u : ℂ) + (v : ℂ) * Complex.I)) :
    (∀ v : ℝ, 0 ≤ v →
      ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)), F ((u : ℂ) + (v : ℂ) * Complex.I) =
        2 * Real.pi * (b : ℝ) * (periodicZeroModeA0 b F + periodicZeroModeB0 b F * v)) ∧
      (∃ a b_coeff : {k : ℤ // k ≠ 0} → ℝ, ∀ u v : ℝ, 0 ≤ v →
        HasSum (periodicFourierTerm b a b_coeff u v)
          (F ((u : ℂ) + (v : ℂ) * Complex.I) -
            (periodicZeroModeA0 b F + periodicZeroModeB0 b F * v))) ∧
      ((∀ z : ℂ, 0 < z.im → 0 ≤ F z) →
        0 ≤ periodicZeroModeA0 b F ∧ 0 ≤ periodicZeroModeB0 b F) := by
  let P : ℝ := 2 * Real.pi * (b : ℝ)
  have hb_pos : (0 : ℝ) < b := by positivity
  have hP_pos : 0 < P := by positivity
  have hP_ne : P ≠ 0 := hP_pos.ne'
  obtain ⟨δ, hδ, hδP, hbox_U⟩ := exists_delta_strip_subset hP_pos le_rfl hU
    (fun z hz ↦ hUH (by simpa using hz.2.1))
  have hS_U : Ioo (-δ) (P + δ) ×ℂ Ioi (-δ) ⊆ U := fun z hz ↦ by
    rcases le_or_gt 0 z.im with hge | hlt
    · exact hUH hge
    · exact hbox_U ⟨hz.1, ⟨hz.2, by linarith [hδ]⟩⟩
  have hdense : ∀ v ∈ Ici (0 : ℝ),
      ∃ seq : ℕ → ℝ, (∀ n, seq n ∈ Ioi (0 : ℝ)) ∧ Tendsto seq atTop (𝓝 v) := by
    intro v hv
    refine ⟨fun n ↦ v + 1 / ((n : ℝ) + 1), fun n ↦ ?_, ?_⟩
    · have hv0 : 0 ≤ v := hv
      have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact lt_of_le_of_lt hv0 (by linarith)
    · simpa using (tendsto_const_nhds (x := v)).add tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨hF_per0, g_per, hg_per_period, hg_per_holo, hg_per_eq⟩ :=
    periodic_extension_on_strip hb hδ hδP isOpen_Ioi (convex_Ioi (-δ)) isOpen_Ioi
      Ioi_subset_Ici_self (fun v (hv : 0 ≤ v) ↦ lt_of_lt_of_le (by linarith) hv)
      (le_rfl : (0 : ℝ) ∈ Ici 0) (one_pos : (1 : ℝ) ∈ Ioi 0) hdense hU hS_U hUH hF
      (fun u v hv ↦ hper u v hv)
  have hq_maps : ∀ z : ℂ, z.im ∈ Ioi (-δ) →
      Function.Periodic.qParam P z ∈
        eball (0 : ℂ) (ENNReal.ofReal (Real.exp (δ / (b : ℝ)))) \ closedBall (0 : ℂ) 0 := by
    intro z hz
    have hz' : -δ < z.im := hz
    have hdiv : -2 * Real.pi * z.im / P = -z.im / (b : ℝ) := by
      simp only [P]; field_simp [Real.pi_ne_zero, hb_pos.ne']
    refine ⟨?_, by simp [Function.Periodic.qParam_ne_zero]⟩
    rw [mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _),
      Function.Periodic.norm_qParam, hdiv]
    exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hb_pos)
  have hinv_maps : ∀ q ∈
      eball (0 : ℂ) (ENNReal.ofReal (Real.exp (δ / (b : ℝ)))) \ closedBall (0 : ℂ) 0,
      (Function.Periodic.invQParam P q).im ∈ Ioi (-δ) := by
    intro q hq
    have hq_ne : q ≠ 0 := by simpa using hq.2
    have hq_lt : ‖q‖ < Real.exp (δ / (b : ℝ)) := by
      have hm := hq.1
      rwa [mem_eball, edist_dist, dist_zero_right,
        ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)] at hm
    have hlog : Real.log ‖q‖ < δ / (b : ℝ) :=
      (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hq_ne)).mpr hq_lt
    rw [mem_Ioi, Function.Periodic.im_invQParam]
    have hp : -P / (2 * Real.pi) = -(b : ℝ) := by simp only [P]; field_simp [Real.pi_ne_zero]
    rw [hp]
    have hmul := mul_lt_mul_of_pos_left hlog hb_pos
    rw [mul_div_cancel₀ _ hb_pos.ne'] at hmul
    linarith
  obtain ⟨a₀, b₀_raw, a, b_coeff, hsum, hint⟩ :=
    fourier_laurent_core hb hδ isOpen_Ioi le_rfl zero_lt_one hq_maps hinv_maps hF
      (Ici 0) le_rfl (fun v (hv : 0 ≤ v) ↦ lt_of_lt_of_le (by linarith) hv) hUH
      (fun v (hv : 0 ≤ v) x hx ↦ by rw [uIcc_of_le hv] at hx; exact hx.1)
      hF_per0 hg_per_period hg_per_holo hg_per_eq
  have ha0_eq : a₀ = periodicZeroModeA0 b F := by
    have h0 := hint 0 le_rfl
    simp only [ofReal_zero, zero_mul, add_zero, mul_zero] at h0
    rw [periodicZeroModeA0_def, h0, inv_mul_cancel_left₀ hP_ne]
  have hb0_eq : b₀_raw = periodicZeroModeB0 b F := by
    have h0 := hint 0 le_rfl
    have h1 := hint 1 zero_le_one
    simp only [ofReal_zero, zero_mul, add_zero, mul_zero, ofReal_one, one_mul, mul_one] at h0 h1
    have hF_cont : ContinuousOn F U := fun z hz ↦ ((hF z hz).1.continuousAt).continuousWithinAt
    have hint0 : IntervalIntegrable (fun u : ℝ ↦ F (u : ℂ)) volume 0 P :=
      (hF_cont.comp Complex.continuous_ofReal.continuousOn
        fun u _ ↦ hUH (by simp)).intervalIntegrable
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ F ((u : ℂ) + Complex.I)) volume 0 P :=
      (hF_cont.comp (by fun_prop) fun u _ ↦ hUH (by simp)).intervalIntegrable
    rw [periodicZeroModeB0_def, intervalIntegral.integral_sub hint1 hint0, h1, h0]
    field_simp [hP_ne]; ring
  subst ha0_eq hb0_eq
  refine ⟨hint, ⟨a, b_coeff, fun u v hv ↦ hsum u v hv⟩, fun hnonneg ↦ ?_⟩
  have hF0_nonneg : ∀ u : ℝ, 0 ≤ F (u : ℂ) := by
    intro u
    obtain ⟨seq, hseq_mem, hseq_tend⟩ := hdense 0 le_rfl
    have hF_cont : ContinuousAt F (u : ℂ) := (hF _ (hUH (by simp))).1.continuousAt
    have hseq_z : Tendsto (fun n : ℕ ↦ (u : ℂ) + (seq n : ℂ) * Complex.I) atTop (𝓝 (u : ℂ)) := by
      simpa using (tendsto_const_nhds (x := (u : ℂ))).add
        ((Complex.continuous_ofReal.tendsto 0 |>.comp hseq_tend).mul_const Complex.I)
    exact ge_of_tendsto (hF_cont.tendsto.comp hseq_z)
      (Filter.Eventually.of_forall fun n ↦ hnonneg _ (by simpa using hseq_mem n))
  have ha0_nonneg : 0 ≤ periodicZeroModeA0 b F := by
    rw [periodicZeroModeA0_def]
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hP_pos.le fun u _ ↦ hF0_nonneg u)
  have hb0_nonneg : 0 ≤ periodicZeroModeB0 b F := by
    by_contra hlt
    push Not at hlt
    let v_bad : ℝ := (periodicZeroModeA0 b F + 1) / (-periodicZeroModeB0 b F)
    have hv_pos : 0 < v_bad := div_pos (by linarith) (by linarith)
    have hv_int := hint v_bad hv_pos.le
    have hint_ge : 0 ≤ ∫ u in (0 : ℝ)..P, F ((u : ℂ) + (v_bad : ℂ) * Complex.I) :=
      intervalIntegral.integral_nonneg hP_pos.le fun u _ ↦
        hnonneg _ (by simpa using hv_pos)
    rw [hv_int] at hint_ge
    have hlin_ge : 0 ≤ periodicZeroModeA0 b F + periodicZeroModeB0 b F * v_bad :=
      nonneg_of_mul_nonneg_right hint_ge hP_pos
    have hlin_eq : periodicZeroModeA0 b F + periodicZeroModeB0 b F * v_bad = -1 := by
      simp only [v_bad]; have hne : periodicZeroModeB0 b F ≠ 0 := hlt.ne
      field_simp [hne]; ring
    linarith
  exact ⟨ha0_nonneg, hb0_nonneg⟩

/-- Fourier–Laplace characterization of a `2πb`-periodic harmonic function on an open neighborhood
of the closed upper half-plane, together with nonnegativity of the zero-mode coefficients `a₀` and
`b₀` when `F` is nonnegative on `{z : ℂ | 0 < z.im}`. -/
theorem periodic_harmonic_upperHalfPlane {b : ℕ} (hb : 1 ≤ b) {U : Set ℂ}
    (hU : IsOpen U) (hUH : {z : ℂ | 0 ≤ z.im} ⊆ U) {F : ℂ → ℝ} (hF : HarmonicOnNhd F U)
    (hper : ∀ u v : ℝ, 0 < v →
      F (((u + 2 * Real.pi * (b : ℝ) : ℝ) : ℂ) + (v : ℂ) * Complex.I) =
        F ((u : ℂ) + (v : ℂ) * Complex.I)) :
    ∃ (a₀ b₀ : ℝ) (a b_coeff : {k : ℤ // k ≠ 0} → ℝ),
      (∀ u v : ℝ, 0 ≤ v →
        HasSum (periodicFourierTerm b a b_coeff u v)
          (F ((u : ℂ) + (v : ℂ) * Complex.I) - (a₀ + b₀ * v))) ∧
      (∀ v : ℝ, 0 ≤ v →
        ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)), F ((u : ℂ) + (v : ℂ) * Complex.I) =
          2 * Real.pi * (b : ℝ) * (a₀ + b₀ * v)) ∧
      ((∀ z : ℂ, 0 < z.im → 0 ≤ F z) → 0 ≤ a₀ ∧ 0 ≤ b₀) := by
  obtain ⟨hint, ⟨a, b_coeff, hsum⟩, hnonneg⟩ :=
    periodic_harmonic_upperHalfPlane_explicit hb hU hUH hF hper
  exact ⟨periodicZeroModeA0 b F, periodicZeroModeB0 b F, a, b_coeff, hsum, hint, hnonneg⟩

/-- Explicit zero-mode Fourier–Laplace expansion of a `2πb`-periodic harmonic function on an open
neighborhood of the horizontal strip `{z : ℂ | z.im ∈ [0, C]}` (`C > 0`), expressing the boundary
affine combination `a₀ (1 - C⁻¹ v) + b₀ v` via `periodicZeroModeA0` and `stripZeroModeB0`. -/
theorem periodic_harmonic_strip_explicit {b : ℕ} (hb : 1 ≤ b) {C : ℝ} (hC : 0 < C)
    {U : Set ℂ} (hU : IsOpen U) (hUS : {z : ℂ | z.im ∈ Icc 0 C} ⊆ U)
    {F : ℂ → ℝ} (hF : HarmonicOnNhd F U)
    (hper : ∀ u v : ℝ, v ∈ Ioo 0 C →
      F (((u + 2 * Real.pi * (b : ℝ) : ℝ) : ℂ) + (v : ℂ) * Complex.I) =
        F ((u : ℂ) + (v : ℂ) * Complex.I)) :
    (∀ v ∈ Icc 0 C,
      ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)), F ((u : ℂ) + (v : ℂ) * Complex.I) =
        2 * Real.pi * (b : ℝ) *
          (periodicZeroModeA0 b F * (1 - C⁻¹ * v) + stripZeroModeB0 b C F * v)) ∧
      (∃ a b_coeff : {k : ℤ // k ≠ 0} → ℝ, ∀ u : ℝ, ∀ v ∈ Icc 0 C,
        HasSum (periodicFourierTerm b a b_coeff u v)
          (F ((u : ℂ) + (v : ℂ) * Complex.I) -
            (periodicZeroModeA0 b F * (1 - C⁻¹ * v) + stripZeroModeB0 b C F * v))) ∧
      ((∀ z : ℂ, z.im ∈ Ioo 0 C → 0 ≤ F z) →
        0 ≤ periodicZeroModeA0 b F ∧ 0 ≤ stripZeroModeB0 b C F) := by
  let P : ℝ := 2 * Real.pi * (b : ℝ)
  have hb_pos : (0 : ℝ) < b := by positivity
  have hP_pos : 0 < P := by positivity
  have hP_ne : P ≠ 0 := hP_pos.ne'
  obtain ⟨δ, hδ, hδP, hS_U⟩ := exists_delta_strip_subset hP_pos hC.le hU
    (fun z hz ↦ hUS hz.2)
  have hdense : ∀ v ∈ Icc 0 C,
      ∃ seq : ℕ → ℝ, (∀ n, seq n ∈ Ioo 0 C) ∧ Tendsto seq atTop (𝓝 v) := by
    intro v hv
    let t : ℕ → ℝ := fun n ↦ (1 / ((n : ℝ) + 1)) * (1 / 2)
    have ht0 : Tendsto t atTop (𝓝 0) := by
      simpa [t] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (1 / 2 : ℝ)
    refine ⟨fun n ↦ (1 - t n) * v + t n * (C / 2), fun n ↦ ?_, ?_⟩
    · have htn_pos : 0 < t n := by dsimp [t]; positivity
      have htn_le : t n ≤ 1 / 2 := by
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        dsimp [t]; linarith
      exact ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
    · have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub ht0).mul_const v).add
        (ht0.mul_const (C / 2))
      simpa using h1
  obtain ⟨hF_per0, g_per, hg_per_period, hg_per_holo, hg_per_eq⟩ :=
    periodic_extension_on_strip hb hδ hδP isOpen_Ioo (convex_Ioo (-δ) (C + δ)) isOpen_Ioo
      Ioo_subset_Icc_self (fun v hv ↦ ⟨by linarith [hv.1], by linarith [hv.2]⟩)
      ⟨le_rfl, hC.le⟩ (⟨by linarith, by linarith⟩ : C / 2 ∈ Ioo 0 C) hdense hU hS_U hUS hF
      (fun u v hv ↦ hper u v hv)
  let r : ℝ := Real.exp (-(C + δ) / (b : ℝ))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hb_pos)
  have hq_maps : ∀ z : ℂ, z.im ∈ Ioo (-δ) (C + δ) →
      Function.Periodic.qParam P z ∈
        eball (0 : ℂ) (ENNReal.ofReal (Real.exp (δ / (b : ℝ)))) \ closedBall (0 : ℂ) r := by
    intro z hz
    have hdiv : -2 * Real.pi * z.im / P = -z.im / (b : ℝ) := by
      simp only [P]; field_simp [Real.pi_ne_zero, hb_pos.ne']
    refine ⟨?_, ?_⟩
    · rw [mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _),
        Function.Periodic.norm_qParam, hdiv]
      exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith [hz.1]) hb_pos)
    · rw [mem_closedBall, dist_zero_right, not_le, Function.Periodic.norm_qParam, hdiv]
      exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith [hz.2]) hb_pos)
  have hinv_maps : ∀ q ∈
      eball (0 : ℂ) (ENNReal.ofReal (Real.exp (δ / (b : ℝ)))) \ closedBall (0 : ℂ) r,
      (Function.Periodic.invQParam P q).im ∈ Ioo (-δ) (C + δ) := by
    intro q hq
    have hq_gt : r < ‖q‖ := by
      have hm := hq.2; rwa [mem_closedBall, dist_zero_right, not_le] at hm
    have hq_pos : 0 < ‖q‖ := hr_pos.trans hq_gt
    have hq_lt : ‖q‖ < Real.exp (δ / (b : ℝ)) := by
      have hm := hq.1
      rwa [mem_eball, edist_dist, dist_zero_right,
        ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)] at hm
    have hlog_lt : Real.log ‖q‖ < δ / (b : ℝ) := (Real.log_lt_iff_lt_exp hq_pos).mpr hq_lt
    have hlog_gt : -(C + δ) / (b : ℝ) < Real.log ‖q‖ :=
      (Real.lt_log_iff_exp_lt hq_pos).mpr hq_gt
    rw [Function.Periodic.im_invQParam]
    have hp : -P / (2 * Real.pi) = -(b : ℝ) := by simp only [P]; field_simp [Real.pi_ne_zero]
    rw [hp]
    have h1 := mul_lt_mul_of_pos_left hlog_lt hb_pos
    have h2 := mul_lt_mul_of_pos_left hlog_gt hb_pos
    rw [mul_div_cancel₀ _ hb_pos.ne'] at h1 h2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨p, q_slope, a, b_coeff, hsum, hint⟩ :=
    fourier_laurent_core hb hδ isOpen_Ioo hr_pos.le hr_lt_one hq_maps hinv_maps hF
      (Icc 0 C) ⟨le_rfl, hC.le⟩ (fun v hv ↦ ⟨by linarith [hv.1], by linarith [hv.2]⟩) hUS
      (fun v hv x hx ↦ by rw [uIcc_of_le hv.1] at hx; exact ⟨hx.1, hx.2.trans hv.2⟩)
      hF_per0 hg_per_period hg_per_holo hg_per_eq
  have hp_eq : p = periodicZeroModeA0 b F := by
    have h0 := hint 0 ⟨le_rfl, hC.le⟩
    simp only [ofReal_zero, zero_mul, add_zero, mul_zero] at h0
    rw [periodicZeroModeA0_def, h0, inv_mul_cancel_left₀ hP_ne]
  have hqC_eq : p + q_slope * C = C * stripZeroModeB0 b C F := by
    have hC_int := hint C ⟨hC.le, le_rfl⟩
    rw [stripZeroModeB0_def, hC_int]
    have hP_def : 2 * Real.pi * (b : ℝ) = P := rfl
    rw [hP_def]
    field_simp [hP_ne, hC.ne']
  have hlin_id : ∀ v : ℝ,
      p + q_slope * v = periodicZeroModeA0 b F * (1 - C⁻¹ * v) + stripZeroModeB0 b C F * v := by
    intro v
    have hq_val : q_slope = stripZeroModeB0 b C F - C⁻¹ * periodicZeroModeA0 b F := by
      have hsub : q_slope * C = C * stripZeroModeB0 b C F - periodicZeroModeA0 b F := by
        linarith [hp_eq, hqC_eq]
      calc
        q_slope = (q_slope * C) * C⁻¹ := by field_simp [hC.ne']
        _ = (C * stripZeroModeB0 b C F - periodicZeroModeA0 b F) * C⁻¹ := by rw [hsub]
        _ = stripZeroModeB0 b C F - C⁻¹ * periodicZeroModeA0 b F := by field_simp [hC.ne']
    rw [hp_eq, hq_val]; ring
  simp_rw [hlin_id] at hint hsum
  refine ⟨hint, ⟨a, b_coeff, hsum⟩, fun hnonneg ↦ ?_⟩
  have hF_Icc_nonneg : ∀ u : ℝ, ∀ v ∈ Icc 0 C, 0 ≤ F ((u : ℂ) + (v : ℂ) * Complex.I) := by
    intro u v hv
    obtain ⟨seq, hseq_mem, hseq_tend⟩ := hdense v hv
    have hF_cont : ContinuousAt F ((u : ℂ) + (v : ℂ) * Complex.I) :=
      (hF _ (hUS (by simpa using hv))).1.continuousAt
    have htF : Tendsto (fun n : ℕ ↦ F ((u : ℂ) + (seq n : ℂ) * Complex.I))
        atTop (𝓝 (F ((u : ℂ) + (v : ℂ) * Complex.I))) :=
      hF_cont.tendsto.comp ((tendsto_const_nhds (x := (u : ℂ))).add
        ((Complex.continuous_ofReal.tendsto _ |>.comp hseq_tend).mul_const Complex.I))
    exact ge_of_tendsto htF
      (Filter.Eventually.of_forall fun n ↦ hnonneg _ (by simpa using hseq_mem n))
  refine ⟨?_, ?_⟩
  · rw [periodicZeroModeA0_def]
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hP_pos.le fun u _ ↦ by
        simpa using hF_Icc_nonneg u 0 ⟨le_rfl, hC.le⟩)
  · rw [stripZeroModeB0_def]
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hP_pos.le fun u _ ↦
        hF_Icc_nonneg u C ⟨hC.le, le_rfl⟩)

/-- Fourier–Laplace expansion of a `2πb`-periodic harmonic function on an open neighborhood of the
horizontal strip `{z : ℂ | z.im ∈ [0, C]}` (`C > 0`), with nonnegative boundary coefficients `a₀`
and `b₀` when `F` is nonnegative on `{z : ℂ | z.im ∈ (0, C)}`. -/
theorem periodic_harmonic_strip {b : ℕ} (hb : 1 ≤ b) {C : ℝ} (hC : 0 < C)
    {U : Set ℂ} (hU : IsOpen U) (hUS : {z : ℂ | z.im ∈ Icc 0 C} ⊆ U)
    {F : ℂ → ℝ} (hF : HarmonicOnNhd F U)
    (hper : ∀ u v : ℝ, v ∈ Ioo 0 C →
      F (((u + 2 * Real.pi * (b : ℝ) : ℝ) : ℂ) + (v : ℂ) * Complex.I) =
        F ((u : ℂ) + (v : ℂ) * Complex.I))
    (hnonneg : ∀ z : ℂ, z.im ∈ Ioo 0 C → 0 ≤ F z) :
    ∃ (a₀ b₀ : ℝ) (a b_coeff : {k : ℤ // k ≠ 0} → ℝ),
      0 ≤ a₀ ∧ 0 ≤ b₀ ∧
      (∀ u : ℝ, ∀ v ∈ Icc 0 C,
        HasSum (periodicFourierTerm b a b_coeff u v)
          (F ((u : ℂ) + (v : ℂ) * Complex.I) - (a₀ * (1 - C⁻¹ * v) + b₀ * v))) ∧
      (∀ v ∈ Icc 0 C,
        ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)), F ((u : ℂ) + (v : ℂ) * Complex.I) =
          2 * Real.pi * (b : ℝ) * (a₀ * (1 - C⁻¹ * v) + b₀ * v)) := by
  obtain ⟨hint, ⟨a, b_coeff, hsum⟩, h0⟩ :=
    periodic_harmonic_strip_explicit hb hC hU hUS hF hper
  obtain ⟨ha0, hb0⟩ := h0 hnonneg
  exact ⟨periodicZeroModeA0 b F, stripZeroModeB0 b C F, a, b_coeff, ha0, hb0, hsum, hint⟩

/-- Period-integral bridge from the open interval `Set.Ioo 0 (2πb)` to the interval integral
`∫ u in 0..(2πb)` along horizontal lines `u ↦ F (u + i v)`. -/
theorem integral_Ioo_periodic_eq (b : ℕ) (F : ℂ → ℝ) (v : ℝ) :
    ∫ u in Set.Ioo (0 : ℝ) (2 * Real.pi * (b : ℝ)), F ((u : ℂ) + (v : ℂ) * Complex.I) =
      ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)), F ((u : ℂ) + (v : ℂ) * Complex.I) := by
  rw [intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_Ioc_eq_integral_Ioo]

end Papers.arxiv_2011_05909

end
