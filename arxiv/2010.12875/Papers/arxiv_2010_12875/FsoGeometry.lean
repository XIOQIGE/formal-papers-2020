module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Tian, Gaofeng Pan, Mustafa A. Kishk,
   and Mohamed-Slim Alouini, "Stochastic Analysis of Cooperative Satellite-UAV Communications",
   arXiv:2010.12875 (v2), https://arxiv.org/abs/2010.12875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_12875.FsoDefs
public import Papers.arxiv_2010_12875.FsoPointProcess

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Spherical-Cone Shell Geometry for S-CH FSO Links (`arXiv:2010.12875v2`)

Formalizes the 3D Lebesgue measure of the annular spherical-cone region $\mathcal{V}$, the
instantiated HPPP count law on $\mathcal{V}$, cylindrical-to-radial and squared-distance slicing
identities, and the spherical-coordinate joint CDF, joint PDF derivative, and law-of-cosines
squared distance in Section II-A and Appendix II of `arXiv:2010.12875v2`.

## Main declarations

* `sphericalConeShellVolume_eq_integral`, `sphericalConeShellVolume_pos`,
  `measurableSet_sphericalConeShell`, `volume_sphericalConeShell`: spherical-coordinate integral,
  positivity, measurability, and 3D Lebesgue volume of $\mathcal{V}$ (Section II-A,
  `single.tex:194`, and Appendix II, Eq. (49)).
* `hppp_count_prob_sphericalConeShell`: HPPP count PMF instantiated on the annular spherical-cone
  region $\mathcal{V}$ (Section II-A, Eq. (1)).
* `fsoJointCDF_lk_xik_eq_integral`, `fsoJointPDF_lk_xik_deriv`, `dist_satellite_sq_eq`: joint CDF
  integral, mixed partial derivative for the joint PDF, and Euclidean law-of-cosines identity for
  $(l_k, \xi_k, d_k^2)$ (Appendix II, Eqs. (49)–(51)).
* `integral_restrict_Ioc_indicator`, `volume_cylindrical_slice`, `fso_slice_to_radial`,
  `fso_radial_slice_to_distSq`, `fsoDistSq_mem_Icc_of_mem_shell`: cylindrical-to-radial slicing
  and squared-distance geometric bounds reused in `FsoDistSq`.

## Source correspondence

* `single.tex` (`arXiv:2010.12875v2`, Section II-A Eq. (1) and `single.tex:194`, and
  Appendix II Eqs. (49)–(52)).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Interval Nat NNReal Real Topology

namespace Papers.arxiv_2010_12875

/-! ### 1. Annular Spherical-Cone Volume, Measurability, and HPPP Count Law -/

/-- Iterated spherical-coordinate volume integral $\int_0^{2\pi} \int_0^{\xi_0}
\int_R^{R+H_{\rm U}} r^2 \sin\xi \, dr \, d\xi \, d\theta = \mathrm{sphericalConeShellVolume}\;
R\;H_{\rm U}\;\xi_0$ (Section II-A, `single.tex:194`, and Appendix II, Eq. (49)). -/
theorem sphericalConeShellVolume_eq_integral (R H_U ξ₀ : ℝ) :
    (∫ _θ in (0 : ℝ)..(2 * Real.pi),
      ∫ ξ in (0 : ℝ)..ξ₀,
        ∫ r in R..(R + H_U), r ^ 2 * Real.sin ξ) =
      sphericalConeShellVolume R H_U ξ₀ := by
  have hr : ∀ ξ : ℝ,
      (∫ r in R..(R + H_U), r ^ 2 * Real.sin ξ) =
        (((R + H_U) ^ 3 - R ^ 3) / 3) * Real.sin ξ := fun ξ ↦ by
    rw [intervalIntegral.integral_mul_const, integral_pow]; norm_num
  simp_rw [hr, intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero]
  rw [intervalIntegral.integral_const, smul_eq_mul, sphericalConeShellVolume_def]; ring

/-- Positivity of the annular spherical-cone volume for $0 \le R$, $0 < H_{\rm U}$, and
$0 < \xi_0 \le \pi$ (Section II-A, `single.tex:194`). -/
theorem sphericalConeShellVolume_pos {R H_U ξ₀ : ℝ}
    (hR : 0 ≤ R) (hH : 0 < H_U) (hξ₀ : 0 < ξ₀) (hξπ : ξ₀ ≤ Real.pi) :
    0 < sphericalConeShellVolume R H_U ξ₀ := by
  rw [sphericalConeShellVolume_def]
  have hcos : Real.cos ξ₀ < 1 := by
    simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hξπ hξ₀
  have hpow : R ^ 3 < (R + H_U) ^ 3 :=
    pow_lt_pow_left₀ (by linarith) hR (by decide : 3 ≠ 0)
  exact mul_pos (mul_pos (by positivity) (sub_pos.mpr hcos)) (sub_pos.mpr hpow)

/-- Measurability of the 3D annular spherical-cone region $\mathcal{V}$ (Section II-A,
`single.tex:194`). -/
theorem measurableSet_sphericalConeShell (R H_U ξ₀ : ℝ) :
    MeasurableSet (sphericalConeShell R H_U ξ₀) := by
  rw [sphericalConeShell_def]
  exact (measurableSet_le measurable_const continuous_norm.measurable).inter
    ((measurableSet_le continuous_norm.measurable measurable_const).inter
      (measurableSet_le (continuous_norm.measurable.mul_const _)
        (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable))

private lemma volume_restrict_singleton (S : Set ℝ) (a : ℝ) : (volume.restrict S) {a} = 0 :=
  le_antisymm (le_trans (Measure.restrict_apply_le S {a}) Real.volume_singleton.le) zero_le

/-- Replacing an indicator on $[lo, hi]$ inside an integral over $(a, b]$ by the interval integral
$\int_{lo}^{hi} f(z)\,dz$ when $a \le lo \le hi \le b$. -/
theorem integral_restrict_Ioc_indicator {a b lo hi : ℝ} (f : ℝ → ℝ)
    (hlo_hi : lo ≤ hi) (ha_lo : a ≤ lo) (hhi_b : hi ≤ b) :
    (∫ z, ({z | lo ≤ z ∧ z ≤ hi}).indicator f z ∂(volume.restrict (Ioc a b))) =
      ∫ z in lo..hi, f z := by
  rw [intervalIntegral.integral_of_le hlo_hi, ← MeasureTheory.integral_indicator measurableSet_Ioc,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_iff.mpr (measure_mono_null (t := {lo}) ?_ Real.volume_singleton))
  intro z hz; simp only [mem_ofPred_eq] at hz; by_contra hz_ne; apply hz
  by_cases hz_ab : z ∈ Ioc a b
  · rw [indicator_of_mem hz_ab]
    by_cases hz_cc : lo ≤ z ∧ z ≤ hi
    · rw [indicator_of_mem (s := {z | lo ≤ z ∧ z ≤ hi}) hz_cc,
        indicator_of_mem (s := Ioc lo hi) ⟨lt_of_le_of_ne hz_cc.1 (Ne.symm hz_ne), hz_cc.2⟩]
    · rw [indicator_of_notMem (s := {z | lo ≤ z ∧ z ≤ hi}) hz_cc,
        indicator_of_notMem (s := Ioc lo hi) (fun h ↦ hz_cc ⟨h.1.le, h.2⟩)]
  · rw [indicator_of_notMem (s := Ioc a b) hz_ab, indicator_of_notMem (s := Ioc lo hi)
      (fun h ↦ hz_ab ⟨lt_of_le_of_lt ha_lo h.1, le_trans h.2 hhi_b⟩)]

private lemma integral_Ioc_indicator_sub {a b M : ℝ} (ha : 0 ≤ a) (hbM : b ≤ M) :
    max 0 (b - a) = ∫ s in Ioc 0 M, ({s | a ≤ s ∧ s ≤ b}).indicator (fun _ ↦ (1 : ℝ)) s := by
  by_cases hab : b ≤ a
  · rw [max_eq_left (sub_nonpos.mpr hab)]
    symm
    refine integral_eq_zero_of_ae (ae_iff.mpr (measure_mono_null (t := {a}) ?_
      (volume_restrict_singleton (Ioc 0 M) a)))
    intro s hs
    simp only [mem_ofPred_eq, Pi.zero_apply, indicator_apply_eq_zero, one_ne_zero,
      imp_false, not_not] at hs
    exact le_antisymm (le_trans hs.2 hab) hs.1
  · push Not at hab
    rw [max_eq_right (sub_nonneg.mpr hab.le), integral_restrict_Ioc_indicator _ hab.le ha hbM,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]

private def cylEquiv : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private lemma volume_preserving_cylEquiv : MeasurePreserving cylEquiv volume volume := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
      volume volume := by
    rw [Measure.volume_eq_prod ℝ (Fin 2 → ℝ), Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin 2))]
    exact (MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  exact (h3.comp h2).comp h1

private lemma cylEquiv_symm_props (z : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (cylEquiv.symm (z, v)) 2 = z ∧ ‖cylEquiv.symm (z, v)‖ ^ 2 = ‖v‖ ^ 2 + z ^ 2 ∧
      ∀ L : ℝ, dist (cylEquiv.symm (z, v)) (EuclideanSpace.single 2 L) ^ 2 =
        ‖v‖ ^ 2 + (z - L) ^ 2 := by
  set x : EuclideanSpace ℝ (Fin 3) := cylEquiv.symm (z, v)
  have hcyl : cylEquiv x = (z, v) := cylEquiv.apply_symm_apply (z, v)
  have hz : x 2 = z := by change (cylEquiv x).1 = z; exact congr_arg Prod.fst hcyl
  have hv : v = (cylEquiv x).2 := (congr_arg Prod.snd hcyl).symm
  have hv0 : v 0 = x 0 := by rw [hv]; rfl
  have hv1 : v 1 = x 1 := by rw [hv]; rfl
  have hv_sq : ‖v‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs, hv0, hv1]
  have hx_sq : ‖x‖ ^ 2 = ‖v‖ ^ 2 + z ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, hz]; linarith
  refine ⟨hz, hx_sq, fun L ↦ ?_⟩
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply, Real.norm_eq_abs, sq_abs, hz]
  norm_num; linarith

private lemma volume_annulus_fin_two {a b : ℝ} (ha : 0 ≤ a) :
    volume {v : EuclideanSpace ℝ (Fin 2) | a ≤ ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ b} =
      ENNReal.ofReal (Real.pi * max 0 (b - a)) := by
  by_cases hab : b < a
  · have hempty : {v : EuclideanSpace ℝ (Fin 2) | a ≤ ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ b} = ∅ := by
      ext v; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; rintro ⟨h1, h2⟩; linarith
    rw [hempty, measure_empty, max_eq_left (sub_nonpos.mpr hab.le), mul_zero, ENNReal.ofReal_zero]
  · push Not at hab
    have hb : 0 ≤ b := le_trans ha hab
    have hset : {v : EuclideanSpace ℝ (Fin 2) | a ≤ ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ b} =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt b) \
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt a) := by
      ext v
      simp only [mem_ofPred_eq, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
        dist_zero_right, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Real.le_sqrt_of_sq_le h2,
          by rw [← Real.sqrt_sq (norm_nonneg v)]; exact Real.sqrt_le_sqrt h1⟩,
        fun ⟨h2, h1⟩ ↦ ⟨by calc a = Real.sqrt a ^ 2 := (Real.sq_sqrt ha).symm
            _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg a) h1 2,
          by calc ‖v‖ ^ 2 ≤ Real.sqrt b ^ 2 := pow_le_pow_left₀ (norm_nonneg v) h2 2
            _ = b := Real.sq_sqrt hb⟩⟩
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt a) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt b) := fun v hv ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hv
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_trans hv.le (Real.sqrt_le_sqrt hab)
    have hball_ne_top :
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt a)) ≠ ⊤ := by
      rw [EuclideanSpace.volume_ball_fin_two]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    rw [hset, measure_sdiff hsub Metric.isOpen_ball.nullMeasurableSet hball_ne_top,
      EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_ball_fin_two,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg b) 2, Real.sq_sqrt hb,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg a) 2, Real.sq_sqrt ha,
      ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul ha,
      ← ENNReal.ofReal_sub _ (mul_nonneg ha Real.pi_pos.le),
      max_eq_right (sub_nonneg.mpr hab)]
    congr 1; ring

/-- Cylindrical-coordinate slicing formula for the 3D Lebesgue measure of an axisymmetric subset of
`sphericalConeShell R H_U ξ₀` constrained by `‖x‖ ^ 2 - (x 2) ^ 2 ≤ h (x 2)`. -/
theorem volume_cylindrical_slice {R H_U ξ₀ : ℝ} {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hR : 0 < R) (hHU : 0 < H_U) (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2) :
    volume {x : EuclideanSpace ℝ (Fin 3) |
        x ∈ sphericalConeShell R H_U ξ₀ ∧ ‖x‖ ^ 2 - (x 2) ^ 2 ≤ h (x 2)} =
      ENNReal.ofReal (Real.pi * ∫ z in Ioc 0 (R + H_U),
        max 0 (min (min ((R + H_U) ^ 2 - z ^ 2) (z ^ 2 * Real.tan ξ₀ ^ 2))
          (h z) - max 0 (R ^ 2 - z ^ 2))) := by
  let E : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | x ∈ sphericalConeShell R H_U ξ₀ ∧ ‖x‖ ^ 2 - (x 2) ^ 2 ≤ h (x 2)}
  have hproj : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous
  have hE_meas : MeasurableSet E :=
    (measurableSet_sphericalConeShell R H_U ξ₀).inter
      (measurableSet_le ((continuous_norm.pow 2).sub (hproj.pow 2)).measurable
        (hh_cont.comp hproj).measurable)
  have hcos_pos : 0 < Real.cos ξ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hξπ2⟩
  let g : ℝ → ℝ := fun z ↦ Real.pi * max 0
    (min (min ((R + H_U) ^ 2 - z ^ 2) (z ^ 2 * Real.tan ξ₀ ^ 2)) (h z) - max 0 (R ^ 2 - z ^ 2))
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hslice : ∀ z : ℝ,
      volume ((fun v : EuclideanSpace ℝ (Fin 2) ↦ (z, v)) ⁻¹' (cylEquiv.symm ⁻¹' E)) =
        if z ∈ Ioc 0 (R + H_U) then ENNReal.ofReal (g z) else 0 := fun z ↦ by
    by_cases hz : z ∈ Ioc 0 (R + H_U)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hz).elim]
      have hset :
          ((fun v : EuclideanSpace ℝ (Fin 2) ↦ (z, v)) ⁻¹' (cylEquiv.symm ⁻¹' E)) =
            {v : EuclideanSpace ℝ (Fin 2) | max 0 (R ^ 2 - z ^ 2) ≤ ‖v‖ ^ 2 ∧
              ‖v‖ ^ 2 ≤ min (min ((R + H_U) ^ 2 - z ^ 2) (z ^ 2 * Real.tan ξ₀ ^ 2)) (h z)} := by
        ext v; obtain ⟨hz_eq, hx_sq, _⟩ := cylEquiv_symm_props z v
        simp only [mem_preimage, mem_ofPred_eq, E, mem_sphericalConeShell_iff, hz_eq,
          le_min_iff, max_le_iff, sq_nonneg, true_and]
        have h1 : R ≤ ‖cylEquiv.symm (z, v)‖ ↔ R ^ 2 - z ^ 2 ≤ ‖v‖ ^ 2 := by
          rw [← sq_le_sq₀ hR.le (norm_nonneg _), hx_sq]; constructor <;> intro <;> linarith
        have h2 : ‖cylEquiv.symm (z, v)‖ ≤ R + H_U ↔ ‖v‖ ^ 2 ≤ (R + H_U) ^ 2 - z ^ 2 := by
          rw [← sq_le_sq₀ (norm_nonneg _) (by linarith), hx_sq]; constructor <;> intro <;> linarith
        have h3 : ‖cylEquiv.symm (z, v)‖ * Real.cos ξ₀ ≤ z ↔
            ‖v‖ ^ 2 ≤ z ^ 2 * Real.tan ξ₀ ^ 2 := by
          rw [← sq_le_sq₀ (mul_nonneg (norm_nonneg _) hcos_pos.le) hz.1.le, mul_pow, hx_sq,
            Real.tan_eq_sin_div_cos, div_pow, ← mul_div_assoc,
            le_div_iff₀ (sq_pos_of_pos hcos_pos),
            eq_sub_of_add_eq (Real.sin_sq_add_cos_sq ξ₀)]
          constructor <;> intro <;> nlinarith
        have h4 : ‖cylEquiv.symm (z, v)‖ ^ 2 - z ^ 2 ≤ h z ↔ ‖v‖ ^ 2 ≤ h z := by
          rw [hx_sq]; constructor <;> intro <;> linarith
        tauto
      rw [hset, volume_annulus_fin_two (le_max_left 0 _)]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hz h).elim]
      have hempty :
          ((fun v : EuclideanSpace ℝ (Fin 2) ↦ (z, v)) ⁻¹' (cylEquiv.symm ⁻¹' E)) = ∅ := by
        ext v; obtain ⟨hz_eq, hx_sq, _⟩ := cylEquiv_symm_props z v
        simp only [mem_preimage, mem_ofPred_eq, E, mem_sphericalConeShell_iff, hz_eq,
          mem_empty_iff_false, iff_false]
        rintro ⟨⟨hR_le, hU_ge, hcone⟩, _⟩
        have hz_pos : 0 < z := lt_of_lt_of_le (mul_pos (lt_of_lt_of_le hR hR_le) hcos_pos) hcone
        have := pow_le_pow_left₀ (norm_nonneg _) hU_ge 2
        exact hz ⟨hz_pos, by nlinarith [sq_nonneg ‖v‖]⟩
      rw [hempty, measure_empty]
  have hvol_eq : volume E = ∫⁻ z in Ioc 0 (R + H_U), ENNReal.ofReal (g z) := by
    rw [← volume_preserving_cylEquiv.symm.measure_preimage hE_meas.nullMeasurableSet,
      Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin 2)),
      Measure.prod_apply (cylEquiv.symm.measurable hE_meas)]
    simp_rw [hslice]
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun z ↦ by by_cases hz : z ∈ Ioc 0 (R + H_U) <;> simp [hz]
  rw [hvol_eq, ← ofReal_integral_eq_lintegral_ofReal hg_cont.integrableOn_Ioc
    (ae_of_all _ fun z ↦ mul_nonneg Real.pi_pos.le (le_max_left 0 _))]
  dsimp only [g]; rw [integral_const_mul]

/-- Radial change of variables $s = r^2 - z^2$ rewriting the cylindrical horizontal slice area as
an integral over the spherical radius $r \in (R, R + H_{\rm U}]$. -/
theorem fso_slice_to_radial {R H_U ξ₀ z : ℝ} (h : ℝ → ℝ)
    (hR : 0 < R) (hcos_pos : 0 < Real.cos ξ₀) (hz : z ∈ Ioc 0 (R + H_U)) :
    max 0 (min (min ((R + H_U) ^ 2 - z ^ 2) (z ^ 2 * Real.tan ξ₀ ^ 2)) (h z) -
      max 0 (R ^ 2 - z ^ 2)) =
    ∫ r in Ioc R (R + H_U),
      ({p : ℝ × ℝ | p.1 * Real.cos ξ₀ ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ^ 2 - p.2 ^ 2 ≤ h p.2}).indicator
        (fun p ↦ 2 * p.1) (r, z) := by
  have hz_pos : 0 < z := hz.1
  set M : ℝ := (R + H_U) ^ 2
  set az : ℝ := max 0 (R ^ 2 - z ^ 2)
  set bz : ℝ := min (min ((R + H_U) ^ 2 - z ^ 2) (z ^ 2 * Real.tan ξ₀ ^ 2)) (h z)
  set T_rz : Set (ℝ × ℝ) :=
    {p | p.1 * Real.cos ξ₀ ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ^ 2 - p.2 ^ 2 ≤ h p.2}
  have hbz_le : bz ≤ M := by
    have h1 : bz ≤ (R + H_U) ^ 2 - z ^ 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    dsimp [M]; linarith [sq_nonneg z]
  rw [integral_Ioc_indicator_sub (le_max_left 0 _) hbz_le]
  let radMap : ℝ → ℝ := fun r ↦ r ^ 2 - z ^ 2
  let Iz : Set ℝ := Ioc (max R z) (R + H_U)
  have hrad_deriv : ∀ r ∈ Iz, HasDerivWithinAt radMap (2 * r) Iz r := fun r _ ↦ by
    simpa [radMap] using ((hasDerivAt_pow 2 r).sub_const (z ^ 2)).hasDerivWithinAt
  have hrad_inj : InjOn radMap Iz := fun r₁ hr₁ r₂ hr₂ heq ↦ by
    have hr1 : 0 ≤ r₁ := le_trans (le_trans hR.le (le_max_left R z)) hr₁.1.le
    have hr2 : 0 ≤ r₂ := le_trans (le_trans hR.le (le_max_left R z)) hr₂.1.le
    have : r₁ ^ 2 = r₂ ^ 2 := by dsimp [radMap] at heq; linarith
    nlinarith
  have hrad_img : radMap '' Iz = Ioc az ((R + H_U) ^ 2 - z ^ 2) := by
    ext s; simp only [mem_image, mem_Ioc, Iz, radMap, az, max_lt_iff]
    constructor
    · rintro ⟨r, ⟨⟨hRr, hzr⟩, hrU⟩, rfl⟩
      have := pow_lt_pow_left₀ hRr hR.le (by decide : 2 ≠ 0)
      exact ⟨⟨by nlinarith, by linarith⟩, by nlinarith⟩
    · rintro ⟨hs_lo, hs_hi⟩
      have hs_pos : 0 < s + z ^ 2 := by nlinarith [hs_lo.1, sq_nonneg z]
      refine ⟨Real.sqrt (s + z ^ 2), ⟨⟨?_, ?_⟩, ?_⟩, by rw [Real.sq_sqrt hs_pos.le]; ring⟩
      · rw [← Real.sqrt_sq hR.le]; exact Real.sqrt_lt_sqrt (sq_nonneg R) (by linarith [hs_lo.2])
      · calc z = Real.sqrt (z ^ 2) := (Real.sqrt_sq hz_pos.le).symm
          _ < Real.sqrt (s + z ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg z) (by linarith [hs_lo.1])
      · rw [← Real.sqrt_sq (by linarith [hz.1, hz.2] : 0 ≤ R + H_U)]
        exact Real.sqrt_le_sqrt (by linarith)
  let Q : Set ℝ := {s | s ≤ z ^ 2 * Real.tan ξ₀ ^ 2 ∧ s ≤ h z}
  have h_ae_s :
      (fun s : ℝ ↦ ({s | az ≤ s ∧ s ≤ bz}).indicator (fun _ ↦ (1 : ℝ)) s)
        =ᵐ[volume.restrict (Ioc 0 M)]
        (fun s : ℝ ↦ ((radMap '' Iz).indicator (Q.indicator (fun _ ↦ (1 : ℝ)))) s) := by
    refine ae_iff.mpr (measure_mono_null (t := {az}) ?_ (volume_restrict_singleton (Ioc 0 M) az))
    intro s hs; simp only [mem_ofPred_eq] at hs; by_contra hs_ne; apply hs; rw [hrad_img]
    by_cases hs_mem : s ∈ Ioc az ((R + H_U) ^ 2 - z ^ 2)
    · rw [indicator_of_mem hs_mem]
      by_cases hsQ : s ∈ Q
      · rw [indicator_of_mem (s := {s | az ≤ s ∧ s ≤ bz})
            ⟨hs_mem.1.le, le_min (le_min hs_mem.2 hsQ.1) hsQ.2⟩, indicator_of_mem (s := Q) hsQ]
      · rw [indicator_of_notMem (s := {s | az ≤ s ∧ s ≤ bz}) (fun hm ↦
            hsQ ⟨le_trans hm.2 (le_trans (min_le_left _ _) (min_le_right _ _)),
              le_trans hm.2 (min_le_right _ _)⟩), indicator_of_notMem (s := Q) hsQ]
    · rw [indicator_of_notMem (s := {s | az ≤ s ∧ s ≤ bz}) (fun hm ↦
          hs_mem ⟨lt_of_le_of_ne hm.1 (Ne.symm hs_ne),
            le_trans hm.2 (le_trans (min_le_left _ _) (min_le_left _ _))⟩),
        indicator_of_notMem (s := Ioc az ((R + H_U) ^ 2 - z ^ 2)) hs_mem]
  have h_img_eq :
      (∫ s in Ioc 0 M, ({s | az ≤ s ∧ s ≤ bz}).indicator (fun _ ↦ (1 : ℝ)) s) =
        ∫ s in radMap '' Iz, Q.indicator (fun _ ↦ (1 : ℝ)) s := by
    rw [integral_congr_ae h_ae_s, ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator (hrad_img ▸ measurableSet_Ioc)]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    by_cases hs : s ∈ radMap '' Iz
    · have hs_Ioc : s ∈ Ioc 0 M := by
        rw [hrad_img] at hs
        exact ⟨lt_of_le_of_lt (le_max_left 0 _) hs.1, by linarith [sq_nonneg z, hs.2]⟩
      rw [indicator_of_mem hs_Ioc, indicator_of_mem hs]
    · rw [indicator_of_notMem hs]
      by_cases hs_Ioc : s ∈ Ioc 0 M
      · rw [indicator_of_mem hs_Ioc, indicator_of_notMem hs]
      · rw [indicator_of_notMem hs_Ioc]
  rw [h_img_eq,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hrad_deriv hrad_inj,
    ← MeasureTheory.integral_indicator measurableSet_Ioc,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_iff.mpr (measure_mono_null (t := {z}) ?_ Real.volume_singleton))
  intro r hr; simp only [mem_ofPred_eq] at hr; by_contra hr_ne; apply hr
  by_cases hr_U : r ∈ Ioc R (R + H_U)
  · have hr_pos : 0 < r := lt_trans hR hr_U.1
    have htan_iff : r ^ 2 - z ^ 2 ≤ z ^ 2 * Real.tan ξ₀ ^ 2 ↔ r * Real.cos ξ₀ ≤ z := by
      rw [Real.tan_eq_sin_div_cos, div_pow, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hcos_pos),
        eq_sub_of_add_eq (Real.sin_sq_add_cos_sq ξ₀),
        ← sq_le_sq₀ (mul_nonneg hr_pos.le hcos_pos.le) hz_pos.le, mul_pow]
      constructor <;> intro <;> nlinarith
    by_cases hzr : z < r
    · rw [indicator_of_mem (s := Iz) ⟨max_lt hr_U.1 hzr, hr_U.2⟩, indicator_of_mem hr_U,
        abs_of_pos (by positivity : 0 < 2 * r), smul_eq_mul]
      by_cases hQ : radMap r ∈ Q
      · rw [indicator_of_mem (s := Q) hQ, mul_one,
          indicator_of_mem (s := T_rz) ⟨htan_iff.mp hQ.1, hzr.le, hQ.2⟩]
      · rw [indicator_of_notMem (s := Q) hQ,
          indicator_of_notMem (s := T_rz) (fun hm ↦ hQ ⟨htan_iff.mpr hm.1, hm.2.2⟩), mul_zero]
    · have hrz : r < z := lt_of_le_of_ne (not_lt.mp hzr) hr_ne
      rw [indicator_of_notMem (s := Iz) (fun hm ↦ hzr (lt_of_le_of_lt (le_max_right R z) hm.1)),
        indicator_of_mem hr_U, indicator_of_notMem (s := T_rz) (fun hm ↦ not_lt.mpr hm.2.1 hrz)]
  · rw [indicator_of_notMem (s := Iz)
        (fun hm ↦ hr_U ⟨lt_of_le_of_lt (le_max_left R z) hm.1, hm.2⟩),
      indicator_of_notMem hr_U]

/-- Axial-to-squared-distance change of variables $u = r^2 + L^2 - 2 L z$ on a fixed spherical
radius $r \in (R, R + H_{\rm U}]$. -/
theorem fso_radial_slice_to_distSq {R H_U H_S ξ₀ t r : ℝ}
    (hR : 0 < R) (hHS : 0 < H_S) (hcos_pos : 0 < Real.cos ξ₀) (hr : r ∈ Ioc R (R + H_U)) :
    (∫ z in Ioc 0 (R + H_U),
      ({p : ℝ × ℝ | p.1 * Real.cos ξ₀ ≤ p.2 ∧ p.2 ≤ p.1 ∧
        p.1 ^ 2 - p.2 ^ 2 ≤ t - (p.2 - fsoAxisDistance R H_U H_S) ^ 2}).indicator
        (fun p ↦ 2 * p.1) (r, z)) =
    ∫ u in Ioc ((fsoMinDist H_S) ^ 2) t,
      ({p : ℝ × ℝ | (fsoAxisDistance R H_U H_S - p.2) ^ 2 ≤ p.1 ∧
        p.1 ≤ p.2 ^ 2 + (fsoAxisDistance R H_U H_S) ^ 2 -
          2 * p.2 * fsoAxisDistance R H_U H_S * Real.cos ξ₀}).indicator
        (fun p ↦ p.2 / fsoAxisDistance R H_U H_S) (u, r) := by
  set L : ℝ := fsoAxisDistance R H_U H_S
  have hL_eq : L = H_S + H_U + R := fsoAxisDistance_def R H_U H_S
  have hL_pos : 0 < L := by linarith [hr.1, hr.2]
  have hr_pos : 0 < r := lt_trans hR hr.1
  let T_rz : Set (ℝ × ℝ) :=
    {p | p.1 * Real.cos ξ₀ ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ^ 2 - p.2 ^ 2 ≤ t - (p.2 - L) ^ 2}
  let S_ur : Set (ℝ × ℝ) :=
    {p | (L - p.2) ^ 2 ≤ p.1 ∧ p.1 ≤ p.2 ^ 2 + L ^ 2 - 2 * p.2 * L * Real.cos ξ₀}
  let ψ : ℝ → ℝ := fun u ↦ (r ^ 2 + L ^ 2 - u) / (2 * L)
  let Jr : Set ℝ := Ico ((L - r) ^ 2) (r ^ 2 + L ^ 2 - 2 * r * L * Real.cos ξ₀)
  have hψ_deriv : ∀ u ∈ Jr, HasDerivWithinAt ψ (-1 / (2 * L)) Jr u := fun u _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ r ^ 2 + L ^ 2 - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (r ^ 2 + L ^ 2)
    simpa [ψ] using (h1.div_const (2 * L)).hasDerivWithinAt
  have hψ_inj : InjOn ψ Jr := fun u₁ _ u₂ _ heq ↦ by
    dsimp [ψ] at heq; have h2L : (2 * L) ≠ 0 := by positivity
    rw [div_eq_div_iff h2L h2L] at heq; linarith [mul_right_cancel₀ h2L heq]
  have hψ_img : ψ '' Jr = Ioc (r * Real.cos ξ₀) r := by
    ext z; simp only [mem_image, mem_Ioc, mem_Ico, Jr, ψ]
    exact ⟨by rintro ⟨u, ⟨h1, h2⟩, rfl⟩; rw [lt_div_iff₀ (by positivity),
      div_le_iff₀ (by positivity)]
              exact ⟨by linarith, by linarith⟩,
      by rintro ⟨h1, h2⟩; refine ⟨r ^ 2 + L ^ 2 - 2 * L * z, ⟨by nlinarith, by nlinarith⟩, ?_⟩
         field_simp; ring⟩
  let Pt : Set ℝ := {z | r ^ 2 + L ^ 2 - 2 * L * z ≤ t}
  have h_z_sub :
      (∫ z in Ioc 0 (R + H_U), T_rz.indicator (fun p ↦ 2 * p.1) (r, z)) =
        ∫ z in ψ '' Jr, Pt.indicator (fun _ ↦ 2 * r) z := by
    rw [hψ_img, ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_iff.mpr (measure_mono_null (t := {r * Real.cos ξ₀}) ?_
      Real.volume_singleton))
    intro z hz; simp only [mem_ofPred_eq] at hz; by_contra hz_ne; apply hz
    have hdist_iff : (r ^ 2 - z ^ 2 ≤ t - (z - L) ^ 2) ↔ z ∈ Pt := by
      dsimp [Pt]; constructor <;> intro <;> linarith
    by_cases hz_mem : z ∈ Ioc (r * Real.cos ξ₀) r
    · have hz_U : z ∈ Ioc 0 (R + H_U) :=
        ⟨lt_of_le_of_lt (mul_nonneg hr_pos.le hcos_pos.le) hz_mem.1, le_trans hz_mem.2 hr.2⟩
      rw [indicator_of_mem hz_U, indicator_of_mem hz_mem]
      by_cases hdist : z ∈ Pt
      · rw [indicator_of_mem (s := T_rz) ⟨hz_mem.1.le, hz_mem.2, hdist_iff.mpr hdist⟩,
          indicator_of_mem (s := Pt) hdist]
      · rw [indicator_of_notMem (s := T_rz) (fun hm ↦ hdist (hdist_iff.mp hm.2.2)),
          indicator_of_notMem (s := Pt) hdist]
    · rw [indicator_of_notMem hz_mem]
      by_cases hz_U : z ∈ Ioc 0 (R + H_U)
      · rw [indicator_of_mem hz_U, indicator_of_notMem (s := T_rz)
          (fun hm ↦ hz_mem ⟨lt_of_le_of_ne hm.1 (Ne.symm hz_ne), hm.2.1⟩)]
      · rw [indicator_of_notMem hz_U]
  change (∫ z in Ioc 0 (R + H_U), T_rz.indicator (fun p ↦ 2 * p.1) (r, z)) =
    ∫ u in Ioc ((fsoMinDist H_S) ^ 2) t, S_ur.indicator (fun p ↦ p.2 / L) (u, r)
  rw [h_z_sub,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ico hψ_deriv hψ_inj,
    ← MeasureTheory.integral_indicator measurableSet_Ico,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  have hHS_le_Lr : (fsoMinDist H_S) ^ 2 ≤ (L - r) ^ 2 := by
    rw [fsoMinDist_def]; exact pow_le_pow_left₀ hHS.le (by linarith [hr.2]) 2
  refine integral_congr_ae (ae_iff.mpr (measure_mono_null
    (t := {(fsoMinDist H_S) ^ 2, r ^ 2 + L ^ 2 - 2 * r * L * Real.cos ξ₀}) ?_
    (measure_union_null Real.volume_singleton Real.volume_singleton)))
  intro u hu; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] at hu ⊢
  by_contra hu_ne; push Not at hu_ne; apply hu
  have habs : |-1 / (2 * L)| = 1 / (2 * L) := by
    rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
  have hψ_u : r ^ 2 + L ^ 2 - 2 * L * ψ u = u := by dsimp [ψ]; field_simp; ring
  by_cases hu_Jr : u ∈ Jr
  · have hu_gt : (fsoMinDist H_S) ^ 2 < u :=
      lt_of_le_of_ne (le_trans hHS_le_Lr hu_Jr.1) (Ne.symm hu_ne.1)
    rw [indicator_of_mem hu_Jr, habs, smul_eq_mul]
    by_cases hut : u ≤ t
    · rw [indicator_of_mem (s := Pt) (by dsimp [Pt]; rw [hψ_u]; exact hut),
        indicator_of_mem (s := Ioc _ t) ⟨hu_gt, hut⟩,
        indicator_of_mem (s := S_ur) ⟨hu_Jr.1, hu_Jr.2.le⟩]; ring
    · rw [indicator_of_notMem (s := Pt) (by dsimp [Pt]; rw [hψ_u]; exact hut),
        indicator_of_notMem (s := Ioc _ t) (fun hm ↦ hut hm.2), mul_zero]
  · rw [indicator_of_notMem hu_Jr]
    by_cases hu_Ioc : u ∈ Ioc ((fsoMinDist H_S) ^ 2) t
    · rw [indicator_of_mem hu_Ioc,
        indicator_of_notMem (s := S_ur) (fun hm ↦ hu_Jr ⟨hm.1, lt_of_le_of_ne hm.2 hu_ne.2⟩)]
    · rw [indicator_of_notMem hu_Ioc]

/-- The 3D Lebesgue measure of `sphericalConeShell R H_U ξ₀` equals
`ENNReal.ofReal (sphericalConeShellVolume R H_U ξ₀)` for $R > 0$, $H_{\rm U} > 0$, and
$0 < \xi_0 < \pi / 2$ (Section II-A, `single.tex:194`). -/
theorem volume_sphericalConeShell {R H_U ξ₀ : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2) :
    volume (sphericalConeShell R H_U ξ₀) =
      ENNReal.ofReal (sphericalConeShellVolume R H_U ξ₀) := by
  have hcos_pos : 0 < Real.cos ξ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hξπ2⟩
  let h : ℝ → ℝ := fun z ↦ (R + H_U) ^ 2 - z ^ 2
  have hh_cont : Continuous h := by dsimp [h]; fun_prop
  have hset : sphericalConeShell R H_U ξ₀ =
      {x : EuclideanSpace ℝ (Fin 3) |
        x ∈ sphericalConeShell R H_U ξ₀ ∧ ‖x‖ ^ 2 - (x 2) ^ 2 ≤ h (x 2)} := by
    ext x; simp only [mem_sphericalConeShell_iff, mem_ofPred_eq, h, iff_self_and]
    intro hx; have := pow_le_pow_left₀ (norm_nonneg x) hx.2.1 2; linarith
  rw [hset, volume_cylindrical_slice hh_cont hR hHU hξ₀ hξπ2]; congr 1
  set T_rz : Set (ℝ × ℝ) :=
    {p | p.1 * Real.cos ξ₀ ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ^ 2 - p.2 ^ 2 ≤ h p.2}
  have hTrz_meas : MeasurableSet T_rz :=
    (measurableSet_le (measurable_fst.mul_const _) measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_fst).inter
        (measurableSet_le ((measurable_fst.pow_const 2).sub (measurable_snd.pow_const 2))
          (hh_cont.measurable.comp measurable_snd)))
  let μZ : Measure ℝ := volume.restrict (Ioc 0 (R + H_U))
  let μR : Measure ℝ := volume.restrict (Ioc R (R + H_U))
  have hint_zr : Integrable (Function.uncurry fun z r : ℝ ↦ T_rz.indicator (fun p ↦ 2 * p.1) (r, z))
      (μZ.prod μR) := by
    refine Integrable.mono' (integrable_const (2 * (R + H_U)))
      (((continuous_const.mul continuous_snd).aestronglyMeasurable).indicator
        ((measurable_snd.prodMk measurable_fst) hTrz_meas)) ?_
    have hmem : ∀ᵐ q : ℝ × ℝ ∂(μZ.prod μR), q ∈ Ioc 0 (R + H_U) ×ˢ Ioc R (R + H_U) := by
      simp only [Set.mem_prod]
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr; exact ⟨hz, hr⟩
    filter_upwards [hmem] with q hq; dsimp only [Function.uncurry]
    by_cases hqT : (q.2, q.1) ∈ T_rz
    · rw [indicator_of_mem hqT, Real.norm_of_nonneg (by linarith [hR, hq.2.1])]; linarith [hq.2.2]
    · rw [indicator_of_notMem hqT, norm_zero]; linarith
  have h1 :
      (∫ z in Ioc 0 (R + H_U),
        max 0 (min (min ((R + H_U) ^ 2 - z ^ 2) (z ^ 2 * Real.tan ξ₀ ^ 2)) (h z) -
          max 0 (R ^ 2 - z ^ 2))) =
      ∫ r in Ioc R (R + H_U), ∫ z in Ioc 0 (R + H_U),
        T_rz.indicator (fun p ↦ 2 * p.1) (r, z) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun z hz ↦ fso_slice_to_radial h hR hcos_pos hz)]
    exact MeasureTheory.integral_integral_swap hint_zr
  have h2 : ∀ r ∈ Ioc R (R + H_U),
      (∫ z in Ioc 0 (R + H_U), T_rz.indicator (fun p ↦ 2 * p.1) (r, z)) =
        2 * (1 - Real.cos ξ₀) * r ^ 2 := fun r hr ↦ by
    have hr_pos : 0 < r := lt_trans hR hr.1
    have hinner :
        (∫ z in Ioc 0 (R + H_U), T_rz.indicator (fun p ↦ 2 * p.1) (r, z)) =
          ∫ z in Ioc 0 (R + H_U),
            ({z | r * Real.cos ξ₀ ≤ z ∧ z ≤ r}).indicator (fun _ ↦ 2 * r) z := by
      refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ ?_
      by_cases hz : r * Real.cos ξ₀ ≤ z ∧ z ≤ r
      · rw [indicator_of_mem (s := T_rz) ⟨hz.1, hz.2, by dsimp [h]; nlinarith [hr.2]⟩,
          indicator_of_mem (s := {z | r * Real.cos ξ₀ ≤ z ∧ z ≤ r}) hz]
      · rw [indicator_of_notMem (s := T_rz) (fun hm ↦ hz ⟨hm.1, hm.2.1⟩),
          indicator_of_notMem (s := {z | r * Real.cos ξ₀ ≤ z ∧ z ≤ r}) hz]
    rw [hinner, integral_restrict_Ioc_indicator _
        (mul_le_of_le_one_right hr_pos.le (Real.cos_le_one ξ₀))
        (mul_nonneg hr_pos.le hcos_pos.le) hr.2,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [h1, setIntegral_congr_fun measurableSet_Ioc h2,
    ← intervalIntegral.integral_of_le (by linarith : R ≤ R + H_U),
    intervalIntegral.integral_const_mul, integral_pow, sphericalConeShellVolume_def]
  norm_num; ring

/-- For a 3D homogeneous Poisson point process of intensity $\lambda_{\rm P} \ge 0$, the
probability of observing $n$ candidate cluster heads inside the annular spherical-cone region
$\mathcal{V}$ equals `hpppCountPMF lam_P (sphericalConeShellVolume R H_U ξ₀) n`
(Section II-A, Eq. (1)). -/
theorem hppp_count_prob_sphericalConeShell {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 3))}
    {lam_P R H_U ξ₀ : ℝ} (hlam : 0 ≤ lam_P)
    (hR : 0 < R) (hHU : 0 < H_U) (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (ENNReal.ofReal lam_P • volume))
    (n : ℕ) :
    P.real {ω | N ω (sphericalConeShell R H_U ξ₀) = (n : ℝ≥0∞)} =
      hpppCountPMF lam_P (sphericalConeShellVolume R H_U ξ₀) n := by
  have hvol := volume_sphericalConeShell hR hHU hξ₀ hξπ2
  have hV_pos := sphericalConeShellVolume_pos hR.le hHU hξ₀ (by linarith [Real.pi_pos])
  rw [hppp_count_prob_eq_hpppCountPMF hlam hN (measurableSet_sphericalConeShell R H_U ξ₀)
    (hvol ▸ ENNReal.ofReal_ne_top) n, hvol, ENNReal.toReal_ofReal hV_pos.le]

/-! ### 2. Spherical-Coordinate Joint CDF, Joint PDF Derivative, and Distance Identity -/

/-- Joint CDF spherical-coordinate integral
$F_{l_k,\xi_k}(x, y) = \frac{1}{V} \int_0^{2\pi}\!\int_0^y\!\int_R^x r^2 \sin\xi\,dr\,d\xi\,d\theta
= \frac{2\pi(1-\cos y)(x^3 - R^3)}{3V}$ (Appendix II, Eq. (49)). -/
theorem fsoJointCDF_lk_xik_eq_integral (R H_U ξ₀ x y : ℝ) :
    (∫ _θ in (0 : ℝ)..(2 * Real.pi),
      ∫ ξ in (0 : ℝ)..y,
        ∫ r in R..x, r ^ 2 * Real.sin ξ) / sphericalConeShellVolume R H_U ξ₀ =
      2 * Real.pi * (1 - Real.cos y) * (x ^ 3 - R ^ 3) /
        (3 * sphericalConeShellVolume R H_U ξ₀) := by
  have hr : ∀ ξ : ℝ,
      (∫ r in R..x, r ^ 2 * Real.sin ξ) = ((x ^ 3 - R ^ 3) / 3) * Real.sin ξ := fun ξ ↦ by
    rw [intervalIntegral.integral_mul_const, integral_pow]; norm_num
  simp_rw [hr, intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero]
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Mixed partial derivative $\frac{\partial^2 F_{l_k,\xi_k}(x, y)}{\partial x \partial y} =
\frac{2\pi x^2 \sin y}{V}$ yielding the joint PDF $f_{l_k,\xi_k}(x, y)$ (Appendix II, Eq. (50)). -/
theorem fsoJointPDF_lk_xik_deriv {R V x y : ℝ} (hV : V ≠ 0) :
    HasDerivAt
      (fun x' ↦ deriv (fun y' ↦ 2 * Real.pi * (1 - Real.cos y') * (x' ^ 3 - R ^ 3) / (3 * V)) y)
      (2 * Real.pi * x ^ 2 * Real.sin y / V) x := by
  have hy : ∀ x' : ℝ,
      deriv (fun y' ↦ 2 * Real.pi * (1 - Real.cos y') * (x' ^ 3 - R ^ 3) / (3 * V)) y =
        2 * Real.pi * Real.sin y * (x' ^ 3 - R ^ 3) / (3 * V) := fun x' ↦ by
    have h1 : HasDerivAt (fun y' : ℝ ↦ 1 - Real.cos y') (Real.sin y) y := by
      simpa using (Real.hasDerivAt_cos y).const_sub (1 : ℝ)
    exact ((((h1.const_mul (2 * Real.pi)).mul_const (x' ^ 3 - R ^ 3)).div_const (3 * V))).deriv
  simp_rw [hy]
  have hx1 : HasDerivAt (fun x' : ℝ ↦ x' ^ 3 - R ^ 3) (3 * x ^ 2) x := by
    simpa using (hasDerivAt_pow 3 x).sub_const (R ^ 3)
  have hx2 := (hx1.const_mul (2 * Real.pi * Real.sin y)).div_const (3 * V)
  have hval : 2 * Real.pi * Real.sin y * (3 * x ^ 2) / (3 * V) =
      2 * Real.pi * x ^ 2 * Real.sin y / V := by field_simp [hV]
  rwa [hval] at hx2

/-- Euclidean law-of-cosines identity $d_k^2 = l_k^2 + L^2 - 2 l_k L \cos\xi_k$ relating the
3D position $x$ (with polar angle $\xi$ satisfying $x_2 = \|x\|\cos\xi$) to the satellite at
$(0, 0, L)$ (Appendix II, Eq. (51)). -/
theorem dist_satellite_sq_eq (x : EuclideanSpace ℝ (Fin 3)) (L ξ : ℝ)
    (hx2 : x 2 = ‖x‖ * Real.cos ξ) :
    dist x (EuclideanSpace.single 2 L) ^ 2 =
      ‖x‖ ^ 2 + L ^ 2 - 2 * ‖x‖ * L * Real.cos ξ := by
  have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply, Real.norm_eq_abs, sq_abs]
  norm_num; linear_combination -hsq - 2 * L * hx2

/-- Every point $x \in \mathcal{V}$ satisfies $H_{\rm S}^2 \le \mathrm{dist}(x, S)^2 \le
R^2 + L^2 - 2RL\cos\xi_0$ when $R + H_{\rm U} \le L\cos\xi_0$ (repaired Appendix II, Eq. (52)). -/
theorem fsoDistSq_mem_Icc_of_mem_shell {R H_U H_S ξ₀ : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ sphericalConeShell R H_U ξ₀) :
    (fsoMinDist H_S) ^ 2 ≤
        dist x (EuclideanSpace.single 2 (fsoAxisDistance R H_U H_S)) ^ 2 ∧
      dist x (EuclideanSpace.single 2 (fsoAxisDistance R H_U H_S)) ^ 2 ≤
        fsoTrueMaxDistSq R H_U H_S ξ₀ := by
  rw [mem_sphericalConeShell_iff] at hx
  set L : ℝ := fsoAxisDistance R H_U H_S
  have hL_eq : L = H_S + H_U + R := fsoAxisDistance_def R H_U H_S
  have hL_pos : 0 < L := by linarith
  have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
  have hd_eq : dist x (EuclideanSpace.single 2 L) ^ 2 = ‖x‖ ^ 2 + L ^ 2 - 2 * L * x 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply, Real.norm_eq_abs, sq_abs]
    norm_num; linarith [hsq]
  have hx2_le : x 2 ≤ ‖x‖ := by
    by_contra hlt; push Not at hlt; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), norm_nonneg x, hsq]
  rw [fsoMinDist_def, fsoTrueMaxDistSq_def, hd_eq]
  refine ⟨?_, ?_⟩
  · have := pow_le_pow_left₀ hHS.le (by linarith [hx.2.1] : H_S ≤ L - ‖x‖) 2; nlinarith
  · have h2 : (R ^ 2 + L ^ 2 - 2 * R * L * Real.cos ξ₀) -
        (‖x‖ ^ 2 + L ^ 2 - 2 * ‖x‖ * L * Real.cos ξ₀) =
        (‖x‖ - R) * (2 * L * Real.cos ξ₀ - (‖x‖ + R)) := by ring
    have h3 : 0 ≤ (‖x‖ - R) * (2 * L * Real.cos ξ₀ - (‖x‖ + R)) :=
      mul_nonneg (by linarith [hx.1]) (by linarith [hx.2.1, hcos, hHU])
    nlinarith [hx.2.2]

end Papers.arxiv_2010_12875
