module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Tian, Gaofeng Pan, Mustafa A. Kishk,
   and Mohamed-Slim Alouini, "Stochastic Analysis of Cooperative Satellite-UAV Communications",
   arXiv:2010.12875 (v2), https://arxiv.org/abs/2010.12875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2010_12875.Defs
public import Papers.arxiv_2010_12875.FsoDistSq
public import Papers.arxiv_2010_12875.FsoGeometry
public import Papers.arxiv_2010_12875.FsoLink
public import Papers.arxiv_2010_12875.FsoPointProcess

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Table I Joint Non-Vacuity Witness and Formalization Note Witnesses (`arXiv:2010.12875v2`)

Provides an unconditional joint parameter-satisfiability witness on Table I of
`arXiv:2010.12875v2` together with compiling, standard-Lean-axioms witnesses for five
modeling obstructions and local statement repairs documented in `README.md` for `single.tex`:

* `tableI_joint_params_witness`: simultaneous satisfiability of all geometric, FSO, and RF
  hypotheses on Table I parameters (`single.tex:709–729`).
* `prop1_indep_uniform_shell_violates_hardCore`: confirmation that exact pairwise independence
  cannot hold alongside hard-core repulsion (Proposition 1 `single.tex:236`, Appendix I
  `single.tex:1051`) on `sphericalConeShell 6376 50 (Real.pi / 800)` with `D_min = 2`.
* `lemma2_written_dMax_lt_true_tableI`, `lemma2_shell_point_exceeds_written_dMax_tableI`,
  `lemma2_written_pdf_integral_lt_one_tableI`: Table I counterexamples to Lemma 2's written
  upper support endpoint (`single.tex:246`, Eq. (8), and Appendix II `single.tex:1133`, Eq. (52)).
* `cor1_electrical_diversityOrder_ne_min_tableI`,
  `cor1_electrical_diversityOrder_exact_ne_min_tableI`: Table I discrepancies between
  electrical-SNR diversity order (for both `fsoAsympCovProb` and `fsoCovProbExact`) and
  Corollary 1's printed value (Theorem 2 `single.tex:358`, Eq. (18), and Corollary 1
  `single.tex:384`, Eq. (19)).
* `lemma6_bellFactorWritten_eq_add_one`: offset-by-one discrepancy in the Bell factor printed in
  Lemma 6 (`single.tex:544`, Eq. (35)), Theorem 4 (`single.tex:606`, Eq. (39)), and Theorem 5
  (`single.tex:656`, Eq. (44)).
* `lemma7_falling_ne_rising_pochhammer`: sign discrepancy in the Pochhammer product printed in
  Lemma 7 (`single.tex:568`, `(m)_q` at `single.tex:591`, Eq. (38)) and Appendix IV
  (`single.tex:1271`, Eq. (66)).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Interval Nat Real Topology

namespace Papers.arxiv_2010_12875

private lemma tableI_xi0_pos : (0 : ℝ) < Real.pi / 800 := by positivity

private lemma tableI_xi0_lt_pi_div_two : Real.pi / 800 < Real.pi / 2 := by
  linarith [Real.pi_pos]

private lemma tableI_cos_ge :
    1 - (1 / 200 : ℝ) ^ 2 / 2 ≤ Real.cos (Real.pi / 800) := by
  have hpi : Real.pi / 800 ≤ 1 / 200 := by linarith [Real.pi_lt_four]
  have hsq : (Real.pi / 800) ^ 2 ≤ (1 / 200 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hpi 2
  linarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi / 800)]

private lemma tableI_sin_le : Real.sin (Real.pi / 800) ≤ 1 / 200 := by
  have hsin := Real.sin_le tableI_xi0_pos.le
  linarith [Real.pi_lt_four]

private lemma tableI_sin_ge : (1 / 400 : ℝ) ≤ Real.sin (Real.pi / 800) := by
  have hneg_lo : -(Real.pi / 2) ≤ -(Real.pi / 800) := by linarith [Real.pi_pos]
  have hneg_hi : -(Real.pi / 800) ≤ 0 := by linarith [Real.pi_pos]
  have hbound := Real.sin_le_mul hneg_lo hneg_hi
  rw [Real.sin_neg] at hbound
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hrhs : 2 / Real.pi * -(Real.pi / 800) = -(1 / 400) := by
    field_simp
    ring
  linarith

private lemma tableI_cos_pos : 0 < Real.cos (Real.pi / 800) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], tableI_xi0_lt_pi_div_two⟩

/-- Joint non-vacuity witness on the Table I parameter values (`single.tex:709–729`,
`arXiv:2010.12875v2`): all geometric, FSO, and RF theorem hypotheses hold simultaneously under
Table I parameters (with decibel and dBm entries expressed in linear units). -/
theorem tableI_joint_params_witness :
    let R : ℝ := 6376
    let H_U : ℝ := 50
    let H_S : ℝ := 35761
    let ξ₀ : ℝ := Real.pi / 800
    let ω : ℝ := 11 / 10
    let α : ℝ := 4
    let β : ℝ := 19 / 10
    let D : ℝ := 1
    let D_min : ℝ := 2
    let D_max : ℝ := 20
    let m : ℕ := 5
    let Ω : ℝ := 1
    let α_r : ℝ := 2
    let ρ : ℝ := 7018
    let d_kj : ℝ := 1 / 2
    let lam_P : ℝ := 1 / 1000
    let P_S : ℝ := 10
    let N_F : ℝ := 1 / 10 ^ 13
    let η : ℝ := 1 / 2
    let A_0 : ℝ := 1 / 2
    let h_l : ℝ := 9 / 10
    let G_S : ℝ := 10 ^ 10
    let G_R : ℝ := 10 ^ 10
    let lam : ℝ := 1550 / 10 ^ 9
    let P_R : ℝ := 1
    let N_R : ℝ := 1 / 10 ^ 13
    let γ_th : ℝ := 1
    0 < R ∧ 0 < H_U ∧ 0 < H_S ∧ 0 < ξ₀ ∧ ξ₀ < Real.pi / 2 ∧
      R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀ ∧
      fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S ∧
      0 < ω ∧ 0 < α ∧ 0 < β ∧ ω ^ 2 ≠ α ∧ ω ^ 2 ≠ β ∧ α ≠ β ∧
      1 ≤ m ∧ 0 < Ω ∧ 0 < α_r ∧ 0 < D ∧ 0 < d_kj ∧ d_kj < D_min ∧
      D_min + 2 * d_kj < D_max ∧ rfShellVolume D_min D_max ≠ 0 ∧
      0 < maternHardCoreIntensity lam_P D_min ∧
      0 < lam_P ∧ 0 < ρ ∧ 0 < P_S ∧ 0 < N_F ∧ 0 < η ∧ 0 < A_0 ∧
      0 < h_l ∧ 0 < G_S ∧ 0 < G_R ∧ 0 < lam ∧ 0 < P_R ∧ 0 < N_R ∧ 0 < γ_th ∧
      d_kj ≤ D ∧ D < D_min ∧ D_min + 2 * D < D_max ∧
      0 < sphericalConeShellVolume R H_U ξ₀ ∧
      0 < fsoSnrScale P_S η G_S G_R lam N_F A_0 h_l α β := by
  dsimp only
  have hcos : (6376 : ℝ) + 50 ≤ fsoAxisDistance 6376 50 35761 * Real.cos (Real.pi / 800) := by
    rw [fsoAxisDistance_def]
    nlinarith [tableI_cos_ge]
  have hsin : fsoAxisDistance 6376 50 35761 * Real.sin (Real.pi / 800) ≤ 35761 := by
    rw [fsoAxisDistance_def]
    nlinarith [tableI_sin_le]
  have hvol_rf : rfShellVolume 2 20 ≠ 0 := by
    rw [rfShellVolume_def]
    positivity
  have hlamCH : 0 < maternHardCoreIntensity (1 / 1000) 2 :=
    maternHardCoreIntensity_pos (by norm_num) (by norm_num)
  have hvol_fso : 0 < sphericalConeShellVolume 6376 50 (Real.pi / 800) :=
    sphericalConeShellVolume_pos (by norm_num) (by norm_num) tableI_xi0_pos
      (by linarith [Real.pi_pos])
  have hscale : 0 < fsoSnrScale 10 (1 / 2) (10 ^ 10) (10 ^ 10) (1550 / 10 ^ 9)
      (1 / 10 ^ 13) (1 / 2) (9 / 10) 4 (19 / 10) := by
    rw [fsoSnrScale_def]
    positivity
  refine ⟨by norm_num, by norm_num, by norm_num, tableI_xi0_pos, tableI_xi0_lt_pi_div_two,
    hcos, hsin, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hvol_rf, hlamCH, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hvol_fso, hscale⟩

private lemma tableI_ball_subset_shell :
    Metric.ball (EuclideanSpace.single (2 : Fin 3) (6400 : ℝ)) 1 ⊆
      sphericalConeShell 6376 50 (Real.pi / 800) := by
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hdiff_sq : ‖y - EuclideanSpace.single (2 : Fin 3) (6400 : ℝ)‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg (y - EuclideanSpace.single (2 : Fin 3) (6400 : ℝ))]
  have hdiff_sum :
      (y 0) ^ 2 + (y 1) ^ 2 + (y 2 - 6400) ^ 2 < 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hdiff_sq
    simp only [PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply,
      Real.norm_eq_abs, sq_abs] at hdiff_sq
    norm_num at hdiff_sq
    linarith
  have hxy_sq : (y 0) ^ 2 + (y 1) ^ 2 < 1 := by nlinarith [sq_nonneg (y 2 - 6400)]
  have hz_lo : 6399 < y 2 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have hz_hi : y 2 < 6401 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have hy_sq : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hR_le : (6376 : ℝ) ≤ ‖y‖ := by
    have hsq : (6376 : ℝ) ^ 2 ≤ ‖y‖ ^ 2 := by
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    nlinarith [norm_nonneg y]
  have hU_ge : ‖y‖ ≤ 6376 + 50 := by
    have hsq : ‖y‖ ^ 2 ≤ (6376 + 50 : ℝ) ^ 2 := by nlinarith
    nlinarith [norm_nonneg y]
  have hcone : ‖y‖ * Real.cos (Real.pi / 800) ≤ y 2 := by
    have hs_ge : (1 / 400 : ℝ) ≤ Real.sin (Real.pi / 800) := tableI_sin_ge
    have hs_le : Real.sin (Real.pi / 800) ≤ 1 := Real.sin_le_one _
    have hcs : Real.cos (Real.pi / 800) ^ 2 = 1 - Real.sin (Real.pi / 800) ^ 2 :=
      Real.cos_sq' (Real.pi / 800)
    have hs2_ge : (1 / 400 : ℝ) ^ 2 ≤ Real.sin (Real.pi / 800) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hs_ge 2
    have h1ms2_le : 1 - Real.sin (Real.pi / 800) ^ 2 ≤ 1 := by nlinarith
    have h1ms2_nn : 0 ≤ 1 - Real.sin (Real.pi / 800) ^ 2 := by nlinarith
    have hcone_sq : (‖y‖ * Real.cos (Real.pi / 800)) ^ 2 ≤ (y 2) ^ 2 := by
      rw [mul_pow, hy_sq, hcs]
      have hterm1 : ((y 0) ^ 2 + (y 1) ^ 2) * (1 - Real.sin (Real.pi / 800) ^ 2) ≤ 1 := by
        nlinarith
      have hterm2 : (1 : ℝ) ≤ (y 2) ^ 2 * Real.sin (Real.pi / 800) ^ 2 := by
        nlinarith [show (6399 : ℝ) ^ 2 ≤ (y 2) ^ 2 by nlinarith]
      linarith
    nlinarith [mul_nonneg (norm_nonneg y) tableI_cos_pos.le]
  rw [mem_sphericalConeShell_iff]
  exact ⟨hR_le, hU_ge, hcone⟩

/-- Table I hard-core non-independence witness for Proposition 1 (`single.tex:236`, Appendix I
`single.tex:1051`, `arXiv:2010.12875v2`): on Table I's spherical-cone shell
`sphericalConeShell 6376 50 (π / 800)`
with hard-core radius `D_min = 2`, any two independent cluster-head positions `X₁, X₂` that are
uniformly distributed on the shell violate `2 ≤ dist (X₁ ω) (X₂ ω)` with positive probability, so
`P {ω | 2 ≤ dist (X₁ ω) (X₂ ω)} < 1`. -/
theorem prop1_indep_uniform_shell_violates_hardCore {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → EuclideanSpace ℝ (Fin 3)}
    (h_indep : ProbabilityTheory.IndepFun X₁ X₂ P)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hLaw₁ : ProbabilityTheory.HasLaw X₁
      ((volume (sphericalConeShell 6376 50 (Real.pi / 800)))⁻¹ •
        volume.restrict (sphericalConeShell 6376 50 (Real.pi / 800))) P)
    (hLaw₂ : ProbabilityTheory.HasLaw X₂
      ((volume (sphericalConeShell 6376 50 (Real.pi / 800)))⁻¹ •
        volume.restrict (sphericalConeShell 6376 50 (Real.pi / 800))) P) :
    P {ω | (2 : ℝ) ≤ dist (X₁ ω) (X₂ ω)} < 1 := by
  let V : Set (EuclideanSpace ℝ (Fin 3)) := sphericalConeShell 6376 50 (Real.pi / 800)
  let x₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 6400
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball x₀ ((2 : ℝ) / 2)
  have hB_eq : B = Metric.ball x₀ 1 := by simp only [B]; norm_num
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_sub : B ⊆ V := hB_eq ▸ tableI_ball_subset_shell
  have hvolV : volume V = ENNReal.ofReal (sphericalConeShellVolume 6376 50 (Real.pi / 800)) :=
    volume_sphericalConeShell (by norm_num) (by norm_num) tableI_xi0_pos tableI_xi0_lt_pi_div_two
  have hV_pos : 0 < sphericalConeShellVolume 6376 50 (Real.pi / 800) :=
    sphericalConeShellVolume_pos (by norm_num) (by norm_num) tableI_xi0_pos
      (by linarith [Real.pi_pos])
  have hvolB : volume B = ENNReal.ofReal ((4 / 3) * Real.pi * 1 ^ 3) := by
    rw [hB_eq, EuclideanSpace.volume_ball_fin_three]
    norm_num
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hpos_law :
      ∀ {X : Ω → EuclideanSpace ℝ (Fin 3)}, Measurable X →
        ProbabilityTheory.HasLaw X ((volume V)⁻¹ • volume.restrict V) P →
        0 < P.real {ω | X ω ∈ B} := by
    intro X hX hLaw
    have hP_eq : P {ω | X ω ∈ B} = (volume V)⁻¹ * volume B := by
      change P (X ⁻¹' B) = _
      rw [← Measure.map_apply hX hB_meas, hLaw.map_eq, smul_apply, smul_eq_mul,
        Measure.restrict_apply hB_meas, inter_eq_self_of_subset_left hB_sub]
    have hP_pos : 0 < P {ω | X ω ∈ B} := by
      rw [hP_eq, hvolV, hvolB]
      refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) ?_
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    exact ENNReal.toReal_pos hP_pos.ne' (measure_ne_top P _)
  exact not_indepFun_of_hardCore h_indep hX₁ hX₂
    ⟨x₀, hpos_law hX₁ hLaw₁, hpos_law hX₂ hLaw₂⟩

/-- Counterexample to Lemma 2's written upper support endpoint (`single.tex:246`, Appendix II
`single.tex:1133`,
`arXiv:2010.12875v2`): on Table I parameters, the printed squared distance
`(fsoMaxDist 6376 50 35761 (Real.pi / 800)) ^ 2` is strictly less than the true maximum squared
distance `fsoTrueMaxDistSq 6376 50 35761 (Real.pi / 800)`. -/
theorem lemma2_written_dMax_lt_true_tableI :
    (fsoMaxDist 6376 50 35761 (Real.pi / 800)) ^ 2 <
      fsoTrueMaxDistSq 6376 50 35761 (Real.pi / 800) := by
  have hw := tableI_joint_params_witness
  have hbounds := fso_geom_support_bounds (by norm_num) (by norm_num) (by norm_num)
    tableI_xi0_pos tableI_xi0_lt_pi_div_two hw.2.2.2.2.2.1
  rw [fsoTrueMaxDistSq_def]
  exact hbounds.2.2.2.2.2

/-- Explicit Table I geometric counterexample to Lemma 2 (`single.tex:246`, Appendix II
`single.tex:1133`,
`arXiv:2010.12875v2`): the inner-cap axial point `x = EuclideanSpace.single 2 6376` lies in
`sphericalConeShell 6376 50 (Real.pi / 800)`, yet its squared distance to the satellite
`EuclideanSpace.single 2 (fsoAxisDistance 6376 50 35761)` strictly exceeds the written upper
bound `(fsoMaxDist 6376 50 35761 (Real.pi / 800)) ^ 2`. -/
theorem lemma2_shell_point_exceeds_written_dMax_tableI :
    let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 6376
    x ∈ sphericalConeShell 6376 50 (Real.pi / 800) ∧
      (fsoMaxDist 6376 50 35761 (Real.pi / 800)) ^ 2 <
        dist x (EuclideanSpace.single 2 (fsoAxisDistance 6376 50 35761)) ^ 2 := by
  dsimp only
  let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 6376
  have hx_norm_sq : ‖x‖ ^ 2 = 6376 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [x, EuclideanSpace.single]
  have hx_norm : ‖x‖ = 6376 := by nlinarith [norm_nonneg x]
  have hx2 : x 2 = 6376 := by simp [x, EuclideanSpace.single]
  have hx_mem : x ∈ sphericalConeShell 6376 50 (Real.pi / 800) := by
    rw [mem_sphericalConeShell_iff, hx_norm, hx2]
    refine ⟨le_rfl, by norm_num, ?_⟩
    nlinarith [Real.cos_le_one (Real.pi / 800)]
  have hdist_sq :
      dist x (EuclideanSpace.single 2 (fsoAxisDistance 6376 50 35761)) ^ 2 = 35811 ^ 2 := by
    have hx_cos0 : x 2 = ‖x‖ * Real.cos 0 := by rw [hx2, hx_norm, Real.cos_zero, mul_one]
    rw [dist_satellite_sq_eq x (fsoAxisDistance 6376 50 35761) 0 hx_cos0,
      hx_norm, fsoAxisDistance_def, Real.cos_zero]
    norm_num
  have hw := tableI_joint_params_witness
  have hbounds := fso_geom_support_bounds (by norm_num) (by norm_num) (by norm_num)
    tableI_xi0_pos tableI_xi0_lt_pi_div_two hw.2.2.2.2.2.1
  have hdMax_eq := hbounds.2.2.2.2.1
  rw [fsoAxisDistance_def] at hdMax_eq
  have hcos_ge := tableI_cos_ge
  have hlt : (fsoMaxDist 6376 50 35761 (Real.pi / 800)) ^ 2 < 35811 ^ 2 := by
    rw [hdMax_eq]
    nlinarith
  exact ⟨hx_mem, hdist_sq ▸ hlt⟩

/-- Table I integral counterexample to Lemma 2 (`single.tex:246`, Appendix II `single.tex:1133`,
`arXiv:2010.12875v2`):
integrating the written density `fsoDistSqPDF` over the written interval `[d_min^2, d_max^2]`
yields total mass strictly less than `1`. -/
theorem lemma2_written_pdf_integral_lt_one_tableI :
    (∫ x in (fsoMinDist 35761) ^ 2..(fsoMaxDist 6376 50 35761 (Real.pi / 800)) ^ 2,
      fsoDistSqPDF 6376 50 35761 (Real.pi / 800) x) < 1 := by
  have hw := tableI_joint_params_witness
  exact integral_fsoDistSqPDF_written_lt_one (by norm_num) (by norm_num) (by norm_num)
    tableI_xi0_pos tableI_xi0_lt_pi_div_two hw.2.2.2.2.2.1 hw.2.2.2.2.2.2.1

/-- Table I discrepancy for Corollary 1 (Theorem 2 `single.tex:358`, Corollary 1 `single.tex:384`,
`arXiv:2010.12875v2`): with
respect to electrical SNR `P_S^2 / N_F` (`Ξ = C / √snr`), the diversity order of `fsoAsympCovProb`
under Table I parameters equals `(1 / 2) * (11 / 10) ^ 2`, which differs strictly from the value
`min ((11 / 10)^2, 4, 19 / 10) = (11 / 10)^2` stated in Corollary 1. -/
theorem cor1_electrical_diversityOrder_ne_min_tableI {M_f : ℕ} (hM : 1 ≤ M_f)
    {C γ_th : ℝ} (hC : 0 < C) (hγ : 0 < γ_th) :
    diversityOrder (fun snr ↦
        fsoAsympCovProb M_f 6376 50 35761 (Real.pi / 800)
          (C / Real.sqrt snr) (11 / 10) 4 (19 / 10) γ_th) = (1 / 2) * (11 / 10 : ℝ) ^ 2 ∧
      min ((11 / 10 : ℝ) ^ 2) (min (4 : ℝ) (19 / 10)) = (11 / 10 : ℝ) ^ 2 ∧
      diversityOrder (fun snr ↦
          fsoAsympCovProb M_f 6376 50 35761 (Real.pi / 800)
            (C / Real.sqrt snr) (11 / 10) 4 (19 / 10) γ_th) ≠
        min ((11 / 10 : ℝ) ^ 2) (min (4 : ℝ) (19 / 10)) := by
  have hw := tableI_joint_params_witness
  have hdiv := fsoDiversityOrder_electrical_eq hM (R := 6376) (H_U := 50) (H_S := 35761)
    (ξ₀ := Real.pi / 800) (C := C) (ω := 11 / 10) (α := 4) (β := 19 / 10) (γ_th := γ_th)
    (by norm_num) (by norm_num) (by norm_num) tableI_xi0_pos tableI_xi0_lt_pi_div_two
    hw.2.2.2.2.2.1 hw.2.2.2.2.2.2.1 hC (by norm_num) (by norm_num) (by norm_num) hγ
    (by norm_num) (by norm_num) (by norm_num)
  have hmin : min ((11 / 10 : ℝ) ^ 2) (min (4 : ℝ) (19 / 10)) = (11 / 10 : ℝ) ^ 2 := by
    norm_num
  refine ⟨?_, hmin, ?_⟩
  · rw [hdiv, hmin]
  · rw [hdiv, hmin]
    norm_num

/-- Table I discrepancy for Corollary 1 on the exact FSO coverage probability (Theorem 2
`single.tex:358`, Corollary 1 `single.tex:384`, `arXiv:2010.12875v2`): with respect to electrical
SNR `P_S^2 / N_F` (`Ξ = C / √snr`), the
diversity order of `fsoCovProbExact` under Table I parameters equals `(1 / 2) * (11 / 10) ^ 2`,
which differs strictly from `min ((11 / 10) ^ 2) (min 4 (19 / 10)) = (11 / 10) ^ 2`. -/
theorem cor1_electrical_diversityOrder_exact_ne_min_tableI
    {C γ_th : ℝ} (hC : 0 < C) (hγ : 0 < γ_th) :
    diversityOrder (fun snr ↦
        fsoCovProbExact 6376 50 35761 (Real.pi / 800)
          (C / Real.sqrt snr) (11 / 10) 4 (19 / 10) γ_th) = (1 / 2) * (11 / 10 : ℝ) ^ 2 ∧
      min ((11 / 10 : ℝ) ^ 2) (min (4 : ℝ) (19 / 10)) = (11 / 10 : ℝ) ^ 2 ∧
      diversityOrder (fun snr ↦
          fsoCovProbExact 6376 50 35761 (Real.pi / 800)
            (C / Real.sqrt snr) (11 / 10) 4 (19 / 10) γ_th) ≠
        min ((11 / 10 : ℝ) ^ 2) (min (4 : ℝ) (19 / 10)) := by
  have hw := tableI_joint_params_witness
  have hdiv := fsoDiversityOrder_exact_electrical_eq (R := 6376) (H_U := 50) (H_S := 35761)
    (ξ₀ := Real.pi / 800) (C := C) (ω := 11 / 10) (α := 4) (β := 19 / 10) (γ_th := γ_th)
    (by norm_num) (by norm_num) (by norm_num) tableI_xi0_pos tableI_xi0_lt_pi_div_two
    hw.2.2.2.2.2.1 hw.2.2.2.2.2.2.1 hC (by norm_num) (by norm_num) (by norm_num) hγ
    (by norm_num) (by norm_num) (by norm_num)
  have hmin : min ((11 / 10 : ℝ) ^ 2) (min (4 : ℝ) (19 / 10)) = (11 / 10 : ℝ) ^ 2 := by
    norm_num
  refine ⟨?_, hmin, ?_⟩
  · rw [hdiv, hmin]
  · rw [hdiv, hmin]
    norm_num

/-- Bell-polynomial offset discrepancy in Lemma 6 (`single.tex:544`), Theorem 4 (`single.tex:606`),
and Theorem 5 (`single.tex:656`, `arXiv:2010.12875v2`): for every `k ≥ 1`, the printed factor
`rfBellFactorWritten` equals `rfBellFactor + 1`, and hence differs from the true `k`-th
derivative factor `rfBellFactor`. -/
theorem lemma6_bellFactorWritten_eq_add_one
    (lam_CH : ℝ) (m : ℕ) (Ω s α_r D_min D_max d_kj : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    rfBellFactorWritten lam_CH m Ω s α_r D_min D_max d_kj k =
        rfBellFactor lam_CH m Ω s α_r D_min D_max d_kj k + 1 ∧
      rfBellFactorWritten lam_CH m Ω s α_r D_min D_max d_kj k ≠
        rfBellFactor lam_CH m Ω s α_r D_min D_max d_kj k := by
  have hk_ne : k ≠ 0 := Nat.ne_of_gt hk
  have hk_pos : 0 < k := hk
  have h1 : rfBellFactor lam_CH m Ω s α_r D_min D_max d_kj k =
      ∑ n ∈ Finset.Icc 1 k,
        expPartialBellPoly k n (rfInterfExponentDeriv lam_CH m Ω s α_r D_min D_max d_kj) := by
    rw [rfBellFactor_def]
    exact ite_eq_right_iff.mpr fun h ↦ (hk_ne h).elim
  have h2 : rfBellFactorWritten lam_CH m Ω s α_r D_min D_max d_kj k =
      1 + ∑ n ∈ Finset.Icc 1 k,
        expPartialBellPoly k n (rfInterfExponentDeriv lam_CH m Ω s α_r D_min D_max d_kj) := by
    rw [rfBellFactorWritten_def, ite_eq_left_iff.mpr fun h ↦ (h hk_pos).elim]
  have heq : rfBellFactorWritten lam_CH m Ω s α_r D_min D_max d_kj k =
      rfBellFactor lam_CH m Ω s α_r D_min D_max d_kj k + 1 := by
    rw [h1, h2, add_comm]
  exact ⟨heq, by linarith⟩

private lemma iteratedDeriv_zpow_neg (m : ℕ) {s : ℝ} (hs : s ≠ 0) (k : ℕ) :
    iteratedDeriv k (fun u : ℝ ↦ u ^ (-(m : ℤ))) s =
      (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (m : ℝ) * s ^ (-(m : ℤ) - (k : ℤ)) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    have hnhd : iteratedDeriv k (fun u : ℝ ↦ u ^ (-(m : ℤ))) =ᶠ[𝓝 s]
        fun u : ℝ ↦ (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (m : ℝ) *
          u ^ (-(m : ℤ) - (k : ℤ)) := by
      filter_upwards [isOpen_ne.mem_nhds hs] with u hu
      exact ih hu
    have hd : HasDerivAt
        (fun u : ℝ ↦ (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (m : ℝ) *
          u ^ (-(m : ℤ) - (k : ℤ)))
        ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (m : ℝ) *
          (((-(m : ℤ) - (k : ℤ) : ℤ) : ℝ) * s ^ (-(m : ℤ) - (k : ℤ) - 1))) s :=
      (hasDerivAt_zpow (-(m : ℤ) - (k : ℤ)) s (Or.inl hs)).const_mul _
    rw [iteratedDeriv_succ, hnhd.deriv_eq, hd.deriv, ascPochhammer_succ_eval, pow_succ,
      show -(m : ℤ) - (k : ℤ) - 1 = -(m : ℤ) - ((k + 1 : ℕ) : ℤ) by push_cast; ring]
    push_cast
    ring

/-- Pochhammer sign discrepancy in Lemma 7 (`single.tex:591`) and Appendix IV (`single.tex:1271`,
`arXiv:2010.12875v2`): for `m = 5` (Table I) and `q = 2`, the printed falling product equals `20`,
whereas the rising Pochhammer symbol `(ascPochhammer ℝ 2).eval 5` equals `30`, matching
`iteratedDeriv 2 (fun s : ℝ ↦ s ^ (-(5 : ℤ))) 1 = 30 ≠ 20`. -/
theorem lemma7_falling_ne_rising_pochhammer :
    (∏ k ∈ Finset.range 2, ((5 : ℝ) - (k : ℝ))) = 20 ∧
      (ascPochhammer ℝ 2).eval (5 : ℝ) = 30 ∧
      iteratedDeriv 2 (fun s : ℝ ↦ s ^ (-(5 : ℤ))) 1 = 30 ∧
      iteratedDeriv 2 (fun s : ℝ ↦ s ^ (-(5 : ℤ))) 1 ≠ 20 := by
  have hfall : (∏ k ∈ Finset.range 2, ((5 : ℝ) - (k : ℝ))) = 20 := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  have hrise : (ascPochhammer ℝ 2).eval (5 : ℝ) = 30 := by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one]
    norm_num
  have hderiv : iteratedDeriv 2 (fun s : ℝ ↦ s ^ (-(5 : ℤ))) 1 = 30 := by
    have hfun : (fun s : ℝ ↦ s ^ (-(5 : ℤ))) = fun u : ℝ ↦ u ^ (-((5 : ℕ) : ℤ)) := rfl
    rw [hfun, iteratedDeriv_zpow_neg 5 one_ne_zero 2]
    norm_num [hrise]
  exact ⟨hfall, hrise, hderiv, by linarith⟩

end Papers.arxiv_2010_12875
