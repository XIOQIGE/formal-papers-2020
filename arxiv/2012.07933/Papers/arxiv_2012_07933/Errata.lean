module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Jiawei Zhang, "Online
   Resource Allocation with Stochastic Resource Consumption", arXiv:2012.07933v2,
   https://arxiv.org/abs/2012.07933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2012_07933.Problem
public import Papers.arxiv_2012_07933.Regularity
public import Papers.arxiv_2012_07933.Thresholds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Exponential
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density

/-!
# Boundary-Condition Counterexamples

This module constructs genuine, fully verified counterexamples on standard probability spaces and
`FiniteRewardModel` instances satisfying all standing hypotheses of Jiang and Zhang
(`arXiv:2012.07933v2`) to document two missing boundary conditions in the paper:

1. **Exponential counterexample (`expOneMeasure`, `expOneModel`)**: The unit-rate exponential
   distribution `Exp(1)` satisfies Assumption 2 (`IsTypicalClass`) on
   `(0, 1]` (indeed on `(0, 3]`), with `w ↦ w^3 exp(-w)` strictly decreasing on `(3, ∞)`. When
   the threshold `μ` exceeds `\bar{\omega}` (e.g. `c` close to `1` so `μ > 3`), `c ↦ 1 / μ(c)` is
   strictly concave rather than convex, refuting the unguarded statements of Lemma 5 and Lemma 8,
   and the second-order sensitivity bound (15) of Lemma 6 fails for every `M : ℝ`.
2. **Shifted bump counterexample (`bumpMeasure`, `bumpModel`)**: A compactly supported probability
   distribution with globally continuous density supported on `[1, 2]` satisfies Assumption 2
   (`IsTypicalClass`) with `\bar{\omega} = 1 / 2`, `λ = 1 / 2`, `γ₁ = 3 / 2`,
   and `γ₂ = 2`, as well as Assumption 1 and Assumption 3, yet
   `F(\bar{\omega}) = 0` and `∫₀^{\bar{\omega}} u dF(u) = 0`. Consequently, the horizon constants
   `K_i` in (18) and `\hat{K}` in (31) divide by zero, and for initial
   capacity `c = 1 / 2 > 0` we have `𝔼[V^{off}(I)] = 0` for all `T : ℕ`, refuting the unguarded
   asymptotic lower bounds of Theorem 2 and Theorem 5 when `0 < F_i(\bar{\omega})` is omitted.

## Main declarations

* `expOneDensity`, `expOneMeasure`, `isTypicalClass_expOne`, `intSize_expOneMeasure`: unit-rate
  exponential law, its CDF, regularity proof, and closed-form truncated first moment.
* `expOneModel`, `expOne_inv_threshold_strictly_concave_witness`,
  `not_unguarded_lemma5_lemma8_expOne`, `not_unguarded_lemma6_expOne`, `exp1Counterexample`:
  refutations of unguarded Lemmas 5, 6, and 8 when thresholds exceed `\bar{\omega}`.
* `bumpDensity`, `bumpMeasure`, `isTypicalClass_bump`, `cdf_bumpMeasure_half`,
  `intSize_bumpMeasure_half`: globally continuous density supported on `[1, 2]` satisfying
  `IsTypicalClass` with `\bar{\omega} = 1 / 2`.
* `bumpModel`, `expectedOfflineVal_bumpModel_eq_zero`,
  `not_omega_expectedOfflineVal_bumpModel`, `shiftedBumpCounterexample`: refutations of unguarded
  Theorems 2 and 5 and well-definedness of `K_i` and `\hat{K}` when `cdf μ ωbar = 0`.

## Source correspondence

* Section 3.2, Assumption 2, Lemma 5, Lemma 6, equation (15), equation (18), Theorem 2
  (`arXiv:2012.07933v2`).
* Section 4, Theorem 4, equation (31), Theorem 5, Lemma 8 (`arXiv:2012.07933v2`).

## Formalization Notes

Both counterexamples document genuine missing boundary hypotheses (`μ ≤ \bar{\omega}` in
Lemmas 5, 6, and 8, and `0 < F_i(\bar{\omega})` in (18), (31), Theorems 2 and 5) in
`arXiv:2012.07933v2`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2012_07933

/-! ### Counterexample 1: Unit-rate exponential law -/

/-- Density of the unit-rate exponential distribution on `(0, ∞)`, vanishing on `(-∞, 0]`. -/
@[expose] noncomputable def expOneDensity (x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-x) else 0

/-- Unfolding lemma for `expOneDensity`. -/
theorem expOneDensity_def (x : ℝ) :
    expOneDensity x = if 0 < x then Real.exp (-x) else 0 := (rfl)

/-- `expOneDensity` is nonnegative everywhere. -/
theorem expOneDensity_nonneg (x : ℝ) : 0 ≤ expOneDensity x := by
  rw [expOneDensity_def]
  split_ifs
  · exact (Real.exp_pos (-x)).le
  · exact le_rfl

/-- `expOneDensity` is continuous on `(0, ∞)`. -/
theorem continuousOn_expOneDensity_Ioi : ContinuousOn expOneDensity (Set.Ioi 0) := by
  refine (Real.continuous_exp.comp continuous_neg).continuousOn.congr fun x hx ↦ ?_
  rw [expOneDensity_def, ite_eq_left (Set.mem_Ioi.mp hx)]
  rfl

/-- Unit-rate exponential probability measure on `ℝ` defined via Lebesgue density
`expOneDensity`. -/
noncomputable def expOneMeasure : Measure ℝ :=
  volume.withDensity (fun x ↦ if 0 < x then ENNReal.ofReal (Real.exp (-x)) else 0)

/-- Unfolding lemma for `expOneMeasure`. -/
theorem expOneMeasure_def :
    expOneMeasure =
      volume.withDensity (fun x ↦ if 0 < x then ENNReal.ofReal (Real.exp (-x)) else 0) := (rfl)

private lemma expOneMeasure_eq_withDensity_ofReal :
    expOneMeasure = volume.withDensity (fun x ↦ ENNReal.ofReal (expOneDensity x)) := by
  rw [expOneMeasure_def]
  congr 1
  ext x
  rw [expOneDensity_def]
  split_ifs <;> simp

private lemma expOneMeasure_eq_expMeasure :
    expOneMeasure = ProbabilityTheory.expMeasure 1 := by
  rw [expOneMeasure_def]
  change volume.withDensity (fun x ↦ if 0 < x then ENNReal.ofReal (Real.exp (-x)) else 0) =
    volume.withDensity (ProbabilityTheory.exponentialPDF 1)
  refine withDensity_congr_ae ?_
  have hae : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by
    rw [ae_iff]
    simp
  filter_upwards [hae] with x hx
  rw [ProbabilityTheory.exponentialPDF_eq]
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hn0 : ¬ (0 : ℝ) < x := not_lt.mpr hlt.le
    have hnl : ¬ (0 : ℝ) ≤ x := not_le.mpr hlt
    simp [hn0, hnl]
  · simp [hgt, hgt.le]

/-- `expOneMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureExpOneMeasure : IsProbabilityMeasure expOneMeasure := by
  rw [expOneMeasure_eq_expMeasure]
  exact ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one

/-- `expOneMeasure` assigns zero mass to `(-∞, 0]`. -/
theorem expOneMeasure_nonpos_zero : expOneMeasure (Set.Iic 0) = 0 := by
  rw [expOneMeasure_def, withDensity_apply _ measurableSet_Iic]
  have hzero : ∫⁻ x in Set.Iic (0 : ℝ),
      (if 0 < x then ENNReal.ofReal (Real.exp (-x)) else 0) ∂volume =
      ∫⁻ _x in Set.Iic (0 : ℝ), 0 ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
    exact ite_eq_right (not_lt.mpr hx)
  rw [hzero, lintegral_zero]

/-- Explicit closed-form CDF of `expOneMeasure`. -/
theorem cdf_expOneMeasure (x : ℝ) :
    ProbabilityTheory.cdf expOneMeasure x = if x ≤ 0 then 0 else 1 - Real.exp (-x) := by
  rw [expOneMeasure_eq_expMeasure, ProbabilityTheory.cdf_expMeasure_eq zero_lt_one x]
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have h1 : ¬ (0 : ℝ) ≤ x := not_le.mpr hlt
    simp [h1, hlt.le]
  · simp
  · have h1 : ¬ x ≤ (0 : ℝ) := not_le.mpr hgt
    simp [hgt.le, h1]

/-- The cumulative distribution function of `expOneMeasure` is continuous on `ℝ`. -/
theorem continuous_cdf_expOneMeasure : Continuous (ProbabilityTheory.cdf expOneMeasure) := by
  have hfun : ⇑(ProbabilityTheory.cdf expOneMeasure) =
      fun x : ℝ ↦ max 0 (1 - Real.exp (-x)) := by
    ext x
    rw [cdf_expOneMeasure]
    split_ifs with hx
    · have hle : 1 - Real.exp (-x) ≤ 0 := by
        have : 1 ≤ Real.exp (-x) := Real.one_le_exp (neg_nonneg.mpr hx)
        linarith
      exact (max_eq_left hle).symm
    · have hpos : 0 < x := lt_of_not_ge hx
      have hge : 0 ≤ 1 - Real.exp (-x) := by
        have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos.le)
        linarith
      exact (max_eq_right hge).symm
  rw [hfun]
  exact continuous_const.max (continuous_const.sub (Real.continuous_exp.comp continuous_neg))

/-- `expOneMeasure` satisfies `IsTypicalClass` with `ωbar = 1`, `lam = 1 / 2`, `gam1 = 3 / 2`,
and `gam2 = 3`. -/
theorem isTypicalClass_expOne :
    IsTypicalClass expOneMeasure expOneDensity 1 (1 / 2) (3 / 2) 3 where
  ωbar_pos := zero_lt_one
  lam_pos := by norm_num
  lam_lt_one := by norm_num
  one_lt_gam1 := by norm_num
  gam1_lt_gam2 := by norm_num
  prob := instIsProbabilityMeasureExpOneMeasure
  nonpos_zero := expOneMeasure_nonpos_zero
  cdf_continuous := continuous_cdf_expOneMeasure
  density_nonneg w _ := expOneDensity_nonneg w
  density_continuousOn :=
    continuousOn_expOneDensity_Ioi.mono fun _ hw ↦ hw.1
  withDensity_eq := by rw [expOneMeasure_eq_withDensity_ofReal]
  behavior_at_zero w hw := by
    rw [cdf_expOneMeasure w, cdf_expOneMeasure (1 / 2 * w)]
    have hnw : ¬ w ≤ 0 := not_le.mpr hw.1
    have hnhw : ¬ (1 / 2 * w ≤ 0) := not_le.mpr (by linarith [hw.1])
    simp only [hnw, hnhw, ↓reduceIte]
    set x : ℝ := 1 / 2 * w
    have hx_pos : 0 < x := by dsimp [x]; linarith [hw.1]
    have hx_lt : x < 1 / 2 := by dsimp [x]; linarith [hw.2]
    have hw_eq : -w = -(2 * x) := by dsimp [x]; ring
    have hexp_sq : Real.exp (-w) = (Real.exp (-x)) ^ 2 := by
      rw [hw_eq, show -(2 * x) = ((2 : ℕ) : ℝ) * (-x) by norm_num, Real.exp_nat_mul]
    have hfactor : 1 - Real.exp (-w) = (1 + Real.exp (-x)) * (1 - Real.exp (-x)) := by
      rw [hexp_sq]; ring
    have hcdfx_nonneg : 0 ≤ 1 - Real.exp (-x) := by
      have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx_pos.le)
      linarith
    have hlower : 3 / 2 ≤ 1 + Real.exp (-x) := by
      have hexp_lb : 1 - x ≤ Real.exp (-x) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
      linarith
    have hupper : 1 + Real.exp (-x) ≤ 3 := by
      have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx_pos.le)
      linarith
    rw [hfactor]
    exact ⟨mul_le_mul_of_nonneg_right hlower hcdfx_nonneg,
      mul_le_mul_of_nonneg_right hupper hcdfx_nonneg⟩
  cube_mul_density_mono := by
    let g : ℝ → ℝ := fun w ↦ w ^ 3 * Real.exp (-w)
    let g' : ℝ → ℝ := fun w ↦ w ^ 2 * (3 - w) * Real.exp (-w)
    have hmono : MonotoneOn g (Set.Ioo 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Ioo 0 1) ?_ ?_ ?_
      · exact ((continuous_pow 3).mul (Real.continuous_exp.comp continuous_neg)).continuousOn
      · intro w hw
        rw [interior_Ioo] at hw
        have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * w ^ 2) w := by
          simpa using hasDerivAt_pow 3 w
        have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-w)) w := by
          simpa using (hasDerivAt_neg w).exp
        have hd : HasDerivAt g (g' w) w := by
          convert hd1.mul hd2 using 1
          dsimp [g']
          ring
        exact hd.hasDerivWithinAt
      · intro w hw
        rw [interior_Ioo] at hw
        dsimp [g']
        have hw3 : 0 ≤ 3 - w := by linarith [hw.2]
        exact mul_nonneg (mul_nonneg (sq_nonneg w) hw3) (Real.exp_pos (-w)).le
    refine hmono.congr fun w hw ↦ ?_
    rw [expOneDensity_def, ite_eq_left hw.1]

/-- Exact formula for the truncated first moment `intSize expOneMeasure μ` when `0 ≤ μ`. -/
theorem intSize_expOneMeasure {μ : ℝ} (hμ : 0 ≤ μ) :
    intSize expOneMeasure μ = 1 - (μ + 1) * Real.exp (-μ) := by
  rw [intSize_def, expOneMeasure_eq_withDensity_ofReal]
  have hrestr :
      (volume.withDensity (fun x ↦ ENNReal.ofReal (expOneDensity x))).restrict (Set.Ioc 0 μ) =
        (volume.restrict (Set.Ioc 0 μ)).withDensity (fun x ↦ ENNReal.ofReal (expOneDensity x)) :=
    restrict_withDensity measurableSet_Ioc _
  have hf_meas : AEMeasurable expOneDensity (volume.restrict (Set.Ioc 0 μ)) :=
    (continuousOn_expOneDensity_Ioi.mono Set.Ioc_subset_Ioi_self).aemeasurable measurableSet_Ioc
  have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 μ)] expOneDensity :=
    ae_of_all _ expOneDensity_nonneg
  rw [hrestr, TauCeti.Probability.integral_withDensity_ofReal hf_meas hf_nn]
  have hcongr :
      ∫ x in Set.Ioc 0 μ, expOneDensity x • x ∂volume =
        ∫ x in Set.Ioc 0 μ, x * Real.exp (-x) ∂volume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [smul_eq_mul, expOneDensity_def, ite_eq_left hx.1, mul_comm]
  rw [hcongr, ← intervalIntegral.integral_of_le hμ]
  let F : ℝ → ℝ := fun u ↦ -(u + 1) * Real.exp (-u)
  have hcont : Continuous (fun u : ℝ ↦ u * Real.exp (-u)) :=
    continuous_id.mul (Real.continuous_exp.comp continuous_neg)
  have hderiv : ∀ u ∈ Set.uIcc 0 μ, HasDerivAt F (u * Real.exp (-u)) u := by
    intro u _
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(t + 1)) (-1) u :=
      ((hasDerivAt_id u).add_const 1).neg
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
      convert (hasDerivAt_neg u).exp using 1
      ring
    convert hd1.mul hd2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 μ)]
  dsimp [F]
  norm_num
  ring

/-- `intSize expOneMeasure` is strictly increasing on `[0, ∞)`. -/
theorem intSize_expOneMeasure_strictMono :
    StrictMonoOn (intSize expOneMeasure) (Set.Ici 0) := by
  intro a ha b hb hab
  refine lt_of_le_of_ne (intSize_mono expOneMeasure hab.le) ?_
  intro heq
  have hcdf := (intSize_eq_intSize_iff_cdf_eq expOneMeasure ha hab.le).mp heq
  rw [cdf_expOneMeasure a, cdf_expOneMeasure b] at hcdf
  have hnb : ¬ b ≤ 0 := not_le.mpr (lt_of_le_of_lt ha hab)
  rw [ite_eq_right hnb] at hcdf
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [le_rfl, ↓reduceIte] at hcdf
    have hexp : Real.exp (-b) = 1 := by linarith
    have hb0 : -b = 0 := Real.exp_injective (hexp.trans Real.exp_zero.symm)
    linarith
  · have hna : ¬ a ≤ 0 := not_le.mpr ha_pos
    rw [ite_eq_right hna] at hcdf
    have hexp : Real.exp (-a) = Real.exp (-b) := by linarith
    have hab_eq : -a = -b := Real.exp_injective hexp
    linarith

/-- Exact inversion of `thresholdFun expOneMeasure` at any `intSize expOneMeasure μ` with `μ ≥ 0`.
-/
theorem toReal_thresholdFun_expOneMeasure_intSize {μ : ℝ} (hμ : 0 ≤ μ) :
    (thresholdFun expOneMeasure (intSize expOneMeasure μ)).toReal = μ := by
  have hle : thresholdFun expOneMeasure (intSize expOneMeasure μ) ≤ ENNReal.ofReal μ :=
    thresholdFun_le_of_le_intSize expOneMeasure hμ le_rfl
  have htop : thresholdFun expOneMeasure (intSize expOneMeasure μ) < ⊤ :=
    hle.trans_lt ENNReal.ofReal_lt_top
  have heq :
      intSize expOneMeasure (thresholdFun expOneMeasure (intSize expOneMeasure μ)).toReal =
        intSize expOneMeasure μ :=
    intSize_thresholdFun_eq expOneMeasure continuous_cdf_expOneMeasure
      (intSize_nonneg expOneMeasure μ) htop
  exact intSize_expOneMeasure_strictMono.injOn ENNReal.toReal_nonneg hμ heq

private lemma toReal_thresholdFun_expOneMeasure_lt {y μ : ℝ} (hy : 0 ≤ y) (hμ : 0 ≤ μ)
    (hlt : y < intSize expOneMeasure μ) :
    (thresholdFun expOneMeasure y).toReal < μ := by
  have htop : thresholdFun expOneMeasure y < ⊤ :=
    thresholdFun_lt_top_of_lt_intSize expOneMeasure hμ hlt
  have heq : intSize expOneMeasure (thresholdFun expOneMeasure y).toReal = y :=
    intSize_thresholdFun_eq expOneMeasure continuous_cdf_expOneMeasure hy htop
  by_contra hge
  push Not at hge
  have hmono := intSize_mono expOneMeasure hge
  linarith

private lemma toReal_thresholdFun_expOneMeasure_pos {y : ℝ} (hy : 0 < y)
    (hlt : ∃ μ ≥ 0, y < intSize expOneMeasure μ) :
    0 < (thresholdFun expOneMeasure y).toReal := by
  rcases hlt with ⟨μ, hμ, hμy⟩
  have htop : thresholdFun expOneMeasure y < ⊤ :=
    thresholdFun_lt_top_of_lt_intSize expOneMeasure hμ hμy
  have heq : intSize expOneMeasure (thresholdFun expOneMeasure y).toReal = y :=
    intSize_thresholdFun_eq expOneMeasure continuous_cdf_expOneMeasure hy.le htop
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (thresholdFun expOneMeasure y).toReal) with
    h0 | hpos
  · rw [← h0, intSize_of_nonpos expOneMeasure le_rfl] at heq
    linarith
  · exact hpos

/-- Single-resource, single-reward `FiniteRewardModel 1 1` with unit weight and `Exp(1)` size law.
-/
noncomputable def expOneModel : FiniteRewardModel 1 1 where
  p _ := 1
  r _ _ := 1
  b _ _ := 1
  sizeLaw _ := expOneMeasure
  p_nonneg _ := zero_le_one
  p_sum_eq_one := by simp
  r_nonneg _ _ := zero_le_one
  r_inj _ _ _ := Subsingleton.elim _ _
  b_pos _ _ := zero_lt_one
  sizeLaw_prob _ := instIsProbabilityMeasureExpOneMeasure
  sizeLaw_pos _ := expOneMeasure_nonpos_zero
  cdf_continuous _ := continuous_cdf_expOneMeasure

/-- Unfolding lemma for `expOneModel`. -/
theorem expOneModel_def :
    expOneModel =
      ({ p := fun _ ↦ 1
         r := fun _ _ ↦ 1
         b := fun _ _ ↦ 1
         sizeLaw := fun _ ↦ expOneMeasure
         p_nonneg := fun _ ↦ zero_le_one
         p_sum_eq_one := by simp
         r_nonneg := fun _ _ ↦ zero_le_one
         r_inj := fun _ _ _ ↦ Subsingleton.elim _ _
         b_pos := fun _ _ ↦ zero_lt_one
         sizeLaw_prob := fun _ ↦ instIsProbabilityMeasureExpOneMeasure
         sizeLaw_pos := fun _ ↦ expOneMeasure_nonpos_zero
         cdf_continuous := fun _ ↦ continuous_cdf_expOneMeasure } : FiniteRewardModel 1 1) :=
  (rfl)

/-- `expOneModel` satisfies resource independence with unit reward. -/
theorem isResourceIndep_expOneModel : IsResourceIndep expOneModel (fun _ ↦ 1) :=
  (isResourceIndep_iff _ _).mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The size distribution of `expOneModel` satisfies `IsTypicalClass` on `(0, 1]`. -/
theorem isTypicalClass_expOneModel :
    IsTypicalClass (expOneModel.sizeLaw 0) expOneDensity 1 (1 / 2) (3 / 2) 3 :=
  isTypicalClass_expOne

private lemma exp_six_fifths_lt : Real.exp (6 / 5) < 3.4 := by
  have hneg : 4 / 5 ≤ Real.exp (-(1 / 5 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
  have h15 : Real.exp (1 / 5) ≤ 5 / 4 := by
    rw [Real.exp_neg] at hneg
    have hexp_pos : 0 < Real.exp (1 / 5) := Real.exp_pos _
    nlinarith [mul_inv_cancel₀ hexp_pos.ne']
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hmul1 : Real.exp 1 * Real.exp (1 / 5) ≤ Real.exp 1 * (5 / 4) :=
    mul_le_mul_of_nonneg_left h15 (Real.exp_pos 1).le
  have hmul2 : Real.exp 1 * (5 / 4) < 2.72 * (5 / 4) := by linarith
  calc
    Real.exp (6 / 5) = Real.exp (1 + 1 / 5) := by norm_num
    _ = Real.exp 1 * Real.exp (1 / 5) := Real.exp_add 1 (1 / 5)
    _ < 2.72 * (5 / 4) := hmul1.trans_lt hmul2
    _ = 3.4 := by norm_num

private lemma expOne_midpoint_ineq :
    1 - (5 * Real.exp (-4) + 7 * Real.exp (-6)) / 2 < intSize expOneMeasure (24 / 5) := by
  rw [intSize_expOneMeasure (by norm_num)]
  have h1_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2_gt : (7.29 : ℝ) < Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    rw [this]
    nlinarith
  have h65 : Real.exp (6 / 5) < 3.4 := exp_six_fifths_lt
  have hscaled : (58 / 5 : ℝ) * Real.exp (6 / 5) < 5 * Real.exp 2 + 7 := by linarith
  have hmul := mul_lt_mul_of_pos_right hscaled (show (0 : ℝ) < Real.exp (-6) / 2 by positivity)
  have hlhs_eq :
      (58 / 5 : ℝ) * Real.exp (6 / 5) * (Real.exp (-6) / 2) =
        (24 / 5 + 1) * Real.exp (-(24 / 5)) := by
    calc
      (58 / 5 : ℝ) * Real.exp (6 / 5) * (Real.exp (-6) / 2)
          = (29 / 5 : ℝ) * (Real.exp (6 / 5) * Real.exp (-6)) := by ring
      _ = (24 / 5 + 1) * Real.exp (6 / 5 + -6) := by rw [← Real.exp_add]; ring
      _ = (24 / 5 + 1) * Real.exp (-(24 / 5)) := by norm_num
  have hrhs_eq :
      (5 * Real.exp 2 + 7) * (Real.exp (-6) / 2) = (5 * Real.exp (-4) + 7 * Real.exp (-6)) / 2 := by
    calc
      (5 * Real.exp 2 + 7) * (Real.exp (-6) / 2)
          = (5 * (Real.exp 2 * Real.exp (-6)) + 7 * Real.exp (-6)) / 2 := by ring
      _ = (5 * Real.exp (2 + -6) + 7 * Real.exp (-6)) / 2 := by rw [← Real.exp_add]
      _ = (5 * Real.exp (-4) + 7 * Real.exp (-6)) / 2 := by norm_num
  rw [hlhs_eq, hrhs_eq] at hmul
  linarith

/-- Explicit midpoint counterexample showing that `c ↦ (thresholdFun expOneMeasure c).toReal⁻¹`
is strictly concave between `c₁ = 1 - 5 exp(-4)` and `c₂ = 1 - 7 exp(-6)` (with thresholds `4` and
`6` above `ωbar = 1`). -/
theorem expOne_inv_threshold_strictly_concave_witness :
    let c₁ : ℝ := 1 - 5 * Real.exp (-4)
    let c₂ : ℝ := 1 - 7 * Real.exp (-6)
    let cMid : ℝ := (1 / 2 : ℝ) * c₁ + (1 / 2 : ℝ) * c₂
    0 < c₁ ∧ c₁ < c₂ ∧ c₂ < 1 ∧
      (thresholdFun expOneMeasure c₁).toReal = 4 ∧
      (thresholdFun expOneMeasure c₂).toReal = 6 ∧
      0 < (thresholdFun expOneMeasure cMid).toReal ∧
      (1 / 2 : ℝ) * (thresholdFun expOneMeasure c₁).toReal⁻¹ +
          (1 / 2 : ℝ) * (thresholdFun expOneMeasure c₂).toReal⁻¹ <
        (thresholdFun expOneMeasure cMid).toReal⁻¹ := by
  intro c₁ c₂ cMid
  have hc₁_eq : intSize expOneMeasure 4 = c₁ := by
    rw [intSize_expOneMeasure (by norm_num)]
    dsimp [c₁]
    norm_num
  have hc₂_eq : intSize expOneMeasure 6 = c₂ := by
    rw [intSize_expOneMeasure (by norm_num)]
    dsimp [c₂]
    norm_num
  have hc₁_pos : 0 < c₁ := by
    rw [← hc₁_eq]
    have h4 : (4 : ℝ) + 1 < Real.exp 4 := by
      have := Real.add_one_lt_exp (show (4 : ℝ) ≠ 0 by norm_num)
      linarith
    rw [intSize_expOneMeasure (by norm_num)]
    have hexp_pos : 0 < Real.exp (-4) := Real.exp_pos _
    have hmul : (4 + 1) * Real.exp (-4) < Real.exp 4 * Real.exp (-4) :=
      mul_lt_mul_of_pos_right h4 hexp_pos
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have hc₁_lt_c₂ : c₁ < c₂ := by
    rw [← hc₁_eq, ← hc₂_eq]
    exact intSize_expOneMeasure_strictMono (by norm_num) (by norm_num) (by norm_num)
  have hc₂_lt_one : c₂ < 1 := by
    dsimp [c₂]
    linarith [Real.exp_pos (-6)]
  have hμ₁ : (thresholdFun expOneMeasure c₁).toReal = 4 := by
    rw [← hc₁_eq]
    exact toReal_thresholdFun_expOneMeasure_intSize (by norm_num)
  have hμ₂ : (thresholdFun expOneMeasure c₂).toReal = 6 := by
    rw [← hc₂_eq]
    exact toReal_thresholdFun_expOneMeasure_intSize (by norm_num)
  have hcMid_pos : 0 < cMid := by dsimp [cMid]; linarith
  have hcMid_eq : cMid = 1 - (5 * Real.exp (-4) + 7 * Real.exp (-6)) / 2 := by
    dsimp [cMid, c₁, c₂]
    ring
  have hcMid_lt_48 : cMid < intSize expOneMeasure (24 / 5) := by
    rw [hcMid_eq]
    exact expOne_midpoint_ineq
  have hμMid_pos : 0 < (thresholdFun expOneMeasure cMid).toReal :=
    toReal_thresholdFun_expOneMeasure_pos hcMid_pos ⟨24 / 5, by norm_num, hcMid_lt_48⟩
  have hμMid_lt : (thresholdFun expOneMeasure cMid).toReal < 24 / 5 :=
    toReal_thresholdFun_expOneMeasure_lt hcMid_pos.le (by norm_num) hcMid_lt_48
  have hinv_gt : (5 / 24 : ℝ) < (thresholdFun expOneMeasure cMid).toReal⁻¹ := by
    rw [show (5 / 24 : ℝ) = (24 / 5 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ hμMid_pos hμMid_lt
  refine ⟨hc₁_pos, hc₁_lt_c₂, hc₂_lt_one, hμ₁, hμ₂, hμMid_pos, ?_⟩
  rw [hμ₁, hμ₂]
  linarith

/-- Refutation of the unguarded convexity claims for `1 / μ_t^{ii_j}` and `1 / μ_t` on
`(0, rem)` when thresholds are permitted to exceed `ωbar = 1`, witnessed on `expOneModel`. -/
theorem not_unguarded_lemma5_lemma8_expOne {rem : ℕ} (hrem : 0 < rem) :
    ¬ ConvexOn ℝ (Set.Ioo (0 : ℝ) (rem : ℝ))
        (fun c ↦
          (thresholdFun (expOneModel.sizeLaw 0) (c / (expOneModel.p 0 * rem))).toReal⁻¹) := by
  intro hconv
  have hrem_pos : (0 : ℝ) < rem := Nat.cast_pos.mpr hrem
  have hw := expOne_inv_threshold_strictly_concave_witness
  set c₁ : ℝ := 1 - 5 * Real.exp (-4)
  set c₂ : ℝ := 1 - 7 * Real.exp (-6)
  set cMid : ℝ := (1 / 2 : ℝ) * c₁ + (1 / 2 : ℝ) * c₂
  obtain ⟨hc₁_pos, hc₁_lt_c₂, hc₂_lt_one, _, _, _, hstrict⟩ := hw
  have hx_mem : (rem : ℝ) * c₁ ∈ Set.Ioo (0 : ℝ) (rem : ℝ) :=
    ⟨mul_pos hrem_pos hc₁_pos, by nlinarith [hc₁_lt_c₂, hc₂_lt_one]⟩
  have hy_mem : (rem : ℝ) * c₂ ∈ Set.Ioo (0 : ℝ) (rem : ℝ) :=
    ⟨mul_pos hrem_pos (hc₁_pos.trans hc₁_lt_c₂), by nlinarith [hc₂_lt_one]⟩
  have hineq := hconv.2 hx_mem hy_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsimp :
      (1 / 2 : ℝ) • ((rem : ℝ) * c₁) + (1 / 2 : ℝ) • ((rem : ℝ) * c₂) = (rem : ℝ) * cMid := by
    dsimp [cMid]
    ring
  rw [hsimp] at hineq
  have hp : expOneModel.p 0 = 1 := rfl
  have hlaw : expOneModel.sizeLaw 0 = expOneMeasure := rfl
  simp only [hp, one_mul, hlaw, smul_eq_mul] at hineq
  have hd1 : (rem : ℝ) * c₁ / rem = c₁ := mul_div_cancel_left₀ c₁ hrem_pos.ne'
  have hd2 : (rem : ℝ) * c₂ / rem = c₂ := mul_div_cancel_left₀ c₂ hrem_pos.ne'
  have hdm : (rem : ℝ) * cMid / rem = cMid := mul_div_cancel_left₀ cMid hrem_pos.ne'
  rw [hd1, hd2, hdm] at hineq
  linarith

/-- Refutation of the unguarded convexity claim for `1 / μ_t^{ii_j}` on `(0, rem)` with explicit
weight `b_{00} = 1`, witnessed on `expOneModel`. -/
theorem not_unguarded_lemma5_expOne {rem : ℕ} (hrem : 0 < rem) :
    ¬ ConvexOn ℝ (Set.Ioo (0 : ℝ) (rem : ℝ))
        (fun c ↦
          (thresholdFun (expOneModel.sizeLaw 0)
            ((c / expOneModel.b 0 0) / (expOneModel.p 0 * rem))).toReal⁻¹) := by
  have hb : expOneModel.b 0 0 = 1 := rfl
  simpa [hb] using not_unguarded_lemma5_lemma8_expOne hrem

/-- Refutation of the unguarded convexity claim for `1 / μ_t` on `(0, rem)` in the
resource-independent model with explicit reward `r_{00} = 1`, witnessed on `expOneModel`. -/
theorem not_unguarded_lemma8_expOne {rem : ℕ} (hrem : 0 < rem) :
    ¬ ConvexOn ℝ (Set.Ioo (0 : ℝ) (rem : ℝ))
        (fun c ↦
          ((thresholdFun (expOneModel.sizeLaw 0)
            (c / (expOneModel.p 0 * rem))).toReal / expOneModel.r 0 0)⁻¹) := by
  have hr : expOneModel.r 0 0 = 1 := rfl
  simpa [hr] using not_unguarded_lemma5_lemma8_expOne hrem

/-- Refutation of the unguarded second-order sensitivity inequality for any constant `M : ℝ` and any
remaining period count `rem > 0`, witnessed on `expOneModel` with threshold exceeding `ωbar`. -/
theorem not_unguarded_lemma6_expOne_rem {rem : ℕ} (hrem : 0 < rem) (M : ℝ) :
    ∃ c ∈ Set.Ioo (0 : ℝ) (rem : ℝ),
      let μc := (thresholdFun (expOneModel.sizeLaw 0)
        ((c / expOneModel.b 0 0) / (expOneModel.p 0 * rem))).toReal
      let μ0 := (thresholdFun (expOneModel.sizeLaw 0)
        (((c - expOneModel.b 0 0 * c) / expOneModel.b 0 0) / (expOneModel.p 0 * rem))).toReal
      (M - 1) * c ^ 2 / ((c / expOneModel.b 0 0) * expOneModel.p 0 * rem * μc) +
        c / (expOneModel.p 0 * rem * μc) <
        ProbabilityTheory.cdf (expOneModel.sizeLaw 0) μc -
          ProbabilityTheory.cdf (expOneModel.sizeLaw 0) μ0 := by
  have hrem_pos : (0 : ℝ) < rem := Nat.cast_pos.mpr hrem
  set μ₀ : ℝ := max 4 (2 * max M 0 + 1)
  have hμ₀_ge4 : 4 ≤ μ₀ := le_max_left _ _
  have hμ₀_geM : 2 * max M 0 + 1 ≤ μ₀ := le_max_right _ _
  have hμ₀_pos : 0 < μ₀ := by linarith
  set y : ℝ := intSize expOneMeasure μ₀
  have hy_pos : 0 < y := by
    dsimp [y]
    rw [intSize_expOneMeasure hμ₀_pos.le]
    have hlt : μ₀ + 1 < Real.exp μ₀ := by
      have := Real.add_one_lt_exp hμ₀_pos.ne'
      linarith
    have hexp_pos : 0 < Real.exp (-μ₀) := Real.exp_pos _
    have hmul : (μ₀ + 1) * Real.exp (-μ₀) < Real.exp μ₀ * Real.exp (-μ₀) :=
      mul_lt_mul_of_pos_right hlt hexp_pos
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have hy_lt_one : y < 1 := by
    dsimp [y]
    rw [intSize_expOneMeasure hμ₀_pos.le]
    have hexp_pos : 0 < Real.exp (-μ₀) := Real.exp_pos _
    have hprod : 0 < (μ₀ + 1) * Real.exp (-μ₀) := mul_pos (by linarith) hexp_pos
    linarith
  set c : ℝ := (rem : ℝ) * y
  have hc_pos : 0 < c := mul_pos hrem_pos hy_pos
  have hc_lt : c < rem := by
    dsimp [c]
    nlinarith [hy_lt_one]
  refine ⟨c, ⟨hc_pos, hc_lt⟩, ?_⟩
  have hp : expOneModel.p 0 = 1 := rfl
  have hb : expOneModel.b 0 0 = 1 := rfl
  have hlaw : expOneModel.sizeLaw 0 = expOneMeasure := rfl
  dsimp only
  rw [hp, hb, hlaw]
  have hc_div : (c / 1) / (1 * rem) = y := by
    dsimp [c]
    field_simp
  have hzero_div : ((c - 1 * c) / 1) / (1 * rem) = 0 := by ring
  rw [hc_div, hzero_div]
  have hμc : (thresholdFun expOneMeasure y).toReal = μ₀ :=
    toReal_thresholdFun_expOneMeasure_intSize hμ₀_pos.le
  have hμ0 : (thresholdFun expOneMeasure 0).toReal = 0 := by simp
  rw [hμc, hμ0]
  have hcdf0 : ProbabilityTheory.cdf expOneMeasure 0 = 0 := by
    rw [cdf_expOneMeasure 0, ite_eq_left le_rfl]
  have hcdfμ₀ : ProbabilityTheory.cdf expOneMeasure μ₀ = 1 - Real.exp (-μ₀) := by
    rw [cdf_expOneMeasure μ₀, ite_eq_right (not_le.mpr hμ₀_pos)]
  rw [hcdf0, hcdfμ₀, sub_zero]
  have hlhs_gt : 1 / 2 < 1 - Real.exp (-μ₀) := by
    have hexp_ge5 : 5 < Real.exp μ₀ := by
      have := Real.add_one_lt_exp hμ₀_pos.ne'
      linarith
    have hexp_inv : Real.exp (-μ₀) < 1 / 5 := by
      rw [Real.exp_neg]
      exact (inv_lt_comm₀ (Real.exp_pos μ₀) (by norm_num)).mpr (by linarith)
    linarith
  have hrhs_eq :
      (M - 1) * c ^ 2 / ((c / 1) * 1 * rem * μ₀) + c / (1 * rem * μ₀) = M * y / μ₀ := by
    dsimp [c]
    field_simp
    ring
  rw [hrhs_eq]
  have hrhs_lt : M * y / μ₀ < 1 / 2 := by
    have hMy : M * y ≤ max M 0 * 1 := by
      have hM : M ≤ max M 0 := le_max_left M 0
      have hmax : 0 ≤ max M 0 := le_max_right M 0
      exact mul_le_mul hM hy_lt_one.le hy_pos.le hmax
    have hdiv1 : M * y / μ₀ ≤ max M 0 / μ₀ := by
      rw [mul_one] at hMy
      exact div_le_div_of_nonneg_right hMy hμ₀_pos.le
    have hdiv2 : max M 0 / μ₀ < 1 / 2 := by
      rw [div_lt_div_iff₀ hμ₀_pos (by norm_num)]
      linarith
    exact hdiv1.trans_lt hdiv2
  exact hrhs_lt.trans hlhs_gt

/-- Refutation of the unguarded second-order sensitivity inequality for any `M : ℝ`, specialized to
`T = 1, t = 1, p = 1, b = 1, u = c`. -/
theorem not_unguarded_lemma6_expOne (M : ℝ) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      let μc := (thresholdFun expOneMeasure c).toReal
      let μ0 := (thresholdFun expOneMeasure (c - c)).toReal
      (M - 1) * c ^ 2 / (c * 1 * 1 * μc) + c / (1 * 1 * μc) <
        ProbabilityTheory.cdf expOneMeasure μc - ProbabilityTheory.cdf expOneMeasure μ0 := by
  obtain ⟨c, hc, hlt⟩ := not_unguarded_lemma6_expOne_rem one_pos M
  rw [expOneModel_def] at hlt
  dsimp only at hlt
  refine ⟨c, by simpa using hc, ?_⟩
  simpa using hlt

/-- Summary theorem for Counterexample 1 (`expOneModel`): `Exp(1)` satisfies `IsTypicalClass`
on `(0, 1]` and resource independence, yet fails convexity of `1 / μ` on `(0, 1)` and fails the
unguarded second-order sensitivity inequality for every `M : ℝ`. -/
theorem exp1Counterexample :
    IsResourceIndep expOneModel (fun _ ↦ 1) ∧
      IsTypicalClass (expOneModel.sizeLaw 0) expOneDensity 1 (1 / 2) (3 / 2) 3 ∧
      (¬ ConvexOn ℝ (Set.Ioo (0 : ℝ) 1)
          (fun c ↦ (thresholdFun (expOneModel.sizeLaw 0) c).toReal⁻¹)) ∧
      (∀ M : ℝ, ∃ c ∈ Set.Ioo (0 : ℝ) 1,
        let μc := (thresholdFun (expOneModel.sizeLaw 0) c).toReal
        let μ0 := (thresholdFun (expOneModel.sizeLaw 0) (c - expOneModel.b 0 0 * c)).toReal
        (M - 1) * c ^ 2 / ((c / expOneModel.b 0 0) * expOneModel.p 0 * 1 * μc) +
          c / (expOneModel.p 0 * 1 * μc) <
          ProbabilityTheory.cdf (expOneModel.sizeLaw 0) μc -
            ProbabilityTheory.cdf (expOneModel.sizeLaw 0) μ0) := by
  refine ⟨isResourceIndep_expOneModel, isTypicalClass_expOneModel, ?_, ?_⟩
  · simpa [expOneModel_def] using not_unguarded_lemma5_lemma8_expOne one_pos
  · intro M
    obtain ⟨c, hc, hlt⟩ := not_unguarded_lemma6_expOne_rem one_pos M
    refine ⟨c, by simpa using hc, ?_⟩
    simpa [expOneModel_def] using hlt

/-! ### Counterexample 2: Shifted compactly supported bump density on `[1, 2]` -/

/-- Globally continuous probability density supported on `[1, 2]`:
`bumpDensity x = 6 * (x - 1) * (2 - x)` for `x ∈ [1, 2]` and `0` elsewhere. -/
@[expose] noncomputable def bumpDensity (x : ℝ) : ℝ :=
  if 1 ≤ x ∧ x ≤ 2 then 6 * (x - 1) * (2 - x) else 0

/-- Unfolding lemma for `bumpDensity`. -/
theorem bumpDensity_def (x : ℝ) :
    bumpDensity x = if 1 ≤ x ∧ x ≤ 2 then 6 * (x - 1) * (2 - x) else 0 := (rfl)

/-- `bumpDensity` is nonnegative everywhere on `ℝ`. -/
theorem bumpDensity_nonneg (x : ℝ) : 0 ≤ bumpDensity x := by
  rw [bumpDensity_def]
  split_ifs with hx
  · have h1 : 0 ≤ x - 1 := sub_nonneg.mpr hx.1
    have h2 : 0 ≤ 2 - x := sub_nonneg.mpr hx.2
    exact mul_nonneg (mul_nonneg (by norm_num) h1) h2
  · exact le_rfl

private lemma bumpDensity_eq_max (x : ℝ) :
    bumpDensity x = max 0 (6 * (x - 1) * (2 - x)) := by
  rw [bumpDensity_def]
  split_ifs with hx
  · have h1 : 0 ≤ x - 1 := sub_nonneg.mpr hx.1
    have h2 : 0 ≤ 2 - x := sub_nonneg.mpr hx.2
    have hnonneg : 0 ≤ 6 * (x - 1) * (2 - x) := mul_nonneg (mul_nonneg (by norm_num) h1) h2
    exact (max_eq_right hnonneg).symm
  · rw [not_and_or, not_le, not_le] at hx
    have hnonpos : 6 * (x - 1) * (2 - x) ≤ 0 := by
      rcases hx with hx1 | hx2
      · have h1 : x - 1 < 0 := sub_neg.mpr hx1
        have h2 : 0 < 2 - x := by linarith
        nlinarith
      · have h1 : 0 < x - 1 := by linarith
        have h2 : 2 - x < 0 := sub_neg.mpr hx2
        nlinarith
    exact (max_eq_left hnonpos).symm

/-- `bumpDensity` is continuous everywhere on `ℝ`. -/
theorem continuous_bumpDensity : Continuous bumpDensity := by
  have hfun : bumpDensity = fun x : ℝ ↦ max 0 (6 * (x - 1) * (2 - x)) :=
    funext bumpDensity_eq_max
  rw [hfun]
  have hpoly : Continuous (fun x : ℝ ↦ 6 * (x - 1) * (2 - x)) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).mul
      (continuous_const.sub continuous_id)
  exact continuous_const.max hpoly

/-- Shifted probability measure on `ℝ` with Lebesgue density `bumpDensity` supported on `[1, 2]`. -/
noncomputable def bumpMeasure : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (bumpDensity x))

/-- Unfolding lemma for `bumpMeasure`. -/
theorem bumpMeasure_def :
    bumpMeasure = volume.withDensity (fun x ↦ ENNReal.ofReal (bumpDensity x)) := (rfl)

private lemma intervalIntegral_bumpDensity :
    ∫ x in (1 : ℝ)..2, 6 * (x - 1) * (2 - x) = 1 := by
  let F : ℝ → ℝ := fun x ↦ -2 * x ^ 3 + 9 * x ^ 2 - 12 * x
  have hcont : Continuous (fun x : ℝ ↦ 6 * (x - 1) * (2 - x)) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).mul
      (continuous_const.sub continuous_id)
  have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt F (6 * (x - 1) * (2 - x)) x := by
    intro x _
    have h3 : HasDerivAt (fun t : ℝ ↦ -2 * t ^ 3) (-2 * (3 * x ^ 2)) x :=
      (hasDerivAt_pow 3 x).const_mul (-2)
    have h2 : HasDerivAt (fun t : ℝ ↦ 9 * t ^ 2) (9 * (2 * x)) x := by
      convert (hasDerivAt_pow 2 x).const_mul 9 using 1
      norm_num
    have h1 : HasDerivAt (fun t : ℝ ↦ 12 * t) (12 * 1) x :=
      (hasDerivAt_id x).const_mul 12
    convert (h3.add h2).sub h1 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 1 2)]
  dsimp [F]
  norm_num

/-- `bumpMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureBumpMeasure : IsProbabilityMeasure bumpMeasure := by
  constructor
  rw [bumpMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hcompl : ∫⁻ x in (Set.Ioc (1 : ℝ) 2)ᶜ, ENNReal.ofReal (bumpDensity x) ∂volume = 0 := by
    have hzero : ∫⁻ x in (Set.Ioc (1 : ℝ) 2)ᶜ, ENNReal.ofReal (bumpDensity x) ∂volume =
        ∫⁻ _x in (Set.Ioc (1 : ℝ) 2)ᶜ, 0 ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioc.compl fun x hx ↦ ?_
      rw [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hx1 | hx2
      · rcases lt_or_eq_of_le hx1 with hlt | rfl
        · rw [bumpDensity_def, ite_eq_right (by intro h; linarith [h.1]), ENNReal.ofReal_zero]
        · rw [bumpDensity_def, ite_eq_left (by constructor <;> norm_num)]
          norm_num
      · rw [bumpDensity_def, ite_eq_right (by intro h; linarith [h.2]), ENNReal.ofReal_zero]
    rw [hzero, lintegral_zero]
  have hsplit := lintegral_add_compl (μ := volume) (fun x ↦ ENNReal.ofReal (bumpDensity x))
    (measurableSet_Ioc (a := (1 : ℝ)) (b := 2))
  rw [hcompl, add_zero] at hsplit
  rw [← hsplit]
  have hcongr : ∫⁻ x in Set.Ioc (1 : ℝ) 2, ENNReal.ofReal (bumpDensity x) ∂volume =
      ∫⁻ x in Set.Ioc (1 : ℝ) 2, ENNReal.ofReal (6 * (x - 1) * (2 - x)) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [bumpDensity_def, ite_eq_left ⟨hx.1.le, hx.2⟩]
  rw [hcongr]
  have hcont : ContinuousOn (fun x : ℝ ↦ 6 * (x - 1) * (2 - x)) (Set.Icc 1 2) :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).mul
      (continuous_const.sub continuous_id)).continuousOn
  have hint : IntegrableOn (fun x : ℝ ↦ 6 * (x - 1) * (2 - x)) (Set.Ioc 1 2) volume :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 1 2)] (fun x : ℝ ↦ 6 * (x - 1) * (2 - x)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    have h1 : 0 ≤ x - 1 := sub_nonneg.mpr hx.1.le
    have h2 : 0 ≤ 2 - x := sub_nonneg.mpr hx.2
    exact mul_nonneg (mul_nonneg (by norm_num) h1) h2
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
    intervalIntegral_bumpDensity, ENNReal.ofReal_one]

/-- `bumpMeasure` assigns zero mass to `(-∞, 1]`. -/
theorem bumpMeasure_Iic_one_zero : bumpMeasure (Set.Iic 1) = 0 := by
  rw [bumpMeasure_def, withDensity_apply _ measurableSet_Iic]
  have hzero : ∫⁻ x in Set.Iic (1 : ℝ), ENNReal.ofReal (bumpDensity x) ∂volume =
      ∫⁻ _x in Set.Iic (1 : ℝ), 0 ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
    rcases lt_or_eq_of_le hx with hlt | rfl
    · rw [bumpDensity_def, ite_eq_right (by intro h; linarith [h.1]), ENNReal.ofReal_zero]
    · rw [bumpDensity_def, ite_eq_left (by constructor <;> norm_num)]
      norm_num
  rw [hzero, lintegral_zero]

/-- `bumpMeasure` assigns zero mass to `(-∞, 0]`. -/
theorem bumpMeasure_nonpos_zero : bumpMeasure (Set.Iic 0) = 0 :=
  measure_mono_null (Set.Iic_subset_Iic.mpr zero_le_one) bumpMeasure_Iic_one_zero

/-- The cumulative distribution function of `bumpMeasure` is continuous on `ℝ`. -/
theorem continuous_cdf_bumpMeasure : Continuous (ProbabilityTheory.cdf bumpMeasure) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [MeasureTheory.Measure.continuousAt_cdf_iff]
  rw [bumpMeasure_def, withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero (s := {x}) _ Real.volume_singleton

/-- `ProbabilityTheory.cdf bumpMeasure x = 0` for all `x ≤ 1`. -/
theorem cdf_bumpMeasure_eq_zero_of_le_one {x : ℝ} (hx : x ≤ 1) :
    ProbabilityTheory.cdf bumpMeasure x = 0 := by
  rw [ProbabilityTheory.cdf_eq_real, MeasureTheory.measureReal_eq_zero_iff]
  exact measure_mono_null (Set.Iic_subset_Iic.mpr hx) bumpMeasure_Iic_one_zero

/-- `ProbabilityTheory.cdf bumpMeasure (1 / 2) = 0`. -/
theorem cdf_bumpMeasure_half : ProbabilityTheory.cdf bumpMeasure (1 / 2) = 0 :=
  cdf_bumpMeasure_eq_zero_of_le_one (by norm_num)

/-- `intSize bumpMeasure (1 / 2) = 0`. -/
theorem intSize_bumpMeasure_half : intSize bumpMeasure (1 / 2) = 0 := by
  have h1 := intSize_nonneg bumpMeasure (1 / 2)
  have h2 := intSize_le_mul_cdf bumpMeasure (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [cdf_bumpMeasure_half, mul_zero] at h2
  linarith

/-- `bumpMeasure` satisfies `IsTypicalClass` with `ωbar = 1 / 2`, `lam = 1 / 2`, `gam1 = 3 / 2`,
and `gam2 = 2`. -/
theorem isTypicalClass_bump :
    IsTypicalClass bumpMeasure bumpDensity (1 / 2) (1 / 2) (3 / 2) 2 where
  ωbar_pos := by norm_num
  lam_pos := by norm_num
  lam_lt_one := by norm_num
  one_lt_gam1 := by norm_num
  gam1_lt_gam2 := by norm_num
  prob := instIsProbabilityMeasureBumpMeasure
  nonpos_zero := bumpMeasure_nonpos_zero
  cdf_continuous := continuous_cdf_bumpMeasure
  density_nonneg w _ := bumpDensity_nonneg w
  density_continuousOn := continuous_bumpDensity.continuousOn
  withDensity_eq := by rw [bumpMeasure_def]
  behavior_at_zero w hw := by
    have hw1 : ProbabilityTheory.cdf bumpMeasure w = 0 :=
      cdf_bumpMeasure_eq_zero_of_le_one (by linarith [hw.2])
    have hw2 : ProbabilityTheory.cdf bumpMeasure (1 / 2 * w) = 0 :=
      cdf_bumpMeasure_eq_zero_of_le_one (by linarith [hw.2])
    rw [hw1, hw2]
    norm_num
  cube_mul_density_mono := by
    have hzero : ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2), w ^ 3 * bumpDensity w = 0 := by
      intro w hw
      have hbd : bumpDensity w = 0 := by
        rw [bumpDensity_def, ite_eq_right (by intro h; linarith [h.1, hw.2])]
      rw [hbd, mul_zero]
    intro w₁ hw₁ w₂ hw₂ _
    dsimp only
    rw [hzero w₁ hw₁, hzero w₂ hw₂]

/-- Single-resource, single-reward `FiniteRewardModel 1 1` with unit weight and `bumpMeasure`
size law. -/
noncomputable def bumpModel : FiniteRewardModel 1 1 where
  p _ := 1
  r _ _ := 1
  b _ _ := 1
  sizeLaw _ := bumpMeasure
  p_nonneg _ := zero_le_one
  p_sum_eq_one := by simp
  r_nonneg _ _ := zero_le_one
  r_inj _ _ _ := Subsingleton.elim _ _
  b_pos _ _ := zero_lt_one
  sizeLaw_prob _ := instIsProbabilityMeasureBumpMeasure
  sizeLaw_pos _ := bumpMeasure_nonpos_zero
  cdf_continuous _ := continuous_cdf_bumpMeasure

/-- Unfolding lemma for `bumpModel`. -/
theorem bumpModel_def :
    bumpModel =
      ({ p := fun _ ↦ 1
         r := fun _ _ ↦ 1
         b := fun _ _ ↦ 1
         sizeLaw := fun _ ↦ bumpMeasure
         p_nonneg := fun _ ↦ zero_le_one
         p_sum_eq_one := by simp
         r_nonneg := fun _ _ ↦ zero_le_one
         r_inj := fun _ _ _ ↦ Subsingleton.elim _ _
         b_pos := fun _ _ ↦ zero_lt_one
         sizeLaw_prob := fun _ ↦ instIsProbabilityMeasureBumpMeasure
         sizeLaw_pos := fun _ ↦ bumpMeasure_nonpos_zero
         cdf_continuous := fun _ ↦ continuous_cdf_bumpMeasure } : FiniteRewardModel 1 1) :=
  (rfl)

/-- `bumpModel` satisfies resource independence with unit reward. -/
theorem isResourceIndep_bumpModel : IsResourceIndep bumpModel (fun _ ↦ 1) :=
  (isResourceIndep_iff _ _).mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The size distribution of `bumpModel` satisfies `IsTypicalClass` with `ωbar = 1 / 2`. -/
theorem isTypicalClass_bumpModel :
    IsTypicalClass (bumpModel.sizeLaw 0) bumpDensity (1 / 2) (1 / 2) (3 / 2) 2 :=
  isTypicalClass_bump

/-- The denominator `p_i * intSize F_i ωbar` of `K_i` vanishes for `bumpModel` at `ωbar = 1 / 2`.
-/
theorem bumpModel_Ki_denom_zero :
    bumpModel.p 0 * intSize (bumpModel.sizeLaw 0) (1 / 2) = 0 := by
  change (1 : ℝ) * intSize bumpMeasure (1 / 2) = 0
  rw [intSize_bumpMeasure_half, mul_zero]

/-- The denominator `∑ i, p_i * intSize F_i (r_i * ωbar / r_max)` of `\hat{K}` vanishes for
`bumpModel` at `ωbar = 1 / 2`. -/
theorem bumpModel_KHat_denom_zero :
    ∑ i : Fin 1,
      bumpModel.p i * intSize (bumpModel.sizeLaw i) (bumpModel.r i 0 * ((1 / 2 : ℝ) /
        bumpModel.r 0 0)) = 0 := by
  rw [bumpModel_def]
  dsimp only
  norm_num
  exact intSize_bumpMeasure_half

private lemma ae_bumpMeasure_one_le : ∀ᵐ u ∂bumpMeasure, 1 ≤ u := by
  rw [ae_iff]
  have hsub : {u : ℝ | ¬ 1 ≤ u} = Set.Iio 1 := by
    ext u
    simp
  rw [hsub]
  exact measure_mono_null Set.Iio_subset_Iic_self bumpMeasure_Iic_one_zero

private lemma ae_bumpModel_arrivalMeasure_one_le :
    ∀ᵐ req ∂bumpModel.arrivalMeasure, 1 ≤ req.2 0 := by
  rw [FiniteRewardModel.arrivalMeasure_def, ae_iff]
  have hsnd : Measurable (fun req : Request 1 ↦ req.2 0) :=
    (measurable_pi_apply 0).comp measurable_snd
  have hmeas : MeasurableSet {req : Request 1 | ¬ 1 ≤ req.2 0} :=
    (measurableSet_le measurable_const hsnd).compl
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hmap_meas : Measurable (fun u : ℝ ↦ (bumpModel.r i, fun j ↦ bumpModel.b i j * u)) :=
    measurable_const.prodMk
      (Measurable.of_eval fun j ↦ (measurable_const (a := bumpModel.b i j)).mul measurable_id)
  rw [smul_apply, smul_eq_mul, Measure.map_apply hmap_meas hmeas]
  have hb : bumpModel.b i 0 = 1 := rfl
  have hpre : (fun u : ℝ ↦ (bumpModel.r i, fun j ↦ bumpModel.b i j * u)) ⁻¹'
      {req : Request 1 | ¬ 1 ≤ req.2 0} = Set.Iio 1 := by
    ext u
    simp [hb]
  have hi : bumpModel.sizeLaw i = bumpMeasure := rfl
  rw [hpre, hi, measure_mono_null Set.Iio_subset_Iic_self bumpMeasure_Iic_one_zero, mul_zero]

private lemma ae_arrivalMeasure_bumpModel_one_le (T : ℕ) :
    ∀ᵐ I ∂(arrivalMeasure bumpModel.arrivalMeasure T), ∀ t : Fin T, 1 ≤ (I t).2 0 := by
  rw [arrivalMeasure_def, Filter.eventually_all]
  intro t
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin T ↦ bumpModel.arrivalMeasure)).eventually
    ae_bumpModel_arrivalMeasure_one_le

private lemma offlineOptVal_bump_eq_zero {T : ℕ} {I : SamplePath 1 T}
    (hI : ∀ t : Fin T, 1 ≤ (I t).2 0) :
    offlineOptVal (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) I = 0 := by
  have hnonneg : 0 ≤ offlineOptVal (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) I :=
    offlineOptVal_nonneg_of_cap_nonneg (fun _ ↦ by norm_num) I
  have hle : offlineOptVal (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) I ≤ 0 := by
    rw [offlineOptVal_eq_sSup]
    refine csSup_le ⟨0, fun _ _ ↦ 0, isOfflineFeasible_zero_of_nonneg (fun _ ↦ by norm_num) I,
      by simp⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_ofPred_eq, isOfflineFeasible_iff] at hx
    have hx0 : ∀ t : Fin T, x t 0 = 0 := by
      intro t
      rcases hx.1 t 0 with h0 | h1
      · exact h0
      · exfalso
        have hcap := hx.2.2 0
        have hxnn : ∀ s : Fin T, 0 ≤ x s 0 := fun s ↦ by
          rcases hx.1 s 0 with hs0 | hs1 <;> linarith
        have hterm_le : (I t).2 0 * x t 0 ≤ ∑ s : Fin T, (I s).2 0 * x s 0 :=
          Finset.single_le_sum
            (fun s _ ↦ mul_nonneg ((by linarith [hI s]) : 0 ≤ (I s).2 0) (hxnn s))
            (Finset.mem_univ t)
        rw [h1, mul_one] at hterm_le
        linarith [hI t]
    refine le_of_eq (Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    simp [hx0 t]
  exact le_antisymm hle hnonneg

/-- For capacity `c = 1 / 2` and every horizon `T : ℕ`, the expected offline optimal value of
`bumpModel` is identically `0`. -/
theorem expectedOfflineVal_bumpModel_eq_zero (T : ℕ) :
    expectedOfflineVal bumpModel.arrivalMeasure (fun _ ↦ (1 / 2 : ℝ)) T = 0 := by
  rw [expectedOfflineVal_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_arrivalMeasure_bumpModel_one_le T] with I hI
  exact offlineOptVal_bump_eq_zero hI

/-- No positive constant `C` and threshold `T₀` can satisfy a `T ^ (1 / (1 + α))` lower bound for
`expectedOfflineVal bumpModel.arrivalMeasure (fun _ ↦ 1 / 2) T`. -/
theorem not_omega_expectedOfflineVal_bumpModel (α : ℝ) :
    ¬ ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀,
      C * (T : ℝ) ^ (1 / (1 + α)) ≤
        expectedOfflineVal bumpModel.arrivalMeasure (fun _ ↦ (1 / 2 : ℝ)) T := by
  rintro ⟨C, hC, T₀, hbound⟩
  let T : ℕ := max T₀ 1
  have hT_ge : T ≥ T₀ := le_max_left T₀ 1
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (le_max_right T₀ 1)
  have hrpow_pos : 0 < (T : ℝ) ^ (1 / (1 + α)) := Real.rpow_pos_of_pos hT_pos _
  have hle := hbound T hT_ge
  rw [expectedOfflineVal_bumpModel_eq_zero T] at hle
  have hpos : 0 < C * (T : ℝ) ^ (1 / (1 + α)) := mul_pos hC hrpow_pos
  linarith

/-- Summary theorem for Counterexample 2 (`bumpModel`): `bumpModel` satisfies resource
independence, `IsTypicalClass` with globally continuous density `bumpDensity` and `ωbar = 1 / 2`,
positive capacity `c 0 = 1 / 2`, and `1 / γ₂ = λ ^ α` at `α = 1 > 0`, yet `cdf μ ωbar = 0`,
`intSize μ ωbar = 0`, `expectedOfflineVal = 0` for all `T`, and the `Ω(T ^ (1 / (1 + α)))` lower
bound fails. -/
theorem shiftedBumpCounterexample :
    let c : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let α : ℝ := 1
    Continuous bumpDensity ∧
      IsResourceIndep bumpModel (fun _ ↦ 1) ∧
      IsTypicalClass (bumpModel.sizeLaw 0) bumpDensity (1 / 2) (1 / 2) (3 / 2) 2 ∧
      0 < c 0 ∧
      0 < α ∧
      (1 : ℝ) / 2 = (1 / 2 : ℝ) ^ α ∧
      ProbabilityTheory.cdf (bumpModel.sizeLaw 0) (1 / 2) = 0 ∧
      intSize (bumpModel.sizeLaw 0) (1 / 2) = 0 ∧
      (∀ T : ℕ, expectedOfflineVal bumpModel.arrivalMeasure c T = 0) ∧
      (¬ ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀,
        C * (T : ℝ) ^ (1 / (1 + α)) ≤ expectedOfflineVal bumpModel.arrivalMeasure c T) := by
  refine ⟨continuous_bumpDensity, isResourceIndep_bumpModel, isTypicalClass_bumpModel,
    by norm_num, zero_lt_one, by norm_num, cdf_bumpMeasure_half, intSize_bumpMeasure_half,
    expectedOfflineVal_bumpModel_eq_zero, not_omega_expectedOfflineVal_bumpModel 1⟩

end Papers.arxiv_2012_07933

end
