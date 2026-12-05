module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryeongkyung Yoon, Harish S. Bhat, Braxton
   Osting, "A non-autonomous equation discovery method for time signal classification",
   arXiv:2011.11096 (v1), https://arxiv.org/abs/2011.11096v1, DOI:
   https://doi.org/10.1137/21M1405216. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2011_11096.Stability
public import Papers.arxiv_2011_11096.WienerWitness

import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Levy.Basic
import TauCeti.Probability.Distributions.Levy.Cdf
import TauCeti.Probability.Distributions.Levy.Transforms
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Stochastic NAED Stability, Decision Margins, Phase-Portrait Partition, and Conjugation Invariance

This module builds on `Papers.arxiv_2011_11096.Stability` and
`Papers.arxiv_2011_11096.WienerWitness` to formalize probabilistic Wiener perturbation stability,
classification decision margin corollaries, phase-portrait decision centering and polyhedral
convex partition geometry, linear-dictionary conjugation invariance, and an intended-domain joint
non-vacuity witness for R. Yoon, H. S. Bhat, and B. Osting, *"A non-autonomous equation discovery
method for time signal classification"* (`arXiv:2011.11096v1`), under standard Lean axioms:

1. **Brownian Tail Bounds and Probabilistic Wiener Stability**:
   - 1D Brownian reflection principle and tail bounds
     `oneDim_brownian_runningMax_tail_eq_erfc_and_le_exp` and
     `oneDim_brownian_runningMaxAbs_tail_le_two_exp`.
   - Multi-dimensional coordinate supremum bound `exists_norm_div_sqrt_le_coord_abs`,
     Wiener supremum tail bound `multidim_wiener_runningSup_tail_le`, probabilistic classifier
     stability `naed_wiener_probabilistic_stability` and
     `naed_wiener_probabilistic_stability_of_indep`, and dimension-mismatch counterexample
     `naed_wiener_dim_tail_counterexample`.

2. **Classification Decision Margin Stability**:
   - `IsUniqueMaxClass`, `isUniqueMaxClass_of_norm_sub_lt`, `exists_margin_of_isUniqueMaxClass`,
     `naed_classification_decision_stability_deterministic`,
     `naed_classification_decision_stability_wiener`, and
     `naed_classification_misclassification_prob_bound`.

3. **Phase-Portrait Decision Centering, Convex Decision Partitions, and Conjugation Invariance**:
   - `naedDecisionCenter`, `naed_centered_logits`, `naed_centered_logits_coord`,
     `softmax_lt_softmax_iff`, `naedReadout_binary_class_iff_centered`,
     `convex_naedDecisionRegion`, and `convex_naedStrictDecisionRegion`
     (Figures 1 & 2,  and ).
   - `naedTrajectory_linear_conjugation`, `naedClassifier_linear_conjugation_invariant`,
     `naedWienerTrajectory_linear_conjugation`, `naedWienerClassifier_linear_conjugation_invariant`.

4. **Intended-Domain Joint Non-Vacuity Witness**:
   - `naed_stability_intended_domain_witness`: concrete 2D Fourier dictionary
     ($m = 2, L = 10, K = 1, d = 9$), nonzero $\beta$, and independent 2D Brownian motion
     `naedWienerSampleProcess 2` on `naedWienerSampleMeasure 2`.

## Source correspondence

- Section 2.4 (, lines 367–394), Appendix A (lines 1266–1291),
  Section 3.2.1 (, lines 538–555), Section 3.4 (,
  lines 853–864), and Section 4 (, lines 929–931) of
  `onefile.tex`.
-/

public section

namespace Papers.arxiv_2011_11096

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1D Brownian Reflection, Error Function Identity, and Exponential Tail Bounds -/

private lemma hasLaw_of_laplace_nnreal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : Ω → ℝ≥0} [IsProbabilityMeasure P] (hY : Measurable Y)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hsupp : ∀ᵐ x ∂ν, 0 ≤ x)
    (hlap : ∀ lam : ℝ, 0 ≤ lam → ∫ ω, Real.exp (-lam * (Y ω : ℝ)) ∂P = mgf id ν (-lam)) :
    HasLaw (fun ω ↦ (Y ω : ℝ)) ν P := by
  let ν₀ : Measure ℝ≥0 := ν.map Real.toNNReal
  have hmap_ν₀ : ν₀.map (fun x : ℝ≥0 ↦ (x : ℝ)) = ν := by
    dsimp [ν₀]
    rw [Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hsupp] with x hx
    simp [hx]
  have heq_nnreal : P.map Y = ν₀ := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun lam hlam ↦ ?_
    rw [integral_map hY.aemeasurable (by fun_prop), hlap lam hlam, ← hmap_ν₀, mgf,
      integral_map NNReal.continuous_coe.measurable.aemeasurable (by fun_prop)]
    simp [id_eq]
  refine ⟨(NNReal.continuous_coe.measurable.comp hY).aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ (Y ω : ℝ)) = (fun x : ℝ≥0 ↦ (x : ℝ)) ∘ Y := rfl
  rw [hcomp, ← Measure.map_map NNReal.continuous_coe.measurable hY, heq_nnreal, hmap_ν₀]

private lemma gaussianReal_abs_Ici_eq_two_mul {T : ℝ≥0} (hT : T ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 T) {x : ℝ | a ≤ |x|} = 2 * (gaussianReal 0 T) (Ici a) := by
  have := nullSingletonClass_gaussianReal (μ := 0) hT
  have hneg : (gaussianReal 0 T).map (-·) = gaussianReal 0 T := by
    simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := T)
  have hIic_eq : (gaussianReal 0 T) (Iic (-a)) = (gaussianReal 0 T) (Ici a) := by
    have hpre : ((-·) : ℝ → ℝ) ⁻¹' Ici a = Iic (-a) := by
      ext x; simp
    rw [← hpre, ← Measure.map_apply measurable_neg measurableSet_Ici, hneg]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have huniv : {x : ℝ | (0 : ℝ) ≤ |x|} = univ :=
      eq_univ_of_forall fun x ↦ mem_ofPred_eq.mpr (abs_nonneg x)
    have h0_eq : (gaussianReal 0 T) (Iic (0 : ℝ)) = (gaussianReal 0 T) (Ici 0) := by
      simpa using hIic_eq
    have htot := measure_add_measure_compl (μ := gaussianReal 0 T) (measurableSet_Ioi (a :=
      (0 : ℝ)))
    rw [compl_Ioi, measure_congr Ioi_ae_eq_Ici, h0_eq, ← two_mul] at htot
    exact huniv ▸ htot.symm
  · have hset : {x : ℝ | a ≤ |x|} = Iic (-a) ∪ Ici a := by
      ext x
      rw [mem_ofPred_eq, le_abs, mem_union, mem_Iic, mem_Ici, le_neg, or_comm]
    have hdisj : Disjoint (Iic (-a)) (Ici a) :=
      disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [mem_Iic.mp hx1, mem_Ici.mp hx2]
    rw [hset, measure_union hdisj measurableSet_Ici, hIic_eq, two_mul]

private lemma levyMeasure_Iic_eq_gaussianReal_abs {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T) :
    TauCeti.Probability.levyMeasure 0 (a ^ 2) (Iic (T : ℝ)) =
      (gaussianReal 0 T) {x : ℝ | a ≤ |x|} := by
  let _ := TauCeti.Probability.isProbabilityMeasure_levyMeasure (pow_pos ha 2) 0
  have := nullSingletonClass_gaussianReal (μ := 0) hT.ne'
  rw [gaussianReal_abs_Ici_eq_two_mul hT.ne' ha.le,
    ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  change (TauCeti.Probability.levyMeasure 0 (a ^ 2)).real (Iic (T : ℝ)) =
    2 * (gaussianReal 0 T).real (Ici a)
  rw [← cdf_eq_real, TauCeti.Probability.cdf_levyMeasure_eq (pow_pos ha 2) 0 (T : ℝ),
    ite_eq_right (not_le.mpr (NNReal.coe_pos.mpr hT)), sub_zero, Real.sqrt_div (sq_nonneg a),
    Real.sqrt_sq ha.le, measureReal_congr Ioi_ae_eq_Ici.symm,
    TauCeti.Probability.measureReal_Ioi_gaussianReal 0 hT.ne' a, sub_zero,
    mul_div_cancel₀ _ two_ne_zero]

private lemma ae_levelPassageTime_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂P, ProbabilityTheory.levelPassageTime W a ω < ⊤ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hτ_meas : Measurable (ProbabilityTheory.levelPassageTime W a) :=
    ProbabilityTheory.measurable_levelPassageTime
      (fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl) hcont a
  exact (mem_ae_iff_prob_eq_one (measurableSet_lt hτ_meas measurable_const)).mpr <| by
    simpa [ProbabilityTheory.driftedBrownian_zero_one] using
      hW.prob_levelPassageTime_driftedBrownian_lt_top hcont h0 (le_rfl : (0 : ℝ) ≤ 0) ha

private lemma hasLaw_levelPassageTime_levyMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) {a : ℝ} (ha : 0 < a) :
    HasLaw (fun ω ↦ (((ProbabilityTheory.levelPassageTime W a ω).untopD 0 : ℝ≥0) : ℝ))
      (TauCeti.Probability.levyMeasure 0 (a ^ 2)) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let _ := TauCeti.Probability.isProbabilityMeasure_levyMeasure (pow_pos ha 2) 0
  have hτ_meas : Measurable (ProbabilityTheory.levelPassageTime W a) :=
    ProbabilityTheory.measurable_levelPassageTime
      (fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl) hcont a
  have hae_fin := ae_levelPassageTime_lt_top hW hcont h0 ha
  refine hasLaw_of_laplace_nnreal
    (Y := fun ω ↦ (ProbabilityTheory.levelPassageTime W a ω).untopD 0) (hτ_meas.untopD 0)
    ((TauCeti.Probability.ae_lt_levyMeasure 0 (a ^ 2)).mono fun _ hx ↦ hx.le) fun lam hlam ↦ ?_
  have hlap := hW.integral_indicator_exp_neg_mul_levelPassageTime_driftedBrownian
    hcont h0 0 ha hlam
  simp only [ProbabilityTheory.driftedBrownian_zero_one] at hlap
  have hcongr :
      (fun ω ↦ Real.exp (-lam *
        (((ProbabilityTheory.levelPassageTime W a ω).untopD 0 : ℝ≥0) : ℝ))) =ᵐ[P]
      {ω' | ProbabilityTheory.levelPassageTime W a ω' < ⊤}.indicator
        (fun ω' ↦ Real.exp (-lam *
          (((ProbabilityTheory.levelPassageTime W a ω').untopD 0 : ℝ≥0) : ℝ))) :=
    hae_fin.mono fun ω (hω : _ ∈ {ω' | _ < ⊤}) ↦ (indicator_of_mem hω _).symm
  rw [integral_congr_ae hcongr, hlap,
    TauCeti.Probability.mgf_id_levyMeasure (pow_pos ha 2) 0 (neg_nonpos.mpr hlam)]
  congr 1
  have hrad : -2 * a ^ 2 * (-lam) = a ^ 2 * (2 * lam) := by ring
  rw [zero_mul, zero_sub, zero_pow two_ne_zero, zero_add, zero_sub, hrad,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  ring

private lemma measure_levelPassageTime_le_eq_abs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T) :
    P {ω | ProbabilityTheory.levelPassageTime W a ω ≤ T} = P {ω | a ≤ |W T ω|} := by
  have hlaw_τ := hasLaw_levelPassageTime_levyMeasure hW hcont h0 ha
  let Y : Ω → ℝ := fun ω ↦ (((ProbabilityTheory.levelPassageTime W a ω).untopD 0 : ℝ≥0) : ℝ)
  have hset_ae : {ω | ProbabilityTheory.levelPassageTime W a ω ≤ T} =ᵐ[P]
      {ω | Y ω ≤ (T : ℝ)} := by
    filter_upwards [ae_levelPassageTime_lt_top hW hcont h0 ha] with ω hω
    dsimp [Y]
    cases hval : ProbabilityTheory.levelPassageTime W a ω with
    | top => exact False.elim (hω.ne hval)
    | coe u =>
      rw [WithTop.untopD_coe]
      exact WithTop.coe_le_coe.trans NNReal.coe_le_coe.symm
  rw [measure_congr hset_ae, hlaw_τ.measure_eq measurableSet_Iic,
    show {x : ℝ | x ≤ (T : ℝ)} = Iic (T : ℝ) from rfl,
    levyMeasure_Iic_eq_gaussianReal_abs ha hT,
    (hW.hasLaw_eval T).measure_eq (measurableSet_le measurable_const continuous_abs.measurable)]

private lemma measure_le_processRunningMax_eq_abs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {T : ℝ≥0} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) :
    P {ω | a ≤ ProbabilityTheory.processRunningMax W T ω} = P {ω | a ≤ |W T ω|} := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have h1 : {ω | 0 ≤ ProbabilityTheory.processRunningMax W T ω} = univ :=
      eq_univ_of_forall fun ω ↦
        (h0 ω) ▸ ProbabilityTheory.le_processRunningMax_of_mem_Icc (hcont ω) ⟨le_rfl, T.2⟩
    have h2 : {ω | 0 ≤ |W T ω|} = univ :=
      eq_univ_of_forall fun ω ↦ mem_ofPred_eq.mpr (abs_nonneg _)
    rw [h1, h2]
  · have hdual : {ω | a ≤ ProbabilityTheory.processRunningMax W T ω} =
        {ω | ProbabilityTheory.levelPassageTime W a ω ≤ T} := by
      ext ω
      exact (ProbabilityTheory.levelPassageTime_le_iff_le_processRunningMax (hcont ω) T a).symm
    rw [hdual, measure_levelPassageTime_le_eq_abs hW hcont h0 ha_pos hT]

/-- Private 1D Brownian reflection identity: for `T > 0` and `z ≥ 0`,
`P {ω | z ≤ processRunningMax B T ω} = 2 * P {ω | z ≤ B T ω}`. -/
private lemma measure_le_processRunningMax_eq_two_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t)) (hcont : ∀ ω, Continuous (B · ω))
    (h0 : ∀ ω, B 0 ω = 0) {T : ℝ≥0} (hT : 0 < T) {z : ℝ} (hz : 0 ≤ z) :
    P {ω | z ≤ ProbabilityTheory.processRunningMax B T ω} = 2 * P {ω | z ≤ B T ω} := by
  have hfilt := hB.isFilteredPreBrownianReal_natural hmeas
  rw [measure_le_processRunningMax_eq_abs hfilt hcont h0 hT hz,
    (hB.hasLaw_eval T).measure_eq (measurableSet_le measurable_const continuous_abs.measurable),
    (hB.hasLaw_eval T).measure_eq measurableSet_Ici]
  exact gaussianReal_abs_Ici_eq_two_mul hT.ne' hz

/-- One-dimensional Brownian reflection principle, complementary error function identity, and
Chernoff exponential tail bound: for a 1D pre-Brownian motion $B : \mathbb{R}_{\ge 0} \to \Omega
\to \mathbb{R}$ with strongly measurable coordinates, continuous sample paths, $B_0 = 0$,
$T > 0$, and $z \ge 0$,
1. $P(\sup_{0 \le s \le T} B_s \ge z) = 2 P(B_T \ge z)$,
2. $2 P(B_T \ge z) = \mathrm{erfc}(z / \sqrt{2T})$, and
3. $P(\sup_{0 \le s \le T} B_s \ge z) \le e^{-z^2 / (2T)}$. -/
theorem oneDim_brownian_runningMax_tail_eq_erfc_and_le_exp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t)) (hcont : ∀ ω, Continuous (B · ω))
    (h0 : ∀ ω, B 0 ω = 0) {T : ℝ≥0} (hT : 0 < T) {z : ℝ} (hz : 0 ≤ z) :
    P.real {ω | z ≤ ProbabilityTheory.processRunningMax B T ω} =
        2 * P.real {ω | z ≤ B T ω} ∧
      2 * P.real {ω | z ≤ B T ω} = TauCeti.Real.erfc (z / Real.sqrt (2 * (T : ℝ))) ∧
      P.real {ω | z ≤ ProbabilityTheory.processRunningMax B T ω} ≤
        Real.exp (-z ^ 2 / (2 * (T : ℝ))) := by
  have hrefl := measure_le_processRunningMax_eq_two_mul hB hmeas hcont h0 hT hz
  have h1 : P.real {ω | z ≤ ProbabilityTheory.processRunningMax B T ω} =
      2 * P.real {ω | z ≤ B T ω} := by
    simp only [Measure.real, hrefl, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) hT.ne'
  have hBT_eq_Q : P.real {ω | z ≤ B T ω} =
      ProbabilityTheory.gaussianQ (z / Real.sqrt (T : ℝ)) := by
    rw [(hB.hasLaw_eval T).measureReal_eq measurableSet_Ici,
      show {x : ℝ | z ≤ x} = Ici z from rfl, measureReal_congr Ioi_ae_eq_Ici.symm,
      TauCeti.Probability.measureReal_Ioi_gaussianReal 0 hT.ne' z,
      ProbabilityTheory.gaussianQ_eq_erfc_div_two]
    congr 2
    rw [sub_zero, div_div, mul_comm (Real.sqrt (T : ℝ)) (Real.sqrt 2),
      ← Real.sqrt_mul zero_le_two]
  have h2 : 2 * P.real {ω | z ≤ B T ω} = TauCeti.Real.erfc (z / Real.sqrt (2 * (T : ℝ))) := by
    rw [hBT_eq_Q, ProbabilityTheory.gaussianQ_eq_erfc_div_two,
      div_div, mul_comm (Real.sqrt (T : ℝ)) (Real.sqrt 2), ← Real.sqrt_mul zero_le_two,
      mul_div_cancel₀ _ two_ne_zero]
  have hzT_nonneg : 0 ≤ z / Real.sqrt (T : ℝ) := div_nonneg hz (Real.sqrt_nonneg _)
  have hQ_le := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two hzT_nonneg
  have hsq : -(z / Real.sqrt (T : ℝ)) ^ 2 / 2 = -z ^ 2 / (2 * (T : ℝ)) := by
    rw [div_pow, Real.sq_sqrt T.coe_nonneg]; ring
  rw [hsq] at hQ_le
  have h3 : P.real {ω | z ≤ ProbabilityTheory.processRunningMax B T ω} ≤
      Real.exp (-z ^ 2 / (2 * (T : ℝ))) := by
    rw [h1, hBT_eq_Q]; linarith
  exact ⟨h1, h2, h3⟩

/-- Two-sided 1D Brownian running maximum tail bound: for a 1D pre-Brownian motion $B$ with
strongly measurable coordinates, continuous sample paths, $B_0 = 0$, $T > 0$, and $z \ge 0$,
$P(\sup_{0 \le s \le T} |B_s| \ge z) \le 2 e^{-z^2 / (2T)}$. -/
theorem oneDim_brownian_runningMaxAbs_tail_le_two_exp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t)) (hcont : ∀ ω, Continuous (B · ω))
    (h0 : ∀ ω, B 0 ω = 0) {T : ℝ≥0} (hT : 0 < T) {z : ℝ} (hz : 0 ≤ z) :
    P.real {ω | z ≤ sSup ((fun s : ℝ≥0 ↦ |B s ω|) '' Icc 0 T)} ≤
      2 * Real.exp (-z ^ 2 / (2 * (T : ℝ))) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hsub : {ω | z ≤ sSup ((fun s : ℝ≥0 ↦ |B s ω|) '' Icc 0 T)} ⊆
      {ω | z ≤ ProbabilityTheory.processRunningMax B T ω} ∪
        {ω | z ≤ ProbabilityTheory.processRunningMax (-B) T ω} := by
    intro ω hω
    rw [mem_ofPred_eq] at hω
    obtain ⟨s₀, hs₀, heq⟩ :=
      (isCompact_Icc.image_of_continuousOn (hcont ω).abs.continuousOn).sSup_mem
        ((nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ T)).image _)
    change |B s₀ ω| = sSup ((fun s : ℝ≥0 ↦ |B s ω|) '' Icc 0 T) at heq
    rw [← heq] at hω
    rcases le_abs.mp hω with hpos | hneg
    · exact Or.inl (hpos.trans (ProbabilityTheory.le_processRunningMax_of_mem_Icc (hcont ω) hs₀))
    · exact Or.inr
        (hneg.trans
          (ProbabilityTheory.le_processRunningMax_of_mem_Icc (X := -B) (hcont ω).neg hs₀))
  have hpos := (oneDim_brownian_runningMax_tail_eq_erfc_and_le_exp hB hmeas hcont h0 hT hz).2.2
  have hneg := (oneDim_brownian_runningMax_tail_eq_erfc_and_le_exp hB.neg
    (fun t ↦ (hmeas t).neg) (fun ω ↦ (hcont ω).neg) (fun ω ↦ by simp [h0 ω]) hT hz).2.2
  calc P.real {ω | z ≤ sSup ((fun s : ℝ≥0 ↦ |B s ω|) '' Icc 0 T)}
      ≤ P.real ({ω | z ≤ ProbabilityTheory.processRunningMax B T ω} ∪
          {ω | z ≤ ProbabilityTheory.processRunningMax (-B) T ω}) := measureReal_mono hsub
    _ ≤ P.real {ω | z ≤ ProbabilityTheory.processRunningMax B T ω} +
          P.real {ω | z ≤ ProbabilityTheory.processRunningMax (-B) T ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-z ^ 2 / (2 * (T : ℝ))) + Real.exp (-z ^ 2 / (2 * (T : ℝ))) :=
        add_le_add hpos hneg
    _ = 2 * Real.exp (-z ^ 2 / (2 * (T : ℝ))) := by ring

/-! ### Multi-Dimensional Wiener Supremum Tail Bound and Probabilistic Classifier Stability -/

/-- Euclidean-to-supremum coordinate bound: for any $w \in \mathbb{R}^n$ with $n \ge 1$ and
$0 \le z \le \|w\|_2$, there exists a coordinate $j \in \mathrm{Fin}\ n$ such that
$z / \sqrt{n} \le |w_j|$. -/
private lemma euclidean_norm_le_sqrt_mul_coord_abs {n : ℕ} (hn : 1 ≤ n)
    (w : EuclideanSpace ℝ (Fin n)) {z : ℝ} (hz : 0 ≤ z) (hw : z ≤ ‖w‖) :
    ∃ j : Fin n, z / Real.sqrt (n : ℝ) ≤ |w j| := by
  by_contra h_all
  push Not at h_all
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hhn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum_lt : ∑ j : Fin n, (w j) ^ 2 < ∑ _j : Fin n, (z / Real.sqrt (n : ℝ)) ^ 2 := by
    refine Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ ?_
    rw [← sq_abs (w j)]
    exact sq_lt_sq₀ (abs_nonneg _) (div_nonneg hz (Real.sqrt_nonneg _)) |>.mpr (h_all j)
  rw [← EuclideanSpace.real_norm_sq_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_pow, Real.sq_sqrt hhn.le, mul_div_cancel₀ _ hhn.ne'] at hsum_lt
  linarith [sq_le_sq₀ hz (norm_nonneg w) |>.mpr hw]

/-- Euclidean-to-supremum coordinate bound: for any $w \in \mathbb{R}^n$ with $n \ge 1$, there
exists a coordinate $j \in \mathrm{Fin}\ n$ such that $\|w\|_2 / \sqrt{n} \le |w_j|$. -/
theorem exists_norm_div_sqrt_le_coord_abs {n : ℕ} (hn : 1 ≤ n)
    (w : EuclideanSpace ℝ (Fin n)) :
    ∃ j : Fin n, ‖w‖ / Real.sqrt (n : ℝ) ≤ |w j| :=
  euclidean_norm_le_sqrt_mul_coord_abs hn w (norm_nonneg w) le_rfl

/-- Euclidean sample path $t \mapsto (W_1(\max(t, 0), \omega), \dots, W_n(\max(t, 0), \omega)) \in
\mathbb{R}^n$ assembled from $n$ one-dimensional processes $W_j : \mathbb{R}_{\ge 0} \to \Omega \to
\mathbb{R}$. -/
noncomputable def wienerEuclideanPath {n : ℕ} {Ω : Type*}
    (W : Fin n → ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ W j t.toNNReal ω

theorem wienerEuclideanPath_def {n : ℕ} {Ω : Type*}
    (W : Fin n → ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ) :
    wienerEuclideanPath W ω t = WithLp.toLp 2 fun j ↦ W j t.toNNReal ω := by rfl

@[simp, grind =]
theorem wienerEuclideanPath_apply {n : ℕ} {Ω : Type*}
    (W : Fin n → ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ) (j : Fin n) :
    wienerEuclideanPath W ω t j = W j t.toNNReal ω := by rfl

/-- When each coordinate process satisfies $W_j(0, \omega) = 0$, `wienerEuclideanPath W ω 0 = 0`. -/
theorem wienerEuclideanPath_zero {n : ℕ} {Ω : Type*}
    {W : Fin n → ℝ≥0 → Ω → ℝ} {ω : Ω} (h0 : ∀ j : Fin n, W j 0 ω = 0) :
    wienerEuclideanPath W ω 0 = 0 := by ext j; simp [wienerEuclideanPath, h0 j]

/-- When each coordinate process $W_j(\cdot, \omega)$ is continuous, `wienerEuclideanPath W ω` is
continuous on $\mathbb{R}$. -/
theorem continuous_wienerEuclideanPath {n : ℕ} {Ω : Type*}
    {W : Fin n → ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : ∀ j : Fin n, Continuous (W j · ω)) :
    Continuous (wienerEuclideanPath W ω) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
    (continuous_pi fun j ↦ (hcont j).comp continuous_real_toNNReal)

/-- Finite-union subadditivity helper for `Measure.real` over a `Finset`. -/
private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Finset ι) (A : ι → Set Ω) :
    P.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, P.real (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
    exact (measureReal_union_le (A j) (⋃ i ∈ s, A i)).trans (by linarith)

private lemma subset_iUnion_runningMaxAbs_of_pathRunningSupNorm
    {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hcont : ∀ j : Fin n, ∀ ω : Ω, Continuous (W j · ω))
    {T : ℝ≥0} {z : ℝ} (hz : 0 ≤ z) :
    {ω | z ≤ pathRunningSupNorm (T : ℝ) (wienerEuclideanPath W ω)} ⊆
      ⋃ j : Fin n,
        {ω | z / Real.sqrt (n : ℝ) ≤ sSup ((fun s : ℝ≥0 ↦ |W j s ω|) '' Icc 0 T)} := by
  intro ω hω
  rw [mem_ofPred_eq] at hω
  obtain ⟨s₀, hs₀, heq⟩ := exists_mem_Icc_eq_pathRunningSupNorm T.coe_nonneg
    (continuous_wienerEuclideanPath fun j ↦ hcont j ω)
  rw [← heq] at hω
  obtain ⟨j, hj⟩ := euclidean_norm_le_sqrt_mul_coord_abs hn (wienerEuclideanPath W ω s₀) hz hω
  rw [mem_iUnion]
  refine ⟨j, mem_ofPred_eq.mpr (hj.trans ?_)⟩
  have hs₀_nn : s₀.toNNReal ∈ Icc (0 : ℝ≥0) T :=
    ⟨bot_le, NNReal.coe_le_coe.mp ((Real.coe_toNNReal s₀ hs₀.1).trans_le hs₀.2)⟩
  simpa [wienerEuclideanPath_apply] using
    le_csSup (isCompact_Icc.image_of_continuousOn (hcont j ω).abs.continuousOn).bddAbove
      ⟨s₀.toNNReal, hs₀_nn, rfl⟩

/-- Multi-dimensional Wiener process supremum tail bound: for $n \ge 1$ coordinate pre-Brownian
motions $W_j : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}$ with strongly measurable coordinates,
continuous sample paths, and $W_j(0) = 0$, $T > 0$, and $z \ge 0$,
$P(\sup_{0 \le s \le T} \|W_s\|_2 \ge z) \le 2 n e^{-z^2 / (2 n T)}$. -/
theorem multidim_wiener_runningSup_tail_le
    {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j : Fin n, ProbabilityTheory.IsPreBrownianReal (W j) P)
    (hmeas : ∀ j : Fin n, ∀ t : ℝ≥0, StronglyMeasurable (W j t))
    (hcont : ∀ j : Fin n, ∀ ω : Ω, Continuous (W j · ω))
    (h0 : ∀ j : Fin n, ∀ ω : Ω, W j 0 ω = 0)
    {T : ℝ≥0} (hT : 0 < T) {z : ℝ} (hz : 0 ≤ z) :
    P.real {ω | z ≤ pathRunningSupNorm (T : ℝ) (wienerEuclideanPath W ω)} ≤
      2 * (n : ℝ) * Real.exp (-z ^ 2 / (2 * (n : ℝ) * (T : ℝ))) := by
  have j₀ : Fin n := ⟨0, by omega⟩
  have := ((hW j₀).hasLaw_eval 0).isProbabilityMeasure
  have hhn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hzn_nonneg : 0 ≤ z / Real.sqrt (n : ℝ) := div_nonneg hz (Real.sqrt_nonneg _)
  have hsub : {ω | z ≤ pathRunningSupNorm (T : ℝ) (wienerEuclideanPath W ω)} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin n)),
        {ω | z / Real.sqrt (n : ℝ) ≤ sSup ((fun s : ℝ≥0 ↦ |W j s ω|) '' Icc 0 T)} := by
    intro ω hω
    obtain ⟨j, hj⟩ :=
      mem_iUnion.mp (subset_iUnion_runningMaxAbs_of_pathRunningSupNorm hn hcont hz hω)
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hj⟩
  have hexp_eq : -(z / Real.sqrt (n : ℝ)) ^ 2 / (2 * (T : ℝ)) =
      -z ^ 2 / (2 * (n : ℝ) * (T : ℝ)) := by rw [div_pow, Real.sq_sqrt hhn.le]; ring
  calc P.real {ω | z ≤ pathRunningSupNorm (T : ℝ) (wienerEuclideanPath W ω)}
      ≤ P.real (⋃ j ∈ (Finset.univ : Finset (Fin n)),
          {ω | z / Real.sqrt (n : ℝ) ≤ sSup ((fun s : ℝ≥0 ↦ |W j s ω|) '' Icc 0 T)}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)),
          P.real {ω | z / Real.sqrt (n : ℝ) ≤ sSup ((fun s : ℝ≥0 ↦ |W j s ω|) '' Icc 0 T)} :=
        measureReal_biUnion_finset_le P Finset.univ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          2 * Real.exp (-z ^ 2 / (2 * (n : ℝ) * (T : ℝ))) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have htail := oneDim_brownian_runningMaxAbs_tail_le_two_exp
          (hW j) (hmeas j) (hcont j) (h0 j) hT hzn_nonneg
        rwa [hexp_eq] at htail
    _ = 2 * (n : ℝ) * Real.exp (-z ^ 2 / (2 * (n : ℝ) * (T : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Probabilistic Wiener perturbation stability of the NAED classifier**: for $n \ge 1$,
$T > 0$, nonzero operators $B, A$, $\mathcal{L}$-Lipschitz dictionary $\Xi$ ($\mathcal{L} \ge 0$),
continuous input signal $x$, and $n$-dimensional pre-Brownian coordinate processes $W_j$, for
every $r \ge 0$, $P(\|\mathscr{C}(\tilde{x}) - \mathscr{C}(x)\| \ge r) \le
2 n e^{-r^2 / (2 n T L^2)}$ where $L = \|A\| \|B\| e^{\mathcal{L} T \|\beta\|}$. -/
theorem naed_wiener_probabilistic_stability
    {m n d : ℕ} (hn : 1 ≤ n) {Y : Type*} [Fintype Y]
    {Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)} {L_Ξ : ℝ} (hLΞ : 0 ≤ L_Ξ)
    (hΞ : ∀ h₁ h₂, ‖Ξ h₁ - Ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (hB : B ≠ 0)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (hA : A ≠ 0)
    (b : EuclideanSpace ℝ Y) (h₀ : EuclideanSpace ℝ (Fin m))
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j : Fin n, ProbabilityTheory.IsPreBrownianReal (W j) P)
    (hmeas : ∀ j : Fin n, ∀ t : ℝ≥0, StronglyMeasurable (W j t))
    (hcont : ∀ j : Fin n, ∀ ω : Ω, Continuous (W j · ω))
    (h0 : ∀ j : Fin n, ∀ ω : Ω, W j 0 ω = 0) {T : ℝ≥0} (hT : 0 < T)
    {r : ℝ} (hr : 0 ≤ r) :
    let L := naedStabilityConst ‖A‖ L_Ξ (T : ℝ) β B
    P.real {ω | r ≤ ‖naedWienerClassifier Ξ β B A b h₀ (T : ℝ) x (wienerEuclideanPath W ω) -
        naedClassifier Ξ β B A b h₀ (T : ℝ) x‖} ≤
      2 * (n : ℝ) * Real.exp (-r ^ 2 / (2 * (n : ℝ) * (T : ℝ) * L ^ 2)) := by
  intro L
  have j₀ : Fin n := ⟨0, by omega⟩
  have := ((hW j₀).hasLaw_eval 0).isProbabilityMeasure
  have hL_pos : 0 < L := naedStabilityConst_pos (norm_pos_iff.mpr hA) L_Ξ (T : ℝ) β hB
  have hsub : {ω | r ≤ ‖naedWienerClassifier Ξ β B A b h₀ (T : ℝ) x (wienerEuclideanPath W ω) -
        naedClassifier Ξ β B A b h₀ (T : ℝ) x‖} ⊆
      {ω | r / L ≤ pathRunningSupNorm (T : ℝ) (wienerEuclideanPath W ω)} := by
    intro ω hω
    rw [mem_ofPred_eq] at hω ⊢
    have hW_cont : Continuous (wienerEuclideanPath W ω) :=
      continuous_wienerEuclideanPath fun j ↦ hcont j ω
    have hW_zero : wienerEuclideanPath W ω 0 = 0 := wienerEuclideanPath_zero fun j ↦ h0 j ω
    have hpath := naed_wiener_pathwise_stability hLΞ T.coe_nonneg hΞ β B A b h₀ hx hW_cont hW_zero
    have hle : r ≤ L * pathRunningSupNorm (T : ℝ) (wienerEuclideanPath W ω) := hω.trans hpath
    rwa [div_le_iff₀ hL_pos, mul_comm]
  have htail := multidim_wiener_runningSup_tail_le hn hW hmeas hcont h0 hT
    (div_nonneg hr hL_pos.le)
  have hexp_eq : -(r / L) ^ 2 / (2 * (n : ℝ) * (T : ℝ)) =
      -r ^ 2 / (2 * (n : ℝ) * (T : ℝ) * L ^ 2) := by rw [div_pow]; ring
  rw [hexp_eq] at htail
  exact (measureReal_mono hsub (measure_ne_top P _)).trans htail

/-- Countable dense rational-style preimage representation for `{ω | sup_{[0, T]} |X_s(ω)| < c}`
on continuous paths `X : ℝ≥0 → Ω → ℝ`. -/
private lemma exists_measurableSet_preimage_runningMaxAbs_lt
    {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω : Ω, Continuous (X · ω))
    (T : ℝ≥0) (c : ℝ) :
    ∃ E : Set (ℝ≥0 → ℝ), MeasurableSet E ∧
      (fun ω t ↦ X t ω) ⁻¹' E =
        {ω | sSup ((fun s : ℝ≥0 ↦ |X s ω|) '' Icc 0 T) < c} := by
  obtain ⟨D, hD_sub, hD_count, hD_dense⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_countable_dense_subset
  refine ⟨⋃ k : ℕ, ⋂ s ∈ D, {g : ℝ≥0 → ℝ | |g s| ≤ c - ((k : ℝ) + 1)⁻¹}, ?_, ?_⟩
  · refine MeasurableSet.iUnion fun k ↦ MeasurableSet.biInter hD_count fun s _ ↦ ?_
    exact (continuous_abs.measurable.comp (measurable_pi_apply s)) measurableSet_Iic
  · ext ω
    simp only [mem_preimage, mem_iUnion, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      have hclosed : IsClosed ((fun t : ℝ≥0 ↦ |X t ω|) ⁻¹' Iic (c - ((k : ℝ) + 1)⁻¹)) :=
        isClosed_Iic.preimage (hcont ω).abs
      have hmem_Icc : ∀ s ∈ Icc (0 : ℝ≥0) T, |X s ω| ≤ c - ((k : ℝ) + 1)⁻¹ := fun s hs ↦
        (closure_minimal (fun t ht ↦ hk t ht) hclosed) (hD_dense hs)
      obtain ⟨s₀, hs₀, heq⟩ :=
        (isCompact_Icc.image_of_continuousOn (hcont ω).abs.continuousOn).sSup_mem
          ((nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ T)).image _)
      change |X s₀ ω| = sSup ((fun s : ℝ≥0 ↦ |X s ω|) '' Icc 0 T) at heq
      have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      have hle : |X s₀ ω| ≤ c - ((k : ℝ) + 1)⁻¹ := hmem_Icc s₀ hs₀
      rw [heq] at hle
      linarith
    · intro hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      refine ⟨k, fun s hs ↦ ?_⟩
      have hs_le : |X s ω| ≤ sSup ((fun t : ℝ≥0 ↦ |X t ω|) '' Icc 0 T) :=
        le_csSup (isCompact_Icc.image_of_continuousOn (hcont ω).abs.continuousOn).bddAbove
          ⟨s, hD_sub hs, rfl⟩
      rw [one_div] at hk
      linarith

/-- **Probabilistic Wiener perturbation stability of the NAED classifier (independent coordinate
Brownian motion form)**: when the coordinate pre-Brownian motions `W j` are mutually independent
under `P`, the union bound in Theorem 2.4 sharpens to the
product-complement tail bound
$P(\|\mathscr{C}(\tilde{x}) - \mathscr{C}(x)\| \ge r) \le
1 - (1 - \min(1, 2 e^{-r^2 / (2 n T L^2)}))^n \le 2 n e^{-r^2 / (2 n T L^2)}$. -/
theorem naed_wiener_probabilistic_stability_of_indep
    {m n d : ℕ} (hn : 1 ≤ n) {Y : Type*} [Fintype Y]
    {Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)} {L_Ξ : ℝ} (hLΞ : 0 ≤ L_Ξ)
    (hΞ : ∀ h₁ h₂, ‖Ξ h₁ - Ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (hB : B ≠ 0)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (hA : A ≠ 0)
    (b : EuclideanSpace ℝ Y) (h₀ : EuclideanSpace ℝ (Fin m))
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j : Fin n, ProbabilityTheory.IsPreBrownianReal (W j) P)
    (hIndep : ProbabilityTheory.iIndepFun (fun j ω t ↦ W j t ω) P)
    (hmeas : ∀ j : Fin n, ∀ t : ℝ≥0, StronglyMeasurable (W j t))
    (hcont : ∀ j : Fin n, ∀ ω : Ω, Continuous (W j · ω))
    (h0 : ∀ j : Fin n, ∀ ω : Ω, W j 0 ω = 0) {T : ℝ≥0} (hT : 0 < T)
    {r : ℝ} (hr : 0 ≤ r) :
    let L := naedStabilityConst ‖A‖ L_Ξ (T : ℝ) β B
    let p := 2 * Real.exp (-r ^ 2 / (2 * (n : ℝ) * (T : ℝ) * L ^ 2))
    P.real {ω | r ≤ ‖naedWienerClassifier Ξ β B A b h₀ (T : ℝ) x (wienerEuclideanPath W ω) -
        naedClassifier Ξ β B A b h₀ (T : ℝ) x‖} ≤ 1 - (1 - min 1 p) ^ n ∧
      1 - (1 - min 1 p) ^ n ≤
        2 * (n : ℝ) * Real.exp (-r ^ 2 / (2 * (n : ℝ) * (T : ℝ) * L ^ 2)) := by
  intro L p
  have j₀ : Fin n := ⟨0, by omega⟩
  have := ((hW j₀).hasLaw_eval 0).isProbabilityMeasure
  have hL_pos : 0 < L := naedStabilityConst_pos (norm_pos_iff.mpr hA) L_Ξ (T : ℝ) β hB
  have hhn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let q : ℝ := min 1 p
  have hq_nn : 0 ≤ q := le_min zero_le_one (by dsimp [p]; positivity)
  have hq_le_one : q ≤ 1 := min_le_left 1 p
  have hq_le_p : q ≤ p := min_le_right 1 p
  have hbern : ∀ k : ℕ, 1 - (k : ℝ) * q ≤ (1 - q) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hq_le_one)
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg q)]
  have hsecond : 1 - (1 - q) ^ n ≤
      2 * (n : ℝ) * Real.exp (-r ^ 2 / (2 * (n : ℝ) * (T : ℝ) * L ^ 2)) := by
    have h1 : 1 - (1 - q) ^ n ≤ (n : ℝ) * q := by linarith [hbern n]
    have h2 : (n : ℝ) * q ≤ (n : ℝ) * p := mul_le_mul_of_nonneg_left hq_le_p (Nat.cast_nonneg n)
    exact h1.trans (h2.trans_eq (by dsimp [p]; ring))
  let z : ℝ := (r / L) / Real.sqrt (n : ℝ)
  have hz_nn : 0 ≤ z := div_nonneg (div_nonneg hr hL_pos.le) (Real.sqrt_nonneg _)
  have hexp_eq : -z ^ 2 / (2 * (T : ℝ)) = -r ^ 2 / (2 * (n : ℝ) * (T : ℝ) * L ^ 2) := by
    dsimp [z]
    rw [div_pow, div_pow, Real.sq_sqrt hhn.le]
    field_simp
  let A_lt : Fin n → Set Ω := fun j ↦ {ω | sSup ((fun s : ℝ≥0 ↦ |W j s ω|) '' Icc 0 T) < z}
  have hE : ∀ j : Fin n, ∃ E : Set (ℝ≥0 → ℝ), MeasurableSet E ∧
      (fun ω t ↦ W j t ω) ⁻¹' E = A_lt j := fun j ↦
    exists_measurableSet_preimage_runningMaxAbs_lt (hcont j) T z
  have hA_comap : ∀ j : Fin n,
      MeasurableSet[(MeasurableSpace.pi).comap (fun ω t ↦ W j t ω)] (A_lt j) := fun j ↦ by
    obtain ⟨E, hE_meas, hE_eq⟩ := hE j
    exact ⟨E, hE_meas, hE_eq⟩
  have hA_meas : ∀ j : Fin n, MeasurableSet (A_lt j) := fun j ↦ by
    obtain ⟨E, hE_meas, hE_eq⟩ := hE j
    have hm : Measurable (fun ω (t : ℝ≥0) ↦ W j t ω) :=
      measurable_pi_iff.mpr fun t ↦ (hmeas j t).measurable
    exact hE_eq ▸ hE_meas.preimage hm
  have hsub : {ω | r ≤ ‖naedWienerClassifier Ξ β B A b h₀ (T : ℝ) x (wienerEuclideanPath W ω) -
        naedClassifier Ξ β B A b h₀ (T : ℝ) x‖} ⊆ (⋂ j : Fin n, A_lt j)ᶜ := by
    intro ω hω
    rw [mem_ofPred_eq] at hω
    have hW_cont : Continuous (wienerEuclideanPath W ω) :=
      continuous_wienerEuclideanPath fun j ↦ hcont j ω
    have hW_zero : wienerEuclideanPath W ω 0 = 0 := wienerEuclideanPath_zero fun j ↦ h0 j ω
    have hpath := naed_wiener_pathwise_stability hLΞ T.coe_nonneg hΞ β B A b h₀ hx hW_cont hW_zero
    have hle : r / L ≤ pathRunningSupNorm (T : ℝ) (wienerEuclideanPath W ω) :=
      (div_le_iff₀ hL_pos).mpr ((hω.trans hpath).trans_eq (mul_comm _ _))
    obtain ⟨j, hj⟩ := mem_iUnion.mp
      (subset_iUnion_runningMaxAbs_of_pathRunningSupNorm hn hcont (div_nonneg hr hL_pos.le) hle)
    rw [mem_compl_iff, mem_iInter]
    intro h_all
    have hj_lt : sSup ((fun s : ℝ≥0 ↦ |W j s ω|) '' Icc 0 T) < z := h_all j
    exact not_lt.mpr hj hj_lt
  have hprod_eq : P.real (⋂ j : Fin n, A_lt j) = ∏ j : Fin n, P.real (A_lt j) := by
    simp only [Measure.real, hIndep.meas_iInter hA_comap, ENNReal.toReal_prod]
  have hcoord_ge : ∀ j : Fin n, 1 - q ≤ P.real (A_lt j) := fun j ↦ by
    have hcompl_eq : A_lt j = {ω | z ≤ sSup ((fun s : ℝ≥0 ↦ |W j s ω|) '' Icc 0 T)}ᶜ := by
      ext ω; simp [A_lt]
    have hle_tail := oneDim_brownian_runningMaxAbs_tail_le_two_exp
      (hW j) (hmeas j) (hcont j) (h0 j) hT hz_nn
    rw [hexp_eq] at hle_tail
    have hle_q : P.real {ω | z ≤ sSup ((fun s : ℝ≥0 ↦ |W j s ω|) '' Icc 0 T)} ≤ q :=
      le_min measureReal_le_one hle_tail
    have hmeas_ge : MeasurableSet {ω | z ≤ sSup ((fun s : ℝ≥0 ↦ |W j s ω|) '' Icc 0 T)} := by
      rw [show {ω | z ≤ sSup ((fun s : ℝ≥0 ↦ |W j s ω|) '' Icc 0 T)} = (A_lt j)ᶜ by
        rw [hcompl_eq, compl_compl]]
      exact (hA_meas j).compl
    rw [hcompl_eq, measureReal_compl hmeas_ge]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hle_q ⊢
    linarith
  have hpow_le : (1 - q) ^ n ≤ P.real (⋂ j : Fin n, A_lt j) := by
    have hpow : (1 - q) ^ n = ∏ _j : Fin n, (1 - q) := by simp
    rw [hprod_eq, hpow]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr hq_le_one) fun j _ ↦ hcoord_ge j
  have hfirst : P.real {ω | r ≤ ‖naedWienerClassifier Ξ β B A b h₀ (T : ℝ) x
        (wienerEuclideanPath W ω) - naedClassifier Ξ β B A b h₀ (T : ℝ) x‖} ≤
      1 - (1 - q) ^ n := by
    calc P.real {ω | r ≤ ‖naedWienerClassifier Ξ β B A b h₀ (T : ℝ) x
            (wienerEuclideanPath W ω) - naedClassifier Ξ β B A b h₀ (T : ℝ) x‖}
        ≤ P.real ((⋂ j : Fin n, A_lt j)ᶜ) := measureReal_mono hsub (measure_ne_top P _)
      _ = 1 - P.real (⋂ j : Fin n, A_lt j) := by
          rw [measureReal_compl (MeasurableSet.iInter hA_meas)]
          simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
      _ ≤ 1 - (1 - q) ^ n := by linarith
  exact ⟨hfirst, hsecond⟩

/-! ### Section 2.4: Classification Decision Margin Stability Corollaries -/

/-- Predicate asserting that class $j^* \in Y$ is the unique strict maximum component of a
prediction vector $y \in \mathbb{R}^{|Y|}$ ($\forall j \ne j^*, y_j < y_{j^*}$). -/
def IsUniqueMaxClass {Y : Type*} (y : EuclideanSpace ℝ Y) (jstar : Y) : Prop :=
  ∀ j : Y, j ≠ jstar → y j < y jstar

theorem isUniqueMaxClass_def {Y : Type*} (y : EuclideanSpace ℝ Y) (jstar : Y) :
    IsUniqueMaxClass y jstar = (∀ j : Y, j ≠ jstar → y j < y jstar) := by rfl

@[simp, grind =]
theorem isUniqueMaxClass_iff {Y : Type*} {y : EuclideanSpace ℝ Y} {jstar : Y} :
    IsUniqueMaxClass y jstar ↔ ∀ j : Y, j ≠ jstar → y j < y jstar := by rfl

/-- If $y_{j^*} - y_j \ge 2\delta$ for all $j \ne j^*$, then any perturbed prediction vector
$\tilde{y}$ with $\|\tilde{y} - y\|_2 < \delta$ preserves the unique strict maximum class $j^*$. -/
theorem isUniqueMaxClass_of_norm_sub_lt {Y : Type*} [Fintype Y]
    {y y_tilde : EuclideanSpace ℝ Y} {jstar : Y} {δ : ℝ}
    (hmargin : ∀ j : Y, j ≠ jstar → 2 * δ ≤ y jstar - y j) (hnorm : ‖y_tilde - y‖ < δ) :
    IsUniqueMaxClass y_tilde jstar := by
  intro j hj
  have hj_le : |y_tilde j - y j| ≤ ‖y_tilde - y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y_tilde - y) j
  have hjstar_le : |y_tilde jstar - y jstar| ≤ ‖y_tilde - y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y_tilde - y) jstar
  have h1 : y_tilde j - y j < δ := (le_abs_self _).trans_lt (hj_le.trans_lt hnorm)
  have h2 : y jstar - y_tilde jstar < δ := by
    linarith [(neg_le_abs (y_tilde jstar - y jstar)).trans_lt (hjstar_le.trans_lt hnorm)]
  linarith [hmargin j hj]

/-- Every vector $y \in \mathbb{R}^{|Y|}$ over a finite class set $Y$ with a unique strict maximum
class $j^*$ has a strictly positive separation margin $2\delta > 0$ from the decision boundary. -/
theorem exists_margin_of_isUniqueMaxClass {Y : Type*} [Finite Y]
    {y : EuclideanSpace ℝ Y} {jstar : Y} (hy : IsUniqueMaxClass y jstar) :
    ∃ δ > 0, ∀ j : Y, j ≠ jstar → 2 * δ ≤ y jstar - y j := by
  classical
  let _ := Fintype.ofFinite Y
  let S : Finset Y := Finset.univ.erase jstar
  by_cases hS : S.Nonempty
  · let δ : ℝ := S.inf' hS (fun j ↦ (y jstar - y j) / 2)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro j hj
      linarith [hy j (Finset.mem_erase.mp hj).1]
    refine ⟨δ, hδ_pos, fun j hj ↦ ?_⟩
    have hle : δ ≤ (y jstar - y j) / 2 :=
      Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨1, zero_lt_one, fun j hj ↦ ?_⟩
    have hj_mem : j ∈ S := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    rw [hS] at hj_mem
    exact False.elim (Finset.notMem_empty j hj_mem)

/-- **Deterministic classification decision stability**: if the unperturbed NAED prediction
$\mathscr{C}(x)$ uniquely attains its maximum at class $j^*$, there exists $\varepsilon > 0$ such
that for every continuous deterministic perturbation $\eta$ with
$\|\eta\|_{L^1([0, T]; \mathbb{R}^n)} \le \varepsilon$, the perturbed prediction
$\mathscr{C}(x + \eta)$ also uniquely attains its maximum at $j^*$. -/
theorem naed_classification_decision_stability_deterministic
    {m n d : ℕ} {Y : Type*} [Fintype Y]
    {Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {L_Ξ T : ℝ} (hL : 0 ≤ L_Ξ) (hT : 0 ≤ T)
    (hΞ : ∀ h₁ h₂, ‖Ξ h₁ - Ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h₀ : EuclideanSpace ℝ (Fin m))
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x)
    {jstar : Y} (hy : IsUniqueMaxClass (naedClassifier Ξ β B A b h₀ T x) jstar) :
    ∃ ε > 0, ∀ η : ℝ → EuclideanSpace ℝ (Fin n), Continuous η → signalL1Norm T η ≤ ε →
      IsUniqueMaxClass (naedClassifier Ξ β B A b h₀ T (x + η)) jstar := by
  obtain ⟨δ, hδ_pos, hmargin⟩ := exists_margin_of_isUniqueMaxClass hy
  let L := naedStabilityConst ‖A‖ L_Ξ T β B
  have hL_nonneg : 0 ≤ L := naedStabilityConst_nonneg (norm_nonneg A) L_Ξ T β B
  have hden_pos : 0 < L + 1 := by linarith
  refine ⟨δ / (L + 1), div_pos hδ_pos hden_pos, fun η hη hη_le ↦ ?_⟩
  refine isUniqueMaxClass_of_norm_sub_lt hmargin ?_
  have hstab := naed_deterministic_stability hL hT hΞ β B A b h₀ hx hη
  have hmul : L * signalL1Norm T η ≤ L * (δ / (L + 1)) :=
    mul_le_mul_of_nonneg_left hη_le hL_nonneg
  have hlt : L * (δ / (L + 1)) < δ := by rw [← mul_div_assoc, div_lt_iff₀ hden_pos]; nlinarith
  exact hstab.trans_lt (hmul.trans_lt hlt)

/-- **Pathwise Wiener classification decision stability**: if the unperturbed NAED prediction
$\mathscr{C}(x)$ uniquely attains its maximum at class $j^*$, there exists $\varepsilon > 0$ such
that for every continuous noise path $W$ with $W(0) = 0$ and $\sup_{0 \le s \le T} \|W_s\| \le
\varepsilon$, the Wiener-corrupted prediction $\mathscr{C}(\tilde{x})$ also uniquely attains its
maximum at $j^*$. -/
theorem naed_classification_decision_stability_wiener
    {m n d : ℕ} {Y : Type*} [Fintype Y]
    {Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {L_Ξ T : ℝ} (hL : 0 ≤ L_Ξ) (hT : 0 ≤ T)
    (hΞ : ∀ h₁ h₂, ‖Ξ h₁ - Ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h₀ : EuclideanSpace ℝ (Fin m))
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x)
    {jstar : Y} (hy : IsUniqueMaxClass (naedClassifier Ξ β B A b h₀ T x) jstar) :
    ∃ ε > 0, ∀ W : ℝ → EuclideanSpace ℝ (Fin n), Continuous W → W 0 = 0 →
      pathRunningSupNorm T W ≤ ε →
      IsUniqueMaxClass (naedWienerClassifier Ξ β B A b h₀ T x W) jstar := by
  obtain ⟨δ, hδ_pos, hmargin⟩ := exists_margin_of_isUniqueMaxClass hy
  let L := naedStabilityConst ‖A‖ L_Ξ T β B
  have hL_nonneg : 0 ≤ L := naedStabilityConst_nonneg (norm_nonneg A) L_Ξ T β B
  have hden_pos : 0 < L + 1 := by linarith
  refine ⟨δ / (L + 1), div_pos hδ_pos hden_pos, fun W hW hW0 hW_le ↦ ?_⟩
  refine isUniqueMaxClass_of_norm_sub_lt hmargin ?_
  have hstab := naed_wiener_pathwise_stability hL hT hΞ β B A b h₀ hx hW hW0
  have hmul : L * pathRunningSupNorm T W ≤ L * (δ / (L + 1)) :=
    mul_le_mul_of_nonneg_left hW_le hL_nonneg
  have hlt : L * (δ / (L + 1)) < δ := by rw [← mul_div_assoc, div_lt_iff₀ hden_pos]; nlinarith
  exact hstab.trans_lt (hmul.trans_lt hlt)

/-- **Probabilistic classification decision stability**: if the unperturbed NAED prediction
$\mathscr{C}(x)$ uniquely attains its maximum at class $j^*$ with margin $2\delta > 0$, then under
an $n$-dimensional pre-Brownian noise process $W$ with coordinate pre-Brownian motions $W_j$, the
misclassification probability satisfies $P(\mathscr{C}(\tilde{x})\ \text{fails unique max at}\ j^*)
\le 2 n e^{-\delta^2 / (2 n T L^2)}$ where $L = \|A\| \|B\| e^{\mathcal{L} T \|\beta\|}$. -/
theorem naed_classification_misclassification_prob_bound
    {m n d : ℕ} (hn : 1 ≤ n) {Y : Type*} [Fintype Y]
    {Ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)} {L_Ξ : ℝ} (hLΞ : 0 ≤ L_Ξ)
    (hΞ : ∀ h₁ h₂, ‖Ξ h₁ - Ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (hB : B ≠ 0)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (hA : A ≠ 0)
    (b : EuclideanSpace ℝ Y) (h₀ : EuclideanSpace ℝ (Fin m))
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j : Fin n, ProbabilityTheory.IsPreBrownianReal (W j) P)
    (hmeas : ∀ j : Fin n, ∀ t : ℝ≥0, StronglyMeasurable (W j t))
    (hcont : ∀ j : Fin n, ∀ ω : Ω, Continuous (W j · ω))
    (h0 : ∀ j : Fin n, ∀ ω : Ω, W j 0 ω = 0) {T : ℝ≥0} (hT : 0 < T)
    {jstar : Y} {δ : ℝ} (hδ : 0 < δ)
    (hmargin : ∀ j : Y, j ≠ jstar →
      2 * δ ≤ naedClassifier Ξ β B A b h₀ (T : ℝ) x jstar -
        naedClassifier Ξ β B A b h₀ (T : ℝ) x j) :
    P.real {ω | ¬ IsUniqueMaxClass
        (naedWienerClassifier Ξ β B A b h₀ (T : ℝ) x (wienerEuclideanPath W ω)) jstar} ≤
      2 * (n : ℝ) * Real.exp
        (-δ ^ 2 / (2 * (n : ℝ) * (T : ℝ) * (naedStabilityConst ‖A‖ L_Ξ (T : ℝ) β B) ^ 2)) := by
  have j₀ : Fin n := ⟨0, by omega⟩
  have := ((hW j₀).hasLaw_eval 0).isProbabilityMeasure
  have hsub : {ω | ¬ IsUniqueMaxClass
        (naedWienerClassifier Ξ β B A b h₀ (T : ℝ) x (wienerEuclideanPath W ω)) jstar} ⊆
      {ω | δ ≤ ‖naedWienerClassifier Ξ β B A b h₀ (T : ℝ) x (wienerEuclideanPath W ω) -
        naedClassifier Ξ β B A b h₀ (T : ℝ) x‖} := by
    intro ω hω
    rw [mem_ofPred_eq] at hω ⊢
    by_contra hlt
    exact hω (isUniqueMaxClass_of_norm_sub_lt hmargin (not_le.mp hlt))
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (naed_wiener_probabilistic_stability hn hLΞ hΞ β B hB A hA b h₀ hx
      hW hmeas hcont h0 hT hδ.le)

/-! ### Section 3.2.1, Section 3.4 & Section 4: Decision Centering, Partitions, and Conjugation -/

/-- The phase-portrait decision boundary center $h_{\mathrm{center}} = -A^{-1} b \in \mathbb{R}^m$
for an invertible readout operator $A : \mathbb{R}^m \simeq_L \mathbb{R}^{|Y|}$. -/
def naedDecisionCenter {m : ℕ} {Y : Type*}
    (A : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y) :
    EuclideanSpace ℝ (Fin m) :=
  -A.symm b

theorem naedDecisionCenter_def {m : ℕ} {Y : Type*}
    (A : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y) :
    naedDecisionCenter A b = -A.symm b := by rfl

/-- Phase-portrait logit centering: for an invertible readout $A$, $A h + b =
A(h - h_{\mathrm{center}})$ where $h_{\mathrm{center}} = -A^{-1} b$, so
$\mathrm{naedReadout}\ A\ b\ h = \sigma(A(h - h_{\mathrm{center}}))$. -/
theorem naed_centered_logits {m : ℕ} {Y : Type*} [Fintype Y]
    (A : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h : EuclideanSpace ℝ (Fin m)) :
    A h + b = A (h - naedDecisionCenter A b) ∧
      naedReadout A.toContinuousLinearMap b h = softmax (A (h - naedDecisionCenter A b)) := by
  have hlogits : A h + b = A (h - naedDecisionCenter A b) := by
    rw [naedDecisionCenter_def, sub_neg_eq_add, map_add, A.apply_symm_apply]
  exact ⟨hlogits, by rw [naedReadout_def, ContinuousLinearEquiv.coe_coe, hlogits]⟩

/-- Row-wise inner product form of centered phase-portrait logits (Figures 1 & 2, Section 3.2.1):
for an invertible readout $A : \mathbb{R}^m \simeq_L \mathbb{R}^{|Y|}$, class $i \in Y$, and
$i$-th row vector $a_i = A^{\dagger} e_i$, the $i$-th centered logit satisfies
$(A (h - h_{\mathrm{center}}))_i = \langle a_i, h - h_{\mathrm{center}} \rangle$. -/
theorem naed_centered_logits_coord {m : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]
    (A : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h : EuclideanSpace ℝ (Fin m)) (i : Y) :
    (A (h - naedDecisionCenter A b)) i =
      ⟪ContinuousLinearMap.adjoint A.toContinuousLinearMap
        (WithLp.toLp 2 (Pi.single i (1 : ℝ))), h - naedDecisionCenter A b⟫ := by
  have he_inner :
      ⟪(WithLp.toLp 2 (Pi.single i (1 : ℝ)) : EuclideanSpace ℝ Y),
          A (h - naedDecisionCenter A b)⟫ =
        (A (h - naedDecisionCenter A b)) i := by
    rw [PiLp.inner_apply]
    simp [Pi.single_apply]
  calc
    (A (h - naedDecisionCenter A b)) i
        = ⟪(WithLp.toLp 2 (Pi.single i (1 : ℝ)) : EuclideanSpace ℝ Y),
            A.toContinuousLinearMap (h - naedDecisionCenter A b)⟫ := he_inner.symm
    _ = ⟪ContinuousLinearMap.adjoint A.toContinuousLinearMap
          (WithLp.toLp 2 (Pi.single i (1 : ℝ))), h - naedDecisionCenter A b⟫ :=
        (ContinuousLinearMap.adjoint_inner_left A.toContinuousLinearMap
          (h - naedDecisionCenter A b) (WithLp.toLp 2 (Pi.single i (1 : ℝ)))).symm

/-- Softmax monotonicity between class coordinates: $\sigma(z)_j < \sigma(z)_i \iff z_j < z_i$. -/
theorem softmax_lt_softmax_iff {Y : Type*} [Fintype Y] (z : EuclideanSpace ℝ Y) (i j : Y) :
    softmax z j < softmax z i ↔ z j < z i := by
  have : Nonempty Y := ⟨i⟩
  rw [softmax_apply, softmax_apply, div_lt_div_iff_of_pos_right (sum_exp_pos z), Real.exp_lt_exp]

/-- Softmax non-strict monotonicity between class coordinates:
$\sigma(z)_j \le \sigma(z)_i \iff z_j \le z_i$. -/
theorem softmax_le_softmax_iff {Y : Type*} [Fintype Y] (z : EuclideanSpace ℝ Y) (i j : Y) :
    softmax z j ≤ softmax z i ↔ z j ≤ z i := by
  have : Nonempty Y := ⟨i⟩
  rw [softmax_apply, softmax_apply, div_le_div_iff_of_pos_right (sum_exp_pos z), Real.exp_le_exp]

/-- **Convexity of closed polyhedral decision regions** (Figures 1 & 2, ,
): for any readout $A : \mathbb{R}^m \to_L \mathbb{R}^{|Y|}$, bias $b$, and target
class $j^* \in Y$, the decision region $\{h \in \mathbb{R}^m : \forall j,\
\mathrm{naedReadout}\ A\ b\ h\ j \le \mathrm{naedReadout}\ A\ b\ h\ j^*\}$ is convex. -/
theorem convex_naedDecisionRegion {m : ℕ} {Y : Type*} [Fintype Y]
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (jstar : Y) :
    Convex ℝ {h : EuclideanSpace ℝ (Fin m) |
      ∀ j : Y, naedReadout A b h j ≤ naedReadout A b h jstar} := by
  rw [convex_iff_forall_pos]
  intro h₁ hh₁ h₂ hh₂ t s ht hs hts j
  rw [naedReadout_apply, naedReadout_apply, softmax_le_softmax_iff]
  have h1j : (A h₁ + b) j ≤ (A h₁ + b) jstar :=
    (softmax_le_softmax_iff (A h₁ + b) jstar j).mp (hh₁ j)
  have h2j : (A h₂ + b) j ≤ (A h₂ + b) jstar :=
    (softmax_le_softmax_iff (A h₂ + b) jstar j).mp (hh₂ j)
  have hcomb : ∀ k : Y, (A (t • h₁ + s • h₂) + b) k =
      t * (A h₁ + b) k + s * (A h₂ + b) k := fun k ↦ by
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      t * A h₁ k + s * A h₂ k + b k
          = t * A h₁ k + s * A h₂ k + (t + s) * b k := by rw [hts, one_mul]
      _ = t * (A h₁ k + b k) + s * (A h₂ k + b k) := by ring
  rw [hcomb j, hcomb jstar]
  exact add_le_add (mul_le_mul_of_nonneg_left h1j ht.le) (mul_le_mul_of_nonneg_left h2j hs.le)

/-- **Convexity of open strict decision regions** (Figures 1 & 2, ,
): for any readout $A : \mathbb{R}^m \to_L \mathbb{R}^{|Y|}$, bias $b$, and target
class $j^* \in Y$, the strict decision region $\{h \in \mathbb{R}^m :
\mathrm{IsUniqueMaxClass}\ (\mathrm{naedReadout}\ A\ b\ h)\ j^*\}$ is convex. -/
theorem convex_naedStrictDecisionRegion {m : ℕ} {Y : Type*} [Fintype Y]
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (jstar : Y) :
    Convex ℝ {h : EuclideanSpace ℝ (Fin m) | IsUniqueMaxClass (naedReadout A b h) jstar} := by
  rw [convex_iff_forall_pos]
  intro h₁ hh₁ h₂ hh₂ t s ht hs hts j hj
  rw [naedReadout_apply, naedReadout_apply, softmax_lt_softmax_iff]
  have h1j : (A h₁ + b) j < (A h₁ + b) jstar :=
    (softmax_lt_softmax_iff (A h₁ + b) jstar j).mp (hh₁ j hj)
  have h2j : (A h₂ + b) j < (A h₂ + b) jstar :=
    (softmax_lt_softmax_iff (A h₂ + b) jstar j).mp (hh₂ j hj)
  have hcomb : ∀ k : Y, (A (t • h₁ + s • h₂) + b) k =
      t * (A h₁ + b) k + s * (A h₂ + b) k := fun k ↦ by
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      t * A h₁ k + s * A h₂ k + b k
          = t * A h₁ k + s * A h₂ k + (t + s) * b k := by rw [hts, one_mul]
      _ = t * (A h₁ k + b k) + s * (A h₂ k + b k) := by ring
  rw [hcomb j, hcomb jstar]
  exact add_lt_add (mul_lt_mul_of_pos_left h1j ht) (mul_lt_mul_of_pos_left h2j hs)

/-- Binary phase-portrait classification decision criterion: for $Y = \mathrm{Fin}\ 2$ and an
invertible readout $A : \mathbb{R}^m \simeq_L \mathbb{R}^2$, class $0$ has strictly higher
predicted probability than class $1$ if and only if $(A(h - h_{\mathrm{center}}))_0 >
(A(h - h_{\mathrm{center}}))_1$. -/
theorem naedReadout_binary_class_iff_centered {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (b : EuclideanSpace ℝ (Fin 2)) (h : EuclideanSpace ℝ (Fin m)) :
    naedReadout A.toContinuousLinearMap b h 1 < naedReadout A.toContinuousLinearMap b h 0 ↔
      A (h - naedDecisionCenter A b) 1 < A (h - naedDecisionCenter A b) 0 := by
  rw [(naed_centered_logits A b h).2, softmax_lt_softmax_iff]

/-- Helper identity for the conjugated integrated forcing path:
$\mathrm{integratedForcingPath}\ (Q \circ_L B)\ x\ t =
Q(\mathrm{integratedForcingPath}\ B\ x\ t)$ for continuous $x$. -/
private lemma integratedForcingPath_comp_equiv {m n : ℕ}
    (Q : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) (t : ℝ) :
    integratedForcingPath (Q.toContinuousLinearMap.comp B) x t =
      Q (integratedForcingPath B x t) := by
  rw [integratedForcingPath_def, integratedForcingPath_def]
  exact Q.toContinuousLinearMap.intervalIntegral_comp_comm
    ((B.continuous.comp hx).intervalIntegrable 0 t)

/-- Helper identity for the conjugated Wiener forcing path:
$\mathrm{wienerForcingPath}\ (Q \circ_L B)\ x\ W\ t =
Q(\mathrm{wienerForcingPath}\ B\ x\ W\ t)$ for continuous $x$. -/
private lemma wienerForcingPath_comp_equiv {m n : ℕ}
    (Q : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x)
    (W : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    wienerForcingPath (Q.toContinuousLinearMap.comp B) x W t =
      Q (wienerForcingPath B x W t) := by
  rw [wienerForcingPath_eq_integratedForcingPath_add,
    wienerForcingPath_eq_integratedForcingPath_add, map_add,
    integratedForcingPath_comp_equiv Q B hx t]
  rfl

/-- General linear-drift conjugation equivariance for `ProbabilityTheory.pathwiseFlow`. -/
private lemma pathwiseFlow_linear_conjugation {m : ℕ}
    (Q : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (β : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m))
    {w w_conj : ℝ → EuclideanSpace ℝ (Fin m)} (hw : Continuous w) (hw_conj : Continuous w_conj)
    (hw_eq : ∀ s : ℝ, w_conj s = Q (w s)) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.pathwiseFlow
        (fun h ↦ (Q.toContinuousLinearMap.comp (β.comp Q.symm.toContinuousLinearMap)) (id h))
        w_conj (Q h₀) t =
      Q (ProbabilityTheory.pathwiseFlow (fun h ↦ β (id h)) w h₀ t) := by
  let β_conj := Q.toContinuousLinearMap.comp (β.comp Q.symm.toContinuousLinearMap)
  let γ := ProbabilityTheory.pathwiseFlow (fun h ↦ β (id h)) w h₀
  have hlip_id : ∀ h₁ h₂ : EuclideanSpace ℝ (Fin m), ‖id h₁ - id h₂‖ ≤ 1 * ‖h₁ - h₂‖ :=
    fun h₁ h₂ ↦ by simp
  have hlip_β := lipschitzWith_naedDrift zero_le_one hlip_id β
  have hlip_β_conj := lipschitzWith_naedDrift zero_le_one hlip_id β_conj
  have hγ_cont : Continuous γ := ProbabilityTheory.continuous_pathwiseFlow (fun h ↦ β (id h)) hw h₀
  have hsol_Qγ : ProbabilityTheory.SolvesAdditiveIntegralEqOn t (fun h ↦ β_conj (id h))
      w_conj (Q h₀) (fun s ↦ Q (γ s)) := by
    rw [ProbabilityTheory.solvesAdditiveIntegralEqOn_iff]
    refine ⟨(Q.continuous.comp hγ_cont).continuousOn, fun s _ ↦ ?_⟩
    have hγ_eq := ProbabilityTheory.pathwiseFlow_eq_integral hlip_β hw h₀ s
    change γ s = h₀ + (∫ u in (0 : ℝ)..s, β (id (γ u))) + (w s - w 0) at hγ_eq
    have hQ := congrArg Q hγ_eq
    rw [map_add, map_add, map_sub] at hQ
    have hint_β : IntervalIntegrable (fun u ↦ β (id (γ u))) volume 0 s :=
      (β.continuous.comp hγ_cont).intervalIntegrable 0 s
    have hQ_int : Q (∫ u in (0 : ℝ)..s, β (id (γ u))) =
        ∫ u in (0 : ℝ)..s, β_conj (id (Q (γ u))) := by
      rw [← ContinuousLinearEquiv.coe_coe,
        ← Q.toContinuousLinearMap.intervalIntegral_comp_comm hint_β]
      exact intervalIntegral.integral_congr fun u _ ↦ by simp [β_conj]
    rw [hQ_int, ← hw_eq s, ← hw_eq 0] at hQ
    exact hQ
  exact (ProbabilityTheory.eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn
    hlip_β_conj hw_conj hsol_Qγ ⟨ht, le_rfl⟩).symm

/-- **Linear-dictionary conjugation equivariance of NAED hidden trajectories**: for the linear
dictionary $\Xi = \mathrm{id} : \mathbb{R}^m \to \mathbb{R}^m$, any invertible continuous linear
equivalence $Q : \mathbb{R}^m \simeq_L \mathbb{R}^m$ (in particular any orthogonal transformation),
continuous input signal $x$, and $t \ge 0$, conjugating the parameters by
$\tilde{\beta} = Q \beta Q^{-1}$, $\tilde{B} = Q B$, and $\tilde{h}_0 = Q h_0$ transforms the
hidden trajectory by $\tilde{h}(t) = Q h(t)$. -/
theorem naedTrajectory_linear_conjugation {m n : ℕ}
    (Q : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (β : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m))
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) {t : ℝ} (ht : 0 ≤ t) :
    naedTrajectory id
        (Q.toContinuousLinearMap.comp (β.comp Q.symm.toContinuousLinearMap))
        (Q.toContinuousLinearMap.comp B) (Q h₀) x t =
      Q (naedTrajectory id β B h₀ x t) := by
  rw [naedTrajectory_def, naedTrajectory_def]
  exact pathwiseFlow_linear_conjugation Q β h₀ (continuous_integratedForcingPath B hx)
    (continuous_integratedForcingPath (Q.toContinuousLinearMap.comp B) hx)
    (integratedForcingPath_comp_equiv Q B hx) ht

/-- **Linear-dictionary conjugation invariance (non-identifiability) of the NAED classifier**: for
the linear dictionary $\Xi = \mathrm{id}$, any invertible transformation
$Q : \mathbb{R}^m \simeq_L \mathbb{R}^m$, continuous input signal $x$, and horizon $T \ge 0$,
the conjugated parameters $(\tilde{\beta}, \tilde{B}, \tilde{A}, b, \tilde{h}_0) =
(Q \beta Q^{-1}, Q B, A Q^{-1}, b, Q h_0)$ produce the exact same classification output
$\mathscr{C}(x)$ as $(\beta, B, A, b, h_0)$. -/
theorem naedClassifier_linear_conjugation_invariant {m n : ℕ} {Y : Type*} [Fintype Y]
    (Q : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (β : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h₀ : EuclideanSpace ℝ (Fin m))
    {T : ℝ} (hT : 0 ≤ T) {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) :
    naedClassifier id
        (Q.toContinuousLinearMap.comp (β.comp Q.symm.toContinuousLinearMap))
        (Q.toContinuousLinearMap.comp B)
        (A.comp Q.symm.toContinuousLinearMap) b (Q h₀) T x =
      naedClassifier id β B A b h₀ T x := by
  rw [naedClassifier_def, naedClassifier_def,
    naedTrajectory_linear_conjugation Q β B h₀ hx hT, naedReadout_def, naedReadout_def]
  simp

/-- **Linear-dictionary conjugation equivariance of Wiener-perturbed NAED trajectories**: for
continuous $x, W$ and $t \ge 0$, conjugating $(\beta, B, h_0)$ by $Q$ transforms
`naedWienerTrajectory` by $\tilde{h}_W(t) = Q h_W(t)$. -/
theorem naedWienerTrajectory_linear_conjugation {m n : ℕ}
    (Q : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (β : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m))
    {x W : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) (hW : Continuous W)
    {t : ℝ} (ht : 0 ≤ t) :
    naedWienerTrajectory id
        (Q.toContinuousLinearMap.comp (β.comp Q.symm.toContinuousLinearMap))
        (Q.toContinuousLinearMap.comp B) (Q h₀) x W t =
      Q (naedWienerTrajectory id β B h₀ x W t) := by
  rw [naedWienerTrajectory_def, naedWienerTrajectory_def]
  exact pathwiseFlow_linear_conjugation Q β h₀ (continuous_wienerForcingPath B hx hW)
    (continuous_wienerForcingPath (Q.toContinuousLinearMap.comp B) hx hW)
    (wienerForcingPath_comp_equiv Q B hx W) ht

/-- **Linear-dictionary conjugation invariance of the Wiener-perturbed NAED classifier**: for
continuous $x, W$ and $T \ge 0$, conjugating $(\beta, B, A, h_0)$ by $Q$ leaves
`naedWienerClassifier` invariant. -/
theorem naedWienerClassifier_linear_conjugation_invariant {m n : ℕ} {Y : Type*} [Fintype Y]
    (Q : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (β : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y)
    (b : EuclideanSpace ℝ Y) (h₀ : EuclideanSpace ℝ (Fin m))
    {T : ℝ} (hT : 0 ≤ T) {x W : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : Continuous x) (hW : Continuous W) :
    naedWienerClassifier id
        (Q.toContinuousLinearMap.comp (β.comp Q.symm.toContinuousLinearMap))
        (Q.toContinuousLinearMap.comp B)
        (A.comp Q.symm.toContinuousLinearMap) b (Q h₀) T x W =
      naedWienerClassifier id β B A b h₀ T x W := by
  rw [naedWienerClassifier_def, naedWienerClassifier_def,
    naedWienerTrajectory_linear_conjugation Q β B h₀ hx hW hT, naedReadout_def, naedReadout_def]
  simp

/-! ### Intended-Domain Joint Non-Vacuity Witness (2D Fourier Dictionary + Wiener Process) -/

/-- **Intended-domain joint non-vacuity witness** for deterministic and stochastic NAED stability:
combining the 9-element 2D Fourier dictionary ($m = 2, L = 10, K = 1, d = 9$), a nonzero dictionary
coupling $\beta$, and independent 2D Brownian motion `naedWienerSampleProcess 2` on
`naedWienerSampleMeasure 2` yields a non-degenerate 2D Fourier NAED classifier with positive
stability constant $L > 0$ satisfying the deterministic $L^1$ perturbation bound (with strictly
positive perturbation norm), coordinate `IsPreBrownianReal`, mutual independence `iIndepFun`, and
the sharp multi-dimensional Wiener tail bound. -/
theorem naed_stability_intended_domain_witness :
    let Ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 9) :=
      naedDictMap (fun (j : Fin 9) h ↦ fourierDictElem 10 ![j.val / 3, j.val % 3] h)
    let L_Ξ : ℝ := 6 * Real.pi / 5
    let β : EuclideanSpace ℝ (Fin 9) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![(EuclideanSpace.proj (1 : Fin 9) : EuclideanSpace ℝ (Fin 9) →L[ℝ] ℝ),
            (EuclideanSpace.proj (2 : Fin 9) : EuclideanSpace ℝ (Fin 9) →L[ℝ] ℝ)])
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let b : EuclideanSpace ℝ (Fin 2) := 0
    let h₀ : EuclideanSpace ℝ (Fin 2) := 0
    let T : ℝ≥0 := 1
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![Real.sin t, Real.cos t]
    let η : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    let W : Fin 2 → ℝ≥0 → (Fin 2 → ℕ → C(unitInterval, ℝ)) → ℝ :=
      naedWienerSampleProcess 2
    let P : Measure (Fin 2 → ℕ → C(unitInterval, ℝ)) :=
      naedWienerSampleMeasure 2
    let L : ℝ := naedStabilityConst ‖A‖ L_Ξ (T : ℝ) β B
    β ≠ 0 ∧ 0 < L_Ξ ∧ (∀ h₁ h₂, ‖Ξ h₁ - Ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖) ∧ 0 < L ∧
      0 < signalL1Norm (T : ℝ) η ∧
      (∀ j : Fin 2, ProbabilityTheory.IsPreBrownianReal (W j) P) ∧
      ProbabilityTheory.iIndepFun (fun j ω t ↦ W j t ω) P ∧
      ‖naedClassifier Ξ β B A b h₀ (T : ℝ) (x + η) -
          naedClassifier Ξ β B A b h₀ (T : ℝ) x‖ ≤ L * signalL1Norm (T : ℝ) η ∧
      ∀ r : ℝ, 0 ≤ r →
        let p := 2 * Real.exp (-r ^ 2 / (2 * (2 : ℝ) * (T : ℝ) * L ^ 2))
        P.real {ω | r ≤ ‖naedWienerClassifier Ξ β B A b h₀ (T : ℝ) x (wienerEuclideanPath W ω) -
            naedClassifier Ξ β B A b h₀ (T : ℝ) x‖} ≤ 1 - (1 - min 1 p) ^ 2 ∧
          1 - (1 - min 1 p) ^ 2 ≤
            2 * (2 : ℝ) * Real.exp (-r ^ 2 / (2 * (2 : ℝ) * (T : ℝ) * L ^ 2)) := by
  intro Ξ L_Ξ β B A b h₀ T x η W P L
  have hβ_ne : β ≠ 0 := fun hzero ↦ by
    have h0 := congrArg
      (fun M : EuclideanSpace ℝ (Fin 9) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
        M (WithLp.toLp 2 fun j : Fin 9 ↦ if j = 1 then (1 : ℝ) else 0) 0) hzero
    simp [β] at h0
  have hLΞ_pos : 0 < L_Ξ := by dsimp [L_Ξ]; positivity
  have hΞ_lip : ∀ h₁ h₂, ‖Ξ h₁ - Ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖ :=
    norm_naedDictMap_fourierM2K1_sub_le
  have hv_ne : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun hzero ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero; simp at h0
  have hA_ne : A ≠ 0 := fun hzero ↦
    hv_ne (congrArg (fun M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      M (WithLp.toLp 2 ![1, 0])) hzero)
  have hL_pos : 0 < L := naedStabilityConst_pos (norm_pos_iff.mpr hA_ne) L_Ξ (T : ℝ) β hA_ne
  have hx_cont : Continuous x := by
    dsimp [x]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · simpa using (by fun_prop : Continuous fun t : ℝ ↦ Real.sin t)
    · simpa using (by fun_prop : Continuous fun t : ℝ ↦ Real.cos t)
  have hη_norm_pos : 0 < signalL1Norm (T : ℝ) η := by
    rw [signalL1Norm_def]; dsimp [η, T]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    exact norm_pos_iff.mpr hv_ne
  have hW_coord : ∀ j : Fin 2, ProbabilityTheory.IsPreBrownianReal (W j) P :=
    isPreBrownianReal_naedWienerSampleProcess 2
  have hW_indep : ProbabilityTheory.iIndepFun (fun j ω t ↦ W j t ω) P :=
    iIndepFun_naedWienerSampleProcess 2
  have hdet := naed_deterministic_stability hLΞ_pos.le T.coe_nonneg hΞ_lip β B A b h₀
    hx_cont (continuous_const (y := (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))))
  have hstoch : ∀ r : ℝ, 0 ≤ r →
      let p := 2 * Real.exp (-r ^ 2 / (2 * (2 : ℝ) * (T : ℝ) * L ^ 2))
      P.real {ω | r ≤ ‖naedWienerClassifier Ξ β B A b h₀ (T : ℝ) x (wienerEuclideanPath W ω) -
          naedClassifier Ξ β B A b h₀ (T : ℝ) x‖} ≤ 1 - (1 - min 1 p) ^ 2 ∧
        1 - (1 - min 1 p) ^ 2 ≤
          2 * (2 : ℝ) * Real.exp (-r ^ 2 / (2 * (2 : ℝ) * (T : ℝ) * L ^ 2)) := fun r hr ↦
    naed_wiener_probabilistic_stability_of_indep (by decide : 1 ≤ 2) hLΞ_pos.le
      hΞ_lip β B hA_ne A hA_ne b h₀ hx_cont hW_coord hW_indep
      (stronglyMeasurable_naedWienerSampleProcess 2)
      (continuous_naedWienerSampleProcess 2)
      (naedWienerSampleProcess_zero 2)
      (zero_lt_one : (0 : ℝ≥0) < 1) hr
  exact ⟨hβ_ne, hLΞ_pos, hΞ_lip, hL_pos, hη_norm_pos, hW_coord, hW_indep, hdet, hstoch⟩

/-- **Dimension-mismatch counterexample for the Wiener stability tail bound**: taking input/state
dimension $n = m = 100$, dictionary dimension $d = 1$, $T = 1$, $z = 5$, $\Xi(h) = (h_0)$,
$\beta = 0$, $B = \mathrm{id}$, $h_0 = 0$, $x \equiv 0$, and the $100$-dimensional independent
pre-Brownian motion `naedWienerSampleProcess 100` under `naedWienerSampleMeasure 100`, the
Grönwall constant satisfies $C = 1$, yet both the $d$-dimensional Wiener supremum tail bound
$P(\sup_{0 \le s \le T} \|W_s\|_2 \ge z) \le 2 d e^{-z^2 / (2 d T)}$ and the corresponding
hidden-state tail bound fail strictly: by Chebyshev's inequality on $\sum_{j=1}^{100} W_j(1)^2$,
the left-hand side exceeds $217 / 225$, whereas the right-hand side is $2 e^{-25/2} \le 1 / 2048$.
-/
theorem naed_wiener_dim_tail_counterexample :
    let d : ℕ := 1
    let T : ℝ≥0 := 1
    let z : ℝ := 5
    let Ξ : EuclideanSpace ℝ (Fin 100) → EuclideanSpace ℝ (Fin 1) :=
      fun h ↦ WithLp.toLp 2 ![h 0]
    let L_Ξ : ℝ := 1
    let β : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 100) := 0
    let B : EuclideanSpace ℝ (Fin 100) →L[ℝ] EuclideanSpace ℝ (Fin 100) :=
      ContinuousLinearMap.id ℝ _
    let h₀ : EuclideanSpace ℝ (Fin 100) := 0
    let x : ℝ → EuclideanSpace ℝ (Fin 100) := fun _ ↦ 0
    let W : Fin 100 → ℝ≥0 → (Fin 100 → ℕ → C(unitInterval, ℝ)) → ℝ :=
      naedWienerSampleProcess 100
    let P : Measure (Fin 100 → ℕ → C(unitInterval, ℝ)) :=
      naedWienerSampleMeasure 100
    IsProbabilityMeasure P ∧
      (∀ j : Fin 100, ProbabilityTheory.IsPreBrownianReal (W j) P) ∧
      ProbabilityTheory.iIndepFun (fun j ω t ↦ W j t ω) P ∧
      (∀ j ω, Continuous (W j · ω)) ∧
      (∀ j ω, W j 0 ω = 0) ∧
      B ≠ 0 ∧ 0 < L_Ξ ∧ (∀ h₁ h₂, ‖Ξ h₁ - Ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖) ∧
      naedGronwallConst L_Ξ (T : ℝ) β B = 1 ∧
      ¬ (P.real {ω | z ≤ pathRunningSupNorm (T : ℝ) (wienerEuclideanPath W ω)} ≤
        2 * (d : ℝ) * Real.exp (-z ^ 2 / (2 * (d : ℝ) * (T : ℝ)))) ∧
      ¬ (P.real {ω | z ≤ ‖naedWienerTrajectory Ξ β B h₀ x (wienerEuclideanPath W ω) (T : ℝ) -
          naedTrajectory Ξ β B h₀ x (T : ℝ)‖} ≤
        2 * (d : ℝ) * Real.exp (-z ^ 2 /
          (2 * (d : ℝ) * (T : ℝ) * (naedGronwallConst L_Ξ (T : ℝ) β B) ^ 2))) := by
  intro d T z Ξ L_Ξ β B h₀ x W P
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_naedWienerSampleMeasure 100
  have hW : ∀ j : Fin 100, ProbabilityTheory.IsPreBrownianReal (W j) P :=
    isPreBrownianReal_naedWienerSampleProcess 100
  have hW_indep : ProbabilityTheory.iIndepFun (fun j ω t ↦ W j t ω) P :=
    iIndepFun_naedWienerSampleProcess 100
  have hmeas : ∀ j : Fin 100, ∀ t : ℝ≥0, StronglyMeasurable (W j t) :=
    stronglyMeasurable_naedWienerSampleProcess 100
  have hcont : ∀ j : Fin 100, ∀ ω, Continuous (W j · ω) :=
    continuous_naedWienerSampleProcess 100
  have h0 : ∀ j : Fin 100, ∀ ω, W j 0 ω = 0 :=
    naedWienerSampleProcess_zero 100
  have hv_ne :
      (WithLp.toLp 2 (fun _ : Fin 100 ↦ (1 : ℝ)) : EuclideanSpace ℝ (Fin 100)) ≠ 0 := by
    intro hzero
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 100) ↦ v 0) hzero
    simp at h0'
  have hB_ne : B ≠ 0 := fun hzero ↦
    hv_ne (congrArg (fun M : EuclideanSpace ℝ (Fin 100) →L[ℝ] EuclideanSpace ℝ (Fin 100) ↦
      M (WithLp.toLp 2 (fun _ : Fin 100 ↦ (1 : ℝ)))) hzero)
  have hLΞ_pos : 0 < L_Ξ := by dsimp [L_Ξ]; norm_num
  have hΞ_lip : ∀ h₁ h₂, ‖Ξ h₁ - Ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖ := fun h₁ h₂ ↦ by
    have hnorm_eq : ‖Ξ h₁ - Ξ h₂‖ = |h₁ 0 - h₂ 0| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_one, sq_abs]
      simp [Ξ]
    have hcoord : |h₁ 0 - h₂ 0| ≤ ‖h₁ - h₂‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (h₁ - h₂) 0
    rw [hnorm_eq]
    dsimp [L_Ξ]
    linarith
  have hgron_eq : naedGronwallConst L_Ξ (T : ℝ) β B = 1 := by
    rw [naedGronwallConst_def]
    have hB_norm : ‖B‖ = 1 := ContinuousLinearMap.norm_id
    simp [hB_norm, β]
  let Y : Fin 100 → (Fin 100 → ℕ → C(unitInterval, ℝ)) → ℝ := fun j ω ↦ (W j 1 ω) ^ 2
  let S : (Fin 100 → ℕ → C(unitInterval, ℝ)) → ℝ := fun ω ↦ ∑ j : Fin 100, Y j ω
  have hY_memLp : ∀ j : Fin 100, MemLp (Y j) 2 P := fun j ↦
    (hW j).memLp_pow_eval 1 2 (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have hS_memLp : MemLp S 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦ hY_memLp j
  have hY_mean : ∀ j : Fin 100, ∫ ω, Y j ω ∂P = 1 := fun j ↦ by
    simpa [Y] using (hW j).integral_sq_eval 1
  have hY_sq_mean : ∀ j : Fin 100, ∫ ω, (Y j ^ 2) ω ∂P = 3 := fun j ↦ by
    have hpow4 := (hW j).integral_pow_four_sub_of_le (zero_le : (0 : ℝ≥0) ≤ 1)
    have hcongr : (fun ω ↦ (Y j ^ 2) ω) = fun ω ↦ (W j 1 ω - W j 0 ω) ^ 4 := by
      ext ω
      simp [Y, h0 j ω]
      ring
    rw [hcongr, hpow4]
    norm_num
  have hY_var : ∀ j : Fin 100, variance (Y j) P = 2 := fun j ↦ by
    rw [ProbabilityTheory.variance_eq_sub (hY_memLp j), hY_sq_mean j, hY_mean j]
    norm_num
  have hS_mean : ∫ ω, S ω ∂P = 100 := by
    dsimp [S]
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hW j).integrable_pow_eval 1 2,
      Finset.sum_congr rfl fun j _ ↦ hY_mean j]
    norm_num
  let φ : (ℝ≥0 → ℝ) → ℝ := fun f ↦ (f 1) ^ 2
  have hφ_meas : Measurable φ := (measurable_pi_apply (1 : ℝ≥0)).pow_const 2
  have hS_var : variance S P = 200 := by
    dsimp [S]
    rw [ProbabilityTheory.variance_fun_sum hY_memLp]
    have hcov : ∀ i j : Fin 100, cov[Y i, Y j; P] = if i = j then (2 : ℝ) else 0 := by
      intro i j
      split_ifs with hij
      · subst hij
        rw [ProbabilityTheory.covariance_self (hY_memLp i).aemeasurable, hY_var i]
      · have hindep_ij : IndepFun (Y i) (Y j) P :=
          (hW_indep.indepFun hij).comp hφ_meas hφ_meas
        exact hindep_ij.covariance_eq_zero (hY_memLp i) (hY_memLp j)
    simp [hcov]
    norm_num
  have hcheb : P.real {ω | (75 : ℝ) ≤ |S ω - 100|} ≤ 8 / 225 := by
    have hc := ProbabilityTheory.meas_ge_le_variance_div_sq hS_memLp (by norm_num : (0 : ℝ) < 75)
    change P {ω | (75 : ℝ) ≤ |S ω - ∫ ω', S ω' ∂P|} ≤
      ENNReal.ofReal (variance S P / 75 ^ 2) at hc
    rw [hS_mean, hS_var] at hc
    have hreal : P.real {ω | (75 : ℝ) ≤ |S ω - 100|} ≤ (ENNReal.ofReal (200 / 75 ^ 2)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hc
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    linarith
  have hnorm_sq : ∀ ω, ‖wienerEuclideanPath W ω 1‖ ^ 2 = S ω := fun ω ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [S, Y, wienerEuclideanPath_apply]
  have hsub_lt : {ω | ‖wienerEuclideanPath W ω 1‖ < 5} ⊆ {ω | (75 : ℝ) ≤ |S ω - 100|} := by
    intro ω hω
    rw [mem_ofPred_eq] at hω ⊢
    have hsq_lt : S ω < 25 := by
      rw [← hnorm_sq ω]
      have hnn : 0 ≤ ‖wienerEuclideanPath W ω 1‖ := norm_nonneg _
      nlinarith
    exact le_trans (by linarith) (neg_le_abs (S ω - 100))
  have hprob_lt : P.real {ω | ‖wienerEuclideanPath W ω 1‖ < 5} ≤ 8 / 225 :=
    (measureReal_mono hsub_lt (measure_ne_top P _)).trans hcheb
  have hmeas_path1 : Measurable (fun ω ↦ wienerEuclideanPath W ω 1) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 100 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun j ↦ (hmeas j (1 : ℝ).toNNReal).measurable)
  have hmeas_ge : MeasurableSet {ω | (5 : ℝ) ≤ ‖wienerEuclideanPath W ω 1‖} :=
    (continuous_norm.measurable.comp hmeas_path1) measurableSet_Ici
  have hprob_norm_ge : (217 : ℝ) / 225 ≤ P.real {ω | (5 : ℝ) ≤ ‖wienerEuclideanPath W ω 1‖} := by
    have hcompl_eq : {ω | ‖wienerEuclideanPath W ω 1‖ < 5} =
        {ω | (5 : ℝ) ≤ ‖wienerEuclideanPath W ω 1‖}ᶜ := by
      ext ω
      simp
    have hcompl := measureReal_compl (μ := P) hmeas_ge
    rw [← hcompl_eq] at hcompl
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hcompl
    rw [measureReal_def] at hprob_lt ⊢
    linarith
  have hexp_bound : 2 * Real.exp (-(25 / 2 : ℝ)) ≤ 1 / 2048 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he12 : (2 : ℝ) ^ 12 ≤ Real.exp 12 := by
      calc (2 : ℝ) ^ 12 ≤ (Real.exp 1) ^ 12 := by gcongr
        _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp_le : (Real.exp (25 / 2 : ℝ))⁻¹ ≤ (Real.exp 12)⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by norm_num)
    have hinv_le : (Real.exp 12)⁻¹ ≤ ((2 : ℝ) ^ 12)⁻¹ :=
      inv_anti₀ (by positivity) he12
    calc 2 * Real.exp (-(25 / 2 : ℝ))
        = 2 * (Real.exp (25 / 2 : ℝ))⁻¹ := by rw [Real.exp_neg]
      _ ≤ 2 * ((2 : ℝ) ^ 12)⁻¹ := mul_le_mul_of_nonneg_left (hexp_le.trans hinv_le) (by norm_num)
      _ = 1 / 2048 := by norm_num
  have hsup_ge : (217 : ℝ) / 225 ≤
      P.real {ω | (5 : ℝ) ≤ pathRunningSupNorm 1 (wienerEuclideanPath W ω)} := by
    have hsub : {ω | (5 : ℝ) ≤ ‖wienerEuclideanPath W ω 1‖} ⊆
        {ω | (5 : ℝ) ≤ pathRunningSupNorm 1 (wienerEuclideanPath W ω)} := by
      intro ω hω
      rw [mem_ofPred_eq] at hω ⊢
      have hWω_cont : Continuous (wienerEuclideanPath W ω) :=
        continuous_wienerEuclideanPath fun j ↦ hcont j ω
      have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      exact hω.trans (le_pathRunningSupNorm_of_mem_Icc h1_mem hWω_cont)
    exact hprob_norm_ge.trans (measureReal_mono hsub (measure_ne_top P _))
  have hnot_sup :
      ¬ (P.real {ω | z ≤ pathRunningSupNorm (T : ℝ) (wienerEuclideanPath W ω)} ≤
        2 * (d : ℝ) * Real.exp (-z ^ 2 / (2 * (d : ℝ) * (T : ℝ)))) := by
    intro hle
    dsimp [d, T, z] at hle
    norm_num at hle
    linarith
  have hlip_zero : LipschitzWith 0 (fun h ↦ β (Ξ h)) :=
    LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ by simp [β]
  have hβ_zero : ∀ w : EuclideanSpace ℝ (Fin 100), β (Ξ w) = 0 := fun _ ↦ by simp [β]
  have htraj_zero : naedTrajectory Ξ β B h₀ x (T : ℝ) = 0 := by
    rw [naedTrajectory_def, ProbabilityTheory.pathwiseFlow_eq_integral hlip_zero
      (continuous_integratedForcingPath B continuous_const)]
    have hw_zero : ∀ t : ℝ, integratedForcingPath B x t = 0 := fun t ↦ by
      rw [integratedForcingPath_def]
      dsimp [x]
      simp
    have h_int0 : (∫ s in (0 : ℝ)..(T : ℝ),
        β (Ξ (ProbabilityTheory.pathwiseFlow (fun h ↦ β (Ξ h))
          (integratedForcingPath B x) h₀ s))) = 0 := by
      simp_rw [hβ_zero]
      simp
    rw [h_int0, hw_zero (T : ℝ), hw_zero 0]
    simp [h₀]
  have hwiener_traj (ω : Fin 100 → ℕ → C(unitInterval, ℝ)) :
      naedWienerTrajectory Ξ β B h₀ x (wienerEuclideanPath W ω) (T : ℝ) =
        wienerEuclideanPath W ω 1 := by
    have hWω_cont : Continuous (wienerEuclideanPath W ω) :=
      continuous_wienerEuclideanPath fun j ↦ hcont j ω
    have hWω_zero : wienerEuclideanPath W ω 0 = 0 :=
      wienerEuclideanPath_zero fun j ↦ h0 j ω
    rw [naedWienerTrajectory_def, ProbabilityTheory.pathwiseFlow_eq_integral hlip_zero
      (continuous_wienerForcingPath B continuous_const hWω_cont)]
    have hwf : ∀ t : ℝ, wienerForcingPath B x (wienerEuclideanPath W ω) t =
        wienerEuclideanPath W ω t := fun t ↦ by
      rw [wienerForcingPath_def]
      dsimp [x, B]
      simp
    have h_int0 : (∫ s in (0 : ℝ)..(T : ℝ),
        β (Ξ (ProbabilityTheory.pathwiseFlow (fun h ↦ β (Ξ h))
          (wienerForcingPath B x (wienerEuclideanPath W ω)) h₀ s))) = 0 := by
      simp_rw [hβ_zero]
      simp
    rw [h_int0, hwf (T : ℝ), hwf 0, hWω_zero]
    simp [h₀, T]
  have hnot_hidden :
      ¬ (P.real {ω | z ≤ ‖naedWienerTrajectory Ξ β B h₀ x (wienerEuclideanPath W ω) (T : ℝ) -
          naedTrajectory Ξ β B h₀ x (T : ℝ)‖} ≤
        2 * (d : ℝ) * Real.exp (-z ^ 2 /
          (2 * (d : ℝ) * (T : ℝ) * (naedGronwallConst L_Ξ (T : ℝ) β B) ^ 2))) := by
    intro hle
    have hset_eq : {ω | z ≤ ‖naedWienerTrajectory Ξ β B h₀ x (wienerEuclideanPath W ω) (T : ℝ) -
          naedTrajectory Ξ β B h₀ x (T : ℝ)‖} =
        {ω | (5 : ℝ) ≤ ‖wienerEuclideanPath W ω 1‖} := by
      ext ω
      simp [hwiener_traj ω, htraj_zero, z]
    rw [hset_eq, hgron_eq] at hle
    dsimp [d, T, z] at hle
    norm_num at hle
    linarith
  exact ⟨hP, hW, hW_indep, hcont, h0, hB_ne, hLΞ_pos, hΞ_lip, hgron_eq, hnot_sup, hnot_hidden⟩

end Papers.arxiv_2011_11096
