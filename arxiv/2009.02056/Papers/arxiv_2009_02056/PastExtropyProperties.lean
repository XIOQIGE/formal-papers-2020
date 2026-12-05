module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osman Kamari, Francesco Buono, "On extropy
   of past lifetime distribution", arXiv:2009.02056v1, https://arxiv.org/abs/2009.02056, DOI:
   https://doi.org/10.1007/s11587-020-00488-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Extropy.PastLifetime
public import TauCeti.Probability.Cdf.Density
public import TauCeti.Probability.Density

import TauCeti.Probability.Quantile

/-!
# Dynamic Past Extropy, Reversed Hazard Rate, and Quantile Monotonicity

This module formalizes the foundational definitions and general characterizations from Sections 1
and 2 of Kamari and Buono (`arXiv:2009.02056v1`, *On extropy of past lifetime distribution*),
building on the Lebesgue extropy, dynamic past/residual extropy, and stochastic-order APIs in
`PaperLib.InformationTheory.Extropy.PastLifetime`:

- Section 1 integral representations for nonnegative lifetimes: Lebesgue extropy over `(0, ∞)`
  (`extropy_eq_integral_Ioi_of_nonneg`), residual lifetime density and shifted integral
  (`residualLifetimeMeasure_eq_withDensity`, `residualExtropy_eq_integral_shifted_Ioi`, beside
  `residualExtropy_eq_integral_of_eq_withDensity`), past lifetime density truncated to `(0, t)` and
  interval-integral extropy (`pastLifetimeMeasure_eq_withDensity_Ioo_of_nonneg`,
  `pastExtropy_eq_integral_Ioo_of_nonneg`), and asymptotic limit `tendsto_pastExtropy_atTop_of_sq`
  (Remark 1).
- Functional decomposition `F(t)^2 J({}_t X) + \overline{F}(t)^2 J(X_t) = J(X)`
  (`cdf_sq_mul_pastExtropy_add_survivalFun_sq_mul_residualExtropy_of_eq_withDensity`) and the
  `\tau(t)` representation `pastExtropy_eq_neg_reversedHazardRate_sq_div_mul_intervalIntegral`.
- Definition 1 (`IsIncreasingPastExtropyOn`, `IsDecreasingPastExtropyOn` and their `@[simp]` /
  monotonicity API).
- Theorem 2.1: differential equation (`hasDerivAt_pastExtropy`), increasing iff
  `isIncreasingPastExtropyOn_iff_le_neg_quarter_reversedHazardRate`, decreasing iff with explicit
  density-positivity guard `isDecreasingPastExtropyOn_iff_neg_quarter_reversedHazardRate_le`, and
  the continuous-density counterexample `twoTentMeasure` demonstrating that strict density
  positivity `0 < f t` cannot be omitted on `[1, 2]`.
- Theorem 2.2: finite-interval ODE solution
  `pastExtropy_eq_intervalIntegral_reversedHazardRate`, tail-integral formula Eq. (6)
  (`pastExtropy_eq_integral_reversedHazardRate`), and uniqueness from `\tau` restricted to
  `(0, ∞)` (`pastExtropy_eq_of_reversedHazardRate_ae_eq_Ioi`).
- Definition 2, Remark 2, and Theorem 2.3: ratio-decreasing criterion for likelihood-ratio order
  (`isLikelihoodRatioDominated_of_antitoneOn_div`), stochastic-order survival and expectation
  characterizations (`isStochasticallyDominated_iff_survivalFun_le`,
  `isStochasticallyDominated_iff_survivalFun_le_of_nonneg`,
  `isStochasticallyDominated_withDensity_of_antitoneOn_div`,
  `isStochasticallyDominated_iff_forall_integral_antitone`,
  `isStochasticallyDominated_iff_forall_integral_monotone`), quantile integral identity
  (`pastExtropy_eq_neg_div_mul_integral_quantile_Ioo`), and quantile monotonicity criteria
  (`isIncreasingPastExtropyOn_of_antitoneOn_comp_quantile`,
  `isIncreasingPastExtropyOn_Ioi_zero_of_antitoneOn_comp_quantile`).

## Main declarations

- `Papers.arxiv_2009_02056.extropy_eq_integral_Ioi_of_nonneg`
- `Papers.arxiv_2009_02056.residualLifetimeMeasure_eq_withDensity`
- `Papers.arxiv_2009_02056.residualExtropy_eq_integral_shifted_Ioi`
- `Papers.arxiv_2009_02056.pastLifetimeMeasure_eq_withDensity_Ioo_of_nonneg`
- `Papers.arxiv_2009_02056.pastExtropy_eq_integral_Ioo_of_nonneg`
- `Papers.arxiv_2009_02056.tendsto_pastExtropy_atTop_of_sq`
- `cdf_sq_mul_pastExtropy_add_survivalFun_sq_mul_residualExtropy_of_eq_withDensity`
- `Papers.arxiv_2009_02056.pastExtropy_eq_neg_reversedHazardRate_sq_div_mul_intervalIntegral`
- `Papers.arxiv_2009_02056.IsIncreasingPastExtropyOn`,
  `Papers.arxiv_2009_02056.IsDecreasingPastExtropyOn`
- `Papers.arxiv_2009_02056.isIncreasingPastExtropyOn_iff_le_neg_quarter_reversedHazardRate`
- `Papers.arxiv_2009_02056.isDecreasingPastExtropyOn_iff_neg_quarter_reversedHazardRate_le`
- `Papers.arxiv_2009_02056.twoTentDensity`, `Papers.arxiv_2009_02056.twoTentMeasure`
- `Papers.arxiv_2009_02056.isProbabilityMeasure_twoTentMeasure`
- `Papers.arxiv_2009_02056.twoTentMeasure_Iio_zero`
- `Papers.arxiv_2009_02056.not_neg_quarter_reversedHazardRate_le_pastExtropy_twoTentMeasure`
- `Papers.arxiv_2009_02056.pastExtropy_eq_intervalIntegral_reversedHazardRate`
- `Papers.arxiv_2009_02056.pastExtropy_eq_integral_reversedHazardRate`
- `Papers.arxiv_2009_02056.pastExtropy_eq_of_reversedHazardRate_ae_eq_Ioi`
- `Papers.arxiv_2009_02056.isLikelihoodRatioDominated_of_antitoneOn_div`
- `Papers.arxiv_2009_02056.isStochasticallyDominated_iff_survivalFun_le`
- `Papers.arxiv_2009_02056.isStochasticallyDominated_iff_survivalFun_le_of_nonneg`
- `Papers.arxiv_2009_02056.isStochasticallyDominated_withDensity_of_antitoneOn_div`
- `Papers.arxiv_2009_02056.isStochasticallyDominated_iff_forall_integral_antitone`
- `Papers.arxiv_2009_02056.isStochasticallyDominated_iff_forall_integral_monotone`
- `Papers.arxiv_2009_02056.pastExtropy_eq_neg_div_mul_integral_quantile_Ioo`
- `Papers.arxiv_2009_02056.isIncreasingPastExtropyOn_of_antitoneOn_comp_quantile`
- `Papers.arxiv_2009_02056.isIncreasingPastExtropyOn_Ioi_zero_of_antitoneOn_comp_quantile`

## Source correspondence

- `kamaribuono.tex` (`arXiv:2009.02056v1`, Sections 1–2): Eq. (2), Eq. (3), Eq. (4), Remark 1,
  Eq. (5), functional relation (L197), `\tau(t)` rewrite (L209), Definition 1, Theorem 2.1,
  Theorem 2.2 (finite-interval ODE L247 and Eq. (6)), Definition 2, Remark 2, and Theorem 2.3.
-/

public section

open Filter PaperLib.InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2009_02056

/-! ### Nonnegative-Support Density Formulas and Asymptotics -/

section NonnegativeRepresentations

private lemma ae_zero_Iio_zero_of_measure_Iio_zero {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) :
    f =ᵐ[volume.restrict (Set.Iio 0)] 0 := by
  have hle : (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (Set.Iio 0) = 0 := hμ ▸ h0
  rw [withDensity_apply _ measurableSet_Iio,
    lintegral_eq_zero_iff' (hfm.ennreal_ofReal.mono_measure Measure.restrict_le_self)] at hle
  filter_upwards [hle, ae_restrict_of_ae hnn] with x hx hfx
  have hto := congrArg ENNReal.toReal hx
  simpa [ENNReal.toReal_ofReal hfx] using hto

/-- Lebesgue extropy of a nonnegative variable presented by a nonnegative density `f` with
`μ (Set.Iio 0) = 0` equals `-(1 / 2) * ∫ x in Ioi 0, f x ^ 2`. -/
theorem extropy_eq_integral_Ioi_of_nonneg {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) :
    extropy μ = -(1 / 2 : ℝ) * ∫ x in Set.Ioi 0, f x ^ 2 := by
  have hzero_ae : (fun x ↦ f x ^ 2) =ᵐ[volume.restrict (Set.Iio 0)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [ae_zero_Iio_zero_of_measure_Iio_zero hμ hfm hnn h0] with x hx
    simp [hx]
  have hint0 : ∫ x in Set.Iio (0 : ℝ), f x ^ 2 = 0 := by
    rw [integral_congr_ae hzero_ae, integral_zero]
  have hsplit : ∫ x, f x ^ 2 = ∫ x in Set.Ioi (0 : ℝ), f x ^ 2 := by
    by_cases hIoi : IntegrableOn (fun x ↦ f x ^ 2) (Set.Ioi 0) volume
    · have hunion : Set.Iio (0 : ℝ) ∪ Set.Ioi 0 = ({(0 : ℝ)} : Set ℝ)ᶜ := by
        ext x
        simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
        exact lt_or_lt_iff_ne
      have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi 0) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
      have hIio_int : IntegrableOn (fun x ↦ f x ^ 2) (Set.Iio 0) volume :=
        integrableOn_zero.congr_fun_ae hzero_ae.symm
      have hcompl : (({(0 : ℝ)} : Set ℝ)ᶜ : Set ℝ) =ᵐ[volume] Set.univ := ae_eq_univ.2 (by simp)
      rw [← setIntegral_univ, ← setIntegral_congr_set hcompl, ← hunion,
        setIntegral_union hdisj measurableSet_Ioi hIio_int hIoi, hint0, zero_add]
    · have hnot : ¬ Integrable (fun x ↦ f x ^ 2) volume := fun h ↦ hIoi h.integrableOn
      rw [integral_undef hnot, integral_undef hIoi]
  rw [extropy_eq_of_eq_withDensity hμ hfm hnn, hsplit]

private lemma measurePreserving_add_const (t : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ x + t) volume volume :=
  MeasureTheory.measurePreserving_add_right volume t

private lemma measurePreserving_sub_const_right (t : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ t - x) volume volume := by
  refine ⟨by fun_prop, ?_⟩
  have hfun : (fun x : ℝ ↦ t - x) = (· + t) ∘ ((-1 : ℝ) * ·) := by
    funext x; dsimp only [Function.comp_apply]; ring
  rw [hfun, ← Measure.map_map (measurable_add_const t) (measurable_const_mul (-1 : ℝ)),
    Real.map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0),
    show |(-1 : ℝ)⁻¹| = (1 : ℝ) by norm_num,
    ENNReal.ofReal_one, one_smul, map_add_right_eq_self]

/-- Density of the residual lifetime measure. Whenever `0 < survivalFun μ t` and `μ` has
nonnegative Lebesgue density `f`, `residualLifetimeMeasure μ t` is presented on `(0, ∞)` by the
shifted conditional density `x ↦ f (x + t) / survivalFun μ t`. -/
theorem residualLifetimeMeasure_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {t : ℝ} (htS : 0 < survivalFun μ t) :
    residualLifetimeMeasure μ t = volume.withDensity fun x ↦
      ENNReal.ofReal ((Set.Ioi 0).indicator (fun x ↦ f (x + t) / survivalFun μ t) x) := by
  have hm_sub : Measurable (fun x : ℝ ↦ x - t) := by fun_prop
  have hm_add : Measurable (fun x : ℝ ↦ x + t) := by fun_prop
  have hmeas_Ioi : μ (Set.Ioi t) = ENNReal.ofReal (survivalFun μ t) := by
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hcond_eq : ProbabilityTheory.cond μ (Set.Ioi t) =
      volume.withDensity ((ENNReal.ofReal (survivalFun μ t))⁻¹ •
        (Set.Ioi t).indicator fun x ↦ ENNReal.ofReal (f x)) := by
    calc ProbabilityTheory.cond μ (Set.Ioi t)
        = (ENNReal.ofReal (survivalFun μ t))⁻¹ • μ.restrict (Set.Ioi t) := by
            rw [ProbabilityTheory.cond, hmeas_Ioi]
      _ = (ENNReal.ofReal (survivalFun μ t))⁻¹ •
            ((volume.restrict (Set.Ioi t)).withDensity fun x ↦ ENNReal.ofReal (f x)) := by
            rw [hμ, restrict_withDensity measurableSet_Ioi]
      _ = (ENNReal.ofReal (survivalFun μ t))⁻¹ •
            volume.withDensity ((Set.Ioi t).indicator fun x ↦ ENNReal.ofReal (f x)) := by
            rw [← withDensity_indicator measurableSet_Ioi]
      _ = volume.withDensity ((ENNReal.ofReal (survivalFun μ t))⁻¹ •
            (Set.Ioi t).indicator fun x ↦ ENNReal.ofReal (f x)) :=
            (withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr htS).ne')).symm
  rw [residualLifetimeMeasure_def, hcond_eq]
  ext s hs
  rw [Measure.map_apply hm_sub hs, withDensity_apply _ (hm_sub hs), withDensity_apply _ hs]
  have hpre_eq : ∀ᵐ x ∂volume.restrict s,
      ((ENNReal.ofReal (survivalFun μ t))⁻¹ •
        (Set.Ioi t).indicator fun z ↦ ENNReal.ofReal (f z)) (x + t) =
      ENNReal.ofReal ((Set.Ioi 0).indicator (fun x ↦ f (x + t) / survivalFun μ t) x) := by
    have hnn_add : ∀ᵐ x ∂volume, 0 ≤ f (x + t) :=
      (measurePreserving_add_const t).quasiMeasurePreserving.ae hnn
    filter_upwards [ae_restrict_of_ae hnn_add] with x hfx
    by_cases hx0 : (0 : ℝ) < x
    · have hxt : x + t ∈ Set.Ioi t := mem_Ioi.mpr (by linarith)
      rw [Set.indicator_of_mem hx0, Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hxt,
        div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr htS.le),
        ENNReal.ofReal_inv_of_pos htS]
    · have hxt : x + t ∉ Set.Ioi t := by
        simp only [mem_Ioi, not_lt] at hx0 ⊢
        linarith
      rw [Set.indicator_of_notMem hx0, Pi.smul_apply, smul_eq_mul, Set.indicator_of_notMem hxt,
        mul_zero, ENNReal.ofReal_zero]
  have hpush : ∫⁻ x in (fun x : ℝ ↦ x - t) ⁻¹' s,
      ((ENNReal.ofReal (survivalFun μ t))⁻¹ •
        (Set.Ioi t).indicator fun z ↦ ENNReal.ofReal (f z)) x =
      ∫⁻ x in s, ((ENNReal.ofReal (survivalFun μ t))⁻¹ •
        (Set.Ioi t).indicator fun z ↦ ENNReal.ofReal (f z)) (x + t) := by
    let g : ℝ → ℝ≥0∞ := (ENNReal.ofReal (survivalFun μ t))⁻¹ •
      (Set.Ioi t).indicator fun z ↦ ENNReal.ofReal (f z)
    let F : ℝ → ℝ≥0∞ := ((fun x : ℝ ↦ x - t) ⁻¹' s).indicator g
    have hmp : MeasurePreserving (fun x : ℝ ↦ x + t) volume volume :=
      measurePreserving_add_const t
    have hF_meas : AEMeasurable F ((volume : Measure ℝ).map (fun x ↦ x + t)) := by
      rw [hmp.map_eq]
      exact ((hfm.ennreal_ofReal.indicator measurableSet_Ioi).const_smul _).indicator
        (hm_sub hs)
    calc ∫⁻ x in (fun x : ℝ ↦ x - t) ⁻¹' s, g x
        = ∫⁻ x, F x := (lintegral_indicator (hm_sub hs) g).symm
      _ = ∫⁻ x, F x ∂((volume : Measure ℝ).map (fun x ↦ x + t)) := by rw [hmp.map_eq]
      _ = ∫⁻ x, F (x + t) := lintegral_map' hF_meas hm_add.aemeasurable
      _ = ∫⁻ x, s.indicator (fun x ↦ g (x + t)) x :=
            lintegral_congr fun x ↦ by
              by_cases hx : x ∈ s <;> simp [F, hx]
      _ = ∫⁻ x in s, g (x + t) := lintegral_indicator hs (fun x ↦ g (x + t))
  rw [hpush, lintegral_congr_ae hpre_eq]

/-- For `0 < survivalFun μ t`, residual extropy equals the shifted density integral
`-(1 / 2) * ∫ x in Ioi 0, (f (x + t) / survivalFun μ t) ^ 2`. -/
theorem residualExtropy_eq_integral_shifted_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {t : ℝ} (htS : 0 < survivalFun μ t) :
    residualExtropy μ t = -(1 / 2 : ℝ) * ∫ x in Set.Ioi 0, (f (x + t) / survivalFun μ t) ^ 2 := by
  let g : ℝ → ℝ := (Set.Ioi 0).indicator fun x ↦ f (x + t) / survivalFun μ t
  have hgm : AEMeasurable g :=
    ((hfm.comp_quasiMeasurePreserving
      (measurePreserving_add_const t).quasiMeasurePreserving).div_const _).indicator
      measurableSet_Ioi
  have hgnn : 0 ≤ᵐ[volume] g := by
    filter_upwards [(measurePreserving_add_const t).quasiMeasurePreserving.ae hnn] with x hx
    by_cases hx0 : (0 : ℝ) < x
    · simp [g, hx0, div_nonneg hx htS.le]
    · simp [g, hx0]
  rw [residualExtropy_def, extropy_eq_of_eq_withDensity
    (residualLifetimeMeasure_eq_withDensity hμ hfm hnn htS) hgm hgnn]
  have h_univ : ∫ x, g x ^ 2 = ∫ x in Set.Ioi 0, (f (x + t) / survivalFun μ t) ^ 2 := by
    have hfun : (fun x ↦ g x ^ 2) =
        (Set.Ioi 0).indicator fun x ↦ (f (x + t) / survivalFun μ t) ^ 2 := by
      funext x
      by_cases hx0 : (0 : ℝ) < x <;> simp [g, hx0]
    rw [hfun, integral_indicator measurableSet_Ioi]
  rw [h_univ]

/-- Truncated density of past lifetime on `(0, t)`. When `μ (Iio 0) = 0` and `0 < cdf μ t`,
`pastLifetimeMeasure μ t` is presented by the indicator on `Ioo 0 t` of
`x ↦ f (t - x) / cdf μ t`. -/
theorem pastLifetimeMeasure_eq_withDensity_Ioo_of_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) {t : ℝ} (htF : 0 < cdf μ t) :
    pastLifetimeMeasure μ t = volume.withDensity fun x ↦
      ENNReal.ofReal ((Set.Ioo 0 t).indicator (fun x ↦ f (t - x) / cdf μ t) x) := by
  have hzero : f =ᵐ[volume.restrict (Set.Iio 0)] 0 :=
    ae_zero_Iio_zero_of_measure_Iio_zero hμ hfm hnn h0
  have hmp : MeasurePreserving (fun x : ℝ ↦ t - x) volume volume :=
    measurePreserving_sub_const_right t
  have hzero_Ioi : (fun x ↦ f (t - x)) =ᵐ[volume.restrict (Set.Ioi t)] fun _ ↦ (0 : ℝ) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    have hpre : ∀ᵐ y ∂volume, y ∈ Set.Iio (0 : ℝ) → f y = 0 :=
      (ae_restrict_iff' measurableSet_Iio).mp hzero
    filter_upwards [hmp.quasiMeasurePreserving.ae hpre] with x hx (hxt : t < x)
    exact hx (show t - x < 0 by linarith)
  rw [pastLifetimeMeasure_eq_withDensity hμ hfm hnn htF]
  refine withDensity_congr_ae ?_
  have hae_Ioi : ∀ᵐ x ∂volume, x ∈ Set.Ioi t → f (t - x) = 0 :=
    (ae_restrict_iff' measurableSet_Ioi).mp hzero_Ioi
  filter_upwards [hae_Ioi, volume.ae_ne t] with x hx_gt hx_ne
  by_cases hx0 : (0 : ℝ) < x
  · rcases lt_or_gt_of_ne hx_ne with hxt | htx
    · have hmem : x ∈ Set.Ioo 0 t := ⟨hx0, hxt⟩
      rw [Set.indicator_of_mem hx0, Set.indicator_of_mem hmem]
    · have hnot : x ∉ Set.Ioo 0 t := fun h ↦ absurd h.2 (not_lt.mpr htx.le)
      rw [Set.indicator_of_mem hx0, Set.indicator_of_notMem hnot, hx_gt htx, zero_div]
  · have hnot : x ∉ Set.Ioo 0 t := fun h ↦ hx0 h.1
    rw [Set.indicator_of_notMem hx0, Set.indicator_of_notMem hnot]

/-- For a nonnegative lifetime law `μ` with density `f` and `0 ≤ t` with `0 < cdf μ t`, past
extropy evaluates both as `-(1 / 2) * ∫ x in Ioi 0, ...` over `(0, t)` and as the interval
integral `-(1 / (2 * cdf μ t ^ 2)) * ∫ x in 0..t, f x ^ 2`. -/
theorem pastExtropy_eq_integral_Ioo_of_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) (htF : 0 < cdf μ t) :
    pastExtropy μ t =
        -(1 / 2 : ℝ) * ∫ x in Set.Ioi 0,
          ((Set.Ioo 0 t).indicator (fun x ↦ f (t - x) / cdf μ t) x) ^ 2 ∧
      pastExtropy μ t = -(1 / (2 * cdf μ t ^ 2)) * ∫ x in (0 : ℝ)..t, f x ^ 2 := by
  let g : ℝ → ℝ := (Set.Ioo 0 t).indicator fun x ↦ f (t - x) / cdf μ t
  have hgm : AEMeasurable g :=
    ((hfm.comp_quasiMeasurePreserving
      (measurePreserving_sub_const_right t).quasiMeasurePreserving).div_const _).indicator
        measurableSet_Ioo
  have hgnn : 0 ≤ᵐ[volume] g := by
    filter_upwards [(measurePreserving_sub_const_right t).quasiMeasurePreserving.ae hnn] with x hx
    by_cases hx_mem : x ∈ Set.Ioo 0 t
    · simp [g, hx_mem, div_nonneg hx htF.le]
    · simp [g, hx_mem]
  have h1 : pastExtropy μ t = -(1 / 2 : ℝ) * ∫ x in Set.Ioi 0, g x ^ 2 := by
    rw [pastExtropy_def, extropy_eq_of_eq_withDensity
      (pastLifetimeMeasure_eq_withDensity_Ioo_of_nonneg hμ hfm hnn h0 htF) hgm hgnn]
    congr 1
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    have hnot : x ∉ Set.Ioo 0 t := fun h ↦ hx h.1
    simp [hnot]
  exact ⟨h1, pastExtropy_eq_intervalIntegral_of_eq_withDensity hμ hfm hnn h0 ht⟩

/-- For a probability law `μ` presented by a square-integrable density `f`, `pastExtropy μ t`
tends to `extropy μ` as `t → ∞`. -/
theorem tendsto_pastExtropy_atTop_of_sq {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq : Integrable (fun x ↦ f x ^ 2) volume) :
    Tendsto (pastExtropy μ) atTop (𝓝 (extropy μ)) :=
  tendsto_pastExtropy_atTop
    ((integrable_sq_rnDeriv_iff_of_eq_withDensity hμ hfm hnn).mpr hsq)

end NonnegativeRepresentations

/-! ### Functional Relation, Reversed-Hazard Rewrite, and Monotonicity Classes -/

section FunctionalAndMonotonicityDefs

/-- Functional relation between past extropy, residual extropy, and total extropy for any
probability law `μ` presented by a square-integrable nonnegative density `f`:
`cdf μ t ^ 2 * pastExtropy μ t + survivalFun μ t ^ 2 * residualExtropy μ t = extropy μ`. -/
theorem cdf_sq_mul_pastExtropy_add_survivalFun_sq_mul_residualExtropy_of_eq_withDensity
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq : Integrable (fun x ↦ f x ^ 2) volume) (t : ℝ) :
    cdf μ t ^ 2 * pastExtropy μ t + survivalFun μ t ^ 2 * residualExtropy μ t = extropy μ := by
  have hnull : NullSingletonClass μ := by rw [hμ]; infer_instance
  exact cdf_sq_mul_pastExtropy_add_survivalFun_sq_mul_residualExtropy
    (measure_singleton t)
    ((integrable_sq_rnDeriv_iff_of_eq_withDensity hμ hfm hnn).mpr hsq)

/-- Reversed-hazard rewrite of past extropy: for a nonnegative lifetime law `μ` with density `f`,
`0 ≤ t`, and `f t ≠ 0`,
`pastExtropy μ t = -(reversedHazardRate μ f t ^ 2 / (2 * f t ^ 2)) * ∫ x in 0..t, f x ^ 2`. -/
theorem pastExtropy_eq_neg_reversedHazardRate_sq_div_mul_intervalIntegral
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) (hft : f t ≠ 0) :
    pastExtropy μ t =
      -(reversedHazardRate μ f t ^ 2 / (2 * f t ^ 2)) * ∫ x in (0 : ℝ)..t, f x ^ 2 := by
  rw [pastExtropy_eq_intervalIntegral_of_eq_withDensity hμ hfm hnn h0 ht, reversedHazardRate_def]
  have hf2 : f t ^ 2 ≠ 0 := pow_ne_zero 2 hft
  field_simp

/-- Increasing in past extropy on `D`: `t ↦ pastExtropy μ t` is monotone on `D`. -/
@[expose] def IsIncreasingPastExtropyOn (μ : Measure ℝ) (D : Set ℝ) : Prop :=
  MonotoneOn (pastExtropy μ) D

/-- Decreasing in past extropy on `D`: `t ↦ pastExtropy μ t` is antitone on `D`. -/
@[expose] def IsDecreasingPastExtropyOn (μ : Measure ℝ) (D : Set ℝ) : Prop :=
  AntitoneOn (pastExtropy μ) D

/-- Definitional unfolding of `IsIncreasingPastExtropyOn`. -/
theorem isIncreasingPastExtropyOn_def (μ : Measure ℝ) (D : Set ℝ) :
    IsIncreasingPastExtropyOn μ D = MonotoneOn (pastExtropy μ) D := rfl

/-- Definitional unfolding of `IsDecreasingPastExtropyOn`. -/
theorem isDecreasingPastExtropyOn_def (μ : Measure ℝ) (D : Set ℝ) :
    IsDecreasingPastExtropyOn μ D = AntitoneOn (pastExtropy μ) D := rfl

/-- Defining characterization of `IsIncreasingPastExtropyOn`. -/
@[simp, grind =]
theorem isIncreasingPastExtropyOn_iff {μ : Measure ℝ} {D : Set ℝ} :
    IsIncreasingPastExtropyOn μ D ↔ MonotoneOn (pastExtropy μ) D := Iff.rfl

/-- Defining characterization of `IsDecreasingPastExtropyOn`. -/
@[simp, grind =]
theorem isDecreasingPastExtropyOn_iff {μ : Measure ℝ} {D : Set ℝ} :
    IsDecreasingPastExtropyOn μ D ↔ AntitoneOn (pastExtropy μ) D := Iff.rfl

/-- `IsIncreasingPastExtropyOn` restricts to subsets. -/
theorem IsIncreasingPastExtropyOn.mono {μ : Measure ℝ} {D₁ D₂ : Set ℝ}
    (h : IsIncreasingPastExtropyOn μ D₂) (hD : D₁ ⊆ D₂) :
    IsIncreasingPastExtropyOn μ D₁ :=
  MonotoneOn.mono h hD

/-- `IsDecreasingPastExtropyOn` restricts to subsets. -/
theorem IsDecreasingPastExtropyOn.mono {μ : Measure ℝ} {D₁ D₂ : Set ℝ}
    (h : IsDecreasingPastExtropyOn μ D₂) (hD : D₁ ⊆ D₂) :
    IsDecreasingPastExtropyOn μ D₁ :=
  AntitoneOn.mono h hD

end FunctionalAndMonotonicityDefs

/-! ### Monotonicity Characterizations and Degenerate-Density Counterexample -/

section MonotonicityCharacterizations

/-- Increasing past extropy characterization: on any nontrivial convex set `D` where `0 < cdf μ t`
and `f` is continuous, `IsIncreasingPastExtropyOn μ D` holds if and only if
`pastExtropy μ t ≤ -(1 / 4) * reversedHazardRate μ f t` for all `t ∈ D`. -/
theorem isIncreasingPastExtropyOn_iff_le_neg_quarter_reversedHazardRate {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq : Integrable (fun x ↦ f x ^ 2) volume) {D : Set ℝ}
    (hD : Convex ℝ D) (hD_nt : D.Nontrivial) (hF : ∀ t ∈ D, 0 < cdf μ t)
    (hcont : ∀ t ∈ D, ContinuousAt f t) :
    IsIncreasingPastExtropyOn μ D ↔
      ∀ t ∈ D, pastExtropy μ t ≤ -(1 / 4 : ℝ) * reversedHazardRate μ f t := by
  rw [isIncreasingPastExtropyOn_iff]
  exact monotoneOn_pastExtropy_iff hμ hfm hnn hsq hD hD_nt hF hcont

/-- Decreasing past extropy characterization with positivity guard: on any nontrivial convex set
`D` where `0 < cdf μ t`, `0 < f t`, and `f` is continuous, `IsDecreasingPastExtropyOn μ D` holds if
and only if `-(1 / 4) * reversedHazardRate μ f t ≤ pastExtropy μ t` for all `t ∈ D`. -/
theorem isDecreasingPastExtropyOn_iff_neg_quarter_reversedHazardRate_le {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq : Integrable (fun x ↦ f x ^ 2) volume) {D : Set ℝ}
    (hD : Convex ℝ D) (hD_nt : D.Nontrivial) (hF : ∀ t ∈ D, 0 < cdf μ t)
    (hcont : ∀ t ∈ D, ContinuousAt f t) (hf_pos : ∀ t ∈ D, 0 < f t) :
    IsDecreasingPastExtropyOn μ D ↔
      ∀ t ∈ D, -(1 / 4 : ℝ) * reversedHazardRate μ f t ≤ pastExtropy μ t := by
  rw [isDecreasingPastExtropyOn_iff]
  exact antitoneOn_pastExtropy_iff hμ hfm hnn hsq hD hD_nt hF hcont hf_pos

/-- A continuous unit-integral bimodal tent density supported on `[0, 1] ∪ [2, 3]` with total
mass `1 / 2` on `[0, 1]`, total mass `1 / 2` on `[2, 3]`, and identically `0` on `[1, 2]`. -/
noncomputable def twoTentDensity (x : ℝ) : ℝ :=
  max (1 - |2 * x - 1|) 0 + max (1 - |2 * x - 5|) 0

/-- Definitional unfolding of `twoTentDensity`. -/
theorem twoTentDensity_def (x : ℝ) :
    twoTentDensity x = max (1 - |2 * x - 1|) 0 + max (1 - |2 * x - 5|) 0 := by rfl

/-- Continuous nonnegative probability measure whose density vanishes on `[1, 2]`, used to verify
that strict density positivity cannot be dropped in the decreasing past-extropy characterization. -/
noncomputable def twoTentMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (twoTentDensity x)

/-- Definitional unfolding of `twoTentMeasure`. -/
theorem twoTentMeasure_def :
    twoTentMeasure = volume.withDensity fun x ↦ ENNReal.ofReal (twoTentDensity x) := by rfl

private lemma tent_one_eq (x : ℝ) :
    max (1 - |2 * x - 1|) 0 =
      if x ∈ Set.Icc (0 : ℝ) (1 / 2) then 2 * x
      else if x ∈ Set.Ioc (1 / 2 : ℝ) 1 then 2 - 2 * x else 0 := by
  by_cases h1 : x ∈ Set.Icc (0 : ℝ) (1 / 2)
  · rw [ite_eq_left h1, abs_of_nonpos (by linarith [h1.2]), max_eq_left (by linarith [h1.1])]
    ring
  · rw [ite_eq_right h1]
    by_cases h2 : x ∈ Set.Ioc (1 / 2 : ℝ) 1
    · rw [ite_eq_left h2, abs_of_pos (by linarith [h2.1]), max_eq_left (by linarith [h2.2])]
      ring
    · rw [ite_eq_right h2]
      simp only [mem_Icc, not_and, not_le, mem_Ioc] at h1 h2
      rcases lt_or_ge x 0 with hx0 | hx0
      · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      · have hx1 : 1 < x := h2 (h1 hx0)
        rw [abs_of_pos (by linarith), max_eq_right (by linarith)]

private lemma tent_one_eq_zero_of_notMem_Icc {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    max (1 - |2 * x - 1|) 0 = 0 := by
  rw [tent_one_eq, ite_eq_right (fun h ↦ hx ⟨h.1, h.2.trans (by norm_num)⟩),
    ite_eq_right (fun h ↦ hx ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans h.1.le, h.2⟩)]

private lemma tent_one_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    max (1 - |2 * x - 1|) 0 = 0 := by
  rw [max_eq_right_iff, abs_of_pos (by linarith)]
  linarith

private lemma tent_two_eq_tent_one_sub (x : ℝ) :
    max (1 - |2 * x - 5|) 0 = max (1 - |2 * (x - 2) - 1|) 0 := by
  have h : 2 * x - 5 = 2 * (x - 2) - 1 := by ring
  rw [h]

private lemma tent_two_eq_zero_of_le_two {x : ℝ} (hx : x ≤ 2) :
    max (1 - |2 * x - 5|) 0 = 0 := by
  rw [max_eq_right_iff, abs_of_neg (by linarith)]
  linarith

private lemma twoTentDensity_eq_zero_of_notMem {x : ℝ} (hx01 : x ∉ Set.Icc (0 : ℝ) 1)
    (hx23 : x ∉ Set.Icc (2 : ℝ) 3) : twoTentDensity x = 0 := by
  have h2 : x - 2 ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ hx23 ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [twoTentDensity_def, tent_one_eq_zero_of_notMem_Icc hx01, tent_two_eq_tent_one_sub,
    tent_one_eq_zero_of_notMem_Icc h2, add_zero]

private lemma continuous_tent_one : Continuous fun x : ℝ ↦ max (1 - |2 * x - 1|) 0 := by
  fun_prop

/-- `twoTentDensity` is continuous on `ℝ`. -/
theorem continuous_twoTentDensity : Continuous twoTentDensity := by
  have hfun : twoTentDensity = fun x ↦ max (1 - |2 * x - 1|) 0 + max (1 - |2 * x - 5|) 0 :=
    funext twoTentDensity_def
  rw [hfun]
  fun_prop

/-- `twoTentDensity` is everywhere nonnegative on `ℝ`. -/
theorem twoTentDensity_nonneg (x : ℝ) : 0 ≤ twoTentDensity x := by
  rw [twoTentDensity_def]
  positivity

private lemma integrable_tent_one :
    Integrable (fun x : ℝ ↦ max (1 - |2 * x - 1|) 0) volume := by
  refine (integrableOn_iff_integrable_of_support_subset
    (s := Set.Icc (0 : ℝ) 1) fun x hx ↦ ?_).mp continuous_tent_one.integrableOn_Icc
  by_contra hnot
  exact hx (tent_one_eq_zero_of_notMem_Icc hnot)

/-- Square of `twoTentDensity` is Lebesgue integrable on `ℝ`. -/
theorem integrable_sq_twoTentDensity : Integrable (fun x ↦ twoTentDensity x ^ 2) volume := by
  refine (integrableOn_iff_integrable_of_support_subset (s := Set.Icc (0 : ℝ) 3) fun x hx ↦ ?_).mp
    (continuous_twoTentDensity.pow 2).integrableOn_Icc
  by_contra hnot
  have hx01 : x ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ hnot ⟨h.1, h.2.trans (by norm_num)⟩
  have hx23 : x ∉ Set.Icc (2 : ℝ) 3 := fun h ↦ hnot ⟨(by norm_num : (0 : ℝ) ≤ 2).trans h.1, h.2⟩
  exact hx (show twoTentDensity x ^ 2 = 0 by
    rw [twoTentDensity_eq_zero_of_notMem hx01 hx23, zero_pow two_ne_zero])

private lemma integral_tent_zero_one :
    ∫ x in (0 : ℝ)..1, max (1 - |2 * x - 1|) 0 = 1 / 2 := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_tent_one.intervalIntegrable 0 (1 / 2))
    (continuous_tent_one.intervalIntegrable (1 / 2) 1)]
  have h1 : ∫ x in (0 : ℝ)..(1 / 2), max (1 - |2 * x - 1|) 0 = ∫ x in (0 : ℝ)..(1 / 2), 2 * x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hhalf] at hx
    rw [tent_one_eq, ite_eq_left hx]
  have h2 : ∫ x in (1 / 2 : ℝ)..1, max (1 - |2 * x - 1|) 0 =
      ∫ x in (1 / 2 : ℝ)..1, 2 - 2 * x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hhalf1] at hx
    rw [tent_one_eq]
    rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
    · rw [ite_eq_left ⟨hhalf, le_rfl⟩]; ring
    · rw [ite_eq_right (fun h ↦ not_le_of_gt hx_gt h.2), ite_eq_left ⟨hx_gt, hx.2⟩]
  have hc2 : IntervalIntegrable (fun _ : ℝ ↦ (2 : ℝ)) volume (1 / 2) 1 :=
    continuous_const.intervalIntegrable _ _
  have hc2x : IntervalIntegrable (fun x : ℝ ↦ 2 * x) volume (1 / 2) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [h1, h2, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_sub hc2 hc2x, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  norm_num

private lemma integral_tent_sq_zero_one :
    ∫ x in (0 : ℝ)..1, (max (1 - |2 * x - 1|) 0) ^ 2 = 1 / 3 := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let g : ℝ → ℝ := fun x ↦ (max (1 - |2 * x - 1|) 0) ^ 2
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  change ∫ x in (0 : ℝ)..1, g x = 1 / 3
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable 0 (1 / 2)) (hg_cont.intervalIntegrable (1 / 2) 1)]
  have h1 : ∫ x in (0 : ℝ)..(1 / 2), g x = ∫ x in (0 : ℝ)..(1 / 2), 4 * x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hhalf] at hx
    dsimp [g]
    rw [tent_one_eq, ite_eq_left hx]
    ring
  have h2 : ∫ x in (1 / 2 : ℝ)..1, g x = ∫ x in (1 / 2 : ℝ)..1, (2 - 2 * x) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hhalf1] at hx
    dsimp [g]
    rw [tent_one_eq]
    rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
    · rw [ite_eq_left ⟨hhalf, le_rfl⟩]; norm_num
    · rw [ite_eq_right (fun h ↦ not_le_of_gt hx_gt h.2), ite_eq_left ⟨hx_gt, hx.2⟩]
  have hsub : ∫ x in (1 / 2 : ℝ)..1, (2 - 2 * x) ^ 2 =
      ∫ x in (1 / 2 : ℝ)..1, (4 : ℝ) - 8 * x + 4 * x ^ 2 :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  have hc4 : IntervalIntegrable (fun _ : ℝ ↦ (4 : ℝ)) volume (1 / 2) 1 :=
    continuous_const.intervalIntegrable _ _
  have hc8 : IntervalIntegrable (fun x : ℝ ↦ 8 * x) volume (1 / 2) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hc4sq : IntervalIntegrable (fun x : ℝ ↦ 4 * x ^ 2) volume (1 / 2) 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  rw [h1, h2, hsub, intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_add (hc4.sub hc8) hc4sq, intervalIntegral.integral_sub hc4 hc8,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- `twoTentMeasure` is a genuine probability measure on `ℝ`. -/
theorem isProbabilityMeasure_twoTentMeasure : IsProbabilityMeasure twoTentMeasure := by
  have hint_tent1 : ∫ x : ℝ, max (1 - |2 * x - 1|) 0 = 1 / 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.Icc (0 : ℝ) 1) fun _ hx ↦ tent_one_eq_zero_of_notMem_Icc hx,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_tent_zero_one]
  have hint_tent2 : ∫ x : ℝ, max (1 - |2 * x - 5|) 0 = 1 / 2 := by
    have hfun : (fun x : ℝ ↦ max (1 - |2 * x - 5|) 0) =
        fun x ↦ max (1 - |2 * (x - 2) - 1|) 0 := funext tent_two_eq_tent_one_sub
    rw [hfun, MeasureTheory.integral_sub_right_eq_self
      (fun x : ℝ ↦ max (1 - |2 * x - 1|) 0) (2 : ℝ), hint_tent1]
  have hint_tent2_int : Integrable (fun x : ℝ ↦ max (1 - |2 * x - 5|) 0) volume := by
    have hfun : (fun x : ℝ ↦ max (1 - |2 * x - 5|) 0) =
        fun x ↦ max (1 - |2 * (x - 2) - 1|) 0 := funext tent_two_eq_tent_one_sub
    rw [hfun]
    exact integrable_tent_one.comp_sub_right 2
  have hint_two : Integrable twoTentDensity volume := by
    have hfun : twoTentDensity = fun x ↦ max (1 - |2 * x - 1|) 0 + max (1 - |2 * x - 5|) 0 :=
      funext twoTentDensity_def
    rw [hfun]
    exact integrable_tent_one.add hint_tent2_int
  have hint_val : ∫ x, twoTentDensity x = 1 := by
    have hfun : twoTentDensity = fun x ↦ max (1 - |2 * x - 1|) 0 + max (1 - |2 * x - 5|) 0 :=
      funext twoTentDensity_def
    rw [hfun, integral_add integrable_tent_one hint_tent2_int, hint_tent1, hint_tent2]
    norm_num
  refine ⟨?_⟩
  rw [twoTentMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint_two (ae_of_all _ twoTentDensity_nonneg),
    hint_val, ENNReal.ofReal_one]

/-- `twoTentMeasure` assigns zero mass to `(-∞, 0)`. -/
theorem twoTentMeasure_Iio_zero : twoTentMeasure (Set.Iio 0) = 0 := by
  rw [twoTentMeasure_def, withDensity_apply _ measurableSet_Iio]
  refine setLIntegral_eq_zero measurableSet_Iio fun x (hx : x < 0) ↦ ?_
  have hx01 : x ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ not_le_of_gt hx h.1
  have hx23 : x ∉ Set.Icc (2 : ℝ) 3 :=
    fun h ↦ not_le_of_gt hx ((by norm_num : (0 : ℝ) ≤ 2).trans h.1)
  rw [twoTentDensity_eq_zero_of_notMem hx01 hx23, ENNReal.ofReal_zero]
  rfl

private lemma cdf_twoTentMeasure_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    cdf twoTentMeasure t = 1 / 2 := by
  let _ : IsProbabilityMeasure twoTentMeasure := isProbabilityMeasure_twoTentMeasure
  have _ : NullSingletonClass twoTentMeasure := by rw [twoTentMeasure_def]; infer_instance
  have hcdf0 : cdf twoTentMeasure 0 = 0 := by
    rw [cdf_eq_real, measureReal_congr (Iio_ae_eq_Iic' (measure_singleton 0)).symm,
      measureReal_def, twoTentMeasure_Iio_zero, ENNReal.toReal_zero]
  have hsub := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity twoTentMeasure_def
    continuous_twoTentDensity.aemeasurable (ae_of_all _ twoTentDensity_nonneg) 0 t
  rw [hcdf0, sub_zero] at hsub
  have heq : ∫ x in (0 : ℝ)..t, twoTentDensity x = ∫ x in (0 : ℝ)..t, max (1 - |2 * x - 1|) 0 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le ((zero_le_one : (0 : ℝ) ≤ 1).trans ht.1)] at hx
    rw [twoTentDensity_def, tent_two_eq_zero_of_le_two (hx.2.trans ht.2), add_zero]
  have h1t : ∫ x in (1 : ℝ)..t, max (1 - |2 * x - 1|) 0 = 0 := by
    calc ∫ x in (1 : ℝ)..t, max (1 - |2 * x - 1|) 0
        = ∫ x in (1 : ℝ)..t, (0 : ℝ) := intervalIntegral.integral_congr fun x hx ↦ by
            rw [uIcc_of_le ht.1] at hx
            exact tent_one_eq_zero_of_one_le hx.1
      _ = 0 := intervalIntegral.integral_zero
  rw [hsub, heq, ← intervalIntegral.integral_add_adjacent_intervals
    (continuous_tent_one.intervalIntegrable 0 1) (continuous_tent_one.intervalIntegrable 1 t),
    integral_tent_zero_one, h1t, add_zero]

private lemma pastExtropy_twoTentMeasure_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    pastExtropy twoTentMeasure t = -(2 / 3 : ℝ) := by
  let _ : IsProbabilityMeasure twoTentMeasure := isProbabilityMeasure_twoTentMeasure
  have ht0 : 0 ≤ t := (zero_le_one : (0 : ℝ) ≤ 1).trans ht.1
  have heq_sq : ∫ x in (0 : ℝ)..t, twoTentDensity x ^ 2 =
      ∫ x in (0 : ℝ)..t, (max (1 - |2 * x - 1|) 0) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le ht0] at hx
    rw [twoTentDensity_def, tent_two_eq_zero_of_le_two (hx.2.trans ht.2), add_zero]
  have h1t : ∫ x in (1 : ℝ)..t, (max (1 - |2 * x - 1|) 0) ^ 2 = 0 := by
    calc ∫ x in (1 : ℝ)..t, (max (1 - |2 * x - 1|) 0) ^ 2
        = ∫ x in (1 : ℝ)..t, (0 : ℝ) := intervalIntegral.integral_congr fun x hx ↦ by
            rw [uIcc_of_le ht.1] at hx
            rw [tent_one_eq_zero_of_one_le hx.1, zero_pow two_ne_zero]
      _ = 0 := intervalIntegral.integral_zero
  have hcont_sq : Continuous fun x : ℝ ↦ (max (1 - |2 * x - 1|) 0) ^ 2 :=
    continuous_tent_one.pow 2
  rw [pastExtropy_eq_intervalIntegral_of_eq_withDensity twoTentMeasure_def
    continuous_twoTentDensity.aemeasurable (ae_of_all _ twoTentDensity_nonneg)
    twoTentMeasure_Iio_zero ht0, cdf_twoTentMeasure_of_mem_Icc ht, heq_sq,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_sq.intervalIntegrable 0 1) (hcont_sq.intervalIntegrable 1 t),
    integral_tent_sq_zero_one, h1t, add_zero]
  norm_num

/-- Counterexample showing why positivity of the density on the domain is required in the
decreasing-extropy characterization: `twoTentMeasure` has a continuous square-integrable
nonnegative density with `twoTentMeasure (Iio 0) = 0` and positive CDF on `[1, 2]`, is decreasing
(constant) in past extropy on `[1, 2]`, yet violates `-(1 / 4) * τ(t) ≤ J({}_t X)` on `[1, 2]`. -/
theorem not_neg_quarter_reversedHazardRate_le_pastExtropy_twoTentMeasure :
    IsProbabilityMeasure twoTentMeasure ∧
      twoTentMeasure = (volume.withDensity fun x ↦ ENNReal.ofReal (twoTentDensity x)) ∧
      Continuous twoTentDensity ∧ (∀ x, 0 ≤ twoTentDensity x) ∧
      Integrable (fun x ↦ twoTentDensity x ^ 2) volume ∧
      twoTentMeasure (Set.Iio 0) = 0 ∧
      (∀ t ∈ Set.Icc (1 : ℝ) 2, 0 < cdf twoTentMeasure t) ∧
      IsDecreasingPastExtropyOn twoTentMeasure (Set.Icc 1 2) ∧
      ¬ (∀ t ∈ Set.Icc (1 : ℝ) 2,
        -(1 / 4 : ℝ) * reversedHazardRate twoTentMeasure twoTentDensity t ≤
          pastExtropy twoTentMeasure t) := by
  refine ⟨isProbabilityMeasure_twoTentMeasure, twoTentMeasure_def, continuous_twoTentDensity,
    twoTentDensity_nonneg, integrable_sq_twoTentDensity, twoTentMeasure_Iio_zero,
    fun t ht ↦ by rw [cdf_twoTentMeasure_of_mem_Icc ht]; norm_num, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ _
    rw [pastExtropy_twoTentMeasure_of_mem_Icc ht₁, pastExtropy_twoTentMeasure_of_mem_Icc ht₂]
  · intro h
    have hmem : (3 / 2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    have hle := h (3 / 2) hmem
    have hf0 : twoTentDensity (3 / 2) = 0 := by
      rw [twoTentDensity_def, tent_one_eq_zero_of_one_le (by norm_num),
        tent_two_eq_zero_of_le_two (by norm_num), add_zero]
    rw [pastExtropy_twoTentMeasure_of_mem_Icc hmem, reversedHazardRate_def, hf0, zero_div,
      mul_zero] at hle
    norm_num at hle

end MonotonicityCharacterizations

/-! ### Finite-Interval Reversed-Hazard Solution and Uniqueness on `(0, ∞)` -/

section Theorem22

/-- Finite-interval explicit formula reconstructing `pastExtropy μ t` from its value at a reference
point `t₀ ≤ t` (`0 < cdf μ t₀`) and the reversed hazard rate `reversedHazardRate μ f` on
`[t₀, t]`. -/
theorem pastExtropy_eq_intervalIntegral_reversedHazardRate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq : Integrable (fun x ↦ f x ^ 2) volume)
    {t₀ t : ℝ} (ht₀F : 0 < cdf μ t₀) (ht₀t : t₀ ≤ t) :
    pastExtropy μ t =
      Real.exp (-2 * ∫ s in t₀..t, reversedHazardRate μ f s) *
        (pastExtropy μ t₀ -
          ∫ s in t₀..t, (1 / 2 : ℝ) * reversedHazardRate μ f s ^ 2 *
            Real.exp (2 * ∫ y in t₀..s, reversedHazardRate μ f y)) := by
  have heq_on : Set.EqOn
      (fun s ↦ (1 / 2 : ℝ) * reversedHazardRate μ f s ^ 2 *
        Real.exp (2 * ∫ y in t₀..s, reversedHazardRate μ f y))
      (fun s ↦ (1 / (2 * cdf μ t₀ ^ 2)) * f s ^ 2) (Set.uIcc t₀ t) := by
    intro s hs
    dsimp only
    rw [uIcc_of_le ht₀t] at hs
    have hsF : 0 < cdf μ s := ht₀F.trans_le (monotone_cdf μ hs.1)
    rw [intervalIntegral_reversedHazardRate hμ hfm hnn hs.1 ht₀F,
      show 2 * (Real.log (cdf μ s) - Real.log (cdf μ t₀)) =
        Real.log (cdf μ s ^ 2 / cdf μ t₀ ^ 2) by
        rw [Real.log_div (pow_ne_zero 2 hsF.ne') (pow_ne_zero 2 ht₀F.ne'),
          Real.log_pow, Real.log_pow]
        push_cast; ring,
      Real.exp_log (div_pos (pow_pos hsF 2) (pow_pos ht₀F 2)), reversedHazardRate_def]
    have hs_ne : cdf μ s ≠ 0 := hsF.ne'
    have ht0_ne : cdf μ t₀ ≠ 0 := ht₀F.ne'
    field_simp
  have hint_eq : ∫ s in t₀..t, (1 / 2 : ℝ) * reversedHazardRate μ f s ^ 2 *
      Real.exp (2 * ∫ y in t₀..s, reversedHazardRate μ f y) =
      (1 / (2 * cdf μ t₀ ^ 2)) * ∫ s in t₀..t, f s ^ 2 := by
    rw [intervalIntegral.integral_congr heq_on, intervalIntegral.integral_const_mul]
  have htF : 0 < cdf μ t := ht₀F.trans_le (monotone_cdf μ ht₀t)
  have hexp_t : Real.exp (-2 * ∫ s in t₀..t, reversedHazardRate μ f s) =
      cdf μ t₀ ^ 2 / cdf μ t ^ 2 := by
    rw [intervalIntegral_reversedHazardRate hμ hfm hnn ht₀t ht₀F,
      show -2 * (Real.log (cdf μ t) - Real.log (cdf μ t₀)) =
        Real.log (cdf μ t₀ ^ 2 / cdf μ t ^ 2) by
        rw [Real.log_div (pow_ne_zero 2 ht₀F.ne') (pow_ne_zero 2 htF.ne'),
          Real.log_pow, Real.log_pow]
        push_cast; ring,
      Real.exp_log (div_pos (pow_pos ht₀F 2) (pow_pos htF 2))]
  have hI_split : ∫ x in Set.Iio t, f x ^ 2 =
      (∫ x in Set.Iio t₀, f x ^ 2) + ∫ s in t₀..t, f s ^ 2 := by
    have hsplit_set : Set.Iio t = Set.Iio t₀ ∪ Set.Ico t₀ t := by
      ext x
      simp only [mem_union, mem_Iio, mem_Ico]
      exact ⟨fun h ↦ (lt_or_ge x t₀).elim Or.inl fun hx ↦ Or.inr ⟨hx, h⟩,
        fun h ↦ h.elim (fun hx ↦ hx.trans_le ht₀t) (fun hx ↦ hx.2)⟩
    have hdisj : Disjoint (Set.Iio t₀) (Set.Ico t₀ t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1 h2.1
    rw [hsplit_set, setIntegral_union hdisj measurableSet_Ico hsq.integrableOn hsq.integrableOn,
      intervalIntegral.integral_of_le ht₀t, setIntegral_congr_set Ico_ae_eq_Ioc]
  rw [hint_eq, hexp_t, pastExtropy_eq_integral_of_eq_withDensity hμ hfm hnn t₀,
    pastExtropy_eq_integral_of_eq_withDensity hμ hfm hnn t, hI_split]
  have ht_ne : cdf μ t ≠ 0 := htF.ne'
  have ht0_ne : cdf μ t₀ ≠ 0 := ht₀F.ne'
  field_simp
  ring

/-- Tail-integral reconstruction of `pastExtropy μ t` from `extropy μ` and the reversed hazard rate
`reversedHazardRate μ f` on `(t, ∞)` (Theorem 2.2, Eq. (6) of `kamaribuono.tex:250-253`). -/
theorem pastExtropy_eq_integral_reversedHazardRate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq : Integrable (fun x ↦ f x ^ 2) volume) {t : ℝ}
    (htF : 0 < cdf μ t) :
    pastExtropy μ t =
      Real.exp (2 * ∫ s in Set.Ioi t, reversedHazardRate μ f s) *
        (extropy μ + ∫ s in Set.Ioi t, (1 / 2 : ℝ) * reversedHazardRate μ f s ^ 2 *
          Real.exp (-2 * ∫ y in Set.Ioi s, reversedHazardRate μ f y)) :=
  PaperLib.InformationTheory.pastExtropy_eq_integral_reversedHazardRate hμ hfm hnn hsq htF

/-- Nonnegative-lifetime uniqueness from reversed hazard rate on `(0, ∞)`: two probability laws
`μ` and `ν` on `[0, ∞)` presented by nonnegative densities whose reversed hazard rates agree almost
everywhere on `(0, ∞)` have identical past extropy at every `t : ℝ`. -/
theorem pastExtropy_eq_of_reversedHazardRate_ae_eq_Ioi {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hμ0 : μ (Set.Iio 0) = 0)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (gnn : 0 ≤ᵐ[volume] g) (hν0 : ν (Set.Iio 0) = 0)
    (hτ : reversedHazardRate μ f =ᵐ[volume.restrict (Set.Ioi 0)] reversedHazardRate ν g)
    (t : ℝ) :
    pastExtropy μ t = pastExtropy ν t := by
  have hIio_μ : reversedHazardRate μ f =ᵐ[volume.restrict (Set.Iio 0)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [ae_zero_Iio_zero_of_measure_Iio_zero hμ hfm hnn hμ0] with x hx
    have hx0 : f x = 0 := hx
    rw [reversedHazardRate_def, hx0, zero_div]
  have hIio_ν : reversedHazardRate ν g =ᵐ[volume.restrict (Set.Iio 0)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [ae_zero_Iio_zero_of_measure_Iio_zero hν hgm gnn hν0] with x hx
    have hx0 : g x = 0 := hx
    rw [reversedHazardRate_def, hx0, zero_div]
  have hIio_eq : reversedHazardRate μ f =ᵐ[volume.restrict (Set.Iio 0)] reversedHazardRate ν g :=
    hIio_μ.trans hIio_ν.symm
  have hIio_eq' : ∀ᵐ x ∂volume, x ∈ Set.Iio (0 : ℝ) →
      reversedHazardRate μ f x = reversedHazardRate ν g x :=
    (ae_restrict_iff' measurableSet_Iio).mp hIio_eq
  have hIoi_eq' : ∀ᵐ x ∂volume, x ∈ Set.Ioi (0 : ℝ) →
      reversedHazardRate μ f x = reversedHazardRate ν g x :=
    (ae_restrict_iff' measurableSet_Ioi).mp hτ
  have hτ_all : reversedHazardRate μ f =ᵐ[volume] reversedHazardRate ν g := by
    filter_upwards [hIio_eq', hIoi_eq', volume.ae_ne (0 : ℝ)] with x hx_lt hx_gt hx0
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · exact hx_lt hlt
    · exact hx_gt hgt
  exact pastExtropy_eq_of_reversedHazardRate_ae_eq hμ hfm hnn hν hgm gnn hτ_all t

end Theorem22

/-! ### Likelihood-Ratio Order, Stochastic Order, and Quantile Monotonicity -/

section Definition2AndTheorem23

/-- Antitone-ratio criterion for likelihood-ratio dominance: if `f, g ≥ 0` vanish outside a support
set `S`, `0 < g x` on `S`, and `x ↦ f x / g x` is antitone on `S`, then
`IsLikelihoodRatioDominated f g`. -/
theorem isLikelihoodRatioDominated_of_antitoneOn_div {α : Type*} [Preorder α] {f g : α → ℝ}
    {S : Set α} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hf_zero : ∀ x ∉ S, f x = 0) (hg_zero : ∀ x ∉ S, g x = 0)
    (hg_pos : ∀ x ∈ S, 0 < g x) (hanti : AntitoneOn (fun x ↦ f x / g x) S) :
    IsLikelihoodRatioDominated f g := by
  refine isLikelihoodRatioDominated_iff.2 ⟨hf, hg, fun x y hxy ↦ ?_⟩
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · have hmul := (div_le_div_iff₀ (hg_pos y hy) (hg_pos x hx)).mp (hanti hx hy hxy)
      linarith
    · rw [hf_zero y hy, zero_mul]
      exact mul_nonneg (hf x) (hg y)
  · rw [hg_zero x hx, mul_zero]
    exact mul_nonneg (hf x) (hg y)

/-- Usual stochastic dominance `IsStochasticallyDominated μ ν` holds for probability laws `μ, ν` on
`ℝ` if and only if `survivalFun μ x ≤ survivalFun ν x` everywhere on `ℝ`. -/
theorem isStochasticallyDominated_iff_survivalFun_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsStochasticallyDominated μ ν ↔ ∀ x : ℝ, survivalFun μ x ≤ survivalFun ν x := by
  rw [isStochasticallyDominated_iff_cdf_le]
  exact forall_congr' fun x ↦ by rw [survivalFun_def, survivalFun_def, sub_le_sub_iff_left]

/-- For nonnegative probability laws (`μ (Iio 0) = 0`, `ν (Iio 0) = 0`), stochastic dominance is
equivalent to `survivalFun μ x ≤ survivalFun ν x` for all `x ≥ 0`. -/
theorem isStochasticallyDominated_iff_survivalFun_le_of_nonneg (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0) :
    IsStochasticallyDominated μ ν ↔ ∀ x ≥ (0 : ℝ), survivalFun μ x ≤ survivalFun ν x := by
  rw [isStochasticallyDominated_iff_survivalFun_le]
  refine ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
  rcases le_or_gt 0 x with hx | hx
  · exact h x hx
  · have hsub : Set.Iic x ⊆ Set.Iio 0 := Set.Iic_subset_Iio.mpr hx
    have hμx : μ (Set.Iic x) = 0 := measure_mono_null hsub hμ0
    have hνx : ν (Set.Iic x) = 0 := measure_mono_null hsub hν0
    rw [survivalFun_def, survivalFun_def, cdf_eq_real, cdf_eq_real, measureReal_def,
      measureReal_def, hμx, hνx]

/-- Antitone density ratios imply first-order stochastic dominance for Lebesgue probability laws. -/
theorem isStochasticallyDominated_withDensity_of_antitoneOn_div {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_zero : ∀ x ∉ S, f x = 0) (hg_zero : ∀ x ∉ S, g x = 0)
    (hg_pos : ∀ x ∈ S, 0 < g x) (hanti : AntitoneOn (fun x ↦ f x / g x) S)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x))] :
    IsStochasticallyDominated (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) :=
  (isLikelihoodRatioDominated_of_antitoneOn_div hf hg hf_zero hg_zero hg_pos
    hanti).isStochasticallyDominated_volume_withDensity hf_meas hg_meas

/-- Expectation characterization of `IsStochasticallyDominated` via all monotone functions. -/
theorem isStochasticallyDominated_iff_forall_integral_monotone (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsStochasticallyDominated μ ν ↔
      ∀ φ : ℝ → ℝ, Monotone φ → Measurable φ → Integrable φ μ → Integrable φ ν →
        ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν := by
  have htfae := tfae_isStochasticallyDominated_real_five μ ν
  have h13 := htfae.out 1 3
  simpa using h13

/-- Dual expectation characterization of `IsStochasticallyDominated` via all antitone functions. -/
theorem isStochasticallyDominated_iff_forall_integral_antitone (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsStochasticallyDominated μ ν ↔
      ∀ φ : ℝ → ℝ, Antitone φ → Measurable φ → Integrable φ μ → Integrable φ ν →
        ∫ x, φ x ∂ν ≤ ∫ x, φ x ∂μ := by
  rw [isStochasticallyDominated_iff_forall_integral_monotone]
  constructor
  · intro h φ hφ_anti hφ_meas hφ_μ hφ_ν
    have hneg := h (-φ) hφ_anti.neg hφ_meas.neg hφ_μ.neg hφ_ν.neg
    simpa [integral_neg] using hneg
  · intro h φ hφ_mono hφ_meas hφ_μ hφ_ν
    have hneg := h (-φ) hφ_mono.neg hφ_meas.neg hφ_μ.neg hφ_ν.neg
    simpa [integral_neg] using hneg

/-- Quantile-integral representation of past extropy: whenever `0 < cdf μ t`,
`pastExtropy μ t = -(1 / (2 * cdf μ t ^ 2)) * ∫ u in Ioo 0 (cdf μ t), f (μ.quantile u)`. -/
theorem pastExtropy_eq_neg_div_mul_integral_quantile_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {t : ℝ} (htF : 0 < cdf μ t) :
    pastExtropy μ t =
      -(1 / (2 * cdf μ t ^ 2)) * ∫ u in Set.Ioo (0 : ℝ) (cdf μ t), f (μ.quantile u) := by
  rw [pastExtropy_eq_neg_div_mul_integral_uniformMeasure hμ hfm hnn htF,
    TauCeti.Probability.integral_uniformMeasure htF.le,
    sub_zero, smul_eq_mul, intervalIntegral.integral_of_le htF.le,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have htF_ne : cdf μ t ≠ 0 := htF.ne'
  field_simp

/-- Increasing past extropy from decreasing `u ↦ f (μ.quantile u)` on `(0, 1)`. -/
theorem isIncreasingPastExtropyOn_of_antitoneOn_comp_quantile {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq : Integrable (fun x ↦ f x ^ 2) volume)
    (hanti : AntitoneOn (fun u ↦ f (μ.quantile u)) (Set.Ioo 0 1)) :
    IsIncreasingPastExtropyOn μ {t : ℝ | 0 < cdf μ t} :=
  monotoneOn_pastExtropy_of_antitoneOn_comp_quantile hμ hfm hnn hsq hanti

/-- Corollary of `isIncreasingPastExtropyOn_of_antitoneOn_comp_quantile` on `(0, ∞)` whenever
`0 < cdf μ t` for all `t > 0`. -/
theorem isIncreasingPastExtropyOn_Ioi_zero_of_antitoneOn_comp_quantile {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (hsq : Integrable (fun x ↦ f x ^ 2) volume)
    (hF : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < cdf μ t)
    (hanti : AntitoneOn (fun u ↦ f (μ.quantile u)) (Set.Ioo 0 1)) :
    IsIncreasingPastExtropyOn μ (Set.Ioi 0) :=
  monotoneOn_pastExtropy_Ioi_zero_of_antitoneOn_comp_quantile hμ hfm hnn hsq hF hanti

end Definition2AndTheorem23

end Papers.arxiv_2009_02056

