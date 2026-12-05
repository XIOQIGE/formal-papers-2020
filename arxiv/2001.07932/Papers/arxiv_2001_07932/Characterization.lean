module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudheesh Kattumannil, "A new goodness of
   fit test for normal distribution based on Stein's characterization", arXiv:2001.07932 (v4),
   https://arxiv.org/abs/2001.07932 (source Skk_22_November_2023.tex). Original paper copyright
   (c) 2020-2023 Sudheesh Kattumannil, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2001_07932.Defs
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Normal Characterization, U-Statistic Representations, and Departure Null Analysis

Formalization of Section 1 (Stein's identity, lines 63–66) and Section 2 (Theorem 1,
Equations (1)–(5), unbiasedness of $\widehat{\Delta}_1$ and $S^2$, order-statistic formula,
null vanishing across $H_0 = \{N(0, \sigma^2) : \sigma^2 > 0\}$, and the symmetric-law /
`Uniform(-√3, √3)` counterexample to the line 90 alternative-nonvanishing claim) of
Sudheesh K. Kattumannil, *A new goodness of fit test for normal distribution based on Stein's
characterization* (`arXiv:2001.07932v4`, `Skk_22_November_2023.tex`), inside
`namespace Papers.arxiv_2001_07932`.

## Main results

* `satisfiesGaussianStein_iff_integral_mul_sub`, `stein_identity_iff`,
  `integral_mul_sub_eq_of_eq_gaussianReal`, `stein_identity_rv_iff`:
  Stein's normal identity (Section 1, lines 63–66) via `ProbabilityTheory.SatisfiesGaussianStein`.
* `theorem_1_measure`, `theorem_1_rv`, `theorem_1_exists_gaussianReal`:
  Betsch–Ebner CDF fixed-point characterization for general variance $\sigma^2 > 0$ (Theorem 1).
* `integral_cdf_eq_half`, `eq_1_steinDepartureStar`, `eq_2_half_min_sq`, `eq_3_prod_lt`,
  `eq_asymmetric_steinDepartureStar`, `eq_4_steinDepartureStar_eq_steinDeparture`:
  Fubini identities Equations (1)–(4).
* `integral_steinUStatOne_eq_steinDeltaOne`, `steinUStatOne_eq_double_sum`,
  `unbiasedSampleVariance_eq_orderedUStatistic`, `uStatMean_varianceKernel_eq_variance`,
  `integral_unbiasedSampleVariance_pi_eq_variance`, `eq_5_steinDeltaHat_eq_orderStatistic`:
  U-statistic representations, unbiasedness, and order-statistic formula Equation (5).
* `steinDeparture_gaussianReal_zero`, `steinDepartureStar_gaussianReal_zero`,
  `steinDeltaOne_eq_variance_of_symmetric`, `steinDeparture_eq_zero_of_symmetric`,
  `steinDepartureStar_eq_zero_of_symmetric`, `steinDepartureStar_uniformMeasure_neg_sqrt_three`,
  `refute_line_90_uniform_witness`: null vanishing across $H_0$ and refutation of line 90 under
  $H_1$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2001_07932

/-! ### 1. Stein's Normal Identity and Theorem 1 -/

section SteinAndTheorem1

/-- Variance of `id` under a centered square-integrable probability measure equals `∫ t, t ^ 2 ∂μ`.
-/
theorem variance_id_eq_integral_sq_of_mean_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) (hm : ∫ t, t ∂μ = 0) :
    Var[id; μ] = ∫ t, t ^ 2 ∂μ := by
  rw [variance_eq_sub h2]
  simp [hm]

/-- Variance of `id` under `gaussianReal m v` equals `(v : ℝ)`. -/
theorem variance_id_gaussianReal' (m : ℝ) (v : ℝ≥0) :
    Var[id; gaussianReal m v] = (v : ℝ) := by
  have h2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal m v) :=
    memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  rw [variance_eq_sub h2]
  have hsq : ∫ x, x ^ 2 ∂gaussianReal m v = (v : ℝ) + m ^ 2 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal m v
  have hm : ∫ x, x ∂gaussianReal m v = m := by simp
  change (∫ x, x ^ 2 ∂gaussianReal m v) - (∫ x, x ∂gaussianReal m v) ^ 2 = (v : ℝ)
  rw [hsq, hm]
  ring

/-- Equivalence between `SatisfiesGaussianStein m v μ` and the expectation form of Stein's normal
identity on bounded `C¹` test functions with bounded first derivative. -/
theorem satisfiesGaussianStein_iff_integral_mul_sub (m : ℝ) (v : ℝ≥0) (μ : Measure ℝ)
    [IsFiniteMeasure μ] :
    SatisfiesGaussianStein m v μ ↔
      Integrable id μ ∧
        ∀ c : ℝ → ℝ, ContDiff ℝ 1 c → (∃ A, ∀ x, |c x| ≤ A) →
          (∃ B, ∀ x, |deriv c x| ≤ B) →
          ∫ x, c x * (x - m) ∂μ = (v : ℝ) * ∫ x, deriv c x ∂μ := by
  rw [satisfiesGaussianStein_iff]
  refine and_congr_right fun hid ↦ forall_congr' fun c ↦ forall_congr' fun hc ↦
    forall_congr' fun ⟨A, hA⟩ ↦ forall_congr' fun ⟨B, hB⟩ ↦ ?_
  have hA_nn : 0 ≤ A := (abs_nonneg (c 0)).trans (hA 0)
  have hcm : Integrable (fun x ↦ c x * (x - m)) μ := by
    refine ((hid.norm.add (integrable_const |m|)).const_mul A).mono'
      (hc.continuous.mul (continuous_id.sub continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, id_eq, Real.norm_eq_abs]; rw [abs_mul]
    exact mul_le_mul (hA x) (abs_sub x m) (abs_nonneg _) hA_nn
  have hdc : Integrable (deriv c) μ :=
    Integrable.of_bound (hc.continuous_deriv le_rfl).aestronglyMeasurable B
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hB x)
  have hop : (fun x ↦ gaussianSteinOp m v c x) = fun x ↦ (v : ℝ) * deriv c x - c x * (x - m) := by
    ext x; simp only [gaussianSteinOp_apply]; ring
  rw [hop, integral_sub (hdc.const_mul (v : ℝ)) hcm, integral_const_mul, sub_eq_zero, eq_comm]

/-- Stein's normal identity (Section 1, lines 63–66): a Borel probability measure `μ` on `ℝ` is
`gaussianReal m v` if and only if `id` is `μ`-integrable and
`∫ x, c x * (x - m) ∂μ = v * ∫ x, deriv c x ∂μ` holds for all bounded `C¹` functions `c` with
bounded first derivative. -/
theorem stein_identity_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] (m : ℝ) (v : ℝ≥0) :
    μ = gaussianReal m v ↔
      Integrable id μ ∧
        ∀ c : ℝ → ℝ, ContDiff ℝ 1 c → (∃ A, ∀ x, |c x| ≤ A) →
          (∃ B, ∀ x, |deriv c x| ≤ B) →
          ∫ x, c x * (x - m) ∂μ = (v : ℝ) * ∫ x, deriv c x ∂μ :=
  (eq_gaussianReal_iff_satisfiesGaussianStein m v).trans
    (satisfiesGaussianStein_iff_integral_mul_sub m v μ)

/-- Forward direction of Stein's normal identity for any differentiable function whose
expectations exist. -/
theorem integral_mul_sub_eq_of_eq_gaussianReal {μ : Measure ℝ} (m : ℝ) (v : ℝ≥0)
    (hμ : μ = gaussianReal m v) {c : ℝ → ℝ} (hc : Differentiable ℝ c)
    (hcm : Integrable (fun x ↦ c x * (x - m)) μ) (hdc : Integrable (deriv c) μ) :
    ∫ x, c x * (x - m) ∂μ = (v : ℝ) * ∫ x, deriv c x ∂μ := by
  subst hμ
  have hz := integral_gaussianSteinOp_gaussianReal m v hc (by simpa [mul_comm] using hcm) hdc
  have hop : (fun x ↦ gaussianSteinOp m v c x) = fun x ↦ (v : ℝ) * deriv c x - c x * (x - m) := by
    ext x; simp only [gaussianSteinOp_apply]; ring
  rw [hop, integral_sub (hdc.const_mul (v : ℝ)) hcm, integral_const_mul] at hz; linarith

/-- Random-variable pullback form of Stein's normal identity (Section 1, lines 63–66). -/
theorem stein_identity_rv_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (m : ℝ) (v : ℝ≥0) :
    P.map X = gaussianReal m v ↔
      Integrable X P ∧
        ∀ c : ℝ → ℝ, ContDiff ℝ 1 c → (∃ A, ∀ x, |c x| ≤ A) →
          (∃ B, ∀ x, |deriv c x| ≤ B) →
          ∫ ω, c (X ω) * (X ω - m) ∂P = (v : ℝ) * ∫ ω, deriv c (X ω) ∂P := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [stein_identity_iff (μ := P.map X) m v, integrable_map_measure aestronglyMeasurable_id hX]
  refine and_congr Iff.rfl (forall_congr' fun c ↦ forall_congr' fun hc ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_)
  have hcm_meas : AEStronglyMeasurable (fun x : ℝ ↦ c x * (x - m)) (P.map X) :=
    (hc.continuous.mul (continuous_id.sub continuous_const)).aestronglyMeasurable
  rw [integral_map hX hcm_meas, integral_map hX (hc.continuous_deriv le_rfl).aestronglyMeasurable]

/-- **Theorem 1** (Betsch–Ebner characterization, measure form for general variance `v ≠ 0`):
a centered square-integrable Borel probability measure `μ` with positive variance `Var[id; μ] = v`
equals `gaussianReal 0 v` if and only if `cdf μ x = steinEvalFn μ x` for all `x : ℝ`. -/
theorem theorem_1_measure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) (hm : ∫ t, t ∂μ = 0) {v : ℝ≥0} (hv : v ≠ 0)
    (hvar : Var[id; μ] = (v : ℝ)) :
    μ = gaussianReal 0 v ↔ ∀ x : ℝ, ProbabilityTheory.cdf μ x = steinEvalFn μ x := by
  have hsq : ∫ t, t ^ 2 ∂μ = (v : ℝ) := by
    rw [← variance_id_eq_integral_sq_of_mean_zero h2 hm, hvar]
  simpa only [steinEvalFn_apply, hvar] using
    eq_gaussianReal_iff_cdf_eq_integral_Iic h2 hm hv hsq

/-- **Theorem 1** (Betsch–Ebner characterization, random-variable form for general variance
`v ≠ 0`): a centered square-integrable real random variable `X` with positive variance
`Var[X; P] = v` has law `gaussianReal 0 v` if and only if
`cdf (P.map X) x = (∫ ω in X ⁻¹' Set.Iic x, X ω * (X ω - x) ∂P) / Var[X; P]` for all `x : ℝ`. -/
theorem theorem_1_rv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (h2 : MemLp X 2 P)
    (hm : ∫ ω, X ω ∂P = 0) {v : ℝ≥0} (hv : v ≠ 0) (hvar : Var[X; P] = (v : ℝ)) :
    P.map X = gaussianReal 0 v ↔
      ∀ x : ℝ, ProbabilityTheory.cdf (P.map X) x =
        (∫ ω in X ⁻¹' Set.Iic x, X ω * (X ω - x) ∂P) / Var[X; P] := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have h2_map : MemLp (id : ℝ → ℝ) 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX).mpr h2
  have hm_map : ∫ t, t ∂P.map X = 0 := by rw [integral_map hX (by fun_prop)]; exact hm
  have hvar_map : Var[id; P.map X] = (v : ℝ) := by
    rw [variance_map aemeasurable_id hX]; exact hvar
  have hmeas := theorem_1_measure h2_map hm_map hv hvar_map
  simp_rw [steinEvalFn_map P hX] at hmeas; exact hmeas

/-- Existential form of **Theorem 1**: a centered square-integrable probability measure `μ` with
`0 < Var[id; μ]` belongs to `H₀ = {N(0, σ²) : σ² > 0}` if and only if
`cdf μ x = steinEvalFn μ x` for all `x : ℝ`. -/
theorem theorem_1_exists_gaussianReal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) (hm : ∫ t, t ∂μ = 0) (hv : 0 < Var[id; μ]) :
    (∃ v : ℝ≥0, v ≠ 0 ∧ μ = gaussianReal 0 v) ↔
      ∀ x : ℝ, ProbabilityTheory.cdf μ x = steinEvalFn μ x := by
  let v₀ : ℝ≥0 := ⟨Var[id; μ], hv.le⟩
  have hv₀ : v₀ ≠ 0 := by
    rw [← NNReal.coe_ne_zero]; exact hv.ne'
  have hvar₀ : Var[id; μ] = (v₀ : ℝ) := rfl
  constructor
  · rintro ⟨v, hv_ne, rfl⟩
    exact (theorem_1_measure h2 hm hv_ne (variance_id_gaussianReal' 0 v)).mp rfl
  · intro hcdf
    exact ⟨v₀, hv₀, (theorem_1_measure h2 hm hv₀ hvar₀).mpr hcdf⟩

end SteinAndTheorem1

/-! ### 2. Fubini Representations, U-Statistic Unbiasedness, and Order Statistics -/

section DepartureAndUStat

private lemma measurePreserving_prodComm (μ : Measure ℝ) [SFinite μ] :
    MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)) (μ.prod μ) (μ.prod μ) :=
  ⟨MeasurableEquiv.prodComm.measurable,
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).map_eq⟩

private lemma ae_ne_prod {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ≠ p.2 := by
  rw [ae_iff, show {p : ℝ × ℝ | ¬p.1 ≠ p.2} = {p : ℝ × ℝ | p.1 = p.2} by ext; simp,
    Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
  simp [Set.preimage, measure_singleton]

private lemma measurableSet_fst_le_snd : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
  measurableSet_le measurable_fst measurable_snd

private lemma measurableSet_fst_lt_snd : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
  measurableSet_lt measurable_fst measurable_snd

private lemma integrable_sq_fst_add_snd {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) (μ.prod μ) := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ := by simpa [sq_abs] using h2.integrable_sq
  exact (hsq.comp_fst μ).add (hsq.comp_snd μ)

private lemma integrable_prod_mul_of_memLp {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (μ.prod μ) := by
  refine (integrable_sq_fst_add_snd h2).mono'
    (continuous_fst.mul continuous_snd).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|p.1| - |p.2|), sq_abs p.1, sq_abs p.2]

private lemma integrable_ite_of_integrable {μ : Measure ℝ}
    {f : ℝ × ℝ → ℝ} (hf : Integrable f (μ.prod μ)) {p : ℝ × ℝ → Prop} [DecidablePred p]
    (hp : MeasurableSet {q | p q}) :
    Integrable (fun q : ℝ × ℝ ↦ if p q then f q else 0) (μ.prod μ) := by
  have heq : (fun q : ℝ × ℝ ↦ if p q then f q else 0) = {q | p q}.indicator f := by
    ext q; simp [Set.indicator_apply]
  rw [heq]; exact hf.indicator hp

private lemma integrable_ite_le_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) :
    Integrable (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then p.1 ^ 2 else 0) (μ.prod μ) :=
  integrable_ite_of_integrable
    ((by simpa [sq_abs] using h2.integrable_sq : Integrable (fun x : ℝ ↦ x ^ 2) μ).comp_fst μ)
    measurableSet_fst_le_snd

private lemma integrable_min_sq_prod {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) :
    Integrable (fun p : ℝ × ℝ ↦ (min p.1 p.2) ^ 2) (μ.prod μ) := by
  refine (integrable_sq_fst_add_snd h2).mono'
    ((continuous_fst.min continuous_snd).pow 2).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rcases le_total p.1 p.2 with h | h
  · rw [min_eq_left h]; linarith [sq_nonneg p.2]
  · rw [min_eq_right h]; linarith [sq_nonneg p.1]

private lemma integrable_ite_le_mul_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) :
    Integrable (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then p.1 * (p.1 - p.2) else 0) (μ.prod μ) := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ := by simpa [sq_abs] using h2.integrable_sq
  have hint := integrable_ite_of_integrable ((hsq.comp_fst μ).sub (integrable_prod_mul_of_memLp h2))
    measurableSet_fst_le_snd
  refine hint.congr (ae_of_all _ fun p ↦ ?_)
  dsimp only [Pi.sub_apply]; split_ifs <;> ring

private lemma integral_ite_le_eq_setIntegral (μ : Measure ℝ) (x : ℝ) (f : ℝ → ℝ) :
    ∫ t : ℝ, (if t ≤ x then f t else 0) ∂μ = ∫ t in Set.Iic x, f t ∂μ := by
  rw [← integral_indicator measurableSet_Iic]; congr 1

private lemma half_integral_prod_of_symm {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {f : ℝ × ℝ → ℝ} (hf_int : Integrable f (μ.prod μ))
    (hf_sym : ∀ p : ℝ × ℝ, f (p.2, p.1) = f p) :
    (1 / 2 : ℝ) * ∫ p : ℝ × ℝ, f p ∂(μ.prod μ) =
      ∫ p : ℝ × ℝ, (if p.1 ≤ p.2 then f p else 0) ∂(μ.prod μ) := by
  let g1 : ℝ × ℝ → ℝ := fun p ↦ if p.1 < p.2 then f p else 0
  let g2 : ℝ × ℝ → ℝ := fun p ↦ if p.2 < p.1 then f p else 0
  have hg1 : Integrable g1 (μ.prod μ) :=
    integrable_ite_of_integrable hf_int measurableSet_fst_lt_snd
  have hsw : g2 = fun p ↦ g1 (MeasurableEquiv.prodComm p) := by
    ext p; dsimp only [g1, g2]
    change (if p.2 < p.1 then f p else 0) = if p.2 < p.1 then f (p.2, p.1) else 0
    simp only [hf_sym p]
  have hg2 : Integrable g2 (μ.prod μ) := by
    rw [hsw]
    exact ((measurePreserving_prodComm μ).integrable_comp_emb
      (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding).mpr hg1
  have hae : ∫ p, (g1 p + g2 p) ∂(μ.prod μ) = ∫ p, f p ∂(μ.prod μ) := by
    refine integral_congr_ae ((ae_ne_prod (μ := μ)).mono fun p hp ↦ ?_)
    dsimp only [g1, g2]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, lt_asymm h]
    · exact False.elim (hp h)
    · simp [h, lt_asymm h]
  have hle : ∫ p, g1 p ∂(μ.prod μ) = ∫ p, (if p.1 ≤ p.2 then f p else 0) ∂(μ.prod μ) := by
    refine integral_congr_ae ((ae_ne_prod (μ := μ)).mono fun p hp ↦ ?_)
    dsimp only [g1]; simp [lt_iff_le_and_ne, hp]
  rw [integral_add hg1 hg2, hsw, (measurePreserving_prodComm μ).integral_comp' g1] at hae
  rw [← hle]; linarith

/-- For any atomless Borel probability measure `μ` on `ℝ`, `∫ x, cdf μ x ∂μ = 1 / 2`. -/
theorem integral_cdf_eq_half {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    ∫ x, ProbabilityTheory.cdf μ x ∂μ = 1 / 2 := by
  let indS : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ p.2 then 1 else 0
  have hintS : Integrable indS (μ.prod μ) :=
    integrable_ite_of_integrable (integrable_const 1) measurableSet_fst_le_snd
  have hcdf_eq : ∫ x, ProbabilityTheory.cdf μ x ∂μ = ∫ p, indS p ∂(μ.prod μ) := by
    rw [integral_prod_symm indS hintS]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hind : (fun t : ℝ ↦ indS (t, x)) = (Set.Iic x).indicator 1 := by
      ext t; simp [indS, Set.indicator_apply, Set.mem_Iic]
    dsimp only; rw [hind, integral_indicator_one measurableSet_Iic, cdf_eq_real]
  have hsym := half_integral_prod_of_symm (μ := μ) (integrable_const (1 : ℝ)) fun _ ↦ rfl
  rw [integral_const, probReal_univ, one_smul] at hsym
  change (1 / 2 : ℝ) * 1 = ∫ p, indS p ∂(μ.prod μ) at hsym
  linarith

/-- **Equation (1)**: Fubini representation of `steinDepartureStar μ`:
`Δ*(F) = (1 / σ²) ∫∫_{t ≤ x} t(t - x) dF(t) dF(x) - 1 / 2`. -/
theorem eq_1_steinDepartureStar {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) :
    steinDepartureStar μ =
      (∫ p : ℝ × ℝ, (if p.1 ≤ p.2 then p.1 * (p.1 - p.2) else 0) ∂(μ.prod μ)) / Var[id; μ] -
        1 / 2 := by
  have hint_raw : Integrable (fun x : ℝ ↦ ∫ t in Set.Iic x, t * (t - x) ∂μ) μ := by
    refine (integrable_ite_le_mul_sub h2).integral_prod_right.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [integral_ite_le_eq_setIntegral]
  have hint_eval : Integrable (steinEvalFn μ) μ := by
    simpa only [steinEvalFn_def] using hint_raw.div_const Var[id; μ]
  have hint_cdf : Integrable (ProbabilityTheory.cdf μ) μ :=
    Integrable.of_bound (ProbabilityTheory.cdf μ).mono.measurable.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg μ x)]; exact cdf_le_one μ x)
  have hfub : ∫ x, (∫ t in Set.Iic x, t * (t - x) ∂μ) ∂μ =
      ∫ p : ℝ × ℝ, (if p.1 ≤ p.2 then p.1 * (p.1 - p.2) else 0) ∂(μ.prod μ) := by
    rw [integral_prod_symm _ (integrable_ite_le_mul_sub h2)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [integral_ite_le_eq_setIntegral]
  rw [steinDepartureStar_def, integral_sub hint_eval hint_cdf, integral_cdf_eq_half]
  simp only [steinEvalFn_apply, integral_div, hfub]

/-- **Equation (2)**: `∫ x, ∫ t ≤ x, t ^ 2 ∂μ ∂μ = (1 / 2) * E[min(X₁, X₂)^2]`. -/
theorem eq_2_half_min_sq {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) :
    ∫ x, ∫ t in Set.Iic x, t ^ 2 ∂μ ∂μ =
      (1 / 2 : ℝ) * ∫ p : ℝ × ℝ, (min p.1 p.2) ^ 2 ∂(μ.prod μ) := by
  have hfub : ∫ x, ∫ t in Set.Iic x, t ^ 2 ∂μ ∂μ =
      ∫ p : ℝ × ℝ, (if p.1 ≤ p.2 then p.1 ^ 2 else 0) ∂(μ.prod μ) := by
    rw [integral_prod_symm _ (integrable_ite_le_sq h2)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [integral_ite_le_eq_setIntegral]
  rw [hfub, half_integral_prod_of_symm (integrable_min_sq_prod h2) fun p ↦ by simp [min_comm]]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only; split_ifs with h <;> simp [h]

/-- **Equation (3)**: `∫ x, ∫ t ≤ x, t * x ∂μ ∂μ = E[X₁ X₂ I(X₁ < X₂)]`. -/
theorem eq_3_prod_lt {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) :
    ∫ x, ∫ t in Set.Iic x, t * x ∂μ ∂μ =
      ∫ p : ℝ × ℝ, (if p.1 < p.2 then p.1 * p.2 else 0) ∂(μ.prod μ) := by
  have hint_lem :=
    integrable_ite_of_integrable (integrable_prod_mul_of_memLp h2) measurableSet_fst_le_snd
  have hfub : (∫ x, ∫ t, (if t ≤ x then t * x else 0) ∂μ ∂μ) =
      ∫ x, ∫ t in Set.Iic x, t * x ∂μ ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact integral_ite_le_eq_setIntegral μ x fun t ↦ t * x
  rw [← hfub, ← integral_prod_symm _ hint_lem]
  refine integral_congr_ae ((ae_ne_prod (μ := μ)).mono fun p hp ↦ ?_)
  simp [lt_iff_le_and_ne, hp]

/-- Intermediate asymmetric product representation of `steinDepartureStar μ`
(Section 2, unnumbered display on line 111). -/
theorem eq_asymmetric_steinDepartureStar {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h2 : MemLp (id : ℝ → ℝ) 2 μ) :
    steinDepartureStar μ =
      (∫ p : ℝ × ℝ,
          ((min p.1 p.2) ^ 2 - 2 * (if p.1 < p.2 then p.1 * p.2 else 0)) ∂(μ.prod μ)) /
        (2 * Var[id; μ]) - 1 / 2 := by
  have hint_lem :=
    integrable_ite_of_integrable (integrable_prod_mul_of_memLp h2) measurableSet_fst_le_snd
  have hint_ltm :=
    integrable_ite_of_integrable (integrable_prod_mul_of_memLp h2) measurableSet_fst_lt_snd
  have hsplit : (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then p.1 * (p.1 - p.2) else 0) =
      fun p : ℝ × ℝ ↦
        (if p.1 ≤ p.2 then p.1 ^ 2 else 0) - (if p.1 ≤ p.2 then p.1 * p.2 else 0) := by
    ext p; split_ifs <;> ring
  have hsq_half : ∫ p : ℝ × ℝ, (if p.1 ≤ p.2 then p.1 ^ 2 else 0) ∂(μ.prod μ) =
      (1 / 2 : ℝ) * ∫ p : ℝ × ℝ, (min p.1 p.2) ^ 2 ∂(μ.prod μ) := by
    rw [← eq_2_half_min_sq h2, integral_prod_symm _ (integrable_ite_le_sq h2)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [integral_ite_le_eq_setIntegral]
  have hlt_eq : ∫ p : ℝ × ℝ, (if p.1 ≤ p.2 then p.1 * p.2 else 0) ∂(μ.prod μ) =
      ∫ p : ℝ × ℝ, (if p.1 < p.2 then p.1 * p.2 else 0) ∂(μ.prod μ) := by
    refine integral_congr_ae ((ae_ne_prod (μ := μ)).mono fun p hp ↦ ?_)
    simp [lt_iff_le_and_ne, hp]
  rw [eq_1_steinDepartureStar h2, hsplit, integral_sub (integrable_ite_le_sq h2) hint_lem,
    hsq_half, hlt_eq, integral_sub (integrable_min_sq_prod h2) (hint_ltm.const_mul 2),
    integral_const_mul]
  ring

/-- Product-measure formula for `steinDeltaOne μ`. -/
theorem steinDeltaOne_eq_integral_prod (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    steinDeltaOne μ = ∫ p : ℝ × ℝ, ((min p.1 p.2) ^ 2 - p.1 * p.2) ∂(μ.prod μ) := by
  rw [steinDeltaOne_def, uStatMean_def]
  have heq : steinKernel = fun y : Fin 2 → ℝ ↦
      (fun p : ℝ × ℝ ↦ (min p.1 p.2) ^ 2 - p.1 * p.2)
        (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ) y) := by
    ext y; simp [steinKernel_apply, MeasurableEquiv.piFinTwo]
  rw [heq]; exact (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ)).integral_comp' _

/-- **Equation (4)**: for any atomless square-integrable probability measure `μ`, the departure
measures `Δ*(F)` and `Δ(F) = Δ₁(F) / (2 σ²) - 1 / 2` coincide. -/
theorem eq_4_steinDepartureStar_eq_steinDeparture {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h2 : MemLp (id : ℝ → ℝ) 2 μ) :
    steinDepartureStar μ = steinDeparture μ := by
  have hint_ltm :=
    integrable_ite_of_integrable (integrable_prod_mul_of_memLp h2) measurableSet_fst_lt_snd
  have hlt_half : ∫ p : ℝ × ℝ, (if p.1 < p.2 then p.1 * p.2 else 0) ∂(μ.prod μ) =
      (1 / 2 : ℝ) * ∫ p : ℝ × ℝ, p.1 * p.2 ∂(μ.prod μ) := by
    rw [half_integral_prod_of_symm (integrable_prod_mul_of_memLp h2) fun p ↦ mul_comm p.2 p.1]
    refine integral_congr_ae ((ae_ne_prod (μ := μ)).mono fun p hp ↦ ?_)
    simp [lt_iff_le_and_ne, hp]
  rw [eq_asymmetric_steinDepartureStar h2, steinDeparture_def, steinDeltaOne_eq_integral_prod,
    integral_sub (integrable_min_sq_prod h2) (hint_ltm.const_mul 2), integral_const_mul, hlt_half,
    integral_sub (integrable_min_sq_prod h2) (integrable_prod_mul_of_memLp h2)]
  ring

/-- Unbiasedness of `steinUStatOne` as an estimator of `steinDeltaOne μ` for `2 ≤ n`
(Section 2, line 119). -/
theorem integral_steinUStatOne_eq_steinDeltaOne {n : ℕ} (hn : 2 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h2 : MemLp (id : ℝ → ℝ) 2 μ) :
    ∫ x : Fin n → ℝ, steinUStatOne x ∂(Measure.pi fun _ : Fin n ↦ μ) = steinDeltaOne μ := by
  have hne : Nonempty (Fin 2 ↪ Fin n) := ⟨⟨Fin.castLE hn, Fin.castLE_injective hn⟩⟩
  rw [steinUStatOne_def, steinDeltaOne_def, uStatMean_def]
  exact integral_orderedUStatistic_pi hne μ (integrable_steinKernel_of_memLp_two h2)

private def offDiagPairs (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι × ι) :=
  Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2

private def finTwoEmbeddingEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (Fin 2 ↪ ι) ≃ {p : ι × ι // p ∈ offDiagPairs ι} where
  toFun e := ⟨(e 0, e 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective.ne (by decide)⟩⟩
  invFun p := ⟨![p.1.1, p.1.2], fun i j _ ↦ by
    have hp : p.1.1 ≠ p.1.2 := (Finset.mem_filter.mp p.2).2
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
  left_inv e := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨a, b⟩, _⟩; rfl

private lemma orderedUStatistic_fin_two_eq_double_sum_lt {n : ℕ} (hn : 2 ≤ n)
    {h : (Fin 2 → ℝ) → ℝ} (hh : IsSymmetricKernel h) (x : Fin n → ℝ) :
    orderedUStatistic h x =
      ((Nat.choose n 2 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), h ![x i, x j] := by
  rw [orderedUStatistic_def, smul_eq_mul]
  have hcard : Fintype.card (Fin 2 ↪ Fin n) = 2 * Nat.choose n 2 := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_eq_factorial_mul_choose]; norm_num
  have hsum_emb :
      (∑ e : Fin 2 ↪ Fin n, h (x ∘ e)) = ∑ p ∈ offDiagPairs (Fin n), h ![x p.1, x p.2] := by
    rw [Fintype.sum_equiv (finTwoEmbeddingEquiv (Fin n)) _
      (fun p ↦ h ![x p.1.1, x p.1.2]) fun e ↦ by
        have he : x ∘ e = ![x (e 0), x (e 1)] := by ext k; fin_cases k <;> rfl
        rw [he]; rfl]
    exact Finset.sum_coe_sort (offDiagPairs (Fin n)) fun p ↦ h ![x p.1, x p.2]
  let lower := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
  let upper := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  have hpart : offDiagPairs (Fin n) = upper ∪ lower := by
    ext ⟨a, b⟩; simp only [offDiagPairs, lower, upper, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]; exact ne_iff_lt_or_gt
  have hdisj : Disjoint upper lower := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hswap_sum : (∑ p ∈ lower, h ![x p.1, x p.2]) = ∑ p ∈ upper, h ![x p.1, x p.2] := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa [lower, upper] using hp)
      (fun _ _ _ _ hpq ↦ by ext <;> simp_all)
      (fun q hq ↦ ⟨(q.2, q.1), by simpa [lower, upper] using hq, by ext <;> rfl⟩) fun p _ ↦ ?_
    have heq : ![x p.2, x p.1] ∘ Equiv.swap (0 : Fin 2) 1 = ![x p.1, x p.2] := by
      ext k; fin_cases k <;> rfl
    dsimp only; rw [← heq]; exact hh (Equiv.swap 0 1) ![x p.2, x p.1]
  have hdouble : (∑ p ∈ upper, h ![x p.1, x p.2]) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), h ![x i, x j] := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_filter]
  rw [hcard, hsum_emb, hpart, Finset.sum_union hdisj, hswap_sum, hdouble, ← two_mul]
  have hpos : 0 < Nat.choose n 2 := Nat.choose_pos hn
  push_cast; field_simp

/-- Double-sum U-statistic representation of `steinUStatOne` for `2 ≤ n`
(Section 2, unnumbered display on line 117). -/
theorem steinUStatOne_eq_double_sum {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    steinUStatOne x =
      ((Nat.choose n 2 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), steinKernel ![x i, x j] := by
  rw [steinUStatOne_apply]
  exact orderedUStatistic_fin_two_eq_double_sum_lt hn isSymmetricKernel_steinKernel x

/-- Exact degree-$2$ U-statistic representation of the Bessel-corrected sample variance `S²`:
for every finite index type with `2 ≤ Fintype.card ι`,
`unbiasedSampleVariance x = orderedUStatistic varianceKernel x`. -/
theorem unbiasedSampleVariance_eq_orderedUStatistic {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (x : ι → ℝ) :
    ProbabilityTheory.unbiasedSampleVariance x =
      ProbabilityTheory.orderedUStatistic varianceKernel x := by
  classical
  rw [ProbabilityTheory.unbiasedSampleVariance_eq_sum_pairs hcard,
    ProbabilityTheory.orderedUStatistic_def, smul_eq_mul]
  have hcard_emb : Fintype.card (Fin 2 ↪ ι) = Fintype.card ι * (Fintype.card ι - 1) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_succ,
      Nat.descFactorial_one, mul_comm]
  have hsum_emb : (∑ e : Fin 2 ↪ ι, varianceKernel (x ∘ e)) =
      ∑ p ∈ offDiagPairs ι, (x p.1 - x p.2) ^ 2 / 2 := by
    rw [Fintype.sum_equiv (finTwoEmbeddingEquiv ι) _ (fun p ↦ (x p.1.1 - x p.1.2) ^ 2 / 2)
      fun e ↦ by simp [varianceKernel_apply, finTwoEmbeddingEquiv]]
    exact Finset.sum_coe_sort (offDiagPairs ι) fun p ↦ (x p.1 - x p.2) ^ 2 / 2
  have hsum_all : (∑ p ∈ offDiagPairs ι, (x p.1 - x p.2) ^ 2 / 2) =
      (∑ i : ι, ∑ j : ι, (x i - x j) ^ 2) / 2 := by
    simp_rw [Finset.sum_div]
    rw [show (∑ i : ι, ∑ j : ι, (x i - x j) ^ 2 / 2) =
        ∑ p : ι × ι, (x p.1 - x p.2) ^ 2 / 2 from
      (Fintype.sum_prod_type fun p : ι × ι ↦ (x p.1 - x p.2) ^ 2 / 2).symm,
      offDiagPairs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : p.1 = p.2
    · simp [h]
    · simp [h]
  have hcast : ((Fintype.card (Fin 2 ↪ ι) : ℕ) : ℝ) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
    rw [hcard_emb]
    have h1 : 1 ≤ Fintype.card ι := by omega
    push_cast [Nat.cast_sub h1]; rfl
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  have hn1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  rw [hsum_emb, hsum_all, hcast]
  field_simp [hn_pos.ne', hn1_pos.ne']

/-- Population expectation of `varianceKernel` equals `Var[id; μ]` for every `L^2` probability
measure `μ`. -/
theorem uStatMean_varianceKernel_eq_variance {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) :
    ProbabilityTheory.uStatMean μ varianceKernel = Var[id; μ] := by
  rw [ProbabilityTheory.uStatMean_def]
  have heq : varianceKernel = fun y : Fin 2 → ℝ ↦
      (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 / 2)
        (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ) y) := by
    ext y; simp [varianceKernel_apply, MeasurableEquiv.piFinTwo]
  rw [heq, (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ)).integral_comp']
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ := by simpa [sq_abs] using h2.integrable_sq
  have hexp : (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 / 2) =
      fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * (p.1 ^ 2 + p.2 ^ 2 - 2 * (p.1 * p.2)) := by ext p; ring
  rw [hexp, integral_const_mul,
    integral_sub (integrable_sq_fst_add_snd h2) ((integrable_prod_mul_of_memLp h2).const_mul 2),
    integral_add (hsq.comp_fst μ) (hsq.comp_snd μ), integral_const_mul]
  have ip1 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(μ.prod μ) = ∫ t, t ^ 2 ∂μ := by
    rw [integral_prod _ (hsq.comp_fst μ)]; simp [integral_const]
  have ip2 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(μ.prod μ) = ∫ t, t ^ 2 ∂μ := by
    rw [integral_prod_symm _ (hsq.comp_snd μ)]; simp [integral_const]
  have ip12 := integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ ↦ x) (fun x : ℝ ↦ x)
  rw [ip1, ip2, ip12, variance_eq_sub h2]
  change (1 / 2 : ℝ) * ((∫ t, t ^ 2 ∂μ) + (∫ t, t ^ 2 ∂μ) - 2 * ((∫ t, t ∂μ) * ∫ t, t ∂μ)) =
    (∫ t, t ^ 2 ∂μ) - (∫ t, t ∂μ) ^ 2
  ring

/-- Unbiasedness of `unbiasedSampleVariance` under product measures `μ^{\otimes n}` for `2 ≤ n`
(Section 2, line 119). -/
theorem integral_unbiasedSampleVariance_pi_eq_variance {n : ℕ} (hn : 2 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h2 : MemLp (id : ℝ → ℝ) 2 μ) :
    ∫ x : Fin n → ℝ, ProbabilityTheory.unbiasedSampleVariance x ∂(Measure.pi fun _ : Fin n ↦ μ) =
      Var[id; μ] := by
  have hne : Nonempty (Fin 2 ↪ Fin n) := ⟨⟨Fin.castLE hn, Fin.castLE_injective hn⟩⟩
  have hfun : (ProbabilityTheory.unbiasedSampleVariance : (Fin n → ℝ) → ℝ) =
      ProbabilityTheory.orderedUStatistic varianceKernel :=
    funext fun x ↦ unbiasedSampleVariance_eq_orderedUStatistic (by simpa using hn) x
  rw [hfun, integral_orderedUStatistic_pi hne μ (integrable_varianceKernel_of_memLp_two h2),
    ← ProbabilityTheory.uStatMean_def, uStatMean_varianceKernel_eq_variance h2]

private lemma isSymmetricKernel_finTwo {f : (Fin 2 → ℝ) → ℝ}
    (hf : ∀ a b, f ![a, b] = f ![b, a]) : IsSymmetricKernel f := by
  intro e y
  have hy : y = ![y 0, y 1] := by ext k; fin_cases k <;> rfl
  have hye : y ∘ e = ![y (e 0), y (e 1)] := by ext k; fin_cases k <;> rfl
  have h2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  rw [hye]; rcases h2 (e 0) with h0 | h0 <;> rcases h2 (e 1) with h1 | h1 <;> simp_all [← hy]

private lemma two_mul_choose_two_cast {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) * (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose n 2
  rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two] at h1
  have hcast : ((2 * Nat.choose n 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast h1.symm.trans (mul_comm _ _)
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast; exact hcast

private lemma card_filter_gt {n : ℕ} (k : Fin n) :
    (Finset.univ.filter (fun i : Fin n ↦ k < i)).card = n - 1 - (k : ℕ) := by
  have hbij : (Finset.univ.filter (fun i : Fin n ↦ k < i)).card =
      (Finset.Ico ((k : ℕ) + 1) n).card :=
    Finset.card_bij (fun i _ ↦ (i : ℕ))
      (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
      (fun _ _ _ _ hij ↦ Fin.ext hij)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
  rw [hbij, Nat.card_Ico]; omega

/-- **Equation (5)**: order-statistic representation of the scale-invariant test statistic
`steinDeltaHat` for `2 ≤ n`, with 0-indexed weights `n - 1 - k` matching `(n - i)` for 1-indexed
`i = 1, …, n - 1` (Section 2, line 124). -/
theorem eq_5_steinDeltaHat_eq_orderStatistic {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    steinDeltaHat x =
      ((n : ℝ) * ((n : ℝ) - 1) * ProbabilityTheory.unbiasedSampleVariance x)⁻¹ *
          ∑ k : Fin n, ((n - 1 - (k : ℕ) : ℕ) : ℝ) * (TauCeti.orderStatistic k x) ^ 2 -
        ((n : ℝ) * ((n : ℝ) - 1) * ProbabilityTheory.unbiasedSampleVariance x)⁻¹ *
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
            TauCeti.orderStatistic i x * TauCeti.orderStatistic j x -
        1 / 2 := by
  let kMin : (Fin 2 → ℝ) → ℝ := fun y ↦ (min (y 0) (y 1)) ^ 2
  let kProd : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0 * y 1
  have hkMin_sym := isSymmetricKernel_finTwo (f := kMin) fun _ _ ↦ by simp [kMin, min_comm]
  have hkProd_sym := isSymmetricKernel_finTwo (f := kProd) fun _ _ ↦ by simp [kProd, mul_comm]
  have hsplit : steinKernel = fun y ↦ kMin y + (-1 : ℝ) • kProd y := by
    ext y; simp only [steinKernel_apply, smul_eq_mul, kMin, kProd]; ring
  rw [steinDeltaHat_apply, steinUStatOne_apply, hsplit, orderedUStatistic_add,
    orderedUStatistic_smul]
  have hmin_eq :
      orderedUStatistic kMin x =
        ((Nat.choose n 2 : ℕ) : ℝ)⁻¹ *
          ∑ k : Fin n, ((n - 1 - (k : ℕ) : ℕ) : ℝ) * (TauCeti.orderStatistic k x) ^ 2 := by
    rw [← orderedUStatistic_comp_equiv kMin x (Tuple.sort x),
      orderedUStatistic_fin_two_eq_double_sum_lt hn hkMin_sym]
    congr 1
    have hmono : Monotone (x ∘ Tuple.sort x) := Tuple.monotone_sort x
    have hterm :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
            kMin ![(x ∘ Tuple.sort x) i, (x ∘ Tuple.sort x) j]) =
          ∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (i < ·), (TauCeti.orderStatistic i x) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [kMin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hmin := min_eq_left (hmono (Finset.mem_filter.mp hj).2.le)
      dsimp only [Function.comp_apply] at hmin ⊢; rw [hmin, ← TauCeti.orderStatistic_def i x]
    rw [hterm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_filter_gt i]
  have hprod_eq :
      orderedUStatistic kProd x =
        ((Nat.choose n 2 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
            TauCeti.orderStatistic i x * TauCeti.orderStatistic j x := by
    rw [← orderedUStatistic_comp_equiv kProd x (Tuple.sort x),
      orderedUStatistic_fin_two_eq_double_sum_lt hn hkProd_sym]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [kProd, TauCeti.orderStatistic_def]
  rw [hmin_eq, hprod_eq, smul_eq_mul]
  set S2 := ProbabilityTheory.unbiasedSampleVariance x
  have hden : (2 * (Nat.choose n 2 : ℝ)) * S2 = (n : ℝ) * ((n : ℝ) - 1) * S2 := by
    rw [two_mul_choose_two_cast hn]
  by_cases hS2 : S2 = 0
  · simp [hS2]
  · have hchoose : (Nat.choose n 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
    have hnn1 : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
      rw [← two_mul_choose_two_cast hn]; exact mul_ne_zero two_ne_zero hchoose
    rw [← hden]
    field_simp [hS2, hchoose]
    ring

end DepartureAndUStat

/-! ### 3. Null Vanishing Across `H₀` and Line 90 Counterexample Under `H₁` -/

section NullAndAlternativeAnalysis

/-- Antithetic sum identity for `steinKernel`:
`steinKernel ![a, b] + steinKernel ![-a, -b] = (a - b) ^ 2`. -/
theorem steinKernel_add_neg (a b : ℝ) :
    steinKernel ![a, b] + steinKernel ![-a, -b] = (a - b) ^ 2 := by
  simp only [steinKernel_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_right (neg_le_neg h)]; ring
  · rw [min_eq_right h, min_eq_left (neg_le_neg h)]; ring

/-- Any symmetric centered square-integrable probability measure satisfies
`steinDeltaOne μ = Var[id; μ]`. -/
theorem steinDeltaOne_eq_variance_of_symmetric {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) (hsym : μ.map Neg.neg = μ) (hm : ∫ t, t ∂μ = 0) :
    steinDeltaOne μ = Var[id; μ] := by
  let K : ℝ × ℝ → ℝ := fun p ↦ steinKernel ![p.1, p.2]
  have hK_eq : K = fun p : ℝ × ℝ ↦ (min p.1 p.2) ^ 2 - p.1 * p.2 := by
    ext p; simp [K, steinKernel_apply]
  have hK_int : Integrable K (μ.prod μ) := by
    rw [hK_eq]
    exact (integrable_min_sq_prod h2).sub (integrable_prod_mul_of_memLp h2)
  have hneg_mp : MeasurePreserving Neg.neg μ μ := ⟨measurable_neg, hsym⟩
  let negProd : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ)
  have hprod_mp : MeasurePreserving negProd (μ.prod μ) (μ.prod μ) := hneg_mp.prod hneg_mp
  have hK_neg_int : Integrable (fun p : ℝ × ℝ ↦ K (negProd p)) (μ.prod μ) :=
    (hprod_mp.integrable_comp_emb negProd.measurableEmbedding).mpr hK_int
  have hsum : 2 * steinDeltaOne μ = ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂(μ.prod μ) := by
    rw [two_mul, steinDeltaOne_eq_integral_prod, ← hK_eq]
    nth_rw 2 [← hprod_mp.integral_comp' K]
    rw [← integral_add hK_int hK_neg_int]
    exact integral_congr_ae (ae_of_all _ fun p ↦ steinKernel_add_neg p.1 p.2)
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ := by simpa [sq_abs] using h2.integrable_sq
  have hexpand : (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) =
      fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 - 2 * (p.1 * p.2) := by ext p; ring
  rw [hexpand,
    integral_sub (integrable_sq_fst_add_snd h2) ((integrable_prod_mul_of_memLp h2).const_mul 2),
    integral_add (hsq.comp_fst μ) (hsq.comp_snd μ), integral_const_mul] at hsum
  have ip1 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(μ.prod μ) = ∫ t, t ^ 2 ∂μ := by
    rw [integral_prod _ (hsq.comp_fst μ)]; simp [integral_const]
  have ip2 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(μ.prod μ) = ∫ t, t ^ 2 ∂μ := by
    rw [integral_prod_symm _ (hsq.comp_snd μ)]; simp [integral_const]
  have ip12 := integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ ↦ x) (fun x : ℝ ↦ x)
  rw [hm, mul_zero] at ip12
  rw [ip1, ip2, ip12] at hsum
  rw [variance_id_eq_integral_sq_of_mean_zero h2 hm]
  linarith

/-- Any symmetric centered square-integrable probability measure with positive variance satisfies
`steinDeparture μ = 0`. -/
theorem steinDeparture_eq_zero_of_symmetric {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) (hsym : μ.map Neg.neg = μ) (hm : ∫ t, t ∂μ = 0)
    (hv : 0 < Var[id; μ]) :
    steinDeparture μ = 0 := by
  rw [steinDeparture_def, steinDeltaOne_eq_variance_of_symmetric h2 hsym hm]
  have hne : Var[id; μ] ≠ 0 := hv.ne'
  field_simp [hne]
  ring

/-- Any symmetric atomless centered square-integrable probability measure with positive variance
satisfies `steinDepartureStar μ = 0`, refuting Section 2 line 90's claim that `Δ*(F) ≠ 0` under
all non-normal alternatives `H₁`. -/
theorem steinDepartureStar_eq_zero_of_symmetric {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h2 : MemLp (id : ℝ → ℝ) 2 μ) (hsym : μ.map Neg.neg = μ)
    (hm : ∫ t, t ∂μ = 0) (hv : 0 < Var[id; μ]) :
    steinDepartureStar μ = 0 := by
  rw [eq_4_steinDepartureStar_eq_steinDeparture h2,
    steinDeparture_eq_zero_of_symmetric h2 hsym hm hv]

/-- Exact vanishing of `steinDeparture (gaussianReal 0 v) = 0` across the entire null family
`H₀ = {N(0, σ²) : σ² ∈ (0, ∞)}`. -/
theorem steinDeparture_gaussianReal_zero {v : ℝ≥0} (hv : v ≠ 0) :
    steinDeparture (gaussianReal 0 v) = 0 := by
  have h2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) :=
    memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hsym : (gaussianReal 0 v).map Neg.neg = gaussianReal 0 v := by
    simpa using TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 v 0 (-1)
  have hv_pos : 0 < Var[id; gaussianReal 0 v] := by
    rw [variance_id_gaussianReal']
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  exact steinDeparture_eq_zero_of_symmetric h2 hsym (by simp) hv_pos

/-- Exact vanishing of `steinDepartureStar (gaussianReal 0 v) = 0` across the entire null family
`H₀ = {N(0, σ²) : σ² ∈ (0, ∞)}`. -/
theorem steinDepartureStar_gaussianReal_zero {v : ℝ≥0} (hv : v ≠ 0) :
    steinDepartureStar (gaussianReal 0 v) = 0 := by
  have _ : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have h2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) :=
    memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  rw [eq_4_steinDepartureStar_eq_steinDeparture h2, steinDeparture_gaussianReal_zero hv]

/-- Exact value `steinDeltaOne (gaussianReal 0 v) = v` for all `v : ℝ≥0`. -/
theorem steinDeltaOne_gaussianReal_zero (v : ℝ≥0) :
    steinDeltaOne (gaussianReal 0 v) = (v : ℝ) := by
  have h2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) :=
    memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hsym : (gaussianReal 0 v).map Neg.neg = gaussianReal 0 v := by
    simpa using TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 v 0 (-1)
  rw [steinDeltaOne_eq_variance_of_symmetric h2 hsym (by simp), variance_id_gaussianReal']

private lemma map_neg_uniformMeasure_symm (a : ℝ) :
    (TauCeti.Probability.uniformMeasure (-a) a).map Neg.neg =
      TauCeti.Probability.uniformMeasure (-a) a := by
  rcases le_or_gt a 0 with ha | ha
  · rw [TauCeti.Probability.uniformMeasure_eq_zero_of_le (by linarith), Measure.map_zero]
  · refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply measurable_neg hs, TauCeti.Probability.uniformMeasure_apply,
      TauCeti.Probability.uniformMeasure_apply]
    have hvol (t : Set ℝ) (ht : MeasurableSet t) :
        volume (t ∩ Set.Ioc (-a) a) = volume (t ∩ Set.Ioo (-a) a) := by
      rw [← Measure.restrict_apply ht, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
        Measure.restrict_apply ht]
    have hpre : (Neg.neg ⁻¹' s) ∩ Set.Ioo (-a) a = Neg.neg ⁻¹' (s ∩ Set.Ioo (-a) a) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
      exact ⟨fun ⟨hx, h1, h2⟩ ↦ ⟨hx, by linarith, by linarith⟩,
        fun ⟨hx, h1, h2⟩ ↦ ⟨hx, by linarith, by linarith⟩⟩
    rw [hvol _ (measurable_neg hs), hvol _ hs, hpre,
      (Measure.measurePreserving_neg volume).measure_preimage
        (hs.inter measurableSet_Ioo).nullMeasurableSet]

private lemma uniformMeasure_neg_sqrt_three_props :
    let μ := TauCeti.Probability.uniformMeasure (-√3) √3
    IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ MemLp (id : ℝ → ℝ) 2 μ ∧
      (∫ t, t ∂μ = 0) ∧ (Var[id; μ] = 1) := by
  let μ := TauCeti.Probability.uniformMeasure (-√3) √3
  have hlt : -√3 < √3 := by have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3); linarith
  have hprob := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hlt
  have h2 : MemLp (id : ℝ → ℝ) 2 μ := by
    refine MemLp.of_bound aestronglyMeasurable_id (√3) ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := -√3) (b := √3)] with x hx
    rw [id_eq, Real.norm_eq_abs, abs_le]; exact ⟨hx.1.le, hx.2⟩
  have hm : ∫ t, t ∂μ = 0 := by rw [TauCeti.Probability.integral_id_uniformMeasure hlt]; ring
  refine ⟨hprob, ⟨fun x ↦ by
    rw [TauCeti.Probability.uniformMeasure_apply,
      measure_mono_null Set.inter_subset_left (measure_singleton x : volume {x} = 0),
      mul_zero]⟩, h2, hm, ?_⟩
  have hvar := TauCeti.Probability.variance_id_uniformMeasure hlt
  have hsq : (√3 - -√3) ^ 2 = 12 := by
    rw [sub_neg_eq_add, ← two_mul, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hvar, hsq]; norm_num

/-- The standardized uniform distribution `uniformMeasure (-√3) √3` has `steinDepartureStar = 0`
and `steinDeparture = 0`. -/
theorem steinDepartureStar_uniformMeasure_neg_sqrt_three :
    steinDepartureStar (TauCeti.Probability.uniformMeasure (-√3) √3) = 0 ∧
      steinDeparture (TauCeti.Probability.uniformMeasure (-√3) √3) = 0 := by
  obtain ⟨_, _, h2, hm, hvar⟩ := uniformMeasure_neg_sqrt_three_props
  have hv_pos : 0 < Var[id; TauCeti.Probability.uniformMeasure (-√3) √3] := by
    rw [hvar]; exact zero_lt_one
  exact ⟨steinDepartureStar_eq_zero_of_symmetric h2 (map_neg_uniformMeasure_symm √3) hm hv_pos,
    steinDeparture_eq_zero_of_symmetric h2 (map_neg_uniformMeasure_symm √3) hm hv_pos⟩

/-- Refutation witness for Section 2 line 90's claim that `Δ*(F) ≠ 0` under all alternatives `H₁`:
`uniformMeasure (-√3) √3` is a continuous (atomless), centered, unit-variance probability law
distinct from every `gaussianReal m v` (hence in `H₁`), yet satisfies
`steinDepartureStar μ = 0` and `steinDeparture μ = 0`. -/
theorem refute_line_90_uniform_witness :
    let μ := TauCeti.Probability.uniformMeasure (-√3) √3
    IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ MemLp (id : ℝ → ℝ) 2 μ ∧
      (∫ t, t ∂μ = 0) ∧ (Var[id; μ] = 1) ∧
      (∀ m : ℝ, ∀ v : ℝ≥0, μ ≠ gaussianReal m v) ∧
      steinDepartureStar μ = 0 ∧ steinDeparture μ = 0 := by
  obtain ⟨hprob, hnull, h2, hm, hvar⟩ := uniformMeasure_neg_sqrt_three_props
  have hlt : -√3 < √3 := by have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3); linarith
  have hne_all : ∀ m : ℝ, ∀ v : ℝ≥0,
      TauCeti.Probability.uniformMeasure (-√3) √3 ≠ gaussianReal m v := by
    intro m v hEq
    rcases eq_or_ne v 0 with rfl | hv0
    · have h0 : TauCeti.Probability.uniformMeasure (-√3) √3 {m} = 0 := measure_singleton m
      have h1 : gaussianReal m 0 {m} = 1 := by simp [gaussianReal_zero_var]
      rw [hEq, h1] at h0; exact one_ne_zero h0
    · have hcdf_u : ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure (-√3) √3) (√3) =
          1 := by rw [TauCeti.Probability.cdf_uniformMeasure hlt]; simp [hlt.not_ge]
      have hcdf_g := TauCeti.Probability.cdf_gaussianReal_lt_one m hv0 (√3)
      rw [hEq] at hcdf_u; linarith
  exact ⟨hprob, hnull, h2, hm, hvar, hne_all,
    steinDepartureStar_uniformMeasure_neg_sqrt_three.1,
    steinDepartureStar_uniformMeasure_neg_sqrt_three.2⟩

end NullAndAlternativeAnalysis

end Papers.arxiv_2001_07932

end
