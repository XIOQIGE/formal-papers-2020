module

public import Papers.arxiv_2012_14568.Concordance

import PaperLib.Probability.GaussianCorrelation.Anderson
import PaperLib.Probability.GaussianCorrelation.Royen
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convex.LogConcave
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Strict Positivity of Covariance under Positive Concordant Order

This module gives a complete, self-contained proof of the key analytic step in Theorem 2.6
(`main.tex`): if `U, V : MvPolynomial (Fin n) ℝ` are symmetric
(even), quasi-convex polynomials with `U 0 = V 0 = 0` and positive concordant order
`concordantOrder U V > 0`, and `X` has standard Gaussian law on `EuclideanSpace ℝ (Fin n)`, then
`cov[evalEuclidean U ∘ X, evalEuclidean V ∘ X; P] > 0`.

## Proof strategy (avoiding the conditional-expectation error in `main.tex`)

Decompose `EuclideanSpace ℝ (Fin n)` orthogonally as `H₁ ⊕⊥ H₂ ⊕⊥ H₃`, where
`H₁ = splitH₁ U V` (dimension `r = concordantOrder U V > 0`), `H₂ = splitH₂ U V`, and
`H₃ = splitH₃ U`. The projections `(Y₁, Y₂, Y₃)` are independent standard Gaussians on
`(H₁, H₂, H₃)`.

1. Express `cov[U, V; stdGaussian E]` via Hoeffding's layer-cake identity over `(0, ∞)²` in terms
   of `P(U ≤ k₁, V ≤ k₂) - P(U ≤ k₁) P(V ≤ k₂)`, which is everywhere nonnegative by Royen's
   Gaussian correlation inequality on `E`.
2. Condition on `Y₁ ∈ H₁` via `q₁(k₁, y₁) = γ_{H₂}{y₂ | U(y₁ + y₂) ≤ k₁}` and
   `q₂(k₂, y₁) = γ_{H₃}{y₃ | V(y₁ + y₃) ≤ k₂}`. Both are even and log-concave by Prékopa's
   marginal theorem (`Convex.logConcave_measure_preimage_prodMk`), so their strict superlevel sets
   are convex and origin-symmetric.
3. For `(k₁, k₂) ∈ [1, 2] × [K₂, K₂ + 1]`, compactness of `{w ∈ S_U^⊥ | U(w) ≤ 2}` confines the
   support of `q₁(k₁, ·)` inside `closedBall 0 R ⊆ H₁` while `q₁(k₁, ·) ≥ c₀ > 0` on `ball 0 r₁`.
   For large `K₂`, `q₂(k₂, ·) ≥ 1 / 2` on `closedBall 0 R`, while dominated convergence along a
   ray in `H₁` and uniform continuity on a compact ball in `H₃` yield an open ball
   `ball y₀ δ ⊆ H₁` on which `q₂(k₂, ·) < 1 / 4`. Applying layer-cake and Royen on `H₁` gives a
   uniform strictly positive lower bound on `P(U ≤ k₁, V ≤ k₂) - P(U ≤ k₁) P(V ≤ k₂)` over
   `[1, 2] × [K₂, K₂ + 1]`, proving `cov[U(X), V(X); P] > 0`.

## Main declarations

- `ProbabilityTheory.covariance_evalEuclidean_pos_of_concordantOrder_pos`: strict positivity of
  `cov[evalEuclidean U ∘ X, evalEuclidean V ∘ X; P]` whenever `0 < concordantOrder U V`.

## Source correspondence

- `main.tex`:
  - Core implication `r > 0 → Cov(U(X), V(X)) > 0` in the proof of Theorem 2.6 (
    lines 340–342 and 356–449):
    `ProbabilityTheory.covariance_evalEuclidean_pos_of_concordantOrder_pos`.

## Formalization notes

The proof in `main.tex` (lines 366, 416–418) asserts that the conditional expectation $U^*$ is
quasi-convex; see `ErrataCounterexample` for a refutation. This module proves the implication
`r > 0 → Cov(U(X), V(X)) > 0` directly via the slice measures `q₁, q₂` and Prékopa--Leindler
log-concavity, without assuming quasi-convexity of conditional expectations.
-/

public section

noncomputable section

open Filter MeasureTheory MvPolynomial ProbabilityTheory Set TauCeti Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.«arxiv_2012_14568»

open MvPolynomial

namespace ProbabilityTheory

private lemma stdGaussian_pos_of_isOpen_nonempty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} (hs : IsOpen s) (hne : s.Nonempty) :
    0 < stdGaussian E s := by
  obtain ⟨x, hx⟩ := hne
  have hsupp : x ∈ (stdGaussian E).support := by
    rw [TauCeti.Probability.support_stdGaussian E]
    trivial
  exact (Measure.mem_support_iff_forall x).mp hsupp s (hs.mem_nhds hx)

private lemma stdGaussian_closedBall_ge_half {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] :
    ∃ R : ℝ, 0 < R ∧ (1 / 2 : ℝ≥0∞) ≤ stdGaussian E (Metric.closedBall 0 R) := by
  have huniv : ⋃ m : ℕ, Metric.closedBall (0 : E) (m + 1) = Set.univ := by
    ext x
    simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    exact ⟨m, by linarith⟩
  have hmono : Monotone fun m : ℕ ↦ Metric.closedBall (0 : E) (m + 1) := by
    intro a b hab
    exact Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hab 1)
  have htend : Tendsto (fun m : ℕ ↦ stdGaussian E (Metric.closedBall (0 : E) (m + 1))) atTop
      (𝓝 (stdGaussian E Set.univ)) := by
    rw [← huniv]
    exact tendsto_measure_iUnion_atTop hmono
  rw [measure_univ] at htend
  have hlt : (1 / 2 : ℝ≥0∞) < 1 := by
    have : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by simp
    rw [this, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr (by norm_num)
  obtain ⟨m, hm⟩ := (htend.eventually (eventually_ge_nhds hlt)).exists
  exact ⟨(m : ℝ) + 1, by positivity, hm⟩

private lemma stdGaussian_closedBall_compl_lt_eighth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ R : ℝ, 0 < R ∧ stdGaussian E (Metric.closedBall (0 : E) R)ᶜ < (1 / 8 : ℝ≥0∞) := by
  have huniv : ⋃ m : ℕ, Metric.closedBall (0 : E) (m + 1) = Set.univ := by
    ext x
    simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    exact ⟨m, by linarith⟩
  have hmono : Monotone fun m : ℕ ↦ Metric.closedBall (0 : E) (m + 1) := fun a b hab ↦
    Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hab 1)
  have htend : Tendsto (fun m : ℕ ↦ stdGaussian E (Metric.closedBall (0 : E) (m + 1))) atTop
      (𝓝 (stdGaussian E Set.univ)) := by
    rw [← huniv]
    exact tendsto_measure_iUnion_atTop hmono
  rw [measure_univ] at htend
  have hlt : (7 / 8 : ℝ≥0∞) < 1 := by
    have : (7 / 8 : ℝ≥0∞) = ENNReal.ofReal (7 / 8 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    rw [this, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr (by norm_num)
  obtain ⟨m, hm⟩ := (htend.eventually (eventually_gt_nhds hlt)).exists
  refine ⟨(m : ℝ) + 1, by positivity, ?_⟩
  have hadd : stdGaussian E (Metric.closedBall (0 : E) (m + 1)) +
      stdGaussian E (Metric.closedBall (0 : E) (m + 1))ᶜ = 1 := by
    rw [measure_add_measure_compl Metric.isClosed_closedBall.measurableSet, measure_univ]
  have htop : stdGaussian E (Metric.closedBall (0 : E) (m + 1)) ≠ ⊤ := measure_ne_top _ _
  have hsum_lt : stdGaussian E (Metric.closedBall (0 : E) (m + 1)) +
      stdGaussian E (Metric.closedBall (0 : E) (m + 1))ᶜ <
      stdGaussian E (Metric.closedBall (0 : E) (m + 1)) + 1 / 8 := by
    have h78 : (7 / 8 : ℝ≥0∞) + 1 / 8 = 1 := by
      rw [← ENNReal.add_div, show (7 : ℝ≥0∞) + 1 = 8 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num)]
    have h18_ne : (1 / 8 : ℝ≥0∞) ≠ ⊤ := by simp
    nth_rw 1 [hadd, ← h78]
    exact ENNReal.add_lt_add_right h18_ne hm
  exact (ENNReal.add_lt_add_iff_left htop).mp hsum_lt

private lemma covariance_comp_of_hasLaw {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace E] {μ : Measure E} {X : Ω → E} (hX : HasLaw X μ P)
    {f g : E → ℝ} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) :
    cov[f ∘ X, g ∘ X; P] = cov[f, g; μ] := by
  rw [← hX.map_eq]
  exact (covariance_map hf.aestronglyMeasurable hg.aestronglyMeasurable hX.aemeasurable).symm

private lemma measureReal_inter_compl_diff_eq {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {S T : Set E} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    μ.real (Sᶜ ∩ Tᶜ) - μ.real Sᶜ * μ.real Tᶜ = μ.real (S ∩ T) - μ.real S * μ.real T := by
  have hpS : μ.real S + μ.real Sᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hS, probReal_univ]
  have hpT : μ.real T + μ.real Tᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hT, probReal_univ]
  have hS_part : μ.real (S ∩ T) + μ.real (S ∩ Tᶜ) = μ.real S := by
    simpa [Set.sdiff_eq] using measureReal_inter_add_sdiff (μ := μ) (s := S) hT
  have hSc_part : μ.real (Sᶜ ∩ T) + μ.real (Sᶜ ∩ Tᶜ) = μ.real Sᶜ := by
    simpa [Set.sdiff_eq] using measureReal_inter_add_sdiff (μ := μ) (s := Sᶜ) hT
  have hTc_part : μ.real (S ∩ Tᶜ) + μ.real (Sᶜ ∩ Tᶜ) = μ.real Tᶜ := by
    simpa [Set.sdiff_eq, Set.inter_comm] using measureReal_inter_add_sdiff (μ := μ) (s := Tᶜ) hS
  have hSc : μ.real Sᶜ = 1 - μ.real S := by linarith
  have hTc : μ.real Tᶜ = 1 - μ.real T := by linarith
  have hSTc : μ.real (Sᶜ ∩ Tᶜ) = 1 - μ.real S - μ.real T + μ.real (S ∩ T) := by linarith
  rw [hSc, hTc, hSTc]
  ring

private abbrev posLeb : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))

private lemma lintegral_mul_eq_posLeb_meas_lt {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] {A B : E → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hAnn : ∀ x, 0 ≤ A x) :
    ∫⁻ x, ENNReal.ofReal (A x * B x) ∂μ =
      ∫⁻ p : ℝ × ℝ, μ {x | p.1 < A x ∧ p.2 < B x} ∂(posLeb.prod posLeb) := by
  have hmeas_set : MeasurableSet {q : E × (ℝ × ℝ) | q.2.1 < A q.1 ∧ q.2.2 < B q.1} :=
    (measurableSet_lt (measurable_fst.comp measurable_snd) (hA.comp measurable_fst)).inter
      (measurableSet_lt (measurable_snd.comp measurable_snd) (hB.comp measurable_fst))
  have hmeas_ind : Measurable (fun q : E × (ℝ × ℝ) ↦
      {q' : E × (ℝ × ℝ) | q'.2.1 < A q'.1 ∧ q'.2.2 < B q'.1}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) q) :=
    measurable_const.indicator hmeas_set
  have hpt : ∀ x : E, ENNReal.ofReal (A x * B x) =
      ∫⁻ p : ℝ × ℝ,
        {q : E × (ℝ × ℝ) | q.2.1 < A q.1 ∧ q.2.2 < B q.1}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (x, p) ∂(posLeb.prod posLeb) := by
    intro x
    have h1 : ENNReal.ofReal (A x) =
        ∫⁻ t : ℝ, (Set.Iio (A x)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t ∂posLeb := by
      rw [lintegral_indicator measurableSet_Iio, setLIntegral_const, one_mul, posLeb,
        Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
    have h2 : ENNReal.ofReal (B x) =
        ∫⁻ s : ℝ, (Set.Iio (B x)).indicator (fun _ ↦ (1 : ℝ≥0∞)) s ∂posLeb := by
      rw [lintegral_indicator measurableSet_Iio, setLIntegral_const, one_mul, posLeb,
        Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
    rw [ENNReal.ofReal_mul (hAnn x), h1, h2]
    have hm1 : Measurable (fun t : ℝ ↦ (Set.Iio (A x)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t) :=
      measurable_const.indicator measurableSet_Iio
    have hm2 : Measurable (fun s : ℝ ↦ (Set.Iio (B x)).indicator (fun _ ↦ (1 : ℝ≥0∞)) s) :=
      measurable_const.indicator measurableSet_Iio
    rw [← lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable]
    refine lintegral_congr fun ⟨t, s⟩ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_Iio, Set.mem_ofPred_eq]
    by_cases ht : t < A x <;> by_cases hs : s < B x <;> simp [ht, hs]
  simp_rw [hpt]
  rw [lintegral_lintegral_swap hmeas_ind.aemeasurable]
  refine lintegral_congr fun ⟨t, s⟩ ↦ ?_
  have hslice : (fun x : E ↦
      {q : E × (ℝ × ℝ) | q.2.1 < A q.1 ∧ q.2.2 < B q.1}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (x, (t, s))) =
      {x : E | t < A x ∧ s < B x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext x
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have hm : MeasurableSet {x : E | t < A x ∧ s < B x} :=
    (measurableSet_lt measurable_const hA).inter (measurableSet_lt measurable_const hB)
  rw [hslice, lintegral_indicator hm, setLIntegral_const, one_mul]

private lemma integrable_meas_lt_diff_of_memLp {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {A B : E → ℝ}
    (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hAnn : ∀ x, 0 ≤ A x) (hBnn : ∀ x, 0 ≤ B x)
    (hA_lp : MemLp A 2 μ) (hB_lp : MemLp B 2 μ) :
    Integrable (fun p : ℝ × ℝ ↦
      μ.real {x | p.1 < A x ∧ p.2 < B x} -
        μ.real {x | p.1 < A x} * μ.real {x | p.2 < B x}) (posLeb.prod posLeb) ∧
    cov[A, B; μ] =
      ∫ p : ℝ × ℝ,
        (μ.real {x | p.1 < A x ∧ p.2 < B x} -
          μ.real {x | p.1 < A x} * μ.real {x | p.2 < B x}) ∂(posLeb.prod posLeb) := by
  have hA_int : Integrable A μ := hA_lp.integrable one_le_two
  have hB_int : Integrable B μ := hB_lp.integrable one_le_two
  have hAB_int : Integrable (fun x ↦ A x * B x) μ := hA_lp.integrable_mul hB_lp
  have hcov_sub : cov[A, B; μ] = ∫ x, A x * B x ∂μ - (∫ x, A x ∂μ) * (∫ x, B x ∂μ) :=
    covariance_eq_sub hA_lp hB_lp
  let F : ℝ × ℝ → ℝ := fun p ↦ μ.real {x | p.1 < A x ∧ p.2 < B x}
  let G : ℝ × ℝ → ℝ := fun p ↦ μ.real {x | p.1 < A x} * μ.real {x | p.2 < B x}
  have hF_meas : Measurable (fun p : ℝ × ℝ ↦ μ {x | p.1 < A x ∧ p.2 < B x}) := by
    have hs : MeasurableSet {q : (ℝ × ℝ) × E | q.1.1 < A q.2 ∧ q.1.2 < B q.2} :=
      (measurableSet_lt (measurable_fst.comp measurable_fst) (hA_meas.comp measurable_snd)).inter
        (measurableSet_lt (measurable_snd.comp measurable_fst) (hB_meas.comp measurable_snd))
    exact measurable_measure_prodMk_left hs
  have hF_int : Integrable F (posLeb.prod posLeb) := by
    refine integrable_toReal_of_lintegral_ne_top hF_meas.aemeasurable ?_
    rw [← lintegral_mul_eq_posLeb_meas_lt μ hA_meas hB_meas hAnn]
    exact hAB_int.lintegral_lt_top.ne
  have hF_lint : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (F p) ∂(posLeb.prod posLeb) =
      ∫⁻ x, ENNReal.ofReal (A x * B x) ∂μ := by
    rw [lintegral_mul_eq_posLeb_meas_lt μ hA_meas hB_meas hAnn]
    refine lintegral_congr fun p ↦ ?_
    dsimp only [F, Measure.real]
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hF_eq : ∫ x, A x * B x ∂μ = ∫ p : ℝ × ℝ, F p ∂(posLeb.prod posLeb) := by
    have hAB_pos : 0 ≤ᵐ[μ] fun x ↦ A x * B x := .of_forall fun x ↦ mul_nonneg (hAnn x) (hBnn x)
    have hF_pos : 0 ≤ᵐ[posLeb.prod posLeb] F := .of_forall fun _ ↦ measureReal_nonneg
    rw [integral_eq_lintegral_of_nonneg_ae hAB_pos hAB_int.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hF_pos hF_int.aestronglyMeasurable, hF_lint]
  let gA : ℝ → ℝ := fun t ↦ μ.real {x | t < A x}
  let gB : ℝ → ℝ := fun s ↦ μ.real {x | s < B x}
  have hgA_eq : ∫ x, A x ∂μ = ∫ t, gA t ∂posLeb :=
    hA_int.integral_eq_integral_meas_lt (.of_forall hAnn)
  have hgB_eq : ∫ x, B x ∂μ = ∫ s, gB s ∂posLeb :=
    hB_int.integral_eq_integral_meas_lt (.of_forall hBnn)
  have hgA_int : Integrable gA posLeb := by
    have hanti : Antitone fun t : ℝ ↦ μ {x | t < A x} :=
      fun _ _ h ↦ measure_mono fun _ h' ↦ lt_of_le_of_lt h h'
    refine integrable_toReal_of_lintegral_ne_top hanti.measurable.aemeasurable ?_
    rw [← lintegral_eq_lintegral_meas_lt μ (.of_forall hAnn) hA_meas.aemeasurable]
    exact hA_int.lintegral_lt_top.ne
  have hgB_int : Integrable gB posLeb := by
    have hanti : Antitone fun s : ℝ ↦ μ {x | s < B x} :=
      fun _ _ h ↦ measure_mono fun _ h' ↦ lt_of_le_of_lt h h'
    refine integrable_toReal_of_lintegral_ne_top hanti.measurable.aemeasurable ?_
    rw [← lintegral_eq_lintegral_meas_lt μ (.of_forall hBnn) hB_meas.aemeasurable]
    exact hB_int.lintegral_lt_top.ne
  have hG_int : Integrable G (posLeb.prod posLeb) := hgA_int.mul_prod hgB_int
  have hG_eq : (∫ x, A x ∂μ) * (∫ x, B x ∂μ) = ∫ p : ℝ × ℝ, G p ∂(posLeb.prod posLeb) := by
    rw [hgA_eq, hgB_eq, ← integral_prod_mul gA gB]
  exact ⟨hF_int.sub hG_int, by rw [hcov_sub, hF_eq, hG_eq, ← integral_sub hF_int hG_int]⟩

private lemma integrable_meas_sublevel_diff_of_memLp {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {A B : E → ℝ}
    (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hAnn : ∀ x, 0 ≤ A x) (hBnn : ∀ x, 0 ≤ B x)
    (hA_lp : MemLp A 2 μ) (hB_lp : MemLp B 2 μ) :
    Integrable (fun p : ℝ × ℝ ↦
      μ.real {x | A x ≤ p.1 ∧ B x ≤ p.2} -
        μ.real {x | A x ≤ p.1} * μ.real {x | B x ≤ p.2}) (posLeb.prod posLeb) ∧
    cov[A, B; μ] =
      ∫ p : ℝ × ℝ,
        (μ.real {x | A x ≤ p.1 ∧ B x ≤ p.2} -
          μ.real {x | A x ≤ p.1} * μ.real {x | B x ≤ p.2}) ∂(posLeb.prod posLeb) := by
  obtain ⟨hint, heq⟩ :=
    integrable_meas_lt_diff_of_memLp μ hA_meas hB_meas hAnn hBnn hA_lp hB_lp
  have hcongr : ∀ p : ℝ × ℝ,
      μ.real {x | p.1 < A x ∧ p.2 < B x} -
        μ.real {x | p.1 < A x} * μ.real {x | p.2 < B x} =
      μ.real {x | A x ≤ p.1 ∧ B x ≤ p.2} -
        μ.real {x | A x ≤ p.1} * μ.real {x | B x ≤ p.2} := by
    intro p
    have hS : MeasurableSet {x | A x ≤ p.1} := measurableSet_le hA_meas measurable_const
    have hT : MeasurableSet {x | B x ≤ p.2} := measurableSet_le hB_meas measurable_const
    have hSc : {x | A x ≤ p.1}ᶜ = {x | p.1 < A x} := by ext x; simp [not_le]
    have hTc : {x | B x ≤ p.2}ᶜ = {x | p.2 < B x} := by ext x; simp [not_le]
    have hdiff := measureReal_inter_compl_diff_eq μ hS hT
    rw [hSc, hTc] at hdiff
    simpa [Set.inter_def] using hdiff
  refine ⟨hint.congr (.of_forall hcongr), ?_⟩
  rw [heq]
  exact integral_congr_ae (.of_forall hcongr)

private lemma map_triple_orthogonalProjectionOnto_stdGaussian {n : ℕ}
    (U V : MvPolynomial (Fin n) ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map
        (fun x ↦ ((splitH₁ U V).orthogonalProjectionOnto x,
          ((splitH₂ U V).orthogonalProjectionOnto x, (splitH₃ U).orthogonalProjectionOnto x))) =
      (stdGaussian ↥(splitH₁ U V)).prod
        ((stdGaussian ↥(splitH₂ U V)).prod (stdGaussian ↥(splitH₃ U))) := by
  let K : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin n))
    | 0 => splitH₁ U V
    | 1 => splitH₂ U V
    | 2 => splitH₃ U
  have hK_ortho : Pairwise fun i j : Fin 3 ↦ K i ⟂ K j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [K]
    · exact absurd rfl hij
    · exact splitH₁_orthogonal_splitH₂ U V
    · exact splitH₁_orthogonal_splitH₃ U V
    · exact (splitH₁_orthogonal_splitH₂ U V).symm
    · exact absurd rfl hij
    · exact splitH₂_orthogonal_splitH₃ U V
    · exact (splitH₁_orthogonal_splitH₃ U V).symm
    · exact (splitH₂_orthogonal_splitH₃ U V).symm
    · exact absurd rfl hij
  have hpi := TauCeti.Probability.map_orthogonalProjectionOnto_stdGaussian_pi K hK_ortho
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun i : Fin 3 ↦ ↥(K i)) 0
  have hm₁ : MeasurePreserving e₁ (Measure.pi fun i : Fin 3 ↦ stdGaussian (K i))
      ((stdGaussian (K 0)).prod
        (Measure.pi fun j : Fin 2 ↦ stdGaussian (K (Fin.succAbove 0 j)))) :=
    measurePreserving_piFinSuccAbove _ 0
  let e₂ := MeasurableEquiv.piFinTwo (fun j : Fin 2 ↦ ↥(K (Fin.succAbove 0 j)))
  have hm₂ : MeasurePreserving e₂ (Measure.pi fun j : Fin 2 ↦ stdGaussian (K (Fin.succAbove 0 j)))
      ((stdGaussian (K 1)).prod (stdGaussian (K 2))) :=
    measurePreserving_piFinTwo _
  have hm_prod : MeasurePreserving (MeasurableEquiv.prodCongr (.refl ↥(K 0)) e₂)
      ((stdGaussian (K 0)).prod (Measure.pi fun j : Fin 2 ↦ stdGaussian (K (Fin.succAbove 0 j))))
      ((stdGaussian (K 0)).prod ((stdGaussian (K 1)).prod (stdGaussian (K 2)))) :=
    (MeasurePreserving.id _).prod hm₂
  have hm_tot := hm_prod.comp hm₁
  rw [← hpi] at hm_tot
  have hmap_comp := Measure.map_map (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
    (g := ⇑((MeasurableEquiv.refl ↥(K 0)).prodCongr e₂) ∘ ⇑e₁)
    (f := fun x i ↦ (K i).orthogonalProjectionOnto x)
    ((MeasurableEquiv.measurable _).comp (MeasurableEquiv.measurable _))
    (measurable_pi_iff.mpr fun i ↦ (K i).orthogonalProjectionOnto.continuous.measurable)
  have hres : (stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (fun x ↦ ((K 0).orthogonalProjectionOnto x,
        ((K 1).orthogonalProjectionOnto x, (K 2).orthogonalProjectionOnto x))) =
      (stdGaussian ↥(K 0)).prod ((stdGaussian ↥(K 1)).prod (stdGaussian ↥(K 2))) :=
    hmap_comp.symm.trans hm_tot.map_eq
  exact hres

private lemma stdGaussian_measure_prod_triple_eval {n : ℕ} (U V : MvPolynomial (Fin n) ℝ)
    (hU_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean U)) (hU0 : evalEuclidean U 0 = 0)
    (hV_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean V)) (hV0 : evalEuclidean V 0 = 0)
    (k₁ k₂ : ℝ) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
    let γ₁ := stdGaussian ↥(splitH₁ U V)
    let γ₂ := stdGaussian ↥(splitH₂ U V)
    let γ₃ := stdGaussian ↥(splitH₃ U)
    let q₁ : ↥(splitH₁ U V) → ℝ≥0∞ := fun y₁ ↦
      γ₂ {y₂ | evalEuclidean U ((y₁ : EuclideanSpace ℝ (Fin n)) + y₂) ≤ k₁}
    let q₂ : ↥(splitH₁ U V) → ℝ≥0∞ := fun y₁ ↦
      γ₃ {y₃ | evalEuclidean V ((y₁ : EuclideanSpace ℝ (Fin n)) + y₃) ≤ k₂}
    γ {x | evalEuclidean U x ≤ k₁ ∧ evalEuclidean V x ≤ k₂} = ∫⁻ y₁, q₁ y₁ * q₂ y₁ ∂γ₁ ∧
      γ {x | evalEuclidean U x ≤ k₁} = ∫⁻ y₁, q₁ y₁ ∂γ₁ ∧
      γ {x | evalEuclidean V x ≤ k₂} = ∫⁻ y₁, q₂ y₁ ∂γ₁ := by
  intro γ γ₁ γ₂ γ₃ q₁ q₂
  let proj : EuclideanSpace ℝ (Fin n) →
      ↥(splitH₁ U V) × (↥(splitH₂ U V) × ↥(splitH₃ U)) :=
    fun x ↦ ((splitH₁ U V).orthogonalProjectionOnto x,
      ((splitH₂ U V).orthogonalProjectionOnto x, (splitH₃ U).orthogonalProjectionOnto x))
  have hproj_meas : Measurable proj := by fun_prop
  have hmap := map_triple_orthogonalProjectionOnto_stdGaussian U V
  let S₁ : Set (↥(splitH₁ U V) × ↥(splitH₂ U V)) :=
    {p | evalEuclidean U ((p.1 : EuclideanSpace ℝ (Fin n)) + p.2) ≤ k₁}
  let S₂ : Set (↥(splitH₁ U V) × ↥(splitH₃ U)) :=
    {p | evalEuclidean V ((p.1 : EuclideanSpace ℝ (Fin n)) + p.2) ≤ k₂}
  have hS₁ : MeasurableSet S₁ :=
    (isClosed_le ((continuous_evalEuclidean U).comp
      ((continuous_subtype_val.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd))) continuous_const).measurableSet
  have hS₂ : MeasurableSet S₂ :=
    (isClosed_le ((continuous_evalEuclidean V).comp
      ((continuous_subtype_val.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd))) continuous_const).measurableSet
  let S₁₂ : Set (↥(splitH₁ U V) × (↥(splitH₂ U V) × ↥(splitH₃ U))) :=
    {t | (t.1, t.2.1) ∈ S₁ ∧ (t.1, t.2.2) ∈ S₂}
  let T₁ : Set (↥(splitH₁ U V) × (↥(splitH₂ U V) × ↥(splitH₃ U))) :=
    {t | (t.1, t.2.1) ∈ S₁}
  let T₂ : Set (↥(splitH₁ U V) × (↥(splitH₂ U V) × ↥(splitH₃ U))) :=
    {t | (t.1, t.2.2) ∈ S₂}
  have hT₁ : MeasurableSet T₁ := hS₁.preimage (by fun_prop)
  have hT₂ : MeasurableSet T₂ := hS₂.preimage (by fun_prop)
  have hS₁₂ : MeasurableSet S₁₂ := hT₁.inter hT₂
  have hpre₁₂ : proj ⁻¹' S₁₂ = {x | evalEuclidean U x ≤ k₁ ∧ evalEuclidean V x ≤ k₂} := by
    ext x
    simp only [mem_preimage, S₁₂, S₁, S₂, mem_ofPred_eq, proj, ← Submodule.starProjection_apply]
    rw [← evalEuclidean_eq_splitH₁_add_splitH₂ hU_qc hU0 x,
      ← evalEuclidean_eq_splitH₁_add_splitH₃ hV_qc hV0 x]
  have hpre₁ : proj ⁻¹' T₁ = {x | evalEuclidean U x ≤ k₁} := by
    ext x
    simp only [mem_preimage, T₁, S₁, mem_ofPred_eq, proj, ← Submodule.starProjection_apply]
    rw [← evalEuclidean_eq_splitH₁_add_splitH₂ hU_qc hU0 x]
  have hpre₂ : proj ⁻¹' T₂ = {x | evalEuclidean V x ≤ k₂} := by
    ext x
    simp only [mem_preimage, T₂, S₂, mem_ofPred_eq, proj, ← Submodule.starProjection_apply]
    rw [← evalEuclidean_eq_splitH₁_add_splitH₃ hV_qc hV0 x]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hpre₁₂, ← Measure.map_apply hproj_meas hS₁₂, hmap, Measure.prod_apply hS₁₂]
    refine lintegral_congr fun y₁ ↦ ?_
    have hsec : Prod.mk y₁ ⁻¹' S₁₂ = (Prod.mk y₁ ⁻¹' S₁) ×ˢ (Prod.mk y₁ ⁻¹' S₂) := by
      ext ⟨y₂, y₃⟩
      rfl
    rw [hsec, Measure.prod_prod]
    rfl
  · rw [← hpre₁, ← Measure.map_apply hproj_meas hT₁, hmap, Measure.prod_apply hT₁]
    refine lintegral_congr fun y₁ ↦ ?_
    have hsec : Prod.mk y₁ ⁻¹' T₁ = (Prod.mk y₁ ⁻¹' S₁) ×ˢ Set.univ := by
      ext ⟨y₂, y₃⟩
      simp [T₁]
    rw [hsec, Measure.prod_prod, measure_univ, mul_one]
    rfl
  · rw [← hpre₂, ← Measure.map_apply hproj_meas hT₂, hmap, Measure.prod_apply hT₂]
    refine lintegral_congr fun y₁ ↦ ?_
    have hsec : Prod.mk y₁ ⁻¹' T₂ = Set.univ ×ˢ (Prod.mk y₁ ⁻¹' S₂) := by
      ext ⟨y₂, y₃⟩
      simp [T₂]
    rw [hsec, Measure.prod_prod, measure_univ, one_mul]
    rfl

private lemma lintegral_mul_sub_mul_lintegral_eq {E : Type*} [MeasurableSpace E]
    (γ : Measure E) [IsProbabilityMeasure γ]
    {q₁ q₂ : E → ℝ≥0∞} (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (hq₁_le : ∀ x, q₁ x ≤ 1) (hq₂_le : ∀ x, q₂ x ≤ 1) :
    (∫⁻ x, q₁ x * q₂ x ∂γ).toReal - (∫⁻ x, q₁ x ∂γ).toReal * (∫⁻ x, q₂ x ∂γ).toReal =
      ∫ p : ℝ × ℝ,
        (γ.real ({x | ENNReal.ofReal p.1 < q₁ x} ∩ {x | ENNReal.ofReal p.2 < q₂ x}) -
          γ.real {x | ENNReal.ofReal p.1 < q₁ x} *
            γ.real {x | ENNReal.ofReal p.2 < q₂ x}) ∂(posLeb.prod posLeb) := by
  let A : E → ℝ := fun x ↦ (q₁ x).toReal
  let B : E → ℝ := fun x ↦ (q₂ x).toReal
  have hA_meas : Measurable A := hq₁.ennreal_toReal
  have hB_meas : Measurable B := hq₂.ennreal_toReal
  have hAnn : ∀ x, 0 ≤ A x := fun _ ↦ ENNReal.toReal_nonneg
  have hBnn : ∀ x, 0 ≤ B x := fun _ ↦ ENNReal.toReal_nonneg
  have hA_le : ∀ x, A x ≤ 1 := fun x ↦
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hq₁_le x)
  have hB_le : ∀ x, B x ≤ 1 := fun x ↦
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hq₂_le x)
  have hA_lp : MemLp A 2 γ := MemLp.of_bound hA_meas.aestronglyMeasurable 1
    (.of_forall fun x ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (hAnn x)] using hA_le x)
  have hB_lp : MemLp B 2 γ := MemLp.of_bound hB_meas.aestronglyMeasurable 1
    (.of_forall fun x ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (hBnn x)] using hB_le x)
  have hAB_int : Integrable (fun x ↦ A x * B x) γ := hA_lp.integrable_mul hB_lp
  have hA_int : Integrable A γ := hA_lp.integrable one_le_two
  have hB_int : Integrable B γ := hB_lp.integrable one_le_two
  have hq₁_eq : ∀ x, ENNReal.ofReal (A x) = q₁ x := fun x ↦
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hq₁_le x))
  have hq₂_eq : ∀ x, ENNReal.ofReal (B x) = q₂ x := fun x ↦
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hq₂_le x))
  have hprod_eq : (∫⁻ x, q₁ x * q₂ x ∂γ).toReal = ∫ x, A x * B x ∂γ := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ mul_nonneg (hAnn x) (hBnn x))
      hAB_int.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_mul (hAnn x), hq₁_eq x, hq₂_eq x]
  have h1_eq : (∫⁻ x, q₁ x ∂γ).toReal = ∫ x, A x ∂γ := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hAnn) hA_int.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun x ↦ (hq₁_eq x).symm
  have h2_eq : (∫⁻ x, q₂ x ∂γ).toReal = ∫ x, B x ∂γ := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hBnn) hB_int.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun x ↦ (hq₂_eq x).symm
  obtain ⟨_, hcov⟩ :=
    integrable_meas_lt_diff_of_memLp γ hA_meas hB_meas hAnn hBnn hA_lp hB_lp
  have hcov_sub : cov[A, B; γ] = ∫ x, A x * B x ∂γ - (∫ x, A x ∂γ) * (∫ x, B x ∂γ) :=
    covariance_eq_sub hA_lp hB_lp
  rw [hprod_eq, h1_eq, h2_eq, ← hcov_sub, hcov]
  have hpos1 : ∀ᵐ p : ℝ × ℝ ∂(posLeb.prod posLeb), (0 : ℝ) < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hpos2 : ∀ᵐ p : ℝ × ℝ ∂(posLeb.prod posLeb), (0 : ℝ) < p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  refine integral_congr_ae ?_
  filter_upwards [hpos1, hpos2] with ⟨t, s⟩ ht hs
  have hset1 : {x | t < A x} = {x | ENNReal.ofReal t < q₁ x} := by
    ext x
    simp only [mem_ofPred_eq, ← hq₁_eq x]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).symm
  have hset2 : {x | s < B x} = {x | ENNReal.ofReal s < q₂ x} := by
    ext x
    simp only [mem_ofPred_eq, ← hq₂_eq x]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le).symm
  have hinter : {x | t < A x ∧ s < B x} = {x | t < A x} ∩ {x | s < B x} := rfl
  dsimp only
  rw [hinter, hset1, hset2]

private lemma sliceMeasure_logConcave_even {n : ℕ}
    (K₁ K₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {U_fn : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU_qc : QuasiconvexOn ℝ Set.univ U_fn) (hU_even : Function.Even U_fn)
    (hU_cont : Continuous U_fn) (k : ℝ) :
    let q : ↥K₁ → ℝ≥0∞ := fun y₁ ↦ stdGaussian ↥K₂ {y₂ | U_fn ((y₁ : _) + y₂) ≤ k}
    Measurable q ∧ Function.Even q ∧ LogConcave q := by
  intro q
  let S : Set (↥K₁ × ↥K₂) := {p | U_fn ((p.1 : EuclideanSpace ℝ (Fin n)) + p.2) ≤ k}
  have hS_meas : MeasurableSet S :=
    (isClosed_le (hU_cont.comp ((continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd))) continuous_const).measurableSet
  have hS_conv : Convex ℝ S := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [S, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Submodule.coe_add, Submodule.coe_smul] at hp₁ hp₂ ⊢
    have hpt : a • (p₁.1 : EuclideanSpace ℝ (Fin n)) + b • (p₂.1 : _) +
        (a • (p₁.2 : _) + b • (p₂.2 : _)) =
        a • ((p₁.1 : _) + (p₁.2 : _)) + b • ((p₂.1 : _) + (p₂.2 : _)) := by
      abel_nf
      simp only [smul_add]
      abel
    rw [hpt]
    exact (hU_qc k ⟨Set.mem_univ _, hp₁⟩ ⟨Set.mem_univ _, hp₂⟩ ha hb hab).2
  have hq_meas : Measurable q := measurable_measure_prodMk_left hS_meas
  have hq_even : Function.Even q := by
    intro y₁
    have hneg : (stdGaussian ↥K₂).map (fun x : ↥K₂ ↦ -x) = stdGaussian ↥K₂ :=
      IsGaussian.map_neg_eq_self (stdGaussian ↥K₂) integral_id_stdGaussian
    have hpre : {y₂ : ↥K₂ | U_fn (((-y₁ : ↥K₁) : EuclideanSpace ℝ (Fin n)) + y₂) ≤ k} =
        (fun x : ↥K₂ ↦ -x) ⁻¹' {y₂ : ↥K₂ | U_fn ((y₁ : _) + y₂) ≤ k} := by
      ext y₂
      simp only [mem_preimage, mem_ofPred_eq, Submodule.coe_neg]
      have heq : (-(y₁ : EuclideanSpace ℝ (Fin n)) + y₂) =
          -((y₁ : _) + (-y₂ : EuclideanSpace ℝ (Fin n))) := by
        abel
      rw [heq, hU_even]
    have hm : MeasurableSet {y₂ : ↥K₂ | U_fn ((y₁ : _) + y₂) ≤ k} :=
      (isClosed_le (hU_cont.comp (continuous_const.add continuous_subtype_val))
        continuous_const).measurableSet
    dsimp only [q]
    rw [hpre, ← Measure.map_apply continuous_neg.measurable hm, hneg]
  have hq_lc : LogConcave q :=
    hS_conv.logConcave_measure_preimage_prodMk
      (fun _ h0 h1 ↦ hasPrekopaLeindler_stdGaussian ↥K₂ h0 h1) hS_meas
  exact ⟨hq_meas, hq_even, hq_lc⟩

private lemma royen_diff_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A B : Set E} (hA_conv : Convex ℝ A) (hA_sym : ∀ x ∈ A, -x ∈ A)
    (hB_conv : Convex ℝ B) (hB_sym : ∀ x ∈ B, -x ∈ B) :
    0 ≤ (stdGaussian E).real (A ∩ B) - (stdGaussian E).real A * (stdGaussian E).real B := by
  have hroyen := stdGaussian_mul_le_inter_of_convex_symmetric (E := E) hA_conv hA_sym hB_conv hB_sym
  have hreal : (stdGaussian E).real A * (stdGaussian E).real B ≤ (stdGaussian E).real (A ∩ B) := by
    have hm := ENNReal.toReal_mono (measure_ne_top (stdGaussian E) (A ∩ B)) hroyen
    simpa only [Measure.real, ENNReal.toReal_mul] using hm
  exact sub_nonneg.mpr hreal

private lemma exists_ball_evalEuclidean_lt_one_and_pos_meas {n : ℕ}
    (H₁ H₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {U : MvPolynomial (Fin n) ℝ} (hU0 : evalEuclidean U 0 = 0) :
    ∃ r₁ r₂ c₀ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧ 0 < c₀ ∧
      (∀ y₁ ∈ Metric.ball (0 : ↥H₁) r₁, ∀ y₂ ∈ Metric.ball (0 : ↥H₂) r₂,
        evalEuclidean U ((y₁ : EuclideanSpace ℝ (Fin n)) + y₂) < 1) ∧
      ENNReal.ofReal c₀ ≤ stdGaussian ↥H₂ (Metric.ball (0 : ↥H₂) r₂) := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ₂ := stdGaussian ↥H₂
  have hcontU0 : ContinuousAt (fun p : ↥H₁ × ↥H₂ ↦ evalEuclidean U ((p.1 : E) + p.2)) (0, 0) :=
    ((continuous_evalEuclidean U).comp
      ((continuous_subtype_val.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd))).continuousAt
  obtain ⟨rU, hrU_pos, hrU_ball⟩ := Metric.continuousAt_iff.mp hcontU0 1 one_pos
  have hball_U : ∀ y₁ ∈ Metric.ball (0 : ↥H₁) rU, ∀ y₂ ∈ Metric.ball (0 : ↥H₂) rU,
      evalEuclidean U ((y₁ : E) + y₂) < 1 := by
    intro y₁ hy₁ y₂ hy₂
    have hdist : dist (y₁, y₂) (0, 0) < rU := by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt (by simpa [dist_zero_right] using hy₁) (by simpa [dist_zero_right] using hy₂)
    have hlt' := (abs_lt.mp (Real.dist_eq _ _ ▸ hrU_ball hdist)).2
    have h0 : evalEuclidean U (((0 : ↥H₁) : E) + (0 : ↥H₂)) = 0 := by
      rw [ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, add_zero, hU0]
    dsimp only at hlt'
    rw [h0, sub_zero] at hlt'
    exact hlt'
  have hγ₂_ball_pos : 0 < γ₂ (Metric.ball (0 : ↥H₂) rU) :=
    stdGaussian_pos_of_isOpen_nonempty Metric.isOpen_ball ⟨0, Metric.mem_ball_self hrU_pos⟩
  let c₀ : ℝ := min (1 / 2) ((γ₂ (Metric.ball (0 : ↥H₂) rU)).toReal)
  have hc₀_pos : 0 < c₀ :=
    lt_min (by norm_num) (ENNReal.toReal_pos hγ₂_ball_pos.ne' (measure_ne_top _ _))
  have hc₀_le_meas : ENNReal.ofReal c₀ ≤ γ₂ (Metric.ball (0 : ↥H₂) rU) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top γ₂ _)]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  exact ⟨rU, rU, c₀, hrU_pos, hrU_pos, hc₀_pos, hball_U, hc₀_le_meas⟩

private lemma exists_ball_evalEuclidean_le_of_closedBall {n : ℕ}
    (H₁ H₃ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (V : MvPolynomial (Fin n) ℝ) (R : ℝ) :
    ∃ R₃ K₂ : ℝ, 0 < R₃ ∧ 1 ≤ K₂ ∧
      (1 / 2 : ℝ≥0∞) ≤ stdGaussian ↥H₃ (Metric.closedBall (0 : ↥H₃) R₃) ∧
      ∀ y₁ ∈ Metric.closedBall (0 : ↥H₁) R, ∀ y₃ ∈ Metric.closedBall (0 : ↥H₃) R₃,
        evalEuclidean V ((y₁ : EuclideanSpace ℝ (Fin n)) + y₃) ≤ K₂ := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨R₃, hR₃_pos, hR₃_half⟩ := stdGaussian_closedBall_ge_half (E := ↥H₃)
  have hcomp_prod : IsCompact (Metric.closedBall (0 : ↥H₁) R ×ˢ Metric.closedBall (0 : ↥H₃) R₃) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcontV : Continuous (fun p : ↥H₁ × ↥H₃ ↦ evalEuclidean V ((p.1 : E) + p.2)) :=
    (continuous_evalEuclidean V).comp
      ((continuous_subtype_val.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd))
  obtain ⟨K₀, hK₀⟩ := hcomp_prod.bddAbove_image hcontV.continuousOn
  refine ⟨R₃, max K₀ 1, hR₃_pos, le_max_right K₀ 1, hR₃_half, fun y₁ hy₁ y₃ hy₃ ↦ ?_⟩
  exact (hK₀ ⟨(y₁, y₃), ⟨hy₁, hy₃⟩, rfl⟩).trans (le_max_left K₀ 1)

private lemma exists_ray_measure_lt_sixteenth {n : ℕ}
    (H₁ H₃ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {V : MvPolynomial (Fin n) ℝ}
    (hV_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean V)) (hV0 : evalEuclidean V 0 = 0)
    (hV_nonneg : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ evalEuclidean V x)
    {u₀ : ↥H₁} (hu₀_notMem : (u₀ : EuclideanSpace ℝ (Fin n)) ∉ constancySubspace V) (M : ℝ) :
    ∃ y₀ : ↥H₁,
      stdGaussian ↥H₃ {y₃ : ↥H₃ | evalEuclidean V ((y₀ : EuclideanSpace ℝ (Fin n)) + y₃) ≤ M} <
        (1 / 16 : ℝ≥0∞) := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ₃ := stdGaussian ↥H₃
  have htend_ray : ∀ y₃ : ↥H₃,
      Tendsto (fun m : ℕ ↦ evalEuclidean V ((((m : ℝ) • u₀ : ↥H₁) : E) + y₃)) atTop atTop := by
    intro y₃
    have hnonconst : ∃ t₁ t₂ : ℝ,
        (MvPolynomial.restrictLine V (y₃ : E) (u₀ : E)).eval t₁ ≠
          (MvPolynomial.restrictLine V (y₃ : E) (u₀ : E)).eval t₂ := by
      by_contra hconst
      push Not at hconst
      have hconst0 : ∀ t : ℝ, evalEuclidean V ((0 : E) + t • (u₀ : E)) = evalEuclidean V 0 := by
        intro t
        have h1 : ∀ s : ℝ, evalEuclidean V ((y₃ : E) + s • (u₀ : E)) = evalEuclidean V (y₃ : E) :=
          fun s ↦ by
            have := hconst s 0
            rw [eval_restrictLine, eval_restrictLine, zero_smul, add_zero] at this
            exact this
        exact evalEuclidean_add_smul_const_of_quasiconvex hV_qc h1 0 t
      have hu₀_mem : (u₀ : E) ∈ constancySubspace V := by
        rw [mem_constancySubspace_iff hV_qc hV0]
        intro t
        rw [← zero_add (t • (u₀ : E)), hconst0 t, hV0]
      exact hu₀_notMem hu₀_mem
    have htop := Polynomial.tendsto_atTop_of_nonneg (fun t ↦ by
      rw [eval_restrictLine]
      exact hV_nonneg _) hnonconst
    refine (htop.comp tendsto_natCast_atTop_atTop).congr fun m ↦ ?_
    simp only [Function.comp_apply, eval_restrictLine, Submodule.coe_smul]
    rw [add_comm]
  have hlim_zero : Tendsto (fun m : ℕ ↦
      γ₃.real {y₃ : ↥H₃ | evalEuclidean V ((((m : ℝ) • u₀ : ↥H₁) : E) + y₃) ≤ M}) atTop (𝓝 0) := by
    let F_ind : ℕ → ↥H₃ → ℝ := fun m y₃ ↦
      {y : ↥H₃ | evalEuclidean V ((((m : ℝ) • u₀ : ↥H₁) : E) + y) ≤ M}.indicator (fun _ ↦ 1) y₃
    have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (F_ind m) γ₃ := fun m ↦
      (Measurable.indicator measurable_const (isClosed_le ((continuous_evalEuclidean V).comp
        (continuous_const.add continuous_subtype_val)) continuous_const).measurableSet)
        |>.aestronglyMeasurable
    have hF_bound : ∀ m : ℕ, ∀ᵐ y₃ ∂γ₃, ‖F_ind m y₃‖ ≤ (1 : ℝ) := fun m ↦ .of_forall fun y₃ ↦ by
      dsimp only [F_ind]
      rw [Set.indicator_apply]
      split_ifs <;> norm_num
    have hF_lim : ∀ᵐ y₃ ∂γ₃, Tendsto (fun m ↦ F_ind m y₃) atTop (𝓝 0) := .of_forall fun y₃ ↦ by
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((htend_ray y₃).eventually_gt_atTop M)
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun m hm ↦ ?_
      dsimp only [F_ind]
      rw [Set.indicator_of_notMem (not_le.mpr (hN₀ m hm))]
    have hDCT := tendsto_integral_of_dominated_convergence (fun _ : ↥H₃ ↦ (1 : ℝ))
      hF_meas (integrable_const 1) hF_bound hF_lim
    rw [integral_zero] at hDCT
    refine hDCT.congr fun m ↦ ?_
    have hm_set : MeasurableSet
        {y : ↥H₃ | evalEuclidean V ((((m : ℝ) • u₀ : ↥H₁) : E) + y) ≤ M} :=
      (isClosed_le ((continuous_evalEuclidean V).comp
        (continuous_const.add continuous_subtype_val)) continuous_const).measurableSet
    dsimp only [F_ind]
    rw [integral_indicator hm_set, setIntegral_const, smul_eq_mul, mul_one]
  obtain ⟨N_ray, hN_ray⟩ :=
    (hlim_zero.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 16))).exists
  refine ⟨(N_ray : ℝ) • u₀, ?_⟩
  have hne : γ₃ {y₃ : ↥H₃ | evalEuclidean V ((((N_ray : ℝ) • u₀ : ↥H₁) : E) + y₃) ≤ M} ≠ ⊤ :=
    measure_ne_top _ _
  have h16 : (1 / 16 : ℝ≥0∞) = ENNReal.ofReal (1 / 16 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [← ENNReal.ofReal_toReal hne, h16]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hN_ray

private lemma exists_ball_slice_lt_quarter {n : ℕ}
    (H₁ H₃ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {V : MvPolynomial (Fin n) ℝ}
    (hV_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean V)) (hV0 : evalEuclidean V 0 = 0)
    (hV_nonneg : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ evalEuclidean V x)
    {u₀ : ↥H₁} (hu₀_notMem : (u₀ : EuclideanSpace ℝ (Fin n)) ∉ constancySubspace V) (M : ℝ) :
    ∃ (y₀ : ↥H₁) (δ : ℝ), 0 < δ ∧ ∀ y₁ ∈ Metric.ball y₀ δ, ∀ k₂ ≤ M,
      stdGaussian ↥H₃ {y₃ : ↥H₃ | evalEuclidean V ((y₁ : EuclideanSpace ℝ (Fin n)) + y₃) ≤ k₂} <
        (1 / 4 : ℝ≥0∞) := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ₃ := stdGaussian ↥H₃
  obtain ⟨y₀, hy₀_lt⟩ := exists_ray_measure_lt_sixteenth H₁ H₃ hV_qc hV0 hV_nonneg hu₀_notMem M
  let S_eps : ℕ → Set ↥H₃ := fun j ↦
    {y₃ : ↥H₃ | evalEuclidean V ((y₀ : E) + y₃) ≤ M + 1 / ((j : ℝ) + 1)}
  have hS_eps_anti : Antitone S_eps := by
    intro i j hij y₃ hy₃
    simp only [S_eps, mem_ofPred_eq] at hy₃ ⊢
    have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    linarith
  have hS_eps_inter : ⋂ j : ℕ, S_eps j = {y₃ : ↥H₃ | evalEuclidean V ((y₀ : E) + y₃) ≤ M} := by
    ext y₃
    simp only [mem_iInter, S_eps, mem_ofPred_eq]
    refine ⟨fun hj ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_,
      fun h j ↦ by linarith [show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity]⟩
    obtain ⟨j, _⟩ := exists_nat_one_div_lt hε
    linarith [hj j]
  have hS_eps_meas : ∀ j : ℕ, NullMeasurableSet (S_eps j) γ₃ := fun j ↦
    (isClosed_le ((continuous_evalEuclidean V).comp
      (continuous_const.add continuous_subtype_val))
      continuous_const).measurableSet.nullMeasurableSet
  have htend_eps : Tendsto (fun j : ℕ ↦ γ₃ (S_eps j)) atTop
      (𝓝 (γ₃ {y₃ : ↥H₃ | evalEuclidean V ((y₀ : E) + y₃) ≤ M})) := by
    rw [← hS_eps_inter]
    exact tendsto_measure_iInter_atTop hS_eps_meas hS_eps_anti ⟨0, measure_ne_top _ _⟩
  have h16_lt_8 : (1 / 16 : ℝ≥0∞) < 1 / 8 := by
    have h16 : (1 / 16 : ℝ≥0∞) = ENNReal.ofReal (1 / 16 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    have h8 : (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    rw [h16, h8]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  obtain ⟨j_eps, hj_eps⟩ :=
    (htend_eps.eventually (eventually_lt_nhds (lt_trans hy₀_lt h16_lt_8))).exists
  let ε : ℝ := 1 / ((j_eps : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨R₄, _, hR₄_lt⟩ := stdGaussian_closedBall_compl_lt_eighth (E := ↥H₃)
  let compBox : Set (↥H₁ × ↥H₃) := Metric.closedBall y₀ 1 ×ˢ Metric.closedBall (0 : ↥H₃) R₄
  have hcontV : Continuous (fun p : ↥H₁ × ↥H₃ ↦ evalEuclidean V ((p.1 : E) + p.2)) :=
    (continuous_evalEuclidean V).comp
      ((continuous_subtype_val.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd))
  have huc : UniformContinuousOn (fun p : ↥H₁ × ↥H₃ ↦ evalEuclidean V ((p.1 : E) + p.2))
      compBox :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous
      hcontV.continuousOn
  obtain ⟨δ₀, hδ₀_pos, hδ₀_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε_pos
  refine ⟨y₀, min δ₀ 1, lt_min hδ₀_pos one_pos, fun y₁ hy₁ k₂ hk₂ ↦ ?_⟩
  have hsub : {y₃ : ↥H₃ | evalEuclidean V ((y₁ : E) + y₃) ≤ k₂} ⊆
      S_eps j_eps ∪ (Metric.closedBall (0 : ↥H₃) R₄)ᶜ := by
    intro y₃ hy₃
    by_cases hy₃R : y₃ ∈ Metric.closedBall (0 : ↥H₃) R₄
    · refine Or.inl ?_
      have hp₁ : (y₁, y₃) ∈ compBox :=
        ⟨(lt_of_lt_of_le (Metric.mem_ball.mp hy₁) (min_le_right _ _)).le, hy₃R⟩
      have hp₀ : (y₀, y₃) ∈ compBox := ⟨Metric.mem_closedBall_self zero_le_one, hy₃R⟩
      have hdist : dist (y₁, y₃) (y₀, y₃) < δ₀ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact lt_of_lt_of_le (Metric.mem_ball.mp hy₁) (min_le_left _ _)
      have hle := (abs_lt.mp (Real.dist_eq _ _ ▸ hδ₀_uc (y₁, y₃) hp₁ (y₀, y₃) hp₀ hdist)).1
      dsimp only at hle
      simp only [S_eps, mem_ofPred_eq]
      have hy₃_le : evalEuclidean V ((y₁ : E) + y₃) ≤ M := hy₃.trans hk₂
      dsimp only [ε] at hle
      linarith
    · exact Or.inr hy₃R
  have h84 : (1 / 8 : ℝ≥0∞) + 1 / 8 = 1 / 4 := by
    have h8 : (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    have h4 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    rw [h8, h4, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  calc
    γ₃ {y₃ : ↥H₃ | evalEuclidean V ((y₁ : E) + y₃) ≤ k₂}
        ≤ γ₃ (S_eps j_eps ∪ (Metric.closedBall (0 : ↥H₃) R₄)ᶜ) := measure_mono hsub
    _ ≤ γ₃ (S_eps j_eps) + γ₃ (Metric.closedBall (0 : ↥H₃) R₄)ᶜ := measure_union_le _ _
    _ < 1 / 8 + 1 / 8 := ENNReal.add_lt_add hj_eps hR₄_lt
    _ = 1 / 4 := h84

private lemma slice_integrable_of_le_one {n : ℕ}
    (H₁ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {q₁ q₂ : ↥H₁ → ℝ≥0∞}
    (hq₁_meas : Measurable q₁) (hq₂_meas : Measurable q₂)
    (hq₁_le : ∀ y₁, q₁ y₁ ≤ 1) (hq₂_le : ∀ y₁, q₂ y₁ ≤ 1) :
    let γ₁ := stdGaussian ↥H₁
    Integrable (fun t : ℝ × ℝ ↦
      γ₁.real ({y₁ | ENNReal.ofReal t.1 < q₁ y₁} ∩ {y₁ | ENNReal.ofReal t.2 < q₂ y₁}) -
        γ₁.real {y₁ | ENNReal.ofReal t.1 < q₁ y₁} *
          γ₁.real {y₁ | ENNReal.ofReal t.2 < q₂ y₁}) (posLeb.prod posLeb) := by
  let γ₁ := stdGaussian ↥H₁
  let A1 : ↥H₁ → ℝ := fun x ↦ (q₁ x).toReal
  let B1 : ↥H₁ → ℝ := fun x ↦ (q₂ x).toReal
  have hA1_meas : Measurable A1 := hq₁_meas.ennreal_toReal
  have hB1_meas : Measurable B1 := hq₂_meas.ennreal_toReal
  have hA1_lp : MemLp A1 2 γ₁ := MemLp.of_bound hA1_meas.aestronglyMeasurable 1
    (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hq₁_le x))
  have hB1_lp : MemLp B1 2 γ₁ := MemLp.of_bound hB1_meas.aestronglyMeasurable 1
    (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hq₂_le x))
  obtain ⟨hg_i, _⟩ := integrable_meas_lt_diff_of_memLp γ₁ hA1_meas hB1_meas
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) hA1_lp hB1_lp
  have hq1 : ∀ x, ENNReal.ofReal (A1 x) = q₁ x := fun x ↦
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hq₁_le x))
  have hq2 : ∀ x, ENNReal.ofReal (B1 x) = q₂ x := fun x ↦
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hq₂_le x))
  have hpos1 : ∀ᵐ p : ℝ × ℝ ∂(posLeb.prod posLeb), (0 : ℝ) < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hpos2 : ∀ᵐ p : ℝ × ℝ ∂(posLeb.prod posLeb), (0 : ℝ) < p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  refine hg_i.congr ?_
  filter_upwards [hpos1, hpos2] with ⟨t, s⟩ ht hs
  have h1 : {x | t < A1 x} = {x | ENNReal.ofReal t < q₁ x} := by
    ext x
    simp only [mem_ofPred_eq, ← hq1 x]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).symm
  have h2 : {x | s < B1 x} = {x | ENNReal.ofReal s < q₂ x} := by
    ext x
    simp only [mem_ofPred_eq, ← hq2 x]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le).symm
  have hinter : {x | t < A1 x ∧ s < B1 x} = {x | t < A1 x} ∩ {x | s < B1 x} := rfl
  dsimp only
  rw [hinter, h1, h2]

private lemma slice_rect_diff_ge {n : ℕ} {U V : MvPolynomial (Fin n) ℝ}
    (hU_even : Function.Even (evalEuclidean U)) (hV_even : Function.Even (evalEuclidean V))
    (hU_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean U))
    (hV_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean V))
    (hU0 : evalEuclidean U 0 = 0) (hV0 : evalEuclidean V 0 = 0)
    {R r₁ r₂ c₀ R₃ K₂ δ : ℝ} {y₀ : ↥(splitH₁ U V)}
    (hc₀_pos : 0 < c₀) (hR_gt : ∀ w ∈ (constancySubspace U)ᗮ, R < ‖w‖ → 2 < evalEuclidean U w)
    (hball_U : ∀ y₁ ∈ Metric.ball (0 : ↥(splitH₁ U V)) r₁,
      ∀ y₂ ∈ Metric.ball (0 : ↥(splitH₂ U V)) r₂,
        evalEuclidean U ((y₁ : EuclideanSpace ℝ (Fin n)) + y₂) < 1)
    (hc₀_le_meas : ENNReal.ofReal c₀ ≤ stdGaussian ↥(splitH₂ U V) (Metric.ball 0 r₂))
    (hR₃_half : (1 / 2 : ℝ≥0∞) ≤ stdGaussian ↥(splitH₃ U) (Metric.closedBall 0 R₃))
    (hV_on_ball : ∀ y₁ ∈ Metric.closedBall (0 : ↥(splitH₁ U V)) R,
      ∀ y₃ ∈ Metric.closedBall (0 : ↥(splitH₃ U)) R₃,
        evalEuclidean V ((y₁ : EuclideanSpace ℝ (Fin n)) + y₃) ≤ K₂)
    (hq₂_small : ∀ y₁ ∈ Metric.ball y₀ δ, ∀ k₂ ≤ K₂ + 1,
      stdGaussian ↥(splitH₃ U)
        {y₃ : ↥(splitH₃ U) | evalEuclidean V ((y₁ : EuclideanSpace ℝ (Fin n)) + y₃) ≤ k₂} <
        (1 / 4 : ℝ≥0∞))
    {k₁ k₂ : ℝ} (hk₁ : k₁ ∈ Set.Icc 1 2) (hk₂ : k₂ ∈ Set.Icc K₂ (K₂ + 1)) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
    let γ₁ := stdGaussian ↥(splitH₁ U V)
    γ₁.real (Metric.ball 0 r₁) * γ₁.real (Metric.ball y₀ δ) * (c₀ * (1 / 4 : ℝ)) ≤
      γ.real {x | evalEuclidean U x ≤ k₁ ∧ evalEuclidean V x ≤ k₂} -
        γ.real {x | evalEuclidean U x ≤ k₁} * γ.real {x | evalEuclidean V x ≤ k₂} := by
  let E := EuclideanSpace ℝ (Fin n)
  let H₁ := splitH₁ U V
  let H₂ := splitH₂ U V
  let H₃ := splitH₃ U
  let γ₁ := stdGaussian ↥H₁
  let γ₂ := stdGaussian ↥H₂
  let γ₃ := stdGaussian ↥H₃
  let q₁ : ↥H₁ → ℝ≥0∞ := fun y₁ ↦ γ₂ {y₂ | evalEuclidean U ((y₁ : E) + y₂) ≤ k₁}
  let q₂ : ↥H₁ → ℝ≥0∞ := fun y₁ ↦ γ₃ {y₃ | evalEuclidean V ((y₁ : E) + y₃) ≤ k₂}
  obtain ⟨hq₁_meas, hq₁_even, hq₁_lc⟩ :=
    sliceMeasure_logConcave_even H₁ H₂ hU_qc hU_even (continuous_evalEuclidean U) k₁
  obtain ⟨hq₂_meas, hq₂_even, hq₂_lc⟩ :=
    sliceMeasure_logConcave_even H₁ H₃ hV_qc hV_even (continuous_evalEuclidean V) k₂
  have hq₁_le : ∀ y₁, q₁ y₁ ≤ 1 := fun _ ↦ prob_le_one
  have hq₂_le : ∀ y₁, q₂ y₁ ≤ 1 := fun _ ↦ prob_le_one
  obtain ⟨hm₁₂, hm₁, hm₂⟩ := stdGaussian_measure_prod_triple_eval U V hU_qc hU0 hV_qc hV0 k₁ k₂
  let g_slice : ℝ × ℝ → ℝ := fun t ↦
    γ₁.real ({y₁ | ENNReal.ofReal t.1 < q₁ y₁} ∩ {y₁ | ENNReal.ofReal t.2 < q₂ y₁}) -
      γ₁.real {y₁ | ENNReal.ofReal t.1 < q₁ y₁} *
        γ₁.real {y₁ | ENNReal.ofReal t.2 < q₂ y₁}
  have hΔ_eq : (stdGaussian E).real {x | evalEuclidean U x ≤ k₁ ∧ evalEuclidean V x ≤ k₂} -
      (stdGaussian E).real {x | evalEuclidean U x ≤ k₁} *
        (stdGaussian E).real {x | evalEuclidean V x ≤ k₂} =
      ∫ t : ℝ × ℝ, g_slice t ∂(posLeb.prod posLeb) := by
    dsimp only [Measure.real]
    rw [hm₁₂, hm₁, hm₂]
    exact lintegral_mul_sub_mul_lintegral_eq γ₁ hq₁_meas hq₂_meas hq₁_le hq₂_le
  have hg_nonneg : ∀ t : ℝ × ℝ, 0 ≤ g_slice t := fun t ↦ by
    refine royen_diff_nonneg
      (A := {y₁ | ENNReal.ofReal t.1 < q₁ y₁}) (B := {y₁ | ENNReal.ofReal t.2 < q₂ y₁})
      (hq₁_lc.convex_gt _) (fun y₁ hy₁ ↦ ?_) (hq₂_lc.convex_gt _) (fun y₁ hy₁ ↦ ?_)
    · have hev := hq₁_even y₁
      change ENNReal.ofReal t.1 < q₁ (-y₁)
      change ENNReal.ofReal t.1 < q₁ y₁ at hy₁
      dsimp only [q₁] at hev ⊢
      rw [hev]
      exact hy₁
    · have hev := hq₂_even y₁
      change ENNReal.ofReal t.2 < q₂ (-y₁)
      change ENNReal.ofReal t.2 < q₂ y₁ at hy₁
      dsimp only [q₂] at hev ⊢
      rw [hev]
      exact hy₁
  have hg_int : Integrable g_slice (posLeb.prod posLeb) :=
    slice_integrable_of_le_one H₁ hq₁_meas hq₂_meas hq₁_le hq₂_le
  let subBox : Set (ℝ × ℝ) := Set.Ioo 0 c₀ ×ˢ Set.Ico (1 / 4 : ℝ) (1 / 2)
  have hsubBox_meas : MeasurableSet subBox := measurableSet_Ioo.prod measurableSet_Ico
  have hsubBox_vol : (posLeb.prod posLeb) subBox = ENNReal.ofReal (c₀ * (1 / 4 : ℝ)) := by
    rw [Measure.prod_prod]
    have h1 : posLeb (Set.Ioo 0 c₀) = ENNReal.ofReal c₀ := by
      rw [posLeb, Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self, Real.volume_Ioo, sub_zero]
    have h2 : posLeb (Set.Ico (1 / 4 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 4 : ℝ) := by
      have hsub : Set.Ico (1 / 4 : ℝ) (1 / 2) ⊆ Set.Ioi 0 := fun _ hx ↦
        lt_of_lt_of_le (by norm_num) hx.1
      rw [posLeb, Measure.restrict_apply measurableSet_Ico,
        Set.inter_eq_left.mpr hsub, Real.volume_Ico]
      norm_num
    rw [h1, h2, ← ENNReal.ofReal_mul hc₀_pos.le]
  have hsubBox_ne_top : (posLeb.prod posLeb) subBox ≠ ⊤ := by
    rw [hsubBox_vol]
    exact ENNReal.ofReal_ne_top
  let η₀ : ℝ := γ₁.real (Metric.ball 0 r₁) * γ₁.real (Metric.ball y₀ δ)
  have hg_on_subBox : ∀ t ∈ subBox, η₀ ≤ g_slice t := by
    rintro ⟨t₁, t₂⟩ ⟨ht₁, ht₂⟩
    let A : Set ↥H₁ := {y₁ | ENNReal.ofReal t₁ < q₁ y₁}
    let B : Set ↥H₁ := {y₁ | ENNReal.ofReal t₂ < q₂ y₁}
    have hball_A : Metric.ball (0 : ↥H₁) r₁ ⊆ A := fun y₁ hy₁ ↦
      ((ENNReal.ofReal_lt_ofReal_iff hc₀_pos).mpr ht₁.2).trans_le
        (hc₀_le_meas.trans (measure_mono fun y₂ hy₂ ↦ (hball_U y₁ hy₁ y₂ hy₂).le.trans hk₁.1))
    have hA_sub_R : A ⊆ Metric.closedBall (0 : ↥H₁) R := by
      intro y₁ hy₁
      by_contra hy₁R
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy₁R
      have hempty : {y₂ : ↥H₂ | evalEuclidean U ((y₁ : E) + y₂) ≤ k₁} = ∅ := by
        ext y₂
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        have hmem : (y₁ : E) + y₂ ∈ (constancySubspace U)ᗮ :=
          (constancySubspace U)ᗮ.add_mem (splitH₁_le_constancySubspace_orthogonal U V y₁.2)
            (splitH₂_le_constancySubspace_orthogonal U V y₂.2)
        have hsq : ‖(y₁ : E) + y₂‖ ^ 2 = ‖(y₁ : E)‖ ^ 2 + ‖(y₂ : E)‖ ^ 2 := by
          have hmul := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (y₁ : E) (y₂ : E)
            ((splitH₁_orthogonal_splitH₂ U V).inner_eq y₁.2 y₂.2)
          simpa only [← sq] using hmul
        have hnorm_ge : ‖(y₁ : E)‖ ≤ ‖(y₁ : E) + y₂‖ :=
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
            (hsq ▸ le_add_of_nonneg_right (sq_nonneg _))
        exact hk₁.2.trans_lt (hR_gt _ hmem (lt_of_lt_of_le hy₁R hnorm_ge))
      have hq0 : q₁ y₁ = 0 := by
        dsimp only [q₁]
        rw [hempty, measure_empty]
      change ENNReal.ofReal t₁ < q₁ y₁ at hy₁
      rw [hq0] at hy₁
      exact not_lt_zero hy₁
    have hR_sub_B : Metric.closedBall (0 : ↥H₁) R ⊆ B := fun y₁ hy₁ ↦ by
      have hlt : ENNReal.ofReal t₂ < (1 / 2 : ℝ≥0∞) := by
        rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by simp]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ht₂.2
      exact hlt.trans_le (hR₃_half.trans
        (measure_mono fun y₃ hy₃ ↦ (hV_on_ball y₁ hy₁ y₃ hy₃).trans hk₂.1))
    have hball_Bc : Metric.ball y₀ δ ⊆ Bᶜ := fun y₁ hy₁ hy₁B ↦ by
      have hge : (1 / 4 : ℝ≥0∞) ≤ ENNReal.ofReal t₂ := by
        rw [show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) by simp]
        exact ENNReal.ofReal_le_ofReal ht₂.1
      exact not_lt_of_ge (hge.trans hy₁B.le) (hq₂_small y₁ hy₁ k₂ hk₂.2)
    have hB_meas : MeasurableSet B := measurableSet_lt measurable_const hq₂_meas
    have hBc_eq : γ₁.real Bᶜ = 1 - γ₁.real B := by
      have h := measureReal_add_measureReal_compl hB_meas (μ := γ₁)
      rw [probReal_univ] at h
      linarith
    dsimp only [g_slice, η₀]
    rw [Set.inter_eq_left.mpr (hA_sub_R.trans hR_sub_B),
      show γ₁.real A - γ₁.real A * γ₁.real B = γ₁.real A * (1 - γ₁.real B) by ring, ← hBc_eq]
    exact mul_le_mul (measureReal_mono hball_A) (measureReal_mono hball_Bc)
      measureReal_nonneg measureReal_nonneg
  have hset_mono : ∫ t in subBox, η₀ ∂(posLeb.prod posLeb) ≤
      ∫ t in subBox, g_slice t ∂(posLeb.prod posLeb) :=
    setIntegral_mono_on (integrableOn_const hsubBox_ne_top) hg_int.integrableOn
      hsubBox_meas hg_on_subBox
  have hconst_val : ∫ t in subBox, η₀ ∂(posLeb.prod posLeb) = η₀ * (c₀ * (1 / 4 : ℝ)) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, hsubBox_vol,
      ENNReal.toReal_ofReal (mul_nonneg hc₀_pos.le (by norm_num)), mul_comm]
  have htot_mono : ∫ t in subBox, g_slice t ∂(posLeb.prod posLeb) ≤
      ∫ t : ℝ × ℝ, g_slice t ∂(posLeb.prod posLeb) :=
    setIntegral_le_integral hg_int (.of_forall hg_nonneg)
  dsimp only
  exact ((hconst_val ▸ hset_mono).trans htot_mono).trans_eq hΔ_eq.symm

/-- If `U, V : MvPolynomial (Fin n) ℝ` are symmetric (even), quasi-convex polynomials with
`U 0 = V 0 = 0` and positive concordant order `0 < concordantOrder U V`, then for any standard
Gaussian random vector `X` on `EuclideanSpace ℝ (Fin n)`, `cov[U(X), V(X); P] > 0`. -/
theorem covariance_evalEuclidean_pos_of_concordantOrder_pos {n : ℕ}
    {U V : MvPolynomial (Fin n) ℝ}
    (hU_even : Function.Even (evalEuclidean U))
    (hV_even : Function.Even (evalEuclidean V))
    (hU_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean U))
    (hV_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean V))
    (hU0 : evalEuclidean U 0 = 0) (hV0 : evalEuclidean V 0 = 0)
    (hr : 0 < concordantOrder U V)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    0 < cov[evalEuclidean U ∘ X, evalEuclidean V ∘ X; P] := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ := stdGaussian E
  let H₁ := splitH₁ U V
  let H₂ := splitH₂ U V
  let H₃ := splitH₃ U
  let γ₁ := stdGaussian ↥H₁
  rw [covariance_comp_of_hasLaw hX (continuous_evalEuclidean U).stronglyMeasurable
    (continuous_evalEuclidean V).stronglyMeasurable]
  have hU_nonneg : ∀ x : E, 0 ≤ evalEuclidean U x := fun x ↦
    hU0 ▸ QuasiconvexOn.apply_zero_le_of_even hU_qc hU_even x
  have hV_nonneg : ∀ x : E, 0 ≤ evalEuclidean V x := fun x ↦
    hV0 ▸ QuasiconvexOn.apply_zero_le_of_even hV_qc hV_even x
  have : Nontrivial ↥H₁ := Module.nontrivial_of_finrank_pos (by rw [finrank_splitH₁]; exact hr)
  obtain ⟨u₀, hu₀_ne⟩ := exists_ne (0 : ↥H₁)
  have hu₀_notMem : (u₀ : E) ∉ constancySubspace V :=
    notMem_constancySubspace_of_mem_splitH₁_ne_zero u₀.2 (Subtype.coe_ne_coe.mpr hu₀_ne)
  obtain ⟨R, _, hR_gt⟩ := exists_norm_gt_evalEuclidean_gt hU_qc hU0 hU_nonneg 2
  obtain ⟨r₁, r₂, c₀, hr₁_pos, _, hc₀_pos, hball_U, hc₀_le_meas⟩ :=
    exists_ball_evalEuclidean_lt_one_and_pos_meas H₁ H₂ hU0
  obtain ⟨R₃, K₂, _, hK₂_ge_one, hR₃_half, hV_on_ball⟩ :=
    exists_ball_evalEuclidean_le_of_closedBall H₁ H₃ V R
  have hK₂_pos : 0 < K₂ := lt_of_lt_of_le one_pos hK₂_ge_one
  obtain ⟨y₀, δ, hδ_pos, hq₂_small⟩ :=
    exists_ball_slice_lt_quarter H₁ H₃ hV_qc hV0 hV_nonneg hu₀_notMem (K₂ + 1)
  have hγ₁_ball0_pos : 0 < γ₁ (Metric.ball 0 r₁) :=
    stdGaussian_pos_of_isOpen_nonempty Metric.isOpen_ball ⟨0, Metric.mem_ball_self hr₁_pos⟩
  have hγ₁_ballδ_pos : 0 < γ₁ (Metric.ball y₀ δ) :=
    stdGaussian_pos_of_isOpen_nonempty Metric.isOpen_ball ⟨y₀, Metric.mem_ball_self hδ_pos⟩
  let η₀ : ℝ := γ₁.real (Metric.ball 0 r₁) * γ₁.real (Metric.ball y₀ δ)
  have hη₀_pos : 0 < η₀ := mul_pos
    (ENNReal.toReal_pos hγ₁_ball0_pos.ne' (measure_ne_top _ _))
    (ENNReal.toReal_pos hγ₁_ballδ_pos.ne' (measure_ne_top _ _))
  let η_rect : ℝ := η₀ * (c₀ * (1 / 4 : ℝ))
  have hη_rect_pos : 0 < η_rect := mul_pos hη₀_pos (mul_pos hc₀_pos (by norm_num))
  obtain ⟨hΔ_int, hcov_eq⟩ := integrable_meas_sublevel_diff_of_memLp γ
    (measurable_evalEuclidean U) (measurable_evalEuclidean V) hU_nonneg hV_nonneg
    (memLp_two_evalEuclidean_stdGaussian U) (memLp_two_evalEuclidean_stdGaussian V)
  let Δ : ℝ × ℝ → ℝ := fun p ↦
    γ.real {x | evalEuclidean U x ≤ p.1 ∧ evalEuclidean V x ≤ p.2} -
      γ.real {x | evalEuclidean U x ≤ p.1} * γ.real {x | evalEuclidean V x ≤ p.2}
  have hΔ_nonneg : ∀ p : ℝ × ℝ, 0 ≤ Δ p := fun p ↦ by
    have hK_conv : Convex ℝ {x : E | evalEuclidean U x ≤ p.1} := by
      simpa only [Set.mem_univ, true_and] using hU_qc p.1
    have hL_conv : Convex ℝ {x : E | evalEuclidean V x ≤ p.2} := by
      simpa only [Set.mem_univ, true_and] using hV_qc p.2
    exact royen_diff_nonneg
      (A := {x : E | evalEuclidean U x ≤ p.1}) (B := {x : E | evalEuclidean V x ≤ p.2})
      hK_conv (fun x hx ↦ by dsimp only [mem_ofPred_eq] at hx ⊢; rwa [hU_even x])
      hL_conv (fun x hx ↦ by dsimp only [mem_ofPred_eq] at hx ⊢; rwa [hV_even x])
  have hΔ_rect : ∀ p ∈ Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc K₂ (K₂ + 1), η_rect ≤ Δ p :=
    fun ⟨_, _⟩ ⟨hk₁, hk₂⟩ ↦ slice_rect_diff_ge hU_even hV_even hU_qc hV_qc hU0 hV0 hc₀_pos hR_gt
      hball_U hc₀_le_meas hR₃_half hV_on_ball hq₂_small hk₁ hk₂
  let bigBox : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc K₂ (K₂ + 1)
  have hbigBox_meas : MeasurableSet bigBox := measurableSet_Icc.prod measurableSet_Icc
  have hbigBox_vol : (posLeb.prod posLeb) bigBox = 1 := by
    rw [Measure.prod_prod]
    have h1 : posLeb (Set.Icc (1 : ℝ) 2) = 1 := by
      rw [posLeb, Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr (Set.Icc_subset_Ioi_iff (by norm_num) |>.mpr (by norm_num)),
        Real.volume_Icc]
      norm_num
    have h2 : posLeb (Set.Icc K₂ (K₂ + 1)) = 1 := by
      rw [posLeb, Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr (Set.Icc_subset_Ioi_iff (by linarith) |>.mpr hK₂_pos),
        Real.volume_Icc]
      norm_num
    rw [h1, h2, mul_one]
  have hbox_mono : ∫ p in bigBox, η_rect ∂(posLeb.prod posLeb) ≤
      ∫ p in bigBox, Δ p ∂(posLeb.prod posLeb) :=
    setIntegral_mono_on (integrableOn_const (hbigBox_vol ▸ ENNReal.one_ne_top))
      hΔ_int.integrableOn hbigBox_meas hΔ_rect
  have hconst_big : ∫ p in bigBox, η_rect ∂(posLeb.prod posLeb) = η_rect := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, hbigBox_vol, ENNReal.toReal_one, one_mul]
  have htot_big : ∫ p in bigBox, Δ p ∂(posLeb.prod posLeb) ≤
      ∫ p : ℝ × ℝ, Δ p ∂(posLeb.prod posLeb) :=
    setIntegral_le_integral hΔ_int (.of_forall hΔ_nonneg)
  rw [hcov_eq]
  exact lt_of_lt_of_le hη_rect_pos ((hconst_big ▸ hbox_mono).trans htot_big)

end ProbabilityTheory

end Papers.«arxiv_2012_14568»
