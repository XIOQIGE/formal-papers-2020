module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Andrei Bobu,
   Maximilien Dreveton, "Higher-Order Spectral Clustering for Geometric Graphs",
   arXiv:2009.11353 (accepted author version, Journal of Fourier Analysis and Applications 27:22,
   2021), https://arxiv.org/abs/2009.11353, DOI:
   https://doi.org/10.1007/s00041-021-09825-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_11353.MomentMethod

import all Papers.arxiv_2009_11353.Defs
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Counterexamples for Formalization Notes

Formalizes concrete counterexamples to formulas and side-condition omissions in
`arXiv:2009.11353` (documented in `README.md` under `## Formalization Notes`), verified under
standard Lean axioms:

1. **Lemma 3 (Appendix A.3) GBM Fourier prefactor**: in `hosc_appendix.tex` (unnumbered displays
   at lines 74 and 105), the factor $(2r)^d = 2^d r^d$ is printed without parentheses as $2 r^d$.
   For $d = 2$, $r = 1/4$, and $k = 0$, the true Fourier coefficient is $(2r)^2 = 1/4$, whereas
   $2 r^2 = 1/8$.
2. **Proposition 2 GBM radius upper bound**: in `cor:gap_between_good_eigenvaue_and_others`
   (`hosc_main_text_modified_after_reviews.tex`), the upper bound $r_{\mathrm{in}} < 1/2$ is
   omitted. Whenever $1/2 \le r_{\mathrm{out}} < r_{\mathrm{in}}$, both GBM kernels are identically
   $1$ on $\mathbb{T}^d$, so $\mu_{\mathrm{in}} = \mu_{\mathrm{out}} = 1$ and spectral isolation
   condition (10) fails.
3. **Theorem 1 proof first trace moment**: in Eq. (6) (`eq:lim_E_mu_n`,
   `hosc_main_text_modified_after_reviews.tex`), the trace-moment identity is written for all
   $m \ge 1$, whereas at $m = 1$ a loop-free adjacency matrix has $\mathrm{Tr}(A) = 0$
   while the convolution expression at $0$ evaluates to
   $((F_{\mathrm{in}} + F_{\mathrm{out}})/2)(0) + ((F_{\mathrm{in}} - F_{\mathrm{out}})/2)(0)
   = F_{\mathrm{in}}(0)$ (which equals $1/2$ for $F_{\mathrm{in}} = F_{\mathrm{out}} \equiv 1/2$).
4. **Section 4.1 two-sided Chernoff bound**: in Eq. (14) (`eq:chernoff-ineq`,
   `hosc_main_text_modified_after_reviews.tex`), the two-sided tail bound omits the factor of $2$
   on the exponential upper bound. For $Y \sim \mathrm{Bernoulli}(1/2)$ ($\mu = 1/2$) and
   $t = 1/2 \in (0, 1)$, every point in the support $\{0, 1\}$ satisfies $|y - \mu| > t\mu$, so
   $\mathbb{P}(|Y - \mu| > t\mu) = 1 > \exp(-\mu t^2 / 2)$.
5. **Lemma 1 (Appendix A.1) global uniqueness and negative Fourier powers**: in
   `lemma:moment_problem_mu` (`hosc_appendix.tex:5-32`), $F \equiv 0$ satisfies all hypotheses yet
   $\mu_F$ has infinite mass at $0$ with vanishing moments $M_n = 0$ for all $n \ge 1$, and the
   proof step $\widehat{F}(k)^n \le \widehat{F}(k)$ fails whenever $\widehat{F}(k) < 0$ and $n$ is
   even (e.g. 1D GBM with $r = 1/4$, $k = 3$, $n = 2$).
6. **Lemma 2 (Appendix A.2) bare-$L^1$ cyclic product integrability**: in
   `appendix:lemma_convolution_m_times` (`hosc_appendix.tex:36-42`), assuming only
   $F_1, \dots, F_m \in L^1(\mathbb{T}^d)$ does not guarantee integrability of the cyclic product
   or finiteness of $(F_1 * \dots * F_m)(0)$ (e.g. $F_1 = F_2 = |x|^{-3/4}$ on $\mathbb{T}^1$).

## Main declarations

* `Papers.arxiv_2009_11353.erratum_gbm_fourier_coeff_counterexample`
* `Papers.arxiv_2009_11353.erratum_gbm_radius_above_half`
* `Papers.arxiv_2009_11353.erratum_trace_first_moment_mismatch`
* `Papers.arxiv_2009_11353.erratum_chernoff_bernoulli_counterexample`
* `Papers.arxiv_2009_11353.erratum_lemma1_global_uniqueness_counterexample`
* `Papers.arxiv_2009_11353.erratum_lemma1_negative_fourier_power_counterexample`
* `Papers.arxiv_2009_11353.erratum_lemma2_l1_nonintegrable_counterexample`

## Source correspondence

* Lemma 3 (Appendix A.3, `lemma:computation_fourier_transform_square_signal`,
  `hosc_appendix.tex:74, 105`): `erratum_gbm_fourier_coeff_counterexample`.
* Proposition 2 (`cor:gap_between_good_eigenvaue_and_others`,
  `hosc_main_text_modified_after_reviews.tex:362`): `erratum_gbm_radius_above_half`.
* Proof of Theorem 1 (Eq. (6), `eq:lim_E_mu_n`,
  `hosc_main_text_modified_after_reviews.tex:257-265`): `erratum_trace_first_moment_mismatch`.
* Section 4.1 (Eq. (14), `eq:chernoff-ineq`,
  `hosc_main_text_modified_after_reviews.tex:528-530`): `erratum_chernoff_bernoulli_counterexample`.
* Lemma 1 (Appendix A.1, `lemma:moment_problem_mu`, `hosc_appendix.tex:5-32`):
  `erratum_lemma1_global_uniqueness_counterexample`,
  `erratum_lemma1_negative_fourier_power_counterexample`.
* Lemma 2 (Appendix A.2, `appendix:lemma_convolution_m_times`, `hosc_appendix.tex:36-42`):
  `erratum_lemma2_l1_nonintegrable_counterexample`.
-/

public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2009_11353

open scoped Papers.arxiv_2009_11353

/-- Counterexample to the unparenthesized prefactor $2 r^d$ in Lemma 3 (Appendix A.3,
`lemma:computation_fourier_transform_square_signal`, `hosc_appendix.tex:74, 105`): for $d = 2$,
$r = 1/4$, and $k = 0$, $\widehat{F}(0) = (2r)^2 = 1/4 \ne 1/8 = 2 r^2$. -/
theorem erratum_gbm_fourier_coeff_counterexample :
    torusFourierCoeff (gbmConnectivity (d := 2) (1 / 4)) 0 = 1 / 4 ∧
      2 * (1 / 4 : ℝ) ^ (2 : ℕ) *
        ∏ j : Fin 2, Real.sinc (2 * Real.pi * ((0 : Fin 2 → ℤ) j : ℝ) * (1 / 4)) = 1 / 8 ∧
      (1 / 4 : ℝ) ≠ 1 / 8 := by
  have hcoeff := gbm_fourierCoeff (d := 2) (r := 1 / 4) (by norm_num) (by norm_num) (0 : Fin 2 → ℤ)
  have hprod :
      (∏ j : Fin 2, Real.sinc (2 * Real.pi * ((0 : Fin 2 → ℤ) j : ℝ) * (1 / 4))) = 1 := by
    simp
  refine ⟨?_, ?_, by norm_num⟩
  · rw [hcoeff, hprod]
    norm_num
  · rw [hprod]
    norm_num

/-- Counterexample to Proposition 2 (`cor:gap_between_good_eigenvaue_and_others`,
`hosc_main_text_modified_after_reviews.tex:362`) when the upper bound $r_{\mathrm{in}} < 1/2$ is
omitted: for any $d \ge 1$ and $1/2 \le r_{\mathrm{out}} < r_{\mathrm{in}}$, both GBM kernels equal
the constant function $1$ on $\mathbb{T}^d$, so $\mu_{\mathrm{in}} = \mu_{\mathrm{out}}$ and
`IsolationCondMeanDiff` fails. -/
theorem erratum_gbm_radius_above_half {d : ℕ} (hd : 1 ≤ d) {rIn rOut : ℝ}
    (hrOut : 1 / 2 ≤ rOut) (hlt : rOut < rIn) :
    gbmConnectivity (d := d) rIn = (fun _ ↦ 1) ∧
      gbmConnectivity (d := d) rOut = (fun _ ↦ 1) ∧
      edgeDensity (gbmConnectivity (d := d) rIn) = edgeDensity (gbmConnectivity (d := d) rOut) ∧
      ¬ IsolationCondMeanDiff (gbmConnectivity (d := d) rIn) (gbmConnectivity (d := d) rOut) := by
  have hIn_one : gbmConnectivity (d := d) rIn = fun _ ↦ 1 := by
    funext x
    have hx : torusSupNorm x ≤ rIn := (torusSupNorm_le_half x).trans (hrOut.trans hlt.le)
    simp [gbmConnectivity_apply, hx]
  have hOut_one : gbmConnectivity (d := d) rOut = fun _ ↦ 1 := by
    funext x
    have hx : torusSupNorm x ≤ rOut := (torusSupNorm_le_half x).trans hrOut
    simp [gbmConnectivity_apply, hx]
  have hdens :
      edgeDensity (gbmConnectivity (d := d) rIn) = edgeDensity (gbmConnectivity (d := d) rOut) := by
    rw [hIn_one, hOut_one]
  refine ⟨hIn_one, hOut_one, hdens, ?_⟩
  intro hiso
  let k₀ : Fin d → ℤ := fun _ ↦ 1
  have hk₀ : k₀ ≠ 0 := by
    intro h0
    have hval : k₀ ⟨0, hd⟩ = (0 : Fin d → ℤ) ⟨0, hd⟩ := congrFun h0 ⟨0, hd⟩
    simp [k₀] at hval
  have hspec := hiso k₀ hk₀
  simp only [hIn_one, hOut_one, torusFourierCoeff_const, hk₀, ↓reduceIte, sub_self] at hspec
  exact hspec rfl

/-- For any `d ≥ 1`, the set of pairs `(r_in, r_out)` with `0 < r_out < r_in` failing
`IsolationCondMeanDiff` contains `(3/4, 1) × (1/2, 3/4)` and thus has strictly positive
2D Lebesgue measure, proving Proposition 2 (`cor:gap_between_good_eigenvaue_and_others`) fails
without `r_in < 1 / 2`. -/
theorem erratum_gbm_radius_above_half_pos_measure {d : ℕ} (hd : 1 ≤ d) :
    0 < (volume : Measure (ℝ × ℝ))
      {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧
        ¬ IsolationCondMeanDiff (gbmConnectivity (d := d) p.1)
          (gbmConnectivity (d := d) p.2)} := by
  have hsub : (Ioo (3 / 4 : ℝ) 1) ×ˢ (Ioo (1 / 2 : ℝ) (3 / 4)) ⊆
      {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧
        ¬ IsolationCondMeanDiff (gbmConnectivity (d := d) p.1)
          (gbmConnectivity (d := d) p.2)} := by
    rintro ⟨rIn, rOut⟩ ⟨⟨hrIn1, _⟩, ⟨hrOut1, hrOut2⟩⟩
    have hlt : rOut < rIn := hrOut2.trans hrIn1
    exact ⟨by linarith, hlt, (erratum_gbm_radius_above_half hd hrOut1.le hlt).2.2.2⟩
  have hvol : (0 : ℝ≥0∞) <
      (volume : Measure (ℝ × ℝ)) ((Ioo (3 / 4 : ℝ) 1) ×ˢ (Ioo (1 / 2 : ℝ) (3 / 4))) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  exact hvol.trans_le (measure_mono hsub)

/-- Counterexample to evaluating `eq:lim_E_mu_n` (`hosc_main_text_modified_after_reviews.tex:257`)
at $m = 1$: for $F_{\mathrm{in}} = F_{\mathrm{out}} \equiv 1/2$ on $\mathbb{T}^1$, every realized
SGBM adjacency matrix has zero diagonal and hence $\mathrm{Tr}(A^1) / (2k)^1 = 0$, whereas
$((F_{\mathrm{in}} + F_{\mathrm{out}})/2)^{*1}(0) + ((F_{\mathrm{in}} - F_{\mathrm{out}})/2)^{*1}(0)
= 1/2$. -/
theorem erratum_trace_first_moment_mismatch :
    let F : Torus 1 → ℝ := sbmConnectivity (d := 1) (1 / 2)
    (∀ (k : ℕ) (ω : SGBMSpace 1 k), 1 ≤ k →
      Matrix.trace (sgbmAdjMatrix F F ω ^ 1) / ((2 * k : ℕ) : ℝ) ^ 1 = 0) ∧
      torusIterConv (fun x ↦ (F x + F x) / 2) 1 0 +
        torusIterConv (fun x ↦ (F x - F x) / 2) 1 0 = 1 / 2 ∧
      (0 : ℝ) ≠ 1 / 2 := by
  intro F
  refine ⟨?_, ?_, by norm_num⟩
  · intro k ω _
    rw [pow_one, Matrix.trace]
    have hdiag : ∀ i : Fin (2 * k), sgbmAdjMatrix F F ω i i = 0 := sgbmAdjMatrix_diag F F ω
    simp [hdiag]
  · rw [torusIterConv_one, torusIterConv_one]
    simp only [F, sbmConnectivity_apply]
    norm_num

/-- Counterexample to the missing factor of $2$ in the two-sided Chernoff bound `eq:chernoff-ineq`
(`hosc_main_text_modified_after_reviews.tex:528-530`): for $Y \sim \mathrm{Bernoulli}(1/2)$
($\mu = 1/2$) and $t = 1/2 \in (0, 1)$, every point $y \in \{0, 1\}$ satisfies $|y - \mu| > t\mu$
(so $\mathbb{P}(|Y - \mu| > t\mu) = 1$), while $\exp(-\mu t^2 / 2) < 1$. -/
theorem erratum_chernoff_bernoulli_counterexample :
    let μ : ℝ := 1 / 2
    let t : ℝ := 1 / 2
    (0 < t ∧ t < 1) ∧
      (∀ y ∈ ({0, 1} : Set ℝ), t * μ < |y - μ|) ∧
      Real.exp (-μ * t ^ 2 / 2) < 1 := by
  intro μ t
  refine ⟨⟨by norm_num [t], by norm_num [t]⟩, ?_, ?_⟩
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> norm_num [μ, t]
  · rw [Real.exp_lt_one_iff]
    norm_num [μ, t]

/-- Counterexample to global moment uniqueness in Lemma 1 (Appendix A.1, `lemma:moment_problem_mu`,
`hosc_appendix.tex:5-10`): for any `d ≥ 1` and `F ≡ 0` on `𝕋^d`, `F` satisfies
`IsValidConnectivity` and `HasFourierSeriesAtZero`, yet `μ_F = ∑_k δ_0` has `μ_F {0} = ⊤`,
differing from both `0` and `Measure.dirac 0` while all moments `m ≥ 1` of all three measures
vanish identically. -/
theorem erratum_lemma1_global_uniqueness_counterexample {d : ℕ} (hd : 1 ≤ d) :
    let F : Torus d → ℝ := sbmConnectivity (d := d) 0
    IsValidConnectivity F ∧ HasFourierSeriesAtZero F ∧
      (∀ m : ℕ, 1 ≤ m →
        ∫ t : ℝ, t ^ m ∂(fourierSpectralMeasure F) = 0 ∧
          ∫ t : ℝ, t ^ m ∂(0 : Measure ℝ) = 0 ∧
          ∫ t : ℝ, t ^ m ∂(Measure.dirac (0 : ℝ)) = 0) ∧
      fourierSpectralMeasure F {0} = ⊤ ∧
      (0 : Measure ℝ) {0} = 0 ∧
      Measure.dirac (0 : ℝ) {0} = 1 ∧
      fourierSpectralMeasure F ≠ 0 ∧
      fourierSpectralMeasure F ≠ Measure.dirac 0 := by
  intro F
  have hvalid : IsValidConnectivity F := isValidConnectivity_sbm d (by norm_num)
  have hcoeff : ∀ k : Fin d → ℤ, torusFourierCoeff F k = 0 := fun k ↦ by
    have hF0 : F = fun _ ↦ (0 : ℝ) := funext (sbmConnectivity_apply 0)
    rw [hF0, torusFourierCoeff_const]; simp
  have hfs : HasFourierSeriesAtZero F := by
    rw [hasFourierSeriesAtZero_iff]
    have hF_zero : F 0 = 0 := sbmConnectivity_apply 0 0
    rw [show torusFourierCoeff F = 0 from funext hcoeff, hF_zero]
    exact hasSum_zero
  have hμF_compl : fourierSpectralMeasure F ({0} : Set ℝ)ᶜ = 0 := by
    rw [fourierSpectralMeasure_apply F (measurableSet_singleton 0).compl]
    simp [hcoeff]
  have hmom : ∀ m : ℕ, 1 ≤ m →
      ∫ t : ℝ, t ^ m ∂(fourierSpectralMeasure F) = 0 ∧
        ∫ t : ℝ, t ^ m ∂(0 : Measure ℝ) = 0 ∧
        ∫ t : ℝ, t ^ m ∂(Measure.dirac (0 : ℝ)) = 0 := by
    intro m hm
    refine ⟨?_, ?_, ?_⟩
    · refine integral_eq_zero_of_ae ?_
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun t ht ↦ ?_) hμF_compl
      intro h0
      rw [Set.mem_singleton_iff] at h0
      exact ht (by simp [h0, zero_pow (by omega : m ≠ 0)])
    · simp
    · simp [zero_pow (by omega : m ≠ 0)]
  have : Infinite (Fin d → ℤ) :=
    Infinite.of_injective (fun z : ℤ ↦ fun _ : Fin d ↦ z) fun _ _ h ↦ congrFun h ⟨0, hd⟩
  have hμF_zero : fourierSpectralMeasure F {0} = ⊤ := by
    rw [fourierSpectralMeasure_apply F (measurableSet_singleton 0)]
    simp only [hcoeff, Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℝ))]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  have hzero_val : (0 : Measure ℝ) {0} = 0 := rfl
  have hdirac_val : Measure.dirac (0 : ℝ) {0} = 1 :=
    Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℝ))
  refine ⟨hvalid, hfs, hmom, hμF_zero, hzero_val, hdirac_val, ?_, ?_⟩
  · intro h
    have hv := congrFun (congrArg (fun ρ : Measure ℝ ↦ (ρ : Set ℝ → ℝ≥0∞)) h) {0}
    rw [hμF_zero, hzero_val] at hv
    exact ENNReal.top_ne_zero hv
  · intro h
    have hv := congrFun (congrArg (fun ρ : Measure ℝ ↦ (ρ : Set ℝ → ℝ≥0∞)) h) {0}
    rw [hμF_zero, hdirac_val] at hv
    exact ENNReal.top_ne_one hv

/-- Counterexample to the proof step `0 ≤ F ≤ 1 ⇒ \widehat{F}^n(k) ≤ \widehat{F}(k)` in Lemma 1
(Appendix A.1, `hosc_appendix.tex:22`): for `d = 1`, `F = gbmConnectivity (1/4)`, `k = (fun _ ↦ 3)`,
and `n = 2`, `F` is valid, yet `\widehat{F}(k) = -1 / (3π) < 0 < \widehat{F}(k)^2`. -/
theorem erratum_lemma1_negative_fourier_power_counterexample :
    let F : Torus 1 → ℝ := gbmConnectivity (d := 1) (1 / 4)
    let k : Fin 1 → ℤ := fun _ ↦ 3
    IsValidConnectivity F ∧
      torusFourierCoeff F k = -1 / (3 * Real.pi) ∧
      torusFourierCoeff F k < 0 ∧
      0 < (torusFourierCoeff F k) ^ 2 ∧
      ¬ ((torusFourierCoeff F k) ^ 2 ≤ torusFourierCoeff F k) := by
  intro F k
  have hvalid : IsValidConnectivity F := isValidConnectivity_gbm 1 (1 / 4)
  have hcoeff : torusFourierCoeff F k = -1 / (3 * Real.pi) := by
    rw [gbm_fourierCoeff (d := 1) (r := 1 / 4) (by norm_num) (by norm_num) k]
    simp only [k, pow_one, Fin.prod_univ_one]
    have harg : 2 * Real.pi * ((3 : ℤ) : ℝ) * (1 / 4 : ℝ) = Real.pi + Real.pi / 2 := by
      push_cast; ring
    have hsin : Real.sin (Real.pi + Real.pi / 2) = -1 := by
      rw [Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
      norm_num
    rw [harg, Real.sinc_of_ne_zero (by positivity), hsin]
    field_simp [Real.pi_ne_zero]
    ring
  have hneg : torusFourierCoeff F k < 0 := by
    rw [hcoeff]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hpos : 0 < (torusFourierCoeff F k) ^ 2 := sq_pos_of_ne_zero hneg.ne
  exact ⟨hvalid, hcoeff, hneg, hpos, not_le_of_gt (hneg.trans hpos)⟩

private lemma abs_circleCoord_neg_ce (u : UnitAddCircle) :
    |circleCoord (-u)| = |circleCoord u| := by
  set t : ℝ := circleCoord u
  have ht : t ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) := circleCoord_mem_Ioc u
  have hu : (t : UnitAddCircle) = u := by
    apply (AddCircle.equivIoc (1 : ℝ) (-(1 / 2))).injective
    ext1
    exact circleCoord_coe_of_mem_Ioc ht
  rcases eq_or_lt_of_le ht.2 with hhalf | hlt
  · have hneg : -u = u := by
      rw [← hu, hhalf]
      have hsub : -((1 / 2 : ℝ) : UnitAddCircle) = ((-(1 / 2 : ℝ) : ℝ) : UnitAddCircle) := rfl
      rw [hsub]
      have hper : ((-(1 / 2 : ℝ) : ℝ) : UnitAddCircle) =
          ((-(1 / 2 : ℝ) + (1 : ℝ) : ℝ) : UnitAddCircle) :=
        (AddCircle.coe_add_period (1 : ℝ) (-(1 / 2 : ℝ))).symm
      rw [hper]; norm_num
    rw [hneg]
  · rw [← hu, circleCoord_neg_of_mem_Ioo ⟨ht.1, hlt⟩, abs_neg]

/-- Counterexample to Lemma 2 (Appendix A.2, `appendix:lemma_convolution_m_times`,
`hosc_appendix.tex:36-42`) under bare `L^1` integrability without boundedness or `L^m` hypotheses:
for `d = 1`, `m = 2`, and `F(x) = |x|^{-3/4}` (`0` at `0`), `F ∈ L^1(𝕋^1)` yet both the
convolution integrand `F(0 - x) F(x)` on `𝕋^1` and the cyclic product `F(z_0 - z_1) F(z_1 - z_0)`
on `(𝕋^1)^2` fail integrability and have `∫⁻ = ⊤`. -/
theorem erratum_lemma2_l1_nonintegrable_counterexample :
    let F : Torus 1 → ℝ :=
      fun x ↦ if circleCoord (x 0) = 0 then 0 else |circleCoord (x 0)| ^ (-(3 / 4 : ℝ))
    Integrable F (volume : Measure (Torus 1)) ∧
      ¬ Integrable (fun x : Torus 1 ↦ F (0 - x) * F x) (volume : Measure (Torus 1)) ∧
      ∫⁻ x : Torus 1, ENNReal.ofReal (F (0 - x) * F x) = ⊤ ∧
      ¬ Integrable (fun z : Fin 2 → Torus 1 ↦ F (z 0 - z 1) * F (z 1 - z 0))
        (volume : Measure (Fin 2 → Torus 1)) ∧
      ∫⁻ z : Fin 2 → Torus 1, ENNReal.ofReal (F (z 0 - z 1) * F (z 1 - z 0)) = ⊤ := by
  intro F
  let g : ℝ → ℝ := fun t ↦ if t = 0 then 0 else |t| ^ (-(3 / 4 : ℝ))
  let φ : Torus 1 ≃ᵐ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) :=
    (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).trans
      (AddCircle.measurableEquivIoc (1 : ℝ) (-(1 / 2 : ℝ)))
  have hmp : MeasurePreserving φ (volume : Measure (Torus 1))
      (Measure.comap (Subtype.val : Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) → ℝ) volume) := by
    have h1 := volume_preserving_funUnique (Fin 1) UnitAddCircle
    have h2 := AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := -(1 / 2 : ℝ))
    exact h2.comp h1
  have hF_comp : F = (g ∘ Subtype.val) ∘ φ := by funext x; rfl
  have hg_pos : IntegrableOn g (Ioo (0 : ℝ) (1 / 2)) := by
    have hr := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr
      (by norm_num : (-1 : ℝ) < -(3 / 4))
    refine hr.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have ht0 : t ≠ 0 := ht.1.ne'
    simp [g, ht0, abs_of_pos ht.1]
  have hg_neg : IntegrableOn g (Ioo (-(1 / 2 : ℝ)) 0) := by
    have hpre : Neg.neg ⁻¹' (Ioo (0 : ℝ) (1 / 2)) = Ioo (-(1 / 2 : ℝ)) 0 := by
      ext t; simp [neg_lt]
    have hmp_neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := g) (s := Ioo (0 : ℝ) (1 / 2))
    rw [hpre] at hmp_neg
    have heq : (g ∘ Neg.neg) = g := funext fun t ↦ by simp [g]
    rw [heq] at hmp_neg
    exact hmp_neg.mpr hg_pos
  have hg_Ioc_pos : IntegrableOn g (Ioc (0 : ℝ) (1 / 2)) := by
    rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hg_Ioc_neg : IntegrableOn g (Ioc (-(1 / 2 : ℝ)) 0) := by
    rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hg_Ioc : IntegrableOn g (Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) := by
    have heq_Ioc : Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) =
        Ioc (-(1 / 2 : ℝ)) 0 ∪ Ioc (0 : ℝ) (1 / 2) := by
      rw [show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num]
      exact (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
    rw [heq_Ioc]
    exact hg_Ioc_neg.union hg_Ioc_pos
  have hF_int : Integrable F (volume : Measure (Torus 1)) := by
    rw [hF_comp, hmp.integrable_comp_emb φ.measurableEmbedding]
    exact (MeasureTheory.integrableOn_iff_comap_subtypeVal measurableSet_Ioc).mp hg_Ioc
  have hF_even : ∀ x : Torus 1, F (-x) = F x := fun x ↦ by
    dsimp only [F]
    rw [Pi.neg_apply]
    have habs : |circleCoord (-(x 0))| = |circleCoord (x 0)| := abs_circleCoord_neg_ce (x 0)
    have hzero : circleCoord (-(x 0)) = 0 ↔ circleCoord (x 0) = 0 := by
      rw [← abs_eq_zero (a := circleCoord (-(x 0))),
        ← abs_eq_zero (a := circleCoord (x 0)), habs]
    by_cases hx : circleCoord (x 0) = 0
    · simp [hx, hzero.mpr hx]
    · simp [hx, hzero.not.mpr hx, habs]
  have hF_sq : (fun x : Torus 1 ↦ F (0 - x) * F x) = fun x ↦ (F x) ^ 2 := by
    funext x; rw [zero_sub, hF_even x, sq]
  have hF_sq_pt : ∀ x : Torus 1, F (0 - x) * F x = (F x) ^ 2 := fun x ↦ congrFun hF_sq x
  have hnot_sq : ¬ Integrable (fun x : Torus 1 ↦ F (0 - x) * F x)
      (volume : Measure (Torus 1)) := by
    rw [hF_sq]
    have hcomp_sq : (fun x : Torus 1 ↦ (F x) ^ 2) = ((fun t ↦ (g t) ^ 2) ∘ Subtype.val) ∘ φ := rfl
    rw [hcomp_sq, hmp.integrable_comp_emb φ.measurableEmbedding,
      ← MeasureTheory.integrableOn_iff_comap_subtypeVal measurableSet_Ioc]
    intro hint_Ioc
    have hsub_Ioo : Ioo (0 : ℝ) (1 / 2) ⊆ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
      intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hint_Ioo : IntegrableOn (fun t ↦ (g t) ^ 2) (Ioo (0 : ℝ) (1 / 2)) :=
      hint_Ioc.mono_set hsub_Ioo
    have hint_rpow : IntegrableOn (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ))) (Ioo (0 : ℝ) (1 / 2)) := by
      refine hint_Ioo.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      have ht0 : t ≠ 0 := ht.1.ne'
      have habs : |t| = t := abs_of_pos ht.1
      simp only [g, ht0, ↓reduceIte, habs]
      rw [← Real.rpow_natCast (t ^ (-(3 / 4 : ℝ))) 2, ← Real.rpow_mul ht.1.le]
      norm_num
    have hbad := (intervalIntegral.integrableOn_Ioo_rpow_iff
      (by norm_num : (0 : ℝ) < 1 / 2)).mp hint_rpow
    norm_num at hbad
  have hF_meas : Measurable F := by
    have hg_meas : Measurable g :=
      Measurable.ite (measurableSet_singleton 0) measurable_const
        (continuous_abs.measurable.pow_const _)
    exact hg_meas.comp (measurable_subtype_coe.comp φ.measurable)
  have hlint_1 : ∫⁻ x : Torus 1, ENNReal.ofReal (F (0 - x) * F x) = ⊤ := by
    by_contra hne
    have hlt : ∫⁻ x : Torus 1, ENNReal.ofReal (F (0 - x) * F x) < ⊤ := lt_top_iff_ne_top.mpr hne
    have hint_pos : Integrable (fun x : Torus 1 ↦ F (0 - x) * F x)
        (volume : Measure (Torus 1)) := by
      refine ⟨((hF_meas.comp (measurable_const.sub measurable_id)).mul
        hF_meas).aestronglyMeasurable, ?_⟩
      change ∫⁻ x : Torus 1, ‖F (0 - x) * F x‖ₑ < ⊤
      refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x ↦ ?_)) hlt
      rw [Real.eNorm_eq_ofReal_abs, hF_sq_pt x, abs_of_nonneg (sq_nonneg _), ← hF_sq_pt x]
    exact hnot_sq hint_pos
  have hF_prod : (fun z : Fin 2 → Torus 1 ↦ F (z 0 - z 1) * F (z 1 - z 0)) =
      fun z ↦ (F (z 0 - z 1)) ^ 2 := funext fun z ↦ by
    have hneg : z 1 - z 0 = -(z 0 - z 1) := by abel
    rw [hneg, hF_even, sq]
  have hF_prod_pt : ∀ z : Fin 2 → Torus 1,
      F (z 0 - z 1) * F (z 1 - z 0) = (F (z 0 - z 1)) ^ 2 := fun z ↦ congrFun hF_prod z
  have hlint_2 : ∫⁻ z : Fin 2 → Torus 1, ENNReal.ofReal (F (z 0 - z 1) * F (z 1 - z 0)) = ⊤ := by
    have hmp2 := (volume_preserving_finTwoArrow (Torus 1)).symm
    rw [← hmp2.lintegral_comp_emb
      (MeasurableEquiv.finTwoArrow (α := Torus 1)).symm.measurableEmbedding]
    have hmeas_2 : Measurable (fun p : Torus 1 × Torus 1 ↦
        ENNReal.ofReal (F (p.1 - p.2) * F (p.2 - p.1))) :=
      (((hF_meas.comp (measurable_fst.sub measurable_snd)).mul
        (hF_meas.comp (measurable_snd.sub measurable_fst))).ennreal_ofReal)
    have hcomp2 : (fun p : Torus 1 × Torus 1 ↦
        ENNReal.ofReal ((fun z : Fin 2 → Torus 1 ↦ F (z 0 - z 1) * F (z 1 - z 0))
          ((MeasurableEquiv.finTwoArrow (α := Torus 1)).symm p))) =
        fun p : Torus 1 × Torus 1 ↦ ENNReal.ofReal (F (p.1 - p.2) * F (p.2 - p.1)) := rfl
    rw [hcomp2, Measure.volume_eq_prod, lintegral_prod _ hmeas_2.aemeasurable]
    have hinner : ∀ x : Torus 1,
        (∫⁻ y : Torus 1, ENNReal.ofReal (F (x - y) * F (y - x))) = ⊤ := fun x ↦ by
      have heq_x : (fun y : Torus 1 ↦ ENNReal.ofReal (F (x - y) * F (y - x))) =
          fun y ↦ ENNReal.ofReal ((F (x - y)) ^ 2) := funext fun y ↦ by
        have hneg : y - x = -(x - y) := by abel
        rw [hneg, hF_even, sq]
      rw [heq_x, lintegral_sub_left_eq_self (fun u : Torus 1 ↦ ENNReal.ofReal ((F u) ^ 2)) x,
        show (fun u : Torus 1 ↦ ENNReal.ofReal ((F u) ^ 2)) =
          fun u : Torus 1 ↦ ENNReal.ofReal (F (0 - u) * F u) from
          funext fun u ↦ congrArg ENNReal.ofReal (hF_sq_pt u).symm]
      exact hlint_1
    simp_rw [hinner]
    simp
  have hnot_2 : ¬ Integrable (fun z : Fin 2 → Torus 1 ↦ F (z 0 - z 1) * F (z 1 - z 0))
      (volume : Measure (Fin 2 → Torus 1)) := by
    intro hint2
    have hfin := hint2.hasFiniteIntegral
    dsimp only [HasFiniteIntegral] at hfin
    have heq_norm : (∫⁻ z : Fin 2 → Torus 1, ‖F (z 0 - z 1) * F (z 1 - z 0)‖ₑ) =
        ∫⁻ z : Fin 2 → Torus 1, ENNReal.ofReal (F (z 0 - z 1) * F (z 1 - z 0)) := by
      refine lintegral_congr fun z ↦ ?_
      have hnn : 0 ≤ F (z 0 - z 1) * F (z 1 - z 0) := by
        rw [hF_prod_pt z]; exact sq_nonneg _
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
    rw [heq_norm, hlint_2] at hfin
    exact lt_irrefl ⊤ hfin
  exact ⟨hF_int, hnot_sq, hlint_1, hnot_2, hlint_2⟩

end Papers.arxiv_2009_11353
