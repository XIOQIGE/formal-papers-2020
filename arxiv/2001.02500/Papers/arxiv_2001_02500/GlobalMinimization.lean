module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos P. Bakas, Vagelis Plevris, Andreas
   Langousis, Savvas A. Chatzichristofis, "ITSO: A novel Inverse Transform Sampling-based
   Optimization algorithm for stochastic search", arXiv:2001.02500v3,
   https://arxiv.org/abs/2001.02500v3, DOI: https://doi.org/10.1007/s00477-021-02025-w. Original
   paper copyright (c) 2019-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_02500.Benchmarks
public import Papers.arxiv_2001_02500.Convergence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# End-to-End Multidimensional ITSO Global Minimization on Concrete Benchmarks

This module synthesizes under standard Lean axioms the inverse transform sampling kernel laws,
marginal expectations, elitist coordinate-wise and joint-coordinate optimization trajectories,
Short-ITSO elite-selection invariants, and cross-benchmark tenth-root performance metrics on
concrete multidimensional benchmark functions from Sections 1–5 and Appendix B of Bakas, Plevris,
Langousis, and Chatzichristofis, *ITSO: A novel Inverse Transform Sampling-based Optimization
algorithm for stochastic search* (`arXiv:2001.02500v3`).

## Main declarations

* `Papers.arxiv_2001_02500.normalizedKernelPdf_regularizedLinearKernel_eq_maxShiftKernel`,
  `Papers.arxiv_2001_02500.sliceGaussianMarginals`,
  `Papers.arxiv_2001_02500.sliceShiftedGaussianMarginals`,
  `Papers.arxiv_2001_02500.cyclicCoords`: normalization invariance of the regularized affine
  kernel onto `maxShiftKernel`, coordinate-slice Gaussian and minimum-shifted Gaussian probability
  measure families on `searchBox lb ub` for arbitrary continuous `n`-dimensional objectives, and
  the deterministic cyclic coordinate schedule on `Fin n`.
* `Papers.arxiv_2001_02500.rastriginCoord`,
  `Papers.arxiv_2001_02500.rastriginGaussianMarginals`,
  `Papers.arxiv_2001_02500.tendsto_rastriginGaussianMarginals_dirac`,
  `Papers.arxiv_2001_02500.tendsto_marginalExpectationVec_rastrigin`,
  `Papers.arxiv_2001_02500.tendsto_l1_quantile_rastrigin`,
  `Papers.arxiv_2001_02500.tendsto_itsoTrajectory_fRastrigin`,
  `Papers.arxiv_2001_02500.tendsto_itsoTrajectory_fRastrigin_dim10`,
  `Papers.arxiv_2001_02500.tendsto_itsoTrajectory_fRastrigin_dim20`: end-to-end multidimensional
  Dirac concentration, marginal expectation convergence, `L^1` quantile convergence, and elitist
  `itsoTrajectory` global minimization on `fRastrigin` across arbitrary dimension `n ≥ 1` with
  unconditional specializations in dimensions `10` and `20`.
* `Papers.arxiv_2001_02500.quarticGaussianMarginals`,
  `Papers.arxiv_2001_02500.tendsto_itsoTrajectory_fQuartic`: end-to-end Gaussian-kernel elitist
  `itsoTrajectory` convergence on the weighted quartic benchmark `fQuartic` to `constVec n 2`.
* `Papers.arxiv_2001_02500.x5ShiftedGaussianMarginals`,
  `Papers.arxiv_2001_02500.tendsto_shiftedGaussianProbMeasure_fX5_zero_ten`,
  `Papers.arxiv_2001_02500.tendsto_itsoTrajectory_fX5_shifted`,
  `Papers.arxiv_2001_02500.unshifted_vs_shifted_fX5_marginals`,
  `Papers.arxiv_2001_02500.argMinSet_negShiftedQuad_Icc_zero_six`,
  `Papers.arxiv_2001_02500.unshifted_vs_shifted_fX5_marginals_interior`,
  `Papers.arxiv_2001_02500.sinXShiftedGaussianMarginals`,
  `Papers.arxiv_2001_02500.tendsto_itsoTrajectory_fSinX_shifted`: minimum-shifted Gaussian kernel
  restoration of global convergence on the negative-minimum benchmarks `fX5` (minimum `-5` at
  `constVec n 5`, contrasted with unshifted concentration at `5 - √5` both on `[0, 5]` and on
  `[0, 6]` where `5` lies strictly in the interior `(0, 6)`) and `fSinX` (unique global minimizer
  `x_m` localized coordinatewise in `(-2.24, -2.2399)`).
* `Papers.arxiv_2001_02500.argMinSet_fGriewank_searchBox`,
  `Papers.arxiv_2001_02500.griewankSliceMarginals`,
  `Papers.arxiv_2001_02500.tendsto_jointItsoTrajectory_fGriewank`,
  `Papers.arxiv_2001_02500.tendsto_jointItsoTrajectory_fGriewank_dim20`,
  `Papers.arxiv_2001_02500.itsoTrajectory_bilinearTrapObjective_mem_trap`: global minimizer
  uniqueness on any search box containing `0` and end-to-end `jointItsoTrajectory` convergence on
  the non-separable product-cosine benchmark `fGriewank` (with unconditional `20`-dimensional
  instantiation), contrasted with absorbing invariance of the positive-measure sub-box `[0, 1/5]²`
  under single-coordinate elitist `itsoTrajectory` on `bilinearTrapObjective`.
* `Papers.arxiv_2001_02500.eliteCoordSamples_shortItsoTrajectory_ne_nil`,
  `Papers.arxiv_2001_02500.elite_eval_le_nonElite_eval`,
  `Papers.arxiv_2001_02500.tendsto_optimizationHistoryMetric_zero`: nonemptiness of Short-ITSO
  elite coordinate sample lists for `1 ≤ alpha`, evaluation dominance of sorted elite entries over
  dropped entries, and asymptotic convergence to `0` of the `1 / 10`-power cross-benchmark history
  metric `(∑ l, fNorm l k / m) ^ (1 / 10)`.

## Source correspondence

* Sections 1–3 (`main.tex`, lines 55–298, Algorithm 1, Theorem 1, Equations 1–16) synthesized with
  Appendix B (`main.tex`, lines 484–531, Equations 26–27, 29, 34–35):
  `normalizedKernelPdf_regularizedLinearKernel_eq_maxShiftKernel`,
  `sliceGaussianMarginals`, `sliceShiftedGaussianMarginals`,
  `tendsto_itsoTrajectory_fRastrigin`, `tendsto_itsoTrajectory_fQuartic`,
  `tendsto_itsoTrajectory_fX5_shifted`, `argMinSet_negShiftedQuad_Icc_zero_six`,
  `unshifted_vs_shifted_fX5_marginals_interior`, `tendsto_itsoTrajectory_fSinX_shifted`,
  `tendsto_jointItsoTrajectory_fGriewank`, `itsoTrajectory_bilinearTrapObjective_mem_trap`.
* Section 4, Algorithm 2 (`main.tex`, lines 336–366):
  `eliteCoordSamples_shortItsoTrajectory_ne_nil`, `elite_eval_le_nonElite_eval`.
* Section 5 (`main.tex`, lines 370–431, Equation 22, Table 1, dimensions `n = 10` and `n = 20`):
  `tendsto_itsoTrajectory_fRastrigin_dim10`, `tendsto_itsoTrajectory_fRastrigin_dim20`,
  `tendsto_jointItsoTrajectory_fGriewank_dim20`, `tendsto_optimizationHistoryMetric_zero`.

## Implementation notes

* Synthesizes on concrete `n`-dimensional Appendix B benchmarks and interior search boxes the
  structural repairs and counterexamples established in `SamplingKernels` and `Convergence`:
  (1) normalizing the regularized affine kernel of Equation 5 over `[lb, ub]` cancels its positive
  denominator identically onto `maxShiftKernel`
  (`normalizedKernelPdf_regularizedLinearKernel_eq_maxShiftKernel`), while on negative-minimum
  objectives `fX5` (Equation 34, minimum `-5`) and `fSinX` (Equation 35, univariate minimum
  `< -0.97`), shifting the Gaussian kernel by the slice minimum restores weak Dirac concentration
  and elitist `itsoTrajectory` convergence (`tendsto_itsoTrajectory_fX5_shifted`,
  `tendsto_itsoTrajectory_fSinX_shifted`), whereas the unshifted Gaussian kernel on `[0, 5]` and on
  `[0, 6]` (where `5 ∈ (0, 6)` is a strict interior minimizer,
  `argMinSet_negShiftedQuad_Icc_zero_six`) concentrates at `5 - √5` rather than `5`
  (`unshifted_vs_shifted_fX5_marginals`, `unshifted_vs_shifted_fX5_marginals_interior`); and
  (2) on non-separable continuous objectives, single-coordinate elitist updates remain trapped in
  the positive-measure sub-box `[0, 1/5]²` on `bilinearTrapObjective`
  (`itsoTrajectory_bilinearTrapObjective_mem_trap`), whereas joint-coordinate elitist updates
  converge globally to `0` on `fGriewank` (Equation 26) across all dimensions
  (`tendsto_jointItsoTrajectory_fGriewank`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2001_02500

/-! ### Section 1: Affine Kernel Normalization, Coordinate-Slice Marginals, and Cyclic Schedule -/

/-- For any positive regularized denominator `0 < fMax - fMin + e`, normalizing
`regularizedLinearKernel f fMin fMax e` over `[lb, ub]` cancels `fMax - fMin + e` identically and
yields the same density as `maxShiftKernel f fMax`. -/
theorem normalizedKernelPdf_regularizedLinearKernel_eq_maxShiftKernel
    {lb ub fMin fMax e : ℝ} {f : ℝ → ℝ} (hden : 0 < fMax - fMin + e) :
    normalizedKernelPdf lb ub (regularizedLinearKernel f fMin fMax e) =
      normalizedKernelPdf lb ub (maxShiftKernel f fMax) := by
  have hkern : regularizedLinearKernel f fMin fMax e =
      fun x ↦ maxShiftKernel f fMax x / (fMax - fMin + e) := by
    ext x
    rw [regularizedLinearKernel_eq_div f x hden.ne', maxShiftKernel_def]
  rw [hkern, normalizedKernelPdf_def, normalizedKernelPdf_def]
  congr 1
  ext x
  rw [intervalIntegral.integral_div, div_div_div_cancel_right₀ hden.ne']

/-- Coordinate-slice unshifted Gaussian kernel marginal family on `searchBox lb ub` obtained by
evaluating a continuous objective `f` along single-coordinate variations around `base`. -/
noncomputable def sliceGaussianMarginals {n : ℕ} (lb ub : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (base : EuclideanSpace ℝ (Fin n)) (g : ℕ → ℝ)
    (hlu : ∀ j, lb j < ub j) (hf_cont : Continuous f) (k : ℕ) (j : Fin n) :
    ProbabilityMeasure ℝ :=
  kernelGaussianProbMeasure (lb j) (ub j) (fun z ↦ f (updateCoord base j z)) g (hlu j)
    (hf_cont.comp (continuous_updateCoord base j)).continuousOn k

/-- Explicit formula for `sliceGaussianMarginals`. -/
theorem sliceGaussianMarginals_def {n : ℕ} (lb ub : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (base : EuclideanSpace ℝ (Fin n)) (g : ℕ → ℝ)
    (hlu : ∀ j, lb j < ub j) (hf_cont : Continuous f) (k : ℕ) (j : Fin n) :
    sliceGaussianMarginals lb ub f base g hlu hf_cont k j =
      kernelGaussianProbMeasure (lb j) (ub j) (fun z ↦ f (updateCoord base j z)) g (hlu j)
        (hf_cont.comp (continuous_updateCoord base j)).continuousOn k := by
  rfl

/-- Every coordinate law of `sliceGaussianMarginals` is supported on `[lb j, ub j]`. -/
theorem sliceGaussianMarginals_compl_Icc_eq_zero {n : ℕ} (lb ub : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (base : EuclideanSpace ℝ (Fin n)) (g : ℕ → ℝ)
    (hlu : ∀ j, lb j < ub j) (hf_cont : Continuous f) (k : ℕ) (j : Fin n) :
    (sliceGaussianMarginals lb ub f base g hlu hf_cont k j : Measure ℝ)
      (Set.Icc (lb j) (ub j))ᶜ = 0 := by
  rw [sliceGaussianMarginals_def]
  exact kernelGaussianProbMeasure_compl_Icc_eq_zero (lb j) (ub j) _ g (hlu j) _ k

/-- Coordinate-slice minimum-shifted Gaussian kernel marginal family on `searchBox lb ub` obtained
by shifting each univariate slice `z ↦ f (updateCoord base j z)` by `fMin j`. -/
noncomputable def sliceShiftedGaussianMarginals {n : ℕ} (lb ub : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (base : EuclideanSpace ℝ (Fin n)) (fMin : Fin n → ℝ)
    (g : ℕ → ℝ) (hlu : ∀ j, lb j < ub j) (hf_cont : Continuous f) (k : ℕ) (j : Fin n) :
    ProbabilityMeasure ℝ :=
  shiftedGaussianProbMeasure (lb j) (ub j) (fun z ↦ f (updateCoord base j z)) (fMin j) g (hlu j)
    (hf_cont.comp (continuous_updateCoord base j)).continuousOn k

/-- Explicit formula for `sliceShiftedGaussianMarginals`. -/
theorem sliceShiftedGaussianMarginals_def {n : ℕ} (lb ub : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (base : EuclideanSpace ℝ (Fin n)) (fMin : Fin n → ℝ)
    (g : ℕ → ℝ) (hlu : ∀ j, lb j < ub j) (hf_cont : Continuous f) (k : ℕ) (j : Fin n) :
    sliceShiftedGaussianMarginals lb ub f base fMin g hlu hf_cont k j =
      shiftedGaussianProbMeasure (lb j) (ub j) (fun z ↦ f (updateCoord base j z)) (fMin j) g
        (hlu j) (hf_cont.comp (continuous_updateCoord base j)).continuousOn k := by
  rfl

/-- Deterministic cyclic coordinate selection schedule `k ↦ k mod n` on `Fin n` for `n ≥ 1`. -/
def cyclicCoords (n : ℕ) [NeZero n] (k : ℕ) : Fin n :=
  ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩

/-- Explicit definition of `cyclicCoords`. -/
theorem cyclicCoords_def (n : ℕ) [NeZero n] (k : ℕ) :
    cyclicCoords n k = ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩ := by
  rfl

/-- Underlying natural-number index of `cyclicCoords n k`. -/
@[simp, grind =]
theorem val_cyclicCoords (n : ℕ) [NeZero n] (k : ℕ) :
    (cyclicCoords n k).1 = k % n := by
  rfl

/-- Under `cyclicCoords n`, every coordinate `j : Fin n` is visited infinitely often; if the
uniform level sequence stays inside `[η, 1 - η]`, this joint event occurs infinitely often. -/
theorem frequently_cyclicCoords_and_mem_Icc {n : ℕ} [NeZero n] {levels : ℕ → ℝ} {η : ℝ}
    (hlev : ∀ k, levels k ∈ Set.Icc η (1 - η)) (j : Fin n) :
    ∃ᶠ k in atTop, cyclicCoords n k = j ∧ levels k ∈ Set.Icc η (1 - η) := by
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨N * n + j.1, ?_, ?_, hlev _⟩
  · have hn : 1 ≤ n := NeZero.pos n
    calc N = N * 1 := (Nat.mul_one N).symm
      _ ≤ N * n := Nat.mul_le_mul_left N hn
      _ ≤ N * n + j.1 := Nat.le_add_right _ _
  · apply Fin.ext
    rw [val_cyclicCoords, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]

private theorem levels_mem_Ioo_of_mem_Icc {levels : ℕ → ℝ} {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hlev : ∀ k, levels k ∈ Set.Icc η (1 - η)) (k : ℕ) :
    levels k ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨lt_of_lt_of_le hη.1 (hlev k).1, lt_of_le_of_lt (hlev k).2 (by linarith [hη.1])⟩

/-! ### Section 2: End-to-End Separable Gaussian-Kernel ITSO Pipeline (`fRastrigin`, `fQuartic`) -/

/-- Univariate shifted Rastrigin coordinate component
`10 + (t + 7 / 10) ^ 2 - 10 * cos (2 * π * (t + 7 / 10) ^ 2)`. -/
noncomputable def rastriginCoord (t : ℝ) : ℝ :=
  10 + (t + 7 / 10) ^ 2 - 10 * Real.cos (2 * Real.pi * (t + 7 / 10) ^ 2)

/-- Explicit formula for `rastriginCoord`. -/
theorem rastriginCoord_def (t : ℝ) :
    rastriginCoord t = 10 + (t + 7 / 10) ^ 2 - 10 * Real.cos (2 * Real.pi * (t + 7 / 10) ^ 2) := by
  rfl

/-- Continuity of `rastriginCoord`. -/
theorem continuous_rastriginCoord : Continuous rastriginCoord := by
  unfold rastriginCoord
  fun_prop

/-- Additive separability of `fRastrigin` into univariate `rastriginCoord` terms. -/
theorem fRastrigin_eq_sum_rastriginCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    fRastrigin x = ∑ j : Fin n, rastriginCoord (x j) := by
  rw [fRastrigin_def, Finset.mul_sum]
  have h10n : 10 * (n : ℝ) = ∑ _ : Fin n, (10 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h10n, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rastriginCoord_def]

/-- `rastriginCoord` is nonnegative on all of `ℝ`. -/
theorem rastriginCoord_nonneg (t : ℝ) : 0 ≤ rastriginCoord t := by
  rw [rastriginCoord_def]
  linarith [Real.cos_le_one (2 * Real.pi * (t + 7 / 10) ^ 2), sq_nonneg (t + 7 / 10)]

/-- `rastriginCoord` vanishes at `-7 / 10`. -/
@[simp]
theorem rastriginCoord_neg_seven_tenths : rastriginCoord (-7 / 10) = 0 := by
  rw [rastriginCoord_def]
  norm_num

/-- `rastriginCoord t` is strictly positive for every `t ≠ -7 / 10`. -/
theorem rastriginCoord_pos_of_ne {t : ℝ} (ht : t ≠ -7 / 10) : 0 < rastriginCoord t := by
  rw [rastriginCoord_def]
  have hne : t + 7 / 10 ≠ 0 := by
    intro h0
    apply ht
    linarith
  have hsq : 0 < (t + 7 / 10) ^ 2 := sq_pos_of_ne_zero hne
  linarith [Real.cos_le_one (2 * Real.pi * (t + 7 / 10) ^ 2)]

/-- Canonical Gaussian kernel marginal family for `fRastrigin` on `[-5, 5]ⁿ`. -/
noncomputable def rastriginGaussianMarginals (n : ℕ) (g : ℕ → ℝ) (k : ℕ) (_ : Fin n) :
    ProbabilityMeasure ℝ :=
  kernelGaussianProbMeasure (-5) 5 rastriginCoord g (by norm_num)
    continuous_rastriginCoord.continuousOn k

/-- Explicit formula for `rastriginGaussianMarginals`. -/
theorem rastriginGaussianMarginals_def (n : ℕ) (g : ℕ → ℝ) (k : ℕ) (j : Fin n) :
    rastriginGaussianMarginals n g k j =
      kernelGaussianProbMeasure (-5) 5 rastriginCoord g (by norm_num)
        continuous_rastriginCoord.continuousOn k := by
  rfl

/-- Every coordinate law of `rastriginGaussianMarginals` is supported on `[-5, 5]`. -/
theorem rastriginGaussianMarginals_compl_Icc_eq_zero (n : ℕ) (g : ℕ → ℝ) (k : ℕ) (j : Fin n) :
    (rastriginGaussianMarginals n g k j : Measure ℝ) (Set.Icc (-5) 5)ᶜ = 0 := by
  rw [rastriginGaussianMarginals_def]
  exact kernelGaussianProbMeasure_compl_Icc_eq_zero (-5) 5 rastriginCoord g (by norm_num)
    continuous_rastriginCoord.continuousOn k

/-- Along coordinate slices around `constVec n (-7 / 10)`, `sliceGaussianMarginals` for
`fRastrigin` on `[-5, 5]ⁿ` coincides with `rastriginGaussianMarginals`. -/
theorem sliceGaussianMarginals_fRastrigin_eq (n : ℕ) (g : ℕ → ℝ) (k : ℕ) (j : Fin n) :
    sliceGaussianMarginals (fun _ ↦ -5) (fun _ ↦ 5) fRastrigin (constVec n (-7 / 10)) g
        (fun _ ↦ by norm_num) continuous_fRastrigin k j =
      rastriginGaussianMarginals n g k j := by
  rw [sliceGaussianMarginals_def, rastriginGaussianMarginals_def]
  have hfun : (fun z ↦ fRastrigin (updateCoord (constVec n (-7 / 10)) j z)) = rastriginCoord := by
    ext z
    rw [fRastrigin_eq_sum_rastriginCoord, Finset.sum_eq_single j]
    · rw [updateCoord_same]
    · intro i _ hij
      rw [updateCoord_of_ne _ _ hij, constVec_apply, rastriginCoord_neg_seven_tenths]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  simp only [hfun]

/-- For any cooling schedule `g k → +∞`, each coordinate of `rastriginGaussianMarginals` converges
weakly to `diracProbMeasure (-7 / 10)`. -/
theorem tendsto_rastriginGaussianMarginals_dirac {n : ℕ} {g : ℕ → ℝ}
    (hg : Tendsto g atTop atTop) (j : Fin n) :
    Tendsto (fun k ↦ rastriginGaussianMarginals n g k j) atTop
      (𝓝 (diracProbMeasure (-7 / 10))) := by
  simp_rw [rastriginGaussianMarginals_def]
  refine tendsto_kernelGaussianProbMeasure_dirac (by norm_num)
    continuous_rastriginCoord.continuousOn (by norm_num)
    (by rw [rastriginCoord_neg_seven_tenths]) (fun x _ hne ↦ ?_) hg
  rw [rastriginCoord_neg_seven_tenths]
  exact rastriginCoord_pos_of_ne hne

/-- For any cooling schedule `g k → +∞`, the multivariate marginal expectation vector of
`rastriginGaussianMarginals` converges to `constVec n (-7 / 10)`. -/
theorem tendsto_marginalExpectationVec_rastrigin {n : ℕ} {g : ℕ → ℝ}
    (hg : Tendsto g atTop atTop) :
    Tendsto (fun k ↦ marginalExpectationVec (rastriginGaussianMarginals n g k)) atTop
      (𝓝 (constVec n (-7 / 10))) := by
  refine tendsto_marginalExpectationVec_of_tendsto_dirac
    (lb := fun _ ↦ -5) (ub := fun _ ↦ 5)
    (fun k j ↦ rastriginGaussianMarginals_compl_Icc_eq_zero n g k j) fun j ↦ ?_
  rw [constVec_apply]
  exact tendsto_rastriginGaussianMarginals_dirac hg j

/-- For any cooling schedule `g k → +∞`, the `L^1` quantile distance of
`rastriginGaussianMarginals` to `-7 / 10` converges to `0` in every coordinate `j`. -/
theorem tendsto_l1_quantile_rastrigin {n : ℕ} {g : ℕ → ℝ}
    (hg : Tendsto g atTop atTop) (j : Fin n) :
    Tendsto
      (fun k ↦ ∫ y in (0 : ℝ)..1,
        |(rastriginGaussianMarginals n g k j : Measure ℝ).quantile y - (-7 / 10)|)
      atTop (𝓝 0) :=
  tendsto_l1_quantile_of_tendsto_dirac
    (fun k ↦ rastriginGaussianMarginals_compl_Icc_eq_zero n g k j)
    (tendsto_rastriginGaussianMarginals_dirac hg j)

/-- End-to-end multidimensional Rastrigin convergence: for any dimension `n ≥ 1`, any schedule
`g k → +∞`, any initial point `x0 ∈ [-5, 5]ⁿ`, and any uniform level sequence strictly separated
from `0` and `1`, the cyclic elitist `itsoTrajectory` on `fRastrigin` converges to the unique
global minimizer `constVec n (-7 / 10)` and drives `fRastrigin` to `0`. -/
theorem tendsto_itsoTrajectory_fRastrigin {n : ℕ} [NeZero n] {g : ℕ → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} {levels : ℕ → ℝ}
    (hg : Tendsto g atTop atTop)
    (hx0 : x0 ∈ searchBox (fun _ : Fin n ↦ -5) (fun _ ↦ 5))
    (hlev : ∃ η ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ k, levels k ∈ Set.Icc η (1 - η)) :
    Tendsto
        (itsoTrajectory fRastrigin (rastriginGaussianMarginals n g) x0 (cyclicCoords n) levels)
        atTop (𝓝 (constVec n (-7 / 10))) ∧
      Tendsto
        (fun k ↦ fRastrigin
          (itsoTrajectory fRastrigin (rastriginGaussianMarginals n g) x0 (cyclicCoords n)
            levels k))
        atTop (𝓝 0) := by
  rcases hlev with ⟨η, hη, hlev_Icc⟩
  have htraj : Tendsto
      (itsoTrajectory (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, rastriginCoord (x j))
        (rastriginGaussianMarginals n g) x0 (cyclicCoords n) levels)
      atTop (𝓝 (constVec n (-7 / 10))) := by
    refine tendsto_itsoTrajectory_of_separable (lb := fun _ ↦ -5) (ub := fun _ ↦ 5)
      hx0 (constVec_mem_searchBox fun _ ↦ by norm_num)
      (fun _ ↦ continuous_rastriginCoord.continuousOn)
      (fun j z _ hne ↦ ?_)
      (fun k j ↦ rastriginGaussianMarginals_compl_Icc_eq_zero n g k j)
      (levels_mem_Ioo_of_mem_Icc hη hlev_Icc)
      (fun j ↦ by
        rw [constVec_apply]
        exact tendsto_rastriginGaussianMarginals_dirac hg j)
      (fun j ↦ ⟨η, hη, frequently_cyclicCoords_and_mem_Icc hlev_Icc j⟩)
    rw [constVec_apply] at hne ⊢
    rw [rastriginCoord_neg_seven_tenths]
    exact rastriginCoord_pos_of_ne hne
  have hfeq : (fRastrigin (n := n)) = fun x ↦ ∑ j : Fin n, rastriginCoord (x j) :=
    funext fRastrigin_eq_sum_rastriginCoord
  rw [← hfeq] at htraj
  refine ⟨htraj, ?_⟩
  have hval := (continuous_fRastrigin.tendsto (constVec n (-7 / 10))).comp htraj
  rwa [fRastrigin_constVec] at hval

/-- Unconditional `10`-dimensional Rastrigin benchmark convergence from `x0 = 0` with linear
cooling `g k = k` and median quantile level `1 / 2`. -/
theorem tendsto_itsoTrajectory_fRastrigin_dim10 :
    Tendsto
        (itsoTrajectory fRastrigin (rastriginGaussianMarginals 10 (fun k : ℕ ↦ (k : ℝ)))
          0 (cyclicCoords 10) (fun _ ↦ 1 / 2))
        atTop (𝓝 (constVec 10 (-7 / 10))) ∧
      Tendsto
        (fun k ↦ fRastrigin
          (itsoTrajectory fRastrigin (rastriginGaussianMarginals 10 (fun k : ℕ ↦ (k : ℝ)))
            0 (cyclicCoords 10) (fun _ ↦ 1 / 2) k))
        atTop (𝓝 0) := by
  refine tendsto_itsoTrajectory_fRastrigin tendsto_natCast_atTop_atTop ?_
    ⟨1 / 4, by norm_num, fun _ ↦ by norm_num⟩
  rw [mem_searchBox_iff]
  intro j
  simp only [PiLp.zero_apply, Set.mem_Icc]
  norm_num

/-- Unconditional `20`-dimensional Rastrigin benchmark convergence from `x0 = 0` with linear
cooling `g k = k` and median quantile level `1 / 2`. -/
theorem tendsto_itsoTrajectory_fRastrigin_dim20 :
    Tendsto
        (itsoTrajectory fRastrigin (rastriginGaussianMarginals 20 (fun k : ℕ ↦ (k : ℝ)))
          0 (cyclicCoords 20) (fun _ ↦ 1 / 2))
        atTop (𝓝 (constVec 20 (-7 / 10))) ∧
      Tendsto
        (fun k ↦ fRastrigin
          (itsoTrajectory fRastrigin (rastriginGaussianMarginals 20 (fun k : ℕ ↦ (k : ℝ)))
            0 (cyclicCoords 20) (fun _ ↦ 1 / 2) k))
        atTop (𝓝 0) := by
  refine tendsto_itsoTrajectory_fRastrigin tendsto_natCast_atTop_atTop ?_
    ⟨1 / 4, by norm_num, fun _ ↦ by norm_num⟩
  rw [mem_searchBox_iff]
  intro j
  simp only [PiLp.zero_apply, Set.mem_Icc]
  norm_num

/-- Coordinate-weighted univariate quartic term `(j + 1) * (t - 2) ^ 4` of `fQuartic`. -/
def quarticCoord {n : ℕ} (j : Fin n) (t : ℝ) : ℝ :=
  ((j.1 : ℝ) + 1) * (t - 2) ^ 4

/-- Explicit formula for `quarticCoord`. -/
theorem quarticCoord_def {n : ℕ} (j : Fin n) (t : ℝ) :
    quarticCoord j t = ((j.1 : ℝ) + 1) * (t - 2) ^ 4 := by
  rfl

/-- Continuity of `quarticCoord j`. -/
theorem continuous_quarticCoord {n : ℕ} (j : Fin n) : Continuous (quarticCoord j) := by
  unfold quarticCoord
  fun_prop

/-- Canonical Gaussian kernel marginal family for `fQuartic` on `[-5, 5]ⁿ`. -/
noncomputable def quarticGaussianMarginals (n : ℕ) (g : ℕ → ℝ) (k : ℕ) (j : Fin n) :
    ProbabilityMeasure ℝ :=
  kernelGaussianProbMeasure (-5) 5 (quarticCoord j) g (by norm_num)
    (continuous_quarticCoord j).continuousOn k

/-- Explicit formula for `quarticGaussianMarginals`. -/
theorem quarticGaussianMarginals_def (n : ℕ) (g : ℕ → ℝ) (k : ℕ) (j : Fin n) :
    quarticGaussianMarginals n g k j =
      kernelGaussianProbMeasure (-5) 5 (quarticCoord j) g (by norm_num)
        (continuous_quarticCoord j).continuousOn k := by
  rfl

/-- End-to-end multidimensional Quartic convergence: for any dimension `n ≥ 1`, any schedule
`g k → +∞`, any initial point `x0 ∈ [-5, 5]ⁿ`, and any uniform level sequence strictly separated
from `0` and `1`, the cyclic elitist `itsoTrajectory` on `fQuartic` converges to `constVec n 2`
and drives `fQuartic` to `0`. -/
theorem tendsto_itsoTrajectory_fQuartic {n : ℕ} [NeZero n] {g : ℕ → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} {levels : ℕ → ℝ}
    (hg : Tendsto g atTop atTop)
    (hx0 : x0 ∈ searchBox (fun _ : Fin n ↦ -5) (fun _ ↦ 5))
    (hlev : ∃ η ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ k, levels k ∈ Set.Icc η (1 - η)) :
    Tendsto
        (itsoTrajectory fQuartic (quarticGaussianMarginals n g) x0 (cyclicCoords n) levels)
        atTop (𝓝 (constVec n 2)) ∧
      Tendsto
        (fun k ↦ fQuartic
          (itsoTrajectory fQuartic (quarticGaussianMarginals n g) x0 (cyclicCoords n) levels k))
        atTop (𝓝 0) := by
  rcases hlev with ⟨η, hη, hlev_Icc⟩
  have huniq_q : ∀ (j : Fin n) (z : ℝ), z ≠ 2 → quarticCoord j 2 < quarticCoord j z := by
    intro j z hne
    rw [quarticCoord_def, quarticCoord_def]
    have hw : 0 < (j.1 : ℝ) + 1 := by positivity
    have hsq : 0 < (z - 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hpow : 0 < (z - 2) ^ 4 := by
      have heq4 : (z - 2) ^ 4 = ((z - 2) ^ 2) ^ 2 := by ring
      rw [heq4]
      exact sq_pos_of_pos hsq
    have h0 : ((j.1 : ℝ) + 1) * (2 - 2) ^ 4 = 0 := by ring
    rw [h0]
    exact mul_pos hw hpow
  have htraj : Tendsto
      (itsoTrajectory (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, quarticCoord j (x j))
        (quarticGaussianMarginals n g) x0 (cyclicCoords n) levels)
      atTop (𝓝 (constVec n 2)) := by
    refine tendsto_itsoTrajectory_of_separable (lb := fun _ ↦ -5) (ub := fun _ ↦ 5)
      hx0 (constVec_mem_searchBox fun _ ↦ by norm_num)
      (fun j ↦ (continuous_quarticCoord j).continuousOn)
      (fun j z _ hne ↦ by
        rw [constVec_apply] at hne ⊢
        exact huniq_q j z hne)
      (fun k j ↦ kernelGaussianProbMeasure_compl_Icc_eq_zero (-5) 5 (quarticCoord j) g
        (by norm_num) (continuous_quarticCoord j).continuousOn k)
      (levels_mem_Ioo_of_mem_Icc hη hlev_Icc)
      (fun j ↦ by
        rw [constVec_apply]
        simp_rw [quarticGaussianMarginals_def]
        exact tendsto_kernelGaussianProbMeasure_dirac (by norm_num)
          (continuous_quarticCoord j).continuousOn (by norm_num)
          (by rw [quarticCoord_def]; norm_num) (fun z _ hne ↦ huniq_q j z hne) hg)
      (fun j ↦ ⟨η, hη, frequently_cyclicCoords_and_mem_Icc hlev_Icc j⟩)
  have hfeq : (fQuartic (n := n)) = fun x ↦ ∑ j : Fin n, quarticCoord j (x j) :=
    funext fQuartic_def
  rw [← hfeq] at htraj
  refine ⟨htraj, ?_⟩
  have hval := (continuous_fQuartic.tendsto (constVec n 2)).comp htraj
  rwa [fQuartic_constVec] at hval

/-! ### Section 3: Shifted-Gaussian Repair on Negative-Minimum Benchmarks (`fX5`, `fSinX`) -/

/-- Minimum-shifted Gaussian kernel marginal family for `fX5` on `[0, 10]ⁿ`, shifting the
coordinate slice `negShiftedQuad z = (z - 5) ^ 2 - 5` by its minimum value `-5`. -/
noncomputable def x5ShiftedGaussianMarginals (n : ℕ) (g : ℕ → ℝ) (k : ℕ) (_ : Fin n) :
    ProbabilityMeasure ℝ :=
  kernelGaussianProbMeasure 0 10 (fun z ↦ negShiftedQuad z - (-5)) g (by norm_num)
    (continuous_negShiftedQuad.sub continuous_const).continuousOn k

/-- Explicit formula for `x5ShiftedGaussianMarginals`. -/
theorem x5ShiftedGaussianMarginals_def (n : ℕ) (g : ℕ → ℝ) (k : ℕ) (j : Fin n) :
    x5ShiftedGaussianMarginals n g k j =
      kernelGaussianProbMeasure 0 10 (fun z ↦ negShiftedQuad z - (-5)) g (by norm_num)
        (continuous_negShiftedQuad.sub continuous_const).continuousOn k := by
  rfl

/-- Every coordinate law of `x5ShiftedGaussianMarginals` is supported on `[0, 10]`. -/
theorem x5ShiftedGaussianMarginals_compl_Icc_eq_zero (n : ℕ) (g : ℕ → ℝ) (k : ℕ) (j : Fin n) :
    (x5ShiftedGaussianMarginals n g k j : Measure ℝ) (Set.Icc 0 10)ᶜ = 0 := by
  rw [x5ShiftedGaussianMarginals_def]
  exact kernelGaussianProbMeasure_compl_Icc_eq_zero 0 10 _ g (by norm_num) _ k

/-- For any schedule `g k → +∞`, `x5ShiftedGaussianMarginals` converges weakly in every coordinate
to `diracProbMeasure 5`. -/
theorem tendsto_x5ShiftedGaussianMarginals_dirac {n : ℕ} {g : ℕ → ℝ}
    (hg : Tendsto g atTop atTop) (j : Fin n) :
    Tendsto (fun k ↦ x5ShiftedGaussianMarginals n g k j) atTop (𝓝 (diracProbMeasure 5)) := by
  simp_rw [x5ShiftedGaussianMarginals_def]
  refine tendsto_kernelGaussianProbMeasure_dirac (h := fun z ↦ negShiftedQuad z - (-5))
    (by norm_num) (continuous_negShiftedQuad.sub continuous_const).continuousOn (by norm_num)
    (by rw [negShiftedQuad_def]; norm_num) (fun z _ hne ↦ ?_) hg
  rw [negShiftedQuad_def, negShiftedQuad_def]
  have hpos : 0 < (z - 5) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  linarith

private theorem tendsto_shiftedGaussianProbMeasure_negShiftedQuad_five {lb ub : ℝ} {g : ℕ → ℝ}
    (hlu : lb < ub) (h5 : (5 : ℝ) ∈ Set.Icc lb ub) (hg : Tendsto g atTop atTop) :
    Tendsto
      (shiftedGaussianProbMeasure lb ub negShiftedQuad (-5) g hlu
        continuous_negShiftedQuad.continuousOn)
      atTop (𝓝 (diracProbMeasure 5)) := by
  have hf5 : negShiftedQuad 5 = -5 := by
    rw [negShiftedQuad_def]
    norm_num
  rw [← hf5]
  refine tendsto_shiftedGaussianProbMeasure_dirac hlu
    continuous_negShiftedQuad.continuousOn h5 (fun z _ hne ↦ ?_) hg
  rw [negShiftedQuad_def, negShiftedQuad_def]
  have hpos : 0 < (z - 5) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  linarith

/-- On `[0, 10]`, `shiftedGaussianProbMeasure` along the coordinate slice `negShiftedQuad`
(`(z - 5) ^ 2 - 5`) with `fMin = -5` converges weakly to `diracProbMeasure 5` whenever
`g k → +∞`. -/
theorem tendsto_shiftedGaussianProbMeasure_fX5_zero_ten {g : ℕ → ℝ}
    (hg : Tendsto g atTop atTop) :
    Tendsto
      (shiftedGaussianProbMeasure 0 10 negShiftedQuad (-5) g (by norm_num)
        continuous_negShiftedQuad.continuousOn)
      atTop (𝓝 (diracProbMeasure 5)) :=
  tendsto_shiftedGaussianProbMeasure_negShiftedQuad_five (by norm_num) (by norm_num) hg

/-- Sharp contrast on the negative-minimum coordinate slice `negShiftedQuad z = (z - 5) ^ 2 - 5`
over `[0, 5]`: shifting by `fMin = -5` via `shiftedGaussianProbMeasure` yields weak convergence to
`diracProbMeasure 5`, whereas the unshifted `kernelGaussianProbMeasure` converges weakly to
`diracProbMeasure (5 - √5)` and not to `diracProbMeasure 5`. -/
theorem unshifted_vs_shifted_fX5_marginals :
    Tendsto
        (shiftedGaussianProbMeasure 0 5 negShiftedQuad (-5) (fun k : ℕ ↦ (k : ℝ))
          (by norm_num) continuous_negShiftedQuad.continuousOn)
        atTop (𝓝 (diracProbMeasure 5)) ∧
      Tendsto
        (kernelGaussianProbMeasure 0 5 negShiftedQuad (fun k : ℕ ↦ (k : ℝ))
          (by norm_num) continuous_negShiftedQuad.continuousOn)
        atTop (𝓝 (diracProbMeasure (5 - Real.sqrt 5))) ∧
      ¬ Tendsto
        (kernelGaussianProbMeasure 0 5 negShiftedQuad (fun k : ℕ ↦ (k : ℝ))
          (by norm_num) continuous_negShiftedQuad.continuousOn)
        atTop (𝓝 (diracProbMeasure 5)) :=
  ⟨tendsto_shiftedGaussianProbMeasure_negShiftedQuad_five (by norm_num) (by norm_num)
      tendsto_natCast_atTop_atTop,
    tendsto_kernelGaussianProbMeasure_negShiftedQuad,
    not_tendsto_kernelGaussianProbMeasure_negShiftedQuad_dirac_five⟩

private theorem kernelGaussianProbMeasure_abs_eq (lb ub : ℝ) (h : ℝ → ℝ) (g : ℕ → ℝ)
    (hlu : lb < ub) (hh_cont : ContinuousOn h (Set.Icc lb ub)) :
    kernelGaussianProbMeasure lb ub h g hlu hh_cont =
      kernelGaussianProbMeasure lb ub (fun x ↦ |h x|) g hlu
        (continuous_abs.comp_continuousOn hh_cont) := by
  ext1 i
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_kernelGaussianProbMeasure, coe_kernelGaussianProbMeasure]
  have hkern : gaussianKernel h g i = gaussianKernel (fun x ↦ |h x|) g i := by
    ext x
    rw [gaussianKernel_def, gaussianKernel_def, sq_abs]
  rw [hkern]

/-- On `[0, 6]`, the unique global minimizer of `negShiftedQuad` is the strict interior point `5`
(with minimum value `-5`). -/
theorem argMinSet_negShiftedQuad_Icc_zero_six :
    argMinSet negShiftedQuad (Set.Icc 0 6) = {5} := by
  ext x
  rw [mem_argMinSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hmin⟩
    have hle : negShiftedQuad x ≤ negShiftedQuad 5 := hmin 5 (by norm_num)
    rw [negShiftedQuad_def, negShiftedQuad_def] at hle
    have hsq : (x - 5) ^ 2 ≤ 0 := by linarith
    have heq0 : x - 5 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    linarith
  · rintro rfl
    refine ⟨by norm_num, fun y _ ↦ ?_⟩
    rw [negShiftedQuad_def, negShiftedQuad_def]
    nlinarith [sq_nonneg (y - 5)]

/-- Strict-interior negative-minimum contrast on `[0, 6]` for `negShiftedQuad`: `5` lies in the
open interval `(0, 6)` and is the unique global minimizer on `[0, 6]`, shifting by `fMin = -5`
yields weak convergence to `diracProbMeasure 5`, whereas the unshifted `kernelGaussianProbMeasure`
converges weakly to `diracProbMeasure (5 - √5)` and not to `diracProbMeasure 5`. -/
theorem unshifted_vs_shifted_fX5_marginals_interior :
    (5 : ℝ) ∈ Set.Ioo 0 6 ∧
    argMinSet negShiftedQuad (Set.Icc 0 6) = {5} ∧
    Tendsto
      (shiftedGaussianProbMeasure 0 6 negShiftedQuad (-5) (fun k : ℕ ↦ (k : ℝ))
        (by norm_num) continuous_negShiftedQuad.continuousOn)
      atTop (𝓝 (diracProbMeasure 5)) ∧
    Tendsto
      (kernelGaussianProbMeasure 0 6 negShiftedQuad (fun k : ℕ ↦ (k : ℝ))
        (by norm_num) continuous_negShiftedQuad.continuousOn)
      atTop (𝓝 (diracProbMeasure (5 - Real.sqrt 5))) ∧
    ¬ Tendsto
      (kernelGaussianProbMeasure 0 6 negShiftedQuad (fun k : ℕ ↦ (k : ℝ))
        (by norm_num) continuous_negShiftedQuad.continuousOn)
      atTop (𝓝 (diracProbMeasure 5)) := by
  have hunshift : Tendsto
      (kernelGaussianProbMeasure 0 6 negShiftedQuad (fun k : ℕ ↦ (k : ℝ))
        (by norm_num) continuous_negShiftedQuad.continuousOn)
      atTop (𝓝 (diracProbMeasure (5 - Real.sqrt 5))) := by
    rw [kernelGaussianProbMeasure_abs_eq]
    have hsqrt_le : Real.sqrt 5 ≤ 5 := Real.sqrt_le_iff.mpr (by norm_num)
    have hx0_mem : 5 - Real.sqrt 5 ∈ Set.Icc (0 : ℝ) 6 :=
      ⟨by linarith, by linarith [Real.sqrt_nonneg 5]⟩
    have hx0_val : |negShiftedQuad (5 - Real.sqrt 5)| = 0 := by
      rw [abs_eq_zero, negShiftedQuad_def]
      have hsq : (5 - Real.sqrt 5 - 5) ^ 2 = 5 := by
        calc (5 - Real.sqrt 5 - 5) ^ 2 = (Real.sqrt 5) ^ 2 := by ring
          _ = 5 := Real.sq_sqrt (by norm_num)
      linarith
    refine tendsto_kernelGaussianProbMeasure_dirac (h := fun x ↦ |negShiftedQuad x|) (by norm_num)
      (continuous_abs.comp_continuousOn continuous_negShiftedQuad.continuousOn) hx0_mem
      (by rw [hx0_val]) (fun x hx hne ↦ ?_) tendsto_natCast_atTop_atTop
    rw [hx0_val, abs_pos]
    intro hzero
    rw [negShiftedQuad_def] at hzero
    rcases le_or_gt x 5 with hx5 | hx5
    · have h5x_nn : 0 ≤ 5 - x := sub_nonneg.mpr hx5
      have hsq5 : 5 = (5 - x) ^ 2 := by linarith [show (5 - x) ^ 2 = (x - 5) ^ 2 by ring]
      have hsqrt_eq : Real.sqrt 5 = 5 - x :=
        (Real.sqrt_eq_iff_eq_sq (by norm_num) h5x_nn).mpr hsq5
      exact hne (by linarith)
    · have hsq_le : (x - 5) ^ 2 ≤ 1 := by nlinarith [hx.2]
      linarith
  refine ⟨by norm_num, argMinSet_negShiftedQuad_Icc_zero_six,
    tendsto_shiftedGaussianProbMeasure_negShiftedQuad_five (by norm_num) (by norm_num)
      tendsto_natCast_atTop_atTop,
    hunshift, fun h5 ↦ ?_⟩
  have heq := tendsto_nhds_unique hunshift h5
  have hmeas : (diracProbMeasure (5 - Real.sqrt 5) : Measure ℝ) {(5 : ℝ)} =
      (diracProbMeasure 5 : Measure ℝ) {(5 : ℝ)} := by rw [heq]
  have hne : 5 - Real.sqrt 5 ≠ (5 : ℝ) := by
    have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  simp [Measure.dirac_apply' _ (measurableSet_singleton (5 : ℝ)), Set.mem_singleton_iff,
    hne] at hmeas

/-- End-to-end multidimensional `fX5` convergence with shifted Gaussian marginals: for any
dimension `n ≥ 1`, any `g k → +∞`, any `x0 ∈ [0, 10]ⁿ`, and any interior level sequence bounded
away from `0` and `1`, `itsoTrajectory fX5` converges to `constVec n 5` with objective limit
`-5`. -/
theorem tendsto_itsoTrajectory_fX5_shifted {n : ℕ} [NeZero n] {g : ℕ → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} {levels : ℕ → ℝ}
    (hg : Tendsto g atTop atTop)
    (hx0 : x0 ∈ searchBox (fun _ : Fin n ↦ 0) (fun _ ↦ 10))
    (hlev : ∃ η ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ k, levels k ∈ Set.Icc η (1 - η)) :
    Tendsto
        (itsoTrajectory fX5 (x5ShiftedGaussianMarginals n g) x0 (cyclicCoords n) levels)
        atTop (𝓝 (constVec n 5)) ∧
      Tendsto
        (fun k ↦ fX5
          (itsoTrajectory fX5 (x5ShiftedGaussianMarginals n g) x0 (cyclicCoords n) levels k))
        atTop (𝓝 (-5)) := by
  rcases hlev with ⟨η, hη, hlev_Icc⟩
  let fCoord : Fin n → ℝ → ℝ := fun j t ↦ if j = 0 then (t - 5) ^ 2 - 5 else (t - 5) ^ 2
  have hf_eq : (fX5 (n := n)) = fun x ↦ ∑ j : Fin n, fCoord j (x j) := by
    ext x
    rw [fX5_def]
    have h0_mem : (0 : Fin n) ∈ Finset.univ := Finset.mem_univ 0
    rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h0_mem]
    have h0_eq : fCoord 0 (x 0) = (x 0 - 5) ^ 2 - 5 := by simp [fCoord]
    have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin n), fCoord j (x j) =
        ∑ j ∈ Finset.univ.erase (0 : Fin n), (x j - 5) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ne : j ≠ 0 := Finset.ne_of_mem_erase hj
      simp [fCoord, hj_ne]
    rw [h0_eq, hrest]
    ring
  have htraj : Tendsto
      (itsoTrajectory (fun x ↦ ∑ j : Fin n, fCoord j (x j))
        (x5ShiftedGaussianMarginals n g) x0 (cyclicCoords n) levels)
      atTop (𝓝 (constVec n 5)) := by
    refine tendsto_itsoTrajectory_of_separable (lb := fun _ ↦ 0) (ub := fun _ ↦ 10)
      hx0 (constVec_mem_searchBox fun _ ↦ by norm_num)
      (fun j ↦ ?_)
      (fun j z _ hne ↦ ?_)
      (fun k j ↦ x5ShiftedGaussianMarginals_compl_Icc_eq_zero n g k j)
      (levels_mem_Ioo_of_mem_Icc hη hlev_Icc)
      (fun j ↦ by
        rw [constVec_apply]
        exact tendsto_x5ShiftedGaussianMarginals_dirac hg j)
      (fun j ↦ ⟨η, hη, frequently_cyclicCoords_and_mem_Icc hlev_Icc j⟩)
    · dsimp [fCoord]
      split_ifs <;> fun_prop
    · rw [constVec_apply] at hne ⊢
      have hpos : 0 < (z - 5) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      dsimp [fCoord]
      split_ifs <;> linarith
  rw [← hf_eq] at htraj
  refine ⟨htraj, ?_⟩
  have hval := (continuous_fX5.tendsto (constVec n 5)).comp htraj
  rwa [fX5_constVec] at hval

/-- Continuity of `fig2Objective` on `ℝ`. -/
theorem continuous_fig2Objective_real : Continuous fig2Objective := by
  have heq : fig2Objective = fun t : ℝ ↦ Real.sin (t + 7 / 10) + (t + 7 / 10) ^ 2 / 100 :=
    funext fig2Objective_def
  rw [heq]
  fun_prop

/-- At the global minimizer `t_m` of `fig2Objective`, the minimum value satisfies
`fig2Objective t_m < -0.97 < 0`. -/
theorem fig2Objective_lt_neg_ninetySeven_hundredths {t_m : ℝ}
    (htm : t_m ∈ argMinSet fig2Objective Set.univ) :
    fig2Objective t_m < -0.97 := by
  have hle : fig2Objective t_m ≤ fig2Objective (-Real.pi / 2 - 7 / 10) :=
    (mem_argMinSet_iff.mp htm).2 (-Real.pi / 2 - 7 / 10) (Set.mem_univ _)
  have hval : fig2Objective (-Real.pi / 2 - 7 / 10) = -1 + Real.pi ^ 2 / 400 := by
    rw [fig2Objective_def]
    have harg : -Real.pi / 2 - 7 / 10 + 7 / 10 = -(Real.pi / 2) := by ring
    rw [harg, Real.sin_neg, Real.sin_pi_div_two]
    ring
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsq : Real.pi ^ 2 < 3.15 ^ 2 := pow_lt_pow_left₀ hpi_lt hpi_pos.le (by norm_num : 2 ≠ 0)
  linarith

/-- Minimum-shifted Gaussian kernel marginal family for `fSinX` on `[-5, 5]ⁿ`, shifting
`fig2Objective` by its global minimum value `fig2Objective t_m`. -/
noncomputable def sinXShiftedGaussianMarginals (n : ℕ) (t_m : ℝ) (g : ℕ → ℝ) (k : ℕ)
    (_ : Fin n) : ProbabilityMeasure ℝ :=
  kernelGaussianProbMeasure (-5) 5 (fun z ↦ fig2Objective z - fig2Objective t_m) g (by norm_num)
    (continuous_fig2Objective_real.sub continuous_const).continuousOn k

/-- Explicit formula for `sinXShiftedGaussianMarginals`. -/
theorem sinXShiftedGaussianMarginals_def (n : ℕ) (t_m : ℝ) (g : ℕ → ℝ) (k : ℕ) (j : Fin n) :
    sinXShiftedGaussianMarginals n t_m g k j =
      kernelGaussianProbMeasure (-5) 5 (fun z ↦ fig2Objective z - fig2Objective t_m) g
        (by norm_num) (continuous_fig2Objective_real.sub continuous_const).continuousOn k := by
  rfl

/-- Every coordinate law of `sinXShiftedGaussianMarginals` is supported on `[-5, 5]`. -/
theorem sinXShiftedGaussianMarginals_compl_Icc_eq_zero (n : ℕ) (t_m : ℝ) (g : ℕ → ℝ) (k : ℕ)
    (j : Fin n) :
    (sinXShiftedGaussianMarginals n t_m g k j : Measure ℝ) (Set.Icc (-5) 5)ᶜ = 0 := by
  rw [sinXShiftedGaussianMarginals_def]
  exact kernelGaussianProbMeasure_compl_Icc_eq_zero (-5) 5 _ g (by norm_num) _ k

/-- End-to-end multidimensional `fSinX` convergence: on `[-5, 5]ⁿ` for any `n ≥ 1`, `g k → +∞`,
and interior uniform levels bounded away from `0` and `1`, `itsoTrajectory fSinX` driven by
`sinXShiftedGaussianMarginals` (and weak marginal concentration via `shiftedGaussianProbMeasure`)
converges from `x0 = 0` to the unique global minimizer `x_m` of `fSinX` whose coordinates all lie
strictly in `(-2.24, -2.2399)`. -/
theorem tendsto_itsoTrajectory_fSinX_shifted {n : ℕ} [NeZero n] {g : ℕ → ℝ} {levels : ℕ → ℝ}
    (hg : Tendsto g atTop atTop)
    (hlev : ∃ η ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ k, levels k ∈ Set.Icc η (1 - η)) :
    ∃ x_m : EuclideanSpace ℝ (Fin n),
      argMinSet (fSinX (n := n)) Set.univ = {x_m} ∧
      (∀ j : Fin n, x_m j ∈ Set.Ioo (-2.24) (-2.2399)) ∧
      fSinX x_m < (-0.97 : ℝ) * (n : ℝ) ∧
      Tendsto
        (shiftedGaussianProbMeasure (-5) 5 fig2Objective (fig2Objective (x_m 0)) g
          (by norm_num) continuous_fig2Objective_real.continuousOn)
        atTop (𝓝 (diracProbMeasure (x_m 0))) ∧
      Tendsto
        (itsoTrajectory fSinX (sinXShiftedGaussianMarginals n (x_m 0) g) 0 (cyclicCoords n)
          levels)
        atTop (𝓝 x_m) := by
  rcases hlev with ⟨η, hη, hlev_Icc⟩
  obtain ⟨t_m, htm, htm_uniq⟩ := existsUnique_mem_argMinSet_fig2Objective_univ
  let x_m : EuclideanSpace ℝ (Fin n) := constVec n t_m
  have hxm_arg : argMinSet (fSinX (n := n)) Set.univ = {x_m} := by
    ext y
    rw [Set.mem_singleton_iff, mem_argMinSet_fSinX_univ_iff]
    constructor
    · intro hy
      ext j
      rw [constVec_apply]
      exact htm_uniq (y j) (hy j)
    · rintro rfl j
      simpa [x_m] using htm
  have htm_Ioo : t_m ∈ Set.Ioo (-2.24) (-2.2399) :=
    mem_Ioo_of_mem_argMinSet_fig2Objective_univ t_m htm
  have htm_Icc : t_m ∈ Set.Icc (-5 : ℝ) 5 :=
    ⟨by linarith [htm_Ioo.1], by linarith [htm_Ioo.2]⟩
  have htm_strict : ∀ z ∈ Set.Icc (-5 : ℝ) 5, z ≠ t_m → fig2Objective t_m < fig2Objective z := by
    intro z _ hne
    have hle := (mem_argMinSet_iff.mp htm).2 z (Set.mem_univ z)
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    refine htm_uniq z (mem_argMinSet_iff.mpr ⟨Set.mem_univ z, fun u _ ↦ ?_⟩)
    exact heq.symm.le.trans ((mem_argMinSet_iff.mp htm).2 u (Set.mem_univ u))
  have hx0_box : (0 : EuclideanSpace ℝ (Fin n)) ∈ searchBox (fun _ : Fin n ↦ -5) (fun _ ↦ 5) := by
    rw [mem_searchBox_iff]
    intro j
    simp only [PiLp.zero_apply, Set.mem_Icc]
    norm_num
  have htraj : Tendsto
      (itsoTrajectory (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, fig2Objective (x j))
        (sinXShiftedGaussianMarginals n t_m g) 0 (cyclicCoords n) levels)
      atTop (𝓝 x_m) := by
    refine tendsto_itsoTrajectory_of_separable (lb := fun _ ↦ -5) (ub := fun _ ↦ 5)
      hx0_box (constVec_mem_searchBox fun _ ↦ htm_Icc)
      (fun _ ↦ continuous_fig2Objective_real.continuousOn)
      (fun j z hz hne ↦ by
        rw [constVec_apply] at hne ⊢
        exact htm_strict z hz hne)
      (fun k j ↦ sinXShiftedGaussianMarginals_compl_Icc_eq_zero n t_m g k j)
      (levels_mem_Ioo_of_mem_Icc hη hlev_Icc)
      (fun j ↦ by
        rw [constVec_apply]
        simp_rw [sinXShiftedGaussianMarginals_def]
        refine tendsto_kernelGaussianProbMeasure_dirac
          (h := fun z ↦ fig2Objective z - fig2Objective t_m) (by norm_num)
          (continuous_fig2Objective_real.sub continuous_const).continuousOn htm_Icc (by simp)
          (fun z hz hne ↦ ?_) hg
        linarith [htm_strict z hz hne])
      (fun j ↦ ⟨η, hη, frequently_cyclicCoords_and_mem_Icc hlev_Icc j⟩)
  have hfeq : (fSinX (n := n)) = fun x ↦ ∑ j : Fin n, fig2Objective (x j) := funext fSinX_def
  rw [← hfeq] at htraj
  have hxm0 : x_m 0 = t_m := constVec_apply n t_m 0
  have hval_lt : fSinX x_m < (-0.97 : ℝ) * (n : ℝ) := by
    have hxm_mem : x_m ∈ argMinSet (fSinX (n := n)) Set.univ := by simp [hxm_arg]
    rw [fSinX_eq_of_mem_argMinSet_univ hxm_mem htm]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hlt := fig2Objective_lt_neg_ninetySeven_hundredths htm
    nlinarith
  have hshift_lim : Tendsto
      (shiftedGaussianProbMeasure (-5) 5 fig2Objective (fig2Objective t_m) g
        (by norm_num) continuous_fig2Objective_real.continuousOn)
      atTop (𝓝 (diracProbMeasure t_m)) :=
    tendsto_shiftedGaussianProbMeasure_dirac (by norm_num)
      continuous_fig2Objective_real.continuousOn htm_Icc htm_strict hg
  refine ⟨x_m, hxm_arg, fun j ↦ by simpa [x_m] using htm_Ioo, hval_lt, ?_, ?_⟩
  · rwa [hxm0]
  · rwa [hxm0]

/-! ### Section 4: Non-Separable Multimodal Benchmark (`fGriewank`) via Joint-Coordinate ITSO -/

/-- On any hyperrectangular search box `searchBox lb ub` containing the origin `0`, the unique
global minimizer of the non-separable benchmark `fGriewank` is `0`. -/
theorem argMinSet_fGriewank_searchBox {n : ℕ} {lb ub : Fin n → ℝ}
    (h0 : ∀ j, (0 : ℝ) ∈ Set.Icc (lb j) (ub j)) :
    argMinSet fGriewank (searchBox lb ub) = {0} := by
  have h0_box : (0 : EuclideanSpace ℝ (Fin n)) ∈ searchBox lb ub := by
    rw [mem_searchBox_iff]
    intro j
    simpa using h0 j
  ext x
  rw [mem_argMinSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hmin⟩
    have hle0 : fGriewank x ≤ 0 := (hmin 0 h0_box).trans_eq fGriewank_zero
    have hx_univ : x ∈ argMinSet fGriewank Set.univ :=
      mem_argMinSet_iff.mpr ⟨Set.mem_univ x, fun y _ ↦ hle0.trans (fGriewank_nonneg y)⟩
    rwa [argMinSet_fGriewank_univ, Set.mem_singleton_iff] at hx_univ
  · rintro rfl
    exact ⟨h0_box, fun y _ ↦ fGriewank_zero.trans_le (fGriewank_nonneg y)⟩

/-- Along coordinate `j` through the origin `0`, `fGriewank (updateCoord 0 j z)` reduces to
`1 + z ^ 2 / 4000 - cos (z / √(j + 1))`. -/
theorem fGriewank_updateCoord_zero {n : ℕ} (j : Fin n) (z : ℝ) :
    fGriewank (updateCoord (0 : EuclideanSpace ℝ (Fin n)) j z) =
      1 + z ^ 2 / 4000 - Real.cos (z / Real.sqrt ((j.1 : ℝ) + 1)) := by
  rw [fGriewank_def]
  have hsum : ∑ i : Fin n, updateCoord (0 : EuclideanSpace ℝ (Fin n)) j z i ^ 2 = z ^ 2 := by
    rw [Finset.sum_eq_single j]
    · rw [updateCoord_same]
    · intro i _ hij
      rw [updateCoord_of_ne _ _ hij, PiLp.zero_apply, sq, mul_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have hprod : ∏ i : Fin n,
      Real.cos (updateCoord (0 : EuclideanSpace ℝ (Fin n)) j z i / Real.sqrt ((i.1 : ℝ) + 1)) =
        Real.cos (z / Real.sqrt ((j.1 : ℝ) + 1)) := by
    rw [Finset.prod_eq_single j]
    · rw [updateCoord_same]
    · intro i _ hij
      rw [updateCoord_of_ne _ _ hij, PiLp.zero_apply, zero_div, Real.cos_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  rw [hsum, hprod]
  ring

/-- Coordinate-slice Gaussian marginal family for `fGriewank` on `[-10, 10]ⁿ` around `0`. -/
noncomputable def griewankSliceMarginals (n : ℕ) (g : ℕ → ℝ) (k : ℕ) (j : Fin n) :
    ProbabilityMeasure ℝ :=
  sliceGaussianMarginals (fun _ : Fin n ↦ -10) (fun _ ↦ 10) fGriewank 0 g
    (fun _ ↦ by norm_num) continuous_fGriewank k j

/-- Explicit formula for `griewankSliceMarginals`. -/
theorem griewankSliceMarginals_def (n : ℕ) (g : ℕ → ℝ) (k : ℕ) (j : Fin n) :
    griewankSliceMarginals n g k j =
      sliceGaussianMarginals (fun _ : Fin n ↦ -10) (fun _ ↦ 10) fGriewank 0 g
        (fun _ ↦ by norm_num) continuous_fGriewank k j := by
  rfl

/-- For any cooling schedule `g k → +∞`, each coordinate of `griewankSliceMarginals` converges
weakly to `diracProbMeasure 0`. -/
theorem tendsto_griewankSliceMarginals_dirac {n : ℕ} {g : ℕ → ℝ}
    (hg : Tendsto g atTop atTop) (j : Fin n) :
    Tendsto (fun k ↦ griewankSliceMarginals n g k j) atTop (𝓝 (diracProbMeasure 0)) := by
  simp_rw [griewankSliceMarginals_def, sliceGaussianMarginals_def]
  refine tendsto_kernelGaussianProbMeasure_dirac (by norm_num) _ (by norm_num)
    (by rw [fGriewank_updateCoord_zero]; norm_num) (fun z _ hne ↦ ?_) hg
  rw [fGriewank_updateCoord_zero, fGriewank_updateCoord_zero]
  have h0 : 1 + (0 : ℝ) ^ 2 / 4000 - Real.cos (0 / Real.sqrt ((j.1 : ℝ) + 1)) = 0 := by norm_num
  rw [h0]
  have hsq : 0 < z ^ 2 / 4000 := div_pos (sq_pos_of_ne_zero hne) (by norm_num)
  linarith [Real.cos_le_one (z / Real.sqrt ((j.1 : ℝ) + 1))]

/-- End-to-end convergence on the non-separable multimodal Griewank benchmark: for any dimension
`n`, any `g k → +∞`, any initial point `x0 ∈ [-10, 10]ⁿ`, and any uniform level array sequence
uniformly bounded away from `0` and `1`, `jointItsoTrajectory fGriewank` converges to `0` and
drives `fGriewank` to `0`. -/
theorem tendsto_jointItsoTrajectory_fGriewank {n : ℕ} {g : ℕ → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} {levels : ℕ → Fin n → ℝ}
    (hg : Tendsto g atTop atTop)
    (hx0 : x0 ∈ searchBox (fun _ : Fin n ↦ -10) (fun _ ↦ 10))
    (hlev : ∃ η ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ k j, levels k j ∈ Set.Icc η (1 - η)) :
    Tendsto
        (jointItsoTrajectory fGriewank (griewankSliceMarginals n g) x0 levels)
        atTop (𝓝 0) ∧
      Tendsto
        (fun k ↦ fGriewank
          (jointItsoTrajectory fGriewank (griewankSliceMarginals n g) x0 levels k))
        atTop (𝓝 0) := by
  rcases hlev with ⟨η, hη, hlev_Icc⟩
  have htraj : Tendsto
      (jointItsoTrajectory fGriewank (griewankSliceMarginals n g) x0 levels)
      atTop (𝓝 0) := by
    refine tendsto_jointItsoTrajectory (lb := fun _ ↦ -10) (ub := fun _ ↦ 10)
      hx0 continuous_fGriewank.continuousOn
      (argMinSet_fGriewank_searchBox fun _ ↦ by norm_num)
      (fun k j ↦ sliceGaussianMarginals_compl_Icc_eq_zero _ _ fGriewank 0 g
        (fun _ ↦ by norm_num) continuous_fGriewank k j)
      (fun k j ↦ ⟨lt_of_lt_of_le hη.1 (hlev_Icc k j).1,
        lt_of_le_of_lt (hlev_Icc k j).2 (by linarith [hη.1])⟩)
      (fun j ↦ by
        rw [PiLp.zero_apply]
        exact tendsto_griewankSliceMarginals_dirac hg j)
      ⟨η, hη, Frequently.of_forall fun k j ↦ hlev_Icc k j⟩
  refine ⟨htraj, ?_⟩
  have hval := (continuous_fGriewank.tendsto (0 : EuclideanSpace ℝ (Fin n))).comp htraj
  rwa [fGriewank_zero] at hval

/-- Unconditional `20`-dimensional Griewank benchmark convergence via `jointItsoTrajectory`
starting from `constVec 20 5` with linear cooling `g k = k` and median levels `1 / 2`. -/
theorem tendsto_jointItsoTrajectory_fGriewank_dim20 :
    Tendsto
        (jointItsoTrajectory fGriewank (griewankSliceMarginals 20 (fun k : ℕ ↦ (k : ℝ)))
          (constVec 20 5) (fun _ _ ↦ 1 / 2))
        atTop (𝓝 0) ∧
      Tendsto
        (fun k ↦ fGriewank
          (jointItsoTrajectory fGriewank (griewankSliceMarginals 20 (fun k : ℕ ↦ (k : ℝ)))
            (constVec 20 5) (fun _ _ ↦ 1 / 2) k))
        atTop (𝓝 0) := by
  exact tendsto_jointItsoTrajectory_fGriewank tendsto_natCast_atTop_atTop
    (constVec_mem_searchBox fun _ ↦ by norm_num)
    ⟨1 / 4, by norm_num, fun _ _ ↦ by norm_num⟩

/-- On `[0, 1]²`, the positive-measure sub-box `searchBox (fun _ ↦ 0) (fun _ ↦ 1 / 5)` (which
contains strict interior points such as `constVec 2 (1 / 10)`) is an absorbing trap for
single-coordinate elitist `itsoTrajectory` on `bilinearTrapObjective`: every iterate initialized in
`[0, 1 / 5]²` remains in `[0, 1 / 5]²` and fails to converge to the unique global minimizer
`constVec 2 1`. -/
theorem itsoTrajectory_bilinearTrapObjective_mem_trap
    {μ : ℕ → Fin 2 → ProbabilityMeasure ℝ} {x0 : EuclideanSpace ℝ (Fin 2)}
    {coords : ℕ → Fin 2} {levels : ℕ → ℝ}
    (hx0 : x0 ∈ searchBox (fun _ : Fin 2 ↦ 0) (fun _ ↦ 1 / 5))
    (hsupp : ∀ k j, (μ k j : Measure ℝ) (Set.Icc 0 1)ᶜ = 0)
    (hlev : ∀ k, levels k ∈ Set.Ioo 0 1) :
    (∀ k, itsoTrajectory bilinearTrapObjective μ x0 coords levels k ∈
      searchBox (fun _ : Fin 2 ↦ 0) (fun _ ↦ 1 / 5)) ∧
    ¬ Tendsto (itsoTrajectory bilinearTrapObjective μ x0 coords levels)
        atTop (𝓝 (constVec 2 1)) := by
  have hstep : ∀ (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) (q : ℝ),
      x ∈ searchBox (fun _ : Fin 2 ↦ 0) (fun _ ↦ 1 / 5) → 0 ≤ q →
        bilinearTrapObjective (updateCoord x j q) ≤ bilinearTrapObjective x →
          updateCoord x j q ∈ searchBox (fun _ : Fin 2 ↦ 0) (fun _ ↦ 1 / 5) := by
    intro x j q hx hq0 hacc
    refine updateCoord_mem_searchBox hx ⟨hq0, ?_⟩
    have hx0_mem := mem_searchBox_iff.mp hx 0
    have hx1_mem := mem_searchBox_iff.mp hx 1
    by_cases hj : j = 0
    · subst hj
      rw [bilinearTrapObjective_def, bilinearTrapObjective_def, updateCoord_same,
        updateCoord_of_ne x q (by decide : (1 : Fin 2) ≠ 0)] at hacc
      have hfac : (q - x 0) * (1 - 4 * x 1) ≤ 0 := by linarith
      have hpos : 0 < 1 - 4 * x 1 := by linarith [hx1_mem.2]
      have hq_le : q - x 0 ≤ 0 := nonpos_of_mul_nonpos_left hfac hpos
      linarith [hx0_mem.2]
    · have hj1 : j = 1 := by omega
      subst hj1
      rw [bilinearTrapObjective_def, bilinearTrapObjective_def, updateCoord_same,
        updateCoord_of_ne x q (by decide : (0 : Fin 2) ≠ 1)] at hacc
      have hfac : (q - x 1) * (1 - 4 * x 0) ≤ 0 := by linarith
      have hpos : 0 < 1 - 4 * x 0 := by linarith [hx0_mem.2]
      have hq_le : q - x 1 ≤ 0 := nonpos_of_mul_nonpos_left hfac hpos
      linarith [hx1_mem.2]
  have htrap : ∀ k, itsoTrajectory bilinearTrapObjective μ x0 coords levels k ∈
      searchBox (fun _ : Fin 2 ↦ 0) (fun _ ↦ 1 / 5) := by
    intro k
    induction k with
    | zero =>
      rw [itsoTrajectory_zero]
      exact hx0
    | succ k ih =>
      rw [itsoTrajectory_succ, itsoStep_def, itsoCandidate_def]
      split_ifs with hacc
      · have hae : ∀ᵐ z ∂(μ k (coords k) : Measure ℝ), z ∈ Set.Icc (0 : ℝ) 1 :=
          ae_iff.mpr (hsupp k (coords k))
        have hq_mem : (μ k (coords k) : Measure ℝ).quantile (levels k) ∈ Set.Icc (0 : ℝ) 1 :=
          Set.ordConnected_Icc.quantile_mem hae (hlev k).1 (hlev k).2
        exact hstep _ (coords k) _ ih hq_mem.1 hacc
      · exact ih
  refine ⟨htrap, fun hlim ↦ ?_⟩
  have hmem1 : constVec 2 1 ∈ searchBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1 / 5) :=
    (isClosed_searchBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1 / 5)).mem_of_tendsto hlim
      (Eventually.of_forall htrap)
  have h0 := mem_searchBox_iff.mp hmem1 0
  rw [constVec_apply] at h0
  linarith [h0.2]

/-! ### Section 5: Short-ITSO Elite Selection and Asymptotic Performance Metric Convergence -/

private theorem fin_foldl_history_ne_nil {n : ℕ} :
    ∀ (m : ℕ) (step : ShortItsoState n → Fin m → ShortItsoState n) (init : ShortItsoState n),
      init.history ≠ [] → (∀ acc i, (step acc i).history ≠ []) →
        (Fin.foldl m step init).history ≠ []
  | 0, _, init, h0, _ => by simpa [Fin.foldl_zero] using h0
  | m + 1, step, init, _, hstep => by
    rw [Fin.foldl_succ]
    exact fin_foldl_history_ne_nil m (fun acc i ↦ step acc i.succ) (step init 0)
      (hstep init 0) (fun acc i ↦ hstep acc i.succ)

private theorem shortItsoTrajectory_history_ne_nil {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (alpha : ℕ) (x0 : EuclideanSpace ℝ (Fin n)) (u : ℕ → Fin n → ℝ) (k : ℕ) :
    (shortItsoTrajectory f alpha x0 u k).history ≠ [] := by
  induction k with
  | zero =>
    rw [shortItsoTrajectory_zero, shortItsoInit_history]
    exact List.cons_ne_nil _ _
  | succ k ih =>
    rw [shortItsoTrajectory_succ, shortItsoOuterStep_def]
    refine fin_foldl_history_ne_nil n
      (fun acc j ↦ shortItsoCoordStep f alpha acc j (u k j))
      (shortItsoTrajectory f alpha x0 u k) ih fun acc j ↦ ?_
    rw [shortItsoCoordStep_def]
    dsimp only
    split_ifs <;> exact List.cons_ne_nil _ _

/-- Whenever `1 ≤ alpha`, the elite coordinate sample list extracted from the evaluation history of
`shortItsoTrajectory` is nonempty at every outer iteration `k` and every coordinate `j`. -/
theorem eliteCoordSamples_shortItsoTrajectory_ne_nil {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {alpha : ℕ} (halpha : 1 ≤ alpha) (x0 : EuclideanSpace ℝ (Fin n)) (u : ℕ → Fin n → ℝ)
    (k : ℕ) (j : Fin n) :
    eliteCoordSamples alpha (shortItsoTrajectory f alpha x0 u k).history j ≠ [] := by
  have hhist := shortItsoTrajectory_history_ne_nil f alpha x0 u k
  rw [eliteCoordSamples_def]
  cases htr : (shortItsoTrajectory f alpha x0 u k).history with
  | nil => exact (hhist htr).elim
  | cons hd tl =>
    cases hsort : (hd :: tl).mergeSort (fun a b ↦ decide (a.2 ≤ b.2)) with
    | nil =>
      have hmem : hd ∈ (hd :: tl).mergeSort (fun a b ↦ decide (a.2 ≤ b.2)) :=
        List.mem_mergeSort.mpr List.mem_cons_self
      rw [hsort] at hmem
      cases hmem
    | cons sh st =>
      cases alpha with
      | zero => omega
      | succ m => simp

/-- Every entry in the top `alpha` sorted history slice has objective evaluation less than or equal
to every entry in the remaining dropped slice. -/
theorem elite_eval_le_nonElite_eval {n : ℕ} (alpha : ℕ)
    (history : List (EuclideanSpace ℝ (Fin n) × ℝ))
    {p q : EuclideanSpace ℝ (Fin n) × ℝ}
    (hp : p ∈ (history.mergeSort (fun a b ↦ decide (a.2 ≤ b.2))).take alpha)
    (hq : q ∈ (history.mergeSort (fun a b ↦ decide (a.2 ≤ b.2))).drop alpha) :
    p.2 ≤ q.2 := by
  let leRel : (EuclideanSpace ℝ (Fin n) × ℝ) → (EuclideanSpace ℝ (Fin n) × ℝ) → Bool :=
    fun a b ↦ decide (a.2 ≤ b.2)
  have htrans : ∀ a b c, leRel a b = true → leRel b c = true → leRel a c = true := by
    intro a b c hab hbc
    simp only [leRel, decide_eq_true_eq] at hab hbc ⊢
    exact hab.trans hbc
  have htotal : ∀ a b, (leRel a b || leRel b a) = true := by
    intro a b
    simp only [leRel, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total a.2 b.2
  have hpair := List.pairwise_mergeSort htrans htotal history
  rw [← List.take_append_drop alpha (history.mergeSort leRel), List.pairwise_append] at hpair
  exact of_decide_eq_true (hpair.2.2 p hp q hq)

private theorem tendsto_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    have hcons : (fun k ↦ ∑ i ∈ t.cons a ha, f i k) =
        fun k ↦ f a k + ∑ i ∈ t, f i k := funext fun _ ↦ Finset.sum_cons ha
    rw [hcons]
    simpa using (hf a (Finset.mem_cons_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- If for each benchmark `l : Fin m` (`m ≥ 1`), the normalized evaluation sequence
`fNorm l : ℕ → ℝ` takes values in `[0, 1]` and converges to `0` as `k → +∞`, then the
cross-benchmark tenth-root performance metric `((∑ l, fNorm l k) / m) ^ (1 / 10)` converges to
`0`. -/
theorem tendsto_optimizationHistoryMetric_zero {m : ℕ} [NeZero m] {fNorm : Fin m → ℕ → ℝ}
    (hIcc : ∀ l k, fNorm l k ∈ Set.Icc (0 : ℝ) 1)
    (hlim : ∀ l, Tendsto (fNorm l) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ((∑ l : Fin m, fNorm l k) / (m : ℝ)) ^ ((1 : ℝ) / 10)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun k ↦ ∑ l : Fin m, fNorm l k) atTop (𝓝 0) :=
    tendsto_sum_zero Finset.univ fun l _ ↦ hlim l
  have hdiv : Tendsto (fun k ↦ (∑ l : Fin m, fNorm l k) / (m : ℝ)) atTop (𝓝 0) := by
    simpa using hsum.div_const (m : ℝ)
  have hmem : ∀ k, ((∑ l : Fin m, fNorm l k) / (m : ℝ)) ^ ((1 : ℝ) / 10) ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    have hm := optimizationHistoryMetric_mem_Icc (m := m) (T := 1)
      (fNorm := fun l _ ↦ fNorm l k) (i := 0) (fun l ↦ hIcc l k)
    rwa [optimizationHistoryMetric_def] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun k ↦ (hmem k).1) (fun _ ↦ le_rfl)
  have hrpow : Tendsto (fun t : ℝ ↦ t ^ ((1 : ℝ) / 10)) (𝓝 0) (𝓝 ((0 : ℝ) ^ ((1 : ℝ) / 10))) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 10)).tendsto 0
  rw [Real.zero_rpow (by norm_num)] at hrpow
  exact hrpow.comp hdiv

end Papers.arxiv_2001_02500
