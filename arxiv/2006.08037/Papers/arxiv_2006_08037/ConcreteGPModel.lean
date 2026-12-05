module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Ashwin Renganathan, Jeffrey Larson,
   Stefan Wild, "Recursive Two-Step Lookahead Expected Payoff for Time-Dependent Bayesian
   Optimization", arXiv:2006.08037 (v1), https://arxiv.org/abs/2006.08037. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2006_08037.AcquisitionBenchmarks
public import Papers.arxiv_2006_08037.AugmentedMeanGradient
public import Papers.arxiv_2006_08037.EnvelopeGradient
public import Papers.arxiv_2006_08037.GaussianProcess
public import Papers.arxiv_2006_08037.GradientUnbiasedness
public import Papers.arxiv_2006_08037.LookaheadAcquisition
public import Papers.arxiv_2006_08037.MonteCarloGradient
public import Papers.arxiv_2006_08037.RecursiveAlgorithm
public import Papers.arxiv_2006_08037.ScoreFunctionGradient

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Concrete Spatiotemporal GP Instantiation (Joint Non-Vacuity)

This module constructs a concrete non-degenerate two-observation spatiotemporal Gaussian process
instantiation verifying joint intended-domain non-vacuity of the main theorems across the
`arxiv-2006.08037` formalization for Renganathan, Larson, and Wild (*Recursive Two-Step Lookahead
Expected Payoff for Time-Dependent Bayesian Optimization*, `arXiv:2006.08037v1`,
`neurips_2020.tex`):

* Spatial kernel $k_{\mathbf{x}}(x, x') = 1 + x x'$, time-forgetting kernel
  `forgettingKernel (3 / 4)` with $k_t(t, t') = (1 / 4)^{|t - t'| / 2} = (1 / 2)^{|t - t'|}$,
  training design `demoPts := ![(0, 0), (1, 1)]`, noise variance $\sigma_\varepsilon^2 = 1 / 4$,
  observations `demoObs := ![0, 1]`, action domain $[0, 1]$, candidate time $t_{\mathrm{next}}
  = 2$, and horizon $T = 3$.
* `Papers.arxiv_2006_08037.demoGP_joint_main_theorems`: simultaneously instantiates
  `hasDerivAt_reparamTwoStepLookahead`, `hasDerivAt_twoStepLookaheadPayoff_scoreFunction`,
  `meanSquaredError_mcTwoStepLookaheadDeriv_canonicalStdGaussian`, and `r2leyTrajectory_spec` on
  this single genuine non-degenerate GP problem.

Formal counterexamples for compiled-TeX discrepancies (see `README.md`, `## Formalization Notes`)
built on this same
concrete GP live in `Papers.arxiv_2006_08037.ErrataAndExamples`.

## Main declarations

* `Papers.arxiv_2006_08037.demoSpatialKernel`, `Papers.arxiv_2006_08037.demoKernel`,
  `Papers.arxiv_2006_08037.demoPts`, `Papers.arxiv_2006_08037.demoObs`,
  `Papers.arxiv_2006_08037.demoNoiseVar`, `Papers.arxiv_2006_08037.demoActionSet`.
* `Papers.arxiv_2006_08037.demoXqStarObs`, `Papers.arxiv_2006_08037.demoXqStarStd`.
* `Papers.arxiv_2006_08037.demoGP_joint_main_theorems`.

## Source correspondence

* Section 2–3 (`neurips_2020.tex`, spatiotemporal product GP model, `2LEY` acquisition gradient,
  Theorem 3.1, Monte Carlo variance reduction, and Algorithm 1–2 `r2LEY` recursion).

## Formalization notes

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2006_08037

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology

section ConcreteGPModel

/-- Concrete spatial kernel $k_x(x, x') = 1 + x x'$ on $\mathbb{R}$. -/
@[expose] def demoSpatialKernel (x x' : ℝ) : ℝ := 1 + x * x'

/-- Unfolding equation for `Papers.arxiv_2006_08037.demoSpatialKernel`. -/
lemma demoSpatialKernel_def (x x' : ℝ) : demoSpatialKernel x x' = 1 + x * x' := rfl

/-- Concrete spatiotemporal product kernel $k((x, t), (x', t')) = (1 + x x')\,
(1 - 3/4)^{|t - t'| / 2}$. -/
@[expose] noncomputable def demoKernel : (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
  productKernel demoSpatialKernel (forgettingKernel (3 / 4))

/-- Unfolding equation for `Papers.arxiv_2006_08037.demoKernel`. -/
lemma demoKernel_def (p q : ℝ × ℝ) :
    demoKernel p q = (1 + p.1 * q.1) * forgettingKernel (3 / 4) p.2 q.2 := rfl

/-- Two-point spatiotemporal training design $((0, 0), (1, 1))$. -/
@[expose] def demoPts : Fin 2 → ℝ × ℝ := ![(0, 0), (1, 1)]

/-- Training observations $(0, 1)$ at `demoPts`. -/
@[expose] def demoObs : Fin 2 → ℝ := ![0, 1]

/-- Observation noise variance $\sigma_\varepsilon^2 = 1 / 4$. -/
@[expose] noncomputable def demoNoiseVar : ℝ := 1 / 4

/-- Unfolding equation for `Papers.arxiv_2006_08037.demoNoiseVar`. -/
lemma demoNoiseVar_def : demoNoiseVar = 1 / 4 := rfl

/-- Compact action interval $\mathcal{X} = [0, 1]$. -/
@[expose] def demoActionSet : Set ℝ := Set.Icc 0 1

/-- Unfolding equation for `Papers.arxiv_2006_08037.demoActionSet`. -/
lemma demoActionSet_def : demoActionSet = Set.Icc 0 1 := rfl

/-- Explicit inverse of `noisyCovMatrix demoKernel demoNoiseVar demoPts`. -/
private noncomputable def demoK2Inv : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![36 / 41, -8 / 41], ![-8 / 41, 20 / 41]]

/-- Forgetting kernel with $\epsilon = 3/4$ equals $(1/2)^{|t_1 - t_2|}$. -/
lemma forgettingKernel_three_fourths_eq (t₁ t₂ : ℝ) :
    forgettingKernel (3 / 4) t₁ t₂ = (1 / 2 : ℝ) ^ |t₁ - t₂| := by
  rw [forgettingKernel_apply]
  have h14 : (1 - (3 / 4 : ℝ)) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h14, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  ring

/-- Symmetry of `demoKernel`. -/
lemma demoKernel_symm (p q : ℝ × ℝ) : demoKernel p q = demoKernel q p := by
  rw [demoKernel_def, demoKernel_def, mul_comm p.1 q.1, forgettingKernel_symm]

private lemma demoSpatialKernel_gram_posSemidef {n : ℕ} (xs : Fin n → ℝ) :
    (Matrix.of fun i j ↦ demoSpatialKernel (xs i) (xs j)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, demoSpatialKernel_def, mul_comm]
  · have hquad : star v ⬝ᵥ (Matrix.of fun i j ↦ demoSpatialKernel (xs i) (xs j)) *ᵥ v =
        (∑ i : Fin n, v i) ^ 2 + (∑ i : Fin n, xs i * v i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, demoSpatialKernel_def, star_trivial,
        Finset.mul_sum, Finset.sum_mul, sq]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hquad]
    positivity

private lemma forgettingKernel_gram_posSemidef {n : ℕ} (ts : Fin n → ℝ) :
    (Matrix.of fun i j ↦ forgettingKernel (3 / 4) (ts i) (ts j)).PosSemidef := by
  let S : Finset ℝ := Finset.univ.image ts
  let k : ℕ := S.card
  let e : Fin k ≃o S := S.orderIsoOfFin rfl
  let u : Fin k → ℝ := fun a ↦ (e a).1
  have hu_strict : StrictMono u := fun a b hab ↦ e.strictMono hab
  have hG_pd : (Matrix.of fun a b ↦ forgettingKernel (3 / 4) (u a) (u b)).PosDef :=
    posDef_forgettingKernel_gram (by norm_num : (3 / 4 : ℝ) ∈ Set.Ioo 0 1) hu_strict
  let idx : Fin n → Fin k := fun i ↦ e.symm ⟨ts i, Finset.mem_image_of_mem ts (Finset.mem_univ i)⟩
  have hsub : (Matrix.of fun i j ↦ forgettingKernel (3 / 4) (ts i) (ts j)) =
      (Matrix.of fun a b ↦ forgettingKernel (3 / 4) (u a) (u b)).submatrix idx idx := by
    ext i j
    simp [Matrix.submatrix_apply, u, idx]
  rw [hsub]
  exact hG_pd.posSemidef.submatrix idx

private lemma demoKernel_priorGram_posSemidef {n : ℕ} (pts : Fin n → ℝ × ℝ) :
    (priorGram demoKernel pts).PosSemidef :=
  posSemidef_priorGram_productKernel
    (demoSpatialKernel_gram_posSemidef (fun i ↦ (pts i).1))
    (forgettingKernel_gram_posSemidef (fun i ↦ (pts i).2))

/-- Positive observation variance for `demoKernel` at every spatiotemporal design and query. -/
lemma demoKernel_gpObsVar_pos {n : ℕ} (pts : Fin n → ℝ × ℝ) (x t : ℝ) :
    0 < gpObsVar demoKernel demoNoiseVar pts x t :=
  gpObsVar_pos (demoKernel_priorGram_posSemidef (Fin.snoc pts (x, t))) (by norm_num [demoNoiseVar])

/-- Positive definiteness of the 2x2 noisy covariance matrix for `demoPts`. -/
lemma demoK2_posDef : (noisyCovMatrix demoKernel demoNoiseVar demoPts).PosDef :=
  posDef_noisyCovMatrix_of_posSemidef (demoKernel_priorGram_posSemidef demoPts)
    (by norm_num [demoNoiseVar])

private lemma demoK2_eq :
    noisyCovMatrix demoKernel demoNoiseVar demoPts = ![![5 / 4, 1 / 2], ![1 / 2, 9 / 4]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [noisyCovMatrix_apply, demoKernel_def, demoPts, demoNoiseVar]; norm_num)

private lemma demoK2_inv_eq :
    (noisyCovMatrix demoKernel demoNoiseVar demoPts)⁻¹ = demoK2Inv := by
  have hmul : demoK2Inv * noisyCovMatrix demoKernel demoNoiseVar demoPts = 1 := by
    rw [demoK2_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (dsimp only [Fin.zero_eta, Fin.mk_one, demoK2Inv];
       change (∑ k : Fin 2, ![![36 / 41, -8 / 41], ![-8 / 41, 20 / 41]] _ k *
         ![![5 / 4, 1 / 2], ![1 / 2, 9 / 4]] k _) = _;
       rw [Fin.sum_univ_two];
       simp only [Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
         Matrix.cons_val_fin_one];
       norm_num)
  exact Matrix.inv_eq_left_inv hmul

/-- Closed form of the posterior GP mean at $t = 2$ for the concrete example. -/
lemma demo_gpPosteriorMean_t2 (x : ℝ) :
    gpPosteriorMean demoKernel demoNoiseVar demoPts demoObs x 2 = (8 + 10 * x) / 41 := by
  rw [gpPosteriorMean_apply, demoK2_inv_eq]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, demoObs, demoK2Inv, crossCovVec_apply,
    demoPts, demoKernel_def, forgettingKernel_three_fourths_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num
  ring

/-- Closed form of the posterior GP mean at horizon $T = 3$ for the concrete example. -/
lemma demo_gpPosteriorMean_t3 (xq : ℝ) :
    gpPosteriorMean demoKernel demoNoiseVar demoPts demoObs xq 3 = (4 + 5 * xq) / 41 := by
  rw [gpPosteriorMean_apply, demoK2_inv_eq]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, demoObs, demoK2Inv, crossCovVec_apply,
    demoPts, demoKernel_def, forgettingKernel_three_fourths_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num
  ring

/-- Closed form of the posterior observation variance at $t = 2$ for the concrete example. -/
lemma demo_gpObsVar_t2 (x : ℝ) :
    gpObsVar demoKernel demoNoiseVar demoPts x 2 = (46 - 8 * x + 36 * x ^ 2) / 41 := by
  rw [gpObsVar_apply, demoK2_inv_eq]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, demoK2Inv, crossCovVec_apply, demoPts,
    demoKernel_def, forgettingKernel_three_fourths_eq, demoNoiseVar,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num
  ring

/-- Closed form of the posterior cross-covariance between $(x_q, 3)$ and $(x, 2)$. -/
lemma demo_gpPosteriorCov_t3_t2 (xq x : ℝ) :
    gpPosteriorCov demoKernel demoNoiseVar demoPts (xq, 3) (x, 2) =
      (143 - 16 * x - 16 * xq + 144 * x * xq) / 328 := by
  rw [gpPosteriorCov_apply, demoK2_inv_eq]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, demoK2Inv, crossCovVec_apply, demoPts,
    demoKernel_def, forgettingKernel_three_fourths_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num
  ring

private lemma demo_augmentedHorizonMean_at_zero (y xq : ℝ) :
    augmentedHorizonMean demoKernel demoNoiseVar demoPts demoObs 2 3 0 y xq =
      (4 + 5 * xq) / 41 + ((143 - 16 * xq) / 368) * (y - 8 / 41) := by
  have hs0 : 0 < gpObsVar demoKernel demoNoiseVar demoPts 0 2 :=
    demoKernel_gpObsVar_pos demoPts 0 2
  rw [augmentedHorizonMean_apply,
    gpPosteriorMean_snoc_eq demoKernel_symm demoK2_posDef demoObs hs0 xq 3 y,
    demo_gpPosteriorMean_t3, demo_gpPosteriorMean_t2, demo_gpPosteriorCov_t3_t2, demo_gpObsVar_t2]
  ring

/-- Switching maximizer $x_q^*(y) = 1$ for $y < 3$ and $x_q^*(y) = 0$ for $y \ge 3$ on $[0, 1]$
at $x_0 = 0$. -/
@[expose] noncomputable def demoXqStarObs (y : ℝ) : ℝ :=
  if y < 3 then 1 else 0

/-- Unfolding equation for `Papers.arxiv_2006_08037.demoXqStarObs`. -/
lemma demoXqStarObs_def (y : ℝ) : demoXqStarObs y = if y < 3 then 1 else 0 := rfl

/-- Reparameterized switching maximizer $x_q^*(z) = \mathrm{demoXqStarObs}(8/41 + \sqrt{46/41}\,
z)$. -/
@[expose] noncomputable def demoXqStarStd (z : ℝ) : ℝ :=
  demoXqStarObs (8 / 41 + Real.sqrt (46 / 41) * z)

/-- Unfolding equation for `Papers.arxiv_2006_08037.demoXqStarStd`. -/
lemma demoXqStarStd_def (z : ℝ) :
    demoXqStarStd z = demoXqStarObs (8 / 41 + Real.sqrt (46 / 41) * z) := rfl

private lemma demo_augmentedHorizonMean_sub (y xq : ℝ) :
    augmentedHorizonMean demoKernel demoNoiseVar demoPts demoObs 2 3 0 y xq =
      (4 / 41 + 143 / 368 * (y - 8 / 41)) + (3 - y) / 23 * xq := by
  rw [demo_augmentedHorizonMean_at_zero]
  ring

private lemma demo_unique_maximizer_of_ne_three {y : ℝ} (hy : y ≠ 3) :
    demoXqStarObs y ∈ demoActionSet ∧
      IsMaxOn (fun xq ↦ augmentedHorizonMean demoKernel demoNoiseVar demoPts demoObs 2 3 0 y xq)
        demoActionSet (demoXqStarObs y) ∧
      (∀ xq ∈ demoActionSet,
        augmentedHorizonMean demoKernel demoNoiseVar demoPts demoObs 2 3 0 y xq =
        augmentedHorizonMean demoKernel demoNoiseVar demoPts demoObs 2 3 0 y (demoXqStarObs y) →
        xq = demoXqStarObs y) := by
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have hstar : demoXqStarObs y = 1 := by simp [demoXqStarObs_def, hlt]
    rw [hstar]
    refine ⟨by norm_num [demoActionSet], ?_, ?_⟩
    · intro xq hxq
      change augmentedHorizonMean demoKernel demoNoiseVar demoPts demoObs 2 3 0 y xq ≤
        augmentedHorizonMean demoKernel demoNoiseVar demoPts demoObs 2 3 0 y 1
      rw [demo_augmentedHorizonMean_sub, demo_augmentedHorizonMean_sub]
      have hpos : 0 < (3 - y) / 23 := by linarith
      nlinarith [hxq.2]
    · intro xq hxq heq
      rw [demo_augmentedHorizonMean_sub, demo_augmentedHorizonMean_sub] at heq
      have hpos : 0 < (3 - y) / 23 := by linarith
      nlinarith
  · have hnot : ¬ y < 3 := not_lt.mpr hgt.le
    have hstar : demoXqStarObs y = 0 := by simp [demoXqStarObs_def, hnot]
    rw [hstar]
    refine ⟨by norm_num [demoActionSet], ?_, ?_⟩
    · intro xq hxq
      change augmentedHorizonMean demoKernel demoNoiseVar demoPts demoObs 2 3 0 y xq ≤
        augmentedHorizonMean demoKernel demoNoiseVar demoPts demoObs 2 3 0 y 0
      rw [demo_augmentedHorizonMean_sub, demo_augmentedHorizonMean_sub]
      have hneg : (3 - y) / 23 < 0 := by linarith
      nlinarith [hxq.1]
    · intro xq hxq heq
      rw [demo_augmentedHorizonMean_sub, demo_augmentedHorizonMean_sub] at heq
      have hneg : (3 - y) / 23 < 0 := by linarith
      nlinarith

private lemma demo_c'_deriv (x xq : ℝ) :
    HasDerivAt (fun y ↦ gpPosteriorCov demoKernel demoNoiseVar demoPts (xq, 3) (y, 2))
      ((-16 + 144 * xq) / 328) x := by
  have hfun : (fun y ↦ gpPosteriorCov demoKernel demoNoiseVar demoPts (xq, 3) (y, 2)) =
      fun y ↦ (143 - 16 * y - 16 * xq + 144 * y * xq) / 328 := by
    ext y
    exact demo_gpPosteriorCov_t3_t2 xq y
  rw [hfun]
  have hd : HasDerivAt (fun y : ℝ ↦ (143 - 16 * y - 16 * xq + 144 * y * xq) / 328)
      ((0 - 16 * 1 - 0 + (144 * 1 * xq + 144 * x * 0)) / 328) x := by
    refine (((((hasDerivAt_const x (143 : ℝ)).sub ((hasDerivAt_id x).const_mul 16)).sub
      (hasDerivAt_const x (16 * xq))).add
        (((hasDerivAt_id x).const_mul 144).mul (hasDerivAt_const x xq))).div_const 328)
  refine hd.congr_deriv ?_
  ring

private lemma demo_s2'_deriv (x : ℝ) :
    HasDerivAt (fun y ↦ gpObsVar demoKernel demoNoiseVar demoPts y 2)
      ((-8 + 72 * x) / 41) x := by
  have hfun : (fun y ↦ gpObsVar demoKernel demoNoiseVar demoPts y 2) =
      fun y ↦ (46 - 8 * y + 36 * y ^ 2) / 41 := by
    ext y
    exact demo_gpObsVar_t2 y
  rw [hfun]
  have hd : HasDerivAt (fun y : ℝ ↦ (46 - 8 * y + 36 * y ^ 2) / 41)
      ((0 - 8 * 1 + 36 * (2 * x ^ 1)) / 41) x := by
    refine ((((hasDerivAt_const x (46 : ℝ)).sub ((hasDerivAt_id x).const_mul 8)).add
      (((hasDerivAt_pow 2 x).const_mul 36))).div_const 41)
  refine hd.congr_deriv ?_
  ring

private lemma demo_μ'_deriv (x : ℝ) :
    HasDerivAt (fun y ↦ gpPosteriorMean demoKernel demoNoiseVar demoPts demoObs y 2)
      (10 / 41) x := by
  have hfun : (fun y ↦ gpPosteriorMean demoKernel demoNoiseVar demoPts demoObs y 2) =
      fun y ↦ (8 + 10 * y) / 41 := by
    ext y
    exact demo_gpPosteriorMean_t2 y
  rw [hfun]
  have hd : HasDerivAt (fun y : ℝ ↦ (8 + 10 * y) / 41) ((0 + 10 * 1) / 41) x :=
    ((hasDerivAt_const x (8 : ℝ)).add ((hasDerivAt_id x).const_mul 10)).div_const 41
  refine hd.congr_deriv ?_
  ring

private lemma demo_reparam_lip (z : ℝ) :
    LipschitzOnWith (Real.nnabs (3 * |z|))
      (fun x ↦ reparamOptimalHorizonPayoff demoKernel demoNoiseVar demoPts demoObs 2 3
        demoActionSet x z)
      (Metric.ball (0 : ℝ) (1 / 2)) := by
  have hsub := lipschitzOnWith_reparamOptimalHorizonPayoff_of_deriv_le (E := ℝ) (T := ℝ)
    demoKernel_symm demoNoiseVar demoPts demoK2_posDef demoObs 2 3
    (Xset := demoActionSet) isCompact_Icc
    (fun p ↦ by
      have hfun : (fun xq ↦ demoKernel (xq, 3) p) =
          fun xq ↦ (1 + xq * p.1) * forgettingKernel (3 / 4) 3 p.2 := rfl
      rw [hfun]
      exact (continuous_const.add (continuous_id.mul continuous_const)).mul continuous_const)
    (x₀ := (0 : ℝ)) (r := 1 / 2) (sMin := 1) (B_c := 1) (B_s := 2) (B_cov := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx ↦ by
      rw [demo_gpObsVar_t2]
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      have hlo : -1 / 2 < x := by linarith [(abs_lt.mp hx).1]
      have hhi : x < 1 / 2 := (abs_lt.mp hx).2
      nlinarith [sq_nonneg (6 * x - 2 / 3)])
    (c' := fun _ xq ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((-16 + 144 * xq) / 328))
    (s2' := fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((-8 + 72 * x) / 41))
    (fun x _ xq _ ↦ (demo_c'_deriv x xq).hasFDerivAt)
    (fun x _ ↦ (demo_s2'_deriv x).hasFDerivAt)
    (fun _ _ xq hxq ↦ by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_one, one_mul, Real.norm_eq_abs]
      rcases hxq with ⟨h0, h1⟩
      rw [abs_le]
      constructor <;> linarith)
    (fun x hx ↦ by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_one, one_mul, Real.norm_eq_abs]
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      rcases abs_lt.mp hx with ⟨hlo, hhi⟩
      rw [abs_le]
      constructor <;> linarith)
    (fun x hx xq hxq ↦ by
      rw [demo_gpPosteriorCov_t3_t2]
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      rcases abs_lt.mp hx with ⟨hlo, hhi⟩
      rcases hxq with ⟨hq0, hq1⟩
      rw [abs_le]
      constructor <;> nlinarith)
    z
  refine hsub.weaken ?_
  rw [← NNReal.coe_le_coe, Real.coe_nnabs, Real.coe_nnabs]
  have h1 : (1 : ℝ) / Real.sqrt 1 + 1 * 2 / (2 * 1 * Real.sqrt 1) = 2 := by norm_num
  rw [h1, abs_of_nonneg (mul_nonneg (by norm_num) (abs_nonneg z)),
    abs_of_nonneg (mul_nonneg (by norm_num) (abs_nonneg z))]
  nlinarith [abs_nonneg z]

/-- Closed-form evaluation of `reparamPathwiseDeriv` at $x_0 = 0$ on the concrete GP. -/
lemma demo_reparamPathwiseDeriv_eval (z : ℝ) :
    reparamPathwiseDeriv demoKernel demoNoiseVar demoPts 2 3
        (fun _ xq ↦ (-16 + 144 * xq) / 328) (fun x ↦ (-8 + 72 * x) / 41) 0 (demoXqStarStd z) z =
      if 8 / 41 + Real.sqrt (46 / 41) * z < 3 then
        (39 / (92 * Real.sqrt (46 / 41))) * z
      else (-1 / (92 * Real.sqrt (46 / 41))) * z := by
  have hσ_pos : 0 < Real.sqrt (46 / 41) := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt (46 / 41) ^ 2 = 46 / 41 := Real.sq_sqrt (by norm_num)
  have hcube : Real.sqrt (46 / 41) ^ 3 = (46 / 41) * Real.sqrt (46 / 41) := by
    calc
      Real.sqrt (46 / 41) ^ 3 = Real.sqrt (46 / 41) ^ 2 * Real.sqrt (46 / 41) := by ring
      _ = (46 / 41) * Real.sqrt (46 / 41) := by rw [hsq]
  rw [reparamPathwiseDeriv_def, demo_gpObsVar_t2, demo_gpPosteriorCov_t3_t2]
  dsimp only [demoXqStarStd, demoXqStarObs]
  split_ifs with hlt
  · have h46 : (46 - 8 * (0 : ℝ) + 36 * 0 ^ 2) / 41 = 46 / 41 := by norm_num
    rw [h46, hcube]
    field_simp [hσ_pos.ne']
    ring
  · have h46 : (46 - 8 * (0 : ℝ) + 36 * 0 ^ 2) / 41 = 46 / 41 := by norm_num
    rw [h46, hcube]
    field_simp [hσ_pos.ne']
    ring

/-- Closed-form evaluation of `optimalHorizonPayoffDeriv` at $x_0 = 0$ on the concrete GP. -/
lemma demo_optimalHorizonPayoffDeriv_eval (y : ℝ) :
    optimalHorizonPayoffDeriv demoKernel demoNoiseVar demoPts demoObs 2 3
        (fun _ xq ↦ (-16 + 144 * xq) / 328) (fun x ↦ (-8 + 72 * x) / 41)
        (fun _ ↦ 10 / 41) 0 (demoXqStarObs y) y =
      if y < 3 then (863 / 2116) * (y - 8 / 41) - (127 / 368) * (10 / 41)
      else (51 / 2116) * (y - 8 / 41) - (143 / 368) * (10 / 41) := by
  rw [optimalHorizonPayoffDeriv_def, demo_gpObsVar_t2, demo_gpPosteriorCov_t3_t2,
    demo_gpPosteriorMean_t2]
  dsimp only [demoXqStarObs]
  split_ifs <;> ring

private lemma demo_reparamPathwiseDeriv_memLp :
    MemLp
      (fun z ↦ reparamPathwiseDeriv demoKernel demoNoiseVar demoPts 2 3
        (fun _ xq ↦ (-16 + 144 * xq) / 328) (fun x ↦ (-8 + 72 * x) / 41) 0 (demoXqStarStd z) z)
      2 (ProbabilityTheory.gaussianReal 0 1) := by
  have heq : (fun z ↦ reparamPathwiseDeriv demoKernel demoNoiseVar demoPts 2 3
        (fun _ xq ↦ (-16 + 144 * xq) / 328) (fun x ↦ (-8 + 72 * x) / 41) 0 (demoXqStarStd z) z) =
      fun z ↦ if 8 / 41 + Real.sqrt (46 / 41) * z < 3 then
        (39 / (92 * Real.sqrt (46 / 41))) * z
      else (-1 / (92 * Real.sqrt (46 / 41))) * z := funext demo_reparamPathwiseDeriv_eval
  rw [heq]
  have hmeas_set : MeasurableSet {z : ℝ | 8 / 41 + Real.sqrt (46 / 41) * z < 3} :=
    measurableSet_lt (measurable_const.add (measurable_const.mul measurable_id)) measurable_const
  have hmeas : AEStronglyMeasurable
      (fun z : ℝ ↦ if 8 / 41 + Real.sqrt (46 / 41) * z < 3 then
        (39 / (92 * Real.sqrt (46 / 41))) * z
      else (-1 / (92 * Real.sqrt (46 / 41))) * z)
      (ProbabilityTheory.gaussianReal 0 1) :=
    (Measurable.ite hmeas_set (measurable_const.mul measurable_id)
      (measurable_const.mul measurable_id)).aestronglyMeasurable
  have hid2 : MemLp (fun z : ℝ ↦ z) 2 (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.memLp_id_gaussianReal' 2 (by simp)
  have hbound : MemLp (fun z : ℝ ↦ (39 / (92 * Real.sqrt (46 / 41))) * z) 2
      (ProbabilityTheory.gaussianReal 0 1) := hid2.const_mul _
  refine hbound.mono hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  have hσ_pos : 0 < Real.sqrt (46 / 41) := Real.sqrt_pos.mpr (by norm_num)
  have h92_pos : 0 < 92 * Real.sqrt (46 / 41) := mul_pos (by norm_num) hσ_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  split_ifs
  · exact le_rfl
  · rw [abs_mul, abs_mul, abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 39) h92_pos)]
    have hcoeff : |-1 / (92 * Real.sqrt (46 / 41))| ≤ 39 / (92 * Real.sqrt (46 / 41)) := by
      rw [abs_div, abs_neg, abs_one, abs_of_pos h92_pos]
      exact div_le_div_of_nonneg_right (by norm_num) h92_pos.le
    exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg z)

private lemma demo_xqStarObs_aemeas : AEMeasurable demoXqStarObs volume := by
  have hmeas : Measurable demoXqStarObs :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  exact hmeas.aemeasurable

/-- Joint intended-domain non-vacuity theorem: the concrete non-degenerate two-observation
spatiotemporal GP (`demoKernel`, `demoPts`, `demoObs`, `demoNoiseVar = 1/4`, `demoActionSet =
[0, 1]`, $t_{\mathrm{next}} = 2$, $T = 3$) simultaneously inhabits:
1. `hasDerivAt_reparamTwoStepLookahead` (reparameterization gradient-expectation interchange),
2. `hasDerivAt_twoStepLookaheadPayoff_scoreFunction` (score-function decomposition),
3. `meanSquaredError_mcTwoStepLookaheadDeriv_canonicalStdGaussian` ($1/M$ Monte Carlo gradient
   MSE decay for every $M > 0$), and
4. `r2leyTrajectory_spec` (two-step recursive `r2LEY` trajectory over schedule $2, 3$). -/
theorem demoGP_joint_main_theorems (M : ℕ) (hM : 0 < M) :
    let c' : ℝ → ℝ → ℝ := fun _ xq ↦ (-16 + 144 * xq) / 328
    let s2' : ℝ → ℝ := fun x ↦ (-8 + 72 * x) / 41
    let μ' : ℝ → ℝ := fun _ ↦ 10 / 41
    let D : ℝ := ∫ z : ℝ,
      reparamPathwiseDeriv demoKernel demoNoiseVar demoPts 2 3 c' s2' 0 (demoXqStarStd z) z
      ∂(ProbabilityTheory.gaussianReal 0 1)
    HasDerivAt
        (fun x ↦ twoStepLookaheadPayoff demoKernel demoNoiseVar demoPts demoObs 2 3
          demoActionSet x) D 0 ∧
      HasDerivAt
        (fun x ↦ twoStepLookaheadPayoff demoKernel demoNoiseVar demoPts demoObs 2 3
          demoActionSet x)
        ((∫ y : ℝ,
            optimalHorizonPayoffDeriv demoKernel demoNoiseVar demoPts demoObs 2 3 c' s2' μ' 0
              (demoXqStarObs y) y *
              ProbabilityTheory.gaussianPDFReal
                (gpPosteriorMean demoKernel demoNoiseVar demoPts demoObs 0 2)
                (Real.toNNReal (gpObsVar demoKernel demoNoiseVar demoPts 0 2)) y) +
          (∫ y : ℝ,
            optimalHorizonPayoff demoKernel demoNoiseVar demoPts demoObs 2 3 demoActionSet 0 y *
              gaussianPDFDerivMuVar
                (gpPosteriorMean demoKernel demoNoiseVar demoPts demoObs 0 2) (μ' 0)
                (gpObsVar demoKernel demoNoiseVar demoPts 0 2) (s2' 0) y))
        0 ∧
      ProbabilityTheory.meanSquaredError
          (mcTwoStepLookaheadDeriv demoKernel demoNoiseVar demoPts 2 3 c' s2' 0 demoXqStarStd M
            (fun i ω' ↦ ω' i))
          D (Measure.pi (fun _ : Fin M ↦ ProbabilityTheory.gaussianReal 0 1)) =
        (M : ℝ)⁻¹ * ProbabilityTheory.variance
          (fun z : ℝ ↦
            reparamPathwiseDeriv demoKernel demoNoiseVar demoPts 2 3 c' s2' 0 (demoXqStarStd z) z)
          (ProbabilityTheory.gaussianReal 0 1) ∧
      let hX_ne : demoActionSet.Nonempty := ⟨0, by norm_num [demoActionSet]⟩
      let tSched : ℕ → ℝ := fun j ↦ (j : ℝ)
      let observe : ℕ → ℝ → ℝ → ℝ := fun _ x t ↦ quadraticTestD x t
      let sel := fun j pts' obs' rem ↦
        r2leyStepSelect demoKernel demoNoiseVar pts' obs' (tSched j) 3 demoActionSet hX_ne rem
      let step1 := boTrajectory sel observe tSched 4 1 2 demoPts demoObs
      (step1.1 (Fin.last 2)).1 ∈ demoActionSet ∧
        IsMaxOn (fun x ↦ twoStepLookaheadPayoff demoKernel demoNoiseVar demoPts demoObs 2 3
          demoActionSet x) demoActionSet (step1.1 (Fin.last 2)).1 := by
  intro c' s2' μ' D
  have hX_ne : demoActionSet.Nonempty := ⟨0, by norm_num [demoActionSet]⟩
  have hX_comp : IsCompact demoActionSet := isCompact_Icc
  have hk_left : ∀ p, Continuous (fun xq ↦ demoKernel (xq, 3) p) := fun p ↦ by
    change Continuous (fun xq ↦ (1 + xq * p.1) * forgettingKernel (3 / 4) 3 p.2)
    exact (continuous_const.add (continuous_id.mul continuous_const)).mul continuous_const
  have hk_right : ∀ t p, Continuous (fun x ↦ demoKernel (x, t) p) := fun t p ↦ by
    change Continuous (fun x ↦ (1 + x * p.1) * forgettingKernel (3 / 4) t p.2)
    exact (continuous_const.add (continuous_id.mul continuous_const)).mul continuous_const
  have hk_joint : ∀ t, Continuous (fun p : ℝ × ℝ ↦ demoKernel (p.2, 3) (p.1, t)) := fun t ↦ by
    change Continuous (fun p : ℝ × ℝ ↦ (1 + p.2 * p.1) * forgettingKernel (3 / 4) 3 t)
    exact (continuous_const.add (continuous_snd.mul continuous_fst)).mul continuous_const
  have hk_diag : ∀ t, Continuous (fun x ↦ demoKernel (x, t) (x, t)) := fun t ↦ by
    change Continuous (fun x ↦ (1 + x * x) * forgettingKernel (3 / 4) t t)
    exact (continuous_const.add (continuous_id.mul continuous_id)).mul continuous_const
  have hc'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ c' p.1 p.2)
      (Metric.ball (0 : ℝ) (1 / 2) ×ˢ Set.univ) :=
    ((continuous_const.add (continuous_const.mul continuous_snd)).div_const 328).continuousOn
  have hs2'_cont : ContinuousOn s2' (Metric.ball (0 : ℝ) (1 / 2)) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).div_const 41).continuousOn
  have hμ'_cont : ContinuousOn μ' (Metric.ball (0 : ℝ) (1 / 2)) := continuousOn_const
  have hxqObs_uniq : ∀ᵐ y ∂volume,
      demoXqStarObs y ∈ demoActionSet ∧
        IsMaxOn (fun xq ↦ augmentedHorizonMean demoKernel demoNoiseVar demoPts demoObs 2 3 0 y xq)
          demoActionSet (demoXqStarObs y) ∧
        (∀ xq ∈ demoActionSet,
          augmentedHorizonMean demoKernel demoNoiseVar demoPts demoObs 2 3 0 y xq =
          augmentedHorizonMean demoKernel demoNoiseVar demoPts demoObs 2 3 0 y (demoXqStarObs y) →
          xq = demoXqStarObs y) := by
    have hnull : (volume : Measure ℝ) {3} = 0 := Real.volume_singleton
    filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
    exact demo_unique_maximizer_of_ne_three (Set.mem_compl_singleton_iff.mp hy)
  have hxqStd_uniq : ∀ᵐ z ∂(ProbabilityTheory.gaussianReal 0 1),
      demoXqStarStd z ∈ demoActionSet ∧
        IsMaxOn (fun xq ↦ augmentedHorizonMean demoKernel demoNoiseVar demoPts demoObs 2 3 0
          (gpPosteriorMean demoKernel demoNoiseVar demoPts demoObs 0 2 +
            Real.sqrt (gpObsVar demoKernel demoNoiseVar demoPts 0 2) * z) xq)
          demoActionSet (demoXqStarStd z) ∧
        (∀ xq ∈ demoActionSet,
          augmentedHorizonMean demoKernel demoNoiseVar demoPts demoObs 2 3 0
            (gpPosteriorMean demoKernel demoNoiseVar demoPts demoObs 0 2 +
              Real.sqrt (gpObsVar demoKernel demoNoiseVar demoPts 0 2) * z) xq =
          augmentedHorizonMean demoKernel demoNoiseVar demoPts demoObs 2 3 0
            (gpPosteriorMean demoKernel demoNoiseVar demoPts demoObs 0 2 +
              Real.sqrt (gpObsVar demoKernel demoNoiseVar demoPts 0 2) * z) (demoXqStarStd z) →
          xq = demoXqStarStd z) := by
    have hns : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
    let zc : ℝ := (3 - 8 / 41) / Real.sqrt (46 / 41)
    have hnull : (ProbabilityTheory.gaussianReal 0 1) {zc} = 0 := measure_singleton zc
    filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
    have hz_ne : z ≠ zc := Set.mem_compl_singleton_iff.mp hz
    have hσ_pos : 0 < Real.sqrt (46 / 41) := Real.sqrt_pos.mpr (by norm_num)
    have hy_ne : 8 / 41 + Real.sqrt (46 / 41) * z ≠ 3 := by
      intro heq
      apply hz_ne
      dsimp only [zc]
      rw [eq_div_iff hσ_pos.ne']
      linarith
    have hμ0 : gpPosteriorMean demoKernel demoNoiseVar demoPts demoObs 0 2 = 8 / 41 := by
      rw [demo_gpPosteriorMean_t2]; norm_num
    have hs0 : gpObsVar demoKernel demoNoiseVar demoPts 0 2 = 46 / 41 := by
      rw [demo_gpObsVar_t2]; norm_num
    rw [hμ0, hs0]
    exact demo_unique_maximizer_of_ne_three hy_ne
  have hreparam := hasDerivAt_reparamTwoStepLookahead demoKernel_symm demoNoiseVar demoPts
    demoK2_posDef demoObs 2 3 hX_ne hX_comp (r := 1 / 2) (by norm_num)
    (fun x _ ↦ demoKernel_gpObsVar_pos demoPts x 2) hk_left (hk_right 2) (hk_joint 2)
    (c' := c') (fun x _ xq _ ↦ demo_c'_deriv x xq)
    (fun xq _ ↦ hc'_cont.continuousAt
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
        ⟨Metric.mem_ball_self (by norm_num), Set.mem_univ xq⟩))
    (s2' := s2') (fun x _ ↦ demo_s2'_deriv x)
    (hs2'_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num))))
    (μ' := μ') (fun x _ ↦ demo_μ'_deriv x)
    (hμ'_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num))))
    (L := 3) (Filter.Eventually.of_forall demo_reparam_lip)
    demoXqStarStd hxqStd_uniq demo_reparamPathwiseDeriv_memLp.aestronglyMeasurable
  have hscore := hasDerivAt_twoStepLookaheadPayoff_scoreFunction demoKernel_symm demoNoiseVar
    demoPts demoK2_posDef demoObs 2 3 hX_ne hX_comp (r := 1 / 2) (by norm_num)
    (fun x _ ↦ demoKernel_gpObsVar_pos demoPts x 2) hk_left (hk_right 2) (hk_joint 2)
    (c' := c') (fun x _ xq _ ↦ demo_c'_deriv x xq) hc'_cont
    (s2' := s2') (fun x _ ↦ demo_s2'_deriv x) hs2'_cont
    (μ' := μ') (fun x _ ↦ demo_μ'_deriv x) hμ'_cont
    demoXqStarObs hxqObs_uniq demo_xqStarObs_aemeas
  have hmse := meanSquaredError_mcTwoStepLookaheadDeriv_canonicalStdGaussian demoKernel
    demoNoiseVar demoPts 2 3 c' s2' 0 demoXqStarStd hM demo_reparamPathwiseDeriv_memLp (D := D) rfl
  have htraj := r2leyTrajectory_spec demoKernel_symm demoNoiseVar (fun _ x t ↦ quadraticTestD x t)
    (fun j ↦ (j : ℝ)) 3 hX_ne hX_comp
    (fun j pts' x ↦ demoKernel_gpObsVar_pos pts' x (j : ℝ))
    hk_left hk_right hk_joint hk_diag 2 demoK2_posDef demoObs (m := 0) (by omega)
  refine ⟨hreparam.2, hscore.2.2, hmse, ?_, ?_⟩
  · exact htraj.1
  · have hmax := htraj.2.2.2.1 (by omega)
    simpa [boTrajectory_zero] using hmax

end ConcreteGPModel

end Papers.arxiv_2006_08037
