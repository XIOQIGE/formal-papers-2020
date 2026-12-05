module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Jiani Wang, Liwei Zhang,
   "Majorized Semi-proximal Alternating Coordinate Method for Nonsmooth Convex-Concave Minimax
   Optimization", arXiv:2012.11502 (v1), https://arxiv.org/abs/2012.11502. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11502.Algorithm
public import Papers.arxiv_2012_11502.ClusterConvergence
public import Papers.arxiv_2012_11502.LyapunovDescent
public import Papers.arxiv_2012_11502.ProblemFormulation
public import Papers.arxiv_2012_11502.ProximalQuadratic
public import Papers.arxiv_2012_11502.SaddleResidual

/-!
# Lyapunov Operators, Tight-Majorization Global Convergence, and Parameter Analysis

Lyapunov metric operators, Remark 3.1 spectral parameter feasibility (`\label{rem:3.1}`),
auxiliary global monotone convergence of `mspACM` under tight majorization at saddle points (with
unconditional specializations to unmajorized convex-concave problems `Sf = 0, Sg = 0` and exact
quadratic-bilinear couplings `quadBilinearCoupling`), and counterexample to the intermediate
Lyapunov operator inequality in Theorem 3.1 of `arXiv:2012.11502v1`
(`Majorized-spADM-minmax-Dec22.tex`, Section 3) under standard
Lean axioms. Note that literal Theorem 3.1 (`\label{gconv}`) omits tight majorization and is
formally refuted under all its stated hypotheses in
`Papers/arxiv-2012.11502/TheoremRefutations.lean` (`not_theorem_3_1_gconv`).

## Main declarations

* In this module:
  `exists_mem_saddlePointSet_tendsto_mspACMIter_of_tightMajorization`,
  `exists_mem_saddlePointSet_tendsto_mspACMIter_of_zero`,
  `exists_mem_saddlePointSet_tendsto_mspACMIter_of_quadBilinearCoupling`,
  `isGlobalConvergenceParam_of_literal_eq_par`, `opLe_literal_lyapunovG_of_hatsigma`,
  `not_opLe_scaled_lyapunovG`.
* Publicly re-exported from `Papers.«arxiv-2012.11502».LyapunovDescent`:
  `lyapunovG`, `lyapunovN`, `lyapunovH`, `IsGlobalConvergenceParam`,
  `IsGlobalConvergenceParam.isPosDefOp_lyapunovG`, `IsGlobalConvergenceParam.isPosDefOp_lyapunovH`,
  `IsGlobalConvergenceParam.isSemiProximalPair`, `isGlobalConvergenceParam_of_rayleighMin_gt`,
  `exists_sigma_isGlobalConvergenceParam`, `neg_majorizedDiffL_saddlePoint_ge`,
  `neg_majorizedDiffL_saddlePoint_nonneg_of_zero`,
  `neg_majorizedDiffL_saddlePoint_nonneg_of_quadBilinearCoupling`,
  `opQuadForm_lyapunovG_step_le`, `opQuadForm_lyapunovG_sum_le`,
  `antitone_metricNorm_lyapunovG_sub`.
* Publicly re-exported from `Papers.«arxiv-2012.11502».ClusterConvergence`:
  `tendsto_norm_mspACMIter_succ_sub_half`, `tendsto_norm_mspACMHalfIter_sub`,
  `tendsto_norm_mspACMIter_succ_sub`, `mem_saddlePointSet_of_tendsto_subseq`.

## Source correspondence

Anchored to `Majorized-spADM-minmax-Dec22.tex`
(`arXiv:2012.11502v1`):

* `\label{ab8}`, `\label{ab9}`, `\label{a10}`, `\label{eq:b5}`, `\label{eq:b6}` (auxiliary
  tight-majorization counterparts using `G(σ) = Θ`, `N(σ) = Θ + σ Σ̂ - σ η̂₀ I`,
  `H(σ) = Θ - σ η̂₀ I`): `lyapunovG`, `lyapunovN`, `lyapunovH`, `IsGlobalConvergenceParam`,
  `opQuadForm_lyapunovG_step_le`, `opQuadForm_lyapunovG_sum_le`, and
  `antitone_metricNorm_lyapunovG_sub` live in `Papers.«arxiv-2012.11502».LyapunovDescent`;
  `tendsto_norm_mspACMIter_succ_sub_half`, `tendsto_norm_mspACMHalfIter_sub`,
  `tendsto_norm_mspACMIter_succ_sub`, and `mem_saddlePointSet_of_tendsto_subseq` live in
  `Papers.«arxiv-2012.11502».ClusterConvergence` (both publicly re-exported here);
  `exists_mem_saddlePointSet_tendsto_mspACMIter_of_tightMajorization`,
  `exists_mem_saddlePointSet_tendsto_mspACMIter_of_zero`, and
  `exists_mem_saddlePointSet_tendsto_mspACMIter_of_quadBilinearCoupling` live here.
* `\label{rem:3.1}`: `isGlobalConvergenceParam_of_rayleighMin_gt` and
  `exists_sigma_isGlobalConvergenceParam` live in `Papers.«arxiv-2012.11502».LyapunovDescent`
  (publicly re-exported here).
* `\label{eq:par}`, `\label{eq:hatsigma}`, `\label{gconv}`:
  `isGlobalConvergenceParam_of_literal_eq_par`, `opLe_literal_lyapunovG_of_hatsigma`, and
  `not_opLe_scaled_lyapunovG` live here (full refutation of literal `\label{gconv}` in
  `TheoremRefutations.lean`).

## Formalization notes

* Section 3 (`\label{gconv}`, `\label{eq:par}`, `\label{eq:hatsigma}`): under
  `\label{eq:hatsigma}` (`\widehat{\Sigma} \succ \frac{6\eta_0\sigma}{1-2\sigma} I` for
  `0 < \sigma < 1/2`), the literal operator inequality
  `\widehat{\Sigma} + \Theta - 6\eta_0\sigma I \succeq \Theta + 2\sigma\widehat{\Sigma}`
  printed in the proof holds algebraically (`opLe_literal_lyapunovG_of_hatsigma`). However,
  because the `\sigma`-scaled subproblem descent inequalities `\label{a1}`–`\label{a2}` carry
  curvature `\Theta + \sigma\widehat{\Sigma}` rather than `\Theta + \widehat{\Sigma}`, the
  curvature-matched operator `\sigma\widehat{\Sigma} + \Theta - 6\eta_0\sigma I` fails to dominate
  `\Theta + 2\sigma\widehat{\Sigma}` even when both `\label{eq:par}` and `\label{eq:hatsigma}`
  hold (`not_opLe_scaled_lyapunovG`), and literal Theorem 3.1 (`\label{gconv}`) itself is false
  without preventing over-majorization (`not_theorem_3_1_gconv` in `TheoremRefutations.lean`).
  Using the exact Lyapunov operators `G(\sigma) = \Theta`,
  `N(\sigma) = \Theta + \sigma \widehat{\Sigma} - \sigma \widehat{\eta}_0 I`, and
  `H(\sigma) = \Theta - \sigma \widehat{\eta}_0 I` (in `Papers.«arxiv-2012.11502».LyapunovDescent`,
  with step-difference and cluster-point lemmas in `Papers.«arxiv-2012.11502».ClusterConvergence`,
  both publicly re-exported here), global monotone convergence holds whenever `H(\sigma) \succ 0`
  (`IsGlobalConvergenceParam`) and `K` is tightly majorized at saddle points
  (`0 \le -\widehat{\Phi}_L(z^*, z; z)`, automatic whenever `\widehat{\Sigma} = 0` or `K` is a
  quadratic-bilinear coupling with exact Hessian majorizers).
-/

public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2012_11502

section FiniteDimDescent
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Auxiliary global monotone convergence of `mspACM` under tight majorization at saddle points
(`htight`). Note that the literal general Theorem 3.1 (`\label{gconv}`) of the paper omits
`htight` and is refuted by `not_theorem_3_1_gconv`; tight majorization holds automatically for
unmajorized problems (`Sf = 0, Sg = 0`) and exact quadratic-bilinear couplings
(`quadBilinearCoupling`). -/
theorem exists_mem_saddlePointSet_tendsto_mspACMIter_of_tightMajorization
    {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg) (hLip : HasLipschitzFDerivOn f g O K η₀)
    (hΩ : (saddlePointSet f g K).Nonempty) (hσ : 0 < σ)
    (hparam : IsGlobalConvergenceParam Sf Sg S T η₀ σ)
    (htight : ∀ zStar ∈ saddlePointSet f g K, ∀ z ∈ effDomProd f g,
      0 ≤ -majorizedDiffL f g K Sf Sg zStar z z)
    {z0 : WithLp 2 (X × Y)} (hz0 : z0 ∈ effDomProd f g) :
    ∃ zBar ∈ saddlePointSet f g K,
      Tendsto (mspACMIter f g K Sf Sg σ S T z0) atTop (nhds zBar) ∧
        Antitone (fun k ↦ MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ)
          (mspACMIter f g K Sf Sg σ S T z0 k - zBar)) := by
  obtain ⟨zStar, hzStar⟩ := hΩ
  have hG := hparam.isPosDefOp_lyapunovG hLip.pos hσ
  obtain ⟨cG, hcG, hG_coerc⟩ := (isPosDefOp_iff_exists_pos_le.mp hG).2
  set R : ℝ := Real.sqrt (opQuadForm (lyapunovG Sf Sg S T σ) (z0 - zStar) / cG)
  have hball : ∀ k : ℕ, mspACMIter f g K Sf Sg σ S T z0 k ∈ Metric.closedBall zStar R := by
    intro k
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hant := antitone_metricNorm_lyapunovG_sub hf hg hK hLip hσ hparam hzStar
      (htight zStar hzStar) hz0 (Nat.zero_le k)
    dsimp only at hant
    rw [mspACMIter_zero] at hant
    have hsq : MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ)
        (mspACMIter f g K Sf Sg σ S T z0 k - zStar) ^ 2 ≤
        MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ) (z0 - zStar) ^ 2 := by
      nlinarith [MonotoneOperator.metricNorm_nonneg (lyapunovG Sf Sg S T σ)
          (mspACMIter f g K Sf Sg σ S T z0 k - zStar),
        MonotoneOperator.metricNorm_nonneg (lyapunovG Sf Sg S T σ) (z0 - zStar)]
    rw [metricNorm_sq_eq_opQuadForm hG.isPositive, metricNorm_sq_eq_opQuadForm hG.isPositive] at hsq
    have hnorm_sq : ‖mspACMIter f g K Sf Sg σ S T z0 k - zStar‖ ^ 2 ≤ R ^ 2 := by
      rw [Real.sq_sqrt (div_nonneg (hG.opQuadForm_nonneg _) hcG.le), le_div_iff₀' hcG]
      exact (hG_coerc _).trans hsq
    nlinarith [norm_nonneg (mspACMIter f g K Sf Sg σ S T z0 k - zStar), Real.sqrt_nonneg
      (opQuadForm (lyapunovG Sf Sg S T σ) (z0 - zStar) / cG)]
  obtain ⟨zBar, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall zStar R).tendsto_subseq hball
  have hzBar : zBar ∈ saddlePointSet f g K :=
    mem_saddlePointSet_of_tendsto_subseq hf hg hK hLip hσ hparam hzStar (htight zStar hzStar) hz0
      hφ_mono.tendsto_atTop hφ_lim
  have hant_zBar := antitone_metricNorm_lyapunovG_sub hf hg hK hLip hσ hparam hzBar
    (htight zBar hzBar) hz0
  have hbdd_zBar : BddBelow (Set.range (fun k ↦ MonotoneOperator.metricNorm
      (lyapunovG Sf Sg S T σ) (mspACMIter f g K Sf Sg σ S T z0 k - zBar))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact MonotoneOperator.metricNorm_nonneg _ _⟩
  have hlim_inf := tendsto_atTop_ciInf hant_zBar hbdd_zBar
  have hsub_zero : Tendsto (fun i ↦ MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ)
      (mspACMIter f g K Sf Sg σ S T z0 (φ i) - zBar)) atTop (nhds 0) := by
    have hcont : Continuous (fun w : WithLp 2 (X × Y) ↦
        MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ) (w - zBar)) :=
      (MonotoneOperator.continuous_metricNorm _).comp (continuous_id.sub continuous_const)
    have hcomp := (hcont.tendsto zBar).comp hφ_lim
    simp only [Function.comp_def, sub_self, MonotoneOperator.metricNorm_zero] at hcomp
    exact hcomp
  have hinf_eq : (⨅ k, MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ)
      (mspACMIter f g K Sf Sg σ S T z0 k - zBar)) = 0 :=
    tendsto_nhds_unique (hlim_inf.comp hφ_mono.tendsto_atTop) hsub_zero
  rw [hinf_eq] at hlim_inf
  have hsq_zero : Tendsto
      (fun k ↦ ‖mspACMIter f g K Sf Sg σ S T z0 k - zBar‖ ^ 2) atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using (hlim_inf.pow 2).div_const cG)
    rw [le_div_iff₀' hcG, metricNorm_sq_eq_opQuadForm hG.isPositive]
    exact hG_coerc _
  have hnorm_zero : Tendsto
      (fun k ↦ ‖mspACMIter f g K Sf Sg σ S T z0 k - zBar‖) atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
    exact hsqrt
  refine ⟨zBar, hzBar, tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero, hant_zBar⟩

/-- Global monotone convergence of `mspACM` for unmajorized convex-concave minimax problems
(`Sf = 0`, `Sg = 0`) whenever `IsGlobalConvergenceParam 0 0 S T η₀ σ` holds. -/
theorem exists_mem_saddlePointSet_tendsto_mspACMIter_of_zero {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K 0 0) (hLip : HasLipschitzFDerivOn f g O K η₀)
    (hΩ : (saddlePointSet f g K).Nonempty) (hσ : 0 < σ)
    (hparam : IsGlobalConvergenceParam 0 0 S T η₀ σ)
    {z0 : WithLp 2 (X × Y)} (hz0 : z0 ∈ effDomProd f g) :
    ∃ zBar ∈ saddlePointSet f g K,
      Tendsto (mspACMIter f g K 0 0 σ S T z0) atTop (nhds zBar) ∧
        Antitone (fun k ↦ MonotoneOperator.metricNorm (lyapunovG 0 0 S T σ)
          (mspACMIter f g K 0 0 σ S T z0 k - zBar)) :=
  exists_mem_saddlePointSet_tendsto_mspACMIter_of_tightMajorization hf hg hK hLip hΩ hσ hparam
    (fun _ hzStar _ hz ↦ neg_majorizedDiffL_saddlePoint_nonneg_of_zero hf hg hK hzStar hz) hz0

/-- Global monotone convergence of `mspACM` for quadratic-bilinear couplings
`quadBilinearCoupling Sf Sg A bx by_` with exact majorizers `(Sf, Sg)` whenever
`IsGlobalConvergenceParam Sf Sg S T η₀ σ` holds. -/
theorem exists_mem_saddlePointSet_tendsto_mspACMIter_of_quadBilinearCoupling
    {f : X → EReal} {g : Y → EReal} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hSf : Sf.IsPositive) (hSg : Sg.IsPositive)
    (A : X →L[ℝ] Y) (bx : X) (by_ : Y) {η₀ σ : ℝ} (hη₀ : 0 < η₀)
    (hbound : ‖Sf‖ + ‖Sg‖ + 2 * ‖A‖ ≤ η₀)
    (hΩ : (saddlePointSet f g (quadBilinearCoupling Sf Sg A bx by_)).Nonempty)
    (hσ : 0 < σ) (hparam : IsGlobalConvergenceParam Sf Sg S T η₀ σ)
    {z0 : WithLp 2 (X × Y)} (hz0 : z0 ∈ effDomProd f g) :
    ∃ zBar ∈ saddlePointSet f g (quadBilinearCoupling Sf Sg A bx by_),
      Tendsto (mspACMIter f g (quadBilinearCoupling Sf Sg A bx by_) Sf Sg σ S T z0) atTop
        (nhds zBar) ∧
        Antitone (fun k ↦ MonotoneOperator.metricNorm (lyapunovG Sf Sg S T σ)
          (mspACMIter f g (quadBilinearCoupling Sf Sg A bx by_) Sf Sg σ S T z0 k - zBar)) :=
  exists_mem_saddlePointSet_tendsto_mspACMIter_of_tightMajorization hf hg
    (isMajorizedConvexConcaveOn_quadBilinearCoupling f g hSf hSg A bx by_)
    (hasLipschitzFDerivOn_quadBilinearCoupling f g hSf.isSymmetric hSg.isSymmetric A bx by_ hη₀
      hbound)
    hΩ hσ hparam
    (fun _ hzStar _ hz ↦ neg_majorizedDiffL_saddlePoint_nonneg_of_quadBilinearCoupling
      hSf.isSymmetric hSg.isSymmetric A bx by_ hf hg hzStar hz)
    hz0
end FiniteDimDescent

/-! ### Sufficiency of `\label{eq:par}` and Refutation of Literal Theorem 3.1 (`\label{gconv}`) -/

section LiteralParameterAnalysis
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The second operator condition in `\label{eq:par}`,
`Θ - ((η̂₀ + 2) * σ) • I ≻ 0` with `0 < σ`, implies `IsGlobalConvergenceParam Sf Sg S T η₀ σ`
without requiring `σ < 1 / 2`, `σ < rayleighMin (Θ + Σ̂) / (√2 η̂₀)`,
or `\label{eq:hatsigma}`. -/
theorem isGlobalConvergenceParam_of_literal_eq_par {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ} (hσ : 0 < σ)
    (hpar : IsPosDefOp (MonotoneOperator.prodMetricOp S T -
      ((majorizedLipConst Sf Sg η₀ + 2) * σ) •
        ContinuousLinearMap.id ℝ (WithLp 2 (X × Y)))) :
    IsGlobalConvergenceParam Sf Sg S T η₀ σ := by
  have hid : IsPosDefOp ((2 * σ) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Y))) :=
    isPosDefOp_id.smul_of_pos (by positivity)
  have heq : lyapunovH Sf Sg S T η₀ σ =
      (MonotoneOperator.prodMetricOp S T -
        ((majorizedLipConst Sf Sg η₀ + 2) * σ) •
          ContinuousLinearMap.id ℝ (WithLp 2 (X × Y))) +
      (2 * σ) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Y)) := by
    ext z; apply WithLp.ofLp_injective 2
    simp only [lyapunovH_def, sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul]
    ext <;> simp <;> module
  rw [isGlobalConvergenceParam_def, heq]
  exact hpar.add_of_isPositive_right hid.isPositive

/-- Under `σ < 1 / 2` and the literal hypothesis `\label{eq:hatsigma}`
(`Σ̂ - (6 * η₀ * σ / (1 - 2 * σ)) • I ≻ 0`), the paper's intermediate algebraic inequality
`Θ + 2 σ Σ̂ ⪯ Σ̂ + Θ - 6 η₀ σ I` (`Majorized-spADM-minmax-Dec22.tex:597–599`) holds
unconditionally on any product real inner product space. -/
theorem opLe_literal_lyapunovG_of_hatsigma {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {η₀ σ : ℝ} (hσ₁ : σ < 1 / 2)
    (hhat : IsPosDefOp (MonotoneOperator.prodMetricOp Sf Sg -
      (6 * η₀ * σ / (1 - 2 * σ)) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Y))))
    (w : WithLp 2 (X × Y)) :
    opQuadForm (MonotoneOperator.prodMetricOp S T +
        (2 * σ) • MonotoneOperator.prodMetricOp Sf Sg) w ≤
      opQuadForm (MonotoneOperator.prodMetricOp Sf Sg + MonotoneOperator.prodMetricOp S T -
        (6 * η₀ * σ) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Y))) w := by
  have h12 : 0 < 1 - 2 * σ := by linarith
  have hnonneg : 0 ≤ (1 - 2 * σ) *
      opQuadForm (MonotoneOperator.prodMetricOp Sf Sg -
        (6 * η₀ * σ / (1 - 2 * σ)) • ContinuousLinearMap.id ℝ (WithLp 2 (X × Y))) w :=
    mul_nonneg h12.le (hhat.opQuadForm_nonneg w)
  rw [opQuadForm_sub_left, opQuadForm_smul_left, opQuadForm_id] at hnonneg
  have hmul : (1 - 2 * σ) * (6 * η₀ * σ / (1 - 2 * σ)) = 6 * η₀ * σ := by
    field_simp [h12.ne']
  rw [mul_sub, ← mul_assoc, hmul] at hnonneg
  rw [opQuadForm_sub_left, opQuadForm_add_left, opQuadForm_add_left,
    opQuadForm_smul_left, opQuadForm_smul_left, opQuadForm_id]
  have hexp :
      (1 - 2 * σ) * opQuadForm (MonotoneOperator.prodMetricOp Sf Sg) w - 6 * η₀ * σ * ‖w‖ ^ 2 =
        (opQuadForm (MonotoneOperator.prodMetricOp Sf Sg) w +
            opQuadForm (MonotoneOperator.prodMetricOp S T) w - 6 * η₀ * σ * ‖w‖ ^ 2) -
          (opQuadForm (MonotoneOperator.prodMetricOp S T) w +
            2 * σ * opQuadForm (MonotoneOperator.prodMetricOp Sf Sg) w) := by
    ring
  linarith only [hnonneg, hexp]

/-- Counterexample showing that under the true subproblem descent curvature `Θ + σ Σ̂` (from
`\label{a1}`–`\label{a2}`), the curvature-matched Lyapunov operator
`σ Σ̂ + Θ - 6 η₀ σ I` fails to dominate `Θ + 2 σ Σ̂` even when all conditions of `\label{cond-2}`,
`\label{eq:par}`, and `\label{eq:hatsigma}` hold simultaneously (indeed
`(σ Σ̂ + Θ - 6 η₀ σ I) - (Θ + 2 σ Σ̂) = -σ Σ̂ - 6 η₀ σ I ≺ 0` whenever `Σ̂ ≻ 0`, `η₀ > 0`, and
`σ > 0`). -/
theorem not_opLe_scaled_lyapunovG :
    ∃ (Sf Sg S T : ℝ →L[ℝ] ℝ) (η₀ σ : ℝ) (w : WithLp 2 (ℝ × ℝ)),
      Sf.IsPositive ∧ Sg.IsPositive ∧ IsSemiProximalPair Sf Sg S T ∧
      0 < η₀ ∧ 0 < σ ∧ σ < 1 / 2 ∧
      σ < rayleighMin (MonotoneOperator.prodMetricOp S T + MonotoneOperator.prodMetricOp Sf Sg) /
        (Real.sqrt 2 * majorizedLipConst Sf Sg η₀) ∧
      IsPosDefOp (MonotoneOperator.prodMetricOp S T -
        ((majorizedLipConst Sf Sg η₀ + 2) * σ) • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))) ∧
      IsPosDefOp (MonotoneOperator.prodMetricOp Sf Sg -
        (6 * η₀ * σ / (1 - 2 * σ)) • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))) ∧
      opQuadForm (σ • MonotoneOperator.prodMetricOp Sf Sg + MonotoneOperator.prodMetricOp S T -
        (6 * η₀ * σ) • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))) w <
      opQuadForm (MonotoneOperator.prodMetricOp S T +
        (2 * σ) • MonotoneOperator.prodMetricOp Sf Sg) w := by
  let idR : ℝ →L[ℝ] ℝ := .id ℝ ℝ
  let Sf : ℝ →L[ℝ] ℝ := (1000 : ℝ) • idR
  let Sg : ℝ →L[ℝ] ℝ := (1000 : ℝ) • idR
  let S : ℝ →L[ℝ] ℝ := (101 : ℝ) • idR
  let T : ℝ →L[ℝ] ℝ := (101 : ℝ) • idR
  let w : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
  have hid_pos : idR.IsPositive := isPosDefOp_id.isPositive
  have hSf_pos : Sf.IsPositive := hid_pos.smul_of_nonneg (by norm_num)
  have hSg_pos : Sg.IsPositive := hid_pos.smul_of_nonneg (by norm_num)
  have hST : IsSemiProximalPair Sf Sg S T := by
    have hS_pd : IsPosDefOp S := isPosDefOp_id.smul_of_pos (by norm_num)
    have hT_pd : IsPosDefOp T := isPosDefOp_id.smul_of_pos (by norm_num)
    exact ⟨hS_pd.isPositive, hT_pd.isPositive,
      hS_pd.add_of_isPositive_left hSf_pos, hT_pd.add_of_isPositive_left hSg_pos⟩
  have hM_eq : MonotoneOperator.prodMetricOp Sf Sg =
      (1000 : ℝ) • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) := by
    ext z; apply WithLp.ofLp_injective 2
    ext <;> simp [Sf, Sg, idR, MonotoneOperator.prodMetricOp_apply]
  have hM_norm : ‖MonotoneOperator.prodMetricOp Sf Sg‖ = 1000 := by
    rw [hM_eq, norm_smul, Real.norm_of_nonneg (by norm_num), ContinuousLinearMap.norm_id]
    norm_num
  have hlip_val : majorizedLipConst Sf Sg 1 = 1001 := by
    rw [majorizedLipConst_def, hM_norm]; norm_num
  have hsum_eq : MonotoneOperator.prodMetricOp S T + MonotoneOperator.prodMetricOp Sf Sg =
      (1101 : ℝ) • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) := by
    ext z; apply WithLp.ofLp_injective 2
    ext <;> simp [S, T, Sf, Sg, idR, MonotoneOperator.prodMetricOp_apply] <;> ring
  have hray_ge : 1101 ≤
      rayleighMin (MonotoneOperator.prodMetricOp S T + MonotoneOperator.prodMetricOp Sf Sg) := by
    rw [hsum_eq]
    refine le_csInf ⟨1101, w, fun h0 ↦ by
      have : (1 : ℝ) = 0 := congrArg (fun z : WithLp 2 (ℝ × ℝ) ↦ z.ofLp.1) h0
      norm_num at this, ?_⟩ ?_
    · dsimp only
      rw [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq, mul_div_cancel_right₀]
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [w]
    · rintro _ ⟨z, hz, rfl⟩
      dsimp only
      rw [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq,
        mul_div_cancel_right₀ _ (sq_pos_of_pos (norm_pos_iff.mpr hz)).ne']
  have hpar_cond : IsPosDefOp (MonotoneOperator.prodMetricOp S T -
      ((majorizedLipConst Sf Sg 1 + 2) * (1 / 10)) •
        ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))) := by
    have heq : MonotoneOperator.prodMetricOp S T -
        ((majorizedLipConst Sf Sg 1 + 2) * (1 / 10)) •
          ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) =
        (7 / 10 : ℝ) • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) := by
      ext z; apply WithLp.ofLp_injective 2
      rw [hlip_val]
      ext <;> simp [S, T, idR, MonotoneOperator.prodMetricOp_apply] <;> ring
    rw [heq]; exact isPosDefOp_id.smul_of_pos (by norm_num)
  have hhat_cond : IsPosDefOp (MonotoneOperator.prodMetricOp Sf Sg -
      ((6 : ℝ) * 1 * (1 / 10) / (1 - 2 * (1 / 10))) •
        ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))) := by
    have heq : MonotoneOperator.prodMetricOp Sf Sg -
        ((6 : ℝ) * 1 * (1 / 10) / (1 - 2 * (1 / 10))) •
          ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) =
        (3997 / 4 : ℝ) • ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ)) := by
      ext z; apply WithLp.ofLp_injective 2
      ext <;> simp [Sf, Sg, idR, MonotoneOperator.prodMetricOp_apply] <;> ring
    rw [heq]; exact isPosDefOp_id.smul_of_pos (by norm_num)
  refine ⟨Sf, Sg, S, T, 1, (1 / 10 : ℝ), w, hSf_pos, hSg_pos, hST,
    by norm_num, by norm_num, by norm_num, ?_, hpar_cond, hhat_cond, ?_⟩
  · rw [hlip_val]
    have hsqrt2 : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    rw [lt_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num))]
    nlinarith
  · simp only [opQuadForm_apply, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply, WithLp.ofLp_sub,
      WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Sf, Sg, S, T, idR, w, smul_eq_mul]
    norm_num

end LiteralParameterAnalysis

end Papers.arxiv_2012_11502

end
