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

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2006_08037.AcquisitionBenchmarks
public import Papers.arxiv_2006_08037.GaussianProcess
public import Papers.arxiv_2006_08037.LookaheadAcquisition

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Recursive Two-Step Lookahead Algorithm, Maximizer Existence, and Baselines

This module formalizes the outer Bayesian optimization loop (Algorithm 1), continuity and
maximizer existence of the two-step lookahead expected payoff `twoStepLookaheadPayoff`, the
recursive `r2LEY` step selection rule and trajectory invariants, and the time-dependent baseline
acquisition selectors (`EImumax`, `PImumax`, `UCB`, `R-EI`) from Renganathan, Larson, and Wild
(*Recursive Two-Step Lookahead Expected Payoff for Time-Dependent Bayesian Optimization*,
`arXiv:2006.08037v1`, Sections 2 and 4):

1. **Continuity and maximizer existence for `twoStepLookaheadPayoff`**:
   * `Papers.arxiv_2006_08037.continuousAt_twoStepLookaheadPayoff` and
     `Papers.arxiv_2006_08037.continuousOn_twoStepLookaheadPayoff`: continuity of
     $\mathbf{x} \mapsto \alpha_{\mathrm{2LEY}}(\mathbf{x})$ over general topological action
     spaces whenever $\sigma_{n, \mathrm{obs}}^2(\mathbf{x}, t_{\mathrm{next}}) > 0$ and kernel
     slices are continuous.
   * `Papers.arxiv_2006_08037.exists_isMaxOn_twoStepLookaheadPayoff`: existence of a global
     maximizer $\mathbf{x}^* \in \mathcal{X}$ on any nonempty compact action set $\mathcal{X}$.
2. **Recursive `r2LEY` step objective, selector, and generic BO trajectory (Algorithm 1)**:
   * `Papers.arxiv_2006_08037.r2leyStepObjective` and
     `Papers.arxiv_2006_08037.r2leyStepSelect`: stage-dependent acquisition rule maximizing
     `twoStepLookaheadPayoff` when $\mathrm{rem} \ge 2$ evaluations remain and reducing to the
     horizon posterior mean $\mu_n(\mathbf{x}, T)$ at the final evaluation ($\mathrm{rem} = 1$).
   * `Papers.arxiv_2006_08037.boStep`, `Papers.arxiv_2006_08037.boTrajectory`, and
     `Papers.arxiv_2006_08037.r2leyTrajectory`: recursive execution of the $m$-step Bayesian
     optimization loop from $n$ initial observations to budget $q = n + m$, together with
     positive-definiteness preservation along the trajectory (`posDef_noisyCovMatrix_boTrajectory`)
     and stagewise optimality (`r2leyTrajectory_spec`).
3. **Time-dependent baseline objectives and normalized regret comparison (Section 4)**:
   * `Papers.arxiv_2006_08037.eiMuMaxObjective`, `Papers.arxiv_2006_08037.piMuMaxObjective`,
     `Papers.arxiv_2006_08037.ucbObjective`, and `Papers.arxiv_2006_08037.rEIStepSelect`:
     time-dependent `EImumax`, `PImumax`, `UCB`, and `R-EI` objectives with continuity and
     maximizer existence on nonempty compact domains.
   * `Papers.arxiv_2006_08037.normalizedSimpleRegret_r2leyTrajectory_nonpos`: regret bound
     for the final decision selected at $T$ by `r2leyTrajectory`.

## Main declarations

* `Papers.arxiv_2006_08037.continuousAt_twoStepLookaheadPayoff`,
  `Papers.arxiv_2006_08037.continuousOn_twoStepLookaheadPayoff`,
  `Papers.arxiv_2006_08037.exists_isMaxOn_twoStepLookaheadPayoff`.
* `Papers.arxiv_2006_08037.r2leyStepObjective`,
  `Papers.arxiv_2006_08037.r2leyStepSelect`,
  `Papers.arxiv_2006_08037.r2leyStepSelect_spec`.
* `Papers.arxiv_2006_08037.boStep`, `Papers.arxiv_2006_08037.boTrajectory`,
  `Papers.arxiv_2006_08037.posDef_noisyCovMatrix_boTrajectory`,
  `Papers.arxiv_2006_08037.r2leyTrajectory`,
  `Papers.arxiv_2006_08037.r2leyTrajectory_spec`.
* `Papers.arxiv_2006_08037.eiMuMaxObjective`, `Papers.arxiv_2006_08037.piMuMaxObjective`,
  `Papers.arxiv_2006_08037.ucbObjective`, `Papers.arxiv_2006_08037.rEIStepSelect`.

## Source correspondence

* Section 1 (`neurips_2020.tex`, Algorithm 1, `\label{a:BO}`): outer sequential Bayesian
  optimization loop over schedule $\{t_{n+1}, \dots, t_q := T\}$.
* Section 2 (`neurips_2020.tex`, Eq. 2 and Eq. 6): final-step horizon mean maximization and
  recursive two-step lookahead maximization.
* Section 4 (`neurips_2020.tex`): time-dependent `EImumax`, `PImumax`, `UCB`, `R-EI` baselines
  and `normalizedSimpleRegret` at $T$.

## Formalization notes

None in the definitions, continuity proofs, and trajectory specifications formalized in this
module; all statements are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2006_08037

open MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal Topology

/-! ### Continuity and maximizer existence for twoStepLookaheadPayoff -/

section PayoffContinuity

private lemma continuous_finsetSum {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_gpPosteriorMean_at {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (t : T) (hk : ∀ p, Continuous (fun x ↦ k (x, t) p)) :
    Continuous (fun x ↦ gpPosteriorMean k noiseVar pts obs x t) :=
  continuous_gpPosteriorMean t hk noiseVar pts obs

private lemma continuous_gpPosteriorVar_at {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (t : T) (hk : ∀ p, Continuous (fun x ↦ k (x, t) p))
    (hk_diag : Continuous (fun x ↦ k (x, t) (x, t))) :
    Continuous (fun x ↦ gpPosteriorVar k noiseVar pts x t) := by
  have heq : (fun x ↦ gpPosteriorVar k noiseVar pts x t) =
      fun x ↦ k (x, t) (x, t) -
        ∑ i : Fin n, k (x, t) (pts i) *
          ∑ j : Fin n, (noisyCovMatrix k noiseVar pts)⁻¹ i j * k (x, t) (pts j) := by
    ext x
    simp [gpPosteriorVar_apply, dotProduct, Matrix.mulVec, crossCovVec_apply]
  rw [heq]
  refine hk_diag.sub (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  exact (hk (pts i)).mul
    (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (hk (pts j)))

private lemma continuous_gpObsVar_at {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (t : T) (hk : ∀ p, Continuous (fun x ↦ k (x, t) p))
    (hk_diag : Continuous (fun x ↦ k (x, t) (x, t))) :
    Continuous (fun x ↦ gpObsVar k noiseVar pts x t) := by
  have heq : (fun x ↦ gpObsVar k noiseVar pts x t) =
      fun x ↦ gpPosteriorVar k noiseVar pts x t + noiseVar := by
    ext x
    exact gpObsVar_def k noiseVar pts x t
  rw [heq]
  exact (continuous_gpPosteriorVar_at noiseVar pts t hk hk_diag).add continuous_const

private lemma continuous_gpPosteriorCov_prod {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (tNext T_hor : T)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hk_right : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_joint : Continuous (fun p : X × X ↦ k (p.2, T_hor) (p.1, tNext))) :
    Continuous (fun p : X × X ↦ gpPosteriorCov k noiseVar pts (p.2, T_hor) (p.1, tNext)) := by
  have heq : (fun p : X × X ↦ gpPosteriorCov k noiseVar pts (p.2, T_hor) (p.1, tNext)) =
      fun p : X × X ↦ k (p.2, T_hor) (p.1, tNext) -
        ∑ i : Fin n, k (p.2, T_hor) (pts i) *
          ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts p.1 tNext) i := by
    ext p
    simp [gpPosteriorCov_apply, dotProduct, crossCovVec_apply]
  rw [heq]
  refine hk_joint.sub (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  refine (hk_left (pts i)).comp continuous_snd |>.mul ?_
  have hvec : Continuous (fun x ↦
      ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts x tNext) i) := by
    simp_rw [Matrix.mulVec, dotProduct, crossCovVec_apply]
    exact continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (hk_right (pts j))
  exact hvec.comp continuous_fst

private lemma abs_sSup_sub_sSup_le {X : Type*} [TopologicalSpace X]
    {Xset : Set X} (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) {M : ℝ}
    (hfg : ∀ xq ∈ Xset, |f xq - g xq| ≤ M) :
    |sSup (f '' Xset) - sSup (g '' Xset)| ≤ M := by
  obtain ⟨xq₀, hxq₀⟩ := hX_ne
  have hstep : ∀ u v : X → ℝ, Continuous v →
      (∀ xq ∈ Xset, u xq - v xq ≤ M) → sSup (u '' Xset) - sSup (v '' Xset) ≤ M := by
    intro u v hv huv
    have hsup_le : sSup (u '' Xset) ≤ sSup (v '' Xset) + M := by
      refine csSup_le ⟨_, Set.mem_image_of_mem _ hxq₀⟩ ?_
      rintro _ ⟨xq, hxq, rfl⟩
      have hv_le : v xq ≤ sSup (v '' Xset) :=
        le_csSup (hX_comp.image hv).bddAbove ⟨xq, hxq, rfl⟩
      linarith [huv xq hxq]
    linarith
  exact abs_sub_le_iff.mpr
    ⟨hstep f g hg (fun xq hxq ↦ (abs_le.mp (hfg xq hxq)).2),
     hstep g f hf (fun xq hxq ↦ by
       have := (abs_le.mp (hfg xq hxq)).1
       linarith)⟩

private lemma continuousAt_sSup_image_of_continuousOn {X : Type*} [TopologicalSpace X]
    {Xset : Set X} (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    {U : Set X} (hU_open : IsOpen U) {x₀ : X} (hx₀ : x₀ ∈ U)
    {f : X → X → ℝ} (hf_cont : ContinuousOn (fun p : X × X ↦ f p.1 p.2) (U ×ˢ Set.univ))
    (hf_slice : ∀ x, Continuous (f x)) :
    ContinuousAt (fun x ↦ sSup ((f x) '' Xset)) x₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let W : Set (X × X) := (U ×ˢ Set.univ) ∩
    (fun p : X × X ↦ |f p.1 p.2 - f x₀ p.2|) ⁻¹' Set.Iio (ε / 2)
  have hf_diff : ContinuousOn (fun p : X × X ↦ |f p.1 p.2 - f x₀ p.2|) (U ×ˢ Set.univ) :=
    (hf_cont.sub (((hf_slice x₀).comp continuous_snd).continuousOn)).abs
  have hW_open : IsOpen W :=
    hf_diff.isOpen_inter_preimage (hU_open.prod isOpen_univ) isOpen_Iio
  have hsub : ({x₀} : Set X) ×ˢ Xset ⊆ W := by
    rintro ⟨x, xq⟩ ⟨hx, _⟩
    have hx_eq : x = x₀ := Set.mem_singleton_iff.mp hx
    subst hx_eq
    exact ⟨⟨hx₀, Set.mem_univ xq⟩, by simp [half_pos hε]⟩
  obtain ⟨u, v, hu_open, _, hx₀u, hX_sub_v, huv_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hX_comp hW_open hsub
  filter_upwards [hu_open.mem_nhds (hx₀u rfl)] with x hx
  rw [Real.dist_eq]
  have hbd : ∀ xq ∈ Xset, |f x xq - f x₀ xq| ≤ ε / 2 := fun xq hxq ↦
    (huv_sub (Set.mk_mem_prod hx (hX_sub_v hxq))).2.le
  exact (abs_sSup_sub_sSup_le hX_ne hX_comp (hf_slice x) (hf_slice x₀) hbd).trans_lt
    (half_lt_self hε)

/-- Pointwise continuity of the `r2LEY` acquisition function
$\mathbf{x} \mapsto \alpha_{\mathrm{2LEY}}(\mathbf{x})$ at any candidate $\mathbf{x}_0$ with
positive observation variance $\sigma_{n, \mathrm{obs}}^2(\mathbf{x}_0, t_{\mathrm{next}}) > 0$,
on any topological action space $\mathcal{X}$. -/
theorem continuousAt_twoStepLookaheadPayoff {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set X}
    (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    {x₀ : X} (hs₀ : 0 < gpObsVar k noiseVar pts x₀ tNext)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hk_right : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_joint : Continuous (fun p : X × X ↦ k (p.2, T_hor) (p.1, tNext)))
    (hk_diag : Continuous (fun x ↦ k (x, tNext) (x, tNext))) :
    ContinuousAt (fun x ↦ twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset x) x₀ := by
  let P01 : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let μT : X → ℝ := fun xq ↦ gpPosteriorMean k noiseVar pts obs xq T_hor
  let s2 : X → ℝ := fun x ↦ gpObsVar k noiseVar pts x tNext
  let cov : X → X → ℝ := fun x xq ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) (x, tNext)
  have hμT_cont : Continuous μT := continuous_gpPosteriorMean T_hor hk_left noiseVar pts obs
  have hs2_cont : Continuous s2 := continuous_gpObsVar_at noiseVar pts tNext hk_right hk_diag
  have hcov_cont : Continuous (fun p : X × X ↦ cov p.1 p.2) :=
    continuous_gpPosteriorCov_prod noiseVar pts tNext T_hor hk_left hk_right hk_joint
  set sMin : ℝ := s2 x₀ / 2
  have hsMin_pos : 0 < sMin := half_pos hs₀
  let U_pos : Set X := s2 ⁻¹' Set.Ioi sMin
  have hU_pos_open : IsOpen U_pos := isOpen_Ioi.preimage hs2_cont
  have hx₀_Upos : x₀ ∈ U_pos := half_lt_self hs₀
  let slope : X → X → ℝ := fun x xq ↦ cov x xq / Real.sqrt (s2 x)
  have hslope_cont : ContinuousOn (fun p : X × X ↦ slope p.1 p.2) (U_pos ×ˢ Set.univ) := by
    refine hcov_cont.continuousOn.div
      ((hs2_cont.comp continuous_fst).sqrt.continuousOn) fun p hp ↦ ?_
    exact (Real.sqrt_pos.mpr (hsMin_pos.trans hp.1)).ne'
  have hslope_x₀ : Continuous (slope x₀) :=
    (hcov_cont.comp (continuous_const.prodMk continuous_id)).div_const _
  let F : X → ℝ → ℝ := fun x z ↦
    optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x
      (gpPosteriorMean k noiseVar pts obs x tNext + Real.sqrt (s2 x) * z)
  have hF_eval : ∀ x ∈ U_pos, ∀ z : ℝ,
      F x z = sSup ((fun xq ↦ μT xq + slope x xq * z) '' Xset) := by
    intro x hxU z
    have hsx_pos : 0 < s2 x := hsMin_pos.trans hxU
    have hsqrt_sx : 0 < Real.sqrt (s2 x) := Real.sqrt_pos.mpr hsx_pos
    have hs_eq : s2 x = Real.sqrt (s2 x) ^ 2 := (Real.sq_sqrt hsx_pos.le).symm
    have hpt : ∀ xq : X,
        augmentedHorizonMean k noiseVar pts obs tNext T_hor x
          (gpPosteriorMean k noiseVar pts obs x tNext + Real.sqrt (s2 x) * z) xq =
        μT xq + slope x xq * z := by
      intro xq
      rw [augmentedHorizonMean_apply, gpPosteriorMean_snoc_eq hk hK obs hsx_pos xq T_hor]
      have hsub : (gpPosteriorMean k noiseVar pts obs x tNext + Real.sqrt (s2 x) * z) -
          gpPosteriorMean k noiseVar pts obs x tNext = Real.sqrt (s2 x) * z := by ring
      rw [hsub]
      dsimp only [μT, slope]
      set σ := Real.sqrt (s2 x)
      have hterm : (cov x xq / s2 x) * (σ * z) = (cov x xq / σ) * z := by
        calc
          (cov x xq / s2 x) * (σ * z) = (cov x xq / σ ^ 2) * (σ * z) := by rw [hs_eq]
          _ = (cov x xq / σ) * z := by field_simp [hsqrt_sx.ne']
      rw [hterm]
    dsimp only [F]
    rw [optimalHorizonPayoff_def]
    congr 1
    ext _
    simp only [Set.mem_image, hpt]
  have hF_int : ∀ x ∈ U_pos, Integrable (F x) P01 := by
    intro x hxU
    have hcont_opt :=
      continuous_optimalHorizonPayoff_obs noiseVar pts obs tNext T_hor hX_comp hk_left x
    have hcont_aff : Continuous (fun z : ℝ ↦
        gpPosteriorMean k noiseVar pts obs x tNext + Real.sqrt (s2 x) * z) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have hmap : P01.map (fun z : ℝ ↦
        gpPosteriorMean k noiseVar pts obs x tNext + Real.sqrt (s2 x) * z) =
        ProbabilityTheory.gaussianReal (gpPosteriorMean k noiseVar pts obs x tNext)
          (Real.toNNReal (s2 x)) := by
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      congr 1
      · ring
      · ext
        have hsx_nn : 0 ≤ s2 x := (hsMin_pos.trans hxU).le
        simp [Real.sq_sqrt hsx_nn, Real.coe_toNNReal (s2 x) hsx_nn]
    have hg_int := integrable_optimalHorizonPayoff_gaussianReal noiseVar pts obs tNext T_hor
      hX_comp hk_left x (gpPosteriorMean k noiseVar pts obs x tNext) (Real.toNNReal (s2 x))
    rw [← hmap] at hg_int
    exact hg_int.comp_aemeasurable (by fun_prop)
  have hEZ_int : Integrable (fun z : ℝ ↦ |z|) P01 :=
    ((ProbabilityTheory.memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).norm
  have hEZ_pos : 0 < ∫ z : ℝ, |z| ∂P01 := by
    have hnz : (1 : ℝ≥0) ≠ 0 := one_ne_zero
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hnz]
    have hpos_int : 0 < ∫ z : ℝ,
        ProbabilityTheory.gaussianPDFReal 0 1 z * |z| := by
      refine integral_pos_of_integrable_nonneg_ne_zero (x := 1) ?_ ?_ ?_ ?_
      · have hpdf_cont : Continuous (ProbabilityTheory.gaussianPDFReal 0 1) := by
          have hpdf_eq : ProbabilityTheory.gaussianPDFReal 0 1 =
              fun y ↦ (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(y - 0) ^ 2 / (2 * 1)) := by
            ext y
            simp [ProbabilityTheory.gaussianPDFReal_def]
          rw [hpdf_eq]
          exact continuous_const.mul
            (Real.continuous_exp.comp
              (((continuous_id.sub continuous_const).pow 2).neg.div_const _))
        exact hpdf_cont.mul continuous_abs
      · have hP01_eq : P01 = volume.withDensity
            (fun z : ℝ ↦ ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 z)) :=
          ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hnz
        have hwd := hEZ_int
        rw [hP01_eq, integrable_withDensity_iff
          (ProbabilityTheory.measurable_gaussianPDFReal 0 1).ennreal_ofReal
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hwd
        simpa [smul_eq_mul, mul_comm,
          ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _)] using hwd
      · intro z
        exact mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z) (abs_nonneg z)
      · intro hzero
        have hpdf1 : 0 < ProbabilityTheory.gaussianPDFReal 0 1 1 :=
          ProbabilityTheory.gaussianPDFReal_pos 0 1 1 hnz
        simp only [abs_one, mul_one] at hzero
        linarith
    refine lt_of_lt_of_le hpos_int (le_of_eq ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [smul_eq_mul]
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set C : ℝ := ∫ z : ℝ, |z| ∂P01
  set δ : ℝ := ε / (2 * C)
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos hEZ_pos)
  let W : Set (X × X) := (U_pos ×ˢ Set.univ) ∩
    (fun p : X × X ↦ |slope p.1 p.2 - slope x₀ p.2|) ⁻¹' Set.Iio δ
  have hslope_diff : ContinuousOn
      (fun p : X × X ↦ |slope p.1 p.2 - slope x₀ p.2|) (U_pos ×ˢ Set.univ) :=
    (hslope_cont.sub ((hslope_x₀.comp continuous_snd).continuousOn)).abs
  have hW_open : IsOpen W :=
    hslope_diff.isOpen_inter_preimage (hU_pos_open.prod isOpen_univ) isOpen_Iio
  have hsub : ({x₀} : Set X) ×ˢ Xset ⊆ W := by
    rintro ⟨x, xq⟩ ⟨hx, _⟩
    have hx_eq : x = x₀ := Set.mem_singleton_iff.mp hx
    subst hx_eq
    exact ⟨⟨hx₀_Upos, Set.mem_univ xq⟩, by simp [hδ]⟩
  obtain ⟨u, v, hu_open, _, hx₀u, hX_sub_v, huv_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hX_comp hW_open hsub
  filter_upwards [hu_open.mem_nhds (hx₀u rfl)] with x hx
  have hxU : x ∈ U_pos := (huv_sub (Set.mk_mem_prod hx (hX_sub_v hX_ne.some_mem))).1.1
  have hslope_bd : ∀ xq ∈ Xset, |slope x xq - slope x₀ xq| ≤ δ := fun xq hxq ↦
    (huv_sub (Set.mk_mem_prod hx (hX_sub_v hxq))).2.le
  have hpt_bd : ∀ z : ℝ, |F x z - F x₀ z| ≤ δ * |z| := by
    intro z
    rw [hF_eval x hxU z, hF_eval x₀ hx₀_Upos z]
    have hx_slice : Continuous (fun xq ↦ μT xq + slope x xq * z) :=
      hμT_cont.add ((hcov_cont.comp (continuous_const.prodMk continuous_id)).div_const _ |>.mul
        continuous_const)
    have hx₀_slice : Continuous (fun xq ↦ μT xq + slope x₀ xq * z) :=
      hμT_cont.add (hslope_x₀.mul continuous_const)
    refine abs_sSup_sub_sSup_le hX_ne hX_comp hx_slice hx₀_slice fun xq hxq ↦ ?_
    have hdiff : (μT xq + slope x xq * z) - (μT xq + slope x₀ xq * z) =
        (slope x xq - slope x₀ xq) * z := by ring
    rw [hdiff, abs_mul]
    exact mul_le_mul_of_nonneg_right (hslope_bd xq hxq) (abs_nonneg z)
  have heq_x : twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset x =
      ∫ z : ℝ, F x z ∂P01 :=
    twoStepLookaheadPayoff_eq_standardGaussian noiseVar pts obs tNext T_hor Xset x
      (hsMin_pos.trans hxU).le hX_comp hk_left
  have heq_x₀ : twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset x₀ =
      ∫ z : ℝ, F x₀ z ∂P01 :=
    twoStepLookaheadPayoff_eq_standardGaussian noiseVar pts obs tNext T_hor Xset x₀
      hs₀.le hX_comp hk_left
  rw [Real.dist_eq, heq_x, heq_x₀, ← MeasureTheory.integral_sub (hF_int x hxU) (hF_int x₀ hx₀_Upos)]
  calc
    |∫ z : ℝ, (F x z - F x₀ z) ∂P01|
      ≤ ∫ z : ℝ, |F x z - F x₀ z| ∂P01 := MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ z : ℝ, δ * |z| ∂P01 :=
        MeasureTheory.integral_mono ((hF_int x hxU).sub (hF_int x₀ hx₀_Upos)).abs
          (hEZ_int.const_mul δ) hpt_bd
    _ = δ * C := MeasureTheory.integral_const_mul δ _
    _ = ε / 2 := by
        dsimp only [δ, C]
        field_simp [hEZ_pos.ne']
        exact div_self hEZ_pos.ne'
    _ < ε := half_lt_self hε

/-- Continuity of `twoStepLookaheadPayoff` on any set `Xset` where $\sigma_{n, \mathrm{obs}}^2$
is strictly positive. -/
theorem continuousOn_twoStepLookaheadPayoff {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set X}
    (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    (hs : ∀ x ∈ Xset, 0 < gpObsVar k noiseVar pts x tNext)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hk_right : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_joint : Continuous (fun p : X × X ↦ k (p.2, T_hor) (p.1, tNext)))
    (hk_diag : Continuous (fun x ↦ k (x, tNext) (x, tNext))) :
    ContinuousOn
      (fun x ↦ twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset x) Xset :=
  fun x hx ↦ (continuousAt_twoStepLookaheadPayoff hk noiseVar pts hK obs tNext T_hor hX_ne
    hX_comp (hs x hx) hk_left hk_right hk_joint hk_diag).continuousWithinAt

/-- Existence of a global maximizer $\mathbf{x}^* \in \mathcal{X}$ of `twoStepLookaheadPayoff`
over any nonempty compact domain $\mathcal{X}$. -/
theorem exists_isMaxOn_twoStepLookaheadPayoff {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set X}
    (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    (hs : ∀ x ∈ Xset, 0 < gpObsVar k noiseVar pts x tNext)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hk_right : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_joint : Continuous (fun p : X × X ↦ k (p.2, T_hor) (p.1, tNext)))
    (hk_diag : Continuous (fun x ↦ k (x, tNext) (x, tNext))) :
    ∃ xStar ∈ Xset,
      IsMaxOn (fun x ↦ twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset x)
        Xset xStar :=
  hX_comp.exists_isMaxOn hX_ne
    (continuousOn_twoStepLookaheadPayoff hk noiseVar pts hK obs tNext T_hor hX_ne hX_comp hs
      hk_left hk_right hk_joint hk_diag)

end PayoffContinuity

/-! ### Recursive r2LEY objective, selector, and BO trajectory -/

section RecursiveAlgorithm

/-- Stage-dependent acquisition objective for recursive two-step lookahead Bayesian optimization:
when at least `2` evaluations remain (`2 ≤ rem`), evaluate `twoStepLookaheadPayoff`; at the final
horizon evaluation (`rem ≤ 1`), maximize the GP posterior mean `gpPosteriorMean · T_hor`. -/
@[expose] noncomputable def r2leyStepObjective {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext T_hor : T) (Xset : Set X) (rem : ℕ) (x : X) : ℝ :=
  if rem ≤ 1 then gpPosteriorMean k noiseVar pts obs x T_hor
  else twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset x

/-- Unfolding equation for `Papers.arxiv_2006_08037.r2leyStepObjective`. -/
lemma r2leyStepObjective_def {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext T_hor : T) (Xset : Set X) (rem : ℕ) (x : X) :
    r2leyStepObjective k noiseVar pts obs tNext T_hor Xset rem x =
      if rem ≤ 1 then gpPosteriorMean k noiseVar pts obs x T_hor
      else twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset x := rfl

/-- At the final evaluation (`rem = 1`), `r2leyStepObjective` reduces to the horizon posterior
mean $\mu_n(\mathbf{x}, T)$. -/
@[simp, grind =]
lemma r2leyStepObjective_one {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext T_hor : T) (Xset : Set X) (x : X) :
    r2leyStepObjective k noiseVar pts obs tNext T_hor Xset 1 x =
      gpPosteriorMean k noiseVar pts obs x T_hor := by
  simp [r2leyStepObjective_def]

/-- When at least two evaluations remain (`2 ≤ rem`), `r2leyStepObjective` equals
`twoStepLookaheadPayoff`. -/
@[simp, grind =]
lemma r2leyStepObjective_of_two_le {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext T_hor : T) (Xset : Set X) {rem : ℕ} (hrem : 2 ≤ rem) (x : X) :
    r2leyStepObjective k noiseVar pts obs tNext T_hor Xset rem x =
      twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset x := by
  have hnot : ¬ rem ≤ 1 := by omega
  simp [r2leyStepObjective_def, hnot]

/-- Existence of a maximizer in `Xset` for `r2leyStepObjective` for every `rem : ℕ`. -/
theorem exists_isMaxOn_r2leyStepObjective {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set X}
    (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    (hs : ∀ x ∈ Xset, 0 < gpObsVar k noiseVar pts x tNext)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hk_right : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_joint : Continuous (fun p : X × X ↦ k (p.2, T_hor) (p.1, tNext)))
    (hk_diag : Continuous (fun x ↦ k (x, tNext) (x, tNext))) (rem : ℕ) :
    ∃ xStar ∈ Xset,
      IsMaxOn (r2leyStepObjective k noiseVar pts obs tNext T_hor Xset rem) Xset xStar := by
  by_cases hrem : rem ≤ 1
  · have hfn : r2leyStepObjective k noiseVar pts obs tNext T_hor Xset rem =
        fun x ↦ gpPosteriorMean k noiseVar pts obs x T_hor := by
      ext x
      simp [r2leyStepObjective_def, hrem]
    rw [hfn]
    exact exists_isMaxOn_gpPosteriorMean noiseVar pts obs T_hor hX_ne hX_comp hk_left
  · have h2 : 2 ≤ rem := by omega
    have hfn : r2leyStepObjective k noiseVar pts obs tNext T_hor Xset rem =
        fun x ↦ twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset x := by
      ext x
      exact r2leyStepObjective_of_two_le k noiseVar pts obs tNext T_hor Xset h2 x
    rw [hfn]
    exact exists_isMaxOn_twoStepLookaheadPayoff hk noiseVar pts hK obs tNext T_hor hX_ne
      hX_comp hs hk_left hk_right hk_joint hk_diag

/-- Selected maximizer $\mathbf{x}^* \in \mathcal{X}$ of `r2leyStepObjective` over a nonempty set
$\mathcal{X}$ (defaulting to an element of `Xset` if no maximizer exists). -/
noncomputable def r2leyStepSelect {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext T_hor : T) (Xset : Set X) (hX_ne : Xset.Nonempty) (rem : ℕ) : X := by
  classical
  exact if h : ∃ x ∈ Xset,
      IsMaxOn (r2leyStepObjective k noiseVar pts obs tNext T_hor Xset rem) Xset x
    then Classical.choose h else hX_ne.some

/-- Unfolding specification for `r2leyStepSelect`: when all continuity and positive-variance
conditions hold, `r2leyStepSelect` belongs to `Xset` and maximizes `r2leyStepObjective`. -/
theorem r2leyStepSelect_spec {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set X}
    (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    (hs : ∀ x ∈ Xset, 0 < gpObsVar k noiseVar pts x tNext)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hk_right : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_joint : Continuous (fun p : X × X ↦ k (p.2, T_hor) (p.1, tNext)))
    (hk_diag : Continuous (fun x ↦ k (x, tNext) (x, tNext))) (rem : ℕ) :
    let xStar := r2leyStepSelect k noiseVar pts obs tNext T_hor Xset hX_ne rem
    xStar ∈ Xset ∧ IsMaxOn (r2leyStepObjective k noiseVar pts obs tNext T_hor Xset rem)
      Xset xStar := by
  classical
  have hex := exists_isMaxOn_r2leyStepObjective hk noiseVar pts hK obs tNext T_hor hX_ne
    hX_comp hs hk_left hk_right hk_joint hk_diag rem
  dsimp only [r2leyStepSelect]
  split_ifs
  exact Classical.choose_spec ‹_›

/-- Value-of-information inequality at a selected `r2LEY` step: for every `rem : ℕ`, the lookahead
payoff at `r2leyStepSelect` dominates $\sup_{\mathbf{x}_q \in \mathcal{X}} \mu_n(\mathbf{x}_q,
T)$. -/
theorem twoStepLookaheadPayoff_r2leyStepSelect_ge_sSup {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set X}
    (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    (hs : ∀ x ∈ Xset, 0 < gpObsVar k noiseVar pts x tNext)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hk_right : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_joint : Continuous (fun p : X × X ↦ k (p.2, T_hor) (p.1, tNext)))
    (hk_diag : Continuous (fun x ↦ k (x, tNext) (x, tNext)))
    (rem : ℕ) :
    sSup ((fun xq ↦ gpPosteriorMean k noiseVar pts obs xq T_hor) '' Xset) ≤
      twoStepLookaheadPayoff k noiseVar pts obs tNext T_hor Xset
        (r2leyStepSelect k noiseVar pts obs tNext T_hor Xset hX_ne rem) := by
  have hspec := r2leyStepSelect_spec hk noiseVar pts hK obs tNext T_hor hX_ne hX_comp hs
    hk_left hk_right hk_joint hk_diag rem
  exact sSup_gpPosteriorMean_le_twoStepLookaheadPayoff hk hK obs hX_ne hX_comp hk_left
    (hs _ hspec.1)

/-- Single sequential Bayesian optimization update step appending $(\mathbf{x}_{\mathrm{next}},
t_{\mathrm{next}})$ and its noisy observation $y_{\mathrm{next}}$. -/
@[expose] def boStep {X T : Type*} {n : ℕ}
    (select : (Fin n → X × T) → (Fin n → ℝ) → X)
    (observe : X → T → ℝ) (tNext : T)
    (pts : Fin n → X × T) (obs : Fin n → ℝ) :
    (Fin (n + 1) → X × T) × (Fin (n + 1) → ℝ) :=
  let xNext := select pts obs
  (Fin.snoc pts (xNext, tNext), Fin.snoc obs (observe xNext tNext))

/-- Unfolding equation for `Papers.arxiv_2006_08037.boStep`. -/
lemma boStep_def {X T : Type*} {n : ℕ}
    (select : (Fin n → X × T) → (Fin n → ℝ) → X)
    (observe : X → T → ℝ) (tNext : T)
    (pts : Fin n → X × T) (obs : Fin n → ℝ) :
    boStep select observe tNext pts obs =
      let xNext := select pts obs
      (Fin.snoc pts (xNext, tNext), Fin.snoc obs (observe xNext tNext)) := rfl

/-- Sequential Bayesian optimization trajectory executing `m` acquisition-and-observation steps
along schedule `tSched` up to `totalBudget`. -/
@[expose] def boTrajectory {X T : Type*}
    (select : ∀ (k : ℕ), (Fin k → X × T) → (Fin k → ℝ) → ℕ → X)
    (observe : ℕ → X → T → ℝ) (tSched : ℕ → T) (totalBudget : ℕ) :
    (m n : ℕ) → (Fin n → X × T) → (Fin n → ℝ) →
      (Fin (n + m) → X × T) × (Fin (n + m) → ℝ)
  | 0, _, pts, obs => (pts, obs)
  | m + 1, n, pts, obs =>
      let prev := boTrajectory select observe tSched totalBudget m n pts obs
      let xNext := select (n + m) prev.1 prev.2 (totalBudget - (n + m))
      let tNext := tSched (n + m)
      (Fin.snoc prev.1 (xNext, tNext), Fin.snoc prev.2 (observe (n + m) xNext tNext))

/-- Zero-step base case of `Papers.arxiv_2006_08037.boTrajectory`. -/
@[simp, grind =]
lemma boTrajectory_zero {X T : Type*}
    (select : ∀ (k : ℕ), (Fin k → X × T) → (Fin k → ℝ) → ℕ → X)
    (observe : ℕ → X → T → ℝ) (tSched : ℕ → T) (totalBudget n : ℕ)
    (pts : Fin n → X × T) (obs : Fin n → ℝ) :
    boTrajectory select observe tSched totalBudget 0 n pts obs = (pts, obs) := rfl

/-- Step recurrence of `Papers.arxiv_2006_08037.boTrajectory`. -/
lemma boTrajectory_succ {X T : Type*}
    (select : ∀ (k : ℕ), (Fin k → X × T) → (Fin k → ℝ) → ℕ → X)
    (observe : ℕ → X → T → ℝ) (tSched : ℕ → T) (totalBudget m n : ℕ)
    (pts : Fin n → X × T) (obs : Fin n → ℝ) :
    boTrajectory select observe tSched totalBudget (m + 1) n pts obs =
      let prev := boTrajectory select observe tSched totalBudget m n pts obs
      let xNext := select (n + m) prev.1 prev.2 (totalBudget - (n + m))
      let tNext := tSched (n + m)
      (Fin.snoc prev.1 (xNext, tNext), Fin.snoc prev.2 (observe (n + m) xNext tNext)) := rfl

/-- Positive definiteness of the noisy covariance matrix `noisyCovMatrix` is preserved along
every step of `boTrajectory` whenever observation variances stay strictly positive. -/
theorem posDef_noisyCovMatrix_boTrajectory {X T : Type*}
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p) (noiseVar : ℝ)
    (select : ∀ (j : ℕ), (Fin j → X × T) → (Fin j → ℝ) → ℕ → X)
    (observe : ℕ → X → T → ℝ) (tSched : ℕ → T) (totalBudget : ℕ)
    (hs : ∀ (j : ℕ) (pts' : Fin j → X × T) (x : X), 0 < gpObsVar k noiseVar pts' x (tSched j))
    (m : ℕ) {n : ℕ} {pts : Fin n → X × T} (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) :
    (noisyCovMatrix k noiseVar
      (boTrajectory select observe tSched totalBudget m n pts obs).1).PosDef := by
  induction m with
  | zero => simpa using hK
  | succ m ih =>
    rw [boTrajectory_succ]
    exact posDef_noisyCovMatrix_snoc hk ih (hs _ _ _)

/-- Recursive two-step lookahead expected payoff (`r2LEY`) Bayesian optimization trajectory over
`M` additional evaluations reaching horizon time `T_hor := tSched (n + M - 1)`. -/
@[expose] noncomputable def r2leyTrajectory {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) (observe : ℕ → X → T → ℝ) (tSched : ℕ → T) (T_hor : T)
    (Xset : Set X) (hX_ne : Xset.Nonempty) (M n : ℕ)
    (pts : Fin n → X × T) (obs : Fin n → ℝ) :
    (Fin (n + M) → X × T) × (Fin (n + M) → ℝ) :=
  boTrajectory
    (fun j pts' obs' rem ↦ r2leyStepSelect k noiseVar pts' obs' (tSched j) T_hor Xset hX_ne rem)
    observe tSched (n + M) M n pts obs

/-- Unfolding equation for `Papers.arxiv_2006_08037.r2leyTrajectory`. -/
lemma r2leyTrajectory_def {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) (observe : ℕ → X → T → ℝ) (tSched : ℕ → T) (T_hor : T)
    (Xset : Set X) (hX_ne : Xset.Nonempty) (M n : ℕ)
    (pts : Fin n → X × T) (obs : Fin n → ℝ) :
    r2leyTrajectory k noiseVar observe tSched T_hor Xset hX_ne M n pts obs =
      boTrajectory
        (fun j pts' obs' rem ↦
          r2leyStepSelect k noiseVar pts' obs' (tSched j) T_hor Xset hX_ne rem)
        observe tSched (n + M) M n pts obs := rfl

/-- Positive definiteness of `noisyCovMatrix` at the end of `r2leyTrajectory` whenever
$\sigma_{n, \mathrm{obs}}^2$ remains positive (in particular, for any symmetric PSD kernel with
$\sigma_\varepsilon^2 > 0$). -/
theorem posDef_noisyCovMatrix_r2leyTrajectory {X T : Type*}
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p) (noiseVar : ℝ)
    (observe : ℕ → X → T → ℝ) (tSched : ℕ → T) (T_hor : T)
    (Xset : Set X) (hX_ne : Xset.Nonempty)
    (hs : ∀ (j : ℕ) (pts' : Fin j → X × T) (x : X), 0 < gpObsVar k noiseVar pts' x (tSched j))
    (M : ℕ) {n : ℕ} {pts : Fin n → X × T} (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) :
    (noisyCovMatrix k noiseVar
      (r2leyTrajectory k noiseVar observe tSched T_hor Xset hX_ne M n pts obs).1).PosDef :=
  posDef_noisyCovMatrix_boTrajectory hk noiseVar _ observe tSched (n + M) hs M hK obs

/-- Stagewise optimality specification for `r2leyTrajectory`: at every step $m < M$, the selected
point belongs to `Xset`, the covariance matrix of the prefix trajectory is positive definite, for
$m + 1 < M$ the selected point maximizes `twoStepLookaheadPayoff` over `Xset`, and at the final
step $m + 1 = M$ the selected point maximizes $\mu_{n + m}(\mathbf{x}, T)$ over `Xset`. -/
theorem r2leyTrajectory_spec {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p) (noiseVar : ℝ)
    (observe : ℕ → X → T → ℝ) (tSched : ℕ → T) (T_hor : T)
    {Xset : Set X} (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    (hs : ∀ (j : ℕ) (pts' : Fin j → X × T) (x : X),
      0 < gpObsVar k noiseVar pts' x (tSched j))
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hk_right : ∀ t p, Continuous (fun x ↦ k (x, t) p))
    (hk_joint : ∀ t, Continuous (fun p : X × X ↦ k (p.2, T_hor) (p.1, t)))
    (hk_diag : ∀ t, Continuous (fun x ↦ k (x, t) (x, t)))
    (M : ℕ) {n : ℕ} {pts : Fin n → X × T} (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) {m : ℕ} (hm : m < M) :
    let sel := fun j pts' obs' rem ↦
      r2leyStepSelect k noiseVar pts' obs' (tSched j) T_hor Xset hX_ne rem
    let prev := boTrajectory sel observe tSched (n + M) m n pts obs
    let step := boTrajectory sel observe tSched (n + M) (m + 1) n pts obs
    let xChosen := (step.1 (Fin.last (n + m))).1
    xChosen ∈ Xset ∧
      (step.1 (Fin.last (n + m))).2 = tSched (n + m) ∧
      (noisyCovMatrix k noiseVar prev.1).PosDef ∧
      (m + 1 < M →
        IsMaxOn (fun x ↦ twoStepLookaheadPayoff k noiseVar prev.1 prev.2 (tSched (n + m))
          T_hor Xset x) Xset xChosen) ∧
      (m + 1 = M →
        IsMaxOn (fun x ↦ gpPosteriorMean k noiseVar prev.1 prev.2 x T_hor) Xset xChosen) := by
  intro sel prev step xChosen
  have hrem_pos : 1 ≤ n + M - (n + m) := Nat.sub_pos_of_lt (Nat.add_lt_add_left hm n)
  have hK_prev : (noisyCovMatrix k noiseVar prev.1).PosDef :=
    posDef_noisyCovMatrix_boTrajectory hk noiseVar sel observe tSched (n + M) hs m hK obs
  have hspec := r2leyStepSelect_spec hk noiseVar prev.1 hK_prev prev.2 (tSched (n + m)) T_hor
    hX_ne hX_comp (fun x _ ↦ hs (n + m) prev.1 x) hk_left (hk_right (tSched (n + m)))
    (hk_joint (tSched (n + m))) (hk_diag (tSched (n + m))) (n + M - (n + m))
  have hstep_fst : step.1 =
      Fin.snoc prev.1 (sel (n + m) prev.1 prev.2 (n + M - (n + m)), tSched (n + m)) := rfl
  have hx_eq : xChosen =
      r2leyStepSelect k noiseVar prev.1 prev.2 (tSched (n + m)) T_hor Xset hX_ne
        (n + M - (n + m)) := by
    dsimp only [xChosen]
    rw [hstep_fst]
    simp [Fin.snoc_last, sel]
  have ht_eq : (step.1 (Fin.last (n + m))).2 = tSched (n + m) := by
    rw [hstep_fst]
    simp [Fin.snoc_last]
  refine ⟨hx_eq ▸ hspec.1, ht_eq, hK_prev, ?_, ?_⟩
  · intro hlt x hx
    have h2 : 2 ≤ n + M - (n + m) := by omega
    have hmax : r2leyStepObjective k noiseVar prev.1 prev.2 (tSched (n + m)) T_hor Xset
          (n + M - (n + m)) x ≤
        r2leyStepObjective k noiseVar prev.1 prev.2 (tSched (n + m)) T_hor Xset
          (n + M - (n + m))
          (r2leyStepSelect k noiseVar prev.1 prev.2 (tSched (n + m)) T_hor Xset hX_ne
            (n + M - (n + m))) := hspec.2 hx
    rw [← hx_eq, r2leyStepObjective_of_two_le _ _ _ _ _ _ _ h2,
      r2leyStepObjective_of_two_le _ _ _ _ _ _ _ h2] at hmax
    exact hmax
  · intro heq x hx
    have h1 : n + M - (n + m) = 1 := by omega
    have hmax : r2leyStepObjective k noiseVar prev.1 prev.2 (tSched (n + m)) T_hor Xset
          (n + M - (n + m)) x ≤
        r2leyStepObjective k noiseVar prev.1 prev.2 (tSched (n + m)) T_hor Xset
          (n + M - (n + m))
          (r2leyStepSelect k noiseVar prev.1 prev.2 (tSched (n + m)) T_hor Xset hX_ne
            (n + M - (n + m))) := hspec.2 hx
    rw [← hx_eq, h1, r2leyStepObjective_one, r2leyStepObjective_one] at hmax
    exact hmax

end RecursiveAlgorithm

/-! ### Baseline time-dependent acquisitions and normalized simple regret -/

section BaselinesAndRegret

private lemma continuous_cdf_stdGaussian :
    Continuous (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) := by
  have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  exact MeasureTheory.Measure.continuous_cdf_of_noAtoms (ProbabilityTheory.gaussianReal 0 1)

/-- Time-dependent `EImumax` acquisition objective using $\xi = \sup_{\mathbf{x}_q \in
\mathcal{X}} \mu_n(\mathbf{x}_q, t_{\mathrm{next}})$ as the dynamic improvement target. -/
@[expose] noncomputable def eiMuMaxObjective {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext : T) (Xset : Set X) (x : X) : ℝ :=
  let ξ := sSup ((fun xq ↦ gpPosteriorMean k noiseVar pts obs xq tNext) '' Xset)
  maxExpectedImprovement (gpPosteriorMean k noiseVar pts obs x tNext)
    (Real.sqrt (gpPosteriorVar k noiseVar pts x tNext)) ξ

/-- Unfolding equation for `Papers.arxiv_2006_08037.eiMuMaxObjective`. -/
lemma eiMuMaxObjective_def {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext : T) (Xset : Set X) (x : X) :
    eiMuMaxObjective k noiseVar pts obs tNext Xset x =
      maxExpectedImprovement (gpPosteriorMean k noiseVar pts obs x tNext)
        (Real.sqrt (gpPosteriorVar k noiseVar pts x tNext))
        (sSup ((fun xq ↦ gpPosteriorMean k noiseVar pts obs xq tNext) '' Xset)) := rfl

/-- Time-dependent `PImumax` acquisition objective using $\xi = \sup_{\mathbf{x}_q \in
\mathcal{X}} \mu_n(\mathbf{x}_q, t_{\mathrm{next}})$ as the dynamic target. -/
@[expose] noncomputable def piMuMaxObjective {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext : T) (Xset : Set X) (x : X) : ℝ :=
  let ξ := sSup ((fun xq ↦ gpPosteriorMean k noiseVar pts obs xq tNext) '' Xset)
  timeDependentPI (gpPosteriorMean k noiseVar pts obs x tNext)
    (Real.sqrt (gpPosteriorVar k noiseVar pts x tNext)) ξ

/-- Unfolding equation for `Papers.arxiv_2006_08037.piMuMaxObjective`. -/
lemma piMuMaxObjective_def {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext : T) (Xset : Set X) (x : X) :
    piMuMaxObjective k noiseVar pts obs tNext Xset x =
      timeDependentPI (gpPosteriorMean k noiseVar pts obs x tNext)
        (Real.sqrt (gpPosteriorVar k noiseVar pts x tNext))
        (sSup ((fun xq ↦ gpPosteriorMean k noiseVar pts obs xq tNext) '' Xset)) := rfl

/-- Time-dependent GP-UCB acquisition objective $\mu_n(\mathbf{x}, t_{\mathrm{next}}) +
\sqrt{\beta}\, \sigma_n(\mathbf{x}, t_{\mathrm{next}})$. -/
@[expose] noncomputable def ucbObjective {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext : T) (β : ℝ) (x : X) : ℝ :=
  timeDependentUCB (gpPosteriorMean k noiseVar pts obs x tNext)
    (Real.sqrt (gpPosteriorVar k noiseVar pts x tNext)) β

/-- Unfolding equation for `Papers.arxiv_2006_08037.ucbObjective`. -/
lemma ucbObjective_def {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext : T) (β : ℝ) (x : X) :
    ucbObjective k noiseVar pts obs tNext β x =
      timeDependentUCB (gpPosteriorMean k noiseVar pts obs x tNext)
        (Real.sqrt (gpPosteriorVar k noiseVar pts x tNext)) β := rfl

/-- Step selector for the `R-EI` baseline: returns the supplied random candidate `randX` when more
than one evaluation remains (`rem > 1`), and switches to a maximizer of `eiMuMaxObjective` on
the final evaluation (`rem ≤ 1`). -/
noncomputable def rEIStepSelect {X T : Type*} (k : (X × T) → (X × T) → ℝ)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T) (obs : Fin n → ℝ)
    (tNext : T) (Xset : Set X) (hX_ne : Xset.Nonempty) (randX : X) (rem : ℕ) : X := by
  classical
  exact if rem ≤ 1 then
    if h : ∃ x ∈ Xset, IsMaxOn (eiMuMaxObjective k noiseVar pts obs tNext Xset) Xset x
    then Classical.choose h else hX_ne.some
  else randX

/-- Continuity and maximizer existence for `ucbObjective` over any nonempty compact set `Xset`. -/
theorem exists_isMaxOn_ucbObjective {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (tNext : T) (β : ℝ) {Xset : Set X}
    (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    (hk : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_diag : Continuous (fun x ↦ k (x, tNext) (x, tNext))) :
    ∃ xStar ∈ Xset, IsMaxOn (ucbObjective k noiseVar pts obs tNext β) Xset xStar := by
  have hμ := continuous_gpPosteriorMean_at noiseVar pts obs tNext hk
  have hσ := (continuous_gpPosteriorVar_at noiseVar pts tNext hk hk_diag).sqrt
  have hcont : Continuous (ucbObjective k noiseVar pts obs tNext β) := by
    have heq : ucbObjective k noiseVar pts obs tNext β =
        fun x ↦ gpPosteriorMean k noiseVar pts obs x tNext +
          Real.sqrt β * Real.sqrt (gpPosteriorVar k noiseVar pts x tNext) := by
      ext x
      rw [ucbObjective_def, timeDependentUCB_def]
    rw [heq]
    exact hμ.add (continuous_const.mul hσ)
  exact hX_comp.exists_isMaxOn hX_ne hcont.continuousOn

/-- Continuity and maximizer existence for `eiMuMaxObjective` over any nonempty compact set
`Xset` where the posterior variance $\sigma_n^2(\mathbf{x}, t_{\mathrm{next}}) > 0$. -/
theorem exists_isMaxOn_eiMuMaxObjective {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (tNext : T) {Xset : Set X}
    (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    (hvar_pos : ∀ x ∈ Xset, 0 < gpPosteriorVar k noiseVar pts x tNext)
    (hk : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_diag : Continuous (fun x ↦ k (x, tNext) (x, tNext))) :
    ∃ xStar ∈ Xset, IsMaxOn (eiMuMaxObjective k noiseVar pts obs tNext Xset) Xset xStar := by
  have hμ := continuous_gpPosteriorMean_at noiseVar pts obs tNext hk
  have hσ := (continuous_gpPosteriorVar_at noiseVar pts tNext hk hk_diag).sqrt
  let ξ := sSup ((fun xq ↦ gpPosteriorMean k noiseVar pts obs xq tNext) '' Xset)
  have hcont : ContinuousOn (eiMuMaxObjective k noiseVar pts obs tNext Xset) Xset := by
    have heq : Set.EqOn (eiMuMaxObjective k noiseVar pts obs tNext Xset)
        (fun x ↦
          let σ := Real.sqrt (gpPosteriorVar k noiseVar pts x tNext)
          let u := (gpPosteriorMean k noiseVar pts obs x tNext - ξ) / σ
          (gpPosteriorMean k noiseVar pts obs x tNext - ξ) *
              ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) u +
            σ * ProbabilityTheory.gaussianPDFReal 0 1 u) Xset := by
      intro x hx
      have hσ_pos : 0 < Real.sqrt (gpPosteriorVar k noiseVar pts x tNext) :=
        Real.sqrt_pos.mpr (hvar_pos x hx)
      rw [eiMuMaxObjective_def, maxExpectedImprovement_eq_closedForm _ hσ_pos]
    refine ContinuousOn.congr ?_ heq
    have hσ_nz : ∀ x ∈ Xset, Real.sqrt (gpPosteriorVar k noiseVar pts x tNext) ≠ 0 :=
      fun x hx ↦ (Real.sqrt_pos.mpr (hvar_pos x hx)).ne'
    have hu : ContinuousOn
        (fun x ↦ (gpPosteriorMean k noiseVar pts obs x tNext - ξ) /
          Real.sqrt (gpPosteriorVar k noiseVar pts x tNext)) Xset :=
      (hμ.sub continuous_const).continuousOn.div hσ.continuousOn hσ_nz
    have hcdf : ContinuousOn
        (fun x ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          ((gpPosteriorMean k noiseVar pts obs x tNext - ξ) /
            Real.sqrt (gpPosteriorVar k noiseVar pts x tNext))) Xset :=
      continuous_cdf_stdGaussian.continuousOn.comp hu (fun _ _ ↦ Set.mem_univ _)
    have hpdf_cont : Continuous (ProbabilityTheory.gaussianPDFReal 0 1) := by
      have hpdf_eq : ProbabilityTheory.gaussianPDFReal 0 1 =
          fun y ↦ (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(y - 0) ^ 2 / (2 * 1)) := by
        ext y
        simp [ProbabilityTheory.gaussianPDFReal_def]
      rw [hpdf_eq]
      exact continuous_const.mul
        (Real.continuous_exp.comp (((continuous_id.sub continuous_const).pow 2).neg.div_const _))
    have hpdf : ContinuousOn
        (fun x ↦ ProbabilityTheory.gaussianPDFReal 0 1
          ((gpPosteriorMean k noiseVar pts obs x tNext - ξ) /
            Real.sqrt (gpPosteriorVar k noiseVar pts x tNext))) Xset :=
      hpdf_cont.continuousOn.comp hu (fun _ _ ↦ Set.mem_univ _)
    exact ((hμ.sub continuous_const).continuousOn.mul hcdf).add (hσ.continuousOn.mul hpdf)
  exact hX_comp.exists_isMaxOn hX_ne hcont

/-- Continuity and maximizer existence for `piMuMaxObjective` over any nonempty compact set
`Xset` where the posterior variance $\sigma_n^2(\mathbf{x}, t_{\mathrm{next}}) > 0$. -/
theorem exists_isMaxOn_piMuMaxObjective {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (tNext : T) {Xset : Set X}
    (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    (hvar_pos : ∀ x ∈ Xset, 0 < gpPosteriorVar k noiseVar pts x tNext)
    (hk : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_diag : Continuous (fun x ↦ k (x, tNext) (x, tNext))) :
    ∃ xStar ∈ Xset, IsMaxOn (piMuMaxObjective k noiseVar pts obs tNext Xset) Xset xStar := by
  have hμ := continuous_gpPosteriorMean_at noiseVar pts obs tNext hk
  have hσ := (continuous_gpPosteriorVar_at noiseVar pts tNext hk hk_diag).sqrt
  let ξ := sSup ((fun xq ↦ gpPosteriorMean k noiseVar pts obs xq tNext) '' Xset)
  have hcont : ContinuousOn (piMuMaxObjective k noiseVar pts obs tNext Xset) Xset := by
    have heq : Set.EqOn (piMuMaxObjective k noiseVar pts obs tNext Xset)
        (fun x ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          ((gpPosteriorMean k noiseVar pts obs x tNext - ξ) /
            Real.sqrt (gpPosteriorVar k noiseVar pts x tNext))) Xset := by
      intro x hx
      have hσ_pos : 0 < Real.sqrt (gpPosteriorVar k noiseVar pts x tNext) :=
        Real.sqrt_pos.mpr (hvar_pos x hx)
      rw [piMuMaxObjective_def, timeDependentPI_eq_cdf _ hσ_pos]
    refine ContinuousOn.congr ?_ heq
    have hσ_nz : ∀ x ∈ Xset, Real.sqrt (gpPosteriorVar k noiseVar pts x tNext) ≠ 0 :=
      fun x hx ↦ (Real.sqrt_pos.mpr (hvar_pos x hx)).ne'
    have hu : ContinuousOn
        (fun x ↦ (gpPosteriorMean k noiseVar pts obs x tNext - ξ) /
          Real.sqrt (gpPosteriorVar k noiseVar pts x tNext)) Xset :=
      (hμ.sub continuous_const).continuousOn.div hσ.continuousOn hσ_nz
    exact continuous_cdf_stdGaussian.continuousOn.comp hu (fun _ _ ↦ Set.mem_univ _)
  exact hX_comp.exists_isMaxOn hX_ne hcont

/-- Nonpositivity of `normalizedSimpleRegret` for the final decision $\mathbf{x}_T^*$ returned
by `r2leyTrajectory` over $M > 0$ steps whenever the oracle payoff on $\mathcal{X}$ at $T$ is
bounded by $f_{\min}$ and $f_{\max}$ with $f_{\mathrm{val}} < f_{\max}$. -/
theorem normalizedSimpleRegret_r2leyTrajectory_nonpos {X T : Type*} [TopologicalSpace X]
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p) (noiseVar : ℝ)
    (observe : ℕ → X → T → ℝ) (tSched : ℕ → T) (T_hor : T)
    {Xset : Set X} (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    (hs : ∀ (j : ℕ) (pts' : Fin j → X × T) (x : X),
      0 < gpObsVar k noiseVar pts' x (tSched j))
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hk_right : ∀ t p, Continuous (fun x ↦ k (x, t) p))
    (hk_joint : ∀ t, Continuous (fun p : X × X ↦ k (p.2, T_hor) (p.1, t)))
    (hk_diag : ∀ t, Continuous (fun x ↦ k (x, t) (x, t)))
    {M : ℕ} (hM : 0 < M) {n : ℕ} {pts : Fin n → X × T}
    (hK : (noisyCovMatrix k noiseVar pts).PosDef) (obs : Fin n → ℝ)
    {f : X → ℝ} {fMin fMax : ℝ}
    (hf_range : ∀ x ∈ Xset, fMin ≤ f x ∧ f x ≤ fMax)
    (hf_lt :
      f ((r2leyTrajectory k noiseVar observe tSched T_hor Xset hX_ne M n pts obs).1
        ⟨n + M - 1, by omega⟩).1 < fMax) :
    normalizedSimpleRegret fMax fMin
      (f ((r2leyTrajectory k noiseVar observe tSched T_hor Xset hX_ne M n pts obs).1
        ⟨n + M - 1, by omega⟩).1) ≤ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  have hspec := r2leyTrajectory_spec hk noiseVar observe tSched T_hor hX_ne hX_comp hs hk_left
    hk_right hk_joint hk_diag (m + 1) hK obs (Nat.lt_succ_self m)
  have hidx : (⟨n + (m + 1) - 1, by omega⟩ : Fin (n + (m + 1))) = Fin.last (n + m) := by
    ext
    simp [Fin.last]
  have hx_mem :
      ((r2leyTrajectory k noiseVar observe tSched T_hor Xset hX_ne (m + 1) n pts obs).1
        ⟨n + (m + 1) - 1, by omega⟩).1 ∈ Xset := by
    rw [hidx]
    exact hspec.1
  exact normalizedSimpleRegret_nonpos (hf_range _ hx_mem).1 hf_lt

end BaselinesAndRegret

end Papers.arxiv_2006_08037
