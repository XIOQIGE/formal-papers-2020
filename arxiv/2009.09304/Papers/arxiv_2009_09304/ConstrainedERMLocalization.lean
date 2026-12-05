module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Vaškevičius, Nikita Zhivotovskiy,
   "Suboptimality of constrained least squares and improvements via non-linear predictors",
   arXiv:2009.09304v2 (https://arxiv.org/abs/2009.09304; DOI: 10.3150/22-bej1465; preprint
   2020, rev. 2021; Bernoulli 29(1), 473–495, 2023). Original paper copyright (c) 2020–2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_09304.EstimatorDefs

import PaperLib.Probability.PacBayes.RankOneQuadratic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Constrained Least Squares Localization and Quadratic Fixed-Point Bound

This module formalizes measurable minimum-norm constrained empirical risk minimization selection,
deterministic star-shapedness localization into empirical quadratic and multiplier processes, and
the expected localized quadratic fixed-point bound from Vaškevičius and Zhivotovskiy,
*Suboptimality of constrained least squares and improvements via non-linear predictors*
(`arXiv:2009.09304v2`, *Bernoulli* 29(1), 2023) in Lean 4 under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_09304.exists_measurable_isConstrainedERM`,
  `Papers.arxiv_2009_09304.integrable_risk_comp_of_aemeasurable`: Borel-measurable minimum-norm
  constrained ERM selection and excess-risk integrability.
- `Papers.arxiv_2009_09304.locBall`, `Papers.arxiv_2009_09304.locQuadSup`,
  `Papers.arxiv_2009_09304.locMultSup`, `Papers.arxiv_2009_09304.quadFixedPoint`,
  `Papers.arxiv_2009_09304.multFixedPoint`: localized `L_2(P)` balls, localized quadratic and
  multiplier suprema, and their random fixed points `s^*_𝒬`, `s^*_ℳ`.
- `Papers.arxiv_2009_09304.measurable_quadFixedPoint`,
  `Papers.arxiv_2009_09304.measurable_multFixedPoint`: Borel measurability of the localized
  quadratic and multiplier fixed points.
- `Papers.arxiv_2009_09304.risk_sub_le_three_max_fixedPoint_sq`,
  `Papers.arxiv_2009_09304.risk_sub_le_three_add_fixedPoint_sq`: deterministic star-shapedness
  localization bounding `R(ω̂) - R(ω^*) ≤ 3 max(s^*_ℳ, s^*_𝒬)^2 ≤ 3 (s^*_ℳ)^2 + 3 (s^*_𝒬)^2`.
- `Papers.arxiv_2009_09304.integrable_quadFixedPoint_sq`,
  `Papers.arxiv_2009_09304.integral_quadFixedPoint_sq_le`: expected localized quadratic fixed
  point bound via spectral ellipsoid rescaling and Oliveira's rank-one concentration inequality.

## Source correspondence

- Section 1.3 and Section 2.1 (Constrained ERM and Multiplier Identity):
  `exists_measurable_isConstrainedERM`, `integrable_risk_comp_of_aemeasurable`,
  `multiplierTerm_eq_div_regSampleMoment`.
- Section 4.1 (Localization and Quadratic Term): `locBall`, `locQuadSup`, `locMultSup`,
  `quadFixedPoint`, `multFixedPoint`, `risk_sub_le_three_max_fixedPoint_sq`,
  `risk_sub_le_three_add_fixedPoint_sq`, `integral_quadFixedPoint_sq_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2009_09304

private abbrev Sample (d n : ℕ) : Type := Fin n → EuclideanSpace ℝ (Fin d) × ℝ

/-! ### 1. Measurable Constrained ERM Selection and Excess-Risk Integrability -/

private lemma convexOn_empiricalSumSqLoss {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) : ConvexOn ℝ univ (empiricalSumSqLoss X Y) := by
  refine ⟨convex_univ, fun ω₁ _ ω₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, empiricalSumSqLoss_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlin : Y i - ⟪a • ω₁ + b • ω₂, X i⟫_ℝ =
      a * (Y i - ⟪ω₁, X i⟫_ℝ) + b * (Y i - ⟪ω₂, X i⟫_ℝ) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc Y i - (a * ⟪ω₁, X i⟫_ℝ + b * ⟪ω₂, X i⟫_ℝ)
        = (a + b) * Y i - (a * ⟪ω₁, X i⟫_ℝ + b * ⟪ω₂, X i⟫_ℝ) := by rw [hab, one_mul]
      _ = a * (Y i - ⟪ω₁, X i⟫_ℝ) + b * (Y i - ⟪ω₂, X i⟫_ℝ) := by ring
  rw [hlin]
  have hdiff : a * (Y i - ⟪ω₁, X i⟫_ℝ) ^ 2 + b * (Y i - ⟪ω₂, X i⟫_ℝ) ^ 2 -
      (a * (Y i - ⟪ω₁, X i⟫_ℝ) + b * (Y i - ⟪ω₂, X i⟫_ℝ)) ^ 2 =
      a * b * (⟪ω₁, X i⟫_ℝ - ⟪ω₂, X i⟫_ℝ) ^ 2 := by
    conv_lhs => rw [← one_mul (a * _ + b * _), ← hab]
    ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (⟪ω₁, X i⟫_ℝ - ⟪ω₂, X i⟫_ℝ))]

private lemma midpoint_norm_sq_identity {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ‖(2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v‖ ^ 2 =
      (2⁻¹ : ℝ) * ‖u‖ ^ 2 + (2⁻¹ : ℝ) * ‖v‖ ^ 2 - (4⁻¹ : ℝ) * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right]; norm_num; ring

private lemma regBallLoss_strong_convex {d n : ℕ} (s : Sample d n) {μ : ℝ}
    {u v : EuclideanSpace ℝ (Fin d)} :
    empiricalSumSqLoss (sampleCovariates s) (sampleResponses s)
        ((2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v) + μ * ‖(2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v‖ ^ 2 ≤
      (2⁻¹ : ℝ) * (empiricalSumSqLoss (sampleCovariates s) (sampleResponses s) u + μ * ‖u‖ ^ 2) +
        (2⁻¹ : ℝ) * (empiricalSumSqLoss (sampleCovariates s) (sampleResponses s) v + μ * ‖v‖ ^ 2) -
        (4⁻¹ : ℝ) * μ * ‖u - v‖ ^ 2 := by
  have hconv := (convexOn_empiricalSumSqLoss (sampleCovariates s) (sampleResponses s)).2
    (mem_univ u) (mem_univ v) (by positivity : (0 : ℝ) ≤ 2⁻¹) (by positivity : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num)
  simp only [smul_eq_mul] at hconv; rw [midpoint_norm_sq_identity]; linarith

private lemma tendsto_of_subseq_contradiction {α : Type*} [MetricSpace α] {u : ℕ → α} {a : α}
    (h : ∀ idx : ℕ → ℕ, StrictMono idx → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun m ↦ u (idx (ψ m))) atTop (𝓝 a)) : Tendsto u atTop (𝓝 a) := by
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, _, hsub⟩ := hnot
  let idx : ℕ → ℕ := fun m ↦ Nat.recOn m (hsub 0).choose (fun _ p ↦ (hsub (p + 1)).choose)
  have hidx_dist : ∀ m, ε ≤ dist (u (idx m)) a := fun m ↦ by
    cases m with | zero => exact (hsub 0).choose_spec.2 | succ _ => exact (hsub _).choose_spec.2
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_succ_le ((hsub (idx m + 1)).choose_spec.1)
  obtain ⟨ψ, _, hlim⟩ := h idx hidx_mono
  have hd : Tendsto (fun m ↦ dist (u (idx (ψ m))) a) atTop (𝓝 0) := by
    simpa [Function.comp_def, dist_self] using
      (continuous_id.dist (continuous_const (y := a))).continuousAt.tendsto.comp hlim
  linarith [ge_of_tendsto hd (Eventually.of_forall fun m ↦ hidx_dist (ψ m))]

private lemma exists_continuous_regBallMinimizer {d n : ℕ} {b μ : ℝ} (hb : 0 ≤ b) (hμ : 0 < μ) :
    ∃ f : Sample d n → EuclideanSpace ℝ (Fin d), Continuous f ∧ (∀ s, f s ∈ ballConstraint d b) ∧
      ∀ s, ∀ ω ∈ ballConstraint d b,
        empiricalSumSqLoss (sampleCovariates s) (sampleResponses s) (f s) + μ * ‖f s‖ ^ 2 ≤
          empiricalSumSqLoss (sampleCovariates s) (sampleResponses s) ω + μ * ‖ω‖ ^ 2 := by
  let F : Sample d n → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s ω ↦ empiricalSumSqLoss (sampleCovariates s) (sampleResponses s) ω + μ * ‖ω‖ ^ 2
  have hex : ∀ s, ∃ ω₀ ∈ ballConstraint d b, ∀ ω ∈ ballConstraint d b, F s ω₀ ≤ F s ω := fun s ↦ by
    obtain ⟨ω₀, hmem, hmin⟩ := (isCompact_ballConstraint d b).exists_isMinOn
      (nonempty_ballConstraint hb) ((continuous_empiricalSumSqLoss _ _).add
        (continuous_const.mul (continuous_norm.pow 2))).continuousOn
    exact ⟨ω₀, hmem, fun ω hω ↦ hmin hω⟩
  let f : Sample d n → EuclideanSpace ℝ (Fin d) := fun s ↦ (hex s).choose
  have hf_mem : ∀ s, f s ∈ ballConstraint d b := fun s ↦ (hex s).choose_spec.1
  have hf_min : ∀ s, ∀ ω ∈ ballConstraint d b, F s (f s) ≤ F s ω := fun s ↦ (hex s).choose_spec.2
  have hf_quad : ∀ s, ∀ ω ∈ ballConstraint d b,
      (2⁻¹ : ℝ) * μ * ‖ω - f s‖ ^ 2 ≤ F s ω - F s (f s) := fun s ω hω ↦ by
    have hmid_mem : (2⁻¹ : ℝ) • ω + (2⁻¹ : ℝ) • f s ∈ ballConstraint d b :=
      convex_ballConstraint d b hω (hf_mem s) (by positivity) (by positivity) (by norm_num)
    have hmin_mid := hf_min s _ hmid_mem
    have hsc := regBallLoss_strong_convex s (μ := μ) (u := ω) (v := f s)
    dsimp only [F] at hmin_mid ⊢; linarith
  refine ⟨f, SeqContinuous.continuous fun s_seq s₀ hs_lim ↦ ?_, hf_mem, hf_min⟩
  have hjoint : Continuous fun p : Sample d n × EuclideanSpace ℝ (Fin d) ↦ F p.1 p.2 := by
    dsimp only [F]
    simp_rw [empiricalSumSqLoss_def, sampleCovariates_apply, sampleResponses_apply]
    fun_prop
  have hdiff_lim : Tendsto (fun m ↦ F (s_seq m) (f (s_seq m)) - F s₀ (f (s_seq m))) atTop
      (𝓝 0) :=
    tendsto_of_subseq_contradiction fun idx hidx_mono ↦ by
      obtain ⟨ω_l, _, ψ, hψ_mono, hψ_lim⟩ :=
        (isCompact_ballConstraint d b).tendsto_subseq (fun m ↦ hf_mem (s_seq (idx m)))
      have hs_sub := hs_lim.comp (hidx_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
      have ht1 := (hjoint.continuousAt (x := (s₀, ω_l))).tendsto.comp (hs_sub.prodMk_nhds hψ_lim)
      have ht2 := (hjoint.continuousAt (x := (s₀, ω_l))).tendsto.comp
        ((tendsto_const_nhds (x := s₀)).prodMk_nhds hψ_lim)
      exact ⟨ψ, hψ_mono, by simpa [Function.comp_def] using ht1.sub ht2⟩
  let U_seq : ℕ → ℝ := fun m ↦
    F (s_seq m) (f s₀) - F s₀ (f s₀) - (F (s_seq m) (f (s_seq m)) - F s₀ (f (s_seq m)))
  have ht_s₀ : Tendsto (fun m ↦ F (s_seq m) (f s₀) - F s₀ (f s₀)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((hjoint.continuousAt (x := (s₀, f s₀))).tendsto.comp
      (hs_lim.prodMk_nhds (tendsto_const_nhds (x := f s₀)))).sub
      (tendsto_const_nhds (x := F s₀ (f s₀)))
  have hupper : Tendsto U_seq atTop (𝓝 0) := by simpa [U_seq] using ht_s₀.sub hdiff_lim
  have hbd : ∀ m, ‖f (s_seq m) - f s₀‖ ^ 2 ≤ (2⁻¹ * μ)⁻¹ * U_seq m := fun m ↦ by
    have hq := hf_quad s₀ (f (s_seq m)) (hf_mem (s_seq m))
    have hm := hf_min (s_seq m) (f s₀) (hf_mem s₀)
    have hle : (2⁻¹ * μ) * ‖f (s_seq m) - f s₀‖ ^ 2 ≤ U_seq m := by dsimp [U_seq]; linarith
    exact (le_inv_mul_iff₀' (by positivity : 0 < 2⁻¹ * μ)).mpr (by linarith)
  have hsq_zero := squeeze_zero (fun _ ↦ sq_nonneg _) hbd
    (by simpa using hupper.const_mul ((2⁻¹ * μ)⁻¹))
  have hsqrt := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsq_zero
  rw [Real.sqrt_zero] at hsqrt
  exact tendsto_iff_dist_tendsto_zero.mpr (hsqrt.congr fun _ ↦ by
    simp [Function.comp_apply, dist_eq_norm, Real.sqrt_sq (norm_nonneg _)])

/-- Existence of a **Borel-measurable** constrained empirical risk minimizer (selecting the unique
minimum-norm constrained ERM on `ballConstraint d b` for every sample) whenever `0 ≤ b`. -/
theorem exists_measurable_isConstrainedERM {d n : ℕ} {b : ℝ} (hb : 0 ≤ b) :
    ∃ ermSel : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d),
      Measurable ermSel ∧
      (∀ s, IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ermSel s)) ∧
      (∀ s, ∀ ω, IsConstrainedERM (sampleCovariates s) (sampleResponses s) b ω →
        ‖ermSel s‖ ≤ ‖ω‖) := by
  choose f_seq hf_cont hf_mem hf_min using fun k : ℕ ↦
    exists_continuous_regBallMinimizer (d := d) (n := n) hb (μ := ((k : ℝ) + 1)⁻¹) (by positivity)
  have hex_minNorm : ∀ s : Sample d n, ∃ ω₀,
      IsConstrainedERM (sampleCovariates s) (sampleResponses s) b ω₀ ∧
      ∀ ω, IsConstrainedERM (sampleCovariates s) (sampleResponses s) b ω → ‖ω₀‖ ≤ ‖ω‖ := fun s ↦ by
    obtain ⟨ω₁, hω₁⟩ := exists_isConstrainedERM (sampleCovariates s) (sampleResponses s) hb
    have hM_comp : IsCompact {ω ∈ ballConstraint d b |
        empiricalSumSqLoss (sampleCovariates s) (sampleResponses s) ω ≤
          empiricalSumSqLoss (sampleCovariates s) (sampleResponses s) ω₁} :=
      (isCompact_ballConstraint d b).of_isClosed_subset ((isClosed_ballConstraint d b).inter
        (isClosed_le (continuous_empiricalSumSqLoss _ _) continuous_const)) fun _ h ↦ h.1
    obtain ⟨ω₀, hω₀_m, hω₀_n⟩ := hM_comp.exists_isMinOn ⟨ω₁, hω₁.1, le_rfl⟩
      continuous_norm.continuousOn
    exact ⟨ω₀, ⟨hω₀_m.1, fun ω hω ↦ hω₀_m.2.trans (hω₁.2 ω hω)⟩,
      fun ω hω ↦ hω₀_n ⟨hω.1, hω.2 ω₁ hω₁.1⟩⟩
  choose ermSel herm_is herm_norm using hex_minNorm
  have herm_unique : ∀ s ω, IsConstrainedERM (sampleCovariates s) (sampleResponses s) b ω →
      ‖ω‖ ≤ ‖ermSel s‖ → ω = ermSel s := fun s ω hω hle ↦ by
    have hmid_mem : (2⁻¹ : ℝ) • ω + (2⁻¹ : ℝ) • ermSel s ∈ ballConstraint d b :=
      convex_ballConstraint d b hω.1 (herm_is s).1 (by positivity) (by positivity) (by norm_num)
    have hc := (convexOn_empiricalSumSqLoss (sampleCovariates s) (sampleResponses s)).2
      (mem_univ ω) (mem_univ (ermSel s)) (by positivity : (0 : ℝ) ≤ 2⁻¹)
      (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    have heq := le_antisymm (hω.2 _ (herm_is s).1) ((herm_is s).2 _ hω.1)
    simp only [smul_eq_mul] at hc
    have hmid_erm : IsConstrainedERM (sampleCovariates s) (sampleResponses s) b
        ((2⁻¹ : ℝ) • ω + (2⁻¹ : ℝ) • ermSel s) :=
      ⟨hmid_mem, fun u hu ↦ (by linarith : _ ≤ empiricalSumSqLoss _ _ (ermSel s)).trans
        ((herm_is s).2 u hu)⟩
    have hmid_sq := pow_le_pow_left₀ (norm_nonneg _) (herm_norm s _ hmid_erm) 2
    have hω_sq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [midpoint_norm_sq_identity] at hmid_sq
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (ω - ermSel s)]))
  have htendsto : ∀ s, Tendsto (fun k ↦ f_seq k s) atTop (𝓝 (ermSel s)) := fun s ↦
    tendsto_of_subseq_contradiction fun idx hidx_mono ↦ by
      obtain ⟨ω_lim, hω_lim_B, ψ, hψ_mono, hψ_lim⟩ :=
        (isCompact_ballConstraint d b).tendsto_subseq (fun m ↦ hf_mem (idx m) s)
      let sub_k : ℕ → ℕ := idx ∘ ψ
      have hsub_atTop := hidx_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop
      have hnorm_le_all : ∀ k : ℕ, ‖f_seq k s‖ ≤ ‖ermSel s‖ := fun k ↦ by
        have hsq : ‖f_seq k s‖ ^ 2 ≤ ‖ermSel s‖ ^ 2 :=
          le_of_mul_le_mul_left (a := ((k : ℝ) + 1)⁻¹)
            (by linarith [hf_min k s (ermSel s) (herm_is s).1, (herm_is s).2 _ (hf_mem k s)])
            (by positivity)
        nlinarith [norm_nonneg (f_seq k s), norm_nonneg (ermSel s)]
      have hnorm_lim : ‖ω_lim‖ ≤ ‖ermSel s‖ :=
        le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hψ_lim)
          (Eventually.of_forall fun m ↦ hnorm_le_all (sub_k m))
      have hinv_zero : Tendsto (fun m : ℕ ↦ ((sub_k m : ℝ) + 1)⁻¹ * ‖ermSel s‖ ^ 2) atTop
          (𝓝 0) := by
        simpa [sub_k] using (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop.comp hsub_atTop).atTop_add
            tendsto_const_nhds)).mul_const (‖ermSel s‖ ^ 2)
      have hrhs_lim := tendsto_const_nhds (x :=
        empiricalSumSqLoss (sampleCovariates s) (sampleResponses s) (ermSel s)).add hinv_zero
      rw [add_zero] at hrhs_lim
      have hloss_lim : empiricalSumSqLoss (sampleCovariates s) (sampleResponses s) ω_lim ≤
          empiricalSumSqLoss (sampleCovariates s) (sampleResponses s) (ermSel s) :=
        le_of_tendsto_of_tendsto' (((continuous_empiricalSumSqLoss _ _).continuousAt.tendsto
          ).comp hψ_lim) hrhs_lim fun m ↦ by
          have hmin_m := hf_min (sub_k m) s (ermSel s) (herm_is s).1
          have hnn : 0 ≤ ((sub_k m : ℝ) + 1)⁻¹ * ‖f_seq (sub_k m) s‖ ^ 2 := by positivity
          dsimp only [sub_k, Function.comp_apply] at hmin_m hnn ⊢; linarith
      have heq := herm_unique s ω_lim
        ⟨hω_lim_B, fun u hu ↦ hloss_lim.trans ((herm_is s).2 u hu)⟩ hnorm_lim
      exact ⟨ψ, hψ_mono, heq ▸ hψ_lim⟩
  exact ⟨ermSel, measurable_of_tendsto_metrizable (fun k ↦ (hf_cont k).measurable)
    (tendsto_pi_nhds.mpr htendsto), herm_is, herm_norm⟩

/-- Any `AEMeasurable` estimator taking values almost everywhere in `ballConstraint d b` has
integrable population risk on any finite measure space. -/
theorem integrable_risk_comp_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {b : ℝ} (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P)
    {ωHat : Ω → EuclideanSpace ℝ (Fin d)} (hmeas : AEMeasurable ωHat μ)
    (hball : ∀ᵐ ω₀ ∂μ, ωHat ω₀ ∈ ballConstraint d b) :
    Integrable (fun ω₀ ↦ risk P (ωHat ω₀)) μ := by
  have hcont := continuous_risk_of_memLp hX hY
  by_cases hb : 0 ≤ b
  · obtain ⟨ω_max, _, hmax⟩ := (isCompact_ballConstraint d b).exists_isMaxOn
      (nonempty_ballConstraint hb) hcont.continuousOn
    refine Integrable.of_bound (hcont.measurable.comp_aemeasurable hmeas).aestronglyMeasurable
      (risk P ω_max) ?_
    filter_upwards [hball] with ω₀ hω₀
    rw [Real.norm_of_nonneg (risk_nonneg P _)]; exact hmax hω₀
  · have hempty : ∀ᵐ ω₀ ∂μ, False := by
      filter_upwards [hball] with ω₀ hω₀
      linarith [norm_nonneg (ωHat ω₀), mem_ballConstraint_iff.mp hω₀]
    rw [ae_iff] at hempty; simp only [not_false_eq_true] at hempty
    rw [Measure.measure_univ_eq_zero.mp hempty]; exact integrable_zero_measure

/-- Expected excess-risk bound from an almost-everywhere upper bound by an integrable random
variable with nonnegative expectation, handling both integrable and non-integrable estimators. -/
theorem expected_risk_sub_le_of_ae_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {ωStar : EuclideanSpace ℝ (Fin d)} {ωHat : Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → ℝ} (hU_int : Integrable U μ) (hU_nn : 0 ≤ ∫ ω₀, U ω₀ ∂μ)
    (hle : ∀ᵐ ω₀ ∂μ, risk P (ωHat ω₀) - risk P ωStar ≤ U ω₀) :
    (∫ ω₀, risk P (ωHat ω₀) ∂μ) - risk P ωStar ≤ ∫ ω₀, U ω₀ ∂μ := by
  by_cases hint : Integrable (fun ω₀ ↦ risk P (ωHat ω₀)) μ
  · rw [show risk P ωStar = ∫ _ : Ω, risk P ωStar ∂μ by simp,
      ← integral_sub hint (integrable_const _)]
    exact integral_mono_ae (hint.sub (integrable_const _)) hU_int hle
  · rw [integral_undef hint, zero_sub]; linarith [risk_nonneg P ωStar]

/-- Single-index `regSampleMoment` form of `multiplierTerm`, matching
`(𝔼[ξ^2 Xᵀ Σ̂_μ⁻¹ X]) / n` for any sample index `i₀ : Fin n` when `0 < n` and `0 < μ`. -/
theorem multiplierTerm_eq_div_regSampleMoment {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hn : 0 < n) (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P)
    {μ : ℝ} (hμ : 0 < μ) (ωStar : EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) :
    multiplierTerm (n := n) P μ ωStar =
      (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        (noiseFunc ωStar (s i₀)) ^ 2 *
          ⟪(s i₀).1, (regSampleMoment (sampleCovariates s) μ)⁻¹.toEuclideanLin (s i₀).1⟫_ℝ
        ∂(Measure.pi fun _ : Fin n ↦ P)) / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [multiplierTerm_eq_single hn hX hY hμ ωStar i₀]
  have hpt : (fun s : Sample d n ↦
      (noiseFunc ωStar (s i₀)) ^ 2 *
        ⟪(s i₀).1, (regSampleMoment (sampleCovariates s) μ)⁻¹.toEuclideanLin (s i₀).1⟫_ℝ) =
      fun s ↦ (n : ℝ) * ((noiseFunc ωStar (s i₀)) ^ 2 *
        empiricalLeverage (fun k ↦ (s k).1) μ i₀) := by
    ext s
    rw [inv_regSampleMoment hn, map_smul, LinearMap.smul_apply, real_inner_smul_right,
      sampleCovariates_def, empiricalLeverage_def]; ring
  rw [hpt, integral_const_mul, mul_div_cancel_left₀ _ hn']

/-! ### 2. Localization Functionals, Star-Shapedness, and Deterministic Fixed-Point Bound -/

/-- Localized `L_2(P)` ball `{ω ∈ ballConstraint d b | √(𝔼 𝒬_{ω - ωStar}) ≤ t}` of radius `t`
around `ωStar` inside `ballConstraint d b`. -/
def locBall {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ωStar : EuclideanSpace ℝ (Fin d)) (b t : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ω ∈ ballConstraint d b | Real.sqrt (popQuadraticProcess P (ω - ωStar)) ≤ t}

/-- Definitional expansion of `locBall`. -/
theorem locBall_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ωStar : EuclideanSpace ℝ (Fin d)) (b t : ℝ) :
    locBall P ωStar b t =
      {ω ∈ ballConstraint d b | Real.sqrt (popQuadraticProcess P (ω - ωStar)) ≤ t} := by rfl

/-- Membership in `locBall P ωStar b t` via `Real.sqrt (popQuadraticProcess P (ω - ωStar)) ≤ t`. -/
@[simp, grind =]
theorem mem_locBall_iff {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {ωStar ω : EuclideanSpace ℝ (Fin d)} {b t : ℝ} :
    ω ∈ locBall P ωStar b t ↔
      ω ∈ ballConstraint d b ∧ Real.sqrt (popQuadraticProcess P (ω - ωStar)) ≤ t := by rfl

/-- Localized empirical quadratic process supremum over `locBall P ωStar b t`. -/
def locQuadSup {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ωStar : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (t : ℝ) : ℝ :=
  sSup ((fun ω ↦ |empQuadraticProcess (sampleCovariates s) (ω - ωStar) -
    popQuadraticProcess P (ω - ωStar)|) '' locBall P ωStar b t)

/-- Definitional expansion of `locQuadSup`. -/
theorem locQuadSup_def {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ωStar : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (t : ℝ) :
    locQuadSup P ωStar b s t =
      sSup ((fun ω ↦ |empQuadraticProcess (sampleCovariates s) (ω - ωStar) -
        popQuadraticProcess P (ω - ωStar)|) '' locBall P ωStar b t) := by rfl

/-- Localized empirical multiplier process supremum over `locBall P ωStar b t`. -/
def locMultSup {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ωStar : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (t : ℝ) : ℝ :=
  sSup ((fun ω ↦ |empMultiplierProcess (sampleCovariates s) (sampleResponses s) ωStar (ω - ωStar) -
    popMultiplierProcess P ωStar (ω - ωStar)|) '' locBall P ωStar b t)

/-- Definitional expansion of `locMultSup`. -/
theorem locMultSup_def {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ωStar : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (t : ℝ) :
    locMultSup P ωStar b s t =
      sSup ((fun ω ↦
        |empMultiplierProcess (sampleCovariates s) (sampleResponses s) ωStar (ω - ωStar) -
          popMultiplierProcess P ωStar (ω - ωStar)|) '' locBall P ωStar b t) := by rfl

/-- Random quadratic fixed point `s^*_𝒬 = inf {t > 0 | locQuadSup P ωStar b s t ≤ t^2 / 10}`. -/
def quadFixedPoint {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ωStar : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ locQuadSup P ωStar b s t ≤ t ^ 2 / 10}

/-- Definitional expansion of `quadFixedPoint`. -/
theorem quadFixedPoint_def {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ωStar : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    quadFixedPoint P ωStar b s =
      sInf {t : ℝ | 0 < t ∧ locQuadSup P ωStar b s t ≤ t ^ 2 / 10} := by rfl

/-- Random multiplier fixed point `s^*_ℳ = inf {t > 0 | locMultSup P ωStar b s t ≤ t^2 / 10}`. -/
def multFixedPoint {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ωStar : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ locMultSup P ωStar b s t ≤ t ^ 2 / 10}

/-- Definitional expansion of `multFixedPoint`. -/
theorem multFixedPoint_def {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ωStar : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    multFixedPoint P ωStar b s =
      sInf {t : ℝ | 0 < t ∧ locMultSup P ωStar b s t ≤ t ^ 2 / 10} := by rfl

private lemma popQuadraticProcess_nonneg {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ popQuadraticProcess P v := by
  rw [popQuadraticProcess_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma empQuadraticProcess_nonneg {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ empQuadraticProcess X v := by
  rw [empQuadraticProcess_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma popQuadraticProcess_smul {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    popQuadraticProcess P (c • v) = c ^ 2 * popQuadraticProcess P v := by
  simp_rw [popQuadraticProcess_def, real_inner_smul_left, mul_pow, integral_const_mul]

private lemma empQuadraticProcess_smul {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    empQuadraticProcess X (c • v) = c ^ 2 * empQuadraticProcess X v := by
  simp_rw [empQuadraticProcess_def, real_inner_smul_left, mul_pow, ← Finset.mul_sum]; ring

private lemma popMultiplierProcess_smul {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ωStar : EuclideanSpace ℝ (Fin d)) (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    popMultiplierProcess P ωStar (c • v) = c * popMultiplierProcess P ωStar v := by
  rw [popMultiplierProcess_def, popMultiplierProcess_def,
    show (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ 2 * (⟪ωStar, z.1⟫_ℝ - z.2) * ⟪c • v, z.1⟫_ℝ) =
      fun z ↦ c * (2 * (⟪ωStar, z.1⟫_ℝ - z.2) * ⟪v, z.1⟫_ℝ) by
      ext z; rw [real_inner_smul_left]; ring, integral_const_mul]

private lemma empMultiplierProcess_smul {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) (ωStar : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    empMultiplierProcess X Y ωStar (c • v) = c * empMultiplierProcess X Y ωStar v := by
  rw [empMultiplierProcess_def, empMultiplierProcess_def]
  have hsum : (∑ i : Fin n, 2 * (⟪ωStar, X i⟫_ℝ - Y i) * ⟪c • v, X i⟫_ℝ) =
      c * ∑ i : Fin n, 2 * (⟪ωStar, X i⟫_ℝ - Y i) * ⟪v, X i⟫_ℝ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_left]; ring
  rw [hsum]; ring

private def popCovMat {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    Matrix (Fin d) (Fin d) ℝ := fun j k ↦ ∫ z, z.1.ofLp j * z.1.ofLp k ∂P

private lemma isHermitian_popCovMat {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    (popCovMat P).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (by ext j k; simp [popCovMat, mul_comm])

private lemma inner_popCovMat_eq_popQuadraticProcess {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hX : MemLp Prod.fst 2 P)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (popCovMat P).toEuclideanLin v⟫_ℝ = popQuadraticProcess P v := by
  have hint : ∀ j k : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1.ofLp j * z.1.ofLp k) P := fun j k ↦ by
    have hm : ∀ a : Fin d, MemLp (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1.ofLp a) 2 P :=
      fun a ↦ by
        simpa [EuclideanSpace.inner_single_left] using
          memLp_inner_fst hX (EuclideanSpace.single a (1 : ℝ))
    exact (hm j).integrable_mul (hm k)
  rw [popQuadraticProcess_def]
  have hpt : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪v, z.1⟫_ℝ ^ 2) = fun z ↦
      ∑ j : Fin d, ∑ k : Fin d, (v.ofLp j * v.ofLp k) * (z.1.ofLp j * z.1.ofLp k) := by
    ext z; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpt, integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ (hint j k).const_mul _]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, popCovMat]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun k _ ↦ (hint j k).const_mul _, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul]; ring

/-- Continuity of `popQuadraticProcess P` under `MemLp Prod.fst 2 P`. -/
theorem continuous_popQuadraticProcess {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hX : MemLp Prod.fst 2 P) :
    Continuous (popQuadraticProcess P) := by
  have heq : popQuadraticProcess P = fun v ↦ ∑ j : Fin d,
      (∑ k : Fin d, popCovMat P j k * v.ofLp k) * v.ofLp j := by
    ext v; rw [← inner_popCovMat_eq_popQuadraticProcess hX v]
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]; fun_prop

/-- Continuity of `popMultiplierProcess P ωStar` under `MemLp Prod.fst 2 P` and
`HasSquareIntegrableResponse P`. -/
theorem continuous_popMultiplierProcess {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hX : MemLp Prod.fst 2 P)
    (hY : HasSquareIntegrableResponse P) (ωStar : EuclideanSpace ℝ (Fin d)) :
    Continuous (popMultiplierProcess P ωStar) := by
  have heq : popMultiplierProcess P ωStar = fun v ↦
      (risk P (v + ωStar) - risk P ωStar) - popQuadraticProcess P v := by
    ext v; have h := risk_sub_eq_popQuadratic_add_popMultiplier_of_memLp hX hY (v + ωStar) ωStar
    rw [add_sub_cancel_right] at h; linarith
  rw [heq]
  exact (((continuous_risk_of_memLp hX hY).comp (continuous_id.add continuous_const)).sub
    continuous_const).sub (continuous_popQuadraticProcess hX)

private lemma continuous_quadDev {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) (ωStar : EuclideanSpace ℝ (Fin d)) (s : Sample d n) :
    Continuous fun ω : EuclideanSpace ℝ (Fin d) ↦
      |empQuadraticProcess (sampleCovariates s) (ω - ωStar) -
        popQuadraticProcess P (ω - ωStar)| := by
  have hemp : Continuous fun ω : EuclideanSpace ℝ (Fin d) ↦
      empQuadraticProcess (sampleCovariates s) (ω - ωStar) := by
    simp_rw [empQuadraticProcess_def]; fun_prop
  exact continuous_abs.comp (hemp.sub
    ((continuous_popQuadraticProcess hX).comp (continuous_id.sub continuous_const)))

private lemma continuous_multDev {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P)
    (ωStar : EuclideanSpace ℝ (Fin d)) (s : Sample d n) :
    Continuous fun ω : EuclideanSpace ℝ (Fin d) ↦
      |empMultiplierProcess (sampleCovariates s) (sampleResponses s) ωStar (ω - ωStar) -
        popMultiplierProcess P ωStar (ω - ωStar)| := by
  have hemp : Continuous fun ω : EuclideanSpace ℝ (Fin d) ↦
      empMultiplierProcess (sampleCovariates s) (sampleResponses s) ωStar (ω - ωStar) := by
    simp_rw [empMultiplierProcess_def]; fun_prop
  exact continuous_abs.comp (hemp.sub
    ((continuous_popMultiplierProcess hX hY ωStar).comp (continuous_id.sub continuous_const)))

/-- The center `ωStar` belongs to `locBall P ωStar b t` whenever `ωStar ∈ ballConstraint d b` and
`0 ≤ t`. -/
theorem omegaStar_mem_locBall {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    {ωStar : EuclideanSpace ℝ (Fin d)} {b t : ℝ} (hStar : ωStar ∈ ballConstraint d b)
    (ht : 0 ≤ t) : ωStar ∈ locBall P ωStar b t :=
  ⟨hStar, by simp [popQuadraticProcess_def, ht]⟩

/-- Compactness of `locBall P ωStar b t` under `MemLp Prod.fst 2 P`. -/
theorem isCompact_locBall {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) (ωStar : EuclideanSpace ℝ (Fin d)) (b t : ℝ) :
    IsCompact (locBall P ωStar b t) :=
  (isCompact_ballConstraint d b).of_isClosed_subset
    ((isClosed_ballConstraint d b).inter (isClosed_le (Real.continuous_sqrt.comp
      ((continuous_popQuadraticProcess hX).comp (continuous_id.sub continuous_const)))
      continuous_const)) fun _ h ↦ h.1

/-- Squared-radius characterization of `locBall P ωStar b t` for `0 ≤ t`. -/
theorem mem_locBall_iff_sq {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {ωStar ω : EuclideanSpace ℝ (Fin d)} {b t : ℝ} (ht : 0 ≤ t) :
    ω ∈ locBall P ωStar b t ↔
      ω ∈ ballConstraint d b ∧ popQuadraticProcess P (ω - ωStar) ≤ t ^ 2 := by
  rw [mem_locBall_iff, Real.sqrt_le_left ht]

private lemma exists_locBall_radial_pullback {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {ωStar ω : EuclideanSpace ℝ (Fin d)}
    {b t : ℝ} (hStar : ωStar ∈ ballConstraint d b) (hω_B : ω ∈ ballConstraint d b)
    (ht : 0 < t) (hgt : t < Real.sqrt (popQuadraticProcess P (ω - ωStar))) :
    let s₀ := Real.sqrt (popQuadraticProcess P (ω - ωStar))
    ∃ ω_t ∈ locBall P ωStar b t, popQuadraticProcess P (ω_t - ωStar) = t ^ 2 ∧
      ω - ωStar = (s₀ / t) • (ω_t - ωStar) := by
  intro s₀
  have hs₀_pos : 0 < s₀ := ht.trans hgt
  let α : ℝ := t / s₀
  have hα_pos : 0 < α := div_pos ht hs₀_pos
  have hα_le1 : α ≤ 1 := (div_le_one hs₀_pos).mpr hgt.le
  let ω_t : EuclideanSpace ℝ (Fin d) := α • ω + (1 - α) • ωStar
  have hω_t_B : ω_t ∈ ballConstraint d b :=
    convex_ballConstraint d b hω_B hStar hα_pos.le (by linarith) (by ring)
  have hdiff_t : ω_t - ωStar = α • (ω - ωStar) := by
    ext i; simp only [ω_t, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hpop_t : popQuadraticProcess P (ω_t - ωStar) = t ^ 2 := by
    rw [hdiff_t, popQuadraticProcess_smul, ← Real.sq_sqrt (popQuadraticProcess_nonneg P _)]
    change α ^ 2 * s₀ ^ 2 = t ^ 2; dsimp [α]; field_simp [hs₀_pos.ne']
  have hmul1 : (s₀ / t) * α = 1 := by dsimp [α]; field_simp [ht.ne', hs₀_pos.ne']
  exact ⟨ω_t, (mem_locBall_iff_sq ht.le).mpr ⟨hω_t_B, hpop_t.le⟩, hpop_t,
    by rw [hdiff_t, smul_smul, hmul1, one_smul]⟩

/-- Boundedness above of the quadratic-process deviation image on `locBall P ωStar b t`. -/
theorem bddAbove_locQuadSup_image {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) (ωStar : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (t : ℝ) :
    BddAbove ((fun ω ↦ |empQuadraticProcess (sampleCovariates s) (ω - ωStar) -
      popQuadraticProcess P (ω - ωStar)|) '' locBall P ωStar b t) :=
  ((isCompact_locBall hX ωStar b t).image (continuous_quadDev hX ωStar s)).bddAbove

/-- Boundedness above of the multiplier-process deviation image on `locBall P ωStar b t`. -/
theorem bddAbove_locMultSup_image {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P)
    (ωStar : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (t : ℝ) :
    BddAbove ((fun ω ↦
      |empMultiplierProcess (sampleCovariates s) (sampleResponses s) ωStar (ω - ωStar) -
        popMultiplierProcess P ωStar (ω - ωStar)|) '' locBall P ωStar b t) :=
  ((isCompact_locBall hX ωStar b t).image (continuous_multDev hX hY ωStar s)).bddAbove

private lemma locQuadSup_le_mul_sq_of_le {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) {ωStar : EuclideanSpace ℝ (Fin d)} {b t u : ℝ}
    (hStar : ωStar ∈ ballConstraint d b) (ht : 0 < t) (htu : t ≤ u) (s : Sample d n) :
    locQuadSup P ωStar b s u ≤ (u / t) ^ 2 * locQuadSup P ωStar b s t := by
  have h1_le : 1 ≤ (u / t) ^ 2 := by have := (one_le_div ht).mpr htu; nlinarith
  have hqt_nn : 0 ≤ locQuadSup P ωStar b s t :=
    le_csSup_of_le (bddAbove_locQuadSup_image hX ωStar b s t)
      ⟨ωStar, omegaStar_mem_locBall P hStar ht.le, rfl⟩ (abs_nonneg _)
  refine csSup_le ⟨_, ⟨ωStar, omegaStar_mem_locBall P hStar (ht.le.trans htu), rfl⟩⟩ ?_
  rintro _ ⟨ω, ⟨hω_B, hω_u⟩, rfl⟩; dsimp only
  by_cases hs₀ : Real.sqrt (popQuadraticProcess P (ω - ωStar)) ≤ t
  · exact (le_csSup (bddAbove_locQuadSup_image hX ωStar b s t) ⟨ω, ⟨hω_B, hs₀⟩, rfl⟩).trans
      (le_mul_of_one_le_left hqt_nn h1_le)
  · obtain ⟨ω_t, hω_t_loc, _, hdiff_inv⟩ :=
      exists_locBall_radial_pullback hStar hω_B ht (lt_of_not_ge hs₀)
    have hle_t := le_csSup (bddAbove_locQuadSup_image hX ωStar b s t) ⟨ω_t, hω_t_loc, rfl⟩
    have hratio := pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hω_u ht.le) 2
    rw [hdiff_inv, empQuadraticProcess_smul, popQuadraticProcess_smul, ← mul_sub,
      abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hle_t (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hratio hqt_nn)

private lemma locMultSup_le_mul_of_le {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P)
    {ωStar : EuclideanSpace ℝ (Fin d)} {b t u : ℝ}
    (hStar : ωStar ∈ ballConstraint d b) (ht : 0 < t) (htu : t ≤ u) (s : Sample d n) :
    locMultSup P ωStar b s u ≤ (u / t) * locMultSup P ωStar b s t := by
  have h1_le : 1 ≤ u / t := (one_le_div ht).mpr htu
  have hmt_nn : 0 ≤ locMultSup P ωStar b s t :=
    le_csSup_of_le (bddAbove_locMultSup_image hX hY ωStar b s t)
      ⟨ωStar, omegaStar_mem_locBall P hStar ht.le, rfl⟩ (abs_nonneg _)
  refine csSup_le ⟨_, ⟨ωStar, omegaStar_mem_locBall P hStar (ht.le.trans htu), rfl⟩⟩ ?_
  rintro _ ⟨ω, ⟨hω_B, hω_u⟩, rfl⟩; dsimp only
  by_cases hs₀ : Real.sqrt (popQuadraticProcess P (ω - ωStar)) ≤ t
  · exact (le_csSup (bddAbove_locMultSup_image hX hY ωStar b s t) ⟨ω, ⟨hω_B, hs₀⟩, rfl⟩).trans
      (le_mul_of_one_le_left hmt_nn h1_le)
  · have hs₀_gt := lt_of_not_ge hs₀
    obtain ⟨ω_t, hω_t_loc, _, hdiff_inv⟩ := exists_locBall_radial_pullback hStar hω_B ht hs₀_gt
    have hle_t := le_csSup (bddAbove_locMultSup_image hX hY ωStar b s t) ⟨ω_t, hω_t_loc, rfl⟩
    have hratio := div_le_div_of_nonneg_right hω_u ht.le
    rw [hdiff_inv, empMultiplierProcess_smul, popMultiplierProcess_smul, ← mul_sub,
      abs_mul, abs_of_pos (div_pos (ht.trans hs₀_gt) ht)]
    exact (mul_le_mul_of_nonneg_left hle_t (by positivity)).trans
      (mul_le_mul_of_nonneg_right hratio hmt_nn)

private lemma exists_pos_sup_le_sq_div_ten {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {ωStar : EuclideanSpace ℝ (Fin d)} {b : ℝ} (hStar : ωStar ∈ ballConstraint d b)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    {t : ℝ | 0 < t ∧ sSup (g '' locBall P ωStar b t) ≤ t ^ 2 / 10}.Nonempty := by
  obtain ⟨ω_m, _, hmax⟩ := (isCompact_ballConstraint d b).exists_isMaxOn ⟨ωStar, hStar⟩
    hg.continuousOn
  let m₀ : ℝ := max 0 (g ω_m)
  let t₀ : ℝ := Real.sqrt (10 * m₀) + 1
  have ht₀_pos : 0 < t₀ := by positivity
  have hle_m₀ : sSup (g '' locBall P ωStar b t₀) ≤ m₀ := by
    refine csSup_le ⟨g ωStar, ⟨ωStar, omegaStar_mem_locBall P hStar ht₀_pos.le, rfl⟩⟩ ?_
    rintro _ ⟨ω, ⟨hω_B, _⟩, rfl⟩; exact (hmax hω_B).trans (le_max_right 0 _)
  exact ⟨t₀, ht₀_pos, hle_m₀.trans
    (by dsimp [t₀]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 10 * m₀),
      Real.sqrt_nonneg (10 * m₀)])⟩

/-- Nonnegativity of `quadFixedPoint P ωStar b s`. -/
theorem quadFixedPoint_nonneg {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) {ωStar : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (hStar : ωStar ∈ ballConstraint d b) (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    0 ≤ quadFixedPoint P ωStar b s :=
  le_csInf (exists_pos_sup_le_sq_div_ten hStar (continuous_quadDev hX ωStar s)) fun _ h ↦ h.1.le

/-- Nonnegativity of `multFixedPoint P ωStar b s`. -/
theorem multFixedPoint_nonneg {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P)
    {ωStar : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (hStar : ωStar ∈ ballConstraint d b) (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    0 ≤ multFixedPoint P ωStar b s :=
  le_csInf (exists_pos_sup_le_sq_div_ten hStar (continuous_multDev hX hY ωStar s)) fun _ h ↦ h.1.le

/-- Upper bound `quadFixedPoint P ωStar b s ≤ t` whenever `0 < t` and
`locQuadSup P ωStar b s t ≤ t ^ 2 / 10`. -/
theorem quadFixedPoint_le_of_locQuadSup_le {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {ωStar : EuclideanSpace ℝ (Fin d)}
    {b t : ℝ} {s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ} (ht : 0 < t)
    (hle : locQuadSup P ωStar b s t ≤ t ^ 2 / 10) :
    quadFixedPoint P ωStar b s ≤ t :=
  csInf_le (⟨0, fun _ h ↦ h.1.le⟩ : BddBelow {t | 0 < t ∧ locQuadSup P ωStar b s t ≤ t ^ 2 / 10})
    ⟨ht, hle⟩

/-- Upper bound `multFixedPoint P ωStar b s ≤ t` whenever `0 < t` and
`locMultSup P ωStar b s t ≤ t ^ 2 / 10`. -/
theorem multFixedPoint_le_of_locMultSup_le {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {ωStar : EuclideanSpace ℝ (Fin d)}
    {b t : ℝ} {s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ} (ht : 0 < t)
    (hle : locMultSup P ωStar b s t ≤ t ^ 2 / 10) :
    multFixedPoint P ωStar b s ≤ t :=
  csInf_le (⟨0, fun _ h ↦ h.1.le⟩ : BddBelow {t | 0 < t ∧ locMultSup P ωStar b s t ≤ t ^ 2 / 10})
    ⟨ht, hle⟩

/-- Upward star-shapedness propagation for `quadFixedPoint`: if `quadFixedPoint P ωStar b s < u`,
then `0 < u` and `locQuadSup P ωStar b s u ≤ u ^ 2 / 10`. -/
theorem locQuadSup_le_of_quadFixedPoint_lt {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hX : MemLp Prod.fst 2 P)
    {ωStar : EuclideanSpace ℝ (Fin d)} {b u : ℝ} (hStar : ωStar ∈ ballConstraint d b)
    {s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ} (hu : quadFixedPoint P ωStar b s < u) :
    0 < u ∧ locQuadSup P ωStar b s u ≤ u ^ 2 / 10 := by
  obtain ⟨t, ⟨ht_pos, ht_le⟩, htu⟩ := (csInf_lt_iff
    (⟨0, fun _ h ↦ h.1.le⟩ : BddBelow {t | 0 < t ∧ locQuadSup P ωStar b s t ≤ t ^ 2 / 10})
    (exists_pos_sup_le_sq_div_ten hStar (continuous_quadDev hX ωStar s))).mp hu
  refine ⟨ht_pos.trans htu, (locQuadSup_le_mul_sq_of_le hX hStar ht_pos htu.le s).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left ht_le (sq_nonneg _)).trans_eq (by field_simp [ht_pos.ne'])

/-- Upward star-shapedness propagation for `multFixedPoint`: if `multFixedPoint P ωStar b s < u`,
then `0 < u` and `locMultSup P ωStar b s u ≤ u ^ 2 / 10`. -/
theorem locMultSup_le_of_multFixedPoint_lt {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hX : MemLp Prod.fst 2 P)
    (hY : HasSquareIntegrableResponse P) {ωStar : EuclideanSpace ℝ (Fin d)} {b u : ℝ}
    (hStar : ωStar ∈ ballConstraint d b)
    {s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ} (hu : multFixedPoint P ωStar b s < u) :
    0 < u ∧ locMultSup P ωStar b s u ≤ u ^ 2 / 10 := by
  obtain ⟨t, ⟨ht_pos, ht_le⟩, htu⟩ := (csInf_lt_iff
    (⟨0, fun _ h ↦ h.1.le⟩ : BddBelow {t | 0 < t ∧ locMultSup P ωStar b s t ≤ t ^ 2 / 10})
    (exists_pos_sup_le_sq_div_ten hStar (continuous_multDev hX hY ωStar s))).mp hu
  have hu_pos : 0 < u := ht_pos.trans htu
  refine ⟨hu_pos, (locMultSup_le_mul_of_le hX hY hStar ht_pos htu.le s).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left ht_le (by positivity)).trans
    ((by field_simp [ht_pos.ne'] : (u / t) * (t ^ 2 / 10) = u * t / 10).trans_le (by nlinarith))

private lemma measurable_sSup_locBall {S : Type*} [MeasurableSpace S] {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hX : MemLp Prod.fst 2 P)
    {ωStar : EuclideanSpace ℝ (Fin d)} {b t : ℝ} (hStar : ωStar ∈ ballConstraint d b)
    (ht : 0 ≤ t) {F : S → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_ω : ∀ s, Continuous (F s)) (hF_s : ∀ ω, Measurable fun s ↦ F s ω) :
    Measurable fun s ↦ sSup ((F s) '' locBall P ωStar b t) := by
  let K := locBall P ωStar b t
  have hK_ne : K.Nonempty := ⟨ωStar, omegaStar_mem_locBall P hStar ht⟩
  let _ : Nonempty K := hK_ne.to_subtype
  let seq : ℕ → K := TopologicalSpace.denseSeq K
  have hdense : DenseRange seq := TopologicalSpace.denseRange_denseSeq K
  have hK_comp := isCompact_locBall hX ωStar b t
  have heq : (fun s ↦ sSup ((F s) '' K)) = fun s ↦ ⨆ k : ℕ, F s (seq k).1 := by
    ext s
    have hbdd_K : BddAbove ((F s) '' K) := (hK_comp.image (hF_ω s)).bddAbove
    have hbdd_seq : BddAbove (range fun k : ℕ ↦ F s (seq k).1) :=
      hbdd_K.mono (by rintro _ ⟨k, rfl⟩; exact ⟨(seq k).1, (seq k).2, rfl⟩)
    refine le_antisymm (csSup_le (hK_ne.image (F s)) ?_)
      (ciSup_le fun k ↦ le_csSup hbdd_K ⟨(seq k).1, (seq k).2, rfl⟩)
    rintro _ ⟨ω, hω, rfl⟩
    refine le_of_forall_pos_lt_add fun ε _ ↦ ?_
    have hopen : IsOpen {x : K | F s ω < F s x.1 + ε} :=
      isOpen_lt continuous_const (((hF_ω s).comp continuous_subtype_val).add continuous_const)
    obtain ⟨k, hk⟩ := hdense.exists_mem_open hopen ⟨⟨ω, hω⟩, by dsimp; linarith⟩
    have hci := le_ciSup hbdd_seq k; dsimp at hk; linarith
  rw [heq]; exact Measurable.iSup fun k ↦ hF_s (seq k).1

private lemma measurable_sInf_upward_ray {S : Type*} [MeasurableSpace S]
    {G : S → ℝ → ℝ} {fp : S → ℝ} (hmeas : ∀ t : ℝ, 0 < t → Measurable fun s ↦ G s t)
    (hle_iff : ∀ s u, fp s < u → 0 < u ∧ G s u ≤ u ^ 2 / 10)
    (hge_of : ∀ s t, 0 < t → G s t ≤ t ^ 2 / 10 → fp s ≤ t) : Measurable fp := by
  refine measurable_of_Iio fun c ↦ ?_
  have hset : fp ⁻¹' Iio c =
      ⋃ q : ℚ, if 0 < (q : ℝ) ∧ (q : ℝ) < c then {s | G s (q : ℝ) ≤ (q : ℝ) ^ 2 / 10} else ∅ := by
    ext s; simp only [mem_preimage, mem_Iio, mem_iUnion]
    refine ⟨fun hlt ↦ ?_, fun ⟨q, hq_mem⟩ ↦ ?_⟩
    · obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hlt
      have hq_spec := hle_iff s (q : ℝ) hq_gt
      refine ⟨q, ?_⟩; split_ifs with hq
      · exact hq_spec.2
      · exact absurd ⟨hq_spec.1, hq_lt⟩ hq
    · split_ifs at hq_mem with hq
      · exact (hge_of s (q : ℝ) hq.1 hq_mem).trans_lt hq.2
      · exact False.elim hq_mem
  rw [hset]; refine MeasurableSet.iUnion fun q ↦ ?_
  split_ifs with hq
  · exact measurableSet_le (hmeas (q : ℝ) hq.1) measurable_const
  · exact MeasurableSet.empty

/-- Borel measurability of `quadFixedPoint P ωStar b`. -/
theorem measurable_quadFixedPoint {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) {ωStar : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (hStar : ωStar ∈ ballConstraint d b) :
    Measurable (quadFixedPoint (n := n) P ωStar b) :=
  measurable_sInf_upward_ray
    (fun _ ht ↦ measurable_sSup_locBall hX hStar ht.le (continuous_quadDev hX ωStar) fun ω ↦ by
      have hc : Continuous fun s : Sample d n ↦
          |empQuadraticProcess (sampleCovariates s) (ω - ωStar) -
            popQuadraticProcess P (ω - ωStar)| := by
        simp_rw [empQuadraticProcess_def, sampleCovariates_apply]; fun_prop
      exact hc.measurable)
    (fun _ _ ↦ locQuadSup_le_of_quadFixedPoint_lt hX hStar)
    (fun _ _ ↦ quadFixedPoint_le_of_locQuadSup_le)

/-- Borel measurability of `multFixedPoint P ωStar b`. -/
theorem measurable_multFixedPoint {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P)
    {ωStar : EuclideanSpace ℝ (Fin d)} {b : ℝ} (hStar : ωStar ∈ ballConstraint d b) :
    Measurable (multFixedPoint (n := n) P ωStar b) :=
  measurable_sInf_upward_ray
    (fun _ ht ↦ measurable_sSup_locBall hX hStar ht.le (continuous_multDev hX hY ωStar) fun ω ↦ by
      have hc : Continuous fun s : Sample d n ↦
          |empMultiplierProcess (sampleCovariates s) (sampleResponses s) ωStar (ω - ωStar) -
            popMultiplierProcess P ωStar (ω - ωStar)| := by
        simp_rw [empMultiplierProcess_def, sampleCovariates_apply, sampleResponses_apply]
        fun_prop
      exact hc.measurable)
    (fun _ _ ↦ locMultSup_le_of_multFixedPoint_lt hX hY hStar)
    (fun _ _ ↦ multFixedPoint_le_of_locMultSup_le)

private lemma empExcessLoss_pos_of_loc_bounds {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {b u : ℝ}
    {ωStar : EuclideanSpace ℝ (Fin d)} (hOpt : IsOptimalPredictor P b ωStar)
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P) {s : Sample d n}
    (hu_pos : 0 < u) (hQ : locQuadSup P ωStar b s u ≤ u ^ 2 / 10)
    (hM : locMultSup P ωStar b s u ≤ u ^ 2 / 10)
    {ω : EuclideanSpace ℝ (Fin d)} (hω_B : ω ∈ ballConstraint d b)
    (hω_gt : u < Real.sqrt (popQuadraticProcess P (ω - ωStar))) :
    0 < empExcessLoss (sampleCovariates s) (sampleResponses s) ωStar ω := by
  let s' : ℝ := Real.sqrt (popQuadraticProcess P (ω - ωStar))
  obtain ⟨ω_u, hω_u_loc, hpop_u, hdiff_inv⟩ :=
    exists_locBall_radial_pullback hOpt.1 hω_B hu_pos hω_gt
  have hQ_pt :=
    (le_csSup (bddAbove_locQuadSup_image hX ωStar b s u) ⟨ω_u, hω_u_loc, rfl⟩).trans hQ
  have hM_pt :=
    (le_csSup (bddAbove_locMultSup_image hX hY ωStar b s u) ⟨ω_u, hω_u_loc, rfl⟩).trans hM
  have hbern := empExcessLoss_centered_ge_of_memLp hOpt hX hY
    (sampleCovariates s) (sampleResponses s) hω_u_loc.1
  have hloss_u_pos : 0 < empExcessLoss (sampleCovariates s) (sampleResponses s) ωStar ω_u := by
    linarith [neg_le_of_abs_le hQ_pt, neg_le_of_abs_le hM_pt, sq_pos_of_pos hu_pos]
  have hc_gt1 : 1 < s' / u := (one_lt_div hu_pos).mpr hω_gt
  have hemp_q_nn := empQuadraticProcess_nonneg (sampleCovariates s) (ω_u - ωStar)
  rw [empExcessLoss_eq_add, hdiff_inv, empQuadraticProcess_smul, empMultiplierProcess_smul]
  rw [empExcessLoss_eq_add] at hloss_u_pos
  have hq_mono := mul_le_mul_of_nonneg_right (by nlinarith : s' / u ≤ (s' / u) ^ 2) hemp_q_nn
  exact (mul_pos (by linarith) hloss_u_pos).trans_le (by linarith)

/-- **Deterministic constrained ERM localization bound**: for every sample `s` and every
constrained ERM `ωHat` over `ballConstraint d b`, both `𝔼 𝒬_{ωHat - ωStar}` and
`(R(ωHat) - R(ωStar)) / 3` are bounded by `max (multFixedPoint s) (quadFixedPoint s) ^ 2`. -/
theorem risk_sub_le_three_max_fixedPoint_sq {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {b : ℝ}
    {ωStar ωHat : EuclideanSpace ℝ (Fin d)} (hOpt : IsOptimalPredictor P b ωStar)
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P)
    {s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ}
    (hERM : IsConstrainedERM (sampleCovariates s) (sampleResponses s) b ωHat) :
    popQuadraticProcess P (ωHat - ωStar) ≤
        max (multFixedPoint P ωStar b s) (quadFixedPoint P ωStar b s) ^ 2 ∧
      risk P ωHat - risk P ωStar ≤
        3 * max (multFixedPoint P ωStar b s) (quadFixedPoint P ωStar b s) ^ 2 := by
  let m : ℝ := max (multFixedPoint P ωStar b s) (quadFixedPoint P ωStar b s)
  have hfor_u : ∀ u > m,
      popQuadraticProcess P (ωHat - ωStar) ≤ u ^ 2 ∧ risk P ωHat - risk P ωStar ≤ 3 * u ^ 2 := by
    intro u hu
    have hu_Q := locQuadSup_le_of_quadFixedPoint_lt hX hOpt.1 ((le_max_right _ _).trans_lt hu)
    have hu_M := locMultSup_le_of_multFixedPoint_lt hX hY hOpt.1 ((le_max_left _ _).trans_lt hu)
    have hsqrt_le : Real.sqrt (popQuadraticProcess P (ωHat - ωStar)) ≤ u := by
      by_contra hgt; push Not at hgt
      linarith [empExcessLoss_pos_of_loc_bounds hOpt hX hY hu_Q.1 hu_Q.2 hu_M.2 hERM.1 hgt,
        hERM.empExcessLoss_le_zero hOpt.1]
    have hloc : ωHat ∈ locBall P ωStar b u := ⟨hERM.1, hsqrt_le⟩
    have hpop_le := ((mem_locBall_iff_sq hu_Q.1.le).mp hloc).2
    refine ⟨hpop_le, ?_⟩
    by_contra hrisk_gt; push Not at hrisk_gt
    have hdecomp := risk_sub_eq_popQuadratic_add_popMultiplier_of_memLp hX hY ωHat ωStar
    have hM_dev :=
      (le_csSup (bddAbove_locMultSup_image hX hY ωStar b s u) ⟨ωHat, hloc, rfl⟩).trans hu_M.2
    have hloss_le := hERM.empExcessLoss_le_zero hOpt.1
    rw [empExcessLoss_eq_add] at hloss_le
    linarith [empQuadraticProcess_nonneg (sampleCovariates s) (ωHat - ωStar),
      neg_le_of_abs_le hM_dev, sq_pos_of_pos hu_Q.1]
  have hlim : Tendsto (fun k : ℕ ↦ (m + ((k : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 (m ^ 2)) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds (x := m).add hinv).pow 2
  have hgt : ∀ k : ℕ, m < m + ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]
  exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k ↦ (hfor_u _ (hgt k)).1,
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim.const_mul 3) fun k ↦ (hfor_u _ (hgt k)).2⟩

/-- Additive form of `risk_sub_le_three_max_fixedPoint_sq`:
`risk P ωHat - risk P ωStar ≤ 3 * (multFixedPoint s) ^ 2 + 3 * (quadFixedPoint s) ^ 2`. -/
theorem risk_sub_le_three_add_fixedPoint_sq {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {b : ℝ}
    {ωStar ωHat : EuclideanSpace ℝ (Fin d)} (hOpt : IsOptimalPredictor P b ωStar)
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P)
    {s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ}
    (hERM : IsConstrainedERM (sampleCovariates s) (sampleResponses s) b ωHat) :
    risk P ωHat - risk P ωStar ≤
      3 * (multFixedPoint P ωStar b s) ^ 2 + 3 * (quadFixedPoint P ωStar b s) ^ 2 := by
  refine (risk_sub_le_three_max_fixedPoint_sq hOpt hX hY hERM).2.trans ?_
  have hM_nn := multFixedPoint_nonneg hX hY hOpt.1 s
  have hQ_nn := quadFixedPoint_nonneg hX hOpt.1 s
  rcases max_cases (multFixedPoint P ωStar b s) (quadFixedPoint P ωStar b s) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; nlinarith [sq_nonneg (quadFixedPoint P ωStar b s)]
  · rw [h]; nlinarith [sq_nonneg (multFixedPoint P ωStar b s)]

/-! ### 3. Localized Quadratic Process Bound via Eigenbasis Rescaling and Oliveira's Inequality -/

private lemma exists_ellipsoid_rescaling {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hX : MemLp Prod.fst 2 P)
    {ωStar : EuclideanSpace ℝ (Fin d)} {b t : ℝ} (hStar : ωStar ∈ ballConstraint d b)
    (hb : 0 < b) (ht : 0 < t) :
    ∃ (Φ Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), Continuous Φ ∧
      (∀ x u, ⟪Φ x, Ψ u⟫_ℝ = ⟪x, u⟫_ℝ) ∧ (∀ x, ‖Φ x‖ ≤ (2 * b / t) * ‖x‖) ∧
      (∀ v, ∫ z, ⟪Φ z.1, v⟫_ℝ ^ 2 ∂P ≤ 1 ^ 2 * ‖v‖ ^ 2) ∧
      (∀ ω ∈ locBall P ωStar b t, ‖Ψ (ω - ωStar)‖ ^ 2 ≤ 2 * t ^ 2) := by
  let hH := isHermitian_popCovMat P
  let e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := hH.eigenvectorBasis
  have heig_nn : ∀ i : Fin d, 0 ≤ hH.eigenvalues i := fun i ↦ by
    have hq := inner_popCovMat_eq_popQuadraticProcess hX (e i)
    rw [hH.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq,
      real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow,
      mul_one] at hq
    exact hq ▸ popQuadraticProcess_nonneg P (e i)
  have hpop_sum : ∀ u, popQuadraticProcess P u =
      ∑ i, hH.eigenvalues i * ⟪e i, u⟫_ℝ ^ 2 := fun u ↦ by
    rw [← inner_popCovMat_eq_popQuadraticProcess hX u]; conv_lhs => rw [← e.sum_repr' u]
    have hspec := hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun i ↦ ⟪e i, u⟫_ℝ)
    dsimp [e] at hspec ⊢
    simpa only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs] using hspec
  have hnorm_sum : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 = ∑ i, ⟪e i, u⟫_ℝ ^ 2 := fun u ↦ by
    rw [← real_inner_self_eq_norm_sq]; conv_lhs => rw [← e.sum_repr' u]
    rw [e.orthonormal.inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq]
  let lam_i : Fin d → ℝ := fun i ↦ Real.sqrt (hH.eigenvalues i)
  let α : Fin d → ℝ := fun i ↦ if t ≤ 2 * b * lam_i i then (lam_i i)⁻¹ else 2 * b / t
  let β : Fin d → ℝ := fun i ↦ if t ≤ 2 * b * lam_i i then lam_i i else t / (2 * b)
  have hαβ : ∀ i, α i * β i = 1 := fun i ↦ by
    dsimp only [α, β]; split_ifs with hi
    · exact inv_mul_cancel₀ (by nlinarith : 0 < lam_i i).ne'
    · field_simp [hb.ne', ht.ne']
  have hα_nn : ∀ i, 0 ≤ α i := fun i ↦ by dsimp only [α]; split_ifs <;> positivity
  have hα_le : ∀ i, α i ≤ 2 * b / t := fun i ↦ by
    dsimp only [α]; split_ifs with hi
    · exact (inv_le_iff_one_le_mul₀' (by nlinarith : 0 < lam_i i)).mpr
        (by rw [← mul_div_assoc, one_le_div ht]; linarith)
    · exact le_rfl
  have hlam_alpha_le1 : ∀ i, (lam_i i * α i) ^ 2 ≤ 1 := fun i ↦ by
    dsimp only [α]; split_ifs with hi
    · rw [mul_inv_cancel₀ (by nlinarith : 0 < lam_i i).ne', one_pow]
    · push Not at hi
      exact pow_le_one₀ (by positivity) (by rw [← mul_div_assoc, div_le_one ht]; linarith)
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ ∑ i, (α i * ⟪e i, x⟫_ℝ) • e i
  let Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ ∑ i, (β i * ⟪e i, u⟫_ℝ) • e i
  refine ⟨Φ, Ψ, by unfold Φ; fun_prop, fun x u ↦ ?_, fun x ↦ ?_, fun v ↦ ?_, fun ω hω ↦ ?_⟩
  · dsimp only [Φ, Ψ]; rw [e.orthonormal.inner_sum]
    conv_rhs => rw [← e.sum_repr' x, ← e.sum_repr' u, e.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [conj_trivial]
    rw [show (α i * ⟪e i, x⟫_ℝ) * (β i * ⟪e i, u⟫_ℝ) = (α i * β i) * (⟪e i, x⟫_ℝ * ⟪e i, u⟫_ℝ) by
      ring, hαβ i, one_mul]
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [← real_inner_self_eq_norm_sq, mul_pow, hnorm_sum x, Finset.mul_sum]
    dsimp only [Φ]; rw [e.orthonormal.inner_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_; simp only [conj_trivial]
    rw [show (α i * ⟪e i, x⟫_ℝ) * (α i * ⟪e i, x⟫_ℝ) = α i ^ 2 * ⟪e i, x⟫_ℝ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hα_nn i) (hα_le i) 2) (sq_nonneg _)
  · have hsymm : ∀ x, ⟪Φ x, v⟫_ℝ = ⟪Φ v, x⟫_ℝ := fun x ↦ by
      dsimp only [Φ]
      conv_lhs => rw [← e.sum_repr' v, e.orthonormal.inner_sum]
      conv_rhs => rw [← e.sum_repr' x, e.orthonormal.inner_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [conj_trivial]; ring
    simp_rw [hsymm, ← popQuadraticProcess_def, hpop_sum (Φ v), one_pow, one_mul, hnorm_sum v]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hei_Φ : ⟪e i, Φ v⟫_ℝ = α i * ⟪e i, v⟫_ℝ := by
      dsimp only [Φ]
      conv_lhs => rw [show e i = ∑ j : Fin d, (if j = i then (1 : ℝ) else 0) • e j by simp]
      rw [e.orthonormal.inner_sum]; simp
    rw [hei_Φ, (Real.sq_sqrt (heig_nn i)).symm,
      show lam_i i ^ 2 * (α i * ⟪e i, v⟫_ℝ) ^ 2 = (lam_i i * α i) ^ 2 * ⟪e i, v⟫_ℝ ^ 2 by ring]
    exact mul_le_of_le_one_left (sq_nonneg _) (hlam_alpha_le1 i)
  · obtain ⟨hω_B, hω_pop⟩ := (mem_locBall_iff_sq ht.le).mp hω
    let u := ω - ωStar
    have h1 : ‖u‖ ≤ 2 * b := (norm_sub_le _ _).trans
      (by linarith [mem_ballConstraint_iff.mp hω_B, mem_ballConstraint_iff.mp hStar])
    have hu_norm : ‖u‖ ^ 2 ≤ 4 * b ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg u) h1 2).trans_eq (by ring)
    have hβ_le : ∀ i, β i ^ 2 ≤ hH.eigenvalues i + (t / (2 * b)) ^ 2 := fun i ↦ by
      rw [← Real.sq_sqrt (heig_nn i)]
      dsimp only [β, lam_i]; split_ifs <;>
        nlinarith [sq_nonneg (Real.sqrt (hH.eigenvalues i)), sq_nonneg (t / (2 * b))]
    have hpsi_sum : ‖Ψ u‖ ^ 2 ≤ popQuadraticProcess P u + (t / (2 * b)) ^ 2 * ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hpop_sum u, hnorm_sum u, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      dsimp only [Ψ]; rw [e.orthonormal.inner_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_; simp only [conj_trivial]
      rw [show (β i * ⟪e i, u⟫_ℝ) * (β i * ⟪e i, u⟫_ℝ) = β i ^ 2 * ⟪e i, u⟫_ℝ ^ 2 by ring,
        ← add_mul]
      exact mul_le_mul_of_nonneg_right (hβ_le i) (sq_nonneg _)
    have hterm2 : (t / (2 * b)) ^ 2 * ‖u‖ ^ 2 ≤ t ^ 2 :=
      (mul_le_mul_of_nonneg_left hu_norm (sq_nonneg _)).trans_eq (by field_simp [hb.ne']; ring)
    linarith

/-- Integrability of `(quadFixedPoint P ωStar b s) ^ 2` under `Measure.pi (fun _ : Fin n ↦ P)`
whenever `P` has bounded covariates and `ωStar ∈ ballConstraint d b`. -/
theorem integrable_quadFixedPoint_sq {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    {b r : ℝ} {ωStar : EuclideanSpace ℝ (Fin d)} (hStar : ωStar ∈ ballConstraint d b)
    (hr : IsCovariateBounded P r) :
    Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (quadFixedPoint P ωStar b s) ^ 2) (Measure.pi fun _ : Fin n ↦ P) := by
  have hb : 0 ≤ b := (norm_nonneg ωStar).trans (mem_ballConstraint_iff.mp hStar)
  refine Integrable.of_bound ((measurable_quadFixedPoint (n := n) (hr.memLp_fst 2) hStar).pow_const
    2).aestronglyMeasurable (40 * r ^ 2 * b ^ 2 + 1) ?_
  filter_upwards [eventually_all.mpr fun i : Fin n ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving.ae hr.2]
    with s hs
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  let t₀ : ℝ := Real.sqrt (40 * r ^ 2 * b ^ 2 + 1)
  have ht₀_pos : 0 < t₀ := by positivity
  have hloc_le : locQuadSup P ωStar b s t₀ ≤ 4 * r ^ 2 * b ^ 2 := by
    refine csSup_le ⟨_, ⟨ωStar, omegaStar_mem_locBall P hStar ht₀_pos.le, rfl⟩⟩ ?_
    rintro _ ⟨ω, ⟨hω_B, _⟩, rfl⟩; dsimp only
    have hdn : ‖ω - ωStar‖ ≤ 2 * b := (norm_sub_le _ _).trans
      (by linarith [mem_ballConstraint_iff.mp hω_B, mem_ballConstraint_iff.mp hStar])
    have hpt_sq : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ r →
        ⟪ω - ωStar, x⟫_ℝ ^ 2 ≤ 4 * r ^ 2 * b ^ 2 :=
      fun x hx ↦ by
        have hcs := (abs_real_inner_le_norm (ω - ωStar) x).trans
          (mul_le_mul hdn hx (norm_nonneg _) (by positivity))
        simpa only [sq_abs, show (2 * b * r) ^ 2 = 4 * r ^ 2 * b ^ 2 by ring] using
          pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hemp_le : empQuadraticProcess (sampleCovariates s) (ω - ωStar) ≤ 4 * r ^ 2 * b ^ 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [empQuadraticProcess_def]; norm_num; positivity
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [empQuadraticProcess_def]
        exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt_sq _ (hs i))
          (by positivity)).trans_eq (by simp [hn_pos.ne'])
    have hpop_le : popQuadraticProcess P (ω - ωStar) ≤ 4 * r ^ 2 * b ^ 2 := by
      rw [popQuadraticProcess_def]
      exact (integral_mono_ae (memLp_inner_fst (hr.memLp_fst 2) _).integrable_sq
        (integrable_const _) (hr.2.mono fun _ hz ↦ hpt_sq _ hz)).trans_eq (by simp)
    exact abs_le.mpr ⟨by linarith [empQuadraticProcess_nonneg (sampleCovariates s) (ω - ωStar)],
      by linarith [popQuadraticProcess_nonneg P (ω - ωStar)]⟩
  have ht₀_sq : t₀ ^ 2 = 40 * r ^ 2 * b ^ 2 + 1 := Real.sq_sqrt (by positivity)
  exact (pow_le_pow_left₀ (quadFixedPoint_nonneg (hr.memLp_fst 2) hStar s)
    (quadFixedPoint_le_of_locQuadSup_le ht₀_pos (hloc_le.trans (by linarith))) 2).trans_eq ht₀_sq

/-- **Expected localized quadratic fixed-point bound**: for all `0 < n`, `0 < d`, `0 < b`,
`0 < r`, and `ωStar ∈ ballConstraint d b`, under `IsCovariateBounded P r`,
`∫ s, (quadFixedPoint P ωStar b s) ^ 2 ∂P^n ≤ 7000000 * (r^2 * b^2 * log(2 * min n d) / n)`. -/
theorem integral_quadFixedPoint_sq_le {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hn : 0 < n) (hd : 0 < d) {b r : ℝ} (hb : 0 < b) (hr_pos : 0 < r)
    {ωStar : EuclideanSpace ℝ (Fin d)} (hStar : ωStar ∈ ballConstraint d b)
    (hr : IsCovariateBounded P r) :
    ∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ, (quadFixedPoint P ωStar b s) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      7000000 * (r ^ 2 * b ^ 2 * Real.log (2 * (min n d : ℝ)) / (n : ℝ)) := by
  let Pn : Measure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) := Measure.pi fun _ : Fin n ↦ P
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmin_ge1 : (1 : ℝ) ≤ (min n d : ℝ) := by exact_mod_cast le_min hn hd
  let A : ℝ := 1000000 * r ^ 2 * b ^ 2 / (n : ℝ)
  let B : ℝ := Real.log (32 * (min n d : ℝ))
  have htail : ∀ δ ∈ Ioc (0 : ℝ) 1,
      Pn.real {s | A * (B + Real.log (1 / δ)) < (quadFixedPoint P ωStar b s) ^ 2} ≤ δ := by
    rintro δ ⟨hδ0, hδ1⟩
    let L : ℝ := Real.log (32 * (min n d : ℝ) / δ)
    have hL_split : L = B + Real.log (1 / δ) := by
      dsimp only [L, B]; rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]
    have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
    let t : ℝ := 1000 * b * r * Real.sqrt (L / (n : ℝ))
    have ht_pos : 0 < t := by positivity
    have ht_sq : t ^ 2 = A * (B + Real.log (1 / δ)) := by
      dsimp only [t, A]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← hL_split]
      ring
    obtain ⟨Φ, Ψ, hΦ_cont, hΦΨ, hΦ_norm, hΦ_cov, hΨ_loc⟩ :=
      exists_ellipsoid_rescaling (hr.memLp_fst 2) hStar hb ht_pos
    let W : Fin n → (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) :=
      fun i s ↦ Φ (s i).1
    have hW_ind : iIndepFun W Pn :=
      (iIndepFun_pi (μ := fun _ : Fin n ↦ P) fun _ ↦ aemeasurable_id).comp
        (fun _ z ↦ Φ z.1) fun _ ↦ (hΦ_cont.comp continuous_fst).measurable
    have hW_meas : ∀ i, AEMeasurable (W i) Pn := fun i ↦
      ((hΦ_cont.comp continuous_fst).comp (continuous_apply i)).measurable.aemeasurable
    let M : ℝ := 2 * b * r / t
    have hW_bdd : ∀ i, ∀ᵐ s ∂Pn, ‖W i s‖ ≤ M := fun i ↦ by
      filter_upwards [(MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P)
        i).quasiMeasurePreserving.ae hr.2] with s hs
      exact (hΦ_norm _).trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
        (by dsimp [M]; ring))
    have hW_mean : ∀ i v, ∫ s, ⟪W i s, v⟫_ℝ ^ 2 ∂Pn = ∫ z, ⟪Φ z.1, v⟫_ℝ ^ 2 ∂P := fun i v ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).hasLaw.integral_comp
        (f := fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪Φ z.1, v⟫_ℝ ^ 2)
        (Continuous.aestronglyMeasurable (by fun_prop))
    have hW_cov : ∀ v, (n : ℝ)⁻¹ * ∑ i, ∫ s, ⟪W i s, v⟫_ℝ ^ 2 ∂Pn ≤ 1 ^ 2 * ‖v‖ ^ 2 := fun v ↦ by
      simp_rw [hW_mean _ v, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ hn_pos.ne']
      exact hΦ_cov v
    obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
      ProbabilityTheory.oliveira_rankOne_quadratic_highProb hn hd hW_ind hW_meas (by positivity)
        zero_le_one hW_bdd hW_cov hδ0 hδ1
    have hsub : {s | A * (B + Real.log (1 / δ)) < (quadFixedPoint P ωStar b s) ^ 2} ⊆ Eᶜ := by
      intro s hs hmem
      change A * (B + Real.log (1 / δ)) < _ at hs; rw [← ht_sq] at hs
      have hloc_le : locQuadSup P ωStar b s t ≤ t ^ 2 / 10 := by
        refine csSup_le ⟨_, ⟨ωStar, omegaStar_mem_locBall P hStar ht_pos.le, rfl⟩⟩ ?_
        rintro _ ⟨ω, hω_loc, rfl⟩; dsimp only
        let v := Ψ (ω - ωStar)
        have heq_emp : empQuadraticProcess (sampleCovariates s) (ω - ωStar) =
            (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪W i s, v⟫_ℝ ^ 2 := by
          rw [empQuadraticProcess_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sampleCovariates_apply, real_inner_comm ((s i).1) (ω - ωStar),
            ← hΦΨ (s i).1 (ω - ωStar)]
        have heq_pop : popQuadraticProcess P (ω - ωStar) =
            (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s', ⟪W i s', v⟫_ℝ ^ 2 ∂Pn := by
          simp_rw [hW_mean _ v, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hn_pos.ne', popQuadraticProcess_def]
          exact integral_congr_ae (Eventually.of_forall fun z ↦ by
            dsimp only; rw [real_inner_comm z.1 (ω - ωStar), ← hΦΨ z.1 (ω - ωStar)])
        rw [heq_emp, heq_pop]
        refine ((hE_bd s hmem v).trans (mul_le_mul_of_nonneg_left (hΨ_loc ω hω_loc)
          (by positivity))).trans ?_
        change (12 * M * 1 * Real.sqrt (L / (n : ℝ)) + 128 * M ^ 2 * L / (n : ℝ)) * (2 * t ^ 2) ≤
          t ^ 2 / 10
        have hMt : M * t = 2 * b * r := div_mul_cancel₀ _ ht_pos.ne'
        rw [show (12 * M * 1 * Real.sqrt (L / (n : ℝ)) + 128 * M ^ 2 * L / (n : ℝ)) * (2 * t ^ 2) =
            24 * (M * t) * (t * Real.sqrt (L / (n : ℝ))) + 256 * (M * t) ^ 2 * (L / (n : ℝ)) by
            ring, hMt]
        have ht_sqrt : t * Real.sqrt (L / (n : ℝ)) = 1000 * b * r * (L / (n : ℝ)) := by
          dsimp only [t]; rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
        have ht2_val : t ^ 2 = 1000000 * b ^ 2 * r ^ 2 * (L / (n : ℝ)) := by
          dsimp only [t]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [ht_sqrt, ht2_val]
        nlinarith [mul_pos (mul_pos (sq_pos_of_pos hb) (sq_pos_of_pos hr_pos))
          (div_pos hL_pos hn_pos)]
      linarith [pow_le_pow_left₀ (quadFixedPoint_nonneg (hr.memLp_fst 2) hStar s)
        (quadFixedPoint_le_of_locQuadSup_le ht_pos hloc_le) 2]
    exact (measureReal_mono hsub).trans (by rw [measureReal_compl hE_meas, probReal_univ]; linarith)
  refine (ProbabilityTheory.integral_le_of_measureReal_gt_le_exp
    (integrable_quadFixedPoint_sq hStar hr) (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (by positivity) (Real.log_nonneg (by linarith)) htail).trans ?_
  have hlog_le : B + 1 ≤ 7 * Real.log (2 * (min n d : ℝ)) := by
    let u : ℝ := 2 * (min n d : ℝ)
    have hu_ge2 : 2 ≤ u := by dsimp [u]; linarith
    have h32 : 32 * (min n d : ℝ) ≤ u ^ 5 := by
      have h2 : (16 : ℝ) ≤ u ^ 4 :=
        (by norm_num : (16 : ℝ) = 2 ^ 4) ▸ pow_le_pow_left₀ (by positivity) hu_ge2 4
      calc 32 * (min n d : ℝ) = 16 * u := by dsimp [u]; ring
        _ ≤ u ^ 4 * u := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = u ^ 5 := by ring
    have hB_le : B ≤ 5 * Real.log u :=
      (Real.log_le_log (by positivity) h32).trans_eq (by rw [Real.log_pow]; norm_num)
    have hexp1 : Real.exp 1 ≤ u ^ 2 := by
      have hhalf : (2⁻¹ : ℝ) ≤ Real.exp (-2⁻¹) := by linarith [Real.add_one_le_exp (-2⁻¹ : ℝ)]
      have he_m1 : (4⁻¹ : ℝ) ≤ Real.exp (-1) := by
        rw [show (-1 : ℝ) = -2⁻¹ + -2⁻¹ by norm_num, Real.exp_add]; nlinarith
      rw [Real.exp_neg] at he_m1
      have he1_le4 : Real.exp 1 ≤ 4 := by
        have h := inv_anti₀ (by positivity) he_m1; norm_num at h; exact h
      nlinarith
    have hlog1 := Real.log_le_log (Real.exp_pos 1) hexp1
    rw [Real.log_exp, Real.log_pow] at hlog1; norm_num at hlog1; linarith
  dsimp only [A]
  exact (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq (by ring)

end Papers.arxiv_2009_09304
