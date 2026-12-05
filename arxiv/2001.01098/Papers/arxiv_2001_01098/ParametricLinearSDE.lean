module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Kamm, Stefano Pagliarani, Andrea
   Pascucci, "On the Stochastic Magnus Expansion and Its Application to SPDEs",
   arXiv:2001.01098v5 (2022-05-19), https://arxiv.org/abs/2001.01098, DOI:
   https://doi.org/10.1007/s10915-021-01633-6. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2001_01098.BallSobolev
public import Papers.arxiv_2001_01098.MaximalInequalities
public import Papers.arxiv_2001_01098.MatrixProcesses

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Probability.Process.ExitExhaustion
import TauCeti.Probability.Process.HittingTime

/-!
# Parameter-Free Bivariate Picard Coefficients and `L^{2m}` Bounds for Linear Matrix SDEs

This module constructs the parameter-free bivariate Picard coefficients `picardBivCoeff`, together
with their diffusion and drift constants `picardDiffConst` and `picardDriftConst`, for the
complex-parameter linear matrix Itô SDE `\label{eq:SDE_linear_eps}` in Kamm, Pagliarani, and
Pascucci (`arXiv:2001.01098v5`), establishing strong predictability
(`isStronglyPredictable_picardBivCoeff`), `P`-almost sure sample-path continuity
(`ae_continuous_picardBivCoeff`), and factorial `L^{2m}` running-maximum moment bounds
(`integral_pow_sSup_frobNorm_picardBivCoeff_le`).

These estimates supply the convergent bivariate power series construction and regular holomorphic
modifications in `Papers.arxiv_2001_01098.ParametricFlow` and
`Papers.arxiv_2001_01098.ParametricFlowEstimates`.

## Main declarations

- `Papers.arxiv_2001_01098.picardDiffConst`,
  `Papers.arxiv_2001_01098.picardDriftConst`,
  `Papers.arxiv_2001_01098.picardBivCoeff`,
  `Papers.arxiv_2001_01098.isStronglyPredictable_picardBivCoeff`,
  `Papers.arxiv_2001_01098.ae_continuous_picardBivCoeff`,
  `Papers.arxiv_2001_01098.integral_pow_sSup_frobNorm_picardBivCoeff_le`.

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`):
  - Bivariate Picard iteration setup and moment bounds supporting `\label{lem:preliminary}`,
    lines 1733–1754, 1798–1806.

## Formalization notes

None in this module (see `Papers.arxiv_2001_01098.ParametricFlowEstimates` for the
`\eqref{eq:derestimates_Xepsdel}` origin exponent repair and counterexample).
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

/-! ### 1. Parameter-Free Bivariate Picard Coefficients and `L^{2m}` Factorial Bounds -/

private lemma matrixFrobNorm_mul_le' {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (M N : Matrix (Fin d) (Fin d) 𝕜) :
    Matrix.matrixFrobNorm (M * N) ≤ Matrix.matrixFrobNorm M * Matrix.matrixFrobNorm N :=
  (Matrix.matrixFrobNorm_mul_le_l2_opNorm_mul M N).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_le_matrixFrobNorm M)
      (Matrix.matrixFrobNorm_nonneg N))

private lemma entry_norm_le_frobNorm' {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) 𝕜) (a b : Fin d) :
    ‖M a b‖ ≤ Matrix.matrixFrobNorm M := by
  have hsq : ‖M a b‖ ^ 2 ≤ Matrix.matrixFrobNorm M ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq]
    have h1 : ‖M a b‖ ^ 2 ≤ ∑ c : Fin d, ‖M a c‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {b})
        (fun _ _ _ ↦ sq_nonneg _) |>.trans_eq' (Finset.sum_singleton _ _)
    have h2 : ∑ c : Fin d, ‖M a c‖ ^ 2 ≤ ∑ i : Fin d, ∑ c : Fin d, ‖M i c‖ ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a})
        (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq'
        (Finset.sum_singleton _ _)
    exact h1.trans h2
  nlinarith [norm_nonneg (M a b), Matrix.matrixFrobNorm_nonneg M]

private lemma matrixFrobNorm_one_eq_sqrt (d : ℕ) :
    Matrix.matrixFrobNorm (1 : Matrix (Fin d) (Fin d) ℝ) = Real.sqrt (d : ℝ) := by
  rw [Matrix.matrixFrobNorm_eq_frobenius_norm, Matrix.frobenius_norm_one, Fintype.card_fin]

private lemma nnvolume_restrict_Iic_eq_Ioc'' (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma isFiniteMeasure_nnvolume_Ioc (t : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Ioc 0 t)) :=
  ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩

private lemma isFiniteMeasure_nnvolume_Iic (t : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Iic t)) :=
  ⟨by rw [Measure.restrict_apply_univ, nnvolume_Iic]; exact ENNReal.coe_lt_top⟩

private lemma setIntegral_pow_nnvolume_Ioc (k : ℕ) (t : ℝ≥0) :
    ∫ u in Ioc 0 t, (u : ℝ) ^ k ∂nnvolume = (t : ℝ) ^ (k + 1) / ((k : ℝ) + 1) := by
  have hmap : (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc 0 (t : ℝ)) := by
    ext S hS
    rw [Measure.map_apply NNReal.continuous_coe.measurable hS,
      Measure.restrict_apply (NNReal.continuous_coe.measurable hS),
      Measure.restrict_apply hS, nnvolume_apply]
    congr 1; ext x; simp only [mem_image, mem_inter_iff, mem_preimage, mem_Ioc]
    exact ⟨by rintro ⟨u, ⟨huS, hu0, hut⟩, rfl⟩; exact ⟨huS, NNReal.coe_pos.mpr hu0, hut⟩,
      fun ⟨hxS, hx0, hxt⟩ ↦ ⟨⟨x, hx0.le⟩, ⟨hxS, hx0, hxt⟩, rfl⟩⟩
  have h1 : ∫ u in Ioc 0 t, (u : ℝ) ^ k ∂nnvolume = ∫ x in Ioc 0 (t : ℝ), x ^ k ∂volume := by
    rw [← hmap, integral_map NNReal.continuous_coe.aemeasurable
      (continuous_pow k).aestronglyMeasurable]
  rw [h1, ← intervalIntegral.integral_of_le t.coe_nonneg, integral_pow,
    zero_pow (Nat.succ_ne_zero k), sub_zero]

private lemma add_pow_two_mul_le (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m) * (x ^ (2 * m) + y ^ (2 * m)) := by
  calc (x + y) ^ (2 * m)
      ≤ (2 * max x y) ^ (2 * m) :=
        pow_le_pow_left₀ (add_nonneg hx hy) (by linarith [le_max_left x y, le_max_right x y]) _
    _ = (2 : ℝ) ^ (2 * m) * (max x y) ^ (2 * m) := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ (2 * m) * (x ^ (2 * m) + y ^ (2 * m)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total x y with hxy | hyx
        · rw [max_eq_right hxy]; linarith [pow_nonneg hx (2 * m)]
        · rw [max_eq_left hyx]; linarith [pow_nonneg hy (2 * m)]

private lemma isStronglyPredictable_integral_Iic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {f : ℝ≥0 → Ω → ℝ} (hf : IsStronglyPredictable ℱ f) :
    IsStronglyPredictable ℱ (fun t ω ↦ ∫ s in Iic t, f s ω ∂nnvolume) := by
  have hbdd_pred : ∀ (g : ℝ≥0 → Ω → ℝ) (C : ℝ), 0 ≤ C → IsStronglyPredictable ℱ g →
      (∀ s ω, |g s ω| ≤ C) →
      IsStronglyPredictable ℱ (fun t ω ↦ ∫ s in Iic t, g s ω ∂nnvolume) := by
    intro g C hC hg hgC
    let G (t : ℝ≥0) (ω : Ω) : ℝ := ∫ s in Iic t, g s ω ∂nnvolume
    have hG_sa : StronglyAdapted ℱ G := by
      intro t
      let μt : Measure (Iic t) := nnvolume.comap (Subtype.val : Iic t → ℝ≥0)
      have hmap : μt.map Subtype.val = nnvolume.restrict (Iic t) := by
        ext S hS
        rw [Measure.map_apply measurable_subtype_coe hS,
          Measure.comap_apply Subtype.val Subtype.val_injective
            (fun _ hu ↦ (MeasurableEmbedding.subtype_coe measurableSet_Iic).measurableSet_image.mpr
              hu) _ (measurable_subtype_coe hS),
          Measure.restrict_apply hS]
        congr 1; ext x; simp [and_comm]
      have hμt_fin : IsFiniteMeasure μt := ⟨by
        rw [Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ hu ↦ (MeasurableEmbedding.subtype_coe measurableSet_Iic).measurableSet_image.mpr
            hu) _ MeasurableSet.univ, Subtype.coe_image_univ, nnvolume_Iic]
        exact ENNReal.coe_lt_top⟩
      let : MeasurableSpace Ω := ℱ t
      have hprog : StronglyMeasurable (fun p : Iic t × Ω ↦ g p.1.1 p.2) :=
        hg.isStronglyProgressive t
      have hsm : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ s : Iic t, g s.1 ω ∂μt) :=
        StronglyMeasurable.integral_prod_left hprog
      have heq : (fun ω ↦ ∫ s : Iic t, g s.1 ω ∂μt) = G t := funext fun ω ↦ by
        have hg_s : Measurable (fun s : ℝ≥0 ↦ g s ω) :=
          (hg.mono ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
        dsimp only [G]
        rw [← hmap, integral_map measurable_subtype_coe.aemeasurable hg_s.aestronglyMeasurable]
      rwa [← heq]
    have hG_cont (ω : Ω) : Continuous (fun t ↦ G t ω) := by
      have hint_all (T : ℝ≥0) : IntegrableOn (fun s ↦ g s ω) (Ioc 0 T) nnvolume := by
        have := isFiniteMeasure_nnvolume_Ioc T
        have hmeas : Measurable (fun s : ℝ≥0 ↦ g s ω) :=
          (hg.mono ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
        exact (integrable_const C).mono' hmeas.aestronglyMeasurable
          (.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hgC s ω)
      rw [continuous_iff_continuousAt]; intro t
      have hco := (continuousOn_and_boundedVariationOn_integral_Ioc (hint_all (t + 1))).1
      have hnhds : Icc 0 (t + 1) ∈ 𝓝 t :=
        Filter.mem_of_superset (Iio_mem_nhds (lt_add_of_pos_right t zero_lt_one))
          fun s hs ↦ ⟨zero_le, hs.le⟩
      exact (hco.continuousAt hnhds).congr (Filter.Eventually.mono hnhds fun s hs ↦ by
        dsimp only [G]; rw [nnvolume_restrict_Iic_eq_Ioc'', min_eq_left hs.2])
    have hG_eq : G = predictableLeftSample G :=
      funext fun t ↦ funext fun ω ↦ (predictableLeftSample_eq_of_continuous (hG_cont ω) t).symm
    change IsStronglyPredictable ℱ G; rw [hG_eq]
    exact isStronglyPredictable_predictableLeftSample hG_sa
  let fn (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := max (-(n : ℝ)) (min (n : ℝ) (f s ω))
  let gn (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := min (n : ℝ) |f s ω|
  have hfn_pred (n : ℕ) : IsStronglyPredictable ℱ (fn n) :=
    (continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable hf
  have hgn_pred (n : ℕ) : IsStronglyPredictable ℱ (gn n) :=
    (continuous_const.min continuous_abs).comp_stronglyMeasurable hf
  have hFn_pred (n : ℕ) : IsStronglyPredictable ℱ (fun t ω ↦ ∫ s in Iic t, fn n s ω ∂nnvolume) :=
    hbdd_pred (fn n) n (Nat.cast_nonneg n) (hfn_pred n) fun s ω ↦ by
      dsimp only [fn]; rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
  have hGn_pred (n : ℕ) : IsStronglyPredictable ℱ (fun t ω ↦ ∫ s in Iic t, gn n s ω ∂nnvolume) :=
    hbdd_pred (gn n) n (Nat.cast_nonneg n) (hgn_pred n) fun s ω ↦ by
      dsimp only [gn]; rw [abs_of_nonneg (le_min (Nat.cast_nonneg n) (abs_nonneg _))]
      exact min_le_left _ _
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let S : Set (ℝ≥0 × Ω) :=
    {p | (⨆ n : ℕ, ENNReal.ofReal (∫ s in Iic p.1, gn n s p.2 ∂nnvolume)) < ⊤}
  have hS_meas : MeasurableSet[ℱ.predictable] S :=
    measurableSet_lt (Measurable.iSup fun n ↦ (hGn_pred n).measurable.ennreal_ofReal)
      measurable_const
  have hlim_pred : StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ limUnder atTop (fun n : ℕ ↦ ∫ s in Iic p.1, fn n s p.2 ∂nnvolume)) :=
    StronglyMeasurable.limUnder fun n ↦ hFn_pred n
  have hfun_eq : Function.uncurry (fun t ω ↦ ∫ s in Iic t, f s ω ∂nnvolume) =
      S.indicator (fun p : ℝ≥0 × Ω ↦
        limUnder atTop (fun n : ℕ ↦ ∫ s in Iic p.1, fn n s p.2 ∂nnvolume)) := by
    ext ⟨t, ω⟩
    have := isFiniteMeasure_nnvolume_Iic t
    have hf_meas : Measurable (fun s : ℝ≥0 ↦ f s ω) :=
      (hf.mono ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
    have hgn_meas (n : ℕ) : Measurable (fun s : ℝ≥0 ↦ gn n s ω) :=
      measurable_const.min (continuous_abs.measurable.comp hf_meas)
    have hgn_int (n : ℕ) : IntegrableOn (fun s ↦ gn n s ω) (Iic t) nnvolume :=
      (integrable_const (n : ℝ)).mono' (hgn_meas n).aestronglyMeasurable (.of_forall fun s ↦ by
        dsimp only [gn]; rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg n) (abs_nonneg _))]
        exact min_le_left _ _)
    have hsup_eq : (⨆ n : ℕ, ENNReal.ofReal (∫ s in Iic t, gn n s ω ∂nnvolume)) =
        ∫⁻ s in Iic t, ENNReal.ofReal |f s ω| ∂nnvolume := by
      have h1 (n : ℕ) : ENNReal.ofReal (∫ s in Iic t, gn n s ω ∂nnvolume) =
          ∫⁻ s in Iic t, ENNReal.ofReal (gn n s ω) ∂nnvolume :=
        ofReal_integral_eq_lintegral_ofReal (hgn_int n)
          (.of_forall fun s ↦ le_min (Nat.cast_nonneg n) (abs_nonneg _))
      simp_rw [h1]
      rw [← lintegral_iSup (fun n ↦ (hgn_meas n).ennreal_ofReal)
        (fun i j hij s ↦ ENNReal.ofReal_le_ofReal (min_le_min_right _ (Nat.cast_le.mpr hij)))]
      refine lintegral_congr fun s ↦ le_antisymm
        (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)) ?_
      obtain ⟨N, hN⟩ := exists_nat_ge |f s ω|
      exact le_iSup_of_le N (ENNReal.ofReal_le_ofReal (by dsimp only [gn]; rw [min_eq_right hN]))
    have hmem_iff : (t, ω) ∈ S ↔ IntegrableOn (fun s ↦ f s ω) (Iic t) nnvolume := by
      change (⨆ n : ℕ, ENNReal.ofReal (∫ s in Iic t, gn n s ω ∂nnvolume)) < ⊤ ↔ _
      rw [hsup_eq]
      refine ⟨fun h ↦ ⟨hf_meas.aestronglyMeasurable, ?_⟩, fun h ↦ ?_⟩
      · rw [hasFiniteIntegral_iff_eNorm]; simpa only [Real.eNorm_eq_ofReal_abs] using h
      · have hfin := h.hasFiniteIntegral; rw [hasFiniteIntegral_iff_eNorm] at hfin
        simpa only [Real.eNorm_eq_ofReal_abs] using hfin
    by_cases hmem : (t, ω) ∈ S
    · simp only [Function.uncurry, indicator_of_mem hmem]
      have hint : IntegrableOn (fun s ↦ f s ω) (Iic t) nnvolume := hmem_iff.mp hmem
      have htend : Tendsto (fun n : ℕ ↦ ∫ s in Iic t, fn n s ω ∂nnvolume) atTop
          (𝓝 (∫ s in Iic t, f s ω ∂nnvolume)) := by
        refine tendsto_integral_of_dominated_convergence (fun s ↦ |f s ω|)
          (fun n ↦ (measurable_const.max (measurable_const.min hf_meas)).aestronglyMeasurable)
          hint.norm (fun n ↦ .of_forall fun s ↦ ?_) (.of_forall fun s ↦ ?_)
        · dsimp only [fn]; rw [Real.norm_eq_abs, abs_le]
          exact ⟨le_max_of_le_right (le_min
              (by linarith [abs_nonneg (f s ω), Nat.cast_nonneg (α := ℝ) n]) (neg_abs_le _)),
            max_le (by linarith [abs_nonneg (f s ω), Nat.cast_nonneg (α := ℝ) n])
              ((min_le_right _ _).trans (le_abs_self _))⟩
        · refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |f s ω|) fun n hn ↦ ?_
          have habs := abs_le.mp
            ((Nat.le_ceil _).trans (by exact_mod_cast hn : (Nat.ceil _ : ℝ) ≤ n))
          dsimp only [fn]; rw [min_eq_right habs.2, max_eq_right habs.1]
      exact htend.limUnder_eq.symm
    · simp only [Function.uncurry, indicator_of_notMem hmem]
      exact integral_undef (mt hmem_iff.mpr hmem)
  change StronglyMeasurable[ℱ.predictable]
    (Function.uncurry (fun t ω ↦ ∫ s in Iic t, f s ω ∂nnvolume))
  rw [hfun_eq]; exact hlim_pred.indicator hS_meas

private lemma isStronglyPredictable_matTimeIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} {M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM : IsStronglyPredictable ℱ M) :
    IsStronglyPredictable ℱ (fun t ω ↦ matTimeIntegral (fun s ↦ M s ω) t) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hm : Measurable (Function.uncurry (fun t ω ↦ matTimeIntegral (fun s ↦ M s ω) t)) := by
    refine measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ ?_
    have hMab : IsStronglyPredictable ℱ (fun s ω ↦ M s ω a b) :=
      ((continuous_apply b).comp (continuous_apply a :
        Continuous (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X a))).comp_stronglyMeasurable hM
    rw [show (fun x : ℝ≥0 × Ω ↦ Function.uncurry (fun t ω ↦ matTimeIntegral (fun s ↦ M s ω) t)
          x a b) =
        Function.uncurry (fun t ω ↦ ∫ s in Iic t, M s ω a b ∂nnvolume) by
      ext ⟨t, ω⟩; simp only [Function.uncurry, matTimeIntegral_apply]]
    exact (isStronglyPredictable_integral_Iic hMab).measurable
  exact hm.stronglyMeasurable

private lemma isStronglyPredictable_mul_matrix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} {M N : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM : IsStronglyPredictable ℱ M) (hN : IsStronglyPredictable ℱ N) :
    IsStronglyPredictable ℱ (fun s ω ↦ M s ω * N s ω) :=
  continuous_mul.comp_stronglyMeasurable (hM.prodMk hN)

private lemma tendsto_sup_grid_sSup {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ (Finset.range (2 ^ n + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      (fun j ↦ g (((j : ℝ≥0) / (2 ^ n : ℝ≥0)) * t))) atTop (𝓝 (sSup (g '' Icc 0 t))) := by
  have hbdd : BddAbove (g '' Icc 0 t) := (isCompact_Icc.image hg).bddAbove
  have hle_S (n : ℕ) : (Finset.range (2 ^ n + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      (fun j ↦ g (((j : ℝ≥0) / (2 ^ n : ℝ≥0)) * t)) ≤ sSup (g '' Icc 0 t) :=
    Finset.sup'_le _ _ fun j hj ↦ by
      have hdiv : ((j : ℝ≥0) / (2 ^ n : ℝ≥0)) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact le_csSup hbdd ⟨_, ⟨zero_le, mul_le_of_le_one_left zero_le hdiv⟩, rfl⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hr₀_gt⟩ := exists_lt_of_lt_csSup
    (Set.Nonempty.image g ⟨0, left_mem_Icc.mpr zero_le⟩)
    (by linarith : sSup (g '' Icc 0 t) - ε < sSup (g '' Icc 0 t))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg.continuousAt
    (g r₀ - (sSup (g '' Icc 0 t) - ε)) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle_S n)), neg_sub]
  by_cases ht0 : t = 0
  · subst ht0; obtain rfl : r₀ = 0 := le_antisymm hr₀.2 hr₀.1
    have h0 : g 0 ≤ (Finset.range (2 ^ n + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
        (fun j ↦ g (((j : ℝ≥0) / (2 ^ n : ℝ≥0)) * 0)) := by
      simpa using Finset.le_sup' (s := Finset.range (2 ^ n + 1))
        (f := fun j ↦ g (((j : ℝ≥0) / (2 ^ n : ℝ≥0)) * 0))
        (Finset.mem_range.mpr (Nat.succ_pos _))
    linarith
  · have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
    let j : ℕ := min (2 ^ n) (Nat.floor ((r₀ : ℝ) / (t : ℝ) * (2 ^ n : ℝ)))
    have hj_mem : j ∈ Finset.range (2 ^ n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))
    have hdist : dist (((j : ℝ≥0) / (2 ^ n : ℝ≥0)) * t) r₀ < δ := by
      have hj_eq : j = Nat.floor ((r₀ : ℝ) / (t : ℝ) * (2 ^ n : ℝ)) :=
        min_eq_right (Nat.floor_le_of_le (by
          calc (r₀ : ℝ) / (t : ℝ) * (2 ^ n : ℝ) ≤ 1 * (2 ^ n : ℝ) :=
                mul_le_mul_of_nonneg_right ((div_le_one ht_pos).mpr hr₀.2) (by positivity)
            _ = ((2 ^ n : ℕ) : ℝ) := by simp))
      have hfl1 : (j : ℝ) ≤ (r₀ : ℝ) / (t : ℝ) * (2 ^ n : ℝ) := by
        rw [hj_eq]; exact Nat.floor_le (by positivity)
      have hfl2 : (r₀ : ℝ) / (t : ℝ) * (2 ^ n : ℝ) - 1 < (j : ℝ) := by
        rw [hj_eq]; linarith [Nat.lt_floor_add_one ((r₀ : ℝ) / (t : ℝ) * (2 ^ n : ℝ))]
      have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      have hrj_coe : ((((j : ℝ≥0) / (2 ^ n : ℝ≥0)) * t : ℝ≥0) : ℝ) =
          (j : ℝ) / (2 ^ n : ℝ) * (t : ℝ) := by simp
      rw [NNReal.dist_eq, hrj_coe, abs_lt]
      have hsub1 : (j : ℝ) / (2 ^ n : ℝ) * (t : ℝ) ≤ (r₀ : ℝ) := by
        calc (j : ℝ) / (2 ^ n : ℝ) * (t : ℝ)
            ≤ ((r₀ : ℝ) / (t : ℝ) * (2 ^ n : ℝ)) / (2 ^ n : ℝ) * (t : ℝ) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfl1 h2n_pos.le) ht_pos.le
          _ = (r₀ : ℝ) := by field_simp [ht_pos.ne', h2n_pos.ne']
      have hsub2 : (r₀ : ℝ) - (t : ℝ) / (2 ^ n : ℝ) < (j : ℝ) / (2 ^ n : ℝ) * (t : ℝ) := by
        have hmul := mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hfl2 h2n_pos) ht_pos
        calc (r₀ : ℝ) - (t : ℝ) / (2 ^ n : ℝ)
            = ((r₀ : ℝ) / (t : ℝ) * (2 ^ n : ℝ) - 1) / (2 ^ n : ℝ) * (t : ℝ) := by
              field_simp [ht_pos.ne', h2n_pos.ne']
          _ < _ := hmul
      have ht_div : (t : ℝ) / (2 ^ n : ℝ) < δ := by
        rw [div_lt_iff₀ h2n_pos]
        have hN_le : (N : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast (hn.trans Nat.lt_two_pow_self.le)
        nlinarith [(div_lt_iff₀ hδ_pos).mp hN]
      exact ⟨by linarith, by linarith⟩
    have hd := abs_lt.mp (by simpa only [Real.dist_eq] using hδ hdist)
    have hle_Sk := Finset.le_sup' (s := Finset.range (2 ^ n + 1))
      (f := fun i ↦ g (((i : ℝ≥0) / (2 ^ n : ℝ≥0)) * t)) hj_mem
    linarith [hd.1]

private lemma aestronglyMeasurable_sSup_frob_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} {Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hZ_pred : IsStronglyPredictable ℱ Z) (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ Z r ω))
    (t : ℝ≥0) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun r ↦ Matrix.matrixFrobNorm (Z r ω)) '' Icc 0 t)) P := by
  let rgrid (n j : ℕ) : ℝ≥0 := ((j : ℝ≥0) / (2 ^ n : ℝ≥0)) * t
  have hSk_aem (n : ℕ) : AEStronglyMeasurable (fun ω ↦
      (Finset.range (2 ^ n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
        (fun j ↦ Matrix.matrixFrobNorm (Z (rgrid n j) ω))) P := by
    have hsm : ∀ (s : Finset ℕ) (hs : s.Nonempty), AEStronglyMeasurable
        (fun ω ↦ s.sup' hs fun j ↦ Matrix.matrixFrobNorm (Z (rgrid n j) ω)) P := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact absurd hs Finset.not_nonempty_empty
      | insert j s hjs ih =>
        rcases s.eq_empty_or_nonempty with rfl | hne
        · have heq : (fun ω ↦ (insert j (∅ : Finset ℕ)).sup' (Finset.insert_nonempty j ∅)
              fun i ↦ Matrix.matrixFrobNorm (Z (rgrid n i) ω)) =
              fun ω ↦ Matrix.matrixFrobNorm (Z (rgrid n j) ω) := by
            ext ω; simp [Finset.sup'_singleton]
          rw [heq]
          exact (Matrix.continuous_matrixFrobNorm.comp_stronglyMeasurable
            ((hZ_pred.stronglyAdapted (rgrid n j)).mono (ℱ.le _))).aestronglyMeasurable
        · have h1 : AEStronglyMeasurable (fun ω ↦ Matrix.matrixFrobNorm (Z (rgrid n j) ω)) P :=
            (Matrix.continuous_matrixFrobNorm.comp_stronglyMeasurable
              ((hZ_pred.stronglyAdapted (rgrid n j)).mono (ℱ.le _))).aestronglyMeasurable
          have hcons : (fun ω ↦ (insert j s).sup' (Finset.insert_nonempty j s)
              fun i ↦ Matrix.matrixFrobNorm (Z (rgrid n i) ω)) =
              fun ω ↦ max (Matrix.matrixFrobNorm (Z (rgrid n j) ω))
                (s.sup' hne fun i ↦ Matrix.matrixFrobNorm (Z (rgrid n i) ω)) := by
            ext ω; rw [Finset.sup'_insert]
          rw [hcons]; exact h1.sup (ih hne)
    exact hsm _ _
  exact aestronglyMeasurable_of_tendsto_ae atTop hSk_aem
    (hZ_cont.mono fun ω hω ↦ tendsto_sup_grid_sSup (Matrix.continuous_matrixFrobNorm.comp hω) t)

/-- Diffusion constant `C_1(m, d, q, T, A)` appearing in the `L^{2m}` bivariate Picard bound
`integral_pow_sSup_frobNorm_picardBivCoeff_le`. -/
def picardDiffConst {Ω : Type*} {mΩ : MeasurableSpace Ω} (m d q : ℕ) (P : Measure Ω) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * m) * ((d * d : ℕ) : ℝ) ^ (m - 1) * (q : ℝ) ^ (2 * m - 1) *
    ((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) * (m * (2 * m - 1) : ℝ) ^ m *
      ∑ j : Fin q, procFrobSupNorm P T (A j) ^ (2 * m)

/-- Definitional expansion of `picardDiffConst`. -/
theorem picardDiffConst_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (m d q : ℕ) (P : Measure Ω)
    (T : ℝ≥0) (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :
    picardDiffConst m d q P T A =
      (2 : ℝ) ^ (2 * m) * ((d * d : ℕ) : ℝ) ^ (m - 1) * (q : ℝ) ^ (2 * m - 1) *
        ((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) * (m * (2 * m - 1) : ℝ) ^ m *
          ∑ j : Fin q, procFrobSupNorm P T (A j) ^ (2 * m) := by
  unfold picardDiffConst; rfl

/-- `picardDiffConst` is nonnegative for `1 ≤ m`. -/
theorem picardDiffConst_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ} (hm : 1 ≤ m)
    (d q : ℕ) (P : Measure Ω) (T : ℝ≥0) (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ picardDiffConst m d q P T A := by
  rw [picardDiffConst_def]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
    (by positivity)) (pow_nonneg (div_nonneg (by positivity) (by linarith)) _))
    (pow_nonneg (by nlinarith) _))
    (Finset.sum_nonneg fun j _ ↦ pow_nonneg (procFrobSupNorm_nonneg P T (A j)) _)

/-- Drift constant `C_2(m, T, B)` appearing in the `L^{2m}` bivariate Picard bound
`integral_pow_sSup_frobNorm_picardBivCoeff_le`. -/
def picardDriftConst {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : ℕ) (P : Measure Ω) (T : ℝ≥0)
    {d : ℕ} (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * m) * procFrobSupNorm P T B ^ (2 * m)

/-- Definitional expansion of `picardDriftConst`. -/
theorem picardDriftConst_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : ℕ) (P : Measure Ω)
    (T : ℝ≥0) {d : ℕ} (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :
    picardDriftConst m P T B = (2 : ℝ) ^ (2 * m) * procFrobSupNorm P T B ^ (2 * m) := by
  unfold picardDriftConst; rfl

/-- `picardDriftConst` is nonnegative. -/
theorem picardDriftConst_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : ℕ) (P : Measure Ω)
    (T : ℝ≥0) {d : ℕ} (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ picardDriftConst m P T B := by
  rw [picardDriftConst_def]
  exact mul_nonneg (by positivity) (pow_nonneg (procFrobSupNorm_nonneg P T B) _)

/-- Parameter-free real-valued bivariate Picard coefficients `Z_{a, b}` of the linear matrix Itô
SDE `\label{eq:SDE_linear_eps}`:
- `Z_{0, 0}(t) = I_d`,
- `Z_{a+1, 0}(t) = ∑_j ∫₀ᵗ Ã^{(j)}_s Z_{a, 0}(s) dW^j_s`,
- `Z_{0, b+1}(t) = ∫₀ᵗ B̃_s Z_{0, b}(s) ds`,
- `Z_{a+1, b+1}(t) = ∑_j ∫₀ᵗ Ã^{(j)}_s Z_{a, b+1}(s) dW^j_s + ∫₀ᵗ B̃_s Z_{a+1, b}(s) ds`,
where `Ã^{(j)}, B̃` are `clampedPredMatrix ℱ P T`. -/
def picardBivCoeff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :
    ℕ → ℕ → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ
  | 0, 0 => fun _ _ ↦ 1
  | a + 1, 0 => fun t ω ↦
      matItoIntegral hW
        (fun j s ω' ↦ clampedPredMatrix ℱ P T (A j) s ω' * picardBivCoeff hW T A B a 0 s ω') t ω
  | 0, b + 1 => fun t ω ↦
      matTimeIntegral
        (fun s ↦ clampedPredMatrix ℱ P T B s ω * picardBivCoeff hW T A B 0 b s ω) t
  | a + 1, b + 1 => fun t ω ↦
      matItoIntegral hW
        (fun j s ω' ↦ clampedPredMatrix ℱ P T (A j) s ω' *
          picardBivCoeff hW T A B a (b + 1) s ω') t ω +
      matTimeIntegral
        (fun s ↦ clampedPredMatrix ℱ P T B s ω * picardBivCoeff hW T A B (a + 1) b s ω) t

@[simp, grind =]
theorem picardBivCoeff_zero_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) :
    picardBivCoeff hW T A B 0 0 t ω = 1 := by
  unfold picardBivCoeff; rfl

theorem picardBivCoeff_succ_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (a : ℕ) (t : ℝ≥0) (ω : Ω) :
    picardBivCoeff hW T A B (a + 1) 0 t ω =
      matItoIntegral hW
        (fun j s ω' ↦ clampedPredMatrix ℱ P T (A j) s ω' *
          picardBivCoeff hW T A B a 0 s ω') t ω := by
  conv_lhs => unfold picardBivCoeff

theorem picardBivCoeff_zero_succ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (b : ℕ) (t : ℝ≥0) (ω : Ω) :
    picardBivCoeff hW T A B 0 (b + 1) t ω =
      matTimeIntegral
        (fun s ↦ clampedPredMatrix ℱ P T B s ω * picardBivCoeff hW T A B 0 b s ω) t := by
  conv_lhs => unfold picardBivCoeff

theorem picardBivCoeff_succ_succ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (a b : ℕ) (t : ℝ≥0) (ω : Ω) :
    picardBivCoeff hW T A B (a + 1) (b + 1) t ω =
      matItoIntegral hW
        (fun j s ω' ↦ clampedPredMatrix ℱ P T (A j) s ω' *
          picardBivCoeff hW T A B a (b + 1) s ω') t ω +
      matTimeIntegral
        (fun s ↦ clampedPredMatrix ℱ P T B s ω * picardBivCoeff hW T A B (a + 1) b s ω) t := by
  conv_lhs => unfold picardBivCoeff

private lemma isStronglyPredictable_matItoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hσ : ∀ j a b, BrownianIntegrable ℱ P (fun s ω ↦ σ j s ω a b)) :
    IsStronglyPredictable ℱ (matItoIntegral hW σ) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hm : Measurable (Function.uncurry (matItoIntegral hW σ)) := by
    refine measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ ?_
    rw [show (fun x : ℝ≥0 × Ω ↦ Function.uncurry (matItoIntegral hW σ) x a b) =
        Function.uncurry (indepMultiIto hW fun j s ω ↦ σ j s ω a b) by
      ext ⟨t, ω⟩; simp only [Function.uncurry, matItoIntegral_apply]]
    exact (hW.isStronglyPredictable_indepMultiIto hc (fun j ↦ hσ j a b)).measurable
  exact hm.stronglyMeasurable

private lemma ae_continuous_matItoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hσ : ∀ j a b, BrownianIntegrable ℱ P (fun s ω ↦ σ j s ω a b)) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ matItoIntegral hW σ t ω) := by
  filter_upwards [ae_all_iff.mpr fun a : Fin d ↦ ae_all_iff.mpr fun b : Fin d ↦
    hW.ae_continuous_indepMultiIto hc (fun j ↦ hσ j a b)] with ω hω
  exact continuous_pi fun a ↦ continuous_pi fun b ↦
    (hω a b).congr fun t ↦ (matItoIntegral_apply hW σ t ω a b).symm

private lemma comap_nnreal_Ioc_eq_nnvolume (r : ℝ≥0) :
    Measure.comap NNReal.toReal (volume.restrict (Ioc 0 (r : ℝ))) =
      nnvolume.restrict (Ioc 0 r) := by
  ext s hs
  have himg : ∀ t : Set ℝ≥0, MeasurableSet t → MeasurableSet (NNReal.toReal '' t) := fun t ht ↦
    NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr ht
  rw [Measure.comap_apply NNReal.toReal NNReal.coe_injective himg _ hs,
    Measure.restrict_apply (himg s hs), Measure.restrict_apply hs, nnvolume_apply]
  congr 1; ext x; simp only [mem_image, mem_inter_iff, mem_Ioc]
  exact ⟨by rintro ⟨⟨u, hus, rfl⟩, hu0, hur⟩; exact ⟨u, ⟨hus, hu0, hur⟩, rfl⟩,
    by rintro ⟨u, ⟨hus, hu0, hur⟩, rfl⟩; exact ⟨⟨u, hus, rfl⟩, hu0, hur⟩⟩

private lemma frobNorm_clamped_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) {T : ℝ≥0} {d : ℕ}
    (M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    {Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {ω : Ω}
    (hcont : Continuous (fun r ↦ Z r ω)) {s u : ℝ≥0} (hsu : s ≤ u) (_ : u ≤ T) :
    Matrix.matrixFrobNorm (clampedPredMatrix ℱ P T M s ω * Z s ω) ≤
      procFrobSupNorm P T M * sSup ((fun r ↦ Matrix.matrixFrobNorm (Z r ω)) '' Icc 0 u) := by
  have hbdd : BddAbove ((fun r ↦ Matrix.matrixFrobNorm (Z r ω)) '' Icc 0 u) :=
    (isCompact_Icc.image (Matrix.continuous_matrixFrobNorm.comp hcont)).bddAbove
  exact (matrixFrobNorm_mul_le' _ _).trans (mul_le_mul
    (frobNorm_clampedPredMatrix_le ℱ P T M s ω).1 (le_csSup hbdd ⟨s, ⟨zero_le, hsu⟩, rfl⟩)
    (Matrix.matrixFrobNorm_nonneg _) (procFrobSupNorm_nonneg P T M))

private lemma brownianIntegrable_clamped_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} (T : ℝ≥0)
    {M Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM : IsBoundedProgMatrixProcess ℱ P T M) (hZ_pred : IsStronglyPredictable ℱ Z)
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω))
    (hZ_int2 : Integrable (fun ω ↦
      (sSup ((fun r ↦ Matrix.matrixFrobNorm (Z r ω)) '' Set.Icc 0 T)) ^ 2) P)
    (a b : Fin d) :
    BrownianIntegrable ℱ P (fun s ω ↦ (clampedPredMatrix ℱ P T M s ω * Z s ω) a b) := by
  have hprod_pred := isStronglyPredictable_mul_matrix
    (isStronglyPredictable_clampedPredMatrix P T (isBoundedProgMatrixProcess_def ℱ P T M ▸ hM).1)
    hZ_pred
  have hab_pred : IsStronglyPredictable ℱ (fun s ω ↦ (clampedPredMatrix ℱ P T M s ω * Z s ω) a b) :=
    ((continuous_apply b).comp (continuous_apply a :
      Continuous (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X a))).comp_stronglyMeasurable hprod_pred
  refine ⟨hab_pred, fun r ↦ ?_⟩
  let S (ω : Ω) : ℝ := sSup ((fun u ↦ Matrix.matrixFrobNorm (Z u ω)) '' Set.Icc 0 T)
  let K : ℝ := procFrobSupNorm P T M
  have := isFiniteMeasure_nnvolume_Ioc r
  rw [comap_nnreal_Ioc_eq_nnvolume]
  have haesm : AEStronglyMeasurable
      (Function.uncurry (fun s ω ↦ (clampedPredMatrix ℱ P T M s ω * Z s ω) a b))
      ((nnvolume.restrict (Ioc 0 r)).prod P) :=
    (hab_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff haesm (by norm_num) (by norm_num)]
  have hdom : Integrable (fun p : ℝ≥0 × Ω ↦ (K * S p.2) ^ 2)
      ((nnvolume.restrict (Ioc 0 r)).prod P) :=
    ((integrable_const (1 : ℝ)).mul_prod (hZ_int2.const_mul (K ^ 2))).congr
      (.of_forall fun p ↦ by simp [S, mul_pow])
  refine hdom.mono' ((haesm.norm.pow 2).congr (.of_forall fun p ↦ by
    simp [ENNReal.toReal_ofNat])) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hZ_cont] with ⟨s, ω⟩ hcont
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
    sq_abs]
  dsimp only [Function.uncurry]
  by_cases hs : s ≤ T
  · have hent : |(clampedPredMatrix ℱ P T M s ω * Z s ω) a b| ≤
        Matrix.matrixFrobNorm (clampedPredMatrix ℱ P T M s ω * Z s ω) := by
      simpa only [Real.norm_eq_abs] using
        entry_norm_le_frobNorm' (clampedPredMatrix ℱ P T M s ω * Z s ω) a b
    have hle := hent.trans (frobNorm_clamped_mul_le P M hcont hs le_rfl)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
  · rw [(frobNorm_clampedPredMatrix_le ℱ P T M s ω).2 (not_le.mp hs), zero_mul, Matrix.zero_apply,
      zero_pow (by norm_num)]
    exact sq_nonneg _

private lemma prod_integrable_clamped_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} (T t : ℝ≥0)
    {M Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM : IsBoundedProgMatrixProcess ℱ P T M) (hZ_pred : IsStronglyPredictable ℱ Z)
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ Z u ω)) {m : ℕ}
    (hZ_int : Integrable (fun ω ↦
      (sSup ((fun r ↦ Matrix.matrixFrobNorm (Z r ω)) '' Set.Icc 0 T)) ^ (2 * m)) P) :
    Integrable (fun p : ℝ≥0 × Ω ↦
      Matrix.matrixFrobNorm (clampedPredMatrix ℱ P T M p.1 p.2 * Z p.1 p.2) ^ (2 * m))
      ((nnvolume.restrict (Ioc 0 t)).prod P) := by
  have hprod_pred := isStronglyPredictable_mul_matrix
    (isStronglyPredictable_clampedPredMatrix P T (isBoundedProgMatrixProcess_def ℱ P T M ▸ hM).1)
    hZ_pred
  have haesm : AEStronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦
        Matrix.matrixFrobNorm (clampedPredMatrix ℱ P T M p.1 p.2 * Z p.1 p.2) ^ (2 * m))
      ((nnvolume.restrict (Ioc 0 t)).prod P) :=
    ((Matrix.continuous_matrixFrobNorm.pow (2 * m)).comp_stronglyMeasurable
      (hprod_pred.mono ℱ.predictable_le_prod)).aestronglyMeasurable
  have := isFiniteMeasure_nnvolume_Ioc t
  let K : ℝ := procFrobSupNorm P T M
  let S (ω : Ω) : ℝ := sSup ((fun r ↦ Matrix.matrixFrobNorm (Z r ω)) '' Set.Icc 0 T)
  have hdom : Integrable (fun p : ℝ≥0 × Ω ↦ (K * S p.2) ^ (2 * m))
      ((nnvolume.restrict (Ioc 0 t)).prod P) :=
    ((integrable_const (1 : ℝ)).mul_prod (hZ_int.const_mul (K ^ (2 * m)))).congr
      (.of_forall fun p ↦ by simp [S, mul_pow])
  refine hdom.mono' haesm ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hZ_cont] with ⟨s, ω⟩ hcont
  rw [Real.norm_of_nonneg (pow_nonneg (Matrix.matrixFrobNorm_nonneg _) _)]
  by_cases hs : s ≤ T
  · exact pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _)
      (frobNorm_clamped_mul_le P M hcont hs le_rfl) (2 * m)
  · rw [(frobNorm_clampedPredMatrix_le ℱ P T M s ω).2 (not_le.mp hs), zero_mul,
      Matrix.matrixFrobNorm_zero]
    rcases m with _ | m'
    · simp
    · rw [zero_pow (by omega)]; exact (even_two_mul (m' + 1)).pow_nonneg _

private lemma ae_continuous_matTimeIntegral_clamped {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} (T : ℝ≥0)
    {M Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM : IsBoundedProgMatrixProcess ℱ P T M) (hZ_pred : IsStronglyPredictable ℱ Z)
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ Z u ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦
      matTimeIntegral (fun s ↦ clampedPredMatrix ℱ P T M s ω * Z s ω) t) := by
  have hprod_pred := isStronglyPredictable_mul_matrix
    (isStronglyPredictable_clampedPredMatrix P T (isBoundedProgMatrixProcess_def ℱ P T M ▸ hM).1)
    hZ_pred
  filter_upwards [hZ_cont] with ω hcont
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  have hmeas : Measurable (fun s : ℝ≥0 ↦ (clampedPredMatrix ℱ P T M s ω * Z s ω) a b) :=
    (((continuous_apply b).comp (continuous_apply a :
      Continuous (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X a))).comp_stronglyMeasurable
        (hprod_pred.mono ℱ.predictable_le_prod)).measurable.comp
      (measurable_id.prodMk measurable_const)
  let C : ℝ := procFrobSupNorm P T M * sSup ((fun u ↦ Matrix.matrixFrobNorm (Z u ω)) '' Icc 0 T)
  have hint_T : IntegrableOn (fun s ↦ (clampedPredMatrix ℱ P T M s ω * Z s ω) a b)
      (Ioc 0 T) nnvolume := by
    have := isFiniteMeasure_nnvolume_Ioc T
    refine (integrable_const C).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (entry_norm_le_frobNorm' (clampedPredMatrix ℱ P T M s ω * Z s ω) a b).trans
      (frobNorm_clamped_mul_le P M hcont hs.2 le_rfl)
  have hco := (continuousOn_and_boundedVariationOn_integral_Ioc hint_T).1
  refine (hco.comp_continuous (continuous_id.min continuous_const) fun t ↦
    ⟨zero_le, min_le_right t T⟩).congr fun t ↦ ?_
  simp only [Function.comp_apply, id_eq, matTimeIntegral_apply, nnvolume_restrict_Iic_eq_Ioc'']
  by_cases ht : t ≤ T
  · simp only [min_eq_left ht]
  · push Not at ht
    simp only [min_eq_right ht.le, min_self]
    have hsplit : Ioc 0 t = Ioc 0 T ∪ Ioc T t := (Ioc_union_Ioc_eq_Ioc zero_le ht.le).symm
    have hzero : ∫ s in Ioc T t, (clampedPredMatrix ℱ P T M s ω * Z s ω) a b ∂nnvolume = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        rw [(frobNorm_clampedPredMatrix_le ℱ P T M s ω).2 hs.1, zero_mul, Matrix.zero_apply]
    have hint2 : IntegrableOn (fun s ↦ (clampedPredMatrix ℱ P T M s ω * Z s ω) a b)
        (Ioc T t) nnvolume :=
      (integrableOn_zero (μ := nnvolume) (s := Ioc T t)).congr_fun (fun s hs ↦ by
        rw [(frobNorm_clampedPredMatrix_le ℱ P T M s ω).2 hs.1, zero_mul, Matrix.zero_apply])
        measurableSet_Ioc
    rw [hsplit, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint_T hint2,
      hzero, add_zero]

private lemma integral_clamped_mul_pow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} {T t : ℝ≥0} (ht : t ≤ T)
    {M Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM : IsBoundedProgMatrixProcess ℱ P T M) (hZ_pred : IsStronglyPredictable ℱ Z)
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ Z u ω)) {m p : ℕ} {coef : ℝ}
    (hZ_mom : ∀ u ≤ T,
      Integrable (fun ω ↦ (sSup ((fun r ↦ Matrix.matrixFrobNorm (Z r ω)) '' Icc 0 u)) ^ (2 * m)) P ∧
      ∫ ω, (sSup ((fun r ↦ Matrix.matrixFrobNorm (Z r ω)) '' Icc 0 u)) ^ (2 * m) ∂P ≤
        coef * (u : ℝ) ^ p) :
    ∫ u in Ioc 0 t, (∫ ω, Matrix.matrixFrobNorm (clampedPredMatrix ℱ P T M u ω * Z u ω) ^
        (2 * m) ∂P) ∂nnvolume ≤
      procFrobSupNorm P T M ^ (2 * m) * (coef * ((t : ℝ) ^ (p + 1) / ((p : ℝ) + 1))) := by
  have hprod_pred := isStronglyPredictable_mul_matrix
    (isStronglyPredictable_clampedPredMatrix P T (isBoundedProgMatrixProcess_def ℱ P T M ▸ hM).1)
    hZ_pred
  have hprod_int := prod_integrable_clamped_mul T t hM hZ_pred hZ_cont (hZ_mom T le_rfl).1
  have hint_rhs : IntegrableOn (fun u : ℝ≥0 ↦
      procFrobSupNorm P T M ^ (2 * m) * (coef * (u : ℝ) ^ p)) (Ioc 0 t) nnvolume := by
    have := isFiniteMeasure_nnvolume_Ioc t
    exact ((continuous_const.mul (continuous_const.mul
      (NNReal.continuous_coe.pow p))).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  calc ∫ u in Ioc 0 t, (∫ ω, Matrix.matrixFrobNorm
          (clampedPredMatrix ℱ P T M u ω * Z u ω) ^ (2 * m) ∂P) ∂nnvolume
      ≤ ∫ u in Ioc 0 t, procFrobSupNorm P T M ^ (2 * m) * (coef * (u : ℝ) ^ p) ∂nnvolume := by
        refine setIntegral_mono_on hprod_int.integral_prod_left hint_rhs measurableSet_Ioc
          fun u hu ↦ ?_
        obtain ⟨hZu_int, hZu_bd⟩ := hZ_mom u (hu.2.trans ht)
        have hsm : StronglyMeasurable (fun ω ↦ Matrix.matrixFrobNorm
            (clampedPredMatrix ℱ P T M u ω * Z u ω) ^ (2 * m)) :=
          (Matrix.continuous_matrixFrobNorm.pow (2 * m)).comp_stronglyMeasurable
            ((hprod_pred.stronglyAdapted u).mono (ℱ.le u))
        have hdom_ae : ∀ᵐ ω ∂P, Matrix.matrixFrobNorm (clampedPredMatrix ℱ P T M u ω * Z u ω) ^
            (2 * m) ≤ procFrobSupNorm P T M ^ (2 * m) *
              (sSup ((fun r ↦ Matrix.matrixFrobNorm (Z r ω)) '' Icc 0 u)) ^ (2 * m) := by
          filter_upwards [hZ_cont] with ω hcont
          exact (pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _)
            (frobNorm_clamped_mul_le P M hcont le_rfl (hu.2.trans ht)) (2 * m)).trans_eq
            (mul_pow _ _ _)
        have hint_ω : Integrable (fun ω ↦ Matrix.matrixFrobNorm
            (clampedPredMatrix ℱ P T M u ω * Z u ω) ^ (2 * m)) P :=
          (hZu_int.const_mul _).mono' hsm.aestronglyMeasurable
            (hdom_ae.mono fun ω hω ↦ by
              rwa [Real.norm_of_nonneg (pow_nonneg (Matrix.matrixFrobNorm_nonneg _) _)])
        have hstep : ∫ ω, Matrix.matrixFrobNorm (clampedPredMatrix ℱ P T M u ω * Z u ω) ^
            (2 * m) ∂P ≤ procFrobSupNorm P T M ^ (2 * m) * ∫ ω,
              (sSup ((fun r ↦ Matrix.matrixFrobNorm (Z r ω)) '' Icc 0 u)) ^ (2 * m) ∂P := by
          rw [← integral_const_mul]; exact integral_mono_ae hint_ω (hZu_int.const_mul _) hdom_ae
        exact hstep.trans
          (mul_le_mul_of_nonneg_left hZu_bd (pow_nonneg (procFrobSupNorm_nonneg P T M) _))
    _ = procFrobSupNorm P T M ^ (2 * m) * (coef * ((t : ℝ) ^ (p + 1) / ((p : ℝ) + 1))) := by
        rw [integral_const_mul, integral_const_mul, setIntegral_pow_nnvolume_Ioc]

private lemma picardBivCoeff_induction {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) {T : ℝ≥0}
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) :
    ∀ k a b : ℕ, a + b = k →
      IsStronglyPredictable ℱ (picardBivCoeff hW T A B a b) ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ picardBivCoeff hW T A B a b t ω)) ∧
        ∀ {m : ℕ}, 1 ≤ m → ∀ t ≤ T,
          Integrable (fun ω ↦
            (sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B a b r ω)) ''
              Set.Icc 0 t)) ^ (2 * m)) P ∧
          ∫ ω, (sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B a b r ω)) ''
              Set.Icc 0 t)) ^ (2 * m) ∂P ≤
            (d : ℝ) ^ m * picardDiffConst m d q P T A ^ a * picardDriftConst m P T B ^ b *
              (t : ℝ) ^ (m * a + 2 * m * b) / ((a.factorial : ℝ) * (b.factorial : ℝ)) := by
  have := hW.isProbabilityMeasure
  intro k
  induction k with
  | zero =>
    intro a b hab
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
    have h1_pred : IsStronglyPredictable ℱ (picardBivCoeff hW T A B 0 0) := by
      change StronglyMeasurable[ℱ.predictable] _
      rw [show Function.uncurry (picardBivCoeff hW T A B 0 0) =
          fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) by
        ext ⟨t, ω⟩ i j; exact congrFun (congrFun (picardBivCoeff_zero_zero hW T A B t ω) i) j]
      exact stronglyMeasurable_const
    refine ⟨h1_pred,
      .of_forall fun ω ↦ continuous_const.congr fun t ↦
        (picardBivCoeff_zero_zero hW T A B t ω).symm,
      fun {m} _ t _ ↦ ?_⟩
    have hconst (ω : Ω) :
        (sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B 0 0 r ω)) ''
          Set.Icc 0 t)) ^ (2 * m) = (d : ℝ) ^ m := by
      have himg : (fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B 0 0 r ω)) ''
          Set.Icc 0 t = {Real.sqrt (d : ℝ)} := by
        ext y; simp only [mem_image, mem_Icc, picardBivCoeff_zero_zero,
          matrixFrobNorm_one_eq_sqrt, mem_singleton_iff]
        exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun hy ↦ ⟨0, ⟨le_rfl, zero_le⟩, hy.symm⟩⟩
      rw [himg, csSup_singleton, pow_mul, Real.sq_sqrt (Nat.cast_nonneg d)]
    simp_rw [hconst]; refine ⟨integrable_const _, by simp [integral_const]⟩
  | succ k ih =>
    have hdiff_step : ∀ a' b' : ℕ, a' + b' = k →
        let σ := fun j s ω' ↦ clampedPredMatrix ℱ P T (A j) s ω' *
          picardBivCoeff hW T A B a' b' s ω'
        IsStronglyPredictable ℱ (matItoIntegral hW σ) ∧
          (∀ᵐ ω ∂P, Continuous (fun t ↦ matItoIntegral hW σ t ω)) ∧
          ∀ {m : ℕ}, 1 ≤ m → ∀ t ≤ T,
            Integrable (fun ω ↦
              (sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW σ r ω)) ''
                Set.Icc 0 t)) ^ (2 * m)) P ∧
            (2 : ℝ) ^ (2 * m) * ∫ ω, (sSup ((fun r ↦
                Matrix.matrixFrobNorm (matItoIntegral hW σ r ω)) '' Set.Icc 0 t)) ^ (2 * m) ∂P ≤
              (d : ℝ) ^ m * picardDiffConst m d q P T A ^ (a' + 1) *
                picardDriftConst m P T B ^ b' * (t : ℝ) ^ (m * (a' + 1) + 2 * m * b') /
                ((a'.factorial : ℝ) * (b'.factorial : ℝ) *
                  ((m * a' + 2 * m * b' : ℕ) + 1 : ℝ)) := by
      intro a' b' hab'
      obtain ⟨hZ_pred, hZ_cont, hZ_mom⟩ := ih a' b' hab'
      have hσ_bi : ∀ j r c, BrownianIntegrable ℱ P
          (fun s ω ↦ (clampedPredMatrix ℱ P T (A j) s ω * picardBivCoeff hW T A B a' b' s ω) r c) :=
        fun j r c ↦ brownianIntegrable_clamped_mul T (hA j) hZ_pred hZ_cont
          (by simpa using (hZ_mom (m := 1) le_rfl T le_rfl).1) r c
      refine ⟨isStronglyPredictable_matItoIntegral hW hc hσ_bi,
        ae_continuous_matItoIntegral hW hc hσ_bi, fun {m} hm t ht ↦ ?_⟩
      obtain ⟨hint, hbd⟩ := integral_pow_two_mul_sSup_frobNorm_matItoIntegral_le hW hc hσ_bi hm t
        fun j ↦ prod_integrable_clamped_mul T t (hA j) hZ_pred hZ_cont (hZ_mom hm T le_rfl).1
      refine ⟨hint, ?_⟩
      let c0 : ℝ := ((d * d : ℕ) : ℝ) ^ (m - 1) * (q : ℝ) ^ (2 * m - 1) *
        ((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) * (m * (2 * m - 1) : ℝ) ^ m
      have hc0_nn : 0 ≤ c0 := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (pow_nonneg (div_nonneg (by positivity) (by linarith)) _)) (pow_nonneg (by nlinarith) _)
      let coef : ℝ := (d : ℝ) ^ m * picardDiffConst m d q P T A ^ a' *
        picardDriftConst m P T B ^ b' / ((a'.factorial : ℝ) * (b'.factorial : ℝ))
      have hj_le (j : Fin q) := integral_clamped_mul_pow_le ht (hA j) hZ_pred hZ_cont
        (m := m) (p := m * a' + 2 * m * b') (coef := coef) fun u hu ↦ by
          obtain ⟨hi, hb⟩ := hZ_mom hm u hu
          exact ⟨hi, by simpa only [coef, mul_div_right_comm] using hb⟩
      have hsum_le := hbd.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ hj_le j) (mul_nonneg hc0_nn (by positivity)))
      refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
      rw [← Finset.sum_mul]
      have ht_exp : (t : ℝ) ^ (m - 1) * (t : ℝ) ^ (m * a' + 2 * m * b' + 1) =
          (t : ℝ) ^ (m * (a' + 1) + 2 * m * b') := by
        rw [← pow_add]; congr 1
        calc m - 1 + (m * a' + 2 * m * b' + 1) = m + m * a' + 2 * m * b' := by omega
          _ = m * (a' + 1) + 2 * m * b' := by ring
      have hC1 : picardDiffConst m d q P T A =
          (2 : ℝ) ^ (2 * m) * c0 * ∑ j : Fin q, procFrobSupNorm P T (A j) ^ (2 * m) := by
        rw [picardDiffConst_def]; dsimp only [c0]; ring
      dsimp only [coef]
      rw [pow_succ _ a']
      calc (2 : ℝ) ^ (2 * m) * (c0 * (t : ℝ) ^ (m - 1) *
              ((∑ j : Fin q, procFrobSupNorm P T (A j) ^ (2 * m)) *
                ((d : ℝ) ^ m * picardDiffConst m d q P T A ^ a' *
                  picardDriftConst m P T B ^ b' / ((a'.factorial : ℝ) * (b'.factorial : ℝ)) *
                  ((t : ℝ) ^ (m * a' + 2 * m * b' + 1) /
                    (((m * a' + 2 * m * b' : ℕ) : ℝ) + 1)))))
          = ((d : ℝ) ^ m * (picardDiffConst m d q P T A ^ a' * ((2 : ℝ) ^ (2 * m) * c0 *
              ∑ j : Fin q, procFrobSupNorm P T (A j) ^ (2 * m))) *
              picardDriftConst m P T B ^ b' *
              ((t : ℝ) ^ (m - 1) * (t : ℝ) ^ (m * a' + 2 * m * b' + 1))) /
              ((a'.factorial : ℝ) * (b'.factorial : ℝ) *
                (((m * a' + 2 * m * b' : ℕ) : ℝ) + 1)) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
        _ = _ := by rw [← hC1, ht_exp]
    have hdrift_step : ∀ a' b' : ℕ, a' + b' = k →
        let M := fun s ω ↦ clampedPredMatrix ℱ P T B s ω * picardBivCoeff hW T A B a' b' s ω
        IsStronglyPredictable ℱ (fun t ω ↦ matTimeIntegral (fun s ↦ M s ω) t) ∧
          (∀ᵐ ω ∂P, Continuous (fun t ↦ matTimeIntegral (fun s ↦ M s ω) t)) ∧
          ∀ {m : ℕ}, 1 ≤ m → ∀ t ≤ T,
            Integrable (fun ω ↦
              (sSup ((fun r ↦ Matrix.matrixFrobNorm (matTimeIntegral (fun s ↦ M s ω) r)) ''
                Set.Icc 0 t)) ^ (2 * m)) P ∧
            (2 : ℝ) ^ (2 * m) * ∫ ω, (sSup ((fun r ↦
                Matrix.matrixFrobNorm (matTimeIntegral (fun s ↦ M s ω) r)) '' Set.Icc 0 t)) ^
                (2 * m) ∂P ≤
              (d : ℝ) ^ m * picardDiffConst m d q P T A ^ a' *
                picardDriftConst m P T B ^ (b' + 1) * (t : ℝ) ^ (m * a' + 2 * m * (b' + 1)) /
                ((a'.factorial : ℝ) * (b'.factorial : ℝ) *
                  ((m * a' + 2 * m * b' : ℕ) + 1 : ℝ)) := by
      intro a' b' hab'
      obtain ⟨hZ_pred, hZ_cont, hZ_mom⟩ := ih a' b' hab'
      have hM_pred := isStronglyPredictable_mul_matrix
        (isStronglyPredictable_clampedPredMatrix P T
          (isBoundedProgMatrixProcess_def ℱ P T B ▸ hB).1)
        hZ_pred
      refine ⟨isStronglyPredictable_matTimeIntegral hM_pred,
        ae_continuous_matTimeIntegral_clamped T hB hZ_pred hZ_cont, fun {m} hm t ht ↦ ?_⟩
      obtain ⟨hint, hbd⟩ := integral_pow_two_mul_sSup_frobNorm_matTimeIntegral_le
        (hM_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable hm
        (prod_integrable_clamped_mul T t hB hZ_pred hZ_cont (hZ_mom hm T le_rfl).1)
      refine ⟨hint, ?_⟩
      let coef : ℝ := (d : ℝ) ^ m * picardDiffConst m d q P T A ^ a' *
        picardDriftConst m P T B ^ b' / ((a'.factorial : ℝ) * (b'.factorial : ℝ))
      have hmono := integral_clamped_mul_pow_le ht hB hZ_pred hZ_cont
        (m := m) (p := m * a' + 2 * m * b') (coef := coef) fun u hu ↦ by
          obtain ⟨hi, hb⟩ := hZ_mom hm u hu
          exact ⟨hi, by simpa only [coef, mul_div_right_comm] using hb⟩
      refine (mul_le_mul_of_nonneg_left
        (hbd.trans (mul_le_mul_of_nonneg_left hmono (by positivity))) (by positivity)).trans_eq ?_
      have ht_exp : (t : ℝ) ^ (2 * m - 1) * (t : ℝ) ^ (m * a' + 2 * m * b' + 1) =
          (t : ℝ) ^ (m * a' + 2 * m * (b' + 1)) := by
        rw [← pow_add]; congr 1
        calc 2 * m - 1 + (m * a' + 2 * m * b' + 1) = m * a' + 2 * m * b' + 2 * m := by omega
          _ = m * a' + 2 * m * (b' + 1) := by ring
      have hC2 : picardDriftConst m P T B = (2 : ℝ) ^ (2 * m) * procFrobSupNorm P T B ^ (2 * m) :=
        picardDriftConst_def m P T B
      dsimp only [coef]
      rw [pow_succ _ b']
      calc (2 : ℝ) ^ (2 * m) * ((t : ℝ) ^ (2 * m - 1) * (procFrobSupNorm P T B ^ (2 * m) *
              ((d : ℝ) ^ m * picardDiffConst m d q P T A ^ a' *
                picardDriftConst m P T B ^ b' / ((a'.factorial : ℝ) * (b'.factorial : ℝ)) *
                ((t : ℝ) ^ (m * a' + 2 * m * b' + 1) /
                  (((m * a' + 2 * m * b' : ℕ) : ℝ) + 1)))))
          = ((d : ℝ) ^ m * picardDiffConst m d q P T A ^ a' *
              (picardDriftConst m P T B ^ b' *
                ((2 : ℝ) ^ (2 * m) * procFrobSupNorm P T B ^ (2 * m))) *
              ((t : ℝ) ^ (2 * m - 1) * (t : ℝ) ^ (m * a' + 2 * m * b' + 1))) /
              ((a'.factorial : ℝ) * (b'.factorial : ℝ) *
                (((m * a' + 2 * m * b' : ℕ) : ℝ) + 1)) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
        _ = _ := by rw [← hC2, ht_exp]
    intro a b hab
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        obtain ⟨hp, hc', hm'⟩ := hdrift_step 0 b' (by omega)
        have hpred : IsStronglyPredictable ℱ (picardBivCoeff hW T A B 0 (b' + 1)) := by
          change StronglyMeasurable[ℱ.predictable] _
          rw [show Function.uncurry (picardBivCoeff hW T A B 0 (b' + 1)) =
              Function.uncurry (fun t ω ↦ matTimeIntegral (fun s ↦
                clampedPredMatrix ℱ P T B s ω * picardBivCoeff hW T A B 0 b' s ω) t) by
            ext ⟨t, ω⟩ i j
            exact congrFun (congrFun (picardBivCoeff_zero_succ hW T A B b' t ω) i) j]
          exact hp
        have hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ picardBivCoeff hW T A B 0 (b' + 1) t ω) :=
          hc'.mono fun ω hω ↦ hω.congr fun t ↦ (picardBivCoeff_zero_succ hW T A B b' t ω).symm
        refine ⟨hpred, hcont, fun {m} hm t ht ↦ ?_⟩
        obtain ⟨hint, hbd⟩ := hm' hm t ht
        have heq_f : (fun ω ↦ (sSup ((fun r ↦ Matrix.matrixFrobNorm
            (picardBivCoeff hW T A B 0 (b' + 1) r ω)) '' Set.Icc 0 t)) ^ (2 * m)) =
            fun ω ↦ (sSup ((fun r ↦ Matrix.matrixFrobNorm (matTimeIntegral (fun s ↦
              clampedPredMatrix ℱ P T B s ω * picardBivCoeff hW T A B 0 b' s ω) r)) ''
              Set.Icc 0 t)) ^ (2 * m) := by
          ext ω; simp_rw [picardBivCoeff_zero_succ]
        refine ⟨heq_f ▸ hint, ?_⟩
        rw [heq_f]
        have hle1 : ∫ ω, (sSup ((fun r ↦ Matrix.matrixFrobNorm (matTimeIntegral (fun s ↦
            clampedPredMatrix ℱ P T B s ω * picardBivCoeff hW T A B 0 b' s ω) r)) ''
            Set.Icc 0 t)) ^ (2 * m) ∂P ≤
            (2 : ℝ) ^ (2 * m) * ∫ ω, (sSup ((fun r ↦ Matrix.matrixFrobNorm (matTimeIntegral (fun s ↦
              clampedPredMatrix ℱ P T B s ω * picardBivCoeff hW T A B 0 b' s ω) r)) ''
              Set.Icc 0 t)) ^ (2 * m) ∂P :=
          le_mul_of_one_le_left (integral_nonneg fun _ ↦ (even_two_mul m).pow_nonneg _)
            (one_le_pow₀ (by norm_num))
        refine (hle1.trans hbd).trans ?_
        have hden : ((0 : ℕ).factorial : ℝ) * ((b' + 1).factorial : ℝ) ≤
            ((0 : ℕ).factorial : ℝ) * (b'.factorial : ℝ) *
              (((m * 0 + 2 * m * b' : ℕ) : ℝ) + 1) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hge : ((b' + 1 : ℕ) : ℝ) ≤ (((m * 0 + 2 * m * b' : ℕ) : ℝ) + 1) := by
            have : b' + 1 ≤ m * 0 + 2 * m * b' + 1 := by nlinarith
            exact_mod_cast this
          have hbf : (0 : ℝ) ≤ (b'.factorial : ℝ) := by positivity
          have h0f : ((0 : ℕ).factorial : ℝ) = 1 := by simp
          rw [h0f, one_mul, one_mul]; nlinarith
        exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (pow_nonneg (picardDiffConst_nonneg hm d q P T A) _))
          (pow_nonneg (picardDriftConst_nonneg m P T B) _)) (by positivity)) (by positivity) hden
    | succ a' =>
      cases b with
      | zero =>
        obtain ⟨hp, hc', hm'⟩ := hdiff_step a' 0 (by omega)
        have hpred : IsStronglyPredictable ℱ (picardBivCoeff hW T A B (a' + 1) 0) := by
          change StronglyMeasurable[ℱ.predictable] _
          rw [show Function.uncurry (picardBivCoeff hW T A B (a' + 1) 0) =
              Function.uncurry (matItoIntegral hW fun j s ω' ↦
                clampedPredMatrix ℱ P T (A j) s ω' * picardBivCoeff hW T A B a' 0 s ω') by
            ext ⟨t, ω⟩ i j
            exact congrFun (congrFun (picardBivCoeff_succ_zero hW T A B a' t ω) i) j]
          exact hp
        have hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ picardBivCoeff hW T A B (a' + 1) 0 t ω) :=
          hc'.mono fun ω hω ↦ hω.congr fun t ↦ (picardBivCoeff_succ_zero hW T A B a' t ω).symm
        refine ⟨hpred, hcont, fun {m} hm t ht ↦ ?_⟩
        obtain ⟨hint, hbd⟩ := hm' hm t ht
        have heq_f : (fun ω ↦ (sSup ((fun r ↦ Matrix.matrixFrobNorm
            (picardBivCoeff hW T A B (a' + 1) 0 r ω)) '' Set.Icc 0 t)) ^ (2 * m)) =
            fun ω ↦ (sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW
              (fun j s ω' ↦ clampedPredMatrix ℱ P T (A j) s ω' *
                picardBivCoeff hW T A B a' 0 s ω') r ω)) '' Set.Icc 0 t)) ^ (2 * m) := by
          ext ω; simp_rw [picardBivCoeff_succ_zero]
        refine ⟨heq_f ▸ hint, ?_⟩
        rw [heq_f]
        have hle1 : ∫ ω, (sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW
            (fun j s ω' ↦ clampedPredMatrix ℱ P T (A j) s ω' *
              picardBivCoeff hW T A B a' 0 s ω') r ω)) '' Set.Icc 0 t)) ^ (2 * m) ∂P ≤
            (2 : ℝ) ^ (2 * m) * ∫ ω, (sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW
              (fun j s ω' ↦ clampedPredMatrix ℱ P T (A j) s ω' *
                picardBivCoeff hW T A B a' 0 s ω') r ω)) '' Set.Icc 0 t)) ^ (2 * m) ∂P :=
          le_mul_of_one_le_left (integral_nonneg fun _ ↦ (even_two_mul m).pow_nonneg _)
            (one_le_pow₀ (by norm_num))
        refine (hle1.trans hbd).trans ?_
        have hden : (((a' + 1).factorial : ℝ) * ((0 : ℕ).factorial : ℝ)) ≤
            (a'.factorial : ℝ) * ((0 : ℕ).factorial : ℝ) *
              (((m * a' + 2 * m * 0 : ℕ) : ℝ) + 1) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hge : ((a' + 1 : ℕ) : ℝ) ≤ (((m * a' + 2 * m * 0 : ℕ) : ℝ) + 1) := by
            have : a' + 1 ≤ m * a' + 2 * m * 0 + 1 := by nlinarith
            exact_mod_cast this
          have haf : (0 : ℝ) ≤ (a'.factorial : ℝ) := by positivity
          have h0f : ((0 : ℕ).factorial : ℝ) = 1 := by simp
          rw [h0f, mul_one, mul_one]; nlinarith
        exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (pow_nonneg (picardDiffConst_nonneg hm d q P T A) _))
          (pow_nonneg (picardDriftConst_nonneg m P T B) _)) (by positivity)) (by positivity) hden
      | succ b' =>
        obtain ⟨hp1, hc1, hm1⟩ := hdiff_step a' (b' + 1) (by omega)
        obtain ⟨hp2, hc2, hm2⟩ := hdrift_step (a' + 1) b' (by omega)
        have hpred : IsStronglyPredictable ℱ (picardBivCoeff hW T A B (a' + 1) (b' + 1)) := by
          let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
          have heq : Function.uncurry (picardBivCoeff hW T A B (a' + 1) (b' + 1)) =
              fun p : ℝ≥0 × Ω ↦ matItoIntegral hW
                  (fun j s ω' ↦ clampedPredMatrix ℱ P T (A j) s ω' *
                    picardBivCoeff hW T A B a' (b' + 1) s ω') p.1 p.2 +
                matTimeIntegral (fun s ↦ clampedPredMatrix ℱ P T B s p.2 *
                  picardBivCoeff hW T A B (a' + 1) b' s p.2) p.1 := by
            ext ⟨t, ω⟩ i j
            exact congrFun (congrFun (picardBivCoeff_succ_succ hW T A B a' b' t ω) i) j
          change StronglyMeasurable[ℱ.predictable]
            (Function.uncurry (picardBivCoeff hW T A B (a' + 1) (b' + 1)))
          rw [heq]; exact continuous_add.comp_stronglyMeasurable (hp1.prodMk hp2)
        have hcont : ∀ᵐ ω ∂P,
            Continuous (fun t ↦ picardBivCoeff hW T A B (a' + 1) (b' + 1) t ω) := by
          filter_upwards [hc1, hc2] with ω h1 h2
          exact (h1.add h2).congr fun t ↦ (picardBivCoeff_succ_succ hW T A B a' b' t ω).symm
        refine ⟨hpred, hcont, fun {m} hm t ht ↦ ?_⟩
        obtain ⟨hint1, hbd1⟩ := hm1 hm t ht
        obtain ⟨hint2, hbd2⟩ := hm2 hm t ht
        let S1 (ω : Ω) : ℝ := sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW
          (fun j s ω' ↦ clampedPredMatrix ℱ P T (A j) s ω' *
            picardBivCoeff hW T A B a' (b' + 1) s ω') r ω)) '' Set.Icc 0 t)
        let S2 (ω : Ω) : ℝ := sSup ((fun r ↦ Matrix.matrixFrobNorm (matTimeIntegral
          (fun s ↦ clampedPredMatrix ℱ P T B s ω *
            picardBivCoeff hW T A B (a' + 1) b' s ω) r)) '' Set.Icc 0 t)
        let S (ω : Ω) : ℝ := sSup ((fun r ↦ Matrix.matrixFrobNorm
          (picardBivCoeff hW T A B (a' + 1) (b' + 1) r ω)) '' Set.Icc 0 t)
        have hae_le : ∀ᵐ ω ∂P, S ω ^ (2 * m) ≤
            (2 : ℝ) ^ (2 * m) * (S1 ω ^ (2 * m) + S2 ω ^ (2 * m)) := by
          filter_upwards [hc1, hc2, hcont] with ω h1 h2 h12
          have hb1 : BddAbove ((fun r ↦ Matrix.matrixFrobNorm _) '' Icc 0 t) :=
            (isCompact_Icc.image (Matrix.continuous_matrixFrobNorm.comp h1)).bddAbove
          have hb2 : BddAbove ((fun r ↦ Matrix.matrixFrobNorm _) '' Icc 0 t) :=
            (isCompact_Icc.image (Matrix.continuous_matrixFrobNorm.comp h2)).bddAbove
          have hS1_nn : 0 ≤ S1 ω := (Matrix.matrixFrobNorm_nonneg _).trans
            (le_csSup hb1 ⟨0, left_mem_Icc.mpr zero_le, rfl⟩)
          have hS2_nn : 0 ≤ S2 ω := (Matrix.matrixFrobNorm_nonneg _).trans
            (le_csSup hb2 ⟨0, left_mem_Icc.mpr zero_le, rfl⟩)
          have hS_le : S ω ≤ S1 ω + S2 ω := by
            refine csSup_le ⟨_, ⟨0, left_mem_Icc.mpr zero_le, rfl⟩⟩ ?_
            rintro _ ⟨r, hr, rfl⟩
            dsimp only
            rw [picardBivCoeff_succ_succ]
            exact (Matrix.matrixFrobNorm_add_le _ _).trans
              (add_le_add (le_csSup hb1 ⟨r, hr, rfl⟩) (le_csSup hb2 ⟨r, hr, rfl⟩))
          have hS_nn : 0 ≤ S ω := (Matrix.matrixFrobNorm_nonneg _).trans
            (le_csSup (isCompact_Icc.image (Matrix.continuous_matrixFrobNorm.comp h12)).bddAbove
              ⟨0, left_mem_Icc.mpr zero_le, rfl⟩)
          exact (pow_le_pow_left₀ hS_nn hS_le (2 * m)).trans (add_pow_two_mul_le m hS1_nn hS2_nn)
        have hdom_int :
            Integrable (fun ω ↦ (2 : ℝ) ^ (2 * m) * (S1 ω ^ (2 * m) + S2 ω ^ (2 * m))) P :=
          (hint1.add hint2).const_mul _
        have hint : Integrable (fun ω ↦ S ω ^ (2 * m)) P :=
          hdom_int.mono' ((aestronglyMeasurable_sSup_frob_Icc hpred hcont t).pow (2 * m))
            (hae_le.mono fun ω hω ↦ by
              rwa [Real.norm_of_nonneg ((even_two_mul m).pow_nonneg _)])
        refine ⟨hint, ?_⟩
        have h1 := integral_mono_ae hint hdom_int hae_le
        rw [integral_const_mul, integral_add hint1 hint2, mul_add] at h1
        have hsum_le := h1.trans (add_le_add hbd1 hbd2)
        have hnum_nn : 0 ≤ (d : ℝ) ^ m * picardDiffConst m d q P T A ^ (a' + 1) *
            picardDriftConst m P T B ^ (b' + 1) *
            (t : ℝ) ^ (m * (a' + 1) + 2 * m * (b' + 1)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
            (pow_nonneg (picardDiffConst_nonneg hm d q P T A) _))
            (pow_nonneg (picardDriftConst_nonneg m P T B) _)) (by positivity)
        have hcomb :
            1 / ((a'.factorial : ℝ) * ((b' + 1).factorial : ℝ) *
                (((m * a' + 2 * m * (b' + 1) : ℕ) : ℝ) + 1)) +
            1 / (((a' + 1).factorial : ℝ) * (b'.factorial : ℝ) *
                (((m * (a' + 1) + 2 * m * b' : ℕ) : ℝ) + 1)) ≤
            1 / (((a' + 1).factorial : ℝ) * ((b' + 1).factorial : ℝ)) := by
          have h1_ge : ((a' + b' + 2 : ℕ) : ℝ) ≤ (((m * a' + 2 * m * (b' + 1) : ℕ) : ℝ) + 1) := by
            have : a' + b' + 2 ≤ m * a' + 2 * m * (b' + 1) + 1 := by nlinarith
            exact_mod_cast this
          have h2_ge : ((a' + b' + 2 : ℕ) : ℝ) ≤ (((m * (a' + 1) + 2 * m * b' : ℕ) : ℝ) + 1) := by
            have : a' + b' + 2 ≤ m * (a' + 1) + 2 * m * b' + 1 := by nlinarith
            exact_mod_cast this
          refine (add_le_add
            (one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_left h1_ge (by positivity)))
            (one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_left h2_ge (by positivity)))).trans_eq ?_
          rw [Nat.factorial_succ a', Nat.factorial_succ b']; push_cast
          have ha_pos : (0 : ℝ) < a'.factorial := by positivity
          have hb_pos : (0 : ℝ) < b'.factorial := by positivity
          have hne1 : (a' : ℝ) + 1 ≠ 0 := by positivity
          have hne2 : (b' : ℝ) + 1 ≠ 0 := by positivity
          have hne3 : (a' : ℝ) + (b' : ℝ) + 2 ≠ 0 := by positivity
          field_simp [ha_pos.ne', hb_pos.ne', hne1, hne2, hne3]; ring
        calc ∫ ω, S ω ^ (2 * m) ∂P
            ≤ _ := hsum_le
          _ = ((d : ℝ) ^ m * picardDiffConst m d q P T A ^ (a' + 1) *
                picardDriftConst m P T B ^ (b' + 1) *
                (t : ℝ) ^ (m * (a' + 1) + 2 * m * (b' + 1))) *
                (1 / ((a'.factorial : ℝ) * ((b' + 1).factorial : ℝ) *
                    (((m * a' + 2 * m * (b' + 1) : ℕ) : ℝ) + 1)) +
                 1 / (((a' + 1).factorial : ℝ) * (b'.factorial : ℝ) *
                    (((m * (a' + 1) + 2 * m * b' : ℕ) : ℝ) + 1))) := by ring
          _ ≤ ((d : ℝ) ^ m * picardDiffConst m d q P T A ^ (a' + 1) *
                picardDriftConst m P T B ^ (b' + 1) *
                (t : ℝ) ^ (m * (a' + 1) + 2 * m * (b' + 1))) *
                (1 / (((a' + 1).factorial : ℝ) * ((b' + 1).factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left hcomb hnum_nn
          _ = _ := by ring

/-- Every bivariate Picard coefficient `picardBivCoeff hW T A B a b` is strongly predictable. -/
theorem isStronglyPredictable_picardBivCoeff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) {T : ℝ≥0}
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (a b : ℕ) :
    IsStronglyPredictable ℱ (picardBivCoeff hW T A B a b) :=
  (picardBivCoeff_induction hW hc hA hB (a + b) a b rfl).1

/-- Every bivariate Picard coefficient `picardBivCoeff hW T A B a b` has `P`-almost surely
continuous sample paths on `ℝ≥0`. -/
theorem ae_continuous_picardBivCoeff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) {T : ℝ≥0}
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (a b : ℕ) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ picardBivCoeff hW T A B a b t ω) :=
  (picardBivCoeff_induction hW hc hA hB (a + b) a b rfl).2.1

/-- Factorial `L^{2m}` (`1 ≤ m`) running-maximum moment bound for the bivariate Picard
coefficients `picardBivCoeff hW T A B a b`:
`E[(sup_{r ∈ [0, t]} ‖Z_{a, b}(r)‖_F)^{2m}] ≤ d^m C_1^a C_2^b t^{m a + 2 m b} / (a! b!)`. -/
theorem integral_pow_sSup_frobNorm_picardBivCoeff_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) {T : ℝ≥0}
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (a b : ℕ) {m : ℕ} (hm : 1 ≤ m) {t : ℝ≥0}
    (ht : t ≤ T) :
    Integrable (fun ω ↦
      (sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B a b r ω)) ''
        Set.Icc 0 t)) ^ (2 * m)) P ∧
      ∫ ω, (sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B a b r ω)) ''
          Set.Icc 0 t)) ^ (2 * m) ∂P ≤
        (d : ℝ) ^ m * picardDiffConst m d q P T A ^ a * picardDriftConst m P T B ^ b *
          (t : ℝ) ^ (m * a + 2 * m * b) / ((a.factorial : ℝ) * (b.factorial : ℝ)) :=
  (picardBivCoeff_induction hW hc hA hB (a + b) a b rfl).2.2 hm t ht

end Papers.arxiv_2001_01098

end
end
