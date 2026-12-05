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

public import Papers.arxiv_2001_01098.MatrixItoFormula

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Probability.Process.StochasticInterval

/-!
# Stopped Open-Ball Matrix Logarithm and Logarithmic Magnus SDEs

Stopped open-ball matrix logarithm `logBallMatrix` and stopped logarithmic Magnus SDE
(`\label{eq:SDE_linear_bbb}` up to `τ ≤ T`) for both real-parameter and complex-parameter
linear matrix Itô SDEs (`\label{eq:SDE_linear_eps}`) in Kamm, Pagliarani, and Pascucci,
*On the Stochastic Magnus Expansion and Its Application to SPDEs* (`arXiv:2001.01098v5`):

- `logBallMatrix`, `logBallMatrix_def`, `logBallMatrix_of_norm_sub_one_lt_one`: Borel-measurable
  principal matrix logarithm truncated outside `{M | ‖M - 1‖ < 1}`.
- `log_realLinearSDESolution_solves_magnusSDE_stopped`: stopped open-ball matrix logarithm solves
  `\label{eq:SDE_linear_bbb}` up to `τ ≤ T` on `[0, τ)`.
- `log_complexLinearSDESolution_solves_magnusSDE_stopped`: real-part specialization for
  complex-valued solutions of `\label{eq:SDE_linear_eps}` at real `(ε, δ)`.

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`):
  Proof of Theorem `\label{th:convergence}` Part (ii), lines 1898–1909.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-! ### Stopped Open-Ball Matrix Logarithm and Logarithmic SDE up to `τ` -/

section StoppedLogarithmicSDE

private lemma nnvolume_restrict_Iic_eq_Ioc' (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma comap_volume_restrict_Ioc_eq_nnvolume' (S : ℝ≥0) :
    (volume.restrict (Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ) = nnvolume.restrict (Ioc 0 S) := by
  rw [NNReal.comap_volume_restrict_Ioc, nnvolume_def]

private lemma isFiniteMeasure_nnvolume_restrict_Iic' (T : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Iic T)) :=
  ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Iic]; exact ENNReal.coe_lt_top⟩

private def entryCLM' {d : ℕ} (a b : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma isOpen_unit_ball_one' {d : ℕ} :
    IsOpen {M : Matrix (Fin d) (Fin d) ℝ | ‖M - 1‖ < 1} :=
  isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const

private lemma measurable_indicator_of_continuousOn' {X E : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [Zero E] {V : Set X} (hV : IsOpen V) {f : X → E} (hf : ContinuousOn f V) :
    Measurable (V.indicator f) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  rw [show V.indicator f ⁻¹' U = (V ∩ f ⁻¹' U) ∪ (if (0 : E) ∈ U then Vᶜ else ∅) by
    ext x; by_cases hx : x ∈ V <;> by_cases h0 : (0 : E) ∈ U <;> simp [hx, h0]]
  refine (hf.isOpen_inter_preimage hV hU).measurableSet.union ?_
  split_ifs
  · exact hV.measurableSet.compl
  · exact MeasurableSet.empty

private lemma isStronglyPredictable_ite_le_const' (T : ℝ≥0) {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ T then H s ω else 0) := by
  have hIic : MeasurableSet[ℱ.predictable] ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
    rw [show (Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
        ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Ioc 0 T ×ˢ (Set.univ : Set Ω)) by
      ext ⟨s, ω⟩; simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_Ioc]
      exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
        fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩]
    exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
      (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)
  change StronglyMeasurable[ℱ.predictable] _
  rw [show Function.uncurry (fun s ω ↦ if s ≤ T then H s ω else 0) =
      ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry H) by
    ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, hs]]
  exact hH.indicator hIic

/-- Borel-measurable principal matrix logarithm truncated to `0` outside `{M | ‖M - 1‖ < 1}`. -/
def logBallMatrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  if ‖M - 1‖ < 1 then NormedSpace.log M else 0

/-- Definitional expansion of `logBallMatrix`. -/
theorem logBallMatrix_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    logBallMatrix M = if ‖M - 1‖ < 1 then NormedSpace.log M else 0 := by
  unfold logBallMatrix; rfl

@[simp, grind =]
theorem logBallMatrix_of_norm_sub_one_lt_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ‖M - 1‖ < 1) : logBallMatrix M = NormedSpace.log M := by
  rw [logBallMatrix_def, ite_eq_left_iff.mpr fun h ↦ (h hM).elim]

private lemma measurable_logBallMatrix {d : ℕ} :
    Measurable (logBallMatrix : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  rw [show (logBallMatrix : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) =
      ({M : Matrix (Fin d) (Fin d) ℝ | ‖M - 1‖ < 1}).indicator NormedSpace.log by
    ext M a b; by_cases hM : ‖M - 1‖ < 1
    · rw [logBallMatrix_def, ite_eq_left_of_eq_true _ _ (eq_true hM), Set.indicator_of_mem hM]
    · rw [logBallMatrix_def, ite_eq_right_of_eq_false _ _ (eq_false hM),
        Set.indicator_of_notMem hM, Matrix.zero_apply]]
  exact measurable_indicator_of_continuousOn' isOpen_unit_ball_one'
    contDiffOn_log_matrix_real.continuousOn

private lemma measurableSet_le_withTop (r : WithTop ℝ≥0) :
    MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ r} := by
  cases r with
  | top =>
    rw [show {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ⊤} = Set.univ from
      Set.ext fun s ↦ ⟨fun _ ↦ Set.mem_univ s, fun _ ↦ Set.mem_ofPred_eq ▸ le_top⟩]
    exact MeasurableSet.univ
  | coe u =>
    exact (show {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} = Iic u from
      Set.ext fun _ ↦ WithTop.coe_le_coe) ▸ measurableSet_Iic

private lemma untopA_le_and_min {r : WithTop ℝ≥0} {T : ℝ≥0} (hr : r ≤ T) (s : ℝ≥0) :
    r.untopA ≤ T ∧ (min (s : WithTop ℝ≥0) r).untopA = min s r.untopA := by
  rcases WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hr) with ⟨u, hu⟩
  subst hu; exact ⟨WithTop.coe_le_coe.mp hr, by rw [← WithTop.coe_min]; rfl⟩

private lemma ite_and3_eq {α : Type*} [Zero α] (p q r : Prop) [Decidable p] [Decidable q]
    [Decidable r] (x : α) :
    (if p ∧ q ∧ r then x else 0) = if q then (if p ∧ r then x else 0) else 0 := by
  by_cases hq : q <;> by_cases hp : p <;> by_cases hr : r <;> simp [hq, hp, hr]

private lemma stoppedProcess_matTimeIntegral {d : ℕ}
    (M : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess (fun u _ ↦ matTimeIntegral M u) τ t ω =
      matTimeIntegral (fun s ↦ if (s : WithTop ℝ≥0) ≤ τ ω then M s else 0) t := by
  ext a b; simp only [stoppedProcess_eq_stoppedValue_apply, stoppedValue, matTimeIntegral_apply]
  rw [show (fun s : ℝ≥0 ↦ (if (s : WithTop ℝ≥0) ≤ τ ω then M s else 0) a b) =
      {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}.indicator (fun s ↦ M s a b) by
    ext s; by_cases hs : (s : WithTop ℝ≥0) ≤ τ ω
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hs), Set.indicator_of_mem hs]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hs), Set.indicator_of_notMem hs,
        Matrix.zero_apply],
    setIntegral_indicator (measurableSet_le_withTop (τ ω))]
  congr 2; cases hτ : τ ω with
  | top =>
    exact Set.ext fun s ↦ ⟨fun h ↦ ⟨h, show (s : WithTop ℝ≥0) ≤ ⊤ from le_top⟩, fun h ↦ h.1⟩
  | coe u =>
    rw [show (min (t : WithTop ℝ≥0) (u : WithTop ℝ≥0)).untopA = min t u by
      rw [← WithTop.coe_min]; rfl]
    exact Set.ext fun s ↦ by
      simp only [Set.mem_Iic, Set.mem_inter_iff, Set.mem_ofPred_eq, le_min_iff]
      exact and_congr_right fun _ ↦ WithTop.coe_le_coe.symm

private lemma ae_bound_progToPredMatrix_of_isBounded [SFinite P] {T : ℝ≥0} {d : ℕ}
    {M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hM : IsBoundedProgMatrixProcess ℱ P T M) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂nnvolume.restrict (Icc 0 T),
      Matrix.matrixFrobNorm (progToPredMatrix ℱ M s ω) ≤ procFrobSupNorm P T M := by
  rw [isBoundedProgMatrixProcess_def] at hM
  have hfin : eLpNormEssSup (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (M p.1 p.2))
      ((nnvolume.restrict (Icc 0 T)).prod P) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hM.2.aestronglyMeasurable]; exact hM.2.eLpNorm_lt_top.ne
  have hprod : ∀ᵐ p : ℝ≥0 × Ω ∂((nnvolume.restrict (Icc 0 T)).prod P),
      Matrix.matrixFrobNorm (progToPredMatrix ℱ M p.1 p.2) ≤ procFrobSupNorm P T M := by
    filter_upwards [progToPredMatrix_ae_eq_prod P T hM.1,
      ae_le_eLpNormEssSup (f := fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (M p.1 p.2))
        (μ := (nnvolume.restrict (Icc 0 T)).prod P)] with ⟨s, ω⟩ heq hle
    dsimp only [Function.uncurry] at heq ⊢
    rw [heq, procFrobSupNorm_def, eLpNorm_exponent_top hM.2.aestronglyMeasurable]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (by
      simpa [ENNReal.ofReal_eq_coe_nnreal (Matrix.matrixFrobNorm_nonneg _),
        Real.eNorm_eq_ofReal (Matrix.matrixFrobNorm_nonneg _)] using hle)
  have hms : MeasurableSet {p : ℝ≥0 × Ω |
      Matrix.matrixFrobNorm (progToPredMatrix ℱ M p.1 p.2) ≤ procFrobSupNorm P T M} :=
    measurableSet_le (Matrix.continuous_matrixFrobNorm.measurable.comp
      ((isStronglyPredictable_progToPredMatrix hM.1).mono ℱ.predictable_le_prod).measurable)
      measurable_const
  exact (Measure.ae_ae_comm hms).mp ((Measure.ae_prod_iff_ae_ae hms).mp hprod)

private lemma locallyBrownianIntegrable_realParamDiff [SFinite P] {T : ℝ≥0} {d : ℕ}
    {A : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hA : IsBoundedProgMatrixProcess ℱ P T A) (ε : ℝ)
    {X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hX_ad : ∀ t ≤ T, Measurable[ℱ t] (X t))
    (hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc 0 T)) (a b : Fin d) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦
      (if s ≤ T then
        ε • progToPredMatrix ℱ A s ω * predictableLeftSample (fun u ω' ↦ X (min u T) ω') s ω
      else 0) a b) := by
  have hA' := hA; rw [isBoundedProgMatrixProcess_def] at hA'
  let E := Matrix (Fin d) (Fin d) ℝ; let Xcap : ℝ≥0 → Ω → E := fun u ω ↦ X (min u T) ω
  have hXleft_pred : IsStronglyPredictable ℱ (predictableLeftSample Xcap) :=
    isStronglyPredictable_predictableLeftSample fun t ↦
      ((hX_ad (min t T) (min_le_right t T)).mono
        (ℱ.mono (min_le_left t T)) le_rfl).stronglyMeasurable
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦
      (if s ≤ T then
        ε • progToPredMatrix ℱ A s ω * predictableLeftSample Xcap s ω else 0) a b) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hbase : IsStronglyPredictable ℱ (fun s ω ↦
        (ε • progToPredMatrix ℱ A s ω * predictableLeftSample Xcap s ω) a b) :=
      (((entryCLM' a b).continuous.comp
        (((continuous_const (y := ε)).smul continuous_fst).mul continuous_snd)).measurable.comp
        ((isStronglyPredictable_progToPredMatrix hA'.1).measurable.prodMk
          hXleft_pred.measurable)).stronglyMeasurable
    rw [show (fun s ω ↦ (if s ≤ T then ε • progToPredMatrix ℱ A s ω *
          predictableLeftSample Xcap s ω else 0) a b) =
        fun s ω ↦ if s ≤ T then
          (ε • progToPredMatrix ℱ A s ω * predictableLeftSample Xcap s ω) a b else 0 by
      ext s ω; by_cases hs : s ≤ T <;> simp [hs]]
    exact isStronglyPredictable_ite_le_const' T hbase
  refine ⟨hpred, ?_⟩
  filter_upwards [hX_cont, ae_bound_progToPredMatrix_of_isBounded hA] with ω hcX hA_bd S
  have hc_cap : Continuous (fun u : ℝ≥0 ↦ Xcap u ω) :=
    hcX.comp_continuous (continuous_id.min continuous_const) fun u ↦ ⟨zero_le, min_le_right u T⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc_cap.continuousOn (s := Icc 0 T))
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le⟩)
  have : IsFiniteMeasure ((volume.restrict (Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) := by
    rw [comap_volume_restrict_Ioc_eq_nnvolume' S, ← nnvolume_restrict_Iic_eq_Ioc']
    exact isFiniteMeasure_nnvolume_restrict_Iic' S
  refine (memLp_top_of_bound (((hpred.mono ℱ.predictable_le_prod).measurable.comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (|ε| * procFrobSupNorm P T A * M) ?_).mono_exponent le_top
  rw [comap_volume_restrict_Ioc_eq_nnvolume' S]; rw [ae_restrict_iff' measurableSet_Icc] at hA_bd
  filter_upwards [hA_bd.filter_mono (ae_mono Measure.restrict_le_self)] with s hAs
  by_cases hs : s ≤ T
  · simp only [Function.comp_apply, Function.uncurry, id_eq, hs, ↓reduceIte,
      predictableLeftSample_eq_of_continuous hc_cap s]
    calc ‖(ε • progToPredMatrix ℱ A s ω * Xcap s ω) a b‖
        ≤ ‖ε • progToPredMatrix ℱ A s ω * Xcap s ω‖ := Matrix.norm_apply_le_l2_opNorm _ a b
      _ ≤ ‖ε • progToPredMatrix ℱ A s ω‖ * ‖Xcap s ω‖ := norm_mul_le _ _
      _ = |ε| * ‖progToPredMatrix ℱ A s ω‖ * ‖Xcap s ω‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |ε| * procFrobSupNorm P T A * M := mul_le_mul (mul_le_mul_of_nonneg_left
            ((Matrix.l2_opNorm_le_matrixFrobNorm _).trans (hAs ⟨zero_le, hs⟩)) (abs_nonneg ε))
          (hM s ⟨zero_le, hs⟩) (norm_nonneg _)
          (mul_nonneg (abs_nonneg ε) (procFrobSupNorm_nonneg P T A))
  · simp only [Function.comp_apply, Function.uncurry, id_eq, hs, ↓reduceIte, Matrix.zero_apply,
      norm_zero]
    exact mul_nonneg (mul_nonneg (abs_nonneg ε) (procFrobSupNorm_nonneg P T A)) hM_nn

private lemma integrableOn_paramDrift_general {𝕜 : Type*} [RCLike 𝕜] [SFinite P] {T : ℝ≥0} {d : ℕ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hB : IsBoundedProgMatrixProcess ℱ P T B) (δ : ℝ)
    {X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) 𝕜}
    (hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc 0 T)) :
    ∀ᵐ ω ∂P, IntegrableOn
      (fun s ↦ (δ : 𝕜) • (B s ω).map (algebraMap ℝ 𝕜) * X s ω) (Iic T) nnvolume := by
  let : NormedSpace ℝ (Matrix (Fin d) (Fin d) 𝕜) := Matrix.l2OpNormedAlgebraReal.toNormedSpace
  have hB' := hB; rw [isBoundedProgMatrixProcess_def] at hB'
  have hB_meas : Measurable (Function.uncurry (progToPredMatrix ℱ B)) :=
    ((isStronglyPredictable_progToPredMatrix hB'.1).mono ℱ.predictable_le_prod).measurable
  have hmap : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.map (algebraMap ℝ 𝕜)) :=
    continuous_matrix fun i k ↦
      (RCLike.continuous_ofReal (K := 𝕜)).comp (continuous_id.matrix_elem i k)
  filter_upwards [hX_cont, ae_bound_progToPredMatrix_of_isBounded hB] with ω hcX hB_bd
  have hB_eq := (progToPredMatrix_ae_eq_time hB'.1 ω).filter_mono
    (ae_mono (Measure.restrict_le_self (s := Iic T)))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcX
  have : IsFiniteMeasure (nnvolume.restrict (Iic T)) := isFiniteMeasure_nnvolume_restrict_Iic' T
  have hB_sm : AEStronglyMeasurable (fun s ↦ (B s ω).map (algebraMap ℝ 𝕜))
      (nnvolume.restrict (Iic T)) :=
    (hmap.comp_aestronglyMeasurable
      (hB_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).congr
      (hB_eq.mono fun s hs ↦ congrArg (fun Y ↦ Y.map (algebraMap ℝ 𝕜)) hs)
  refine (integrable_const (|δ| * procFrobSupNorm P T B * M)).mono' ((hB_sm.const_smul (δ : 𝕜)).mul
    ((hcX.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic)) ?_
  rw [show (Icc 0 T : Set ℝ≥0) = Iic T from Set.Icc_bot] at hB_bd
  filter_upwards [hB_eq, hB_bd, ae_restrict_mem measurableSet_Iic] with s hs_eq hs_bd hsT
  rw [← hs_eq]
  have hfrob : Matrix.matrixFrobNorm ((progToPredMatrix ℱ B s ω).map (algebraMap ℝ 𝕜)) =
      Matrix.matrixFrobNorm (progToPredMatrix ℱ B s ω) := by
    rw [Matrix.matrixFrobNorm_def, Matrix.matrixFrobNorm_def]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp
  calc ‖(δ : 𝕜) • (progToPredMatrix ℱ B s ω).map (algebraMap ℝ 𝕜) * X s ω‖
      ≤ ‖(δ : 𝕜) • (progToPredMatrix ℱ B s ω).map (algebraMap ℝ 𝕜)‖ * ‖X s ω‖ := norm_mul_le _ _
    _ = |δ| * ‖(progToPredMatrix ℱ B s ω).map (algebraMap ℝ 𝕜)‖ * ‖X s ω‖ := by
        rw [norm_smul, RCLike.norm_ofReal]
    _ ≤ |δ| * procFrobSupNorm P T B * M := mul_le_mul (mul_le_mul_of_nonneg_left
          ((Matrix.l2_opNorm_le_matrixFrobNorm _).trans (hfrob ▸ hs_bd)) (abs_nonneg δ))
        (hM s ⟨zero_le, hsT⟩) (norm_nonneg _)
        (mul_nonneg (abs_nonneg δ) (procFrobSupNorm_nonneg P T B))

private lemma stopped_norm_sub_one_le_of_lt_tau {d : ℕ} {T : ℝ≥0}
    {X : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ} {τ : WithTop ℝ≥0} (hcX : ContinuousOn X (Icc 0 T))
    (hX0 : X 0 = 1) (hτ_le : τ ≤ T)
    (hball : ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ → ‖X s - 1‖ < 1 - Real.exp (-Real.pi)) (s : ℝ≥0) :
    ‖X ((min (s : WithTop ℝ≥0) τ).untopA) - 1‖ ≤ 1 - Real.exp (-Real.pi) := by
  rcases WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hτ_le) with ⟨r, hr⟩
  subst hr; have hrT : r ≤ T := WithTop.coe_le_coe.mp hτ_le
  rw [show (min (s : WithTop ℝ≥0) (r : WithTop ℝ≥0)).untopA = min s r by
    rw [← WithTop.coe_min]; rfl]
  set u : ℝ≥0 := min s r; have huT : u ≤ T := (min_le_right s r).trans hrT
  rcases eq_or_lt_of_le (min_le_right s r : u ≤ r) with h_eq | h_lt
  · rcases eq_or_lt_of_le (zero_le : 0 ≤ u) with hu0 | hu_pos
    · rw [← hu0, hX0, sub_self, norm_zero]
      linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)]
    · let seq : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0) / ((n : ℝ≥0) + 1)) * u
      have hseq_lt (n : ℕ) : seq n < u := by
        simpa only [one_mul] using
          mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (lt_add_one (n : ℝ≥0))) hu_pos
      have hseq_tend : Tendsto seq atTop (𝓝 u) := by
        have hrat : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
          rw [show (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) by
            ext n; have hne : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp; ring]
          simpa only [sub_zero] using
            tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hrat_nn : Tendsto (fun n : ℕ ↦ (n : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 (1 : ℝ≥0)) :=
          NNReal.tendsto_coe.mp (by
            simpa only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
              hrat)
        simpa only [one_mul] using hrat_nn.mul tendsto_const_nhds
      exact le_of_tendsto ((((hcX u ⟨zero_le, huT⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
          (.of_forall fun n ↦ ⟨zero_le, (hseq_lt n).le.trans huT⟩))).sub
        tendsto_const_nhds).norm) (.of_forall fun n ↦
        (hball (seq n) (WithTop.coe_lt_coe.mpr ((hseq_lt n).trans_eq h_eq))).le)
  · exact (hball u (WithTop.coe_lt_coe.mpr h_lt)).le

private lemma opNorm_re_matrix_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖M.map Complex.re‖ ≤ ‖M‖ := by
  let Mre : Matrix (Fin d) (Fin d) ℝ := M.map Complex.re
  rw [← l2_opNorm_toEuclideanCLM (A := Mre)]
  refine (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Mre).opNorm_le_bound (norm_nonneg M) fun x ↦ ?_
  let z : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun i ↦ (x.ofLp i : ℂ))
  have hz_eq : ‖z‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [z])
  have hle : ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Mre x‖ ≤
      ‖toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M z‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hre : (Mre *ᵥ x.ofLp) i = ((M *ᵥ z.ofLp) i).re := by simp [Mre, z, mulVec, dotProduct]
      rw [ofLp_toEuclideanCLM, ofLp_toEuclideanCLM, hre, Real.norm_eq_abs, sq_abs]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
  have hop := (toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M).le_opNorm z
  rw [l2_opNorm_toEuclideanCLM, hz_eq] at hop; exact hle.trans hop

private lemma stopped_cap_eq {d : ℕ} {T : ℝ≥0} {X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} (hcX : ContinuousOn (fun t ↦ X t ω) (Icc 0 T))
    (hτ_le : τ ω ≤ T) :
    (∀ s : ℝ≥0, stoppedProcess (predictableLeftSample (fun u ω' ↦ X (min u T) ω')) τ s ω =
      X (min s (τ ω).untopA) ω) ∧
    (∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω →
      stoppedProcess (predictableLeftSample (fun u ω' ↦ X (min u T) ω')) τ s ω = X s ω) := by
  have hc_cap : Continuous (fun u : ℝ≥0 ↦ X (min u T) ω) :=
    hcX.comp_continuous (continuous_id.min continuous_const) fun u ↦ ⟨zero_le, min_le_right u T⟩
  refine ⟨fun s ↦ ?_, fun s hs ↦ ?_⟩
  · rw [stoppedProcess_eq_stoppedValue_apply, stoppedValue, (untopA_le_and_min hτ_le s).2,
      predictableLeftSample_eq_of_continuous hc_cap,
      min_eq_left ((min_le_right _ _).trans (untopA_le_and_min hτ_le s).1)]
  · rw [stoppedProcess_eq_of_le hs, predictableLeftSample_eq_of_continuous hc_cap s,
      min_eq_left (WithTop.coe_le_coe.mp (hs.trans hτ_le))]

private lemma ae_ne_withTop_of_le_coe {r : WithTop ℝ≥0} {T : ℝ≥0} (hr : r ≤ T) :
    ∀ᵐ (s : ℝ≥0) ∂nnvolume, (s : WithTop ℝ≥0) ≠ r := by
  rcases WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hr) with ⟨u, hu⟩
  rw [ae_iff]
  exact measure_mono_null (fun (s : ℝ≥0) (hs : ¬ (s : WithTop ℝ≥0) ≠ r) ↦
    show s ∈ ({u} : Set ℝ≥0) from WithTop.coe_eq_coe.mp ((not_not.mp hs).trans hu.symm))
    (measure_singleton u)

private lemma stopped_realLinearSDE_setup {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} (ε δ : ℝ) {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (hX_ad : ∀ t ≤ T, Measurable[ℱ t] (X t))
    (hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc 0 T))
    (hX_sde : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = 1 + matTimeIntegral (fun s ↦ δ • B s ω * X s ω) t +
        matLocalItoIntegral hW (fun j s ω' ↦
          if s ≤ T then ε • progToPredMatrix ℱ (A j) s ω' *
            predictableLeftSample (fun u ω'' ↦ X (min u T) ω'') s ω' else 0) t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_le : ∀ ω, τ ω ≤ T)
    (hball : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω →
      ‖X s ω - 1‖ < 1 - Real.exp (-Real.pi)) :
    let X_stop := stoppedProcess (predictableLeftSample (fun u ω ↦ X (min u T) ω)) τ
    let σ_Xτ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun j (s : ℝ≥0) ω ↦
      if (s : WithTop ℝ≥0) ≤ τ ω then
        (if s ≤ T then ε • progToPredMatrix ℱ (A j) s ω *
          predictableLeftSample (fun u ω' ↦ X (min u T) ω') s ω else 0) else 0
    let b_Xτ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun (s : ℝ≥0) ω ↦
      if (s : WithTop ℝ≥0) ≤ τ ω then δ • B s ω * X_stop s ω else 0
    Adapted ℱ X_stop ∧
    (∀ j a b, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ_Xτ j s ω a b)) ∧
    (∀ᵐ ω ∂P, X 0 ω = 1) ∧ (∀ᵐ ω ∂P, Continuous (fun s ↦ X_stop s ω)) ∧
    (∀ᵐ ω ∂P, ∀ s : ℝ≥0, ‖X_stop s ω - 1‖ < 1) ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b_Xτ s ω) (Iic T) nnvolume) ∧
    (∀ᵐ ω ∂P, ∀ t ≤ T,
      X_stop t ω = X_stop 0 ω + matTimeIntegral (fun s ↦ b_Xτ s ω) t +
        matLocalItoIntegral hW σ_Xτ t ω) := by
  have := hW.isProbabilityMeasure
  let X_stop := stoppedProcess (predictableLeftSample (fun u ω ↦ X (min u T) ω)) τ
  let σ_X : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun j s ω ↦
    if s ≤ T then ε • progToPredMatrix ℱ (A j) s ω *
      predictableLeftSample (fun u ω' ↦ X (min u T) ω') s ω else 0
  let σ_Xτ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun j (s : ℝ≥0) ω ↦
    if (s : WithTop ℝ≥0) ≤ τ ω then σ_X j s ω else 0
  let b_Xτ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun (s : ℝ≥0) ω ↦
    if (s : WithTop ℝ≥0) ≤ τ ω then δ • B s ω * X_stop s ω else 0
  have hXtilde_pred : IsStronglyPredictable ℱ (predictableLeftSample fun u ω ↦ X (min u T) ω) :=
    isStronglyPredictable_predictableLeftSample fun t ↦
      ((hX_ad (min t T) (min_le_right t T)).mono
        (ℱ.mono (min_le_left t T)) le_rfl).stronglyMeasurable
  have hσX_loc (j : Fin q) (a b : Fin d) :=
    locallyBrownianIntegrable_realParamDiff (hA j) ε hX_ad hX_cont a b
  have hX0_ae : ∀ᵐ ω ∂P, X 0 ω = 1 := by
    filter_upwards [hX_sde, ae_all_iff.mpr fun a : Fin d ↦ ae_all_iff.mpr fun b : Fin d ↦
      hW.multiLocalItoIntegral_zero_time_ae_eq hc (fun j ↦ hσX_loc j a b)] with ω hsde hM0
    have h0 := hsde 0 zero_le; rw [matTimeIntegral_zero_time, add_zero] at h0
    rw [h0, show matLocalItoIntegral hW σ_X 0 ω = 0 from
      Matrix.ext fun a b ↦ by rw [matLocalItoIntegral_apply, hM0 a b]; rfl, add_zero]
  refine ⟨fun t ↦
      (hXtilde_pred.isStronglyProgressive.stronglyAdapted_stoppedProcess hτ t).measurable,
    fun j a b ↦ ?_, hX0_ae, ?_, ?_, ?_, ?_⟩
  · rw [show (fun s ω ↦ σ_Xτ j s ω a b) =
        fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then σ_X j s ω a b else 0 by
      ext s ω; by_cases hs : (s : WithTop ℝ≥0) ≤ τ ω <;>
        simp only [σ_Xτ, hs, ↓reduceIte, Matrix.zero_apply]]
    exact (hσX_loc j a b).ite_le hτ
  · filter_upwards [hX_cont] with ω hcX
    rw [show (fun s : ℝ≥0 ↦ X_stop s ω) = fun s ↦ X (min s (τ ω).untopA) ω from
      funext (stopped_cap_eq hcX (hτ_le ω)).1]
    exact hcX.comp_continuous (continuous_id.min continuous_const) fun s ↦
      ⟨zero_le, (min_le_right _ _).trans (untopA_le_and_min (hτ_le ω) s).1⟩
  · filter_upwards [hX_cont, hX0_ae, hball] with ω hcX hX0 hballω s
    rw [(stopped_cap_eq hcX (hτ_le ω)).1 s, ← (untopA_le_and_min (hτ_le ω) s).2]
    linarith [stopped_norm_sub_one_le_of_lt_tau hcX hX0 (hτ_le ω) hballω s, Real.exp_pos (-Real.pi)]
  · filter_upwards [integrableOn_paramDrift_general (𝕜 := ℝ) hB δ hX_cont, hX_cont] with ω hbω hcX
    have hbω' : IntegrableOn (fun s ↦ δ • B s ω * X s ω) (Iic T) nnvolume :=
      hbω.congr (.of_forall fun s ↦ by ext a b; simp)
    rw [show (fun s : ℝ≥0 ↦ b_Xτ s ω) =
        {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}.indicator (fun s ↦ δ • B s ω * X s ω) by
      ext s; by_cases hs : (s : WithTop ℝ≥0) ≤ τ ω
      · dsimp only [b_Xτ, X_stop]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hs), Set.indicator_of_mem hs,
          (stopped_cap_eq hcX (hτ_le ω)).2 s hs]
      · dsimp only [b_Xτ]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hs), Set.indicator_of_notMem hs]]
    exact hbω'.indicator (measurableSet_le_withTop (τ ω))
  · filter_upwards [hX_cont, hX0_ae, hX_sde,
      ae_all_iff.mpr fun a : Fin d ↦ ae_all_iff.mpr fun b : Fin d ↦
        hW.stoppedProcess_multiLocalItoIntegral_indist hc (fun j ↦ hσX_loc j a b) hτ]
      with ω hcX hX0 hsde hMs t _
    set u : ℝ≥0 := min t (τ ω).untopA
    have huT : u ≤ T := (min_le_right _ _).trans (untopA_le_and_min (hτ_le ω) t).1
    have h0_eq : X_stop 0 ω = 1 := by
      dsimp only [X_stop]; rw [(stopped_cap_eq hcX (hτ_le ω)).2 0 zero_le, hX0]
    have htime_eq : matTimeIntegral (fun s ↦ δ • B s ω * X s ω) u =
        matTimeIntegral (fun s ↦ b_Xτ s ω) t := by
      have h1 := stoppedProcess_matTimeIntegral (fun s ↦ δ • B s ω * X s ω) τ t ω
      simp only [stoppedProcess_eq_stoppedValue_apply, stoppedValue,
        (untopA_le_and_min (hτ_le ω) t).2] at h1
      rw [h1]; refine matTimeIntegral_congr_ae (.of_forall fun s ↦ ?_)
      by_cases hs : (s : WithTop ℝ≥0) ≤ τ ω
      · simp only [b_Xτ, X_stop, hs, ↓reduceIte, (stopped_cap_eq hcX (hτ_le ω)).2 s hs]
      · simp only [b_Xτ, hs, ↓reduceIte]
    have hM_eq : matLocalItoIntegral hW σ_X u ω = matLocalItoIntegral hW σ_Xτ t ω := by
      ext a b; have hab := hMs a b t
      simp only [stoppedProcess_eq_stoppedValue_apply, stoppedValue,
        (untopA_le_and_min (hτ_le ω) t).2, matLocalItoIntegral_apply] at hab ⊢
      rw [hab]; congr 1; ext j s ω'
      by_cases hs : (s : WithTop ℝ≥0) ≤ τ ω' <;>
        simp only [σ_Xτ, hs, ↓reduceIte, Matrix.zero_apply]; rfl
    have h1' : stoppedProcess (predictableLeftSample (fun u ω ↦ X (min u T) ω)) τ t ω = X u ω :=
      (stopped_cap_eq hcX (hτ_le ω)).1 t
    dsimp only [σ_X] at hM_eq
    rw [h1', hsde u huT, ← h0_eq, htime_eq, hM_eq]

/-- **Stopped open-ball matrix logarithm and logarithmic Magnus SDE (`\label{eq:SDE_linear_bbb}`
up to `τ`) for real-parameter linear matrix SDEs**: for any solution `X` of the real
`(ε, δ)`-linear SDE on `[0, T]` and any `ℱ`-stopping time `τ ≤ T` with
`‖X_s - 1‖ < 1 - e^{-π}` on `[0, τ)`, `Y^τ = logBallMatrix (X^τ)` satisfies `‖log(X_t)‖ < π`
for `t < τ` and both `Y^τ` (on `[0, T]`) and `log(X_t)` (for `t < τ`) solve the logarithmic
Magnus SDE `\label{eq:SDE_linear_bbb}` with locally Brownian-integrable diffusion integrand. -/
theorem log_realLinearSDESolution_solves_magnusSDE_stopped {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} (ε δ : ℝ) {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (hX_ad : ∀ t ≤ T, Measurable[ℱ t] (X t))
    (hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc 0 T))
    (hX_sde : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = 1 + matTimeIntegral (fun s ↦ δ • B s ω * X s ω) t +
        matLocalItoIntegral hW (fun j s ω' ↦
          if s ≤ T then ε • progToPredMatrix ℱ (A j) s ω' *
            predictableLeftSample (fun u ω'' ↦ X (min u T) ω'') s ω' else 0) t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_le : ∀ ω, τ ω ≤ T)
    (hball : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω →
      ‖X s ω - 1‖ < 1 - Real.exp (-Real.pi)) :
    let X_stop : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ :=
      stoppedProcess (predictableLeftSample (fun u ω ↦ X (min u T) ω)) τ
    let Y_stop : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun t ω ↦ logBallMatrix (X_stop t ω)
    let σ_mag : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun j s ω ↦
      if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω ∧ ‖predictableLeftSample Y_stop s ω‖ < Real.pi then
        magnusSigmaCoeff ℝ ε (progToPredMatrix ℱ (A j) s ω) (predictableLeftSample Y_stop s ω)
      else 0
    (∀ j a b, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ_mag j s ω a b)) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → ‖NormedSpace.log (X t ω)‖ < Real.pi) ∧
    (∀ᵐ ω ∂P, ∀ t ≤ T,
      Y_stop t ω =
        matTimeIntegral (fun s ↦
          if (s : WithTop ℝ≥0) < τ ω then
            magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω) (Y_stop s ω)
          else 0) t +
        matLocalItoIntegral hW σ_mag t ω) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      NormedSpace.log (X t ω) =
        matTimeIntegral (fun s ↦
          magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω) (NormedSpace.log (X s ω))) t +
        matLocalItoIntegral hW σ_mag t ω) := by
  let X_stop := stoppedProcess (predictableLeftSample (fun u ω ↦ X (min u T) ω)) τ
  let Y_stop : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun t ω ↦ logBallMatrix (X_stop t ω)
  let σ_Xτ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun j (s : ℝ≥0) ω ↦
    if (s : WithTop ℝ≥0) ≤ τ ω then
      (if s ≤ T then ε • progToPredMatrix ℱ (A j) s ω *
        predictableLeftSample (fun u ω' ↦ X (min u T) ω') s ω else 0) else 0
  let b_Xτ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun (s : ℝ≥0) ω ↦
    if (s : WithTop ℝ≥0) ≤ τ ω then δ • B s ω * X_stop s ω else 0
  obtain ⟨hXstop_ad, hσXτ_loc, hX0_ae, hXstop_cont, hXstop_ball, hbXτ_int, hXstop_sde⟩ :=
    stopped_realLinearSDE_setup hW hc ε δ hA hB hX_ad hX_cont hX_sde hτ hτ_le hball
  obtain ⟨hσlog_loc, hμlog_int, hlog_ito⟩ := ito_formula_log_matrix_ball hW hc
    hXstop_ad hXstop_cont (hXstop_ball.mono fun _ h s _ ↦ h s) hσXτ_loc hbXτ_int hXstop_sde
  let σ_log : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun j s ω ↦
    if s ≤ T ∧ ‖predictableLeftSample X_stop s ω - 1‖ < 1 then
      fderiv ℝ (NormedSpace.log : Matrix (Fin d) (Fin d) ℝ → _)
        (predictableLeftSample X_stop s ω) (σ_Xτ j s ω) else 0
  let μ_log : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun s ω ↦
    fderiv ℝ (NormedSpace.log : Matrix (Fin d) (Fin d) ℝ → _) (X_stop s ω) (b_Xτ s ω) +
      (2⁻¹ : ℝ) • ∑ j : Fin q,
        fderiv ℝ (fderiv ℝ (NormedSpace.log : Matrix (Fin d) (Fin d) ℝ → _))
          (X_stop s ω) (σ_Xτ j s ω) (σ_Xτ j s ω)
  have hYstop_ad : Adapted ℱ Y_stop := fun t ↦ measurable_logBallMatrix.comp (hXstop_ad t)
  have hYstop_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Y_stop s ω) := by
    filter_upwards [hXstop_cont, hXstop_ball] with ω hcX hballω
    rw [show (fun s ↦ Y_stop s ω) = fun s ↦ NormedSpace.log (X_stop s ω) from
      funext fun s ↦ logBallMatrix_of_norm_sub_one_lt_one (hballω s)]
    exact contDiffOn_log_matrix_real.continuousOn.comp_continuous hcX hballω
  have hYstop_sde : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y_stop t ω = Y_stop 0 ω + matTimeIntegral (fun s ↦ μ_log s ω) t +
        matLocalItoIntegral hW σ_log t ω := by
    filter_upwards [hlog_ito, hXstop_ball] with ω hito hballω t ht
    dsimp only [Y_stop]
    rw [logBallMatrix_of_norm_sub_one_lt_one (hballω t),
      logBallMatrix_of_norm_sub_one_lt_one (hballω 0), add_assoc]
    exact eq_add_of_sub_eq' (hito t ht)
  have huniq := matrix_semimartingale_unique_on_Iic hW hc
    (fun j a b ↦ locallyBrownianIntegrable_exp_diffusion hYstop_ad hYstop_cont (hσlog_loc j) a b)
    hσXτ_loc (ae_integrableOn_exp_ito_drift hYstop_cont hσlog_loc hμlog_int) hbXτ_int (by
      filter_upwards [ito_formula_exp_matrix hW hc hYstop_ad hYstop_cont hσlog_loc hμlog_int
        hYstop_sde, hXstop_sde, hXstop_ball] with ω h1 h2 hballω t ht
      have hexp_eq (u : ℝ≥0) : NormedSpace.exp (Y_stop u ω) = X_stop u ω := by
        dsimp only [Y_stop]; rw [logBallMatrix_of_norm_sub_one_lt_one (hballω u)]
        exact exp_log_of_opNorm_sub_one_lt_one (hballω u)
      have h2t := h2 t ht; change X_stop t ω = _ at h2t
      rw [← h1 t ht, hexp_eq t, hexp_eq 0, h2t]; abel)
  let σ_mag : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun j s ω ↦
    if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω ∧ ‖predictableLeftSample Y_stop s ω‖ < Real.pi then
      magnusSigmaCoeff ℝ ε (progToPredMatrix ℱ (A j) s ω) (predictableLeftSample Y_stop s ω)
    else 0
  have hσmag_pred (j : Fin q) (a b : Fin d) :
      IsStronglyPredictable ℱ (fun s ω ↦ σ_mag j s ω a b) := by
    have hAj := hA j; rw [isBoundedProgMatrixProcess_def] at hAj
    have hbase := isStronglyPredictable_magnusSigmaCoeff_cutoff ε T
      (isStronglyPredictable_progToPredMatrix hAj.1)
      (isStronglyPredictable_predictableLeftSample fun s ↦ (hYstop_ad s).stronglyMeasurable) a b
    rw [show (fun s ω ↦ σ_mag j s ω a b) = fun (s : ℝ≥0) ω ↦
        if (s : WithTop ℝ≥0) ≤ τ ω then
          (if s ≤ T ∧ ‖predictableLeftSample Y_stop s ω‖ < Real.pi then
            magnusSigmaCoeff ℝ ε (progToPredMatrix ℱ (A j) s ω) (predictableLeftSample Y_stop s ω)
          else 0) a b else 0 by
      ext s ω; dsimp only [σ_mag]; rw [ite_and3_eq]
      by_cases h : (s : WithTop ℝ≥0) ≤ τ ω
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte, Matrix.zero_apply]]
    exact hbase.ite_le hτ
  have hcoeff_ae : ∀ᵐ ω ∂P,
      (∀ j : Fin q, ∀ᵐ s ∂nnvolume, σ_log j s ω = σ_mag j s ω) ∧
      (∀ᵐ s ∂nnvolume.restrict (Iic T),
        μ_log s ω = if (s : WithTop ℝ≥0) < τ ω then
          magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω) (Y_stop s ω) else 0) := by
    filter_upwards [huniq, hX_cont, hXstop_ball, hYstop_cont, hball]
      with ω ⟨hσ_eq, hμ_eq⟩ hcX hball_st hcYst hballω
    have hc_cap : Continuous (fun u : ℝ≥0 ↦ X (min u T) ω) :=
      hcX.comp_continuous (continuous_id.min continuous_const) fun u ↦ ⟨zero_le, min_le_right u T⟩
    have hA_ae := ae_all_iff.mpr fun j ↦ progToPredMatrix_ae_eq_time
      (by have h := hA j; rw [isBoundedProgMatrixProcess_def] at h; exact h.1) ω
    have hmain : ∀ᵐ s ∂nnvolume.restrict (Iic T),
        (∀ j : Fin q, σ_log j s ω = σ_mag j s ω) ∧
        μ_log s ω = if (s : WithTop ℝ≥0) < τ ω then
          magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω) (Y_stop s ω) else 0 := by
      filter_upwards [ae_all_iff.mpr hσ_eq, hμ_eq, ae_restrict_mem measurableSet_Iic,
        (ae_ne_withTop_of_le_coe (hτ_le ω)).filter_mono (ae_mono Measure.restrict_le_self),
        hA_ae.filter_mono (ae_mono Measure.restrict_le_self)] with s hσs hμs hsT hne hAs
      rw [Set.mem_Iic] at hsT
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (s : WithTop ℝ≥0) ≤ τ ω := hlt.le
        have hY_lt_pi : ‖Y_stop s ω‖ < Real.pi := by
          dsimp only [Y_stop, X_stop]
          rw [logBallMatrix_of_norm_sub_one_lt_one (hball_st s),
            (stopped_cap_eq hcX (hτ_le ω)).2 s hle]
          exact opNorm_log_lt_pi_of_sub_one_lt (hballω s hlt)
        have hexp_s : NormedSpace.exp (Y_stop s ω) = X_stop s ω := by
          dsimp only [Y_stop]; rw [logBallMatrix_of_norm_sub_one_lt_one (hball_st s)]
          exact exp_log_of_opNorm_sub_one_lt_one (hball_st s)
        have hrepA (j : Fin q) :
            dExpOp ℝ (Y_stop s ω) (σ_log j s ω) = ε • progToPredMatrix ℱ (A j) s ω := by
          have hj := hσs j; rw [predictableLeftSample_eq_of_continuous hcYst s] at hj
          have hσ_eq_s :
              (if (s : WithTop ℝ≥0) ≤ τ ω then
                (if s ≤ T then ε • progToPredMatrix ℱ (A j) s ω *
                  predictableLeftSample (fun u ω' ↦ X (min u T) ω') s ω else 0) else 0) =
                ε • progToPredMatrix ℱ (A j) s ω * NormedSpace.exp (Y_stop s ω) := by
            rw [ite_eq_left_of_eq_true _ _ (eq_true hle), ite_eq_left_of_eq_true _ _ (eq_true hsT),
              predictableLeftSample_eq_of_continuous hc_cap s, min_eq_left hsT, hexp_s]
            exact congrArg (ε • progToPredMatrix ℱ (A j) s ω * ·)
              ((stopped_cap_eq hcX (hτ_le ω)).2 s hle).symm
          have hj' : dExpOp ℝ (Y_stop s ω) (σ_log j s ω) * NormedSpace.exp (Y_stop s ω) =
              (if (s : WithTop ℝ≥0) ≤ τ ω then
                (if s ≤ T then ε • progToPredMatrix ℱ (A j) s ω *
                  predictableLeftSample (fun u ω' ↦ X (min u T) ω') s ω else 0) else 0) := hj
          exact cancel_mul_exp_right (hj'.trans hσ_eq_s)
        have hrepB : dExpOp ℝ (Y_stop s ω) (μ_log s ω) +
            (2⁻¹ : ℝ) • ∑ j : Fin q, ddExpOp ℝ (Y_stop s ω) (σ_log j s ω) (σ_log j s ω) =
            δ • B s ω := by
          have hb_eq_s : (if (s : WithTop ℝ≥0) ≤ τ ω then δ • B s ω * X_stop s ω else 0) =
              δ • B s ω * NormedSpace.exp (Y_stop s ω) := by
            rw [ite_eq_left_of_eq_true _ _ (eq_true hle), hexp_s]
          have hμs' : (dExpOp ℝ (Y_stop s ω) (μ_log s ω) +
                (2⁻¹ : ℝ) • ∑ j : Fin q, ddExpOp ℝ (Y_stop s ω) (σ_log j s ω) (σ_log j s ω)) *
                NormedSpace.exp (Y_stop s ω) =
              (if (s : WithTop ℝ≥0) ≤ τ ω then δ • B s ω * X_stop s ω else 0) := hμs
          exact cancel_mul_exp_right (hμs'.trans hb_eq_s)
        obtain ⟨hσ_b, hμ_b⟩ := (dExpOp_ito_system_iff_magnusCoeff ε δ
          (fun j ↦ progToPredMatrix ℱ (A j) s ω) (B s ω) hY_lt_pi).mp ⟨hrepA, hrepB⟩
        refine ⟨fun j ↦ ?_, ?_⟩
        · dsimp only [σ_mag]
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hsT, hle,
              by rw [predictableLeftSample_eq_of_continuous hcYst s]; exact hY_lt_pi⟩),
            predictableLeftSample_eq_of_continuous hcYst s]
          exact hσ_b j
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), hμ_b]
          exact congrArg (fun M ↦ magnusMuCoeff ℝ ε δ M (B s ω) (Y_stop s ω)) (funext hAs)
      · have hnotle : ¬ (s : WithTop ℝ≥0) ≤ τ ω := not_le_of_gt hgt
        have hnotlt : ¬ (s : WithTop ℝ≥0) < τ ω := not_lt_of_gt hgt
        have hσ0 (j : Fin q) : σ_Xτ j s ω = 0 := by
          dsimp only [σ_Xτ]; rw [ite_eq_right_of_eq_false _ _ (eq_false hnotle)]
        have hb0 : b_Xτ s ω = 0 := by
          dsimp only [b_Xτ]; rw [ite_eq_right_of_eq_false _ _ (eq_false hnotle)]
        refine ⟨fun j ↦ ?_, ?_⟩
        · dsimp only [σ_log, σ_mag]
          rw [hσ0 j, map_zero, ite_self,
            ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hnotle h.2.1)]
        · dsimp only [μ_log]
          rw [hb0, map_zero, zero_add, ite_eq_right_of_eq_false _ _ (eq_false hnotlt)]
          simp only [hσ0, map_zero, Finset.sum_const_zero, smul_zero]
    refine ⟨fun j ↦ ?_, hmain.mono fun _ h ↦ h.2⟩
    have hIic := hmain.mono fun _ h ↦ h.1 j; rw [ae_restrict_iff' measurableSet_Iic] at hIic
    filter_upwards [hIic] with s hs
    by_cases hsT : s ≤ T
    · exact hs hsT
    · simp only [σ_log, σ_mag, hsT, false_and, ↓reduceIte]
  have hM_congr (a b : Fin d) :=
    hW.multiLocalItoIntegral_congr_ae_eq hc (fun j ↦ hσlog_loc j a b)
      (fun j ↦ hσmag_pred j a b) fun j S ↦ by
        filter_upwards [hcoeff_ae] with ω ⟨hσ_ae, _⟩
        exact (hσ_ae j).filter_mono (ae_mono Measure.restrict_le_self) |>.mono fun s hs ↦
          congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M a b) hs
  have hpart2 : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y_stop t ω =
        matTimeIntegral (fun s ↦
          if (s : WithTop ℝ≥0) < τ ω then
            magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω) (Y_stop s ω) else 0) t +
        matLocalItoIntegral hW σ_mag t ω := by
    filter_upwards [hYstop_sde, hX_cont, hX0_ae, hcoeff_ae,
      ae_all_iff.mpr fun a : Fin d ↦ ae_all_iff.mpr fun b : Fin d ↦ hM_congr a b]
      with ω hsde hcX hX0 ⟨_, hμ_ae⟩ hMω t ht
    have hY0 : Y_stop 0 ω = 0 := by
      have h10 : ‖(1 : Matrix (Fin d) (Fin d) ℝ) - 1‖ < 1 := by
        rw [sub_self, norm_zero]; exact zero_lt_one
      dsimp only [Y_stop, X_stop]
      rw [(stopped_cap_eq hcX (hτ_le ω)).2 0 zero_le, hX0,
        logBallMatrix_of_norm_sub_one_lt_one h10, NormedSpace.log_one]
    rw [hsde t ht, hY0, zero_add]; congr 1
    · exact matTimeIntegral_congr_ae
        (hμ_ae.filter_mono (ae_mono (Measure.restrict_mono (Iic_subset_Iic.mpr ht) le_rfl)))
    · ext a b; rw [matLocalItoIntegral_apply, matLocalItoIntegral_apply, hMω a b t]
  refine ⟨fun j a b ↦ (hσlog_loc j a b).congr (hσmag_pred j a b) (by
      filter_upwards [hcoeff_ae] with ω ⟨hσ_ae, _⟩ S
      rw [comap_volume_restrict_Ioc_eq_nnvolume' S]
      exact (hσ_ae j).filter_mono (ae_mono Measure.restrict_le_self) |>.mono fun s hs ↦
        congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M a b) hs),
    hball.mono fun ω h t ht ↦ opNorm_log_lt_pi_of_sub_one_lt (h t ht), hpart2, ?_⟩
  filter_upwards [hpart2, hX_cont, hXstop_ball] with ω h2 hcX hball_st t ht_lt
  have hY_eq (s : ℝ≥0) (hs_lt : (s : WithTop ℝ≥0) < τ ω) :
      Y_stop s ω = NormedSpace.log (X s ω) := by
    dsimp only [Y_stop, X_stop]
    rw [logBallMatrix_of_norm_sub_one_lt_one (hball_st s),
      (stopped_cap_eq hcX (hτ_le ω)).2 s hs_lt.le]
  rw [← hY_eq t ht_lt, h2 t (WithTop.coe_le_coe.mp (ht_lt.le.trans (hτ_le ω)))]; congr 1
  refine matTimeIntegral_congr_ae ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ ?_)
  have hs_lt : (s : WithTop ℝ≥0) < τ ω := lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs) ht_lt
  dsimp only; simp only [hs_lt, ↓reduceIte, hY_eq s hs_lt]

/-- **Stopped open-ball matrix logarithm and logarithmic Magnus SDE for complex-valued solutions
of `\label{eq:SDE_linear_eps}` at real parameters `(ε, δ)`**: takes the real part
`X_re t ω := (Xℂ t ω).map Complex.re` and derives the stopped and unstopped logarithmic Magnus
SDE `\label{eq:SDE_linear_bbb}` up to `τ`. -/
theorem log_complexLinearSDESolution_solves_magnusSDE_stopped {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} (ε δ : ℝ) {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Xℂ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j)) (hB : IsBoundedProgMatrixProcess ℱ P T B)
    (hX_ad : ∀ t ≤ T, Measurable[ℱ t] (Xℂ t))
    (hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Xℂ t ω) (Icc 0 T))
    (hX_sde : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Xℂ t ω = 1 +
        matTimeIntegral (fun s ↦ (δ : ℂ) • (B s ω).map Complex.ofRealHom * Xℂ s ω) t +
        matLocalItoIntegralComplex hW (fun j s ω' ↦
          if s ≤ T then (ε : ℂ) • (progToPredMatrix ℱ (A j) s ω').map Complex.ofRealHom *
            predictableLeftSample (fun u ω'' ↦ Xℂ (min u T) ω'') s ω' else 0) t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_le : ∀ ω, τ ω ≤ T)
    (hball : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω →
      ‖Xℂ s ω - 1‖ < 1 - Real.exp (-Real.pi)) :
    let X_re : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun t ω ↦ (Xℂ t ω).map Complex.re
    let X_stop : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ :=
      stoppedProcess (predictableLeftSample (fun u ω ↦ X_re (min u T) ω)) τ
    let Y_stop : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun t ω ↦ logBallMatrix (X_stop t ω)
    let σ_mag : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun j s ω ↦
      if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω ∧ ‖predictableLeftSample Y_stop s ω‖ < Real.pi then
        magnusSigmaCoeff ℝ ε (progToPredMatrix ℱ (A j) s ω) (predictableLeftSample Y_stop s ω)
      else 0
    (∀ j a b, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ_mag j s ω a b)) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → ‖NormedSpace.log (X_re t ω)‖ < Real.pi) ∧
    (∀ᵐ ω ∂P, ∀ t ≤ T,
      Y_stop t ω =
        matTimeIntegral (fun s ↦
          if (s : WithTop ℝ≥0) < τ ω then
            magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω) (Y_stop s ω)
          else 0) t +
        matLocalItoIntegral hW σ_mag t ω) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      NormedSpace.log (X_re t ω) =
        matTimeIntegral (fun s ↦
          magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω) (NormedSpace.log (X_re s ω))) t +
        matLocalItoIntegral hW σ_mag t ω) := by
  have := hW.isProbabilityMeasure
  let X_re : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun t ω ↦ (Xℂ t ω).map Complex.re
  have hre_cont : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M.map Complex.re) :=
    continuous_matrix fun a b ↦ Complex.continuous_re.comp (continuous_id.matrix_elem a b)
  have hXre_ad : ∀ t ≤ T, Measurable[ℱ t] (X_re t) := fun t ht ↦
    hre_cont.measurable.comp (hX_ad t ht)
  have hXre_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X_re t ω) (Icc 0 T) :=
    hX_cont.mono fun ω hcω ↦ hre_cont.comp_continuousOn hcω
  have hXre_ball : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω →
      ‖X_re s ω - 1‖ < 1 - Real.exp (-Real.pi) :=
    hball.mono fun ω hω s hs ↦ by
      rw [show X_re s ω - 1 = (Xℂ s ω - 1).map Complex.re by
        ext a b; by_cases hab : a = b <;> simp [X_re, hab]]
      exact (opNorm_re_matrix_le (Xℂ s ω - 1)).trans_lt (hω s hs)
  let Xℂ_cap : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ := fun u ω ↦ Xℂ (min u T) ω
  let Xre_cap : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun u ω ↦ X_re (min u T) ω
  have hXℂ_pred : IsStronglyPredictable ℱ (predictableLeftSample Xℂ_cap) :=
    isStronglyPredictable_predictableLeftSample fun t ↦
      ((hX_ad (min t T) (min_le_right t T)).mono
        (ℱ.mono (min_le_left t T)) le_rfl).stronglyMeasurable
  let σ_ℂ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ := fun j s ω ↦
    if s ≤ T then (ε : ℂ) • (progToPredMatrix ℱ (A j) s ω).map Complex.ofRealHom *
      predictableLeftSample Xℂ_cap s ω else 0
  have hre_pred (j : Fin q) (a b : Fin d) :
      IsStronglyPredictable ℱ (fun s ω ↦ (σ_ℂ j s ω a b).re) := by
    have hAj := hA j; rw [isBoundedProgMatrixProcess_def] at hAj
    let Eℝ := Matrix (Fin d) (Fin d) ℝ; let Eℂ := Matrix (Fin d) (Fin d) ℂ
    have hmul : Continuous (fun p : Eℝ × Eℂ ↦ (ε : ℂ) • p.1.map Complex.ofRealHom * p.2) :=
      ((continuous_const (y := (ε : ℂ))).smul ((continuous_matrix fun i k ↦
        Complex.continuous_ofReal.comp (continuous_id.matrix_elem i k)).comp continuous_fst)).mul
        continuous_snd
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hbase : IsStronglyPredictable ℱ (fun s ω ↦
        (((ε : ℂ) • (progToPredMatrix ℱ (A j) s ω).map Complex.ofRealHom *
          predictableLeftSample Xℂ_cap s ω) a b).re) :=
      ((Complex.continuous_re.comp ((continuous_id.matrix_elem a b).comp hmul)).measurable.comp
        ((isStronglyPredictable_progToPredMatrix hAj.1).measurable.prodMk
          hXℂ_pred.measurable)).stronglyMeasurable
    rw [show (fun s ω ↦ (σ_ℂ j s ω a b).re) = fun s ω ↦
        if s ≤ T then (((ε : ℂ) • (progToPredMatrix ℱ (A j) s ω).map Complex.ofRealHom *
          predictableLeftSample Xℂ_cap s ω) a b).re else 0 by
      ext s ω; by_cases hs : s ≤ T <;> simp [σ_ℂ, hs]]
    exact isStronglyPredictable_ite_le_const' T hbase
  have hM_re (a b : Fin d) :
      multiLocalItoIntegral hW (fun j s ω ↦
        (if s ≤ T then ε • progToPredMatrix ℱ (A j) s ω *
          predictableLeftSample Xre_cap s ω else 0) a b) ≡ᵐ[P]
      multiLocalItoIntegral hW (fun j s ω ↦ (σ_ℂ j s ω a b).re) := by
    refine hW.multiLocalItoIntegral_congr_ae_eq hc
      (fun j ↦ locallyBrownianIntegrable_realParamDiff (hA j) ε hXre_ad hXre_cont a b)
      (fun j ↦ hre_pred j a b) fun j S ↦ ?_
    filter_upwards [hX_cont] with ω hcℂ
    have hcℂ_cap : Continuous (fun u : ℝ≥0 ↦ Xℂ_cap u ω) :=
      hcℂ.comp_continuous (continuous_id.min continuous_const) fun u ↦ ⟨zero_le, min_le_right u T⟩
    refine .of_forall fun s ↦ ?_
    by_cases hs : s ≤ T
    · simp only [σ_ℂ, hs, ↓reduceIte]
      have h1 := predictableLeftSample_eq_of_continuous (hre_cont.comp hcℂ_cap) s
      have h2 := predictableLeftSample_eq_of_continuous hcℂ_cap s
      change predictableLeftSample Xre_cap s ω = Xre_cap s ω at h1
      rw [h1, h2]
      simp [Xre_cap, Xℂ_cap, Matrix.mul_apply, Matrix.smul_apply, X_re]
    · simp only [σ_ℂ, hs, ↓reduceIte, Matrix.zero_apply, Complex.zero_re]
  have hXre_sde : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X_re t ω = 1 + matTimeIntegral (fun s ↦ δ • B s ω * X_re s ω) t +
        matLocalItoIntegral hW (fun j s ω' ↦
          if s ≤ T then ε • progToPredMatrix ℱ (A j) s ω' *
            predictableLeftSample (fun u ω'' ↦ X_re (min u T) ω'') s ω' else 0) t ω := by
    filter_upwards [hX_sde, integrableOn_paramDrift_general (𝕜 := ℂ) hB δ hX_cont,
      ae_all_iff.mpr fun a : Fin d ↦ ae_all_iff.mpr fun b : Fin d ↦ hM_re a b]
      with ω hint hBint hM t ht
    ext a b
    have hre := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ (M a b).re) (hint t ht)
    simp only [Matrix.add_apply, Complex.add_re, matTimeIntegral_apply,
      matLocalItoIntegralComplex_apply, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero] at hre
    have htime_re :
        (∫ s in Iic t, ((δ : ℂ) • (B s ω).map Complex.ofRealHom * Xℂ s ω) a b ∂nnvolume).re =
        ∫ s in Iic t, (δ • B s ω * X_re s ω) a b ∂nnvolume := by
      let : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.l2OpNormedAlgebraReal.toNormedSpace
      let evℂ : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℂ :=
        { toLinearMap := Matrix.entryLinearMap ℝ ℂ a b, cont := continuous_id.matrix_elem a b }
      have hBint' : IntegrableOn
          (fun s ↦ evℂ ((δ : ℂ) • (B s ω).map Complex.ofRealHom * Xℂ s ω))
          (Iic t) nnvolume :=
        evℂ.integrable_comp (hBint.mono_set (Iic_subset_Iic.mpr ht))
      change Complex.reCLM
        (∫ s in Iic t, evℂ ((δ : ℂ) • (B s ω).map Complex.ofRealHom * Xℂ s ω) ∂nnvolume) = _
      rw [← Complex.reCLM.integral_comp_comm hBint']
      exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by
        change (((δ : ℂ) • (B s ω).map Complex.ofRealHom * Xℂ s ω) a b).re =
          (δ • B s ω * X_re s ω) a b
        simp [Matrix.mul_apply, Matrix.smul_apply, X_re]
    simp only [X_re, Matrix.map_apply, Matrix.add_apply, matTimeIntegral_apply,
      matLocalItoIntegral_apply]
    rw [hre, show ((1 : Matrix (Fin d) (Fin d) ℂ) a b).re = (1 : Matrix (Fin d) (Fin d) ℝ) a b by
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab], htime_re, ← hM a b t]
  exact log_realLinearSDESolution_solves_magnusSDE_stopped hW hc ε δ hA hB
    hXre_ad hXre_cont hXre_sde hτ hτ_le hXre_ball

end StoppedLogarithmicSDE

end Papers.arxiv_2001_01098

end
end
