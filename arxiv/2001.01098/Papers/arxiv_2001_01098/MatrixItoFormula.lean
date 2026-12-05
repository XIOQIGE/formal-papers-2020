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

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FiniteDimIto
public import Papers.arxiv_2001_01098.BakerSpectralAndCoeffs
public import Papers.arxiv_2001_01098.MatrixLogarithmAnalytic
public import Papers.arxiv_2001_01098.MatrixProcesses

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.PiSystem
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Probability.Process.StochasticInterval

/-!
# Matrix Itô Formulas, Baker SDE Inversion, and Stopped Matrix Logarithm SDE

Matrix-valued Itô calculus for Kamm, Pagliarani, and Pascucci, *On the Stochastic Magnus
Expansion and Its Application to SPDEs* (`arXiv:2001.01098v5`), under standard Lean axioms:

- `matrix_semimartingale_unique_on_Iic`: uniqueness of drift/diffusion on `[0, T]`.
- `ito_formula_exp_matrix`, `ito_formula_exp_matrix_predictable`: Proposition 2.2
  (`\label{prop:Ito 1}`, `\label{eq:general_ito}`, `magnus_final.tex` lines 1292–1320).
- `ito_formula_log_matrix_ball`, `ito_formula_log_matrix_ball_predictable`: open-ball
  `ContDiffOn ℝ 2` matrix logarithm Itô formula on `{M | ‖M - 1‖ < 1}`.
- `baker_inversion_exp_ito_sde`: Baker inversion (`\label{eq:rep_A}`, `\label{eq:rep_B}`,
  `\label{ae1}`, `\label{ae2}`, `\label{eq:SDE_linear_bbb}`, lines 1361–1410).

The stopped open-ball logarithm `logBallMatrix` and stopped logarithmic SDE theorems live in
`Papers.arxiv_2001_01098.StoppedLogarithmicSDE`.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-! ### 1. Matrix Functional Bridge and Semimartingale Uniqueness -/

section MatrixFunctionalAndUniqueness

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma comap_volume_restrict_Ioc_eq_nnvolume (S : ℝ≥0) :
    (volume.restrict (Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ) = nnvolume.restrict (Ioc 0 S) := by
  rw [NNReal.comap_volume_restrict_Ioc, nnvolume_def]

private lemma integrableOn_Iic_of_Ioc {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0} {f : ℝ≥0 → E}
    (hf : IntegrableOn f (Ioc 0 T) nnvolume) : IntegrableOn f (Iic T) nnvolume := by
  change Integrable f (nnvolume.restrict (Iic T)); rw [nnvolume_restrict_Iic_eq_Ioc]; exact hf

private lemma isFiniteMeasure_nnvolume_restrict_Iic (T : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Iic T)) :=
  ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Iic]; exact ENNReal.coe_lt_top⟩

private lemma norm_sq_le_sum_sq_entries {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖M‖ ^ 2 ≤ ∑ a : Fin d, ∑ b : Fin d, (M a b) ^ 2 := by
  calc ‖M‖ ^ 2 ≤ (Matrix.matrixFrobNorm M) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_le_matrixFrobNorm M) 2
    _ = ∑ a : Fin d, ∑ b : Fin d, (M a b) ^ 2 := by
        rw [Matrix.matrixFrobNorm_sq]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
          rw [Real.norm_eq_abs, sq_abs]

private def entryCLM {d : ℕ} (a b : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma clm_matrix_apply_eq_sum {d : ℕ} (ℓ : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    ℓ M = ∑ a : Fin d, ∑ b : Fin d, ℓ (Matrix.single a b 1) * M a b := by
  have hM : M = ∑ a : Fin d, ∑ b : Fin d, (M a b) • Matrix.single a b (1 : ℝ) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
        (fun h ↦ (h (Finset.mem_univ i)).elim),
      Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb]) (fun h ↦ (h (Finset.mem_univ j)).elim)]
    simp
  conv_lhs => rw [hM]
  simp_rw [map_sum, ℓ.map_smul, smul_eq_mul, mul_comm]

private lemma measurable_indicator_of_continuousOn {X E : Type*} [TopologicalSpace X]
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

private lemma isStronglyPredictable_ite_le_const (T : ℝ≥0) {H : ℝ≥0 → Ω → ℝ}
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

private lemma locallyBrownianIntegrable_finset_sum {α : Type*} (s : Finset α)
    {H : α → ℝ≥0 → Ω → ℝ} (hH : ∀ a ∈ s, LocallyBrownianIntegrable ℱ P (H a)) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ a ∈ s, H a t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P) (ξ := fun _ ↦ (0 : ℝ))).mpr
        stronglyMeasurable_const
  | insert a s ha ih =>
    rw [show (fun t ω ↦ ∑ b ∈ insert a s, H b t ω) = fun t ω ↦ H a t ω + ∑ b ∈ s, H b t ω by
      ext t ω; simp [Finset.sum_insert ha]]
    exact (hH a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hH b (Finset.mem_insert_of_mem hb))

private lemma locallyBrownianIntegrable_clm_matrix {d : ℕ}
    {σ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hσ : ∀ a b, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ s ω a b))
    (ℓ : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ ℓ (σ s ω)) := by
  rw [show (fun s ω ↦ ℓ (σ s ω)) =
      fun s ω ↦ ∑ a : Fin d, ∑ b : Fin d, ℓ (Matrix.single a b 1) * σ s ω a b from
    funext fun s ↦ funext fun ω ↦ clm_matrix_apply_eq_sum ℓ (σ s ω)]
  exact locallyBrownianIntegrable_finset_sum Finset.univ fun a _ ↦
    locallyBrownianIntegrable_finset_sum Finset.univ fun b _ ↦ (hσ a b).const_mul _

private lemma multiLocalItoIntegral_finset_sum {ι α : Type*} [Fintype ι] {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (s : Finset α)
    {H : α → ι → ℝ≥0 → Ω → ℝ} (hH : ∀ a ∈ s, ∀ i, LocallyBrownianIntegrable ℱ P (H a i)) :
    multiLocalItoIntegral hB (fun i t ω ↦ ∑ a ∈ s, H a i t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ a ∈ s, multiLocalItoIntegral hB (H a) t ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [ae_all_iff.mpr fun i ↦
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_zero_indist (hc i)] with ω h0 t
    simp only [Finset.sum_empty, multiLocalItoIntegral_apply]
    exact Finset.sum_eq_zero fun i _ ↦ h0 i t
  | insert a s ha ih =>
    have hadd := hB.multiLocalItoIntegral_add_ae_eq hc (hH a (Finset.mem_insert_self a s))
      fun i ↦ locallyBrownianIntegrable_finset_sum s fun b hb ↦ hH b (Finset.mem_insert_of_mem hb) i
    rw [show multiLocalItoIntegral hB (fun i t ω ↦ ∑ b ∈ insert a s, H b i t ω) =
        multiLocalItoIntegral hB (fun i ↦ H a i + fun t ω ↦ ∑ b ∈ s, H b i t ω) by
      congr 1; ext i t ω; simp [Finset.sum_insert ha]]
    filter_upwards [hadd, ih fun b hb ↦ hH b (Finset.mem_insert_of_mem hb)] with ω h1 h2 t
    simp only [Pi.add_apply, Finset.sum_insert ha] at h1 ⊢; rw [h1 t, h2 t]

private lemma semimartingale_clm_of_matrix {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {Y μ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hσ : ∀ j a b, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ j s ω a b))
    (hμ : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ μ s ω) (Iic T) nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + matTimeIntegral (fun s ↦ μ s ω) t + matLocalItoIntegral hW σ t ω)
    (ℓ : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      ℓ (Y t ω) = ℓ (Y 0 ω) + multiLocalItoIntegral hW (fun j s ω' ↦ ℓ (σ j s ω')) t ω +
        ∫ s in Iic t, ℓ (μ s ω) ∂nnvolume := by
  have hM_clm : multiLocalItoIntegral hW (fun j s ω ↦ ℓ (σ j s ω)) ≡ᵐ[P]
      fun t ω ↦ ℓ (matLocalItoIntegral hW σ t ω) := by
    rw [show (fun j s ω ↦ ℓ (σ j s ω)) =
        fun j s ω ↦ ∑ p : Fin d × Fin d, ℓ (Matrix.single p.1 p.2 1) * σ j s ω p.1 p.2 by
      ext j s ω; rw [clm_matrix_apply_eq_sum, Fintype.sum_prod_type]]
    filter_upwards [multiLocalItoIntegral_finset_sum hW hc (Finset.univ : Finset (Fin d × Fin d))
        (H := fun p j s ω ↦ ℓ (Matrix.single p.1 p.2 1) * σ j s ω p.1 p.2)
        (fun p _ j ↦ (hσ j p.1 p.2).const_mul _),
      ae_all_iff.mpr fun p : Fin d × Fin d ↦ hW.multiLocalItoIntegral_const_mul_indist hc
        (ℓ (Matrix.single p.1 p.2 1)) (fun j ↦ hσ j p.1 p.2)] with ω hs hmul t
    rw [hs t, clm_matrix_apply_eq_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [hmul (a, b) t, matLocalItoIntegral_apply]
  filter_upwards [hY, hμ, hM_clm] with ω hYω hμω hMω t ht
  have htime : ∫ s in Iic t, ℓ (μ s ω) ∂nnvolume = ℓ (matTimeIntegral (fun s ↦ μ s ω) t) := by
    have hentry (a b : Fin d) : IntegrableOn (fun s ↦ μ s ω a b) (Iic t) nnvolume :=
      (entryCLM a b).integrable_comp (hμω.mono_set (Iic_subset_Iic.mpr ht))
    rw [clm_matrix_apply_eq_sum]; simp_rw [matTimeIntegral_apply]
    rw [show (fun s ↦ ℓ (μ s ω)) = fun s ↦ ∑ a : Fin d, ∑ b : Fin d,
        ℓ (Matrix.single a b 1) * μ s ω a b from funext fun s ↦ clm_matrix_apply_eq_sum ℓ _,
      integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hentry a b).const_mul _]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun b _ ↦ (hentry a b).const_mul _]
    exact Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _
  rw [hYω t ht, map_add, map_add, hMω t, htime]; ring

private lemma fderiv_and_fderiv2_entry_on {d : ℕ} {V : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hV : IsOpen V) {F : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hF : ContDiffOn ℝ 2 F V) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A ∈ V) (a b : Fin d)
    (H₁ H₂ : Matrix (Fin d) (Fin d) ℝ) :
    fderiv ℝ (fun M ↦ F M a b) A H₁ = (fderiv ℝ F A H₁) a b ∧
      fderiv ℝ (fderiv ℝ (fun M ↦ F M a b)) A H₁ H₂ = (fderiv ℝ (fderiv ℝ F) A H₁ H₂) a b := by
  let E := Matrix (Fin d) (Fin d) ℝ; let p := entryCLM a b
  have h1_at (M : E) (hM : M ∈ V) : fderiv ℝ (fun X ↦ F X a b) M = p.comp (fderiv ℝ F M) :=
    (p.hasFDerivAt.comp M
      ((hF.contDiffAt (hV.mem_nhds hM)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  refine ⟨by rw [h1_at A hA]; rfl, ?_⟩
  have hev : fderiv ℝ (fun X ↦ F X a b) =ᶠ[𝓝 A]
      (ContinuousLinearMap.compL ℝ E E ℝ p) ∘ (fderiv ℝ F) :=
    Filter.eventually_of_mem (hV.mem_nhds hA) fun M hM ↦ h1_at M hM
  have hdf1 : DifferentiableAt ℝ (fderiv ℝ F) A :=
    ((hF.contDiffAt (hV.mem_nhds hA)).fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiableAt
      (by norm_num)
  rw [hev.fderiv_eq,
    ((ContinuousLinearMap.compL ℝ E E ℝ p).hasFDerivAt.comp A hdf1.hasFDerivAt).fderiv]; rfl

private lemma integrableOn_contDiffOn_ito_drift {d q : ℕ} {T : ℝ≥0}
    {V : Set (Matrix (Fin d) (Fin d) ℝ)} (hV : IsOpen V)
    {F : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ} (hF : ContDiffOn ℝ 2 F V)
    {X b : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ} {σ : Fin q → ℝ≥0 → Matrix (Fin d) (Fin d) ℝ}
    (hX_cont : Continuous X) (hX_mem : ∀ s ≤ T, X s ∈ V) (hb : IntegrableOn b (Iic T) nnvolume)
    (hσ_sm : ∀ j, AEStronglyMeasurable (σ j) (nnvolume.restrict (Iic T)))
    (hσ_sq : ∀ j a b', IntegrableOn (fun s ↦ (σ j s a b') ^ 2) (Ioc 0 T) nnvolume) :
    IntegrableOn (fun s ↦
      fderiv ℝ F (X s) (b s) +
        (2⁻¹ : ℝ) • ∑ j : Fin q, fderiv ℝ (fderiv ℝ F) (X s) (σ j s) (σ j s))
      (Iic T) nnvolume := by
  have hcd1 := hF.fderivWithin hV.uniqueDiffOn (m := 1) (by norm_cast)
  have hf1 : ContinuousOn (fderiv ℝ F) V :=
    hcd1.continuousOn.congr fun M hM ↦ (fderivWithin_of_isOpen hV hM).symm
  have hf2 : ContinuousOn (fderiv ℝ (fderiv ℝ F)) V :=
    (hcd1.fderivWithin hV.uniqueDiffOn (m := 0) le_rfl).continuousOn.congr fun M hM ↦ by
      have hev : fderivWithin ℝ F V =ᶠ[𝓝 M] fderiv ℝ F :=
        Filter.eventually_of_mem (hV.mem_nhds hM) fun Y hY ↦ fderivWithin_of_isOpen hV hY
      rw [fderivWithin_of_isOpen hV hM, hev.fderiv_eq]
  have hf1_c := hf1.comp hX_cont.continuousOn (s := Icc 0 T) fun s hs ↦ hX_mem s hs.2
  have hf2_c := hf2.comp hX_cont.continuousOn (s := Icc 0 T) fun s hs ↦ hX_mem s hs.2
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hf1_c
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hf2_c
  have hC₂_nn : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0 ⟨le_rfl, zero_le⟩)
  refine Integrable.add ?_ ?_
  · refine (hb.norm.const_mul C₁).mono'
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (((hf1_c.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic).prodMk
          hb.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    exact ((fderiv ℝ F (X s)).le_opNorm (b s)).trans
      (mul_le_mul_of_nonneg_right (hC₁ s ⟨zero_le, hs⟩) (norm_nonneg _))
  · refine (integrable_finsetSum Finset.univ fun j _ ↦ ?_).smul (2⁻¹ : ℝ)
    have hsq_sum : IntegrableOn (fun s ↦ ∑ a : Fin d, ∑ b' : Fin d, (σ j s a b') ^ 2)
        (Iic T) nnvolume :=
      integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b' _ ↦ integrableOn_Iic_of_Ioc (hσ_sq j a b')
    refine (hsq_sum.const_mul C₂).mono'
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (((hf2_c.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic).prodMk
            (hσ_sm j))).prodMk (hσ_sm j))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    calc ‖fderiv ℝ (fderiv ℝ F) (X s) (σ j s) (σ j s)‖
        ≤ ‖fderiv ℝ (fderiv ℝ F) (X s) (σ j s)‖ * ‖σ j s‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ F) (X s)‖ * ‖σ j s‖) * ‖σ j s‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖fderiv ℝ (fderiv ℝ F) (X s)‖ * ‖σ j s‖ ^ 2 := by ring
      _ ≤ C₂ * (∑ a : Fin d, ∑ b' : Fin d, (σ j s a b') ^ 2) :=
          mul_le_mul (hC₂ s ⟨zero_le, hs⟩) (norm_sq_le_sum_sq_entries (σ j s)) (sq_nonneg _) hC₂_nn

private lemma scalar_semimartingale_zero_unique {q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {b : ℝ≥0 → Ω → ℝ} {σ : Fin q → ℝ≥0 → Ω → ℝ}
    (hσ : ∀ j, LocallyBrownianIntegrable ℱ P (σ j))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (h0 : ∀ᵐ ω ∂P, ∀ t ≤ T,
      multiLocalItoIntegral hW σ t ω + ∫ s in Iic t, b s ω ∂nnvolume = 0) :
    ∀ᵐ ω ∂P, (∀ j : Fin q, ∀ᵐ s ∂nnvolume.restrict (Iic T), σ j s ω = 0) ∧
      (∀ᵐ s ∂nnvolume.restrict (Iic T), b s ω = 0) := by
  obtain ⟨φ, -, hqv⟩ := hW.exists_strictMono_ae_quadVar_and_cross_semimartingale (κ := Unit) hc
    (X := fun _ _ _ ↦ (0 : ℝ)) (b := fun _ ↦ b) (σ := fun _ ↦ σ) (fun _ j ↦ hσ j) (fun _ ↦ hb)
    (fun _ ↦ h0.mono fun ω hω t ht ↦ by simp only [zero_add]; exact (hω t ht).symm)
    (isGridPartition_uniformNNRealGrid T)
    (by simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid T))
  have hσ_zero : ∀ᵐ ω ∂P, ∀ j : Fin q, ∀ᵐ s ∂nnvolume.restrict (Iic T), σ j s ω = 0 := by
    filter_upwards [hqv, ae_all_iff.mpr fun j ↦ (hσ j).ae_integrableOn_sq] with ω ⟨_, hcross⟩ hsq
    have hlim := hcross () () (fun _ ↦ (1 : ℝ)) continuousOn_const
    simp only [sub_self, mul_zero, Finset.sum_const_zero, one_mul] at hlim
    have hsum_ae := (setIntegral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun s ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (σ j s ω))
      (integrable_finsetSum Finset.univ fun j _ ↦
        integrableOn_Iic_of_Ioc ((hsq j T).congr (.of_forall fun s ↦ sq (σ j s ω))))).mp
      (tendsto_nhds_unique tendsto_const_nhds hlim).symm
    intro j; filter_upwards [hsum_ae] with s hs
    exact mul_self_eq_zero.mp (le_antisymm
      ((Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (σ i s ω)) (Finset.mem_univ j)).trans_eq hs)
      (mul_self_nonneg _))
  let σ_cut : Fin q → ℝ≥0 → Ω → ℝ := fun j s ω ↦ if s ≤ T then σ j s ω else 0
  have hcut_zero : multiLocalItoIntegral hW σ_cut ≡ᵐ[P] multiLocalItoIntegral hW 0 := by
    refine hW.multiLocalItoIntegral_congr_ae_eq hc (fun j ↦ (hσ j).ite_le_const T)
      (fun _ ↦ (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P) (ξ := fun _ ↦ (0 : ℝ))).mpr
        stronglyMeasurable_const |>.isStronglyPredictable) fun j S ↦ ?_
    filter_upwards [hσ_zero] with ω hω
    have h1 := hω j; rw [ae_restrict_iff' measurableSet_Iic] at h1
    filter_upwards [h1.filter_mono (ae_mono Measure.restrict_le_self)] with s hs
    by_cases hsT : s ≤ T <;> simp [σ_cut, hsT, hs]
  filter_upwards [hσ_zero, hb, h0, hcut_zero,
    hW.stoppedProcess_multiLocalItoIntegral_indist hc hσ (isStoppingTime_const ℱ T),
    ae_all_iff.mpr fun j ↦
      (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_zero_indist (hc j)]
    with ω hσω hbω h0ω hcutω hstopω hzω
  have hbi (t : ℝ≥0) (ht : t ≤ T) : ∫ s in Iic t, b s ω ∂nnvolume = 0 := by
    have hM_eq : multiLocalItoIntegral hW σ t ω = 0 := by
      have hs1 := hstopω t
      rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0))
        (WithTop.coe_le_coe.mpr ht)] at hs1
      rw [hs1, show multiLocalItoIntegral hW
          (fun j s ω' ↦ if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then σ j s ω' else 0) t ω =
          multiLocalItoIntegral hW σ_cut t ω by
        congr 1; ext j s ω'; simp only [σ_cut, WithTop.coe_le_coe], hcutω t,
        multiLocalItoIntegral_apply]
      exact Finset.sum_eq_zero fun j _ ↦ hzω j t
    have h0t := h0ω t ht; rw [hM_eq, zero_add] at h0t; exact h0t
  refine ⟨hσω, ?_⟩
  let μ : Measure ℝ≥0 := nnvolume.restrict (Iic T)
  have hf_int : Integrable (fun s ↦ b s ω) μ := hbω
  exact hf_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun S hS _ ↦
    MeasurableSpace.induction_on_inter (C := fun U _ ↦ ∫ s in U, b s ω ∂μ = 0)
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ≥0))
      isPiSystem_Iic setIntegral_empty
      (by rintro _ ⟨t, rfl⟩; rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Iic]
          exact hbi (min t T) (min_le_right t T))
      (fun U hU hU0 ↦ by rw [setIntegral_compl hU hf_int, hU0, sub_zero]; exact hbi T le_rfl)
      (fun g hdisj hmeas hg0 ↦ by rw [integral_iUnion hmeas hdisj hf_int.integrableOn]; simp [hg0])
      S hS

/-- **Uniqueness of matrix Brownian semimartingale decompositions on `[0, T]`**: if two
`Matrix (Fin d) (Fin d) ℝ`-valued Brownian semimartingales agree on `[0, T]` up to an initial
value, then their diffusion and drift integrands agree `nnvolume`-a.e. on `[0, T]` `P`-a.s. -/
theorem matrix_semimartingale_unique_on_Iic {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {μ₁ μ₂ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {σ₁ σ₂ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hσ₁ : ∀ j a b, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ₁ j s ω a b))
    (hσ₂ : ∀ j a b, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ₂ j s ω a b))
    (hμ₁ : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ μ₁ s ω) (Iic T) nnvolume)
    (hμ₂ : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ μ₂ s ω) (Iic T) nnvolume)
    (heq : ∀ᵐ ω ∂P, ∀ t ≤ T,
      matTimeIntegral (fun s ↦ μ₁ s ω) t + matLocalItoIntegral hW σ₁ t ω =
      matTimeIntegral (fun s ↦ μ₂ s ω) t + matLocalItoIntegral hW σ₂ t ω) :
    ∀ᵐ ω ∂P, (∀ j : Fin q, ∀ᵐ s ∂nnvolume.restrict (Iic T), σ₁ j s ω = σ₂ j s ω) ∧
      (∀ᵐ s ∂nnvolume.restrict (Iic T), μ₁ s ω = μ₂ s ω) := by
  have hentry (a b : Fin d) : ∀ᵐ ω ∂P,
      (∀ j : Fin q, ∀ᵐ s ∂nnvolume.restrict (Iic T), σ₁ j s ω a b - σ₂ j s ω a b = 0) ∧
      (∀ᵐ s ∂nnvolume.restrict (Iic T), μ₁ s ω a b - μ₂ s ω a b = 0) := by
    refine scalar_semimartingale_zero_unique hW hc (fun j ↦ (hσ₁ j a b).sub (hσ₂ j a b))
      (by filter_upwards [hμ₁, hμ₂] with ω h1 h2
          exact ((entryCLM a b).integrable_comp h1).sub ((entryCLM a b).integrable_comp h2)) ?_
    filter_upwards [heq, hμ₁, hμ₂,
      hW.multiLocalItoIntegral_sub_ae_eq hc (fun j ↦ hσ₁ j a b) (fun j ↦ hσ₂ j a b)]
      with ω hω h1 h2 hM t ht
    have ht_ab := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M a b) (hω t ht)
    simp only [Matrix.add_apply, matTimeIntegral_apply, matLocalItoIntegral_apply] at ht_ab
    have h1ab : IntegrableOn (fun s ↦ μ₁ s ω a b) (Iic t) nnvolume :=
      (entryCLM a b).integrable_comp (h1.mono_set (Iic_subset_Iic.mpr ht))
    have h2ab : IntegrableOn (fun s ↦ μ₂ s ω a b) (Iic t) nnvolume :=
      (entryCLM a b).integrable_comp (h2.mono_set (Iic_subset_Iic.mpr ht))
    rw [show (fun j s ω' ↦ σ₁ j s ω' a b - σ₂ j s ω' a b) =
        fun j ↦ (fun s ω' ↦ σ₁ j s ω' a b) - (fun s ω' ↦ σ₂ j s ω' a b) from rfl,
      hM t, integral_sub h1ab h2ab]; simp only [Pi.sub_apply]; linarith
  filter_upwards [ae_all_iff.mpr fun a : Fin d ↦ ae_all_iff.mpr fun b : Fin d ↦ hentry a b]
    with ω hω
  exact ⟨fun j ↦ (ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ (hω a b).1 j).mono fun s hs ↦
      by ext a b; exact sub_eq_zero.mp (hs a b),
    (ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ (hω a b).2).mono fun s hs ↦
      by ext a b; exact sub_eq_zero.mp (hs a b)⟩

end MatrixFunctionalAndUniqueness

/-! ### 2. Proposition 2.2: Itô Formula for the Matrix Exponential -/

section MatrixExponentialIto

private lemma contDiff_exp_entry {d : ℕ} (a b : Fin d) :
    ContDiff ℝ 2 (fun M : Matrix (Fin d) (Fin d) ℝ ↦ NormedSpace.exp M a b) := by
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.l2OpNormedAlgebraReal
  exact (entryCLM a b).contDiff.comp (NormedSpace.contDiff_exp ℝ)

private lemma fderiv_and_fderiv2_exp_entry {d : ℕ} (A H₁ H₂ : Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin d) :
    fderiv ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ NormedSpace.exp M a b) A H₁ =
      (dExpOp ℝ A H₁ * NormedSpace.exp A) a b ∧
    fderiv ℝ (fderiv ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ NormedSpace.exp M a b)) A H₁ H₂ =
      (ddExpOp ℝ A H₁ H₂ * NormedSpace.exp A) a b := by
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.l2OpNormedAlgebraReal
  have h := fderiv_and_fderiv2_entry_on (V := Set.univ) isOpen_univ
    (NormedSpace.contDiff_exp ℝ).contDiffOn (Set.mem_univ A) a b H₁ H₂
  exact ⟨h.1.trans (by rw [fderiv_exp_eq_dExpOp_mul_exp (𝕜 := ℝ) A H₁]),
    h.2.trans (by rw [fderiv_two_exp_eq_ddExpOp_mul_exp (𝕜 := ℝ) A H₂ H₁])⟩

private lemma exp_ito_from_entrywise {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {T : ℝ≥0}
    {Y Y' μ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hentry : ∀ a b : Fin d, ∀ᵐ ω ∂P, ∀ t ≤ T,
      NormedSpace.exp (Y t ω) a b - NormedSpace.exp (Y 0 ω) a b =
        multiLocalItoIntegral hW (fun j s ω' ↦
          fderiv ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ NormedSpace.exp M a b)
            (Y' s ω') (σ j s ω')) t ω +
        ∫ s in Iic t, (fderiv ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ NormedSpace.exp M a b)
            (Y s ω) (μ s ω) +
          (1 / 2 : ℝ) * ∑ j : Fin q,
            fderiv ℝ (fderiv ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ NormedSpace.exp M a b))
              (Y s ω) (σ j s ω) (σ j s ω)) ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      NormedSpace.exp (Y t ω) - NormedSpace.exp (Y 0 ω) =
        matTimeIntegral (fun s ↦
          (dExpOp ℝ (Y s ω) (μ s ω) +
            (2⁻¹ : ℝ) • ∑ j : Fin q, ddExpOp ℝ (Y s ω) (σ j s ω) (σ j s ω)) *
          NormedSpace.exp (Y s ω)) t +
        matLocalItoIntegral hW
          (fun j s ω' ↦ dExpOp ℝ (Y' s ω') (σ j s ω') * NormedSpace.exp (Y' s ω')) t ω := by
  filter_upwards [ae_all_iff.mpr fun a : Fin d ↦ ae_all_iff.mpr fun b : Fin d ↦ hentry a b]
    with ω hω t ht
  ext a b
  simp only [Matrix.sub_apply, Matrix.add_apply, matTimeIntegral_apply, matLocalItoIntegral_apply]
  rw [hω a b t ht, add_comm]; congr 1
  · refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
    rw [(fderiv_and_fderiv2_exp_entry (Y s ω) (μ s ω) 0 a b).1]
    simp_rw [fun j ↦ (fderiv_and_fderiv2_exp_entry (Y s ω) (σ j s ω) (σ j s ω) a b).2,
      add_mul, Matrix.add_apply, Algebra.smul_mul_assoc, Finset.sum_mul,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, one_div]
  · congr 1; ext j s ω'; exact (fderiv_and_fderiv2_exp_entry (Y' s ω') (σ j s ω') 0 a b).1

/-- **Proposition 2.2 (`\label{prop:Ito 1}`, `magnus_final.tex` lines 1292–1320)**:
Itô formula for `t ↦ exp(Y_t)` of an adapted continuous matrix Brownian semimartingale on
`[0, T]`. -/
theorem ito_formula_exp_matrix {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) {T : ℝ≥0}
    {Y μ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Y s ω))
    (hσ : ∀ j a b, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ j s ω a b))
    (hμ : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ μ s ω) (Iic T) nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + matTimeIntegral (fun s ↦ μ s ω) t + matLocalItoIntegral hW σ t ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      NormedSpace.exp (Y t ω) - NormedSpace.exp (Y 0 ω) =
        matTimeIntegral (fun s ↦
          (dExpOp ℝ (Y s ω) (μ s ω) +
            (2⁻¹ : ℝ) • ∑ j : Fin q, ddExpOp ℝ (Y s ω) (σ j s ω) (σ j s ω)) *
          NormedSpace.exp (Y s ω)) t +
        matLocalItoIntegral hW (fun j s ω' ↦
          dExpOp ℝ (predictableLeftSample Y s ω') (σ j s ω') *
            NormedSpace.exp (predictableLeftSample Y s ω')) t ω :=
  exp_ito_from_entrywise hW fun a b ↦
    hW.ito_formula_contDiff_finiteDim hc (contDiff_exp_entry a b) hY_ad hY_cont
      (fun j ↦ locallyBrownianIntegrable_clm_matrix (hσ j)) hμ
      (semimartingale_clm_of_matrix hW hc hσ hμ hY)

/-- Strongly predictable specialization of `ito_formula_exp_matrix`. -/
theorem ito_formula_exp_matrix_predictable {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) {T : ℝ≥0}
    {Y μ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY_pred : IsStronglyPredictable ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Y s ω))
    (hσ : ∀ j a b, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ j s ω a b))
    (hμ : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ μ s ω) (Iic T) nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + matTimeIntegral (fun s ↦ μ s ω) t + matLocalItoIntegral hW σ t ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      NormedSpace.exp (Y t ω) - NormedSpace.exp (Y 0 ω) =
        matTimeIntegral (fun s ↦
          (dExpOp ℝ (Y s ω) (μ s ω) +
            (2⁻¹ : ℝ) • ∑ j : Fin q, ddExpOp ℝ (Y s ω) (σ j s ω) (σ j s ω)) *
          NormedSpace.exp (Y s ω)) t +
        matLocalItoIntegral hW
          (fun j s ω' ↦ dExpOp ℝ (Y s ω') (σ j s ω') * NormedSpace.exp (Y s ω')) t ω :=
  exp_ito_from_entrywise hW fun a b ↦
    hW.ito_formula_contDiff_finiteDim_predictable hc (contDiff_exp_entry a b) hY_pred hY_cont
      (fun j ↦ locallyBrownianIntegrable_clm_matrix (hσ j)) hμ
      (semimartingale_clm_of_matrix hW hc hσ hμ hY)

end MatrixExponentialIto

/-! ### 3. Open-Ball Matrix Logarithm Itô Formula -/

section MatrixLogarithmIto

private lemma isOpen_unit_ball_one {d : ℕ} :
    IsOpen {M : Matrix (Fin d) (Fin d) ℝ | ‖M - 1‖ < 1} :=
  isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const

private lemma contDiffOn_log_entry {d : ℕ} (a b : Fin d) :
    ContDiffOn ℝ 2 (fun M : Matrix (Fin d) (Fin d) ℝ ↦ NormedSpace.log M a b)
      {M | ‖M - 1‖ < 1} :=
  (entryCLM a b).contDiff.comp_contDiffOn contDiffOn_log_matrix_real

private lemma log_diff_indicator_eq {d : ℕ} {T : ℝ≥0} (a b' : Fin d)
    (X σ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :
    (fun s ω ↦ (Iic T).indicator (fun _ ↦
      ({M : Matrix (Fin d) (Fin d) ℝ | ‖M - 1‖ < 1}).indicator
        (fderiv ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ NormedSpace.log M a b'))
        (X s ω) (σ s ω)) s) =
    fun s ω ↦ (if s ≤ T ∧ ‖X s ω - 1‖ < 1 then
      fderiv ℝ (NormedSpace.log : Matrix (Fin d) (Fin d) ℝ → _) (X s ω) (σ s ω) else 0) a b' := by
  ext s ω
  by_cases hs : s ≤ T
  · by_cases hmem : ‖X s ω - 1‖ < 1
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hs),
        Set.indicator_of_mem (show X s ω ∈ {M | ‖M - 1‖ < 1} from hmem),
        ite_eq_left_iff.mpr fun h ↦ (h ⟨hs, hmem⟩).elim]
      exact (fderiv_and_fderiv2_entry_on isOpen_unit_ball_one contDiffOn_log_matrix_real
        hmem a b' (σ s ω) 0).1
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hs),
        Set.indicator_of_notMem (show X s ω ∉ {M | ‖M - 1‖ < 1} from hmem),
        ite_eq_right_iff.mpr fun h ↦ (hmem h.2).elim]; rfl
  · rw [Set.indicator_of_notMem (show s ∉ Iic T from hs),
      ite_eq_right_iff.mpr fun h ↦ (hs h.1).elim]; rfl

private lemma log_ito_from_entrywise {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {T : ℝ≥0}
    {X X' b : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX_mem : ∀ᵐ ω ∂P, ∀ s ≤ T, ‖X s ω - 1‖ < 1)
    (hentry : ∀ a b' : Fin d, ∀ᵐ ω ∂P, ∀ t ≤ T,
      NormedSpace.log (X t ω) a b' - NormedSpace.log (X 0 ω) a b' =
        multiLocalItoIntegral hW (fun j s ω' ↦ (Iic T).indicator (fun _ ↦
          ({M : Matrix (Fin d) (Fin d) ℝ | ‖M - 1‖ < 1}).indicator
            (fderiv ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ NormedSpace.log M a b'))
            (X' s ω') (σ j s ω')) s) t ω +
        ∫ s in Iic t, (fderiv ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ NormedSpace.log M a b')
            (X s ω) (b s ω) +
          (1 / 2 : ℝ) * ∑ j : Fin q,
            fderiv ℝ (fderiv ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ NormedSpace.log M a b'))
              (X s ω) (σ j s ω) (σ j s ω)) ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      NormedSpace.log (X t ω) - NormedSpace.log (X 0 ω) =
        matTimeIntegral (fun s ↦
          fderiv ℝ (NormedSpace.log : Matrix (Fin d) (Fin d) ℝ → _) (X s ω) (b s ω) +
            (2⁻¹ : ℝ) • ∑ j : Fin q,
              fderiv ℝ (fderiv ℝ (NormedSpace.log : Matrix (Fin d) (Fin d) ℝ → _))
                (X s ω) (σ j s ω) (σ j s ω)) t +
        matLocalItoIntegral hW (fun j s ω' ↦
          if s ≤ T ∧ ‖X' s ω' - 1‖ < 1 then
            fderiv ℝ (NormedSpace.log : Matrix (Fin d) (Fin d) ℝ → _) (X' s ω') (σ j s ω')
          else 0) t ω := by
  filter_upwards [hX_mem,
    ae_all_iff.mpr fun a : Fin d ↦ ae_all_iff.mpr fun b' : Fin d ↦ hentry a b']
    with ω hmem hω t ht
  ext a b'
  simp only [Matrix.sub_apply, Matrix.add_apply, matTimeIntegral_apply, matLocalItoIntegral_apply]
  rw [hω a b' t ht, add_comm]; congr 1
  · refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
    have hsV : ‖X s ω - 1‖ < 1 := hmem s (hs.trans ht)
    rw [(fderiv_and_fderiv2_entry_on isOpen_unit_ball_one contDiffOn_log_matrix_real
      hsV a b' (b s ω) 0).1]
    have h2 (j : Fin q) := (fderiv_and_fderiv2_entry_on isOpen_unit_ball_one
      contDiffOn_log_matrix_real hsV a b' (σ j s ω) (σ j s ω)).2
    simp_rw [h2]; simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, one_div]
  · congr 1; ext j s ω'
    exact congrFun (congrFun (log_diff_indicator_eq (T := T) a b' X' (σ j)) s) ω'

/-- **Open-ball matrix logarithm Itô formula** on `V = {M | ‖M - 1‖ < 1}`: if an adapted
continuous matrix Brownian semimartingale `X` stays inside `V` on `[0, T]`, then `log (X t)`
admits an explicit Itô representation on `[0, T]` with locally Brownian-integrable diffusion
and `P`-a.s. `L¹([0, T])` drift. -/
theorem ito_formula_log_matrix_ball {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) {T : ℝ≥0}
    {X b : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ s ≤ T, ‖X s ω - 1‖ < 1)
    (hσ : ∀ j a b', LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ j s ω a b'))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + matTimeIntegral (fun s ↦ b s ω) t + matLocalItoIntegral hW σ t ω) :
    (∀ j a b', LocallyBrownianIntegrable ℱ P (fun s ω ↦
      (if s ≤ T ∧ ‖predictableLeftSample X s ω - 1‖ < 1 then
        fderiv ℝ (NormedSpace.log : Matrix (Fin d) (Fin d) ℝ → _)
          (predictableLeftSample X s ω) (σ j s ω)
      else 0) a b')) ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun s ↦
      fderiv ℝ (NormedSpace.log : Matrix (Fin d) (Fin d) ℝ → _) (X s ω) (b s ω) +
        (2⁻¹ : ℝ) • ∑ j : Fin q,
          fderiv ℝ (fderiv ℝ (NormedSpace.log : Matrix (Fin d) (Fin d) ℝ → _))
            (X s ω) (σ j s ω) (σ j s ω)) (Iic T) nnvolume) ∧
    (∀ᵐ ω ∂P, ∀ t ≤ T,
      NormedSpace.log (X t ω) - NormedSpace.log (X 0 ω) =
        matTimeIntegral (fun s ↦
          fderiv ℝ (NormedSpace.log : Matrix (Fin d) (Fin d) ℝ → _) (X s ω) (b s ω) +
            (2⁻¹ : ℝ) • ∑ j : Fin q,
              fderiv ℝ (fderiv ℝ (NormedSpace.log : Matrix (Fin d) (Fin d) ℝ → _))
                (X s ω) (σ j s ω) (σ j s ω)) t +
        matLocalItoIntegral hW (fun j s ω' ↦
          if s ≤ T ∧ ‖predictableLeftSample X s ω' - 1‖ < 1 then
            fderiv ℝ (NormedSpace.log : Matrix (Fin d) (Fin d) ℝ → _)
              (predictableLeftSample X s ω') (σ j s ω')
          else 0) t ω) := by
  refine ⟨fun j a b' ↦ ?_, ?_, log_ito_from_entrywise hW hX_mem fun a b' ↦
      hW.ito_formula_contDiffOn_finiteDim hc isOpen_unit_ball_one (contDiffOn_log_entry a b')
        hX_ad hX_cont hX_mem (fun j ↦ locallyBrownianIntegrable_clm_matrix (hσ j)) hb
        (semimartingale_clm_of_matrix hW hc hσ hb hX)⟩
  · rw [← log_diff_indicator_eq (T := T) a b' (predictableLeftSample X) (σ j)]
    exact locallyBrownianIntegrable_fderiv_finiteDim_comp_on isOpen_unit_ball_one
      (contDiffOn_log_entry a b') hX_ad hX_cont hX_mem (locallyBrownianIntegrable_clm_matrix (hσ j))
  · have hσ_sm (j : Fin q) (ω : Ω) :
        AEStronglyMeasurable (fun s ↦ σ j s ω) (nnvolume.restrict (Iic T)) :=
      (measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b' ↦
        (((hσ j a b').isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    filter_upwards [hX_cont, hX_mem, hb,
      ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b' ↦
        (hσ j a b').ae_integrableOn_sq] with ω hcX hmem hbω hsq
    exact integrableOn_contDiffOn_ito_drift isOpen_unit_ball_one contDiffOn_log_matrix_real
      hcX hmem hbω (fun j ↦ hσ_sm j ω) (fun j a b' ↦ hsq j a b' T)

/-- Strongly predictable specialization of `ito_formula_log_matrix_ball`. -/
theorem ito_formula_log_matrix_ball_predictable {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) {T : ℝ≥0}
    {X b : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ s ≤ T, ‖X s ω - 1‖ < 1)
    (hσ : ∀ j a b', LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ j s ω a b'))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + matTimeIntegral (fun s ↦ b s ω) t + matLocalItoIntegral hW σ t ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      NormedSpace.log (X t ω) - NormedSpace.log (X 0 ω) =
        matTimeIntegral (fun s ↦
          fderiv ℝ (NormedSpace.log : Matrix (Fin d) (Fin d) ℝ → _) (X s ω) (b s ω) +
            (2⁻¹ : ℝ) • ∑ j : Fin q,
              fderiv ℝ (fderiv ℝ (NormedSpace.log : Matrix (Fin d) (Fin d) ℝ → _))
                (X s ω) (σ j s ω) (σ j s ω)) t +
        matLocalItoIntegral hW (fun j s ω' ↦
          if s ≤ T ∧ ‖X s ω' - 1‖ < 1 then
            fderiv ℝ (NormedSpace.log : Matrix (Fin d) (Fin d) ℝ → _) (X s ω') (σ j s ω')
          else 0) t ω :=
  log_ito_from_entrywise hW hX_mem fun a b' ↦
    hW.ito_formula_contDiffOn_finiteDim_predictable hc isOpen_unit_ball_one
      (contDiffOn_log_entry a b') hX_pred hX_cont hX_mem
      (fun j ↦ locallyBrownianIntegrable_clm_matrix (hσ j)) hb
      (semimartingale_clm_of_matrix hW hc hσ hb hX)

end MatrixLogarithmIto

/-! ### 4. Baker Inversion Theorem for Matrix Itô SDEs -/

section BakerInversionSDE

/-- Strong predictability of the `‖Y‖ < π` and `s ≤ T` truncated Magnus diffusion integrand. -/
theorem isStronglyPredictable_magnusSigmaCoeff_cutoff {d : ℕ} (ε : ℝ) (T : ℝ≥0)
    {A Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : IsStronglyPredictable ℱ A) (hY : IsStronglyPredictable ℱ Y) (a b : Fin d) :
    IsStronglyPredictable ℱ (fun s ω ↦
      (if s ≤ T ∧ ‖Y s ω‖ < Real.pi then magnusSigmaCoeff ℝ ε (A s ω) (Y s ω) else 0) a b) := by
  let E := Matrix (Fin d) (Fin d) ℝ
  let U : Set (E × E) := {p : E × E | ‖p.2‖ < Real.pi}
  have hcont : ContinuousOn (fun p : E × E ↦ magnusSigmaCoeff ℝ ε p.1 p.2 a b) U := by
    have hev : Continuous (fun p : (E →L[ℝ] E) × E ↦ p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    have hd : ContinuousOn (fun p : E × E ↦ dExpInvOp ℝ p.2 p.1) U :=
      hev.comp_continuousOn (((continuousOn_dExpInvOp (𝕜 := ℝ) (d := d)).comp continuousOn_snd
        fun _ hp ↦ hp).prodMk continuousOn_fst)
    have hms : ContinuousOn (fun p : E × E ↦ magnusSigmaCoeff ℝ ε p.1 p.2) U := by
      rw [show (fun p : E × E ↦ magnusSigmaCoeff ℝ ε p.1 p.2) =
          fun p ↦ ContinuousLinearMap.lsmul ℝ ℝ ε (dExpInvOp ℝ p.2 p.1) from
        funext fun _ ↦ magnusSigmaCoeff_def _ _ _]
      exact (ContinuousLinearMap.lsmul ℝ ℝ ε).continuous.comp_continuousOn hd
    exact (entryCLM a b).continuous.comp_continuousOn hms
  have hmeas_ind : Measurable (U.indicator fun q : E × E ↦ magnusSigmaCoeff ℝ ε q.1 q.2 a b) :=
    measurable_indicator_of_continuousOn
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const) hcont
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hcomp : IsStronglyPredictable ℱ (fun s ω ↦
      U.indicator (fun q : E × E ↦ magnusSigmaCoeff ℝ ε q.1 q.2 a b) (A s ω, Y s ω)) :=
    (hmeas_ind.comp (hA.measurable.prodMk hY.measurable)).stronglyMeasurable
  rw [show (fun s ω ↦
      (if s ≤ T ∧ ‖Y s ω‖ < Real.pi then magnusSigmaCoeff ℝ ε (A s ω) (Y s ω) else 0) a b) =
      fun s ω ↦ if s ≤ T then
        U.indicator (fun q : E × E ↦ magnusSigmaCoeff ℝ ε q.1 q.2 a b) (A s ω, Y s ω)
      else 0 by
    ext s ω; by_cases hs : s ≤ T <;> by_cases hYlt : ‖Y s ω‖ < Real.pi <;>
      simp [hs, hYlt, Set.indicator_of_mem, Set.indicator_of_notMem, U]]
  exact isStronglyPredictable_ite_le_const T hcomp

/-- Local Brownian integrability of the `dExpOp Y (σ) * exp Y` matrix Itô diffusion integrand. -/
theorem locallyBrownianIntegrable_exp_diffusion {d : ℕ}
    {Y σ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Y s ω))
    (hσ : ∀ a b, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ s ω a b)) (a b : Fin d) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦
      (dExpOp ℝ (predictableLeftSample Y s ω) (σ s ω) *
        NormedSpace.exp (predictableLeftSample Y s ω)) a b) := by
  rw [show (fun s ω ↦ (dExpOp ℝ (predictableLeftSample Y s ω) (σ s ω) *
        NormedSpace.exp (predictableLeftSample Y s ω)) a b) =
      fun s ω ↦ fderiv ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ NormedSpace.exp M a b)
        (predictableLeftSample Y s ω) (σ s ω) by
    ext s ω; exact ((fderiv_and_fderiv2_exp_entry _ _ 0 a b).1).symm]
  exact locallyBrownianIntegrable_fderiv_finiteDim_comp (contDiff_exp_entry a b) hY_ad hY_cont
    (locallyBrownianIntegrable_clm_matrix hσ)

/-- Pathwise `L¹([0, T])` integrability of the matrix exponential Itô drift integrand. -/
theorem ae_integrableOn_exp_ito_drift {d q : ℕ} {T : ℝ≥0}
    {Y μ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Y s ω))
    (hσ : ∀ j a b, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ j s ω a b))
    (hμ : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ μ s ω) (Iic T) nnvolume) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦
      (dExpOp ℝ (Y s ω) (μ s ω) +
        (2⁻¹ : ℝ) • ∑ j : Fin q, ddExpOp ℝ (Y s ω) (σ j s ω) (σ j s ω)) *
      NormedSpace.exp (Y s ω)) (Iic T) nnvolume := by
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.l2OpNormedAlgebraReal
  have hσ_sm (j : Fin q) (ω : Ω) :
      AEStronglyMeasurable (fun s ↦ σ j s ω) (nnvolume.restrict (Iic T)) :=
    (measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦
      (((hσ j a b).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  filter_upwards [hY_cont, hμ,
    ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦
      (hσ j a b).ae_integrableOn_sq] with ω hcY hμω hsq
  refine (integrableOn_contDiffOn_ito_drift (V := Set.univ) isOpen_univ
    (NormedSpace.contDiff_exp ℝ).contDiffOn hcY (fun _ _ ↦ Set.mem_univ _) hμω
    (fun j ↦ hσ_sm j ω) (fun j a b ↦ hsq j a b T)).congr (.of_forall fun s ↦ ?_)
  dsimp only; rw [fderiv_exp_eq_dExpOp_mul_exp (𝕜 := ℝ)]
  simp_rw [fderiv_two_exp_eq_ddExpOp_mul_exp (𝕜 := ℝ), ← Finset.sum_mul,
    ← Algebra.smul_mul_assoc, ← add_mul]

/-- Right-cancellation of `NormedSpace.exp A` in `Matrix (Fin d) (Fin d) ℝ`. -/
theorem cancel_mul_exp_right {d : ℕ} {A X Y : Matrix (Fin d) (Fin d) ℝ}
    (h : X * NormedSpace.exp A = Y * NormedSpace.exp A) : X = Y := by
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℝ) := TauCeti.normedAlgebraRatOfReal
  have hmul := congrArg (· * NormedSpace.exp (-A)) h
  simp only [mul_assoc, ← NormedSpace.exp_add_of_commute (Commute.refl A).neg_right,
    add_neg_cancel, NormedSpace.exp_zero, mul_one] at hmul
  exact hmul

/-- **Baker inversion theorem for matrix Itô SDEs (`\label{eq:rep_A}`, `\label{eq:rep_B}`,
`\label{ae1}`, `\label{ae2}`, `\label{eq:SDE_linear_bbb}`)**: if an adapted continuous matrix
Brownian semimartingale `Y` on `[0, T]` satisfies `‖Y_s‖ < π` and `exp(Y_t)` satisfies the linear
SDE `d(exp Y_t) = δ B_t exp(Y_t) dt + ∑_j ε A^{(j)}_t exp(Y_{t-}) dW^j_t`, then `P`-a.s.
`\label{eq:rep_A}`, `\label{eq:rep_B}`, `\label{ae1}`, `\label{ae2}`, and
`\label{eq:SDE_linear_bbb}` hold on `[0, T]`. -/
theorem baker_inversion_exp_ito_sde {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) {T : ℝ≥0} (ε δ : ℝ)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B Y μ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA_pred : ∀ j, IsStronglyPredictable ℱ (A j))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Y s ω))
    (hY_pi : ∀ᵐ ω ∂P, ∀ s ≤ T, ‖Y s ω‖ < Real.pi)
    (hσ : ∀ j a b, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ j s ω a b))
    (hμ : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ μ s ω) (Iic T) nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + matTimeIntegral (fun s ↦ μ s ω) t + matLocalItoIntegral hW σ t ω)
    (hAZ_loc : ∀ j a b, LocallyBrownianIntegrable ℱ P (fun s ω ↦
      (ε • A j s ω * NormedSpace.exp (predictableLeftSample Y s ω)) a b))
    (hBZ_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ δ • B s ω * NormedSpace.exp (Y s ω))
      (Iic T) nnvolume)
    (hZ : ∀ᵐ ω ∂P, ∀ t ≤ T,
      NormedSpace.exp (Y t ω) - NormedSpace.exp (Y 0 ω) =
        matTimeIntegral (fun s ↦ δ • B s ω * NormedSpace.exp (Y s ω)) t +
        matLocalItoIntegral hW (fun j s ω' ↦
          ε • A j s ω' * NormedSpace.exp (predictableLeftSample Y s ω')) t ω) :
    ∀ᵐ ω ∂P,
      (∀ j : Fin q, ∀ᵐ s ∂nnvolume.restrict (Iic T),
        dExpOp ℝ (Y s ω) (σ j s ω) = ε • A j s ω) ∧
      (∀ᵐ s ∂nnvolume.restrict (Iic T),
        dExpOp ℝ (Y s ω) (μ s ω) +
          (2⁻¹ : ℝ) • ∑ j : Fin q, ddExpOp ℝ (Y s ω) (σ j s ω) (σ j s ω) = δ • B s ω) ∧
      (∀ j : Fin q, ∀ᵐ s ∂nnvolume.restrict (Iic T),
        σ j s ω = magnusSigmaCoeff ℝ ε (A j s ω) (Y s ω)) ∧
      (∀ᵐ s ∂nnvolume.restrict (Iic T),
        μ s ω = magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω) (Y s ω)) ∧
      (∀ t ≤ T,
        Y t ω = Y 0 ω +
          matTimeIntegral (fun s ↦ magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω) (Y s ω)) t +
          matLocalItoIntegral hW (fun j s ω' ↦
            if s ≤ T ∧ ‖predictableLeftSample Y s ω'‖ < Real.pi then
              magnusSigmaCoeff ℝ ε (A j s ω') (predictableLeftSample Y s ω')
            else 0) t ω) := by
  have huniq := matrix_semimartingale_unique_on_Iic hW hc
    (fun j a b ↦ locallyBrownianIntegrable_exp_diffusion hY_ad hY_cont (hσ j) a b)
    hAZ_loc (ae_integrableOn_exp_ito_drift hY_cont hσ hμ) hBZ_int (by
      filter_upwards [ito_formula_exp_matrix hW hc hY_ad hY_cont hσ hμ hY, hZ]
        with ω h1 h2 t ht; exact (h1 t ht).symm.trans (h2 t ht))
  have hrb : ∀ᵐ ω ∂P,
      (∀ j : Fin q, ∀ᵐ s ∂nnvolume.restrict (Iic T), dExpOp ℝ (Y s ω) (σ j s ω) = ε • A j s ω) ∧
      (∀ᵐ s ∂nnvolume.restrict (Iic T),
        dExpOp ℝ (Y s ω) (μ s ω) +
          (2⁻¹ : ℝ) • ∑ j : Fin q, ddExpOp ℝ (Y s ω) (σ j s ω) (σ j s ω) = δ • B s ω) ∧
      (∀ j : Fin q, ∀ᵐ s ∂nnvolume.restrict (Iic T),
        σ j s ω = magnusSigmaCoeff ℝ ε (A j s ω) (Y s ω)) ∧
      (∀ᵐ s ∂nnvolume.restrict (Iic T),
        μ s ω = magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω) (Y s ω)) := by
    filter_upwards [huniq, hY_cont, hY_pi] with ω ⟨hσ_eq, hμ_eq⟩ hcY hpi
    have hrepA (j : Fin q) := (hσ_eq j).mono fun s hs ↦ by
      rw [predictableLeftSample_eq_of_continuous hcY s] at hs; exact cancel_mul_exp_right hs
    have hrepB := hμ_eq.mono fun _ ↦ cancel_mul_exp_right
    have hboth : ∀ᵐ s ∂nnvolume.restrict (Iic T),
        (∀ j : Fin q, σ j s ω = magnusSigmaCoeff ℝ ε (A j s ω) (Y s ω)) ∧
        μ s ω = magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω) (Y s ω) := by
      filter_upwards [ae_all_iff.mpr hrepA, hrepB, ae_restrict_mem measurableSet_Iic]
        with s hAs hBs hsT
      exact (dExpOp_ito_system_iff_magnusCoeff ε δ (fun j ↦ A j s ω) (B s ω) (hpi s hsT)).mp
        ⟨hAs, hBs⟩
    exact ⟨hrepA, hrepB, fun j ↦ hboth.mono fun _ h ↦ h.1 j, hboth.mono fun _ h ↦ h.2⟩
  let σ_cut : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun j s ω ↦ if s ≤ T then σ j s ω else 0
  let σ_mag : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun j s ω ↦
    if s ≤ T ∧ ‖predictableLeftSample Y s ω‖ < Real.pi then
      magnusSigmaCoeff ℝ ε (A j s ω) (predictableLeftSample Y s ω)
    else 0
  have hM_congr (a b : Fin d) :
      multiLocalItoIntegral hW (fun j s ω ↦ σ_cut j s ω a b) ≡ᵐ[P]
        multiLocalItoIntegral hW (fun j s ω ↦ σ_mag j s ω a b) := by
    refine hW.multiLocalItoIntegral_congr_ae_eq hc
      (fun j ↦ by
        rw [show (fun s ω ↦ σ_cut j s ω a b) = fun s ω ↦ if s ≤ T then σ j s ω a b else 0 by
          ext s ω; by_cases hs : s ≤ T <;> simp [σ_cut, hs]]
        exact (hσ j a b).ite_le_const T)
      (fun j ↦ isStronglyPredictable_magnusSigmaCoeff_cutoff ε T (hA_pred j)
        (isStronglyPredictable_predictableLeftSample fun s ↦ (hY_ad s).stronglyMeasurable) a b)
      fun j S ↦ ?_
    filter_upwards [hrb, hY_cont, hY_pi] with ω hrbω hcY hpi
    have h1 := hrbω.2.2.1 j; rw [ae_restrict_iff' measurableSet_Iic] at h1
    filter_upwards [h1.filter_mono (ae_mono Measure.restrict_le_self)] with s hs
    by_cases hsT : s ≤ T
    · simp only [σ_cut, σ_mag, hsT, predictableLeftSample_eq_of_continuous hcY s, hpi s hsT,
        and_self, ↓reduceIte]
      exact congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M a b) (hs hsT)
    · simp [σ_cut, σ_mag, hsT]
  filter_upwards [hrb, hY,
    ae_all_iff.mpr fun a : Fin d ↦ ae_all_iff.mpr fun b : Fin d ↦ hM_congr a b,
    ae_all_iff.mpr fun a : Fin d ↦ ae_all_iff.mpr fun b : Fin d ↦
      hW.stoppedProcess_multiLocalItoIntegral_indist hc (fun j ↦ hσ j a b)
        (isStoppingTime_const ℱ T)]
    with ω ⟨hrepA, hrepB, hσm, hμm⟩ hYω hcongr hstop
  refine ⟨hrepA, hrepB, hσm, hμm, fun t ht ↦ ?_⟩
  rw [hYω t ht]; congr 1
  · congr 1; exact matTimeIntegral_congr_ae
      (hμm.filter_mono (ae_mono (Measure.restrict_mono (Iic_subset_Iic.mpr ht) le_rfl)))
  · ext a b; simp only [matLocalItoIntegral_apply]
    have hs1 := hstop a b t
    rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr ht)] at hs1
    rw [hs1, show multiLocalItoIntegral hW
        (fun j s ω' ↦ if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then σ j s ω' a b else 0) t ω =
        multiLocalItoIntegral hW (fun j s ω' ↦ σ_cut j s ω' a b) t ω by
      congr 1; ext j s ω'; by_cases hs : s ≤ T
      · have hs' : (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hs
        simp only [σ_cut, hs, hs', ↓reduceIte]
      · have hs' : ¬ (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) := fun h ↦ hs (WithTop.coe_le_coe.mp h)
        simp only [σ_cut, hs, hs', ↓reduceIte, Matrix.zero_apply], hcongr a b t]

end BakerInversionSDE

end Papers.arxiv_2001_01098

end
end
