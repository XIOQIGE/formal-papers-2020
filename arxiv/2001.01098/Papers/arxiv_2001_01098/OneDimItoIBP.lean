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

public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import Papers.arxiv_2001_01098.MagnusRecursion

import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FiniteDimIto
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 1D Itô Integration-by-Parts Identities and Shared `q = 1` Magnus Helpers

This module provides the 1D Brownian Itô integration-by-parts identities and shared measure,
predictability, and algebraic `q = 1` Magnus recursion lemmas used in the explicit examples of
Kamm, Pagliarani, and Pascucci, *On the Stochastic Magnus Expansion and Its Application to SPDEs*
(`arXiv:2001.01098v5`), under standard Lean axioms:

1. **Measure, predictability, and 1D Itô drift-integral helpers**:
   `nnvolume_restrict_Iic_eq_Ioc`, `isFiniteMeasure_nnvolume_restrict_Iic`,
   `setIntegral_Iic_const`, `setIntegral_Iic_coe`, `integrableOn_Iic_of_continuous`,
   `continuous_integral_Iic_of_continuous`, `fubini_integral_Iic`,
   `locallyBrownianIntegrable_of_ae_continuous`, `isStronglyPredictable_integral_Iic`,
   `isStronglyPredictable_predictableLeftSample_real`, `ae_continuous_predictableLeftSample_real`,
   `isStronglyPredictable_deterministic_of_continuous`, `isStronglyPredictable_ite_le_Iic`,
   `ito_formula_W_integral_drift`.
2. **1D Itô integration-by-parts identities**:
   `ito_W_sq_eq`, `ito_t_dW_eq`, `ito_t_sq_dW_eq`, `ito_intW_dW_eq`, `ito_tW_dW_eq`,
   `ito_W_intW_dW_eq`, `ito_intWsq_dW_eq`.
3. **Shared `q = 1` matrix and Magnus recursion helpers**:
   `isBoundedProgMatrixProcess_const`, `progToPredMatrix_const_ae`,
   `ae_localItoIntegral_eq_on_Iic`, `ae_matLocalItoIntegral_smul_const_on_Iic`,
   `ae_matLocalItoIntegral_zero_on_Iic`, `magnusSOpPt_eq_zero_of_zero_pos_right`,
   `magnusSigmaAlg_eq_zero_of_zero_pos_right`, `magnusQAlg_eq_zero_of_zero_pos_right`,
   `ae_magnusBivTerm_eq_zero_of_B_zero`, `ae_magnusTerm_eq_biv_zero_of_B_zero`, and low-order
   `magnusSOpPt`, `magnusSigmaAlg`, `magnusQAlg`, and `magnusMuAlg` specializations.

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`):
  - Integration-by-parts reductions of iterated stochastic integrals to Lebesgue integrals in
    Section 3 (`\label{sec:ABconstant}`, `\label{subsec:Auppertriang}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-! ### 1. Measure, Predictability, and 1D Itô Helpers -/

section MeasureAndPredictability

/-- Restricting `nnvolume` to `Iic t` agrees with restricting to `Ioc 0 t`. -/
theorem nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

/-- Comapping Lebesgue `Ioc 0 (S : ℝ)` restriction along `(↑) : ℝ≥0 → ℝ` yields
`nnvolume.restrict (Ioc 0 S)`. -/
theorem comap_volume_restrict_Ioc_eq_nnvolume (S : ℝ≥0) :
    (volume.restrict (Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ) = nnvolume.restrict (Ioc 0 S) := by
  rw [NNReal.comap_volume_restrict_Ioc, nnvolume_def]

/-- `nnvolume.restrict (Iic T)` is a finite measure for every `T : ℝ≥0`. -/
theorem isFiniteMeasure_nnvolume_restrict_Iic (T : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Iic T)) :=
  ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Iic]; exact ENNReal.coe_lt_top⟩

private lemma setIntegral_Iic_nnvolume_eq_intervalIntegral {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal := by
  rw [nnvolume_restrict_Iic_eq_Ioc, intervalIntegral.integral_of_le t.coe_nonneg]
  have hmap : (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc 0 (t : ℝ)) := by
    ext S hS
    rw [Measure.map_apply NNReal.continuous_coe.measurable hS,
      Measure.restrict_apply (NNReal.continuous_coe.measurable hS),
      Measure.restrict_apply hS, nnvolume_apply]
    congr 1; ext x; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
    exact ⟨by rintro ⟨u, ⟨huS, hu0, hut⟩, rfl⟩; exact ⟨huS, NNReal.coe_pos.mpr hu0, hut⟩,
      fun ⟨hxS, hx0, hxt⟩ ↦ ⟨⟨x, hx0.le⟩, ⟨hxS, hx0, hxt⟩, rfl⟩⟩
  rw [← hmap, integral_map NNReal.continuous_coe.aemeasurable
    (f := fun x : ℝ ↦ f x.toNNReal) (hf.comp continuous_real_toNNReal).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun s ↦ by simp)

/-- Set integral of a constant `c` on `Iic t` with respect to `nnvolume`. -/
theorem setIntegral_Iic_const (c : ℝ) (t : ℝ≥0) :
    ∫ _ in Iic t, c ∂nnvolume = (t : ℝ) * c := by
  rw [setIntegral_Iic_nnvolume_eq_intervalIntegral continuous_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Set integral of `s ↦ (s : ℝ)` on `Iic t` with respect to `nnvolume`. -/
theorem setIntegral_Iic_coe (t : ℝ≥0) :
    ∫ s in Iic t, (s : ℝ) ∂nnvolume = (t : ℝ) ^ 2 / 2 := by
  rw [setIntegral_Iic_nnvolume_eq_intervalIntegral NNReal.continuous_coe]
  have heq : EqOn (fun x : ℝ ↦ (x.toNNReal : ℝ)) (fun x ↦ x) (Set.uIcc 0 (t : ℝ)) := fun x hx ↦ by
    rw [Set.uIcc_of_le t.coe_nonneg] at hx; exact Real.coe_toNNReal x hx.1
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (t : ℝ), HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := fun x _ ↦ by
    convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
  rw [intervalIntegral.integral_congr heq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable _ _)]
  ring

/-- Every continuous function `f : ℝ≥0 → ℝ` is `IntegrableOn` `Iic t` for `nnvolume`. -/
theorem integrableOn_Iic_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set fun _ hs ↦ ⟨zero_le, hs⟩

/-- Running Lebesgue integral `s ↦ ∫ u in Iic s, g u ∂nnvolume` is continuous for continuous
`g`. -/
theorem continuous_integral_Iic_of_continuous {g : ℝ≥0 → ℝ} (hg : Continuous g) :
    Continuous (fun s : ℝ≥0 ↦ ∫ u in Iic s, g u ∂nnvolume) := by
  simp_rw [setIntegral_Iic_nnvolume_eq_intervalIntegral hg]
  exact (intervalIntegral.continuous_primitive
    (fun a b ↦ (hg.comp continuous_real_toNNReal).intervalIntegrable a b) 0).comp
    NNReal.continuous_coe

/-- Integration-by-parts / Fubini identity for iterated Lebesgue integrals on `Iic t`:
`∫₀ᵗ (∫₀ˢ g(u) du) ds = t ∫₀ᵗ g(u) du - ∫₀ᵗ u g(u) du`. -/
theorem fubini_integral_Iic {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    ∫ s in Iic t, (∫ u in Iic s, g u ∂nnvolume) ∂nnvolume =
      (t : ℝ) * (∫ u in Iic t, g u ∂nnvolume) - ∫ u in Iic t, (u : ℝ) * g u ∂nnvolume := by
  let f : ℝ → ℝ := fun x ↦ g x.toNNReal
  have hf : Continuous f := hg.comp continuous_real_toNNReal
  rw [setIntegral_Iic_nnvolume_eq_intervalIntegral (continuous_integral_Iic_of_continuous hg),
    setIntegral_Iic_nnvolume_eq_intervalIntegral hg,
    setIntegral_Iic_nnvolume_eq_intervalIntegral (f := fun u : ℝ≥0 ↦ (u : ℝ) * g u)
      (NNReal.continuous_coe.mul hg)]
  have h1 : ∀ x ∈ Set.uIcc (0 : ℝ) (t : ℝ),
      (∫ u in Iic x.toNNReal, g u ∂nnvolume) = ∫ u in (0 : ℝ)..x, f u := fun x hx ↦ by
    rw [Set.uIcc_of_le t.coe_nonneg] at hx
    rw [setIntegral_Iic_nnvolume_eq_intervalIntegral hg, Real.coe_toNNReal x hx.1]
  have h2 : EqOn (fun x : ℝ ↦ (x.toNNReal : ℝ) * g x.toNNReal) (fun x : ℝ ↦ x * f x)
      (Set.uIcc 0 (t : ℝ)) := fun x hx ↦ by
    rw [Set.uIcc_of_le t.coe_nonneg] at hx; simp [f, Real.coe_toNNReal x hx.1]
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (t : ℝ),
      HasDerivAt (fun y : ℝ ↦ y * (∫ u in (0 : ℝ)..y, f u) - ∫ u in (0 : ℝ)..y, u * f u)
        (∫ u in (0 : ℝ)..x, f u) x := fun x _ ↦
    (((hasDerivAt_id x).mul (intervalIntegral.integral_hasDerivAt_right
        (hf.intervalIntegrable 0 x) (hf.stronglyMeasurableAtFilter volume (𝓝 x))
        hf.continuousAt)).sub
      (intervalIntegral.integral_hasDerivAt_right ((continuous_id.mul hf).intervalIntegrable 0 x)
        ((continuous_id.mul hf).stronglyMeasurableAtFilter volume (𝓝 x))
        (continuous_id.mul hf).continuousAt)).congr_deriv (by
          simp only [Pi.mul_apply, id_eq]; ring)
  have hint_prim : IntervalIntegrable (fun y ↦ ∫ u in (0 : ℝ)..y, f u) volume 0 (t : ℝ) :=
    (intervalIntegral.continuous_primitive
      (fun a b ↦ hf.intervalIntegrable a b) 0).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_prim]
  simp [f]

private lemma toIndepFin1 {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P) :
    IsFilteredIndepPreBrownian ℱ (fun (_ : Fin 1) ↦ W) P := by
  have hP := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [isFilteredIndepPreBrownian_iff]
  refine ⟨hP, fun _ ↦ hW.toIsPreBrownianReal, fun _ ↦ hW.adapted, fun s t hst ↦ ⟨?_, ?_⟩⟩
  · refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S sets _ ↦ ?_
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i, hi⟩
    · simp
    · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j _ ↦ Subsingleton.elim j i⟩]; simp
  · refine indep_of_indep_of_le_left (hW.indep_sub hst) ?_
    rw [show (fun ω (_ : Fin 1) ↦ W t ω - W s ω) =
        (fun (x : ℝ) (_ : Fin 1) ↦ x) ∘ (fun ω ↦ W t ω - W s ω) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_iff.mpr fun _ ↦ measurable_id).comap_le

/-- A strongly predictable real process with `P`-a.s. continuous paths is
`LocallyBrownianIntegrable`. -/
theorem locallyBrownianIntegrable_of_ae_continuous {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H) (hH_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ H s ω)) :
    LocallyBrownianIntegrable ℱ P H := by
  refine ⟨hH_pred, ?_⟩
  filter_upwards [hH_cont] with ω hcω S
  have : IsFiniteMeasure ((volume.restrict (Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) := by
    rw [comap_volume_restrict_Ioc_eq_nnvolume S, ← nnvolume_restrict_Iic_eq_Ioc]
    exact isFiniteMeasure_nnvolume_restrict_Iic S
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcω.continuousOn (s := Icc 0 S))
  refine (memLp_top_of_bound hcω.aestronglyMeasurable (max K 0) ?_).mono_exponent le_top
  rw [comap_volume_restrict_Ioc_eq_nnvolume S]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (hK s ⟨hs.1.le, hs.2⟩).trans (le_max_left K 0)

/-- The running Lebesgue integral `t ↦ ∫ s in Iic t, g s ω ∂nnvolume` of a strongly predictable
process is strongly predictable on `ℱ`. -/
theorem isStronglyPredictable_integral_Iic {g : ℝ≥0 → Ω → ℝ}
    (hg_pred : IsStronglyPredictable ℱ g) :
    IsStronglyPredictable ℱ (fun t ω ↦ ∫ s in Iic t, g s ω ∂nnvolume) := by
  rw [show (fun t ω ↦ ∫ s in Iic t, g s ω ∂nnvolume) =
      fun t ω ↦ ∫ s in Ioc 0 t, g s ω ∂nnvolume by ext t ω; rw [nnvolume_restrict_Iic_eq_Ioc]]
  exact isStronglyPredictable_integral_Ioc hg_pred

/-- `predictableLeftSample X` is strongly predictable for any `ℱ`-adapted real process `X`. -/
theorem isStronglyPredictable_predictableLeftSample_real {X : ℝ≥0 → Ω → ℝ}
    (hX : Adapted ℱ X) : IsStronglyPredictable ℱ (predictableLeftSample X) :=
  isStronglyPredictable_predictableLeftSample fun t ↦ (hX t).stronglyMeasurable

/-- `predictableLeftSample X` has `P`-a.s. continuous paths whenever `X` does. -/
theorem ae_continuous_predictableLeftSample_real {X : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ predictableLeftSample X t ω) :=
  hc.mono fun ω hcω ↦ by
    rwa [show (fun t ↦ predictableLeftSample X t ω) = fun t ↦ X t ω from
      funext fun s ↦ predictableLeftSample_eq_of_continuous hcω s]

/-- Any continuous deterministic function `φ : ℝ≥0 → ℝ` defines a strongly predictable process. -/
theorem isStronglyPredictable_deterministic_of_continuous {φ : ℝ≥0 → ℝ}
    (hφ : Continuous φ) : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ φ s) := by
  rw [show (fun s (_ : Ω) ↦ φ s) = predictableLeftSample (fun s (_ : Ω) ↦ φ s) from by
    ext s ω; exact (predictableLeftSample_eq_of_continuous (X := fun s (_ : Ω) ↦ φ s) hφ s).symm]
  exact isStronglyPredictable_predictableLeftSample fun _ ↦ stronglyMeasurable_const

/-- Truncating a strongly predictable process to `[0, T]` preserves strong predictability. -/
theorem isStronglyPredictable_ite_le_Iic {α : Type*} [TopologicalSpace α] [Zero α]
    {f : ℝ≥0 → Ω → α} (T : ℝ≥0) (hf : IsStronglyPredictable ℱ f) :
    IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ T then f s ω else 0) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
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
  rw [show Function.uncurry (fun s ω ↦ if s ≤ T then f s ω else 0) =
      ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry f) by
    ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [hs, Function.uncurry]]
  exact hf.indicator hIic

/-- Two-dimensional `C²` Itô formula specialized to `(W_t, ∫₀ᵗ g_s ds)`. -/
theorem ito_formula_W_integral_drift {W g : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hg_pred : IsStronglyPredictable ℱ g) (hg_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ g s ω))
    {F : (Fin 2 → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) :
    let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ u in Iic t, g u ω ∂nnvolume
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      F ![W t ω, V t ω] - F ![0, 0] =
        hW.localItoIntegral (fun s ω' ↦
          fderiv ℝ F ![predictableLeftSample W s ω', V s ω'] ![1, 0]) t ω +
        ∫ s in Iic t, (fderiv ℝ F ![W s ω, V s ω] ![0, g s ω] +
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ F) ![W s ω, V s ω] ![1, 0] ![1, 0]) ∂nnvolume := by
  intro V
  have hW_ind := toIndepFin1 hW
  let X : Fin 2 → ℝ≥0 → Ω → ℝ := ![predictableLeftSample W, V]
  let b : Fin 2 → ℝ≥0 → Ω → ℝ := ![0, g]
  let σ : Fin 2 → Fin 1 → ℝ≥0 → Ω → ℝ := ![fun _ _ _ ↦ 1, fun _ _ _ ↦ 0]
  have hX_pred : ∀ a : Fin 2, IsStronglyPredictable ℱ (X a) := fun a ↦ by
    fin_cases a
    · exact isStronglyPredictable_predictableLeftSample_real hW.adapted
    · exact isStronglyPredictable_integral_Iic hg_pred
  have hX_cont : ∀ a : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ X a t ω) := fun a ↦ by
    fin_cases a
    · exact ae_continuous_predictableLeftSample_real hc
    · exact hg_cont.mono fun _ hcω ↦ continuous_integral_Iic_of_continuous hcω
  have hσ : ∀ a : Fin 2, ∀ i : Fin 1, LocallyBrownianIntegrable ℱ P (σ a i) := fun a _ ↦ by
    fin_cases a <;> exact (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr
      stronglyMeasurable_const
  have hb (T : ℝ≥0) : ∀ a : Fin 2, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b a s ω) (Iic T) nnvolume := by
    intro a; fin_cases a
    · exact .of_forall fun _ ↦ integrableOn_zero
    · exact hg_cont.mono fun _ hcω ↦ integrableOn_Iic_of_continuous hcω T
  have hX_eq (T : ℝ≥0) : ∀ a : Fin 2, ∀ᵐ ω ∂P, ∀ t ≤ T,
      X a t ω = X a 0 ω + multiLocalItoIntegral hW_ind (σ a) t ω +
        ∫ s in Iic t, b a s ω ∂nnvolume := fun a ↦ by
    fin_cases a
    · filter_upwards [hc, hW.eval_zero_ae_eq_zero, hW.localItoIntegral_one_indist hc]
        with ω hcω h0 h1 t _
      change predictableLeftSample W t ω = predictableLeftSample W 0 ω +
        multiLocalItoIntegral hW_ind (fun _ _ _ ↦ (1 : ℝ)) t ω + ∫ _ in Iic t, (0 : ℝ) ∂nnvolume
      simp only [multiLocalItoIntegral_apply, Fin.sum_univ_one, integral_zero, add_zero]
      rw [predictableLeftSample_eq_of_continuous hcω t,
        predictableLeftSample_eq_of_continuous hcω 0, h0, zero_add]
      exact (h1 t).symm
    · filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t _
      have hV0 : V 0 ω = 0 := by simp [V, nnvolume_restrict_Iic_eq_Ioc]
      change V t ω = V 0 ω + multiLocalItoIntegral hW_ind (fun _ _ _ ↦ (0 : ℝ)) t ω +
        ∫ s in Iic t, g s ω ∂nnvolume
      simp only [multiLocalItoIntegral_apply, Fin.sum_univ_one]
      have hloc0 : (hW_ind.coord_isFilteredPreBrownianReal 0).localItoIntegral (fun _ _ ↦ 0) t ω =
          0 := h0 t
      rw [hV0, hloc0, add_zero, zero_add]
  have hT (n : ℕ) := hW_ind.ito_formula_contDiff_pi_predictable (fun _ ↦ hc) hF
    (T := (n : ℝ≥0)) hX_pred hX_cont hσ (hb (n : ℝ≥0)) (hX_eq (n : ℝ≥0))
  filter_upwards [ae_all_iff.mpr hT, hc, hW.eval_zero_ae_eq_zero] with ω hω hcω h0 t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hit := hω n t hn
  have hvec (s : ℝ≥0) (ω' : Ω) :
      (fun a : Fin 2 ↦ X a s ω') = ![predictableLeftSample W s ω', V s ω'] := by
    ext a; fin_cases a <;> rfl
  have hvec_c (s : ℝ≥0) : (fun a : Fin 2 ↦ X a s ω) = ![W s ω, V s ω] := by
    ext a; fin_cases a; · exact predictableLeftSample_eq_of_continuous hcω s
    · rfl
  have hvec0 : (fun a : Fin 2 ↦ X a 0 ω) = ![0, 0] := by
    ext a; fin_cases a
    · change predictableLeftSample W 0 ω = 0
      rw [predictableLeftSample_eq_of_continuous hcω 0]; exact h0
    · simp [X, V, nnvolume_restrict_Iic_eq_Ioc]
  have hσvec (s : ℝ≥0) (ω' : Ω) : (fun a : Fin 2 ↦ σ a 0 s ω') = ![1, 0] := by
    ext a; fin_cases a <;> rfl
  have hbvec (s : ℝ≥0) : (fun a : Fin 2 ↦ b a s ω) = ![0, g s ω] := by
    ext a; fin_cases a <;> rfl
  rw [hvec_c t, hvec0] at hit
  simp only [multiLocalItoIntegral_apply, Fin.sum_univ_one] at hit
  convert hit using 2
  · congr 1; ext s ω'; rw [hvec s ω', hσvec s ω']
  · exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by rw [hvec_c s, hbvec s, hσvec s ω]

end MeasureAndPredictability

/-! ### 2. 1D Itô Integration-by-Parts Identities -/

section OneDimItoIBP

private lemma ito_ibp_mul_of_drift {W g : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hg_pred : IsStronglyPredictable ℱ g) (hg_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ g s ω)) :
    hW.localItoIntegral (fun s ω ↦ ∫ u in Iic s, g u ω ∂nnvolume) ≡ᵐ[P]
      fun t ω ↦ W t ω * (∫ u in Iic t, g u ω ∂nnvolume) -
        ∫ s in Iic t, W s ω * g s ω ∂nnvolume := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let F : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1
  have hF : ContDiff ℝ 2 F := p0.contDiff.mul p1.contDiff
  have hfderiv (x v : Fin 2 → ℝ) : fderiv ℝ F x v = v 0 * x 1 + x 0 * v 1 := by
    have hd := (p0.hasFDerivAt (x := x)).mul (p1.hasFDerivAt (x := x))
    change HasFDerivAt F (p0 x • p1 + p1 x • p0) x at hd
    rw [hd.fderiv]
    simp [p0, p1]
    ring
  have hfderiv2 (x v : Fin 2 → ℝ) : fderiv ℝ (fderiv ℝ F) x v v = 2 * v 0 * v 1 := by
    let L : (Fin 2 → ℝ) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] ℝ) := p1.smulRight p0 + p0.smulRight p1
    have hEq : fderiv ℝ F = fun y ↦ L y := by ext y w; simp [hfderiv, L, p0, p1]; ring
    rw [hEq, L.hasFDerivAt.fderiv]; simp [L, p0, p1]; ring
  filter_upwards [ito_formula_W_integral_drift hW hc hg_pred hg_cont hF] with ω hω t
  have hit := hω t
  simp only [F, hfderiv, hfderiv2, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_zero,
    add_zero, zero_mul, zero_add, sub_zero] at hit
  linarith

private lemma ito_ibp_half_sq_mul_of_drift {W g : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hg_pred : IsStronglyPredictable ℱ g) (hg_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ g s ω)) :
    hW.localItoIntegral
        (fun s ω ↦ predictableLeftSample W s ω * ∫ u in Iic s, g u ω ∂nnvolume) ≡ᵐ[P]
      fun t ω ↦ (1 / 2 : ℝ) * W t ω ^ 2 * (∫ u in Iic t, g u ω ∂nnvolume) -
        (1 / 2 : ℝ) * (∫ s in Iic t, W s ω ^ 2 * g s ω ∂nnvolume) -
        (1 / 2 : ℝ) * (∫ s in Iic t, (∫ u in Iic s, g u ω ∂nnvolume) ∂nnvolume) := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let F : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * x 0 ^ 2 * x 1
  have hF : ContDiff ℝ 2 F := (contDiff_const.mul (p0.contDiff.pow 2)).mul p1.contDiff
  have hsq (x : Fin 2 → ℝ) :
      HasFDerivAt (fun y : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * y 0 ^ 2) (x 0 • p0) x := by
    have hd := ((hasDerivAt_pow 2 (p0 x)).const_mul (1 / 2 : ℝ)).comp_hasFDerivAt x
      (p0.hasFDerivAt (x := x))
    rw [show (1 / 2 : ℝ) * ((2 : ℕ) * p0 x ^ (2 - 1)) = x 0 by simp [p0]] at hd
    exact hd
  have hfderiv (x v : Fin 2 → ℝ) :
      fderiv ℝ F x v = x 0 * x 1 * v 0 + (1 / 2 : ℝ) * x 0 ^ 2 * v 1 := by
    have hd : HasFDerivAt F _ x := (hsq x).mul p1.hasFDerivAt
    rw [hd.fderiv]; simp [p0, p1]; ring
  have hfderiv2 (x v : Fin 2 → ℝ) :
      fderiv ℝ (fderiv ℝ F) x v v = x 1 * v 0 ^ 2 + 2 * x 0 * v 0 * v 1 := by
    have hEq : fderiv ℝ F = fun y ↦ (y 0 * y 1) • p0 + ((1 / 2 : ℝ) * y 0 ^ 2) • p1 := by
      ext y w; simp [hfderiv, p0, p1]
    have hdF : HasFDerivAt (fderiv ℝ F)
        ((x 0 • p1 + x 1 • p0).smulRight p0 + (x 0 • p0).smulRight p1) x := by
      rw [hEq]
      exact ((p0.hasFDerivAt.mul p1.hasFDerivAt).smul_const p0).add ((hsq x).smul_const p1)
    rw [hdF.fderiv]; simp [p0, p1]; ring
  filter_upwards [ito_formula_W_integral_drift hW hc hg_pred hg_cont hF, hc, hg_cont]
    with ω hω hcω hgcω t
  have hit := hω t
  simp only [F, hfderiv, hfderiv2, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
    add_zero, zero_add, one_pow, sub_zero] at hit
  have hadd : (∫ s in Iic t,
      ((1 / 2 : ℝ) * W s ω ^ 2 * g s ω + (1 / 2 : ℝ) * ∫ u in Iic s, g u ω ∂nnvolume) ∂nnvolume) =
      (1 / 2 : ℝ) * (∫ s in Iic t, W s ω ^ 2 * g s ω ∂nnvolume) +
        (1 / 2 : ℝ) * (∫ s in Iic t, (∫ u in Iic s, g u ω ∂nnvolume) ∂nnvolume) := by
    have h1 : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * W s ω ^ 2 * g s ω) (Iic t) nnvolume :=
      integrableOn_Iic_of_continuous ((continuous_const.mul (hcω.pow 2)).mul hgcω) t
    have h2 : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * ∫ u in Iic s, g u ω ∂nnvolume)
        (Iic t) nnvolume :=
      integrableOn_Iic_of_continuous
        (continuous_const.mul (continuous_integral_Iic_of_continuous hgcω)) t
    rw [integral_add (f := fun s ↦ (1 / 2 : ℝ) * W s ω ^ 2 * g s ω)
        (g := fun s ↦ (1 / 2 : ℝ) * ∫ u in Iic s, g u ω ∂nnvolume) h1 h2,
      show ∫ s in Iic t, (1 / 2 : ℝ) * W s ω ^ 2 * g s ω ∂nnvolume =
          (1 / 2 : ℝ) * ∫ s in Iic t, W s ω ^ 2 * g s ω ∂nnvolume by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by ring,
      integral_const_mul]
  rw [hadd] at hit
  linarith

/-- Brownian quadratic self-integral `∫₀ᵗ W_s dW_s = (W_t² - t) / 2`. -/
theorem ito_W_sq_eq {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    hW.localItoIntegral (predictableLeftSample W) ≡ᵐ[P]
      fun t ω ↦ (W t ω ^ 2 - (t : ℝ)) / 2 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  have hf : ContDiff ℝ 2 f := (contDiff_id.pow 2).div_const 2
  have hdf (x : ℝ) : deriv f x = x := by simp [f]
  have hddf (x : ℝ) : deriv (deriv f) x = 1 := by
    rw [show deriv f = fun y ↦ y from funext hdf]; simp
  have hσ : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
    (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr stronglyMeasurable_const
  have hT (n : ℕ) := hW.ito_formula_contDiff_predictable hc hf (T := (n : ℝ≥0))
    (isStronglyPredictable_predictableLeftSample_real hW.adapted)
    (ae_continuous_predictableLeftSample_real hc) hσ (.of_forall fun _ ↦ integrableOn_zero) (by
      filter_upwards [hc, hW.eval_zero_ae_eq_zero, hW.localItoIntegral_one_indist hc]
        with ω hcω h0 h1 t _
      rw [predictableLeftSample_eq_of_continuous hcω t,
        predictableLeftSample_eq_of_continuous hcω 0, h0, zero_add, integral_zero, add_zero]
      exact (h1 t).symm)
  filter_upwards [ae_all_iff.mpr hT, hc, hW.eval_zero_ae_eq_zero] with ω hω hcω h0 t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hit := hω n t hn
  simp_rw [hdf, hddf, mul_one, mul_zero, zero_add, one_pow] at hit
  rw [predictableLeftSample_eq_of_continuous hcω t, predictableLeftSample_eq_of_continuous hcω 0,
    h0, setIntegral_Iic_const] at hit
  dsimp only [f] at hit; linarith

/-- Stochastic integration by parts `∫₀ᵗ s dW_s = t W_t - ∫₀ᵗ W_s ds`. -/
theorem ito_t_dW_eq {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    hW.localItoIntegral (fun (s : ℝ≥0) _ ↦ (s : ℝ)) ≡ᵐ[P]
      fun t ω ↦ (t : ℝ) * W t ω - ∫ s in Iic t, W s ω ∂nnvolume := by
  have h := ito_ibp_mul_of_drift hW hc (g := fun _ _ ↦ (1 : ℝ))
    stronglyMeasurable_const (.of_forall fun _ ↦ continuous_const)
  have hV (s : ℝ≥0) : ∫ _ in Iic s, (1 : ℝ) ∂nnvolume = (s : ℝ) := by
    rw [setIntegral_Iic_const, mul_one]
  rw [show (fun s (_ : Ω) ↦ ∫ _ in Iic s, (1 : ℝ) ∂nnvolume) = fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)
    by ext (s : ℝ≥0) _; exact hV s] at h
  filter_upwards [h] with ω hω t
  have hr := hω t; rw [hV t] at hr; simp only [mul_one] at hr; linarith

/-- Stochastic integration by parts `∫₀ᵗ s² dW_s = t² W_t - 2 ∫₀ᵗ s W_s ds`. -/
theorem ito_t_sq_dW_eq {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    hW.localItoIntegral (fun (s : ℝ≥0) _ ↦ (s : ℝ) ^ 2) ≡ᵐ[P]
      fun t ω ↦ (t : ℝ) ^ 2 * W t ω - 2 * ∫ s in Iic t, (s : ℝ) * W s ω ∂nnvolume := by
  have h := ito_ibp_mul_of_drift hW hc (g := fun (s : ℝ≥0) (_ : Ω) ↦ 2 * (s : ℝ))
    (isStronglyPredictable_deterministic_of_continuous (continuous_const.mul NNReal.continuous_coe))
    (.of_forall fun _ ↦ continuous_const.mul NNReal.continuous_coe)
  have hV (s : ℝ≥0) : ∫ u in Iic s, 2 * (u : ℝ) ∂nnvolume = (s : ℝ) ^ 2 := by
    rw [integral_const_mul, setIntegral_Iic_coe]; ring
  rw [show (fun s (_ : Ω) ↦ ∫ u in Iic s, 2 * (u : ℝ) ∂nnvolume) =
      fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ) ^ 2 by ext (s : ℝ≥0) _; exact hV s] at h
  filter_upwards [h] with ω hω t
  have hr := hω t; rw [hV t] at hr
  have hmul_eq : ∫ s in Iic t, W s ω * (2 * (s : ℝ)) ∂nnvolume =
      2 * ∫ s in Iic t, (s : ℝ) * W s ω ∂nnvolume := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by ring
  rw [hmul_eq] at hr
  linarith

/-- Stochastic integration by parts `∫₀ᵗ (∫₀ˢ W_u du) dW_s = W_t ∫₀ᵗ W_u du - ∫₀ᵗ W_u² du`. -/
theorem ito_intW_dW_eq {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    hW.localItoIntegral (fun s ω ↦ ∫ u in Iic s, predictableLeftSample W u ω ∂nnvolume) ≡ᵐ[P]
      fun t ω ↦ W t ω * (∫ u in Iic t, W u ω ∂nnvolume) - ∫ u in Iic t, W u ω ^ 2 ∂nnvolume := by
  filter_upwards [ito_ibp_mul_of_drift hW hc
      (isStronglyPredictable_predictableLeftSample_real hW.adapted)
      (ae_continuous_predictableLeftSample_real hc), hc] with ω hω hcω t
  have h1 : ∫ u in Iic t, predictableLeftSample W u ω ∂nnvolume = ∫ u in Iic t, W u ω ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Iic fun u _ ↦ predictableLeftSample_eq_of_continuous hcω u
  have h2 : ∫ s in Iic t, W s ω * predictableLeftSample W s ω ∂nnvolume =
      ∫ u in Iic t, W u ω ^ 2 ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Iic fun u _ ↦ by
      rw [predictableLeftSample_eq_of_continuous hcω u, sq]
  rw [hω t, h1, h2]

/-- Stochastic integration by parts
`∫₀ᵗ s W_s dW_s = (1 / 2) t W_t² - (1 / 2) ∫₀ᵗ W_s² ds - (1 / 4) t²`. -/
theorem ito_tW_dW_eq {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    hW.localItoIntegral (fun s ω ↦ (s : ℝ) * predictableLeftSample W s ω) ≡ᵐ[P]
      fun t ω ↦ (1 / 2 : ℝ) * (t : ℝ) * W t ω ^ 2 -
        (1 / 2 : ℝ) * (∫ s in Iic t, W s ω ^ 2 ∂nnvolume) - (1 / 4 : ℝ) * (t : ℝ) ^ 2 := by
  have h := ito_ibp_half_sq_mul_of_drift hW hc (g := fun _ _ ↦ (1 : ℝ))
    stronglyMeasurable_const (.of_forall fun _ ↦ continuous_const)
  have hV (s : ℝ≥0) : ∫ _ in Iic s, (1 : ℝ) ∂nnvolume = (s : ℝ) := by
    rw [setIntegral_Iic_const, mul_one]
  rw [show (fun (s : ℝ≥0) ω ↦ predictableLeftSample W s ω * ∫ _ in Iic s, (1 : ℝ) ∂nnvolume) =
      fun (s : ℝ≥0) ω ↦ (s : ℝ) * predictableLeftSample W s ω by
    ext (s : ℝ≥0) ω; rw [hV s, mul_comm]] at h
  filter_upwards [h] with ω hω t
  have hr := hω t; simp_rw [hV, mul_one, setIntegral_Iic_coe] at hr; linarith

/-- Stochastic integration by parts
`∫₀ᵗ W_s (∫₀ˢ W_u du) dW_s = (1/2) W_t² ∫₀ᵗ W_u du - (1/2) ∫₀ᵗ W_u³ du`
`- (1/2) (t ∫₀ᵗ W_u du - ∫₀ᵗ u W_u du)`. -/
theorem ito_W_intW_dW_eq {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    hW.localItoIntegral
        (fun s ω ↦ predictableLeftSample W s ω *
          ∫ u in Iic s, predictableLeftSample W u ω ∂nnvolume) ≡ᵐ[P]
      fun t ω ↦ (1 / 2 : ℝ) * W t ω ^ 2 * (∫ u in Iic t, W u ω ∂nnvolume) -
        (1 / 2 : ℝ) * (∫ u in Iic t, W u ω ^ 3 ∂nnvolume) -
        (1 / 2 : ℝ) * ((t : ℝ) * (∫ u in Iic t, W u ω ∂nnvolume) -
          ∫ u in Iic t, (u : ℝ) * W u ω ∂nnvolume) := by
  filter_upwards [ito_ibp_half_sq_mul_of_drift hW hc
      (isStronglyPredictable_predictableLeftSample_real hW.adapted)
      (ae_continuous_predictableLeftSample_real hc), hc] with ω hω hcω t
  have h1 (s : ℝ≥0) : ∫ u in Iic s, predictableLeftSample W u ω ∂nnvolume =
      ∫ u in Iic s, W u ω ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Iic fun u _ ↦ predictableLeftSample_eq_of_continuous hcω u
  have h2 : ∫ s in Iic t, W s ω ^ 2 * predictableLeftSample W s ω ∂nnvolume =
      ∫ u in Iic t, W u ω ^ 3 ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Iic fun u _ ↦ by
      rw [predictableLeftSample_eq_of_continuous hcω u]; ring
  rw [hω t, h1 t, h2, show ∫ s in Iic t, (∫ u in Iic s, predictableLeftSample W u ω ∂nnvolume)
      ∂nnvolume = (t : ℝ) * (∫ u in Iic t, W u ω ∂nnvolume) -
        ∫ u in Iic t, (u : ℝ) * W u ω ∂nnvolume by simp_rw [h1]; exact fubini_integral_Iic hcω t]

/-- Stochastic integration by parts
`∫₀ᵗ (∫₀ˢ W_u² du) dW_s = W_t ∫₀ᵗ W_u² du - ∫₀ᵗ W_u³ du`. -/
theorem ito_intWsq_dW_eq {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    hW.localItoIntegral
        (fun s ω ↦ ∫ u in Iic s, predictableLeftSample W u ω ^ 2 ∂nnvolume) ≡ᵐ[P]
      fun t ω ↦ W t ω * (∫ u in Iic t, W u ω ^ 2 ∂nnvolume) -
        ∫ u in Iic t, W u ω ^ 3 ∂nnvolume := by
  have hpred2 : IsStronglyPredictable ℱ (fun s ω ↦ predictableLeftSample W s ω ^ 2) := by
    change StronglyMeasurable[ℱ.predictable] _
    exact (isStronglyPredictable_predictableLeftSample_real hW.adapted).pow 2
  filter_upwards [ito_ibp_mul_of_drift hW hc hpred2
      ((ae_continuous_predictableLeftSample_real hc).mono fun _ h ↦ h.pow 2), hc] with ω hω hcω t
  have h1 : ∫ u in Iic t, predictableLeftSample W u ω ^ 2 ∂nnvolume =
      ∫ u in Iic t, W u ω ^ 2 ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Iic fun u _ ↦ by
      rw [predictableLeftSample_eq_of_continuous hcω u]
  have h2 : ∫ s in Iic t, W s ω * predictableLeftSample W s ω ^ 2 ∂nnvolume =
      ∫ u in Iic t, W u ω ^ 3 ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Iic fun u _ ↦ by
      rw [predictableLeftSample_eq_of_continuous hcω u]; ring
  rw [hω t, h1, h2]

end OneDimItoIBP

/-! ### 3. Shared Algebraic and Stochastic-Integral Helpers for `q = 1` Magnus Computations -/

section SharedMagnusHelpers

/-- Any constant matrix `M` defines a bounded progressively measurable matrix process on
`[0, T]`. -/
theorem isBoundedProgMatrixProcess_const [SFinite P] {d : ℕ} (T : ℝ≥0)
    (M : Matrix (Fin d) (Fin d) ℝ) : IsBoundedProgMatrixProcess ℱ P T (fun _ _ ↦ M) :=
  (IsBoundedProgMatrixProcess.of_forall_le (ℱ := ℱ) (P := P) (T := T)
    (fun _ ↦ measurable_const) (K := Matrix.matrixFrobNorm M) fun _ _ _ ↦ le_rfl).1

/-- For a constant matrix `M`, `progToPredMatrix ℱ (fun _ _ ↦ M)` equals `M` `nnvolume`-a.e. -/
theorem progToPredMatrix_const_ae {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (ω : Ω) :
    (fun s ↦ progToPredMatrix ℱ (fun _ _ ↦ M) s ω) =ᵐ[nnvolume] fun _ ↦ M :=
  progToPredMatrix_ae_eq_time (ℱ := ℱ) (M := fun _ _ ↦ M) (fun _ ↦ measurable_const) ω

/-- Two localized Itô integrals agree simultaneously on `[0, T]` `P`-a.s. if their integrands
agree `nnvolume`-a.e. on `Iic T` `P`-a.s. -/
theorem ae_localItoIntegral_eq_on_Iic {W H G : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (hH : LocallyBrownianIntegrable ℱ P H) (hG : LocallyBrownianIntegrable ℱ P G)
    (heq : ∀ᵐ ω ∂P, ∀ᵐ s ∂nnvolume.restrict (Iic T), H s ω = G s ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, hW.localItoIntegral H t ω = hW.localItoIntegral G t ω := by
  let τ : Ω → WithTop ℝ≥0 := fun _ ↦ (T : WithTop ℝ≥0)
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_const ℱ T
  have hcongr := hW.localItoIntegral_congr_indist hc (hH.ite_le hτ)
    (hG.ite_le hτ).isStronglyPredictable fun _ ↦ by
      filter_upwards [heq] with ω hω
      rw [ae_restrict_iff' measurableSet_Iic] at hω
      filter_upwards [hω.filter_mono (ae_mono Measure.restrict_le_self)] with s hs
      by_cases hsT : (s : WithTop ℝ≥0) ≤ τ ω
      · simp only [hsT, ↓reduceIte]
        exact hs ((WithTop.coe_le_coe (a := T) (b := s)).mp hsT)
      · simp only [hsT, ↓reduceIte]
  filter_upwards [hW.stoppedProcess_localItoIntegral_indist hc hH hτ,
    hW.stoppedProcess_localItoIntegral_indist hc hG hτ, hcongr] with ω h1 h2 h3 t ht
  have hle : (t : WithTop ℝ≥0) ≤ τ ω := WithTop.coe_le_coe.mpr ht
  have e1 := h1 t; have e2 := h2 t
  simp only [stoppedProcess_eq_of_le hle] at e1 e2
  rw [e1, h3 t, ← e2]

/-- For `q = 1`, `matLocalItoIntegral hW σ` reduces on `[0, T]` to a scalar `localItoIntegral`
times `M` whenever `σ 0 s ω = f s ω • M` `nnvolume`-a.e. on `Iic T`. -/
theorem ae_matLocalItoIntegral_smul_const_on_Iic {d : ℕ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    {σ : Fin 1 → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hσ : ∀ a b, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ 0 s ω a b))
    {f : ℝ≥0 → Ω → ℝ} (hf : LocallyBrownianIntegrable ℱ P f) (M : Matrix (Fin d) (Fin d) ℝ)
    (heq : ∀ᵐ ω ∂P, ∀ᵐ s ∂nnvolume.restrict (Iic T), σ 0 s ω = f s ω • M) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      matLocalItoIntegral hW σ t ω =
        ((hW.coord_isFilteredPreBrownianReal 0).localItoIntegral f t ω) • M := by
  let hW0 := hW.coord_isFilteredPreBrownianReal 0
  have hmul (a b : Fin d) := hW0.localItoIntegral_const_mul_indist (hc 0) (M a b) hf
  have hcongr (a b : Fin d) := ae_localItoIntegral_eq_on_Iic hW0 (hc 0) T (hσ a b)
    (hf.const_mul (M a b)) (heq.mono fun _ hω ↦ hω.mono fun _ hs ↦ by
      rw [hs, Matrix.smul_apply, smul_eq_mul, mul_comm])
  filter_upwards [ae_all_iff.mpr fun a : Fin d ↦ ae_all_iff.mpr fun b : Fin d ↦ hmul a b,
    ae_all_iff.mpr fun a : Fin d ↦ ae_all_iff.mpr fun b : Fin d ↦ hcongr a b] with ω hm hc' t ht
  ext a b
  simp only [matLocalItoIntegral_apply, multiLocalItoIntegral_apply, Fin.sum_univ_one,
    Matrix.smul_apply, smul_eq_mul]
  rw [hc' a b t ht, hm a b t, mul_comm]

/-- For `q = 1`, `matLocalItoIntegral hW σ` vanishes on `[0, T]` whenever `σ 0 = 0`
`nnvolume`-a.e. on `Iic T`. -/
theorem ae_matLocalItoIntegral_zero_on_Iic {d : ℕ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    {σ : Fin 1 → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hσ : ∀ a b, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ 0 s ω a b))
    (heq : ∀ᵐ ω ∂P, ∀ᵐ s ∂nnvolume.restrict (Iic T), σ 0 s ω = 0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, matLocalItoIntegral hW σ t ω = 0 := by
  have h0 : LocallyBrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr stronglyMeasurable_const
  filter_upwards [ae_matLocalItoIntegral_smul_const_on_Iic hW hc T hσ h0
      (0 : Matrix (Fin d) (Fin d) ℝ)
      (heq.mono fun _ hω ↦ hω.mono fun _ hs ↦ by simp [hs])] with ω hω t ht
  simpa using hω t ht

/-- `magnusSOpPt Y p₁ p₂ i M = 0` when `1 ≤ p₂` and `Y j k = 0` for `1 ≤ k`, `j + k ≤ p₁ + p₂`. -/
theorem magnusSOpPt_eq_zero_of_zero_pos_right {d : ℕ}
    {Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ} {p₁ p₂ : ℕ} (hp₂ : 1 ≤ p₂)
    (hY : ∀ j k, 1 ≤ k → j + k ≤ p₁ + p₂ → Y j k = 0) (i : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    magnusSOpPt Y p₁ p₂ i M = 0 := by
  induction i generalizing p₁ p₂ with
  | zero => simp [magnusSOpPt_zero, show p₂ ≠ 0 by omega]
  | succ i ih =>
    rw [magnusSOpPt_succ]
    refine Finset.sum_eq_zero fun j₁ hj₁ ↦ Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
    rw [Finset.mem_range] at hj₁ hk₁; split_ifs with h0
    · rfl
    · by_cases hk : 1 ≤ k₁
      · rw [hY j₁ k₁ hk (by omega), adOp_apply, matComm_zero_left]
      · rw [ih (by omega) (fun j k h1 h2 ↦ hY j k h1 (by omega)), map_zero]

/-- `magnusSigmaAlg Y A_pt a b j = 0` when `1 ≤ b` and `Y j k = 0` for `1 ≤ k`, `j + k < a + b`. -/
theorem magnusSigmaAlg_eq_zero_of_zero_pos_right {d q : ℕ}
    {Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ} (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ)
    {a b : ℕ} (hb : 1 ≤ b) (hY : ∀ j k, 1 ≤ k → j + k < a + b → Y j k = 0) (j : Fin q) :
    magnusSigmaAlg Y A_pt a b j = 0 := by
  rw [magnusSigmaAlg_def]; split_ifs with ha
  · rfl
  · exact Finset.sum_eq_zero fun i _ ↦ by
      rw [magnusSOpPt_eq_zero_of_zero_pos_right hb (fun j' k' h1 h2 ↦ hY j' k' h1 (by omega)),
        smul_zero]

/-- `magnusQAlg Y A_pt q₁ q₂ j = 0` when `1 ≤ q₂` and `Y j k = 0` for `1 ≤ k`,
`j + k ≤ q₁ + q₂ - 2`. -/
theorem magnusQAlg_eq_zero_of_zero_pos_right {d q : ℕ}
    {Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ} (A_pt : Fin q → Matrix (Fin d) (Fin d) ℝ)
    {q₁ q₂ : ℕ} (hq₂ : 1 ≤ q₂) (hY : ∀ j k, 1 ≤ k → j + k ≤ q₁ + q₂ - 2 → Y j k = 0)
    (j : Fin q) : magnusQAlg Y A_pt q₁ q₂ j = 0 := by
  rw [magnusQAlg_def]
  refine Finset.sum_eq_zero fun i₁ hi₁ ↦ Finset.sum_eq_zero fun i₂ hi₂ ↦
    Finset.sum_eq_zero fun h₁ hh₁ ↦ Finset.sum_eq_zero fun h₂ hh₂ ↦
      Finset.sum_eq_zero fun p₁ hp₁ ↦ Finset.sum_eq_zero fun p₂ hp₂ ↦
        Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun m₂ _ ↦ ?_
  rw [Finset.mem_Icc] at hi₁ hh₁; rw [Finset.mem_range] at hi₂ hh₂ hp₁ hp₂
  by_cases hp : 1 ≤ p₂
  · rw [magnusSOpPt_eq_zero_of_zero_pos_right hp (fun j' k' h1 h2 ↦ hY j' k' h1 (by omega)),
      magnusSOpPt_eq_zero_of_zero_pos_right hp (fun j' k' h1 h2 ↦ hY j' k' h1 (by omega))]; simp
  · by_cases hrem : 1 ≤ q₂ - i₂ - p₂
    · rw [magnusSOpPt_eq_zero_of_zero_pos_right hrem (fun j' k' h1 h2 ↦ hY j' k' h1 (by omega)),
        magnusSOpPt_eq_zero_of_zero_pos_right hrem (fun j' k' h1 h2 ↦ hY j' k' h1 (by omega))]; simp
    · by_cases hh : 1 ≤ h₂
      · rw [magnusSigmaAlg_eq_zero_of_zero_pos_right A_pt hh
          (fun j' k' h1 h2 ↦ hY j' k' h1 (by omega))]; simp
      · rw [magnusSigmaAlg_eq_zero_of_zero_pos_right A_pt (by omega : 1 ≤ i₂ - h₂)
          (fun j' k' h1 h2 ↦ hY j' k' h1 (by omega))]; simp

/-- When `B ≡ 0` and `q = 1`, all bivariate Magnus terms `magnusBivTerm hW T A 0 a b` with
`1 ≤ b` vanish simultaneously on `[0, T]` `P`-a.s. -/
theorem ae_magnusBivTerm_eq_zero_of_B_zero {d : ℕ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    {A : Fin 1 → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j)) :
    ∀ n a b, a + b = n → 1 ≤ b →
      ∀ᵐ ω ∂P, ∀ t ≤ T, magnusBivTerm hW T A 0 a b t ω = 0 := by
  have := hW.isProbabilityMeasure
  have hB0 : IsBoundedProgMatrixProcess ℱ P T (0 : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :=
    isBoundedProgMatrixProcess_const T 0
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro a b hab hb
    have hih : ∀ᵐ ω ∂P, ∀ j' k', 1 ≤ k' → j' + k' < a + b → ∀ s ≤ T,
        magnusBivTerm hW T A 0 j' k' s ω = 0 := by
      filter_upwards [ae_all_iff.mpr fun j' : ℕ ↦ ae_all_iff.mpr fun k' : ℕ ↦
          ae_all_iff.mpr fun hk' : 1 ≤ k' ↦ ae_all_iff.mpr fun hlt : j' + k' < a + b ↦
            ih (j' + k') (by omega) j' k' rfl hk'] with ω hω j' k' hk' hlt s hs
      exact hω j' k' hk' hlt s hs
    have hσ0 := ae_matLocalItoIntegral_zero_on_Iic hW hc T
      (locallyBrownianIntegrable_magnusSigmaProc hW hc T hA hB0 a b 0) (by
        filter_upwards [hih, ae_all_iff.mpr fun j' ↦ ae_all_iff.mpr fun k' ↦
          ae_continuous_magnusBivTerm hW hc T hA hB0 j' k'] with ω hω hcω
        filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
        rw [magnusSigmaProc_def, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp hs) h]
        refine magnusSigmaAlg_eq_zero_of_zero_pos_right
          (Y := fun j' k' ↦ predictableLeftSample (magnusBivTerm hW T A 0 j' k') s ω)
          (fun j' ↦ progToPredMatrix ℱ (A j') s ω) (a := a) hb (fun j' k' hk' hlt ↦ ?_) 0
        rw [predictableLeftSample_eq_of_continuous (hcω j' k') s]; exact hω j' k' hk' hlt s hs)
    filter_upwards [hih, hσ0] with ω hω hMω t ht
    rw [magnusBivTerm_eq hW T A 0 (by omega), magnusBivTerm_eq_on_Iic hW T A 0 a b ht, hMω t ht,
      add_zero, matTimeIntegral_congr_ae (M₂ := 0) ((ae_restrict_mem measurableSet_Iic).mono
        fun s hs ↦ ?_), matTimeIntegral_zero]
    rw [magnusMuAlg_def]; dsimp only [Pi.zero_apply]
    let Ys : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ := fun j' k' ↦ magnusBivTerm hW T A 0 j' k' s ω
    let As : Fin 1 → Matrix (Fin d) (Fin d) ℝ := fun j' ↦ A j' s ω
    have h1 : (if b = 0 then (0 : Matrix (Fin d) (Fin d) ℝ) else ∑ i ∈ Finset.range (a + b),
        ((bernoulli i : ℝ) / (i.factorial : ℝ)) • magnusSOpPt Ys a (b - 1) i 0) = 0 := by
      split_ifs <;> simp
    have h2 : (if a < 2 then (0 : Matrix (Fin d) (Fin d) ℝ) else (2⁻¹ : ℝ) • ∑ j : Fin 1,
        ∑ i ∈ Finset.range (a + b - 1), ((bernoulli i : ℝ) / (i.factorial : ℝ)) •
          ∑ q₁ ∈ Finset.Icc 2 a, ∑ q₂ ∈ Finset.range (b + 1),
            magnusSOpPt Ys (a - q₁) (b - q₂) i (magnusQAlg Ys As q₁ q₂ j)) = 0 := by
      split_ifs with ha
      · rfl
      · refine smul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦
            smul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun q₁ hq₁ ↦
              Finset.sum_eq_zero fun q₂ hq₂ ↦ ?_))))
        rw [Finset.mem_Icc] at hq₁; rw [Finset.mem_range] at hq₂
        by_cases hq2 : 1 ≤ q₂
        · rw [magnusQAlg_eq_zero_of_zero_pos_right (q₁ := q₁) As hq2
            (fun j' k' h1 h2 ↦ hω j' k' h1 (by omega) s (hs.trans ht)), magnusSOpPt_zero_right]
        · exact magnusSOpPt_eq_zero_of_zero_pos_right (p₁ := a - q₁) (by omega)
            (fun j' k' h1 h2 ↦ hω j' k' h1 (by omega) s (hs.trans ht)) _ _
    rw [h1, h2, sub_self]

/-- When `B ≡ 0` and `q = 1`, `magnusTerm hW T A 0 n` reduces on `[0, T]` to
`magnusBivTerm hW T A 0 n 0`. -/
theorem ae_magnusTerm_eq_biv_zero_of_B_zero {d : ℕ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    {A : Fin 1 → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j)) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, magnusTerm hW T A 0 n t ω = magnusBivTerm hW T A 0 n 0 t ω := by
  filter_upwards [ae_all_iff.mpr fun r : ℕ ↦ ae_all_iff.mpr fun hr : r < n ↦
      ae_magnusBivTerm_eq_zero_of_B_zero hW hc T hA n r (n - r) (by omega) (by omega)]
    with ω hω t ht
  rw [magnusTerm_def, Finset.sum_eq_single n]
  · simp
  · intro r hr hne; exact hω r (by have := Finset.mem_range.mp hr; omega) t ht
  · intro hn; exact (hn (Finset.mem_range.mpr (by omega))).elim

/-- Explicit evaluation of `magnusSOpPt Y 1 0 1 M`. -/
theorem magnusSOpPt_one_zero_eq {d : ℕ} (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : magnusSOpPt Y 1 0 1 M = matComm (Y 1 0) M := by
  rw [magnusSOpPt_succ]; simp [Finset.sum_range_succ]

/-- Explicit evaluation of `magnusSOpPt Y 0 1 1 M`. -/
theorem magnusSOpPt_zero_one_eq {d : ℕ} (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : magnusSOpPt Y 0 1 1 M = matComm (Y 0 1) M := by
  rw [magnusSOpPt_succ]; simp [Finset.sum_range_succ]

/-- Explicit evaluation of `magnusSOpPt Y 2 0 1 M`. -/
theorem magnusSOpPt_two_zero_one {d : ℕ} (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : magnusSOpPt Y 2 0 1 M = matComm (Y 2 0) M := by
  rw [magnusSOpPt_succ]; simp [Finset.sum_range_succ]

/-- Explicit evaluation of `magnusSOpPt Y 1 1 1 M`. -/
theorem magnusSOpPt_one_one_one {d : ℕ} (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : magnusSOpPt Y 1 1 1 M = matComm (Y 1 1) M := by
  rw [magnusSOpPt_succ]; simp [Finset.sum_range_succ]

/-- Explicit evaluation of `magnusSOpPt Y 0 2 1 M`. -/
theorem magnusSOpPt_zero_two_one {d : ℕ} (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : magnusSOpPt Y 0 2 1 M = matComm (Y 0 2) M := by
  rw [magnusSOpPt_succ]; simp [Finset.sum_range_succ]

/-- Explicit evaluation of `magnusSOpPt Y 2 0 2 M`. -/
theorem magnusSOpPt_two_zero_two {d : ℕ} (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    magnusSOpPt Y 2 0 2 M = matComm (Y 1 0) (matComm (Y 1 0) M) := by
  rw [magnusSOpPt_succ]
  simp [Finset.sum_range_succ, magnusSOpPt_one_zero_eq, magnusSOpPt_eq_zero_of_lt]

/-- Explicit evaluation of `magnusSOpPt Y 1 1 2 M`. -/
theorem magnusSOpPt_one_one_two {d : ℕ} (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    magnusSOpPt Y 1 1 2 M =
      matComm (Y 0 1) (matComm (Y 1 0) M) + matComm (Y 1 0) (matComm (Y 0 1) M) := by
  rw [magnusSOpPt_succ]
  simp [Finset.sum_range_succ, magnusSOpPt_one_zero_eq, magnusSOpPt_zero_one_eq,
    magnusSOpPt_eq_zero_of_lt]

/-- Explicit evaluation of `magnusSOpPt Y 0 2 2 M`. -/
theorem magnusSOpPt_zero_two_two {d : ℕ} (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    magnusSOpPt Y 0 2 2 M = matComm (Y 0 1) (matComm (Y 0 1) M) := by
  rw [magnusSOpPt_succ]
  simp [Finset.sum_range_succ, magnusSOpPt_zero_one_eq, magnusSOpPt_eq_zero_of_lt]

/-- Explicit evaluation of `magnusSigmaAlg Y A_pt 1 0 0`. -/
theorem magnusSigmaAlg_one_zero {d : ℕ} (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin 1 → Matrix (Fin d) (Fin d) ℝ) : magnusSigmaAlg Y A_pt 1 0 0 = A_pt 0 := by
  simp [magnusSigmaAlg_def, bernoulli_zero]

/-- Explicit evaluation of `magnusSigmaAlg Y A_pt 2 0 0`. -/
theorem magnusSigmaAlg_two_zero_eq {d : ℕ} (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin 1 → Matrix (Fin d) (Fin d) ℝ) :
    magnusSigmaAlg Y A_pt 2 0 0 = -(2⁻¹ : ℝ) • matComm (Y 1 0) (A_pt 0) := by
  rw [magnusSigmaAlg_of_pos Y A_pt (by omega) 0 0]
  simp only [show (2 + 0 : ℕ) = 2 from rfl, show (2 - 1 : ℕ) = 1 from rfl, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, magnusSOpPt_zero, magnusSOpPt_one_zero_eq, bernoulli_zero,
    bernoulli_one, Rat.cast_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one,
    one_smul]
  ext a b; simp [matComm_def]; ring

/-- Explicit evaluation of `magnusSigmaAlg Y A_pt 1 1 0`. -/
theorem magnusSigmaAlg_one_one_eq {d : ℕ} (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin 1 → Matrix (Fin d) (Fin d) ℝ) :
    magnusSigmaAlg Y A_pt 1 1 0 = -(2⁻¹ : ℝ) • matComm (Y 0 1) (A_pt 0) := by
  rw [magnusSigmaAlg_of_pos Y A_pt (by omega) 1 0]
  simp only [show (1 + 1 : ℕ) = 2 from rfl, Nat.sub_self, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, magnusSOpPt_zero, magnusSOpPt_zero_one_eq, bernoulli_zero,
    bernoulli_one, Rat.cast_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one,
    one_smul]
  ext a b; simp [matComm_def]; ring

/-- Explicit evaluation of `magnusSigmaAlg Y A_pt 3 0 0`. -/
theorem magnusSigmaAlg_three_zero_eq {d : ℕ} (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin 1 → Matrix (Fin d) (Fin d) ℝ) :
    magnusSigmaAlg Y A_pt 3 0 0 =
      -(2⁻¹ : ℝ) • matComm (Y 2 0) (A_pt 0) +
        (12⁻¹ : ℝ) • matComm (Y 1 0) (matComm (Y 1 0) (A_pt 0)) := by
  rw [magnusSigmaAlg_of_pos Y A_pt (by omega) 0 0]
  simp only [show (3 + 0 : ℕ) = 3 from rfl, show (3 - 1 : ℕ) = 2 from rfl, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, magnusSOpPt_zero, magnusSOpPt_two_zero_one,
    magnusSOpPt_two_zero_two, bernoulli_zero, bernoulli_one, bernoulli_two, Rat.cast_one,
    Rat.cast_inv, Rat.cast_ofNat, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, div_one, one_smul]
  ext a b; simp [matComm_def]; ring

/-- Explicit evaluation of `magnusSigmaAlg Y A_pt 2 1 0`. -/
theorem magnusSigmaAlg_two_one_eq {d : ℕ} (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin 1 → Matrix (Fin d) (Fin d) ℝ) :
    magnusSigmaAlg Y A_pt 2 1 0 =
      -(2⁻¹ : ℝ) • matComm (Y 1 1) (A_pt 0) +
        (12⁻¹ : ℝ) • (matComm (Y 0 1) (matComm (Y 1 0) (A_pt 0)) +
          matComm (Y 1 0) (matComm (Y 0 1) (A_pt 0))) := by
  rw [magnusSigmaAlg_of_pos Y A_pt (by omega) 1 0]
  simp only [show (2 + 1 : ℕ) = 3 from rfl, show (2 - 1 : ℕ) = 1 from rfl, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, magnusSOpPt_zero, magnusSOpPt_one_one_one,
    magnusSOpPt_one_one_two, bernoulli_zero, bernoulli_one, bernoulli_two, Rat.cast_one,
    Rat.cast_inv, Rat.cast_ofNat, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, div_one, one_smul]
  ext a b; simp [matComm_def]; ring

/-- Explicit evaluation of `magnusSigmaAlg Y A_pt 1 2 0`. -/
theorem magnusSigmaAlg_one_two_eq {d : ℕ} (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin 1 → Matrix (Fin d) (Fin d) ℝ) :
    magnusSigmaAlg Y A_pt 1 2 0 =
      -(2⁻¹ : ℝ) • matComm (Y 0 2) (A_pt 0) +
        (12⁻¹ : ℝ) • matComm (Y 0 1) (matComm (Y 0 1) (A_pt 0)) := by
  rw [magnusSigmaAlg_of_pos Y A_pt (by omega) 2 0]
  simp only [show (1 + 2 : ℕ) = 3 from rfl, Nat.sub_self, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, magnusSOpPt_zero, magnusSOpPt_zero_two_one,
    magnusSOpPt_zero_two_two, bernoulli_zero, bernoulli_one, bernoulli_two, Rat.cast_one,
    Rat.cast_inv, Rat.cast_ofNat, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, div_one, one_smul]
  ext a b; simp [matComm_def]; ring

/-- Explicit evaluation of `magnusQAlg Y A_pt 2 0 0`. -/
theorem magnusQAlg_two_zero_eq {d : ℕ} (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin 1 → Matrix (Fin d) (Fin d) ℝ) : magnusQAlg Y A_pt 2 0 0 = A_pt 0 ^ 2 := by
  rw [magnusQAlg_def]
  simp [magnusSigmaAlg_one_zero, sq]

/-- Explicit evaluation of `magnusQAlg Y A_pt 2 1 0`. -/
theorem magnusQAlg_two_one_eq {d : ℕ} (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin 1 → Matrix (Fin d) (Fin d) ℝ) :
    magnusQAlg Y A_pt 2 1 0 = (6⁻¹ : ℝ) • matComm (A_pt 0) (matComm (Y 0 1) (A_pt 0)) := by
  rw [magnusQAlg_def]
  simp only [Finset.Icc_self, show (2 - 1 : ℕ) = 1 from rfl, Finset.sum_singleton, Nat.sub_self,
    Nat.sub_zero, Finset.range_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    magnusSOpPt_zero, magnusSOpPt_zero_one_eq, magnusSigmaAlg_one_zero, magnusSigmaAlg_one_one_eq,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_ne_zero, and_false, and_self,
    ↓reduceIte, smul_zero, zero_mul, mul_zero, add_zero, matComm_zero_left, matComm_zero_right]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matComm_def,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
  ring

/-- Explicit evaluation of `magnusQAlg Y A_pt 3 0 0`. -/
theorem magnusQAlg_three_zero_eq {d : ℕ} (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin 1 → Matrix (Fin d) (Fin d) ℝ) :
    magnusQAlg Y A_pt 3 0 0 = (6⁻¹ : ℝ) • matComm (A_pt 0) (matComm (Y 1 0) (A_pt 0)) := by
  rw [magnusQAlg_def, show Finset.Icc 2 3 = {2, 3} by decide,
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  simp only [show (2 - 1 : ℕ) = 1 from rfl, show (3 - 1 : ℕ) = 2 from rfl, Finset.Icc_self,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    Finset.sum_singleton, Nat.sub_self, show (2 - 2 : ℕ) = 0 from rfl, Finset.range_one,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, magnusSOpPt_zero,
    magnusSOpPt_one_zero_eq, magnusSigmaAlg_one_zero, magnusSigmaAlg_two_zero_eq,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_ne_zero, false_and, and_self,
    ↓reduceIte, smul_zero, zero_mul, mul_zero, add_zero, matComm_zero_left, matComm_zero_right]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matComm_def,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
  ring

/-- Explicit evaluation of `magnusMuAlg Y A_pt B_pt 3 0`. -/
theorem magnusMuAlg_three_zero_eq {d : ℕ} (Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (A_pt : Fin 1 → Matrix (Fin d) (Fin d) ℝ) (B_pt : Matrix (Fin d) (Fin d) ℝ) :
    magnusMuAlg Y A_pt B_pt 3 0 =
      -(2⁻¹ : ℝ) • ((6⁻¹ : ℝ) • matComm (A_pt 0) (matComm (Y 1 0) (A_pt 0)) -
        (2⁻¹ : ℝ) • matComm (Y 1 0) (A_pt 0 ^ 2)) := by
  rw [magnusMuAlg_def]
  simp only [↓reduceIte, show ¬ (3 < 2) by omega, show (3 + 0 - 1 : ℕ) = 2 from rfl,
    Fin.sum_univ_one, Finset.range_one, Finset.sum_singleton, Finset.sum_range_succ,
    show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
    Nat.sub_self, magnusSOpPt_zero, magnusQAlg_two_zero_eq, magnusQAlg_three_zero_eq,
    bernoulli_zero, bernoulli_one, Rat.cast_one, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, div_one, one_smul, zero_add, add_zero, neg_smul, sub_eq_add_neg]
  simp only [show (3 - 2 : ℕ) = 1 from rfl, magnusSOpPt_one_zero_eq, one_ne_zero, false_and,
    ↓reduceIte, and_self, magnusSOpPt_eq_zero_of_lt Y (by omega : 0 + 0 < 1)]
  ext a b
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, matComm_def,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Matrix.zero_apply]
  ring

end SharedMagnusHelpers

end Papers.arxiv_2001_01098

end
end
