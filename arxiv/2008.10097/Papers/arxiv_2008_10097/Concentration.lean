module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097,
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Probability.Concentration.HansonWright.Decoupling
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import PaperLib.Probability.Concentration.PenroseChernoff
public import Papers.arxiv_2008_10097.GraphModels

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Topology.Bases
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Unlabeled Testing Equivalence, Parameter Monotonicity, and Concentration Inequalities

Foundational reduction and concentration toolkit for *Testing Correlation of Unlabeled Random
Graphs* (Wu, Xu, Yu, `arXiv:2008.10097`):
1. **Unlabeled vs. randomly relabeled testing** (`prob:HypTesting` ↔ `prob:HypTesting2`):
   `gaussianUnlabeledNullMeasure`, `gaussianUnlabeledPlantedMeasure`, `erUnlabeledNullMeasure`,
   `erUnlabeledPlantedMeasure`, and isometric `probTvDist` / detection equivalence.
2. **Monotonicity in `|ρ|` and `s` (`main.tex:2341-2343`, `2685-2690`)**: Gaussian noise-addition
   and Erdős–Rényi edge-subsampling Markov kernels contracting `probTvDist`.
3. **Appendix C concentration (`app:concentration`, `lmm:hw`, Binomial Chernoff)**: bilinear
   Hanson–Wright (`eq:hw_bilinear`) and Binomial Chernoff + Lambert `W` bounds.

## Main declarations

- `gaussianUnlabeledNullMeasure`, `gaussianUnlabeledPlantedMeasure`, `erUnlabeledNullMeasure`,
  `erUnlabeledPlantedMeasure`, `probTvDist_gaussianUnlabeled_eq`, `probTvDist_erUnlabeled_eq`,
  `exists_achievesStrongDetection_gaussianUnlabeled_iff`,
  `exists_achievesWeakDetection_gaussianUnlabeled_iff`,
  `exists_achievesStrongDetection_erUnlabeled_iff`, `exists_achievesWeakDetection_erUnlabeled_iff`.
- `probTvDist_gaussianPlanted_mono`, `probTvDist_gaussianUnlabeledPlanted_mono`,
  `probTvDist_erPlanted_mono`, `probTvDist_erUnlabeledPlanted_mono`.
- `bilinearHansonWright_quantile`, `bilinearHansonWright_tail`, `bilinearHansonWright_sum_mul_le`,
  `binomial_chernoff_right`, `binomial_chernoff_left`, `binomial_chernoff_right_lambertW`.

## Source correspondence

Source: `main.tex` (,
, `main.tex:2341-2343`, `2685-2690`, ,
, , ,
, ).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Finset BigOperators Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2008_10097

/-- Scoped discrete measurable-space instance on `Equiv.Perm V` for finite-permutation averaging. -/
scoped instance instMeasurableSpaceEquivPerm (V : Type*) : MeasurableSpace (Equiv.Perm V) := ⊤

/-- Scoped singleton-measurability instance on `Equiv.Perm V`. -/
scoped instance instMeasurableSingletonClassEquivPerm (V : Type*) :
    MeasurableSingletonClass (Equiv.Perm V) := ⟨fun _ ↦ trivial⟩

/-! ### 1. Markov-Kernel Data Processing and Unlabeled Testing Equivalence -/

section UnlabeledEquivalence

/-- **Markov-kernel data processing for `probTvDist`**. -/
theorem probTvDist_bind_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ : α → Measure β} (hκ_meas : Measurable κ) (hκ_prob : ∀ a, IsProbabilityMeasure (κ a)) :
    probTvDist (μ.bind κ) (ν.bind κ) ≤ probTvDist μ ν := by
  have : IsProbabilityMeasure (μ.bind κ) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ hκ_meas.aemeasurable]; simp⟩
  have : IsProbabilityMeasure (ν.bind κ) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ hκ_meas.aemeasurable]; simp⟩
  rw [probTvDist_eq_iSup_abs_measureReal_sub (μ.bind κ) (ν.bind κ)]
  refine ciSup_le fun E ↦ ?_
  by_cases hE : MeasurableSet E
  · have : Nonempty (MeasurableSet E) := ⟨hE⟩
    refine ciSup_le fun _ ↦ ?_
    let K : Kernel α β := ⟨κ, hκ_meas⟩
    have : IsMarkovKernel K := ⟨hκ_prob⟩
    let g : α → ℝ := fun a ↦ (κ a).real E
    have hg_meas : Measurable g := (Kernel.measurable_coe K hE).ennreal_toReal
    have hg0 : ∀ a, 0 ≤ g a := fun _ ↦ measureReal_nonneg
    have hg1 : ∀ a, g a ≤ 1 := fun a ↦ by
      simpa only [probReal_univ] using measureReal_mono (μ := κ a) (Set.subset_univ E)
    let h : α → ℝ := fun a ↦ 2 * g a - 1
    have hh_meas : Measurable h := (hg_meas.const_mul 2).sub measurable_const
    have hh_bd : ∀ a, |h a| ≤ 1 := fun a ↦ abs_le.mpr ⟨by linarith [hg0 a], by linarith [hg1 a]⟩
    have hint_g (ρ : Measure α) [IsProbabilityMeasure ρ] : Integrable g ρ :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 1
        (ae_of_all _ fun a ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 a)]; exact hg1 a)
    have hbind_real (ρ : Measure α) [IsProbabilityMeasure ρ] :
        (ρ.bind κ).real E = ∫ a, g a ∂ρ := by
      rw [measureReal_def, Measure.bind_apply hE hκ_meas.aemeasurable,
        show (fun a ↦ κ a E) = fun a ↦ ENNReal.ofReal (g a) from
          funext fun a ↦ (ENNReal.ofReal_toReal (measure_ne_top (κ a) E)).symm,
        ← ofReal_integral_eq_lintegral_ofReal (hint_g ρ) (ae_of_all _ hg0),
        ENNReal.toReal_ofReal (integral_nonneg hg0)]
    have hint_diff : ∫ a, h a ∂μ - ∫ a, h a ∂ν = 2 * ((μ.bind κ).real E - (ν.bind κ).real E) := by
      dsimp [h]
      rw [integral_sub ((hint_g μ).const_mul 2) (integrable_const 1),
        integral_sub ((hint_g ν).const_mul 2) (integrable_const 1),
        integral_const_mul, integral_const_mul, integral_const, integral_const,
        probReal_univ, probReal_univ, one_smul, hbind_real μ, hbind_real ν]; ring
    have hle := abs_integral_sub_integral_le_two_mul_probTvDist μ ν hh_meas zero_le_one
      (ae_of_all _ hh_bd) (ae_of_all _ hh_bd)
    rw [hint_diff, abs_mul, abs_of_pos two_pos] at hle; linarith
  · simp [hE, probTvDist_nonneg]

private noncomputable def noiseChannel {Ω Ξ Ω' : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace Ω'] (ν_noise : Measure Ξ) (Φ : Ω × Ξ → Ω') (ω : Ω) : Measure Ω' :=
  ν_noise.map (fun ξ ↦ Φ (ω, ξ))

private lemma measurable_noiseChannel {Ω Ξ Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace Ω'] (ν_noise : Measure Ξ) [IsFiniteMeasure ν_noise]
    {Φ : Ω × Ξ → Ω'} (hΦ : Measurable Φ) : Measurable (noiseChannel ν_noise Φ) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    rw [show (fun ω ↦ noiseChannel ν_noise Φ ω s) = fun ω ↦ ν_noise (Prod.mk ω ⁻¹' (Φ ⁻¹' s)) from
      funext fun ω ↦ Measure.map_apply (hΦ.comp (measurable_const.prodMk measurable_id)) hs]
    exact measurable_measure_prodMk_left (hΦ hs)

private lemma isProbabilityMeasure_noiseChannel {Ω Ξ Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] [MeasurableSpace Ω'] (ν_noise : Measure Ξ) [IsProbabilityMeasure ν_noise]
    {Φ : Ω × Ξ → Ω'} (hΦ : Measurable Φ) (ω : Ω) :
    IsProbabilityMeasure (noiseChannel ν_noise Φ ω) :=
  (Measure.isProbabilityMeasure_map_iff
    (hΦ.comp (measurable_const.prodMk measurable_id)).aemeasurable).mpr inferInstance

private lemma bind_noiseChannel_eq_prod_map {Ω Ξ Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] [MeasurableSpace Ω'] (μ : Measure Ω)
    (ν_noise : Measure Ξ) [IsFiniteMeasure ν_noise] {Φ : Ω × Ξ → Ω'} (hΦ : Measurable Φ) :
    μ.bind (noiseChannel ν_noise Φ) = (μ.prod ν_noise).map Φ := by
  ext s hs
  rw [Measure.bind_apply hs (measurable_noiseChannel ν_noise hΦ).aemeasurable,
    Measure.map_apply hΦ hs, Measure.prod_apply (hΦ hs)]
  exact lintegral_congr fun ω ↦
    Measure.map_apply (hΦ.comp (measurable_const.prodMk measurable_id)) hs

@[simp, grind =]
theorem toUnlabeledGraph_relabelGraph {V α : Type*} (π : Equiv.Perm V) (W : OffDiagSym2 V → α) :
    toUnlabeledGraph (relabelGraph π W) = toUnlabeledGraph W :=
  (toUnlabeledGraph_eq_iff _ _).mpr ⟨π, rfl⟩

@[fun_prop]
theorem measurable_relabelGraph {V α : Type*} [MeasurableSpace α] (π : Equiv.Perm V) :
    Measurable (relabelGraph π : (OffDiagSym2 V → α) → (OffDiagSym2 V → α)) :=
  measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (graphEdgePerm π e)

@[fun_prop]
theorem measurable_toUnlabeledGraph {V α : Type*} [MeasurableSpace α] :
    Measurable (toUnlabeledGraph : (OffDiagSym2 V → α) → UnlabeledGraph V α) :=
  measurable_quotient_mk'' (s := graphIsoSetoid V α)

theorem measurable_quotient_lift_unlabeled {V α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : (OffDiagSym2 V → α) → β) (hf_inv : ∀ W₁ W₂, GraphIso W₁ W₂ → f W₁ = f W₂)
    (hf_meas : Measurable f) : Measurable (Quotient.lift f hf_inv : UnlabeledGraph V α → β) :=
  fun _ hS ↦ hf_meas hS

/-- Openness of the quotient projection `toUnlabeledGraph` on topological edge-weight spaces. -/
theorem isOpenMap_toUnlabeledGraph {V α : Type*} [TopologicalSpace α] :
    IsOpenMap (toUnlabeledGraph : (OffDiagSym2 V → α) → UnlabeledGraph V α) := by
  intro O hO; rw [isOpen_coinduced]
  change IsOpen (toUnlabeledGraph ⁻¹' (toUnlabeledGraph '' O))
  have hpre : (toUnlabeledGraph : (OffDiagSym2 V → α) → UnlabeledGraph V α) ⁻¹'
      (toUnlabeledGraph '' O) = ⋃ π : Equiv.Perm V, (relabelGraph π) ⁻¹' O := by
    ext W; simp only [Set.mem_preimage, Set.mem_image, toUnlabeledGraph_eq_iff, graphIso_iff,
      Set.mem_iUnion]
    exact ⟨fun ⟨_, hW', π, hπ⟩ ↦ ⟨π, hπ.symm ▸ hW'⟩,
      fun ⟨π, hπ⟩ ↦ ⟨relabelGraph π W, hπ, π, rfl⟩⟩
  rw [hpre]; refine isOpen_iUnion fun π ↦ ?_
  have hc : Continuous (relabelGraph π : (OffDiagSym2 V → α) → (OffDiagSym2 V → α)) :=
    continuous_pi fun e ↦ continuous_apply (graphEdgePerm π e)
  exact hc.isOpen_preimage O hO

/-- Continuous two-graph invariants lift to measurable functions on unlabeled graph pairs. -/
theorem measurable_unlabeledLift₂_of_continuous {V α β : Type*} [Finite V]
    [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    (f : (OffDiagSym2 V → α) → (OffDiagSym2 V → α) → β)
    (hf_inv : ∀ A₁ B₁ A₂ B₂, GraphIso A₁ A₂ → GraphIso B₁ B₂ → f A₁ B₁ = f A₂ B₂)
    (hf_cont : Continuous (fun p : (OffDiagSym2 V → α) × (OffDiagSym2 V → α) ↦ f p.1 p.2)) :
    Measurable (fun p : UnlabeledGraph V α × UnlabeledGraph V α ↦
      Quotient.lift₂ f hf_inv p.1 p.2) := by
  let _ : Setoid (OffDiagSym2 V → α) := graphIsoSetoid V α
  have hopen : IsOpenMap (Quotient.mk' : (OffDiagSym2 V → α) → Quotient (graphIsoSetoid V α)) :=
    isOpenMap_toUnlabeledGraph
  have : SecondCountableTopology (UnlabeledGraph V α) :=
    TopologicalSpace.Quotient.secondCountableTopology hopen
  have : OpensMeasurableSpace (UnlabeledGraph V α) :=
    opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ hU ↦
      (isOpen_coinduced.mp hU).measurableSet
  have hq_oqm : IsOpenQuotientMap (toUnlabeledGraph : (OffDiagSym2 V → α) → UnlabeledGraph V α) :=
    ⟨Quotient.mk''_surjective, continuous_coinduced_rng, isOpenMap_toUnlabeledGraph⟩
  have hprod_oqm : IsOpenQuotientMap
      (Prod.map (toUnlabeledGraph (V := V) (α := α)) (toUnlabeledGraph (V := V) (α := α))) :=
    ⟨hq_oqm.surjective.prodMap hq_oqm.surjective, hq_oqm.continuous.prodMap hq_oqm.continuous,
      hq_oqm.isOpenMap.prodMap hq_oqm.isOpenMap⟩
  have hcont_lift : Continuous (fun p : UnlabeledGraph V α × UnlabeledGraph V α ↦
      Quotient.lift₂ f hf_inv p.1 p.2) := hprod_oqm.isQuotientMap.continuous_iff.mpr hf_cont
  exact hcont_lift.measurable

/-- On finite edge-weight alphabets, every function on unlabeled graph pairs is measurable. -/
theorem measurable_unlabeledPair_of_finite {V α β : Type*} [Finite V] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    (g : UnlabeledGraph V α × UnlabeledGraph V α → β) : Measurable g := by
  have : Finite (OffDiagSym2 V → α) := Pi.finite
  have : MeasurableSingletonClass (OffDiagSym2 V → α) := Pi.instMeasurableSingletonClass
  have : Finite (UnlabeledGraph V α) := Quotient.finite (graphIsoSetoid V α)
  have : MeasurableSingletonClass (UnlabeledGraph V α) :=
    ⟨fun u ↦ (Set.toFinite (toUnlabeledGraph ⁻¹' {u})).measurableSet⟩
  exact measurable_of_finite g

/-- Invariance of a measure on labeled graph pairs under independent vertex relabelings. -/
def IsRelabelInvariantPair {V α : Type*} [MeasurableSpace α]
    (μ : Measure ((OffDiagSym2 V → α) × (OffDiagSym2 V → α))) : Prop :=
  ∀ σ₁ σ₂ : Equiv.Perm V, μ.map (Prod.map (relabelGraph σ₁) (relabelGraph σ₂)) = μ

private noncomputable def relabelRawMeasure {V α : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace α] (W : OffDiagSym2 V → α) : Measure (OffDiagSym2 V → α) :=
  ((Fintype.card V).factorial : ℝ≥0∞)⁻¹ • ∑ π : Equiv.Perm V, Measure.dirac (relabelGraph π W)

private lemma relabelRawMeasure_apply {V α : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace α] (W : OffDiagSym2 V → α) {s : Set (OffDiagSym2 V → α)}
    (hs : MeasurableSet s) : relabelRawMeasure W s = ((Fintype.card V).factorial : ℝ≥0∞)⁻¹ *
      ∑ π : Equiv.Perm V, s.indicator 1 (relabelGraph π W) := by
  simp [relabelRawMeasure, Measure.dirac_apply' _ hs]

private lemma isProbabilityMeasure_relabelRawMeasure {V α : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace α] (W : OffDiagSym2 V → α) : IsProbabilityMeasure (relabelRawMeasure W) := ⟨by
  rw [relabelRawMeasure_apply W MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (ENNReal.natCast_ne_top _)⟩

private lemma relabelRawMeasure_eq_of_graphIso {V α : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace α] {W₁ W₂ : OffDiagSym2 V → α} (h : GraphIso W₁ W₂) :
    relabelRawMeasure W₁ = relabelRawMeasure W₂ := by
  obtain ⟨σ, rfl⟩ := h; dsimp [relabelRawMeasure]; congr 1; simp_rw [← relabelGraph_mul]
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ ↦ Measure.dirac (relabelGraph τ W₂))

private noncomputable def relabelUnlabeledKernel {V α : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace α] : Kernel (UnlabeledGraph V α) (OffDiagSym2 V → α) where
  toFun := Quotient.lift relabelRawMeasure (fun _ _ ↦ relabelRawMeasure_eq_of_graphIso)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦
    measurable_quotient_lift_unlabeled (fun W ↦ relabelRawMeasure W s)
      (fun _ _ h ↦ congrArg (· s) (relabelRawMeasure_eq_of_graphIso h)) <| by
        simp_rw [relabelRawMeasure_apply _ hs]
        exact (Finset.measurable_sum _ fun π _ ↦
          (measurable_const.indicator hs).comp (measurable_relabelGraph π)).const_mul _

private instance instIsMarkovKernelRelabelUnlabeled {V α : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace α] : IsMarkovKernel (relabelUnlabeledKernel (V := V) (α := α)) := ⟨fun u ↦ by
  induction u using Quotient.ind with | _ W => exact isProbabilityMeasure_relabelRawMeasure W⟩

private noncomputable def pairRelabelUnlabeledKernel {V α : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace α] : Kernel (UnlabeledGraph V α × UnlabeledGraph V α)
      ((OffDiagSym2 V → α) × (OffDiagSym2 V → α)) :=
  (Kernel.prodMkRight (UnlabeledGraph V α) relabelUnlabeledKernel).prod
    (Kernel.prodMkLeft (UnlabeledGraph V α) relabelUnlabeledKernel)

private lemma isProbabilityMeasure_pairRelabel {V α : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace α] (u : UnlabeledGraph V α × UnlabeledGraph V α) :
    IsProbabilityMeasure (pairRelabelUnlabeledKernel u) := by
  rw [pairRelabelUnlabeledKernel, Kernel.prod_apply, Kernel.prodMkRight_apply,
    Kernel.prodMkLeft_apply]; infer_instance

private lemma map_toUnlabeled_bind_pairRelabel {V α : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace α] {μ : Measure ((OffDiagSym2 V → α) × (OffDiagSym2 V → α))}
    (hμ : IsRelabelInvariantPair μ) :
    (μ.map (Prod.map toUnlabeledGraph toUnlabeledGraph)).bind pairRelabelUnlabeledKernel = μ := by
  let c : ℝ≥0∞ := ((Fintype.card V).factorial : ℝ≥0∞)⁻¹
  have hc_inv : c * ((Fintype.card V).factorial : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (ENNReal.natCast_ne_top _)
  have hmap_meas := (measurable_toUnlabeledGraph (V := V) (α := α)).prodMap
    (measurable_toUnlabeledGraph (V := V) (α := α))
  ext E hE
  rw [Measure.bind_apply hE pairRelabelUnlabeledKernel.measurable.aemeasurable,
    lintegral_map (Kernel.measurable_coe pairRelabelUnlabeledKernel hE) hmap_meas]
  have hprod_eval (p : (OffDiagSym2 V → α) × (OffDiagSym2 V → α)) :
      pairRelabelUnlabeledKernel (Prod.map toUnlabeledGraph toUnlabeledGraph p) E =
        c * ∑ π₁ : Equiv.Perm V, c * ∑ π₂ : Equiv.Perm V,
          E.indicator 1 (relabelGraph π₁ p.1, relabelGraph π₂ p.2) := by
    have hk : pairRelabelUnlabeledKernel (Prod.map toUnlabeledGraph toUnlabeledGraph p) =
        (relabelRawMeasure p.1).prod (relabelRawMeasure p.2) := by
      rw [pairRelabelUnlabeledKernel, Kernel.prod_apply, Kernel.prodMkRight_apply,
        Kernel.prodMkLeft_apply]; rfl
    have _ := isProbabilityMeasure_relabelRawMeasure p.2
    rw [hk, Measure.prod_apply hE]
    simp_rw [relabelRawMeasure_apply p.2 (hE.preimage measurable_prodMk_left)]
    have hm_inner : Measurable (fun x : OffDiagSym2 V → α ↦
        c * ∑ π₂ : Equiv.Perm V, E.indicator 1 (x, relabelGraph π₂ p.2)) :=
      (Finset.measurable_sum _ fun π₂ _ ↦
        (measurable_const.indicator hE).comp (measurable_id.prodMk measurable_const)).const_mul c
    rw [relabelRawMeasure, lintegral_smul_measure, smul_eq_mul]; congr 1
    have hsum_dirac (S : Finset (Equiv.Perm V)) :
        (∫⁻ x, c * ∑ π₂ : Equiv.Perm V, E.indicator 1 (x, relabelGraph π₂ p.2)
          ∂∑ π₁ ∈ S, Measure.dirac (relabelGraph π₁ p.1)) =
        ∑ π₁ ∈ S, c * ∑ π₂ : Equiv.Perm V,
          E.indicator 1 (relabelGraph π₁ p.1, relabelGraph π₂ p.2) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, lintegral_add_measure, lintegral_dirac' _ hm_inner, ih,
          Finset.sum_insert ha]
    exact hsum_dirac Finset.univ
  simp_rw [hprod_eval]
  have hm_pair (π₁ π₂ : Equiv.Perm V) : Measurable
      (fun p : (OffDiagSym2 V → α) × (OffDiagSym2 V → α) ↦
        (E.indicator 1 (relabelGraph π₁ p.1, relabelGraph π₂ p.2) : ℝ≥0∞)) :=
    (measurable_const.indicator hE).comp
      ((measurable_relabelGraph π₁).prodMap (measurable_relabelGraph π₂))
  rw [lintegral_const_mul c (Finset.measurable_sum _ fun π₁ _ ↦
      (Finset.measurable_sum _ fun π₂ _ ↦ hm_pair π₁ π₂).const_mul c),
    lintegral_finsetSum _ fun π₁ _ ↦ (Finset.measurable_sum _ fun π₂ _ ↦ hm_pair π₁ π₂).const_mul c]
  have hinner (π₁ : Equiv.Perm V) : (∫⁻ p, c * ∑ π₂ : Equiv.Perm V,
      E.indicator 1 (relabelGraph π₁ p.1, relabelGraph π₂ p.2) ∂μ) = μ E := by
    rw [lintegral_const_mul c (Finset.measurable_sum _ fun π₂ _ ↦ hm_pair π₁ π₂),
      lintegral_finsetSum _ fun π₂ _ ↦ hm_pair π₁ π₂]
    have hterm (π₂ : Equiv.Perm V) :
        (∫⁻ p, E.indicator 1 (relabelGraph π₁ p.1, relabelGraph π₂ p.2) ∂μ) = μ E := by
      rw [show (fun p : (OffDiagSym2 V → α) × (OffDiagSym2 V → α) ↦
          (E.indicator 1 (relabelGraph π₁ p.1, relabelGraph π₂ p.2) : ℝ≥0∞)) =
          ((Prod.map (relabelGraph π₁) (relabelGraph π₂)) ⁻¹' E).indicator 1 from rfl,
        lintegral_indicator_one
          (hE.preimage ((measurable_relabelGraph π₁).prodMap (measurable_relabelGraph π₂))),
        ← Measure.map_apply ((measurable_relabelGraph π₁).prodMap (measurable_relabelGraph π₂)) hE,
        hμ π₁ π₂]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul,
      ← mul_assoc, hc_inv, one_mul]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul,
    ← mul_assoc, hc_inv, one_mul]

/-- **Isometric `probTvDist` theorem for relabeling-invariant graph pair laws**. -/
theorem probTvDist_map_toUnlabeledGraph_eq {V α : Type*} [Finite V] [MeasurableSpace α]
    (μ ν : Measure ((OffDiagSym2 V → α) × (OffDiagSym2 V → α)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsRelabelInvariantPair μ) (hν : IsRelabelInvariantPair ν) :
    probTvDist (μ.map (Prod.map toUnlabeledGraph toUnlabeledGraph))
        (ν.map (Prod.map toUnlabeledGraph toUnlabeledGraph)) = probTvDist μ ν := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hq := (measurable_toUnlabeledGraph (V := V) (α := α)).prodMap
    (measurable_toUnlabeledGraph (V := V) (α := α))
  refine le_antisymm (probTvDist_map_le hq μ ν) ?_
  let μ_u := μ.map (Prod.map toUnlabeledGraph toUnlabeledGraph)
  let ν_u := ν.map (Prod.map toUnlabeledGraph toUnlabeledGraph)
  have : IsProbabilityMeasure μ_u := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).mpr ‹_›
  have : IsProbabilityMeasure ν_u := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).mpr ‹_›
  exact (congrArg₂ probTvDist (map_toUnlabeled_bind_pairRelabel hμ).symm
    (map_toUnlabeled_bind_pairRelabel hν).symm).trans_le
    (probTvDist_bind_le μ_u ν_u pairRelabelUnlabeledKernel.measurable
      isProbabilityMeasure_pairRelabel)

private lemma pi_map_relabelGraph {V α : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace α]
    (μ₀ : Measure α) [SigmaFinite μ₀] (σ : Equiv.Perm V) :
    (Measure.pi fun _ : OffDiagSym2 V ↦ μ₀).map (relabelGraph σ) =
      Measure.pi fun _ : OffDiagSym2 V ↦ μ₀ := by
  have hfn : (relabelGraph σ : (OffDiagSym2 V → α) → (OffDiagSym2 V → α)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : OffDiagSym2 V ↦ α) (graphEdgePerm σ)⁻¹) := by
    ext W e; change W (graphEdgePerm σ e) = _
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]; rfl
  rw [hfn]; exact (measurePreserving_piCongrLeft (fun _ ↦ μ₀) (graphEdgePerm σ)⁻¹).map_eq

private lemma isRelabelInvariantPair_prod_pi {V α : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀] :
    IsRelabelInvariantPair
      ((Measure.pi fun _ : OffDiagSym2 V ↦ μ₀).prod (Measure.pi fun _ : OffDiagSym2 V ↦ μ₀)) :=
  fun σ₁ σ₂ ↦ by
    rw [← Measure.map_prod_map _ _ (measurable_relabelGraph σ₁) (measurable_relabelGraph σ₂),
      pi_map_relabelGraph μ₀ σ₁, pi_map_relabelGraph μ₀ σ₂]

private lemma plantedCond_map_relabelGraph {V α : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace α] (μ_pair : Measure (α × α)) [IsProbabilityMeasure μ_pair]
    (π σ₁ σ₂ : Equiv.Perm V) :
    (((Measure.pi fun _ : OffDiagSym2 V ↦ μ_pair).map (fun f : OffDiagSym2 V → α × α ↦
        (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2))).map
      (Prod.map (relabelGraph σ₁) (relabelGraph σ₂))) =
    (Measure.pi fun _ : OffDiagSym2 V ↦ μ_pair).map (fun g : OffDiagSym2 V → α × α ↦
        (fun e ↦ (g e).1, fun e ↦ (g ((graphEdgePerm (σ₂⁻¹ * π * σ₁))⁻¹ e)).2)) := by
  conv_rhs => rw [← pi_map_relabelGraph μ_pair σ₁]
  rw [Measure.map_map ((measurable_relabelGraph σ₁).prodMap (measurable_relabelGraph σ₂))
      (by fun_prop), Measure.map_map (by fun_prop) (measurable_relabelGraph σ₁)]
  congr 1; funext f; ext e; · rfl
  · simp only [Function.comp_apply, Prod.map_apply, relabelGraph_apply]; congr 2
    have hperm : (graphEdgePerm π)⁻¹ * graphEdgePerm σ₂ =
        graphEdgePerm σ₁ * (graphEdgePerm (σ₂⁻¹ * π * σ₁))⁻¹ := by
      rw [← graphEdgePerm_inv, ← graphEdgePerm_inv, ← graphEdgePerm_mul, ← graphEdgePerm_mul]
      congr 1; group
    exact congrArg (fun τ : Equiv.Perm (OffDiagSym2 V) ↦ τ e) hperm

private lemma isRelabelInvariantPair_bind_uniform {V α : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace α] [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (μ_pair : Measure (α × α)) [IsProbabilityMeasure μ_pair] :
    IsRelabelInvariantPair ((Equiv.Perm.uniformMeasure V).bind fun π ↦
      (Measure.pi fun _ : OffDiagSym2 V ↦ μ_pair).map (fun f : OffDiagSym2 V → α × α ↦
        (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2))) := by
  intro σ₁ σ₂
  let cond (π : Equiv.Perm V) : Measure ((OffDiagSym2 V → α) × (OffDiagSym2 V → α)) :=
    (Measure.pi fun _ : OffDiagSym2 V ↦ μ_pair).map
      (fun f : OffDiagSym2 V → α × α ↦ (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2))
  change ((Equiv.Perm.uniformMeasure V).bind cond).map
    (Prod.map (relabelGraph σ₁) (relabelGraph σ₂)) = (Equiv.Perm.uniformMeasure V).bind cond
  rw [Measure.map_bind (measurable_of_finite _).aemeasurable
      ((measurable_relabelGraph σ₁).prodMap (measurable_relabelGraph σ₂)).aemeasurable,
    show (fun π ↦ (cond π).map (Prod.map (relabelGraph σ₁) (relabelGraph σ₂))) =
      fun π ↦ cond (σ₂⁻¹ * π * σ₁) from funext fun π ↦ plantedCond_map_relabelGraph μ_pair π σ₁ σ₂]
  have hbij : (Equiv.Perm.uniformMeasure V).map (fun π ↦ σ₂⁻¹ * π * σ₁) =
      Equiv.Perm.uniformMeasure V := by
    rw [show (fun π : Equiv.Perm V ↦ σ₂⁻¹ * π * σ₁) = (· * σ₁) ∘ (σ₂⁻¹ * ·) from rfl,
      ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
      Equiv.Perm.map_mulLeft_uniformMeasure, Equiv.Perm.map_mulRight_uniformMeasure]
  conv_rhs => rw [← hbij]
  rw [Measure.bind_map (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable]

variable (V : Type*) [Fintype V] [DecidableEq V]

/-- Unlabeled null Gaussian Wigner observation measure (`prob:HypTesting`). -/
noncomputable def gaussianUnlabeledNullMeasure :
    Measure (UnlabeledGraph V ℝ × UnlabeledGraph V ℝ) :=
  (gaussianNullMeasure V).map (Prod.map toUnlabeledGraph toUnlabeledGraph)

theorem gaussianUnlabeledNullMeasure_def : gaussianUnlabeledNullMeasure V =
    (gaussianNullMeasure V).map (Prod.map toUnlabeledGraph toUnlabeledGraph) := by
  unfold gaussianUnlabeledNullMeasure; rfl

instance instIsProbabilityMeasureGaussianUnlabeledNull :
    IsProbabilityMeasure (gaussianUnlabeledNullMeasure V) := by
  rw [gaussianUnlabeledNullMeasure_def]; exact (Measure.isProbabilityMeasure_map_iff
    (measurable_toUnlabeledGraph.prodMap measurable_toUnlabeledGraph).aemeasurable).mpr
    inferInstance

/-- Unlabeled planted Gaussian Wigner observation measure (`prob:HypTesting`). -/
noncomputable def gaussianUnlabeledPlantedMeasure [MeasurableSpace (Equiv.Perm V)] (ρ : ℝ) :
    Measure (UnlabeledGraph V ℝ × UnlabeledGraph V ℝ) :=
  (gaussianPlantedMeasure V ρ).map (Prod.map toUnlabeledGraph toUnlabeledGraph)

theorem gaussianUnlabeledPlantedMeasure_def [MeasurableSpace (Equiv.Perm V)] (ρ : ℝ) :
    gaussianUnlabeledPlantedMeasure V ρ =
      (gaussianPlantedMeasure V ρ).map (Prod.map toUnlabeledGraph toUnlabeledGraph) := by
  unfold gaussianUnlabeledPlantedMeasure; rfl

instance instIsProbabilityMeasureGaussianUnlabeledPlanted [MeasurableSpace (Equiv.Perm V)]
    [MeasurableSingletonClass (Equiv.Perm V)] (ρ : ℝ) :
    IsProbabilityMeasure (gaussianUnlabeledPlantedMeasure V ρ) := by
  rw [gaussianUnlabeledPlantedMeasure_def]; exact (Measure.isProbabilityMeasure_map_iff
    (measurable_toUnlabeledGraph.prodMap measurable_toUnlabeledGraph).aemeasurable).mpr
    inferInstance

/-- Unlabeled null Erdős–Rényi observation measure (`prob:HypTesting`). -/
noncomputable def erUnlabeledNullMeasure (p s : unitInterval) :
    Measure (UnlabeledGraph V Bool × UnlabeledGraph V Bool) :=
  (erNullMeasure V p s).map (Prod.map toUnlabeledGraph toUnlabeledGraph)

theorem erUnlabeledNullMeasure_def (p s : unitInterval) : erUnlabeledNullMeasure V p s =
    (erNullMeasure V p s).map (Prod.map toUnlabeledGraph toUnlabeledGraph) := by
  unfold erUnlabeledNullMeasure; rfl

instance instIsProbabilityMeasureERUnlabeledNull (p s : unitInterval) :
    IsProbabilityMeasure (erUnlabeledNullMeasure V p s) := by
  rw [erUnlabeledNullMeasure_def]; exact (Measure.isProbabilityMeasure_map_iff
    (measurable_toUnlabeledGraph.prodMap measurable_toUnlabeledGraph).aemeasurable).mpr
    inferInstance

/-- Unlabeled planted Erdős–Rényi observation measure (`prob:HypTesting`). -/
noncomputable def erUnlabeledPlantedMeasure [MeasurableSpace (Equiv.Perm V)] (p s : unitInterval) :
    Measure (UnlabeledGraph V Bool × UnlabeledGraph V Bool) :=
  (erPlantedMeasure V p s).map (Prod.map toUnlabeledGraph toUnlabeledGraph)

theorem erUnlabeledPlantedMeasure_def [MeasurableSpace (Equiv.Perm V)] (p s : unitInterval) :
    erUnlabeledPlantedMeasure V p s =
      (erPlantedMeasure V p s).map (Prod.map toUnlabeledGraph toUnlabeledGraph) := by
  unfold erUnlabeledPlantedMeasure; rfl

instance instIsProbabilityMeasureERUnlabeledPlanted [MeasurableSpace (Equiv.Perm V)]
    [MeasurableSingletonClass (Equiv.Perm V)] (p s : unitInterval) :
    IsProbabilityMeasure (erUnlabeledPlantedMeasure V p s) := by
  rw [erUnlabeledPlantedMeasure_def]; exact (Measure.isProbabilityMeasure_map_iff
    (measurable_toUnlabeledGraph.prodMap measurable_toUnlabeledGraph).aemeasurable).mpr
    inferInstance

private lemma unlabeledPlanted_eq_map_cond_one {α : Type*} [MeasurableSpace α]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (μ_pair : Measure (α × α)) :
    ((Equiv.Perm.uniformMeasure V).bind fun π ↦
      (Measure.pi fun _ : OffDiagSym2 V ↦ μ_pair).map (fun f : OffDiagSym2 V → α × α ↦
        (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2))).map
      (Prod.map toUnlabeledGraph toUnlabeledGraph) =
    ((Measure.pi fun _ : OffDiagSym2 V ↦ μ_pair).map (fun f : OffDiagSym2 V → α × α ↦
      (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm (1 : Equiv.Perm V))⁻¹ e)).2))).map
      (Prod.map toUnlabeledGraph toUnlabeledGraph) := by
  have hq := (measurable_toUnlabeledGraph (V := V) (α := α)).prodMap
    (measurable_toUnlabeledGraph (V := V) (α := α))
  rw [Measure.map_bind (measurable_of_finite _).aemeasurable hq.aemeasurable]
  have hconst (π : Equiv.Perm V) :
      ((Measure.pi fun _ : OffDiagSym2 V ↦ μ_pair).map (fun f : OffDiagSym2 V → α × α ↦
        (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2))).map
        (Prod.map toUnlabeledGraph toUnlabeledGraph) =
      ((Measure.pi fun _ : OffDiagSym2 V ↦ μ_pair).map (fun f : OffDiagSym2 V → α × α ↦
        (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm (1 : Equiv.Perm V))⁻¹ e)).2))).map
        (Prod.map toUnlabeledGraph toUnlabeledGraph) := by
    rw [Measure.map_map hq (by fun_prop), Measure.map_map hq (by fun_prop)]; congr 1; funext f
    simp only [Function.comp_apply, Prod.map_apply, graphEdgePerm_one, inv_one,
      Equiv.Perm.one_apply]; congr 1
    rw [show (fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2) = relabelGraph π⁻¹ (fun e ↦ (f e).2) by
      ext e; simp [relabelGraph_apply], toUnlabeledGraph_relabelGraph]
  simp_rw [hconst]; ext s hs; rw [Measure.bind_apply hs measurable_const.aemeasurable]; simp

/-- Problem 1 (`prob:HypTesting`) vs. Problem 2 (`prob:HypTesting2`) for Gaussian Wigner graphs. -/
theorem gaussianUnlabeledPlantedMeasure_eq_map_cond_one [MeasurableSpace (Equiv.Perm V)]
    [MeasurableSingletonClass (Equiv.Perm V)] (ρ : ℝ) :
    gaussianUnlabeledPlantedMeasure V ρ =
      (gaussianPlantedCondMeasure V ρ 1).map (Prod.map toUnlabeledGraph toUnlabeledGraph) := by
  rw [gaussianUnlabeledPlantedMeasure_def]; exact unlabeledPlanted_eq_map_cond_one V _

/-- Problem 1 (`prob:HypTesting`) vs. Problem 2 (`prob:HypTesting2`) for Erdős–Rényi graphs. -/
theorem erUnlabeledPlantedMeasure_eq_map_cond_one [MeasurableSpace (Equiv.Perm V)]
    [MeasurableSingletonClass (Equiv.Perm V)] (p s : unitInterval) :
    erUnlabeledPlantedMeasure V p s =
      (erPlantedCondMeasure V p s 1).map (Prod.map toUnlabeledGraph toUnlabeledGraph) := by
  rw [erUnlabeledPlantedMeasure_def]; exact unlabeledPlanted_eq_map_cond_one V _

/-- **Gaussian Wigner unlabeled vs. labeled TV isometry** (`prob:HypTesting`). -/
theorem probTvDist_gaussianUnlabeled_eq [MeasurableSpace (Equiv.Perm V)]
    [MeasurableSingletonClass (Equiv.Perm V)] (ρ : ℝ) :
    probTvDist (gaussianUnlabeledPlantedMeasure V ρ) (gaussianUnlabeledNullMeasure V) =
      probTvDist (gaussianPlantedMeasure V ρ) (gaussianNullMeasure V) := by
  rw [gaussianUnlabeledPlantedMeasure_def, gaussianUnlabeledNullMeasure_def]
  exact probTvDist_map_toUnlabeledGraph_eq (gaussianPlantedMeasure V ρ) (gaussianNullMeasure V)
    (isRelabelInvariantPair_bind_uniform (bivariateGaussian ρ))
    (isRelabelInvariantPair_prod_pi (gaussianReal 0 1))

/-- **Erdős–Rényi unlabeled vs. labeled TV isometry** (`prob:HypTesting` ↔ `prob:HypTesting2`). -/
theorem probTvDist_erUnlabeled_eq [MeasurableSpace (Equiv.Perm V)]
    [MeasurableSingletonClass (Equiv.Perm V)] (p s : unitInterval) :
    probTvDist (erUnlabeledPlantedMeasure V p s) (erUnlabeledNullMeasure V p s) =
      probTvDist (erPlantedMeasure V p s) (erNullMeasure V p s) := by
  rw [erUnlabeledPlantedMeasure_def, erUnlabeledNullMeasure_def]
  exact probTvDist_map_toUnlabeledGraph_eq (erPlantedMeasure V p s) (erNullMeasure V p s)
    (isRelabelInvariantPair_bind_uniform (correlatedBernoulli p s))
    (isRelabelInvariantPair_prod_pi (bernoulliMeasure true false (unitIntervalMul p s)))

private lemma testingError_map_toUnlabeled {W α : Type*} [MeasurableSpace α]
    (P Q : Measure ((OffDiagSym2 W → α) × (OffDiagSym2 W → α)))
    (T : UnlabeledGraph W α × UnlabeledGraph W α → ℝ) (hT : Measurable T) (τ : ℝ) :
    (P.map (Prod.map toUnlabeledGraph toUnlabeledGraph)).real {u | T u < τ} +
      (Q.map (Prod.map toUnlabeledGraph toUnlabeledGraph)).real {u | τ ≤ T u} =
    P.real {p | T (toUnlabeledGraph p.1, toUnlabeledGraph p.2) < τ} +
      Q.real {p | τ ≤ T (toUnlabeledGraph p.1, toUnlabeledGraph p.2)} := by
  have hq := (measurable_toUnlabeledGraph (V := W) (α := α)).prodMap
    (measurable_toUnlabeledGraph (V := W) (α := α))
  rw [map_measureReal_apply hq (measurableSet_lt hT measurable_const),
    map_measureReal_apply hq (measurableSet_le measurable_const hT)]; rfl

/-- Composing a measurable unlabeled test with `Prod.map toUnlabeledGraph toUnlabeledGraph`
preserves `AchievesStrongDetection` identically. -/
theorem achievesStrongDetection_unlabeled_iff_comp {V_seq : ℕ → Type*} {α : Type*}
    [MeasurableSpace α]
    (P Q : ∀ n, Measure ((OffDiagSym2 (V_seq n) → α) × (OffDiagSym2 (V_seq n) → α)))
    (T : ∀ n, UnlabeledGraph (V_seq n) α × UnlabeledGraph (V_seq n) α → ℝ)
    (hT : ∀ n, Measurable (T n)) (τ : ℕ → ℝ) :
    AchievesStrongDetection (fun n ↦ (P n).map (Prod.map toUnlabeledGraph toUnlabeledGraph))
        (fun n ↦ (Q n).map (Prod.map toUnlabeledGraph toUnlabeledGraph)) T τ ↔
      AchievesStrongDetection P Q (fun n p ↦ T n (toUnlabeledGraph p.1, toUnlabeledGraph p.2)) τ :=
  by rw [achievesStrongDetection_iff, achievesStrongDetection_iff]; simp_rw [
    testingError_map_toUnlabeled (P _) (Q _) (T _) (hT _) (τ _)]

/-- Composing a measurable unlabeled test with `Prod.map toUnlabeledGraph toUnlabeledGraph`
preserves `AchievesWeakDetection` identically. -/
theorem achievesWeakDetection_unlabeled_iff_comp {V_seq : ℕ → Type*} {α : Type*}
    [MeasurableSpace α]
    (P Q : ∀ n, Measure ((OffDiagSym2 (V_seq n) → α) × (OffDiagSym2 (V_seq n) → α)))
    (T : ∀ n, UnlabeledGraph (V_seq n) α × UnlabeledGraph (V_seq n) α → ℝ)
    (hT : ∀ n, Measurable (T n)) (τ : ℕ → ℝ) :
    AchievesWeakDetection (fun n ↦ (P n).map (Prod.map toUnlabeledGraph toUnlabeledGraph))
        (fun n ↦ (Q n).map (Prod.map toUnlabeledGraph toUnlabeledGraph)) T τ ↔
      AchievesWeakDetection P Q (fun n p ↦ T n (toUnlabeledGraph p.1, toUnlabeledGraph p.2)) τ := by
  rw [achievesWeakDetection_iff, achievesWeakDetection_iff]
  simp_rw [testingError_map_toUnlabeled (P _) (Q _) (T _) (hT _) (τ _)]

/-- Absolute continuity of `gaussianPlantedMeasure` w.r.t. `gaussianNullMeasure` for `|ρ| < 1`. -/
theorem gaussianPlanted_absolutelyContinuous [MeasurableSpace (Equiv.Perm V)]
    [MeasurableSingletonClass (Equiv.Perm V)] {ρ : ℝ} (hρ : |ρ| < 1) :
    gaussianPlantedMeasure V ρ ≪ gaussianNullMeasure V := by
  rw [gaussianPlantedMeasure_eq_withDensity V hρ]; exact withDensity_absolutelyContinuous _ _

/-- Absolute continuity of `erPlantedMeasure` w.r.t. `erNullMeasure` for `0 < p` and `p * s < 1`. -/
theorem erPlanted_absolutelyContinuous [MeasurableSpace (Equiv.Perm V)]
    [MeasurableSingletonClass (Equiv.Perm V)] {p s : unitInterval}
    (hp : 0 < (p : ℝ)) (hps : (p : ℝ) * (s : ℝ) < 1) :
    erPlantedMeasure V p s ≪ erNullMeasure V p s := by
  rw [erPlantedMeasure_eq_withDensity V hp hps]; exact withDensity_absolutelyContinuous _ _

private lemma ac_unlabeled_of_ac {W α : Type*} [MeasurableSpace α]
    {P Q : Measure ((OffDiagSym2 W → α) × (OffDiagSym2 W → α))} (hPQ : P ≪ Q) :
    P.map (Prod.map toUnlabeledGraph toUnlabeledGraph) ≪
      Q.map (Prod.map toUnlabeledGraph toUnlabeledGraph) :=
  hPQ.map (measurable_toUnlabeledGraph.prodMap measurable_toUnlabeledGraph)

private lemma gaussianUnlabeledPlanted_ac {W : Type*} [Fintype W] [DecidableEq W]
    [MeasurableSpace (Equiv.Perm W)] [MeasurableSingletonClass (Equiv.Perm W)] {ρ : ℝ}
    (hρ : |ρ| < 1) : gaussianUnlabeledPlantedMeasure W ρ ≪ gaussianUnlabeledNullMeasure W := by
  rw [gaussianUnlabeledPlantedMeasure_def, gaussianUnlabeledNullMeasure_def]
  exact ac_unlabeled_of_ac (gaussianPlanted_absolutelyContinuous W hρ)

private lemma erUnlabeledPlanted_ac {W : Type*} [Fintype W] [DecidableEq W]
    [MeasurableSpace (Equiv.Perm W)] [MeasurableSingletonClass (Equiv.Perm W)] {p s : unitInterval}
    (hp : 0 < (p : ℝ)) (hps : (p : ℝ) * (s : ℝ) < 1) :
    erUnlabeledPlantedMeasure W p s ≪ erUnlabeledNullMeasure W p s := by
  rw [erUnlabeledPlantedMeasure_def, erUnlabeledNullMeasure_def]
  exact ac_unlabeled_of_ac (erPlanted_absolutelyContinuous W hp hps)

/-- Equivalence of strong detection in `prob:HypTesting` and `prob:HypTesting2` (Gaussian). -/
theorem exists_achievesStrongDetection_gaussianUnlabeled_iff {ρ : ℕ → ℝ} (hρ : ∀ n, |ρ n| < 1) :
    (∃ (T : ∀ n, UnlabeledGraph (Fin n) ℝ × UnlabeledGraph (Fin n) ℝ → ℝ) (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧
      AchievesStrongDetection (fun n ↦ gaussianUnlabeledPlantedMeasure (Fin n) (ρ n))
        (fun n ↦ gaussianUnlabeledNullMeasure (Fin n)) T τ) ↔
    (∃ (T : ∀ n, (OffDiagSym2 (Fin n) → ℝ) × (OffDiagSym2 (Fin n) → ℝ) → ℝ) (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧
      AchievesStrongDetection (fun n ↦ gaussianPlantedMeasure (Fin n) (ρ n))
        (fun n ↦ gaussianNullMeasure (Fin n)) T τ) := by
  rw [exists_achievesStrongDetection_iff _ _ (fun n ↦ gaussianUnlabeledPlanted_ac (hρ n)),
    exists_achievesStrongDetection_iff _ _ (fun n ↦ gaussianPlanted_absolutelyContinuous _ (hρ n))]
  simp_rw [probTvDist_gaussianUnlabeled_eq]

/-- Equivalence of weak detection in `prob:HypTesting` and `prob:HypTesting2` (Gaussian). -/
theorem exists_achievesWeakDetection_gaussianUnlabeled_iff {ρ : ℕ → ℝ} (hρ : ∀ n, |ρ n| < 1) :
    (∃ (T : ∀ n, UnlabeledGraph (Fin n) ℝ × UnlabeledGraph (Fin n) ℝ → ℝ) (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧
      AchievesWeakDetection (fun n ↦ gaussianUnlabeledPlantedMeasure (Fin n) (ρ n))
        (fun n ↦ gaussianUnlabeledNullMeasure (Fin n)) T τ) ↔
    (∃ (T : ∀ n, (OffDiagSym2 (Fin n) → ℝ) × (OffDiagSym2 (Fin n) → ℝ) → ℝ) (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧
      AchievesWeakDetection (fun n ↦ gaussianPlantedMeasure (Fin n) (ρ n))
        (fun n ↦ gaussianNullMeasure (Fin n)) T τ) := by
  rw [exists_achievesWeakDetection_iff _ _ (fun n ↦ gaussianUnlabeledPlanted_ac (hρ n)),
    exists_achievesWeakDetection_iff _ _ (fun n ↦ gaussianPlanted_absolutelyContinuous _ (hρ n))]
  simp_rw [probTvDist_gaussianUnlabeled_eq]

/-- Equivalence of strong detection in `prob:HypTesting` and `prob:HypTesting2` (Erdős–Rényi). -/
theorem exists_achievesStrongDetection_erUnlabeled_iff
    {p s : ℕ → unitInterval} (hp : ∀ n, 0 < (p n : ℝ)) (hps : ∀ n, (p n : ℝ) * (s n : ℝ) < 1) :
    (∃ (T : ∀ n, UnlabeledGraph (Fin n) Bool × UnlabeledGraph (Fin n) Bool → ℝ) (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧
      AchievesStrongDetection (fun n ↦ erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
        (fun n ↦ erUnlabeledNullMeasure (Fin n) (p n) (s n)) T τ) ↔
    (∃ (T : ∀ n, (OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool) → ℝ) (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧
      AchievesStrongDetection (fun n ↦ erPlantedMeasure (Fin n) (p n) (s n))
        (fun n ↦ erNullMeasure (Fin n) (p n) (s n)) T τ) := by
  have hac := fun n ↦ erPlanted_absolutelyContinuous (Fin n) (hp n) (hps n)
  rw [exists_achievesStrongDetection_iff _ _ (fun n ↦ erUnlabeledPlanted_ac (hp n) (hps n)),
    exists_achievesStrongDetection_iff _ _ hac]
  simp_rw [probTvDist_erUnlabeled_eq]

/-- Equivalence of weak detection in `prob:HypTesting` and `prob:HypTesting2` (Erdős–Rényi). -/
theorem exists_achievesWeakDetection_erUnlabeled_iff
    {p s : ℕ → unitInterval} (hp : ∀ n, 0 < (p n : ℝ)) (hps : ∀ n, (p n : ℝ) * (s n : ℝ) < 1) :
    (∃ (T : ∀ n, UnlabeledGraph (Fin n) Bool × UnlabeledGraph (Fin n) Bool → ℝ) (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧
      AchievesWeakDetection (fun n ↦ erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
        (fun n ↦ erUnlabeledNullMeasure (Fin n) (p n) (s n)) T τ) ↔
    (∃ (T : ∀ n, (OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool) → ℝ) (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧
      AchievesWeakDetection (fun n ↦ erPlantedMeasure (Fin n) (p n) (s n))
        (fun n ↦ erNullMeasure (Fin n) (p n) (s n)) T τ) := by
  have hac := fun n ↦ erPlanted_absolutelyContinuous (Fin n) (hp n) (hps n)
  rw [exists_achievesWeakDetection_iff _ _ (fun n ↦ erUnlabeledPlanted_ac (hp n) (hps n)),
    exists_achievesWeakDetection_iff _ _ hac]
  simp_rw [probTvDist_erUnlabeled_eq]

end UnlabeledEquivalence

/-! ### 2. Parameter Monotonicity in `|ρ|` (Gaussian) and `s` (Erdős–Rényi) -/

section Monotonicity

private lemma measurable_linComb {X : Type*} [MeasurableSpace X] (a b : ℝ)
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ a * f x + b * g x) :=
  measurable_add.comp (((measurable_const.mul measurable_id).comp hf).prodMk
    ((measurable_const.mul measurable_id).comp hg))

private lemma prod_assoc_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SigmaFinite ν] [SigmaFinite ρ] :
    ((μ.prod ν).prod ρ).map MeasurableEquiv.prodAssoc = μ.prod (ν.prod ρ) := by
  ext E hE
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.measurable hE,
    Measure.prod_apply (MeasurableEquiv.prodAssoc.measurable hE),
    lintegral_prod _
      (measurable_measure_prodMk_left (MeasurableEquiv.prodAssoc.measurable hE)).aemeasurable,
    Measure.prod_apply hE]
  exact lintegral_congr fun x ↦ by
    rw [Measure.prod_apply (hE.preimage measurable_prodMk_left)]; rfl

private lemma prodProdProdComm_map {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (ν₁ : Measure γ) (ν₂ : Measure δ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    ((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map (fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) =
      (μ₁.prod ν₁).prod (μ₂.prod ν₂) := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  let e : (α × β) × (γ × δ) → (α × γ) × (β × δ) := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
  have he : Measurable e :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  rw [Measure.map_apply he (hs.prod ht), ← lintegral_indicator_one (he (hs.prod ht))]
  have hind_split (q : (α × β) × (γ × δ)) :
      (e ⁻¹' (s ×ˢ t)).indicator (1 : ((α × β) × (γ × δ)) → ℝ≥0∞) q =
        s.indicator (1 : α × γ → ℝ≥0∞) (q.1.1, q.2.1) *
          t.indicator (1 : β × δ → ℝ≥0∞) (q.1.2, q.2.2) := by
    by_cases h1 : (q.1.1, q.2.1) ∈ s <;> by_cases h2 : (q.1.2, q.2.2) ∈ t <;> simp [e, h1, h2]
  simp_rw [hind_split]
  have hm_prod : Measurable (fun q : (α × β) × (γ × δ) ↦
      s.indicator (1 : α × γ → ℝ≥0∞) (q.1.1, q.2.1) *
        t.indicator (1 : β × δ → ℝ≥0∞) (q.1.2, q.2.2)) :=
    ((measurable_const.indicator hs).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).mul
      ((measurable_const.indicator ht).comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  rw [lintegral_prod _ hm_prod.aemeasurable]
  have hinner (p : α × β) :
      (∫⁻ r : γ × δ, s.indicator (1 : α × γ → ℝ≥0∞) (p.1, r.1) *
        t.indicator (1 : β × δ → ℝ≥0∞) (p.2, r.2) ∂ν₁.prod ν₂) =
        ν₁ (Prod.mk p.1 ⁻¹' s) * ν₂ (Prod.mk p.2 ⁻¹' t) := by
    have hm1 : Measurable (fun r₁ : γ ↦ s.indicator (1 : α × γ → ℝ≥0∞) (p.1, r₁)) :=
      (measurable_const.indicator hs).comp measurable_prodMk_left
    have hm2 : Measurable (fun r₂ : δ ↦ t.indicator (1 : β × δ → ℝ≥0∞) (p.2, r₂)) :=
      (measurable_const.indicator ht).comp measurable_prodMk_left
    rw [lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable]
    exact congrArg₂ (· * ·) (lintegral_indicator_one (hs.preimage measurable_prodMk_left))
      (lintegral_indicator_one (ht.preimage measurable_prodMk_left))
  simp_rw [hinner]
  rw [lintegral_prod_mul (measurable_measure_prodMk_left hs).aemeasurable
      (measurable_measure_prodMk_left ht).aemeasurable,
    ← Measure.prod_apply hs, ← Measure.prod_apply ht]

private lemma bivariateGaussian_noise_edge {ρ c : ℝ} (hρ : |ρ| ≤ 1) (hc : |c| ≤ 1) :
    ((bivariateGaussian ρ).prod (gaussianReal 0 1)).map
        (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, c * q.1.2 + √(1 - c ^ 2) * q.2)) =
      bivariateGaussian (c * ρ) := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith [sq_abs c, abs_nonneg c]
  have h1cρ : 0 ≤ 1 - (c * ρ) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg c, sq_nonneg ρ]
  set N := gaussianReal 0 1; set μ₂ := N.prod N
  have hbase : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) μ₂ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    change μ₂.map id = (μ₂.map Prod.fst).prod (μ₂.map Prod.snd); simp [μ₂]
  set a₁ : ℝ := c * √(1 - ρ ^ 2); set a₂ : ℝ := √(1 - c ^ 2)
  have hX : HasLaw (fun p : ℝ × ℝ ↦ a₁ * p.1)
      (gaussianReal 0 (NNReal.mk (a₁ ^ 2) (sq_nonneg _))) μ₂ := ⟨by fun_prop, by
    have hmap : μ₂.map (fun p : ℝ × ℝ ↦ a₁ * p.1) = (μ₂.map Prod.fst).map (a₁ * ·) := by
      rw [Measure.map_map (by fun_prop) measurable_fst]; rfl
    rw [hmap, Measure.map_fst_prod, measure_univ, one_smul, gaussianReal_map_const_mul,
      mul_zero, mul_one]⟩
  have hY : HasLaw (fun p : ℝ × ℝ ↦ a₂ * p.2)
      (gaussianReal 0 (NNReal.mk (a₂ ^ 2) (sq_nonneg _))) μ₂ := ⟨by fun_prop, by
    have hmap : μ₂.map (fun p : ℝ × ℝ ↦ a₂ * p.2) = (μ₂.map Prod.snd).map (a₂ * ·) := by
      rw [Measure.map_map (by fun_prop) measurable_snd]; rfl
    rw [hmap, Measure.map_snd_prod, measure_univ, one_smul, gaussianReal_map_const_mul,
      mul_zero, mul_one]⟩
  let scaleZ : ℝ → ℝ := fun z ↦ √(1 - (c * ρ) ^ 2) * z
  have hscaleZ : Measurable scaleZ := measurable_const.mul measurable_id
  have hsum_law : μ₂.map (fun p : ℝ × ℝ ↦ a₁ * p.1 + a₂ * p.2) = N.map scaleZ := by
    have hadd : μ₂.map ((fun p : ℝ × ℝ ↦ a₁ * p.1) + (fun p : ℝ × ℝ ↦ a₂ * p.2)) =
        gaussianReal (0 + 0)
          (NNReal.mk (a₁ ^ 2) (sq_nonneg _) + NNReal.mk (a₂ ^ 2) (sq_nonneg _)) :=
      gaussianReal_add_gaussianReal_of_indepFun
        (hbase.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)) hX hY
    change μ₂.map ((fun p : ℝ × ℝ ↦ a₁ * p.1) + (fun p : ℝ × ℝ ↦ a₂ * p.2)) =
      N.map (fun z : ℝ ↦ √(1 - (c * ρ) ^ 2) * z)
    rw [hadd, gaussianReal_map_const_mul, add_zero, mul_zero, mul_one]
    congr 1; refine Subtype.ext ?_
    change a₁ ^ 2 + a₂ ^ 2 = √(1 - (c * ρ) ^ 2) ^ 2; dsimp [a₁, a₂]
    rw [mul_pow, Real.sq_sqrt h1ρ, Real.sq_sqrt h1c, Real.sq_sqrt h1cρ]; ring
  rw [bivariateGaussian_def ρ]
  have hf_ρ : Measurable (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2)) :=
    measurable_fst.prodMk (measurable_linComb ρ _ measurable_fst measurable_snd)
  have hmap_left : (μ₂.map (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2))).prod N =
      (μ₂.prod N).map
        (Prod.map (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2)) (id : ℝ → ℝ)) := by
    rw [← Measure.map_prod_map μ₂ N hf_ρ measurable_id, Measure.map_id]
  have hg_c : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, c * q.1.2 + √(1 - c ^ 2) * q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_linComb c _ (measurable_snd.comp measurable_fst) measurable_snd)
  rw [hmap_left, Measure.map_map hg_c (hf_ρ.prodMap measurable_id)]
  have hrew : ((fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, c * q.1.2 + √(1 - c ^ 2) * q.2)) ∘
      Prod.map (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2)) (id : ℝ → ℝ)) =
      ((fun p : ℝ × ℝ ↦ (p.1, (c * ρ) * p.1 + p.2)) ∘
        Prod.map (id : ℝ → ℝ) (fun p : ℝ × ℝ ↦ a₁ * p.1 + a₂ * p.2)) ∘
        MeasurableEquiv.prodAssoc := by
    funext ⟨⟨x, y⟩, z⟩
    change (x, c * (ρ * x + √(1 - ρ ^ 2) * y) + √(1 - c ^ 2) * z) =
      (x, c * ρ * x + (a₁ * y + a₂ * z))
    ext
    · rfl
    · dsimp [a₁, a₂]; ring
  have hlin_a : Measurable (fun p : ℝ × ℝ ↦ a₁ * p.1 + a₂ * p.2) :=
    measurable_linComb a₁ a₂ measurable_fst measurable_snd
  have hpost : Measurable (fun p : ℝ × ℝ ↦ (p.1, (c * ρ) * p.1 + p.2)) :=
    measurable_fst.prodMk
      (by simpa only [one_mul] using measurable_linComb (c * ρ) 1 measurable_fst measurable_snd)
  have hN_map : N.prod (N.map scaleZ) = (N.prod N).map (Prod.map id scaleZ) := by
    rw [← Measure.map_prod_map N N measurable_id hscaleZ, Measure.map_id]
  rw [hrew, ← Measure.map_map (hpost.comp (measurable_id.prodMap hlin_a))
      MeasurableEquiv.prodAssoc.measurable, prod_assoc_map N N N,
    ← Measure.map_map hpost (measurable_id.prodMap hlin_a),
    ← Measure.map_prod_map N μ₂ measurable_id hlin_a, Measure.map_id, hsum_law, hN_map,
    Measure.map_map hpost (measurable_id.prodMap hscaleZ)]
  rfl

private lemma pi_prod_pi_map {ι α β γ : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {g : α × β → γ} (hg : Measurable g) :
    ((Measure.pi fun _ : ι ↦ μ).prod (Measure.pi fun _ : ι ↦ ν)).map
        (fun p : (ι → α) × (ι → β) ↦ fun i ↦ g (p.1 i, p.2 i)) =
      Measure.pi fun _ : ι ↦ (μ.prod ν).map g := by
  have : IsProbabilityMeasure ((μ.prod ν).map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  have hmeas_vec : Measurable (fun p : (ι → α) × (ι → β) ↦ fun i ↦ g (p.1 i, p.2 i)) :=
    measurable_pi_iff.mpr fun i ↦ hg.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  let φ := MeasurableEquiv.arrowProdEquivProdArrow α β ι
  have hmp := measurePreserving_arrowProdEquivProdArrow α β ι (fun _ ↦ μ) (fun _ ↦ ν)
  rw [← hmp.map_eq, Measure.map_map hmeas_vec φ.measurable,
    Measure.map_apply (hmeas_vec.comp φ.measurable) (MeasurableSet.univ_pi ht)]
  have hpre : (fun f : ι → α × β ↦ fun i ↦ g (f i)) ⁻¹' Set.univ.pi t =
      Set.univ.pi (fun i ↦ g ⁻¹' t i) := by ext f; simp
  change Measure.pi (fun _ : ι ↦ μ.prod ν)
    ((fun f : ι → α × β ↦ fun i ↦ g (f i)) ⁻¹' Set.univ.pi t) = _
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply hg (ht i)).symm

private noncomputable def gaussianNoiseChannel (V : Type*) [Fintype V] [DecidableEq V] (c : ℝ) :
    (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) →
      Measure ((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) :=
  noiseChannel (Measure.pi fun _ : OffDiagSym2 V ↦ gaussianReal 0 1)
    (fun q ↦ (q.1.1, fun e ↦ c * q.1.2 e + √(1 - c ^ 2) * q.2 e))

private lemma measurable_gaussianNoisePhi (V : Type*) (c : ℝ) :
    Measurable (fun q : ((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) × (OffDiagSym2 V → ℝ) ↦
      (q.1.1, fun e ↦ c * q.1.2 e + √(1 - c ^ 2) * q.2 e)) :=
  (measurable_fst.comp measurable_fst).prodMk <| measurable_pi_iff.mpr fun e ↦
    measurable_linComb c (√(1 - c ^ 2))
      ((measurable_pi_apply e).comp (measurable_snd.comp measurable_fst))
      ((measurable_pi_apply e).comp measurable_snd)

private lemma gaussianNullMeasure_bind_noise (V : Type*) [Fintype V] [DecidableEq V]
    {c : ℝ} (hc : |c| ≤ 1) :
    (gaussianNullMeasure V).bind (gaussianNoiseChannel V c) = gaussianNullMeasure V := by
  have hlin_meas : Measurable
      (fun p : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦
        fun e ↦ c * p.1 e + √(1 - c ^ 2) * p.2 e) :=
    measurable_pi_iff.mpr fun e ↦ measurable_linComb c (√(1 - c ^ 2))
      ((measurable_pi_apply e).comp measurable_fst) ((measurable_pi_apply e).comp measurable_snd)
  have hΦ := measurable_gaussianNoisePhi V c
  set M_null := Measure.pi fun _ : OffDiagSym2 V ↦ gaussianReal 0 1
  have hedges : (M_null.prod M_null).map
      (fun p : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦
        fun e ↦ c * p.1 e + √(1 - c ^ 2) * p.2 e) = M_null := by
    rw [pi_prod_pi_map (gaussianReal 0 1) (gaussianReal 0 1)
      (measurable_linComb c _ measurable_fst measurable_snd)]
    have hedge1 : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun q : ℝ × ℝ ↦ c * q.1 + √(1 - c ^ 2) * q.2) = gaussianReal 0 1 := by
      have h := bivariateGaussian_map_snd hc
      rw [bivariateGaussian_def, Measure.map_map measurable_snd
        (measurable_fst.prodMk (measurable_linComb c _ measurable_fst measurable_snd))] at h
      exact h
    simp_rw [hedge1]; rfl
  rw [gaussianNoiseChannel, bind_noiseChannel_eq_prod_map _ _ hΦ, gaussianNullMeasure_def]
  have hrew : (fun q : ((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) × (OffDiagSym2 V → ℝ) ↦
      (q.1.1, fun e ↦ c * q.1.2 e + √(1 - c ^ 2) * q.2 e)) =
      Prod.map (id : (OffDiagSym2 V → ℝ) → (OffDiagSym2 V → ℝ))
        (fun p : (OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ) ↦
          fun e ↦ c * p.1 e + √(1 - c ^ 2) * p.2 e) ∘ MeasurableEquiv.prodAssoc := rfl
  rw [hrew, ← Measure.map_map (measurable_id.prodMap hlin_meas)
      MeasurableEquiv.prodAssoc.measurable, prod_assoc_map M_null M_null M_null,
    ← Measure.map_prod_map M_null (M_null.prod M_null) measurable_id hlin_meas,
    Measure.map_id, hedges]

private lemma gaussianPlantedCondMeasure_bind_noise (V : Type*) [Fintype V] [DecidableEq V]
    {ρ c : ℝ} (hρ : |ρ| ≤ 1) (hc : |c| ≤ 1) (π : Equiv.Perm V) :
    (gaussianPlantedCondMeasure V ρ π).bind (gaussianNoiseChannel V c) =
      gaussianPlantedCondMeasure V (c * ρ) π := by
  have hΦ := measurable_gaussianNoisePhi V c
  rw [gaussianNoiseChannel, bind_noiseChannel_eq_prod_map _ _ hΦ, gaussianPlantedCondMeasure_def]
  have hrel_noise : (Measure.pi fun _ : OffDiagSym2 V ↦ gaussianReal 0 1) =
      (Measure.pi fun _ : OffDiagSym2 V ↦ gaussianReal 0 1).map (relabelGraph π⁻¹) :=
    (pi_map_relabelGraph (gaussianReal 0 1) π⁻¹).symm
  conv_lhs => arg 2; arg 2; rw [hrel_noise]
  have hsplit : Measurable (fun f : OffDiagSym2 V → ℝ × ℝ ↦
      (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2)) :=
    (measurable_pi_iff.mpr fun e ↦ measurable_fst.comp (measurable_pi_apply e)).prodMk
      (measurable_pi_iff.mpr fun e ↦
        measurable_snd.comp (measurable_pi_apply ((graphEdgePerm π)⁻¹ e)))
  rw [Measure.map_prod_map _ _ hsplit (measurable_relabelGraph π⁻¹),
    Measure.map_map hΦ (hsplit.prodMap (measurable_relabelGraph π⁻¹))]
  have hvec_meas : Measurable (fun p : (OffDiagSym2 V → ℝ × ℝ) × (OffDiagSym2 V → ℝ) ↦
      fun e ↦ ((p.1 e).1, c * (p.1 e).2 + √(1 - c ^ 2) * p.2 e)) :=
    measurable_pi_iff.mpr fun e ↦
      (measurable_fst.comp ((measurable_pi_apply e).comp measurable_fst)).prodMk <|
        measurable_linComb c (√(1 - c ^ 2))
          (measurable_snd.comp ((measurable_pi_apply e).comp measurable_fst))
          ((measurable_pi_apply e).comp measurable_snd)
  have hcomp : ((fun q : ((OffDiagSym2 V → ℝ) × (OffDiagSym2 V → ℝ)) × (OffDiagSym2 V → ℝ) ↦
        (q.1.1, fun e ↦ c * q.1.2 e + √(1 - c ^ 2) * q.2 e)) ∘
      Prod.map (fun f : OffDiagSym2 V → ℝ × ℝ ↦
        (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2)) (relabelGraph π⁻¹)) =
      (fun h : OffDiagSym2 V → ℝ × ℝ ↦
        (fun e ↦ (h e).1, fun e ↦ (h ((graphEdgePerm π)⁻¹ e)).2)) ∘
      (fun p : (OffDiagSym2 V → ℝ × ℝ) × (OffDiagSym2 V → ℝ) ↦
        fun e ↦ ((p.1 e).1, c * (p.1 e).2 + √(1 - c ^ 2) * p.2 e)) := by
    funext ⟨f, z⟩; ext e; · rfl
    · simp only [Function.comp_apply, Prod.map_apply, relabelGraph_apply, graphEdgePerm_inv]
  have hedge_meas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      (q.1.1, c * q.1.2 + √(1 - c ^ 2) * q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk <|
      measurable_linComb c (√(1 - c ^ 2)) (measurable_snd.comp measurable_fst) measurable_snd
  rw [hcomp, ← Measure.map_map hsplit hvec_meas,
    pi_prod_pi_map (bivariateGaussian ρ) (gaussianReal 0 1) hedge_meas]
  simp_rw [bivariateGaussian_noise_edge hρ hc]; rfl

/-- **Gaussian Wigner `probTvDist` monotonicity in `|ρ|`** (`main.tex:2341-2343`). -/
theorem probTvDist_gaussianPlanted_mono (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {ρ ρ' : ℝ} (hρ'ρ : |ρ'| ≤ |ρ|) (hρ : |ρ| ≤ 1) :
    probTvDist (gaussianPlantedMeasure V ρ') (gaussianNullMeasure V) ≤
      probTvDist (gaussianPlantedMeasure V ρ) (gaussianNullMeasure V) := by
  by_cases hρ0 : ρ = 0
  · have hρ'0 : ρ' = 0 := abs_eq_zero.mp (le_antisymm (by simpa [hρ0] using hρ'ρ) (abs_nonneg _))
    subst hρ0 hρ'0; exact le_rfl
  · set c : ℝ := ρ' / ρ
    have hc : |c| ≤ 1 := by rw [abs_div]; exact (div_le_one (abs_pos.mpr hρ0)).mpr hρ'ρ
    have hcρ : c * ρ = ρ' := div_mul_cancel₀ ρ' hρ0
    have hΦ := measurable_gaussianNoisePhi V c
    have hmeas_ch : Measurable (gaussianNoiseChannel V c) := measurable_noiseChannel _ hΦ
    have hprob_ch : ∀ p, IsProbabilityMeasure (gaussianNoiseChannel V c p) :=
      isProbabilityMeasure_noiseChannel _ hΦ
    have hbind_P : (gaussianPlantedMeasure V ρ).bind (gaussianNoiseChannel V c) =
        gaussianPlantedMeasure V ρ' := by
      change ((Equiv.Perm.uniformMeasure V).bind (gaussianPlantedCondMeasure V ρ)).bind
        (gaussianNoiseChannel V c) =
        (Equiv.Perm.uniformMeasure V).bind (gaussianPlantedCondMeasure V ρ')
      rw [Measure.bind_bind (measurable_of_finite _).aemeasurable hmeas_ch.aemeasurable]
      congr 1; funext π; rw [gaussianPlantedCondMeasure_bind_noise V hρ hc π, hcρ]
    have hbind_Q := gaussianNullMeasure_bind_noise V hc
    conv_lhs => rw [← hbind_P, ← hbind_Q]
    exact probTvDist_bind_le (gaussianPlantedMeasure V ρ) (gaussianNullMeasure V) hmeas_ch hprob_ch

/-- Unlabeled counterpart of `probTvDist_gaussianPlanted_mono`. -/
theorem probTvDist_gaussianUnlabeledPlanted_mono (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {ρ ρ' : ℝ} (hρ'ρ : |ρ'| ≤ |ρ|) (hρ : |ρ| ≤ 1) :
    probTvDist (gaussianUnlabeledPlantedMeasure V ρ') (gaussianUnlabeledNullMeasure V) ≤
      probTvDist (gaussianUnlabeledPlantedMeasure V ρ) (gaussianUnlabeledNullMeasure V) := by
  rw [probTvDist_gaussianUnlabeled_eq, probTvDist_gaussianUnlabeled_eq]
  exact probTvDist_gaussianPlanted_mono V hρ'ρ hρ

private lemma bernoulliMeasure_subsample_edge (q α : unitInterval) :
    ((bernoulliMeasure true false q).prod (bernoulliMeasure true false α)).map
        (fun x : Bool × Bool ↦ x.1 && x.2) =
      bernoulliMeasure true false (unitIntervalMul q α) := by
  have h := correlatedBernoulli_map_fst q α
  rw [correlatedBernoulli_eq_subsampling,
    Measure.map_map measurable_fst (measurable_of_finite _)] at h
  have hfst : ((bernoulliMeasure true false q).prod
      ((bernoulliMeasure true false α).prod (bernoulliMeasure true false α))).map
        (fun x : Bool × (Bool × Bool) ↦ x.1 && x.2.1) =
      ((bernoulliMeasure true false q).prod (bernoulliMeasure true false α)).map
        (fun x : Bool × Bool ↦ x.1 && x.2) := by
    have hproj : ((bernoulliMeasure true false α).prod (bernoulliMeasure true false α)).map
        Prod.fst = bernoulliMeasure true false α := by simp
    conv_rhs => arg 2; rw [← hproj, ← Measure.map_id (μ := bernoulliMeasure true false q)]
    rw [Measure.map_prod_map _ _ measurable_id measurable_fst,
      Measure.map_map (measurable_of_finite _) (measurable_id.prodMap measurable_fst)]; rfl
  exact hfst.symm.trans h

private lemma correlatedBernoulli_subsample_edge (p s α : unitInterval) :
    ((correlatedBernoulli p s).prod
      ((bernoulliMeasure true false α).prod (bernoulliMeasure true false α))).map
        (fun x : (Bool × Bool) × (Bool × Bool) ↦ (x.1.1 && x.2.1, x.1.2 && x.2.2)) =
      correlatedBernoulli p (unitIntervalMul s α) := by
  set B_p := bernoulliMeasure true false p
  set B_s := bernoulliMeasure true false s
  set B_α := bernoulliMeasure true false α
  rw [correlatedBernoulli_eq_subsampling p s, correlatedBernoulli_eq_subsampling p _,
    ← Measure.map_id (μ := B_α.prod B_α),
    Measure.map_prod_map _ _ (measurable_of_finite _) measurable_id,
    Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  have hrew : ((fun x : (Bool × Bool) × (Bool × Bool) ↦ (x.1.1 && x.2.1, x.1.2 && x.2.2)) ∘
      Prod.map (fun x : Bool × (Bool × Bool) ↦ (x.1 && x.2.1, x.1 && x.2.2)) id) =
      ((fun x : Bool × (Bool × Bool) ↦ (x.1 && x.2.1, x.1 && x.2.2)) ∘
        Prod.map id ((Prod.map (fun u : Bool × Bool ↦ u.1 && u.2)
          (fun u : Bool × Bool ↦ u.1 && u.2)) ∘ fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)))) ∘
        MeasurableEquiv.prodAssoc := by
    funext ⟨⟨g, _, _⟩, _, _⟩; cases g <;> rfl
  rw [hrew, ← Measure.map_map (measurable_of_finite _) MeasurableEquiv.prodAssoc.measurable,
    prod_assoc_map B_p (B_s.prod B_s) (B_α.prod B_α),
    ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    ← Measure.map_prod_map B_p _ measurable_id (measurable_of_finite _), Measure.map_id,
    ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    prodProdProdComm_map B_s B_s B_α B_α,
    ← Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _),
    bernoulliMeasure_subsample_edge]

private noncomputable def erSubsampleChannel (V : Type*) [Fintype V] [DecidableEq V]
    (α : unitInterval) :
    (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) →
      Measure ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :=
  noiseChannel
    ((Measure.pi fun _ : OffDiagSym2 V ↦ bernoulliMeasure true false α).prod
      (Measure.pi fun _ : OffDiagSym2 V ↦ bernoulliMeasure true false α))
    (fun q ↦ (fun e ↦ q.1.1 e && q.2.1 e, fun e ↦ q.1.2 e && q.2.2 e))

private lemma erNullMeasure_bind_subsample (V : Type*) [Fintype V] [DecidableEq V]
    (p s α : unitInterval) :
    (erNullMeasure V p s).bind (erSubsampleChannel V α) =
      erNullMeasure V p (unitIntervalMul s α) := by
  have hΦ : Measurable (fun q : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) ×
      ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) ↦
        (fun e ↦ q.1.1 e && q.2.1 e, fun e ↦ q.1.2 e && q.2.2 e)) := measurable_of_finite _
  rw [erSubsampleChannel, bind_noiseChannel_eq_prod_map _ _ hΦ, erNullMeasure_def,
    erNullMeasure_def]
  set M_q := Measure.pi fun _ : OffDiagSym2 V ↦ bernoulliMeasure true false (unitIntervalMul p s)
  set M_α := Measure.pi fun _ : OffDiagSym2 V ↦ bernoulliMeasure true false α
  have hrew : (fun q : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) ×
      ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) ↦
        (fun e ↦ q.1.1 e && q.2.1 e, fun e ↦ q.1.2 e && q.2.2 e)) =
      Prod.map
        (fun p : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) ↦ fun e ↦ p.1 e && p.2 e)
        (fun p : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) ↦ fun e ↦ p.1 e && p.2 e) ∘
        (fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) := rfl
  rw [hrew, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    prodProdProdComm_map M_q M_q M_α M_α,
    ← Measure.map_prod_map (M_q.prod M_α) (M_q.prod M_α)
      (measurable_of_finite _) (measurable_of_finite _),
    pi_prod_pi_map _ _ (g := fun x : Bool × Bool ↦ x.1 && x.2) (measurable_of_finite _)]
  simp_rw [bernoulliMeasure_subsample_edge]
  rw [show unitIntervalMul (unitIntervalMul p s) α = unitIntervalMul p (unitIntervalMul s α) from
    Subtype.ext (by simp [mul_assoc])]

private lemma erPlantedCondMeasure_bind_subsample (V : Type*) [Fintype V] [DecidableEq V]
    (p s α : unitInterval) (π : Equiv.Perm V) :
    (erPlantedCondMeasure V p s π).bind (erSubsampleChannel V α) =
      erPlantedCondMeasure V p (unitIntervalMul s α) π := by
  have hΦ : Measurable (fun q : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) ×
      ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) ↦
        (fun e ↦ q.1.1 e && q.2.1 e, fun e ↦ q.1.2 e && q.2.2 e)) := measurable_of_finite _
  rw [erSubsampleChannel, bind_noiseChannel_eq_prod_map _ _ hΦ, erPlantedCondMeasure_def,
    erPlantedCondMeasure_def]
  set M_α := Measure.pi fun _ : OffDiagSym2 V ↦ bernoulliMeasure true false α
  have hrel : M_α.prod M_α = (M_α.prod M_α).map (Prod.map id (relabelGraph π⁻¹)) := by
    rw [← Measure.map_prod_map M_α M_α measurable_id (measurable_relabelGraph π⁻¹),
      Measure.map_id, pi_map_relabelGraph _ π⁻¹]
  have hpairs : M_α.prod M_α =
      (Measure.pi fun _ : OffDiagSym2 V ↦
        (bernoulliMeasure true false α).prod (bernoulliMeasure true false α)).map
        (MeasurableEquiv.arrowProdEquivProdArrow Bool Bool (OffDiagSym2 V)) :=
    (measurePreserving_arrowProdEquivProdArrow Bool Bool (OffDiagSym2 V)
      (fun _ ↦ bernoulliMeasure true false α) (fun _ ↦ bernoulliMeasure true false α)).map_eq.symm
  conv_lhs => arg 2; arg 2; rw [hrel, hpairs]
  rw [Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _),
    Measure.map_map hΦ (measurable_of_finite _)]
  let g_edge : (Bool × Bool) × (Bool × Bool) → Bool × Bool :=
    fun x ↦ (x.1.1 && x.2.1, x.1.2 && x.2.2)
  have hcomp : ((fun q : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) ×
        ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) ↦
          (fun e ↦ q.1.1 e && q.2.1 e, fun e ↦ q.1.2 e && q.2.2 e)) ∘
      Prod.map (fun f : OffDiagSym2 V → Bool × Bool ↦
          (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2))
        (Prod.map id (relabelGraph π⁻¹) ∘
          MeasurableEquiv.arrowProdEquivProdArrow Bool Bool (OffDiagSym2 V))) =
      (fun h : OffDiagSym2 V → Bool × Bool ↦
        (fun e ↦ (h e).1, fun e ↦ (h ((graphEdgePerm π)⁻¹ e)).2)) ∘
      (fun r : (OffDiagSym2 V → Bool × Bool) × (OffDiagSym2 V → Bool × Bool) ↦
        fun e ↦ g_edge (r.1 e, r.2 e)) := by funext ⟨f, g⟩; ext e <;> rfl
  rw [hcomp, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    pi_prod_pi_map _ _ (g := g_edge) (measurable_of_finite _)]
  dsimp only [g_edge]; simp_rw [correlatedBernoulli_subsample_edge]

/-- **Erdős–Rényi `probTvDist` monotonicity in `s`** (`main.tex:2685-2690`). -/
theorem probTvDist_erPlanted_mono (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (p : unitInterval) {s s' : unitInterval} (hss' : (s' : ℝ) ≤ (s : ℝ)) :
    probTvDist (erPlantedMeasure V p s') (erNullMeasure V p s') ≤
      probTvDist (erPlantedMeasure V p s) (erNullMeasure V p s) := by
  rcases s.2.1.eq_or_lt with hs0 | hs_pos
  · have hs'0 : s' = s := Subtype.ext (le_antisymm (hss'.trans_eq hs0.symm) s'.2.1 |>.trans hs0)
    subst hs'0; exact le_rfl
  · let α : unitInterval :=
      ⟨(s' : ℝ) / (s : ℝ), div_nonneg s'.2.1 hs_pos.le, (div_le_one hs_pos).mpr hss'⟩
    have hsα : unitIntervalMul s α = s' := Subtype.ext (mul_div_cancel₀ (s' : ℝ) hs_pos.ne')
    have hΦ : Measurable (fun q : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) ×
        ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) ↦
          (fun e ↦ q.1.1 e && q.2.1 e, fun e ↦ q.1.2 e && q.2.2 e)) := measurable_of_finite _
    have hmeas_ch : Measurable (erSubsampleChannel V α) := measurable_noiseChannel _ hΦ
    have hprob_ch : ∀ q, IsProbabilityMeasure (erSubsampleChannel V α q) :=
      isProbabilityMeasure_noiseChannel _ hΦ
    have hbind_P : (erPlantedMeasure V p s).bind (erSubsampleChannel V α) =
        erPlantedMeasure V p s' := by
      change ((Equiv.Perm.uniformMeasure V).bind (erPlantedCondMeasure V p s)).bind
        (erSubsampleChannel V α) =
        (Equiv.Perm.uniformMeasure V).bind (erPlantedCondMeasure V p s')
      rw [Measure.bind_bind (measurable_of_finite _).aemeasurable hmeas_ch.aemeasurable]
      congr 1; funext π; rw [erPlantedCondMeasure_bind_subsample, hsα]
    have hbind_Q : (erNullMeasure V p s).bind (erSubsampleChannel V α) = erNullMeasure V p s' := by
      rw [erNullMeasure_bind_subsample, hsα]
    rw [← hbind_P, ← hbind_Q]
    exact probTvDist_bind_le (erPlantedMeasure V p s) (erNullMeasure V p s) hmeas_ch hprob_ch

/-- Unlabeled counterpart of `probTvDist_erPlanted_mono`. -/
theorem probTvDist_erUnlabeledPlanted_mono (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (p : unitInterval) {s s' : unitInterval} (hss' : (s' : ℝ) ≤ (s : ℝ)) :
    probTvDist (erUnlabeledPlantedMeasure V p s') (erUnlabeledNullMeasure V p s') ≤
      probTvDist (erUnlabeledPlantedMeasure V p s) (erUnlabeledNullMeasure V p s) := by
  rw [probTvDist_erUnlabeled_eq, probTvDist_erUnlabeled_eq]
  exact probTvDist_erPlanted_mono V p hss'

end Monotonicity

/-! ### 3. Appendix C Concentration Inequalities (`lmm:hw` and Binomial Chernoff + Lambert `W`) -/

section Concentration

private lemma measurable_finset_sum_real {X α : Type*} [MeasurableSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Measurable (f a)) :
    Measurable (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using measurable_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact measurable_add.comp ((hf a (Finset.mem_insert_self a s)).prodMk
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)))

private lemma measurable_bilinear_pair {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (c : ℝ) :
    Measurable (fun f : ι → ℝ × ℝ ↦ (∑ i : ι, ∑ j : ι, (f i).1 * M i j * (f j).2) - c) := by
  have hsum : Measurable (fun f : ι → ℝ × ℝ ↦ ∑ i : ι, ∑ j : ι, (f i).1 * M i j * (f j).2) :=
    measurable_finset_sum_real Finset.univ fun i _ ↦
      measurable_finset_sum_real Finset.univ fun j _ ↦
        measurable_mul.comp ((measurable_mul.comp
          ((measurable_fst.comp (measurable_pi_apply i)).prodMk measurable_const)).prodMk
          (measurable_snd.comp (measurable_pi_apply j)))
  exact measurable_sub.comp (hsum.prodMk measurable_const)

private noncomputable def hwBlockMatrix {ι : Type*} (ρ : ℝ) (M : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (ρ • M) (√(1 - ρ ^ 2) • M) 0 0

private lemma hwBlockMatrix_trace {ι : Type*} [Fintype ι] (ρ : ℝ) (M : Matrix ι ι ℝ) :
    (hwBlockMatrix ρ M).trace = ρ * M.trace := by
  simp only [hwBlockMatrix, Matrix.trace, Matrix.diag, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.zero_apply,
    smul_eq_mul, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]

private lemma hwBlockMatrix_sum_sq {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (M : Matrix ι ι ℝ) :
    (∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, hwBlockMatrix ρ M a b ^ 2) = ∑ i : ι, ∑ j : ι, M i j ^ 2 := by
  have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  rw [Fintype.sum_sum_type]
  have hsecond : (∑ x : ι, ∑ b : ι ⊕ ι, hwBlockMatrix ρ M (Sum.inr x) b ^ 2) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [Fintype.sum_sum_type]; simp [hwBlockMatrix]
  rw [hsecond, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (ρ * M i j) ^ 2 + (√(1 - ρ ^ 2) * M i j) ^ 2 = M i j ^ 2
  rw [mul_pow, mul_pow, Real.sq_sqrt h1]; ring

private lemma hwBlockMatrix_opNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : Matrix ι ι ℝ) : ‖hwBlockMatrix ρ M‖ ≤ ‖M‖ := by
  have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun w ↦ ?_
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ (WithLp.ofLp w) (Sum.inl i)
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ (WithLp.ofLp w) (Sum.inr i)
  let z : EuclideanSpace ℝ ι := ρ • u + √(1 - ρ ^ 2) • v
  have hvec : WithLp.ofLp (((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
      (hwBlockMatrix ρ M)) w) = Sum.elim (M *ᵥ WithLp.ofLp z) 0 := by
    ext (i | i)
    · change (hwBlockMatrix ρ M *ᵥ WithLp.ofLp w) (Sum.inl i) = (M *ᵥ WithLp.ofLp z) i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hwBlockMatrix,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul,
        z, u, v, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply]
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · change (hwBlockMatrix ρ M *ᵥ WithLp.ofLp w) (Sum.inr i) = 0
      simp [Matrix.mulVec, dotProduct, hwBlockMatrix]
  have hnorm_lhs : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
      (hwBlockMatrix ρ M)) w‖ = ‖WithLp.toLp 2 (M *ᵥ WithLp.ofLp z)‖ := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, hvec, Fintype.sum_sum_type]; simp
  have hz_le : ‖z‖ ≤ ‖w‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg w)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    simp only [Real.norm_eq_abs, sq_abs, z, u, v, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
    set a := (WithLp.ofLp w) (Sum.inl j); set b := (WithLp.ofLp w) (Sum.inr j)
    have hsum1 : ρ ^ 2 + (√(1 - ρ ^ 2)) ^ 2 = 1 := by rw [Real.sq_sqrt h1]; ring
    nlinarith [sq_nonneg (√(1 - ρ ^ 2) * a - ρ * b)]
  exact hnorm_lhs.trans_le ((M.l2_opNorm_mulVec z).trans
    (mul_le_mul_of_nonneg_left hz_le (norm_nonneg M)))

/-- **Master sub-gamma MGF bound for correlated Gaussian bilinear forms** (`lmm:hw`):
for mutually independent `(X i, Y i) ~ bivariateGaussian ρ` (`|ρ| ≤ 1`) and any matrix `M`,
`∑ i, ∑ j, X i * M i j * Y j - ρ * M.trace` has a two-sided sub-gamma MGF with parameters
`(32 * ∑∑ M i j ^ 2, 8 * ‖M‖₊)`. -/
theorem hasTwoSidedSubGammaMGF_bilinear_bivariateGaussian {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    {ρ : ℝ} (hρ : |ρ| ≤ 1) {X Y : ι → Ω → ℝ}
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (bivariateGaussian ρ) P)
    (M : Matrix ι ι ℝ) :
    HasTwoSidedSubGammaMGF
      (fun ω ↦ (∑ i : ι, ∑ j : ι, X i ω * M i j * Y j ω) - ρ * M.trace)
      (32 * Real.toNNReal (∑ i : ι, ∑ j : ι, M i j ^ 2)) (8 * ‖M‖₊) P := by
  let μ_2n : Measure (ι ⊕ ι → ℝ) := Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1
  let Z_coord : (ι ⊕ ι) → (ι ⊕ ι → ℝ) → ℝ := fun a w ↦ w a
  have hind_Z : iIndepFun Z_coord μ_2n := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hlaw_Z : ∀ a : ι ⊕ ι, HasLaw (Z_coord a) (gaussianReal 0 1) μ_2n := fun a ↦
    ⟨(measurable_pi_apply a).aemeasurable, (measurePreserving_eval _ a).map_eq⟩
  let B := hwBlockMatrix ρ M
  have hsg_B := hasTwoSidedSubGammaMGF_quadForm_sub_trace_gaussian hind_Z hlaw_Z B
  have hmono : HasTwoSidedSubGammaMGF (fun w ↦ quadForm B Z_coord w - B.trace)
      (32 * Real.toNNReal (∑ i : ι, ∑ j : ι, M i j ^ 2)) (8 * ‖M‖₊) μ_2n := by
    refine hsg_B.mono (by rw [hwBlockMatrix_sum_sq hρ M]) ?_
    have hle : ‖B‖₊ ≤ ‖M‖₊ := by exact_mod_cast hwBlockMatrix_opNorm_le hρ M
    exact mul_le_mul' le_rfl hle
  let ψ : (ι ⊕ ι → ℝ) → (ι → ℝ × ℝ) :=
    fun w i ↦ (w (Sum.inl i), ρ * w (Sum.inl i) + √(1 - ρ ^ 2) * w (Sum.inr i))
  have hψ_meas : Measurable ψ := measurable_pi_iff.mpr fun i ↦
    (measurable_pi_apply (Sum.inl i)).prodMk <| measurable_linComb ρ (√(1 - ρ ^ 2))
      (measurable_pi_apply (Sum.inl i)) (measurable_pi_apply (Sum.inr i))
  have hψ_pair : Measurable
      (fun p : (ι → ℝ) × (ι → ℝ) ↦ fun i ↦ (p.1 i, ρ * p.1 i + √(1 - ρ ^ 2) * p.2 i)) :=
    measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk <|
      measurable_linComb ρ (√(1 - ρ ^ 2))
        ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)
  have hmap_ψ : μ_2n.map ψ = Measure.pi fun _ : ι ↦ bivariateGaussian ρ := by
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    let e_sum := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι ↦ ℝ)
    have hmp_sum : MeasurePreserving e_sum μ_2n
        ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : ι ↦ gaussianReal 0 1)) :=
      measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ ι ↦ gaussianReal 0 1)
    have hψ_eq : ψ = (fun p : (ι → ℝ) × (ι → ℝ) ↦
        fun i ↦ (p.1 i, ρ * p.1 i + √(1 - ρ ^ 2) * p.2 i)) ∘ e_sum := rfl
    rw [hψ_eq, ← Measure.map_map hψ_pair e_sum.measurable, hmp_sum.map_eq,
      pi_prod_pi_map (gaussianReal 0 1) (gaussianReal 0 1)
        (measurable_fst.prodMk (measurable_linComb ρ _ measurable_fst measurable_snd))]
    simp_rw [← bivariateGaussian_def ρ]; rw [Measure.pi_pi]
  let F_pair : (ι → ℝ × ℝ) → ℝ :=
    fun f ↦ (∑ i : ι, ∑ j : ι, (f i).1 * M i j * (f j).2) - ρ * M.trace
  have hF_meas : Measurable F_pair := measurable_bilinear_pair M (ρ * M.trace)
  have hquad_eq : (fun w ↦ quadForm B Z_coord w - B.trace) = F_pair ∘ ψ := by
    funext w
    change quadForm B Z_coord w - B.trace =
      (∑ i : ι, ∑ j : ι, (ψ w i).1 * M i j * (ψ w j).2) - ρ * M.trace
    rw [quadForm_def, hwBlockMatrix_trace ρ M]; congr 1
    change (∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, hwBlockMatrix ρ M a b * w a * w b) = _
    rw [Fintype.sum_sum_type]
    have h2 : (∑ i : ι, ∑ b : ι ⊕ ι, hwBlockMatrix ρ M (Sum.inr i) b * w (Sum.inr i) * w b) =
        0 := Finset.sum_eq_zero fun i _ ↦ by rw [Fintype.sum_sum_type]; simp [hwBlockMatrix]
    rw [h2, add_zero]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (ρ * M i j) * w (Sum.inl i) * w (Sum.inl j) +
        (√(1 - ρ ^ 2) * M i j) * w (Sum.inl i) * w (Sum.inr j) =
      w (Sum.inl i) * M i j * (ρ * w (Sum.inl j) + √(1 - ρ ^ 2) * w (Sum.inr j))
    ring
  have htuple_aem : AEMeasurable (fun ω i ↦ (X i ω, Y i ω)) P :=
    AEMeasurable.of_eval fun i ↦
      (measurable_fst.comp_aemeasurable (hlaw i).1).prodMk
        (measurable_snd.comp_aemeasurable (hlaw i).1)
  have htarget_eq : (fun ω ↦ (∑ i : ι, ∑ j : ι, X i ω * M i j * Y j ω) - ρ * M.trace) =
      F_pair ∘ fun ω i ↦ (X i ω, Y i ω) := by funext ω; dsimp only [F_pair, Function.comp_apply]
  have htarget_aem : AEMeasurable
      (fun ω ↦ (∑ i : ι, ∑ j : ι, X i ω * M i j * Y j ω) - ρ * M.trace) P := by
    rw [htarget_eq]; exact hF_meas.comp_aemeasurable htuple_aem
  have hmodel_meas : Measurable (fun w ↦ quadForm B Z_coord w - B.trace) := by
    rw [hquad_eq]; exact hF_meas.comp hψ_meas
  have hmap_eq : P.map (fun ω ↦ (∑ i : ι, ∑ j : ι, X i ω * M i j * Y j ω) - ρ * M.trace) =
      μ_2n.map (fun w ↦ quadForm B Z_coord w - B.trace) := by
    rw [htarget_eq, ← AEMeasurable.map_map_of_aemeasurable hF_meas.aemeasurable htuple_aem,
      (hind.hasLaw_pi hlaw).map_eq, ← hmap_ψ, Measure.map_map hF_meas hψ_meas, hquad_eq]
  rw [← HasTwoSidedSubGammaMGF.id_map_iff htarget_aem, hmap_eq]
  exact (HasTwoSidedSubGammaMGF.id_map_iff hmodel_meas.aemeasurable).mpr hmono

/-- **Lemma `lmm:hw` (`eq:hw_bilinear`, quantile form)**: for mutually independent
`(X i, Y i) ~ bivariateGaussian ρ` (`|ρ| ≤ 1`), any deterministic matrix `M : Matrix ι ι ℝ`,
and any `0 < δ ≤ 1`, with probability at least `1 - 2 * δ`,
`|∑ i, ∑ j, X i * M i j * Y j - ρ * M.trace| ≤
  8 * (√(∑ i, ∑ j, M i j ^ 2) * √(log (1 / δ)) + ‖M‖ * log (1 / δ))`. -/
theorem bilinearHansonWright_quantile {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : ℝ} (hρ : |ρ| ≤ 1) {X Y : ι → Ω → ℝ}
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (bivariateGaussian ρ) P)
    (M : Matrix ι ι ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - 2 * δ ≤ P.real {ω |
      |(∑ i : ι, ∑ j : ι, X i ω * M i j * Y j ω) - ρ * M.trace| ≤
        8 * (√(∑ i : ι, ∑ j : ι, M i j ^ 2) * √(Real.log (1 / δ)) +
          ‖M‖ * Real.log (1 / δ))} := by
  have hs : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hsg := hasTwoSidedSubGammaMGF_bilinear_bivariateGaussian hρ hind hlaw M
  have htail := hsg.measureReal_abs_gt_quantile_le hs
  have hsum_nn : 0 ≤ ∑ i : ι, ∑ j : ι, M i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h64 : √(64 : ℝ) = 8 := by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hq_eq : √(2 * ((32 * Real.toNNReal (∑ i : ι, ∑ j : ι, M i j ^ 2) : ℝ≥0) : ℝ) *
        Real.log (1 / δ)) + ((8 * ‖M‖₊ : ℝ≥0) : ℝ) * Real.log (1 / δ) =
      8 * (√(∑ i : ι, ∑ j : ι, M i j ^ 2) * √(Real.log (1 / δ)) + ‖M‖ * Real.log (1 / δ)) := by
    push_cast
    rw [Real.coe_toNNReal _ hsum_nn,
      show 2 * (32 * ∑ i : ι, ∑ j : ι, M i j ^ 2) * Real.log (1 / δ) =
        64 * ((∑ i : ι, ∑ j : ι, M i j ^ 2) * Real.log (1 / δ)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64), Real.sqrt_mul hsum_nn, h64]; ring
  rw [hq_eq, show Real.exp (-Real.log (1 / δ)) = δ by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]] at htail
  set Z : Ω → ℝ := fun ω ↦ (∑ i : ι, ∑ j : ι, X i ω * M i j * Y j ω) - ρ * M.trace
  set Q_val : ℝ := 8 * (√(∑ i : ι, ∑ j : ι, M i j ^ 2) * √(Real.log (1 / δ)) +
    ‖M‖ * Real.log (1 / δ))
  have htuple_aem : AEMeasurable (fun ω i ↦ (X i ω, Y i ω)) P :=
    AEMeasurable.of_eval fun i ↦
      (measurable_fst.comp_aemeasurable (hlaw i).1).prodMk
        (measurable_snd.comp_aemeasurable (hlaw i).1)
  have hZ_eq : Z = (fun f : ι → ℝ × ℝ ↦ (∑ i : ι, ∑ j : ι, (f i).1 * M i j * (f j).2) -
      ρ * M.trace) ∘ fun ω i ↦ (X i ω, Y i ω) := by funext ω; dsimp only [Z, Function.comp_apply]
  have hZ_aem : AEMeasurable Z P := by
    rw [hZ_eq]; exact (measurable_bilinear_pair M (ρ * M.trace)).comp_aemeasurable htuple_aem
  have hnm : NullMeasurableSet {ω | |Z ω| ≤ Q_val} P :=
    (continuous_abs.measurable.comp_aemeasurable hZ_aem).nullMeasurable measurableSet_Iic
  have hprob_compl : P.real {ω | Q_val < |Z ω|} = 1 - P.real {ω | |Z ω| ≤ Q_val} := by
    rw [show {ω | Q_val < |Z ω|} = {ω | |Z ω| ≤ Q_val}ᶜ by ext ω; simp,
      probReal_compl_eq_one_sub₀ hnm]
  linarith

/-- **Bilinear Hanson–Wright exponential tail inequality**: two-regime `min` bound for correlated
standard Gaussian vectors (`M ≠ 0`). -/
theorem bilinearHansonWright_tail {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    {ρ : ℝ} (hρ : |ρ| ≤ 1) {X Y : ι → Ω → ℝ}
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (bivariateGaussian ρ) P)
    {M : Matrix ι ι ℝ} (hM : M ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |(∑ i : ι, ∑ j : ι, X i ω * M i j * Y j ω) - ρ * M.trace|} ≤
      2 * Real.exp (-(1 / 128 : ℝ) *
        min (t ^ 2 / ∑ i : ι, ∑ j : ι, M i j ^ 2) (t / ‖M‖)) := by
  have hsg := hasTwoSidedSubGammaMGF_bilinear_bivariateGaussian hρ hind hlaw M
  have hsum_nn : 0 ≤ ∑ i : ι, ∑ j : ι, M i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_pos : 0 < ∑ i : ι, ∑ j : ι, M i j ^ 2 := by
    by_contra hle; apply hM; ext i j
    have h0 : ∑ i' : ι, ∑ j' : ι, M i' j' ^ 2 = 0 := le_antisymm (not_lt.mp hle) hsum_nn
    have hi : ∑ j' : ι, M i j' ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
  have hnorm_pos : 0 < ‖M‖ := norm_pos_iff.mpr hM
  refine (hsg.measureReal_abs_ge_le ht).trans ?_
  rw [show ((32 * Real.toNNReal (∑ i : ι, ∑ j : ι, M i j ^ 2) : ℝ≥0) : ℝ) =
      32 * ∑ i : ι, ∑ j : ι, M i j ^ 2 by push_cast; rw [Real.coe_toNNReal _ hsum_nn],
    show ((8 * ‖M‖₊ : ℝ≥0) : ℝ) = 8 * ‖M‖ by push_cast; rfl]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  set F := ∑ i : ι, ∑ j : ι, M i j ^ 2
  rcases le_total (t ^ 2 / F) (t / ‖M‖) with hmin | hmin
  · rw [min_eq_left hmin]
    have h1 : ‖M‖ * t ≤ F := by
      rcases ht.eq_or_lt with rfl | ht_pos
      · simp [hsum_pos.le]
      · exact le_of_mul_le_mul_left (by
          simpa [sq, mul_assoc, mul_comm] using (div_le_div_iff₀ hsum_pos hnorm_pos).mp hmin) ht_pos
    rw [show -(1 / 128 : ℝ) * (t ^ 2 / F) = -(t ^ 2 / (128 * F)) by ring, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
  · rw [min_eq_right hmin]
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    · have hF_le : F ≤ ‖M‖ * t := le_of_mul_le_mul_left (by
        simpa [sq, mul_assoc, mul_comm] using (div_le_div_iff₀ hnorm_pos hsum_pos).mp hmin) ht_pos
      rw [show -(1 / 128 : ℝ) * (t / ‖M‖) = -(t / (128 * ‖M‖)) by ring, neg_div, neg_le_neg_iff]
      calc t / (128 * ‖M‖) = t ^ 2 / (128 * ‖M‖ * t) := by field_simp [ht_pos.ne']
        _ ≤ t ^ 2 / (2 * (32 * F + 8 * ‖M‖ * t)) :=
            div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by nlinarith)

/-- **Specialization of Lemma `lmm:hw` to `M = 1` (`main.tex:2359`)**: for `Nonempty ι`,
mutually independent `(X i, Y i) ~ bivariateGaussian ρ` (`|ρ| ≤ 1`), and `t ≥ 0`,
`P(∑ i, X i * Y i ≤ ρ * card ι - t) ≤ 2 * exp (-(1 / 128) * min (t ^ 2 / card ι) t)`. -/
theorem bilinearHansonWright_sum_mul_le {ι Ω : Type*}
    [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : ℝ} (hρ : |ρ| ≤ 1) {X Y : ι → Ω → ℝ}
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) (bivariateGaussian ρ) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∑ i : ι, X i ω * Y i ω ≤ ρ * (Fintype.card ι : ℝ) - t} ≤
      2 * Real.exp (-(1 / 128 : ℝ) * min (t ^ 2 / (Fintype.card ι : ℝ)) t) := by
  classical
  let M : Matrix ι ι ℝ := 1
  have hM_ne : M ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    intro h0; have := congr_fun (congr_fun h0 i₀) i₀; simp [M] at this
  have htr : M.trace = (Fintype.card ι : ℝ) := by simp [M, Matrix.trace, Matrix.diag]
  have hF : (∑ i : ι, ∑ j : ι, M i j ^ 2) = (Fintype.card ι : ℝ) := by simp [M, Matrix.one_apply]
  have hnorm_le : ‖M‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hnorm_pos : 0 < ‖M‖ := norm_pos_iff.mpr hM_ne
  have hbilin (ω : Ω) : (∑ i : ι, ∑ j : ι, X i ω * M i j * Y j ω) = ∑ i : ι, X i ω * Y i ω :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [M, hji.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [M]
  have hsub : {ω | ∑ i : ι, X i ω * Y i ω ≤ ρ * (Fintype.card ι : ℝ) - t} ⊆
      {ω | t ≤ |(∑ i : ι, ∑ j : ι, X i ω * M i j * Y j ω) - ρ * M.trace|} := fun ω hω ↦ by
    change ∑ i : ι, X i ω * Y i ω ≤ ρ * (Fintype.card ι : ℝ) - t at hω
    change t ≤ |(∑ i : ι, ∑ j : ι, X i ω * M i j * Y j ω) - ρ * M.trace|
    rw [hbilin, htr]; exact le_trans (by linarith) (neg_le_abs _)
  refine (measureReal_mono hsub).trans ((bilinearHansonWright_tail hρ hind hlaw hM_ne ht).trans ?_)
  rw [hF]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  have ht_div : t ≤ t / ‖M‖ := (le_div_iff₀ hnorm_pos).mpr (by nlinarith)
  linarith [min_le_min_left (t ^ 2 / (Fintype.card ι : ℝ)) ht_div]

/-- **Multiplicative Binomial Chernoff upper-tail bound (`eq:chernoff_binom_right`)**. -/
theorem binomial_chernoff_right (n : ℕ) (p : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    Bin(n, p).real {k : ℕ | (1 + δ) * ((n : ℝ) * (p : ℝ)) ≤ (k : ℝ)} ≤
      Real.exp (-((n : ℝ) * (p : ℝ)) * ((1 + δ) * Real.log (1 + δ) - δ)) := by
  simpa only [mul_comm (n : ℝ) (p : ℝ), bennettRate_def] using
    binomial_real_ge_one_add_mul_le_exp_bennettRate n p hδ

/-- **Multiplicative Binomial Chernoff lower-tail bound (`eq:chernoff_binom_left`)**. -/
theorem binomial_chernoff_left (n : ℕ) (p : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (1 - δ) * ((n : ℝ) * (p : ℝ))} ≤
      Real.exp (-(δ ^ 2 / 2) * ((n : ℝ) * (p : ℝ))) := by
  have hset : {k : ℕ | (k : ℝ) ≤ (1 - δ) * ((n : ℝ) * (p : ℝ))} =
      {k : ℕ | (k : ℝ) ≤ (1 - δ) * ((p : ℝ) * (n : ℝ))} := by rw [mul_comm (n : ℝ) (p : ℝ)]
  rw [hset]; exact (binomial_real_le_one_sub_mul_le_exp n p hδ).trans_eq (by congr 1; ring)

/-- **Binomial Chernoff upper-tail bound with Lambert `W` threshold
(`eq:chernoff_binom_right_Lambert`, `main.tex:10877-10889`)**. -/
theorem binomial_chernoff_right_lambertW {n : ℕ} (hn : 0 < n) {p : unitInterval}
    (hp : 0 < (p : ℝ)) {t : ℝ} (ht : 0 < t) :
    Bin(n, p).real {k : ℕ |
      ((n : ℝ) * (p : ℝ)) *
        Real.exp (1 + Real.lambertW (t / (Real.exp 1 * ((n : ℝ) * (p : ℝ))) - Real.exp (-1))) ≤
        (k : ℝ)} ≤ Real.exp (-t) := by
  set μ : ℝ := (n : ℝ) * (p : ℝ); have hμ : 0 < μ := mul_pos (Nat.cast_pos.mpr hn) hp
  set z : ℝ := t / (Real.exp 1 * μ) - Real.exp (-1)
  have hz_gt : -Real.exp (-1) < z := by
    dsimp [z]; linarith [show 0 < t / (Real.exp 1 * μ) by positivity]
  set w : ℝ := Real.lambertW z; have hw_gt : -1 < w := Real.lambertW_neg_one_lt hz_gt
  set δ : ℝ := Real.exp (1 + w) - 1
  have hδ : 0 ≤ δ := sub_nonneg.mpr (Real.one_le_exp (by linarith))
  have h1δ : 1 + δ = Real.exp (1 + w) := by dsimp [δ]; ring
  have hrate : μ * ((1 + δ) * Real.log (1 + δ) - δ) = t := by
    rw [h1δ, Real.log_exp]; have hw_eq : w * Real.exp w = z := Real.lambertW_mul_exp hz_gt.le
    have h1 : Real.exp 1 * (t / (Real.exp 1 * μ)) = t / μ := by
      field_simp [(Real.exp_pos 1).ne', hμ.ne']
    have h2 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    calc μ * (Real.exp (1 + w) * (1 + w) - (Real.exp (1 + w) - 1))
        = μ * (Real.exp 1 * (w * Real.exp w) + 1) := by rw [Real.exp_add]; ring
      _ = t := by rw [hw_eq]; dsimp [z]; rw [mul_sub, h1, h2]; field_simp [hμ.ne']; ring
  rw [show {k : ℕ | μ * Real.exp (1 + w) ≤ (k : ℝ)} = {k : ℕ | (1 + δ) * μ ≤ (k : ℝ)} by
    rw [h1δ, mul_comm]]
  exact (binomial_chernoff_right n p hδ).trans_eq (by
    change Real.exp (-μ * ((1 + δ) * Real.log (1 + δ) - δ)) = Real.exp (-t); rw [neg_mul, hrate])

end Concentration

end Papers.arxiv_2008_10097
