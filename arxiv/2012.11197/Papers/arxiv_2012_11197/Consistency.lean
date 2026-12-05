module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Shalev, Amichai Painsky, Irad
   Ben-Gal, "Neural Joint Entropy Estimation", arXiv:2012.11197 (v1),
   https://arxiv.org/abs/2012.11197v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11197.UniversalApprox
public import Papers.arxiv_2012_11197.UniformLLN

import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi

/-!
# Neural Joint Entropy Estimation: Strong Consistency of Estimators

Strong consistency of the classical plug-in Shannon entropy estimator, empirical neural classifier
cross-entropy, `NJEE` and its algorithmic infimum minimization, `C-NJEE` and its algorithmic
version, mutual information (`MI`), conditional mutual information (`CMI`), and transfer entropy
(`TE`), together with a concrete non-degenerate intended-domain witness for
"Neural Joint Entropy Estimation" (`arXiv:2012.11197v1`).

## Main declarations

- Plug-in estimator: `plugInEntropyEst_stronglyConsistent`,
  `plugInEntropyEst_stronglyConsistentApprox`.
- Empirical conditional cross-entropy:
  `ae_eventually_abs_empiricalClassifierCE_sub_condEntropyRVReal_le`,
  `empiricalClassifierCE_stronglyConsistentApprox`,
  `ae_eventually_abs_sInf_empiricalClassifierCE_sub_condEntropyRVReal_le`,
  `sInf_empiricalClassifierCE_stronglyConsistentApprox`.
- `NJEE` & algorithmic `NJEE`: `njeeEstimator_approx`, `njeeEstimator_stronglyConsistentApprox`,
  `njeeAlgoEst_approx`, `njeeAlgoEst_stronglyConsistentApprox`,
  `njeeEstimator_plugIn_stronglyConsistentApprox`, `njeeAlgoEst_plugIn_stronglyConsistentApprox`.
- `C-NJEE` & algorithmic `C-NJEE`: `cnjeeEstimator_approx`,
  `cnjeeEstimator_stronglyConsistentApprox`, `cnjeeAlgoEst_approx`,
  `cnjeeAlgoEst_stronglyConsistentApprox`, `cnjeeEstimator_finVec_approx`,
  `cnjeeEstimator_finVec_stronglyConsistentApprox`.
- Information measures: `njeeMIEst_approx`, `njeeMIEst_stronglyConsistentApprox`,
  `njeeMIEst_plugIn_stronglyConsistentApprox`, `cnjeeCMIEst_approx`,
  `cnjeeCMIEst_stronglyConsistentApprox`, `cnjeeTEEst_approx`,
  `cnjeeTEEst_stronglyConsistentApprox`.
- Intended-domain witness: `exists_njee_cnjee_mi_witness`.

## Source correspondence (`main.tex`)

- :
  `ae_eventually_abs_empiricalClassifierCE_sub_condEntropyRVReal_le`,
  `empiricalClassifierCE_stronglyConsistentApprox`,
  `ae_eventually_abs_sInf_empiricalClassifierCE_sub_condEntropyRVReal_le`,
  `sInf_empiricalClassifierCE_stronglyConsistentApprox`.
- : `njeeEstimator_approx`,
  `njeeEstimator_stronglyConsistentApprox`, `njeeEstimator_plugIn_stronglyConsistentApprox`.
- : `njeeAlgoEst_approx`, `njeeAlgoEst_stronglyConsistentApprox`,
  `njeeAlgoEst_plugIn_stronglyConsistentApprox`.
- : `cnjeeEstimator_approx`,
  `cnjeeEstimator_stronglyConsistentApprox`, `cnjeeEstimator_finVec_approx`,
  `cnjeeEstimator_finVec_stronglyConsistentApprox`.
- : `cnjeeAlgoEst_approx`, `cnjeeAlgoEst_stronglyConsistentApprox`.
- : `njeeMIEst_approx`, `njeeMIEst_stronglyConsistentApprox`,
  `njeeMIEst_plugIn_stronglyConsistentApprox`.
- : `cnjeeCMIEst_approx`,
  `cnjeeCMIEst_stronglyConsistentApprox`.
- : `cnjeeTEEst_approx`, `cnjeeTEEst_stronglyConsistentApprox`.

## Formalization Notes

In `arXiv:2012.11197v1`,  (and the strong consistency
definition preceding ) places the sample-size threshold
`n ≥ N` with a deterministic `N` outside the almost-sure quantifier, inheriting the finite-sample
issue at  (counterexamples live in a separate module). This module
formalizes and proves the eventual almost-sure (`∀ᵐ ω, ∃ N, ∀ n ≥ N, ...`) and compact-infimum
strong consistency statements.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix Topology
open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2012_11197

/-! ### Plug-In Entropy Estimator Strong Consistency -/

section PlugInConsistency

/-- **Strong consistency of the classical plug-in Shannon entropy estimator** on any finite
measurable singleton alphabet for a pairwise independent, identically distributed sequence. -/
theorem plugInEntropyEst_stronglyConsistent {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → α} (hX_meas : ∀ k, Measurable (X k))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) :
    IsStronglyConsistentSeq μ (fun n ω ↦ plugInEntropyEst (fun i ↦ X i ω) n)
      (InformationTheory.shannonEntropyRVReal (X 0) μ) := by
  have hind_ae : ∀ a : α, ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ plugInProb (fun i ↦ X i ω) n a) atTop (𝓝 ((μ.map (X 0)).real {a})) := by
    intro a
    let f : α → ℝ := fun x ↦ if x = a then 1 else 0
    have hf_meas : Measurable f :=
      Measurable.ite (measurableSet_singleton a) measurable_const measurable_const
    have hf_int : Integrable (fun ω ↦ f (X 0 ω)) μ := by
      have hbd : ∀ ω, ‖f (X 0 ω)‖ ≤ (1 : ℝ) := fun ω ↦ by
        dsimp [f]
        split_ifs <;> norm_num
      exact Integrable.of_bound (hf_meas.comp (hX_meas 0)).aestronglyMeasurable 1
        (ae_of_all μ hbd)
    have hsl := ProbabilityTheory.strong_law_ae_real (fun i ω ↦ f (X i ω)) hf_int
      (fun i j hij ↦ (hindep hij).comp hf_meas hf_meas) (fun k ↦ (hident k).comp hf_meas)
    have hmean : ∫ ω, f (X 0 ω) ∂μ = (μ.map (X 0)).real {a} := by
      have hfun : (fun ω ↦ f (X 0 ω)) = (X 0 ⁻¹' {a}).indicator 1 := by
        ext ω
        simp [f, Set.indicator]
      rw [hfun, integral_indicator_one ((hX_meas 0) (measurableSet_singleton a)),
        Measure.real, Measure.real, Measure.map_apply (hX_meas 0) (measurableSet_singleton a)]
    filter_upwards [hsl] with ω hω
    have hsum : ∀ n : ℕ, (∑ i ∈ Finset.range n, f (X i ω)) / (n : ℝ) =
        plugInProb (fun i ↦ X i ω) n a := fun n ↦ by
      rw [plugInProb_def]
      congr 1
      simp only [f, Finset.sum_boole]
    simpa only [hsum, hmean] using hω
  filter_upwards [ae_all_iff.mpr hind_ae] with ω hω
  rw [InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyReal_def]
  simp_rw [plugInEntropyEst_def]
  exact tendsto_finsetSum Finset.univ fun a _ ↦
    Real.continuous_negMulLog.continuousAt.tendsto.comp (hω a)

/-- Approximation-style strong consistency (`IsStronglyConsistentApprox`) of the plug-in Shannon
entropy estimator indexed by any nonempty parameter type `K`. -/
theorem plugInEntropyEst_stronglyConsistentApprox {Ω α K : Type*} [MeasurableSpace Ω] [Fintype α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty K] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → α} (hX_meas : ∀ k, Measurable (X k))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) :
    IsStronglyConsistentApprox μ (fun (_ : K) n ω ↦ plugInEntropyEst (fun i ↦ X i ω) n)
      (InformationTheory.shannonEntropyRVReal (X 0) μ) :=
  isStronglyConsistentApprox_of_seq (plugInEntropyEst_stronglyConsistent hX_meas hindep hident)

end PlugInConsistency

/-! ### Empirical Conditional Cross-Entropy Consistency -/

section EmpiricalCEConsistency

private lemma abs_sub_le_add_of_le {x y z a b : ℝ} (h1 : |y - x| ≤ a) (h2 : |z - y| ≤ b) :
    |x - z| ≤ a + b := by
  rw [abs_sub_comm x z]
  linarith [abs_sub_le z y x]

/-- Fixed-network eventual almost-sure conditional entropy approximation by empirical classifier
cross-entropy for a `Real.sigmoid`-activated `SoftmaxClassifierNet`. -/
theorem ae_eventually_abs_empiricalClassifierCE_sub_condEntropyRVReal_le {Ω α : Type*}
    [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {d a_y : ℕ} [NeZero a_y] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → Ω → α}
    {Y : ℕ → Ω → Fin a_y} (hU_meas : ∀ k, Measurable (U k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (U i ω, Y i ω)) (fun ω ↦ (U j ω, Y j ω)) μ)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (U k ω, Y k ω)) (fun ω ↦ (U 0 ω, Y 0 ω)) μ μ)
    (φ : α → Fin d → ℝ) (hφ : Function.Injective φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N_hid : ℕ) (R : ℝ) (net : SoftmaxClassifierNet d N_hid a_y),
      0 < N_hid ∧ 0 ≤ R ∧
      net.toParam ∈ paramBox (SoftmaxClassifierNet.paramDim d N_hid a_y) R ∧
      |classifierCE μ (φ ∘ U 0) (Y 0) (net.prob Real.sigmoid) -
        InformationTheory.condEntropyRVReal (Y 0) (U 0) μ| ≤ ε / 2 ∧
      ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
        |InformationTheory.condEntropyRVReal (Y 0) (U 0) μ -
          empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
            (net.prob Real.sigmoid) n| ≤ ε := by
  obtain ⟨N_hid, R, net, hN, hR, hbox, _, hpop⟩ :=
    exists_softmaxClassifierNet_ce_approx (P := μ) (hU_meas 0).aemeasurable
      (hY_meas 0).aemeasurable φ hφ hε
  have hact : Continuous Real.sigmoid := (NeuralNetwork.contDiff_sigmoid' (k := 0)).continuous
  have hulln := ae_forall_abs_empiricalClassifierCE_sub_classifierCE_le_half hact hU_meas hY_meas
    hindep hident φ (isCompact_paramBox (SoftmaxClassifierNet.paramDim d N_hid a_y) R)
  have hprob_eq : SoftmaxClassifierNet.paramProb d N_hid a_y Real.sigmoid net.toParam =
      net.prob Real.sigmoid := by
    ext x y
    rw [SoftmaxClassifierNet.paramProb_def, SoftmaxClassifierNet.ofParam_toParam]
  refine ⟨N_hid, R, net, hN, hR, hbox, hpop, ?_⟩
  filter_upwards [hulln] with ω hω
  obtain ⟨N, hN_at⟩ := eventually_atTop.mp (hω ε hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hemp := hN_at n hn net.toParam hbox
  rw [hprob_eq] at hemp
  have htri := abs_sub_le_add_of_le hpop hemp
  linarith

/-- Strong consistency (`IsStronglyConsistentApprox`) of empirical classifier cross-entropy over
`Real.sigmoid`-activated `SoftmaxClassifierNet` classifiers. -/
theorem empiricalClassifierCE_stronglyConsistentApprox {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {d a_y : ℕ} [NeZero a_y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → Ω → α} {Y : ℕ → Ω → Fin a_y}
    (hU_meas : ∀ k, Measurable (U k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (U i ω, Y i ω)) (fun ω ↦ (U j ω, Y j ω)) μ)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (U k ω, Y k ω)) (fun ω ↦ (U 0 ω, Y 0 ω)) μ μ)
    (φ : α → Fin d → ℝ) (hφ : Function.Injective φ) :
    IsStronglyConsistentApprox μ
      (fun (κ : Σ N_hid : ℕ, SoftmaxClassifierNet d N_hid a_y) n ω ↦
        empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω) (κ.2.prob Real.sigmoid) n)
      (InformationTheory.condEntropyRVReal (Y 0) (U 0) μ) := by
  intro ε hε δ hδ C hC
  obtain ⟨N_hid, _, net, _, _, _, _, hae⟩ :=
    ae_eventually_abs_empiricalClassifierCE_sub_condEntropyRVReal_le hU_meas hY_meas hindep
      hident φ hφ (by positivity : 0 < C * ε + δ)
  exact ⟨⟨N_hid, net⟩, hae⟩

/-- Eventual almost-sure conditional entropy approximation by the compact parameter-box infimum of
empirical classifier cross-entropy. -/
theorem ae_eventually_abs_sInf_empiricalClassifierCE_sub_condEntropyRVReal_le {Ω α : Type*}
    [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {d a_y : ℕ} [NeZero a_y] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → Ω → α}
    {Y : ℕ → Ω → Fin a_y} (hU_meas : ∀ k, Measurable (U k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (U i ω, Y i ω)) (fun ω ↦ (U j ω, Y j ω)) μ)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (U k ω, Y k ω)) (fun ω ↦ (U 0 ω, Y 0 ω)) μ μ)
    (φ : α → Fin d → ℝ) (hφ : Function.Injective φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N_hid : ℕ) (R : ℝ), 0 < N_hid ∧ 0 ≤ R ∧
      |sInf ((fun θ ↦ classifierCE μ (φ ∘ U 0) (Y 0)
        (SoftmaxClassifierNet.paramProb d N_hid a_y Real.sigmoid θ)) ''
          paramBox (SoftmaxClassifierNet.paramDim d N_hid a_y) R) -
        InformationTheory.condEntropyRVReal (Y 0) (U 0) μ| ≤ ε / 2 ∧
      ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
        |InformationTheory.condEntropyRVReal (Y 0) (U 0) μ -
          sInf ((fun θ ↦ empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
            (SoftmaxClassifierNet.paramProb d N_hid a_y Real.sigmoid θ) n) ''
              paramBox (SoftmaxClassifierNet.paramDim d N_hid a_y) R)| ≤ ε := by
  obtain ⟨N_hid, R, net, hN, hR, hbox, hle_net, hpop_net⟩ :=
    exists_softmaxClassifierNet_ce_approx (P := μ) (hU_meas 0).aemeasurable
      (hY_meas 0).aemeasurable φ hφ hε
  let Θ := paramBox (SoftmaxClassifierNet.paramDim d N_hid a_y) R
  have hΘ : IsCompact Θ := isCompact_paramBox _ R
  have hΘ_ne : Θ.Nonempty := nonempty_paramBox _ hR
  have hlb : ∀ θ : Fin (SoftmaxClassifierNet.paramDim d N_hid a_y) → ℝ,
      InformationTheory.condEntropyRVReal (Y 0) (U 0) μ ≤
        classifierCE μ (φ ∘ U 0) (Y 0)
          (SoftmaxClassifierNet.paramProb d N_hid a_y Real.sigmoid θ) := fun θ ↦
    condEntropyRVReal_le_classifierCE (hU_meas 0).aemeasurable (hY_meas 0).aemeasurable φ
      (fun u y ↦ (SoftmaxClassifierNet.ofParam d N_hid a_y θ).prob_pos Real.sigmoid (φ u) y)
      (fun u ↦ (SoftmaxClassifierNet.ofParam d N_hid a_y θ).sum_prob_eq_one Real.sigmoid (φ u))
  have hbdd : BddBelow ((fun θ ↦ classifierCE μ (φ ∘ U 0) (Y 0)
      (SoftmaxClassifierNet.paramProb d N_hid a_y Real.sigmoid θ)) '' Θ) :=
    ⟨InformationTheory.condEntropyRVReal (Y 0) (U 0) μ, by rintro _ ⟨θ, _, rfl⟩; exact hlb θ⟩
  have hsInf_ge : InformationTheory.condEntropyRVReal (Y 0) (U 0) μ ≤
      sInf ((fun θ ↦ classifierCE μ (φ ∘ U 0) (Y 0)
        (SoftmaxClassifierNet.paramProb d N_hid a_y Real.sigmoid θ)) '' Θ) :=
    le_csInf (hΘ_ne.image _) (by rintro _ ⟨θ, _, rfl⟩; exact hlb θ)
  have hprob_eq : SoftmaxClassifierNet.paramProb d N_hid a_y Real.sigmoid net.toParam =
      net.prob Real.sigmoid := by
    ext x y
    rw [SoftmaxClassifierNet.paramProb_def, SoftmaxClassifierNet.ofParam_toParam]
  have hsInf_le : sInf ((fun θ ↦ classifierCE μ (φ ∘ U 0) (Y 0)
      (SoftmaxClassifierNet.paramProb d N_hid a_y Real.sigmoid θ)) '' Θ) ≤
      classifierCE μ (φ ∘ U 0) (Y 0) (net.prob Real.sigmoid) := by
    refine csInf_le hbdd ⟨net.toParam, hbox, ?_⟩
    dsimp only
    rw [hprob_eq]
  have hsInf_pop : |sInf ((fun θ ↦ classifierCE μ (φ ∘ U 0) (Y 0)
      (SoftmaxClassifierNet.paramProb d N_hid a_y Real.sigmoid θ)) '' Θ) -
      InformationTheory.condEntropyRVReal (Y 0) (U 0) μ| ≤ ε / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hsInf_ge)]
    rw [abs_of_nonneg (sub_nonneg.mpr hle_net)] at hpop_net
    linarith
  have hact : Continuous Real.sigmoid := (NeuralNetwork.contDiff_sigmoid' (k := 0)).continuous
  have hae_lim := ae_tendsto_sInf_empiricalClassifierCE_paramProb hact hU_meas hY_meas hindep
    hident φ hΘ hΘ_ne
  refine ⟨N_hid, R, hN, hR, hsInf_pop, ?_⟩
  filter_upwards [hae_lim] with ω hω
  obtain ⟨N, hN_at⟩ := Metric.tendsto_atTop.mp hω (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist := (hN_at n hn).le
  rw [Real.dist_eq] at hdist
  have htri := abs_sub_le_add_of_le hsInf_pop hdist
  change |InformationTheory.condEntropyRVReal (Y 0) (U 0) μ -
    sInf ((fun θ ↦ empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
      (SoftmaxClassifierNet.paramProb d N_hid a_y Real.sigmoid θ) n) '' Θ)| ≤ ε
  linarith

/-- Strong consistency (`IsStronglyConsistentApprox`) of the compact parameter-box infimum of
empirical classifier cross-entropy. -/
theorem sInf_empiricalClassifierCE_stronglyConsistentApprox {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {d a_y : ℕ} [NeZero a_y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → Ω → α} {Y : ℕ → Ω → Fin a_y}
    (hU_meas : ∀ k, Measurable (U k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (U i ω, Y i ω)) (fun ω ↦ (U j ω, Y j ω)) μ)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (U k ω, Y k ω)) (fun ω ↦ (U 0 ω, Y 0 ω)) μ μ)
    (φ : α → Fin d → ℝ) (hφ : Function.Injective φ) :
    IsStronglyConsistentApprox μ
      (fun (κ : ℕ × ℝ) n ω ↦
        sInf ((fun θ ↦ empiricalClassifierCE (fun i ↦ φ (U i ω)) (fun i ↦ Y i ω)
          (SoftmaxClassifierNet.paramProb d κ.1 a_y Real.sigmoid θ) n) ''
            paramBox (SoftmaxClassifierNet.paramDim d κ.1 a_y) κ.2))
      (InformationTheory.condEntropyRVReal (Y 0) (U 0) μ) := by
  intro ε hε δ hδ C hC
  obtain ⟨N_hid, R, _, _, _, hae⟩ :=
    ae_eventually_abs_sInf_empiricalClassifierCE_sub_condEntropyRVReal_le hU_meas hY_meas hindep
      hident φ hφ (by positivity : 0 < C * ε + δ)
  exact ⟨(N_hid, R), hae⟩

end EmpiricalCEConsistency

/-! ### NJEE and Algorithmic NJEE Strong Consistency -/

section NJEEConsistency

private lemma sum_fin_eq_zero_add_sum_ite {d : ℕ} [NeZero d] (f : Fin d → ℝ) :
    ∑ m : Fin d, f m = f 0 + ∑ m : Fin d, if 0 < m.1 then f m else 0 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Fin d))]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m
  simp [Fin.pos_iff_ne_zero]

private lemma sum_ite_pos_const_fin {d : ℕ} [NeZero d] (ε : ℝ) :
    (∑ m : Fin d, if 0 < m.1 then ε else 0) = ((d : ℝ) - 1) * ε := by
  have h := sum_fin_eq_zero_add_sum_ite (fun _ : Fin d ↦ ε)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

private lemma condEntropyRVReal_zero_prefixCoords {Ω : Type*} [MeasurableSpace Ω] {d_x : ℕ}
    [NeZero d_x] {a : Fin d_x → ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ∀ m : Fin d_x, Fin (a m)} (hX0 : AEMeasurable (fun ω ↦ X ω 0) μ) :
    InformationTheory.condEntropyRVReal (fun ω ↦ X ω 0) (fun ω ↦ prefixCoords 0 (X ω)) μ =
      InformationTheory.shannonEntropyRVReal (fun ω ↦ X ω 0) μ := by
  let c₀ : ∀ j : Fin (0 : Fin d_x).1, Fin (a ⟨j.1, j.2.trans (0 : Fin d_x).2⟩) :=
    fun j ↦ Fin.elim0 ⟨j.1, by simpa using j.2⟩
  have hconst : (fun ω ↦ prefixCoords 0 (X ω)) = fun _ ↦ c₀ :=
    funext fun _ ↦ funext fun j ↦ False.elim (Nat.not_lt_zero j.1 j.2)
  rw [hconst, InformationTheory.condEntropyRVReal_const_right c₀ hX0]

private lemma njee_chainRule {Ω : Type*} [MeasurableSpace Ω] {d_x : ℕ} [NeZero d_x]
    {a : Fin d_x → ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ∀ m : Fin d_x, Fin (a m)} (hX : Measurable X) :
    InformationTheory.shannonEntropyRVReal X μ =
      InformationTheory.shannonEntropyRVReal (fun ω' ↦ X ω' 0) μ +
        ∑ m : Fin d_x, if 0 < m.1 then
          InformationTheory.condEntropyRVReal (fun ω' ↦ X ω' m)
            (fun ω' ↦ prefixCoords m (X ω')) μ else 0 := by
  rw [jointEntropy_chainRule (P := μ) (X := X)
      (fun m ↦ ((measurable_pi_apply m).comp hX).aemeasurable),
    sum_fin_eq_zero_add_sum_ite,
    condEntropyRVReal_zero_prefixCoords ((measurable_pi_apply 0).comp hX).aemeasurable]

/-- **Strong consistency of `NJEE`**: given a strongly consistent estimator `h1Est` for the
first marginal entropy `H(X_0)` and any `ε, δ > 0`, there exist `Real.sigmoid`-activated softmax
classifiers approximating `H(X)` within `((d_x : ℝ) - 1) * ε + δ` eventually almost surely. -/
theorem njeeEstimator_approx {Ω : Type*} [MeasurableSpace Ω] {d_x : ℕ} [NeZero d_x]
    {a : Fin d_x → ℕ} [∀ m, NeZero (a m)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)} (hX_meas : ∀ k, Measurable (X k))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {h1Est : (ℕ → Fin (a 0)) → ℕ → ℝ}
    (hh1 : ∀ δ > 0, ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
      |InformationTheory.shannonEntropyRVReal (fun ω' ↦ X 0 ω' 0) μ -
        h1Est (fun i ↦ X i ω 0) n| ≤ δ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (N_hid : Fin d_x → ℕ) (R : Fin d_x → ℝ)
      (net : ∀ m : Fin d_x, SoftmaxClassifierNet m.1 (N_hid m) (a m)),
      (∀ m, 0 < N_hid m ∧ 0 ≤ R m ∧
        (net m).toParam ∈ paramBox (SoftmaxClassifierNet.paramDim m.1 (N_hid m) (a m)) (R m)) ∧
      ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
        |InformationTheory.shannonEntropyRVReal (X 0) μ -
          njeeEstimator h1Est (fun m ↦ (net m).prob Real.sigmoid) (fun i ↦ X i ω) n| ≤
          ((d_x : ℝ) - 1) * ε + δ := by
  have hm_approx : ∀ m : Fin d_x,
      ∃ (N_m : ℕ) (R_m : ℝ) (net_m : SoftmaxClassifierNet m.1 N_m (a m)),
        0 < N_m ∧ 0 ≤ R_m ∧
        net_m.toParam ∈ paramBox (SoftmaxClassifierNet.paramDim m.1 N_m (a m)) R_m ∧
        |classifierCE μ (finVecToReal ∘ fun ω ↦ prefixCoords m (X 0 ω)) (fun ω ↦ X 0 ω m)
            (net_m.prob Real.sigmoid) -
          InformationTheory.condEntropyRVReal (fun ω ↦ X 0 ω m)
            (fun ω ↦ prefixCoords m (X 0 ω)) μ| ≤ ε / 2 ∧
        ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
          |InformationTheory.condEntropyRVReal (fun ω ↦ X 0 ω m)
              (fun ω ↦ prefixCoords m (X 0 ω)) μ -
            empiricalClassifierCE (fun i ↦ finVecToReal (prefixCoords m (X i ω)))
              (fun i ↦ X i ω m) (net_m.prob Real.sigmoid) n| ≤ ε := fun m ↦ by
    let g : (∀ j : Fin d_x, Fin (a j)) →
        (∀ j : Fin m.1, Fin (a ⟨j.1, j.2.trans m.2⟩)) × Fin (a m) :=
      fun x ↦ (prefixCoords m x, x m)
    have hg : Measurable g := (measurable_prefixCoords m).prodMk (measurable_pi_apply m)
    exact ae_eventually_abs_empiricalClassifierCE_sub_condEntropyRVReal_le
      (U := fun k ω ↦ prefixCoords m (X k ω)) (Y := fun k ω ↦ X k ω m)
      (fun k ↦ (measurable_prefixCoords m).comp (hX_meas k))
      (fun k ↦ (measurable_pi_apply m).comp (hX_meas k))
      (fun i j hij ↦ (hindep hij).comp hg hg) (fun k ↦ (hident k).comp hg)
      finVecToReal finVecToReal_injective hε
  choose N_hid R net hN hR hbox _ hae using hm_approx
  refine ⟨N_hid, R, net, fun m ↦ ⟨hN m, hR m, hbox m⟩, ?_⟩
  filter_upwards [hh1 δ hδ, ae_all_iff.mpr hae] with ω ⟨N₀, hN₀⟩ hωm
  choose Nm hNm using hωm
  refine ⟨max N₀ (Finset.univ.sup Nm), fun n hn ↦ ?_⟩
  rw [njee_chainRule (hX_meas 0), njeeEstimator_def, add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans ((add_le_add (hN₀ n (le_trans (le_max_left _ _) hn))
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_))).trans_eq
    (by rw [sum_ite_pos_const_fin ε]; ring))
  split_ifs
  · exact hNm m n (le_trans (Finset.le_sup (Finset.mem_univ m)) (le_trans (le_max_right _ _) hn))
  · simp

/-- Approximation-style strong consistency (`IsStronglyConsistentApprox`) of `njeeEstimator` with
`Real.sigmoid`-activated softmax classifiers. -/
theorem njeeEstimator_stronglyConsistentApprox {Ω : Type*} [MeasurableSpace Ω] {d_x : ℕ}
    [NeZero d_x] {a : Fin d_x → ℕ} [∀ m, NeZero (a m)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)} (hX_meas : ∀ k, Measurable (X k))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {h1Est : (ℕ → Fin (a 0)) → ℕ → ℝ}
    (hh1 : ∀ δ > 0, ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
      |InformationTheory.shannonEntropyRVReal (fun ω' ↦ X 0 ω' 0) μ -
        h1Est (fun i ↦ X i ω 0) n| ≤ δ) :
    IsStronglyConsistentApprox μ
      (fun (κ : ∀ m : Fin d_x, Σ N_hid : ℕ, SoftmaxClassifierNet m.1 N_hid (a m)) n ω ↦
        njeeEstimator h1Est (fun m ↦ (κ m).2.prob Real.sigmoid) (fun i ↦ X i ω) n)
      (InformationTheory.shannonEntropyRVReal (X 0) μ) := by
  intro ε hε δ hδ C hC
  have hdx_pos : (0 : ℝ) < d_x := Nat.cast_pos.mpr (NeZero.pos d_x)
  let ε' : ℝ := (C * ε) / (d_x : ℝ)
  obtain ⟨N_hid, _, net, _, hae⟩ := njeeEstimator_approx hX_meas hindep hident hh1
    (by positivity : 0 < ε') hδ
  refine ⟨fun m ↦ ⟨N_hid m, net m⟩, ?_⟩
  filter_upwards [hae] with ω ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ (hN n hn).trans ?_⟩
  have hmul : (d_x : ℝ) * ε' = C * ε := by dsimp [ε']; field_simp [hdx_pos.ne']
  nlinarith [le_of_lt (by positivity : 0 < ε')]

/-- **Strong consistency of algorithmic `NJEE`** minimizing empirical classifier cross-entropy over
compact parameter boxes `paramBox`. -/
theorem njeeAlgoEst_approx {Ω : Type*} [MeasurableSpace Ω] {d_x : ℕ} [NeZero d_x]
    {a : Fin d_x → ℕ} [∀ m, NeZero (a m)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)} (hX_meas : ∀ k, Measurable (X k))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {h1Est : (ℕ → Fin (a 0)) → ℕ → ℝ}
    (hh1 : ∀ δ > 0, ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
      |InformationTheory.shannonEntropyRVReal (fun ω' ↦ X 0 ω' 0) μ -
        h1Est (fun i ↦ X i ω 0) n| ≤ δ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (N_hid : Fin d_x → ℕ) (R : Fin d_x → ℝ), (∀ m, 0 < N_hid m ∧ 0 ≤ R m) ∧
      ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
        |InformationTheory.shannonEntropyRVReal (X 0) μ -
          njeeAlgoEst h1Est
            (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim m.1 (N_hid m) (a m)) (R m))
            (fun m ↦ SoftmaxClassifierNet.paramProb m.1 (N_hid m) (a m) Real.sigmoid)
            (fun i ↦ X i ω) n| ≤ ((d_x : ℝ) - 1) * ε + δ := by
  have hm_approx : ∀ m : Fin d_x,
      ∃ (N_m : ℕ) (R_m : ℝ), 0 < N_m ∧ 0 ≤ R_m ∧
        |sInf ((fun θ ↦ classifierCE μ (finVecToReal ∘ fun ω ↦ prefixCoords m (X 0 ω))
            (fun ω ↦ X 0 ω m)
            (SoftmaxClassifierNet.paramProb m.1 N_m (a m) Real.sigmoid θ)) ''
              paramBox (SoftmaxClassifierNet.paramDim m.1 N_m (a m)) R_m) -
          InformationTheory.condEntropyRVReal (fun ω ↦ X 0 ω m)
            (fun ω ↦ prefixCoords m (X 0 ω)) μ| ≤ ε / 2 ∧
        ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
          |InformationTheory.condEntropyRVReal (fun ω ↦ X 0 ω m)
              (fun ω ↦ prefixCoords m (X 0 ω)) μ -
            sInf ((fun θ ↦ empiricalClassifierCE
              (fun i ↦ finVecToReal (prefixCoords m (X i ω))) (fun i ↦ X i ω m)
              (SoftmaxClassifierNet.paramProb m.1 N_m (a m) Real.sigmoid θ) n) ''
                paramBox (SoftmaxClassifierNet.paramDim m.1 N_m (a m)) R_m)| ≤ ε := fun m ↦ by
    let g : (∀ j : Fin d_x, Fin (a j)) →
        (∀ j : Fin m.1, Fin (a ⟨j.1, j.2.trans m.2⟩)) × Fin (a m) :=
      fun x ↦ (prefixCoords m x, x m)
    have hg : Measurable g := (measurable_prefixCoords m).prodMk (measurable_pi_apply m)
    exact ae_eventually_abs_sInf_empiricalClassifierCE_sub_condEntropyRVReal_le
      (U := fun k ω ↦ prefixCoords m (X k ω)) (Y := fun k ω ↦ X k ω m)
      (fun k ↦ (measurable_prefixCoords m).comp (hX_meas k))
      (fun k ↦ (measurable_pi_apply m).comp (hX_meas k))
      (fun i j hij ↦ (hindep hij).comp hg hg) (fun k ↦ (hident k).comp hg)
      finVecToReal finVecToReal_injective hε
  choose N_hid R hN hR _ hae using hm_approx
  refine ⟨N_hid, R, fun m ↦ ⟨hN m, hR m⟩, ?_⟩
  filter_upwards [hh1 δ hδ, ae_all_iff.mpr hae] with ω ⟨N₀, hN₀⟩ hωm
  choose Nm hNm using hωm
  refine ⟨max N₀ (Finset.univ.sup Nm), fun n hn ↦ ?_⟩
  rw [njee_chainRule (hX_meas 0), njeeAlgoEst_def, add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans ((add_le_add (hN₀ n (le_trans (le_max_left _ _) hn))
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_))).trans_eq
    (by rw [sum_ite_pos_const_fin ε]; ring))
  split_ifs
  · exact hNm m n (le_trans (Finset.le_sup (Finset.mem_univ m)) (le_trans (le_max_right _ _) hn))
  · simp

/-- Approximation-style strong consistency (`IsStronglyConsistentApprox`) of `njeeAlgoEst`. -/
theorem njeeAlgoEst_stronglyConsistentApprox {Ω : Type*} [MeasurableSpace Ω] {d_x : ℕ}
    [NeZero d_x] {a : Fin d_x → ℕ} [∀ m, NeZero (a m)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)} (hX_meas : ∀ k, Measurable (X k))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {h1Est : (ℕ → Fin (a 0)) → ℕ → ℝ}
    (hh1 : ∀ δ > 0, ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
      |InformationTheory.shannonEntropyRVReal (fun ω' ↦ X 0 ω' 0) μ -
        h1Est (fun i ↦ X i ω 0) n| ≤ δ) :
    IsStronglyConsistentApprox μ
      (fun (κ : Fin d_x → ℕ × ℝ) n ω ↦
        njeeAlgoEst h1Est
          (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim m.1 (κ m).1 (a m)) (κ m).2)
          (fun m ↦ SoftmaxClassifierNet.paramProb m.1 (κ m).1 (a m) Real.sigmoid)
          (fun i ↦ X i ω) n)
      (InformationTheory.shannonEntropyRVReal (X 0) μ) := by
  intro ε hε δ hδ C hC
  have hdx_pos : (0 : ℝ) < d_x := Nat.cast_pos.mpr (NeZero.pos d_x)
  let ε' : ℝ := (C * ε) / (d_x : ℝ)
  obtain ⟨N_hid, R, _, hae⟩ := njeeAlgoEst_approx hX_meas hindep hident hh1
    (by positivity : 0 < ε') hδ
  refine ⟨fun m ↦ (N_hid m, R m), ?_⟩
  filter_upwards [hae] with ω ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ (hN n hn).trans ?_⟩
  have hmul : (d_x : ℝ) * ε' = C * ε := by dsimp [ε']; field_simp [hdx_pos.ne']
  nlinarith [le_of_lt (by positivity : 0 < ε')]

private lemma plugInEntropyEst_coord0_consistent {Ω : Type*} [MeasurableSpace Ω] {d_x : ℕ}
    [NeZero d_x] {a : Fin d_x → ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)} (hX_meas : ∀ k, Measurable (X k))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) :
    ∀ δ > 0, ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
      |InformationTheory.shannonEntropyRVReal (fun ω' ↦ X 0 ω' 0) μ -
        plugInEntropyEst (fun i ↦ X i ω 0) n| ≤ δ := by
  intro δ hδ
  filter_upwards [plugInEntropyEst_stronglyConsistent
    (fun k ↦ (measurable_pi_apply 0).comp (hX_meas k))
    (fun _ _ hij ↦ (hindep hij).comp (measurable_pi_apply 0) (measurable_pi_apply 0))
    (fun k ↦ (hident k).comp (measurable_pi_apply 0))] with ω hω
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hω δ hδ
  exact ⟨N, fun n hn ↦ by rw [abs_sub_comm, ← Real.dist_eq]; exact (hN n hn).le⟩

/-- Unconditional strong consistency (`IsStronglyConsistentApprox`) of `njeeEstimator` using the
plug-in entropy estimator `plugInEntropyEst` for the first marginal. -/
theorem njeeEstimator_plugIn_stronglyConsistentApprox {Ω : Type*} [MeasurableSpace Ω] {d_x : ℕ}
    [NeZero d_x] {a : Fin d_x → ℕ} [∀ m, NeZero (a m)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)} (hX_meas : ∀ k, Measurable (X k))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) :
    IsStronglyConsistentApprox μ
      (fun (κ : ∀ m : Fin d_x, Σ N_hid : ℕ, SoftmaxClassifierNet m.1 N_hid (a m)) n ω ↦
        njeeEstimator plugInEntropyEst (fun m ↦ (κ m).2.prob Real.sigmoid) (fun i ↦ X i ω) n)
      (InformationTheory.shannonEntropyRVReal (X 0) μ) :=
  njeeEstimator_stronglyConsistentApprox hX_meas hindep hident
    (plugInEntropyEst_coord0_consistent hX_meas hindep hident)

/-- Unconditional strong consistency (`IsStronglyConsistentApprox`) of `njeeAlgoEst` using the
plug-in entropy estimator `plugInEntropyEst` for the first marginal. -/
theorem njeeAlgoEst_plugIn_stronglyConsistentApprox {Ω : Type*} [MeasurableSpace Ω] {d_x : ℕ}
    [NeZero d_x] {a : Fin d_x → ℕ} [∀ m, NeZero (a m)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)} (hX_meas : ∀ k, Measurable (X k))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) :
    IsStronglyConsistentApprox μ
      (fun (κ : Fin d_x → ℕ × ℝ) n ω ↦
        njeeAlgoEst plugInEntropyEst
          (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim m.1 (κ m).1 (a m)) (κ m).2)
          (fun m ↦ SoftmaxClassifierNet.paramProb m.1 (κ m).1 (a m) Real.sigmoid)
          (fun i ↦ X i ω) n)
      (InformationTheory.shannonEntropyRVReal (X 0) μ) :=
  njeeAlgoEst_stronglyConsistentApprox hX_meas hindep hident
    (plugInEntropyEst_coord0_consistent hX_meas hindep hident)

/-- Convenience specialization of `njeeEstimator_plugIn_stronglyConsistentApprox` assuming binary or
larger alphabets `2 ≤ a m`. -/
theorem njeeEstimator_plugIn_stronglyConsistentApprox_of_two_le {Ω : Type*} [MeasurableSpace Ω]
    {d_x : ℕ} [NeZero d_x] {a : Fin d_x → ℕ} (ha : ∀ m, 2 ≤ a m) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) :
    IsStronglyConsistentApprox μ
      (fun (κ : ∀ m : Fin d_x, Σ N_hid : ℕ, SoftmaxClassifierNet m.1 N_hid (a m)) n ω ↦
        njeeEstimator plugInEntropyEst (fun m ↦ (κ m).2.prob Real.sigmoid) (fun i ↦ X i ω) n)
      (InformationTheory.shannonEntropyRVReal (X 0) μ) := by
  have : ∀ m, NeZero (a m) := fun m ↦ ⟨by have := ha m; omega⟩
  exact njeeEstimator_plugIn_stronglyConsistentApprox hX_meas hindep hident

end NJEEConsistency

/-! ### C-NJEE and Algorithmic C-NJEE Strong Consistency -/

section CNJEEConsistency

/-- **Strong consistency of `C-NJEE`**: for an injective embedding `ψ : β → Fin d_y → ℝ` of a
finite conditioning variable `Y_raw`, there exist `Real.sigmoid`-activated softmax classifiers
approximating `H(X | Y_raw)` within `d_x * ε` eventually almost surely. -/
theorem cnjeeEstimator_approx {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {d_x d_y : ℕ} {a : Fin d_x → ℕ}
    [∀ m, NeZero (a m)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)} {Y_raw : ℕ → Ω → β}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y_raw k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, Y_raw i ω)) (fun ω ↦ (X j ω, Y_raw j ω)) μ)
    (hident : ∀ k,
      IdentDistrib (fun ω ↦ (X k ω, Y_raw k ω)) (fun ω ↦ (X 0 ω, Y_raw 0 ω)) μ μ)
    (ψ : β → Fin d_y → ℝ) (hψ : Function.Injective ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N_hid : Fin d_x → ℕ) (R : Fin d_x → ℝ)
      (net : ∀ m : Fin d_x, SoftmaxClassifierNet (d_y + m.1) (N_hid m) (a m)),
      (∀ m, 0 < N_hid m ∧ 0 ≤ R m ∧ (net m).toParam ∈
        paramBox (SoftmaxClassifierNet.paramDim (d_y + m.1) (N_hid m) (a m)) (R m)) ∧
      ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
        |InformationTheory.condEntropyRVReal (X 0) (Y_raw 0) μ -
          cnjeeEstimator (fun m ↦ (net m).prob Real.sigmoid)
            (fun i ↦ X i ω) (fun i ↦ ψ (Y_raw i ω)) n| ≤ (d_x : ℝ) * ε := by
  have hm_approx : ∀ m : Fin d_x,
      ∃ (N_m : ℕ) (R_m : ℝ) (net_m : SoftmaxClassifierNet (d_y + m.1) N_m (a m)),
        0 < N_m ∧ 0 ≤ R_m ∧
        net_m.toParam ∈
          paramBox (SoftmaxClassifierNet.paramDim (d_y + m.1) N_m (a m)) R_m ∧
        |classifierCE μ ((embedCondPrefix m ∘ Prod.map ψ id) ∘
            fun ω ↦ (Y_raw 0 ω, prefixCoords m (X 0 ω))) (fun ω ↦ X 0 ω m)
            (net_m.prob Real.sigmoid) -
          InformationTheory.condEntropyRVReal (fun ω ↦ X 0 ω m)
            (fun ω ↦ (Y_raw 0 ω, prefixCoords m (X 0 ω))) μ| ≤ ε / 2 ∧
        ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
          |InformationTheory.condEntropyRVReal (fun ω ↦ X 0 ω m)
              (fun ω ↦ (Y_raw 0 ω, prefixCoords m (X 0 ω))) μ -
            empiricalClassifierCE
              (fun i ↦ (embedCondPrefix m ∘ Prod.map ψ id) (Y_raw i ω, prefixCoords m (X i ω)))
              (fun i ↦ X i ω m) (net_m.prob Real.sigmoid) n| ≤ ε := by
    intro m
    let gm : (∀ j : Fin d_x, Fin (a j)) × β →
        (β × (∀ j : Fin m.1, Fin (a ⟨j.1, j.2.trans m.2⟩))) × Fin (a m) :=
      fun p ↦ ((p.2, prefixCoords m p.1), p.1 m)
    have hgm : Measurable gm :=
      (measurable_snd.prodMk ((measurable_prefixCoords m).comp measurable_fst)).prodMk
        ((measurable_pi_apply m).comp measurable_fst)
    exact ae_eventually_abs_empiricalClassifierCE_sub_condEntropyRVReal_le
      (U := fun k ω ↦ (Y_raw k ω, prefixCoords m (X k ω))) (Y := fun k ω ↦ X k ω m)
      (fun k ↦ (hY_meas k).prodMk ((measurable_prefixCoords m).comp (hX_meas k)))
      (fun k ↦ (measurable_pi_apply m).comp (hX_meas k))
      (fun i j hij ↦ (hindep hij).comp hgm hgm) (fun k ↦ (hident k).comp hgm)
      (embedCondPrefix m ∘ Prod.map ψ id)
      ((embedCondPrefix_injective m).comp (hψ.prodMap Function.injective_id)) hε
  choose N_hid R net hN hR hbox _ hae using hm_approx
  refine ⟨N_hid, R, net, fun m ↦ ⟨hN m, hR m, hbox m⟩, ?_⟩
  have hchain : InformationTheory.condEntropyRVReal (X 0) (Y_raw 0) μ =
      ∑ m : Fin d_x, InformationTheory.condEntropyRVReal (fun ω ↦ X 0 ω m)
        (fun ω ↦ (Y_raw 0 ω, prefixCoords m (X 0 ω))) μ :=
    condJointEntropy_chainRule (hY_meas 0).aemeasurable
      fun m ↦ ((measurable_pi_apply m).comp (hX_meas 0)).aemeasurable
  filter_upwards [ae_all_iff.mpr hae] with ω hωm
  choose Nm hNm using hωm
  refine ⟨Finset.univ.sup Nm, fun n hn ↦ ?_⟩
  rw [hchain, cnjeeEstimator_def, ← Finset.sum_sub_distrib]
  calc
    |∑ m : Fin d_x, (InformationTheory.condEntropyRVReal (fun ω ↦ X 0 ω m)
          (fun ω ↦ (Y_raw 0 ω, prefixCoords m (X 0 ω))) μ -
        empiricalClassifierCE (fun i ↦ condPrefixFinReal m (ψ (Y_raw i ω)) (X i ω))
          (fun i ↦ X i ω m) ((net m).prob Real.sigmoid) n)|
      ≤ ∑ m : Fin d_x, |InformationTheory.condEntropyRVReal (fun ω ↦ X 0 ω m)
          (fun ω ↦ (Y_raw 0 ω, prefixCoords m (X 0 ω))) μ -
        empiricalClassifierCE (fun i ↦ condPrefixFinReal m (ψ (Y_raw i ω)) (X i ω))
          (fun i ↦ X i ω m) ((net m).prob Real.sigmoid) n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Fin d_x, ε := Finset.sum_le_sum fun m _ ↦
        hNm m n (le_trans (Finset.le_sup (Finset.mem_univ m)) hn)
    _ = (d_x : ℝ) * ε := by simp

/-- Approximation-style strong consistency (`IsStronglyConsistentApprox`) of `cnjeeEstimator` with
`Real.sigmoid`-activated softmax classifiers. -/
theorem cnjeeEstimator_stronglyConsistentApprox {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {d_x d_y : ℕ} {a : Fin d_x → ℕ}
    [∀ m, NeZero (a m)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)} {Y_raw : ℕ → Ω → β}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y_raw k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, Y_raw i ω)) (fun ω ↦ (X j ω, Y_raw j ω)) μ)
    (hident : ∀ k,
      IdentDistrib (fun ω ↦ (X k ω, Y_raw k ω)) (fun ω ↦ (X 0 ω, Y_raw 0 ω)) μ μ)
    (ψ : β → Fin d_y → ℝ) (hψ : Function.Injective ψ) :
    IsStronglyConsistentApprox μ
      (fun (κ : ∀ m : Fin d_x, Σ N_hid : ℕ, SoftmaxClassifierNet (d_y + m.1) N_hid (a m))
        n ω ↦ cnjeeEstimator (fun m ↦ (κ m).2.prob Real.sigmoid)
          (fun i ↦ X i ω) (fun i ↦ ψ (Y_raw i ω)) n)
      (InformationTheory.condEntropyRVReal (X 0) (Y_raw 0) μ) := by
  intro ε hε δ hδ C hC
  let M : ℝ := max (d_x : ℝ) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε' : ℝ := (C * ε) / M
  obtain ⟨N_hid, _, net, _, hae⟩ := cnjeeEstimator_approx hX_meas hY_meas hindep hident ψ hψ
    (by positivity : 0 < ε')
  refine ⟨fun m ↦ ⟨N_hid m, net m⟩, ?_⟩
  filter_upwards [hae] with ω ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ (hN n hn).trans ?_⟩
  have hle : (d_x : ℝ) * ε' ≤ M * ε' :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hmul : M * ε' = C * ε := by
    dsimp [ε']
    field_simp [hM_pos.ne']
  linarith

/-- **Strong consistency of algorithmic `C-NJEE`** minimizing empirical conditional cross-entropy
over compact parameter boxes `paramBox`. -/
theorem cnjeeAlgoEst_approx {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {d_x d_y : ℕ} {a : Fin d_x → ℕ}
    [∀ m, NeZero (a m)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)} {Y_raw : ℕ → Ω → β}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y_raw k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, Y_raw i ω)) (fun ω ↦ (X j ω, Y_raw j ω)) μ)
    (hident : ∀ k,
      IdentDistrib (fun ω ↦ (X k ω, Y_raw k ω)) (fun ω ↦ (X 0 ω, Y_raw 0 ω)) μ μ)
    (ψ : β → Fin d_y → ℝ) (hψ : Function.Injective ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N_hid : Fin d_x → ℕ) (R : Fin d_x → ℝ), (∀ m, 0 < N_hid m ∧ 0 ≤ R m) ∧
      ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
        |InformationTheory.condEntropyRVReal (X 0) (Y_raw 0) μ -
          cnjeeAlgoEst
            (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim (d_y + m.1) (N_hid m) (a m)) (R m))
            (fun m ↦ SoftmaxClassifierNet.paramProb (d_y + m.1) (N_hid m) (a m) Real.sigmoid)
            (fun i ↦ X i ω) (fun i ↦ ψ (Y_raw i ω)) n| ≤ (d_x : ℝ) * ε := by
  have hm_approx : ∀ m : Fin d_x,
      ∃ (N_m : ℕ) (R_m : ℝ), 0 < N_m ∧ 0 ≤ R_m ∧
        |sInf ((fun θ ↦ classifierCE μ ((embedCondPrefix m ∘ Prod.map ψ id) ∘
              fun ω ↦ (Y_raw 0 ω, prefixCoords m (X 0 ω))) (fun ω ↦ X 0 ω m)
            (SoftmaxClassifierNet.paramProb (d_y + m.1) N_m (a m) Real.sigmoid θ)) ''
              paramBox (SoftmaxClassifierNet.paramDim (d_y + m.1) N_m (a m)) R_m) -
          InformationTheory.condEntropyRVReal (fun ω ↦ X 0 ω m)
            (fun ω ↦ (Y_raw 0 ω, prefixCoords m (X 0 ω))) μ| ≤ ε / 2 ∧
        ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
          |InformationTheory.condEntropyRVReal (fun ω ↦ X 0 ω m)
              (fun ω ↦ (Y_raw 0 ω, prefixCoords m (X 0 ω))) μ -
            sInf ((fun θ ↦ empiricalClassifierCE
              (fun i ↦ (embedCondPrefix m ∘ Prod.map ψ id) (Y_raw i ω, prefixCoords m (X i ω)))
              (fun i ↦ X i ω m)
              (SoftmaxClassifierNet.paramProb (d_y + m.1) N_m (a m) Real.sigmoid θ) n) ''
                paramBox (SoftmaxClassifierNet.paramDim (d_y + m.1) N_m (a m)) R_m)| ≤ ε := by
    intro m
    let gm : (∀ j : Fin d_x, Fin (a j)) × β →
        (β × (∀ j : Fin m.1, Fin (a ⟨j.1, j.2.trans m.2⟩))) × Fin (a m) :=
      fun p ↦ ((p.2, prefixCoords m p.1), p.1 m)
    have hgm : Measurable gm :=
      (measurable_snd.prodMk ((measurable_prefixCoords m).comp measurable_fst)).prodMk
        ((measurable_pi_apply m).comp measurable_fst)
    exact ae_eventually_abs_sInf_empiricalClassifierCE_sub_condEntropyRVReal_le
      (U := fun k ω ↦ (Y_raw k ω, prefixCoords m (X k ω))) (Y := fun k ω ↦ X k ω m)
      (fun k ↦ (hY_meas k).prodMk ((measurable_prefixCoords m).comp (hX_meas k)))
      (fun k ↦ (measurable_pi_apply m).comp (hX_meas k))
      (fun i j hij ↦ (hindep hij).comp hgm hgm) (fun k ↦ (hident k).comp hgm)
      (embedCondPrefix m ∘ Prod.map ψ id)
      ((embedCondPrefix_injective m).comp (hψ.prodMap Function.injective_id)) hε
  choose N_hid R hN hR _ hae using hm_approx
  refine ⟨N_hid, R, fun m ↦ ⟨hN m, hR m⟩, ?_⟩
  have hchain : InformationTheory.condEntropyRVReal (X 0) (Y_raw 0) μ =
      ∑ m : Fin d_x, InformationTheory.condEntropyRVReal (fun ω ↦ X 0 ω m)
        (fun ω ↦ (Y_raw 0 ω, prefixCoords m (X 0 ω))) μ :=
    condJointEntropy_chainRule (hY_meas 0).aemeasurable
      fun m ↦ ((measurable_pi_apply m).comp (hX_meas 0)).aemeasurable
  filter_upwards [ae_all_iff.mpr hae] with ω hωm
  choose Nm hNm using hωm
  refine ⟨Finset.univ.sup Nm, fun n hn ↦ ?_⟩
  rw [hchain, cnjeeAlgoEst_def, ← Finset.sum_sub_distrib]
  calc
    |∑ m : Fin d_x, (InformationTheory.condEntropyRVReal (fun ω ↦ X 0 ω m)
          (fun ω ↦ (Y_raw 0 ω, prefixCoords m (X 0 ω))) μ -
        sInf ((fun θ ↦ empiricalClassifierCE
          (fun i ↦ condPrefixFinReal m (ψ (Y_raw i ω)) (X i ω)) (fun i ↦ X i ω m)
          (SoftmaxClassifierNet.paramProb (d_y + m.1) (N_hid m) (a m) Real.sigmoid θ) n) ''
            paramBox (SoftmaxClassifierNet.paramDim (d_y + m.1) (N_hid m) (a m)) (R m)))|
      ≤ ∑ m : Fin d_x, |InformationTheory.condEntropyRVReal (fun ω ↦ X 0 ω m)
          (fun ω ↦ (Y_raw 0 ω, prefixCoords m (X 0 ω))) μ -
        sInf ((fun θ ↦ empiricalClassifierCE
          (fun i ↦ condPrefixFinReal m (ψ (Y_raw i ω)) (X i ω)) (fun i ↦ X i ω m)
          (SoftmaxClassifierNet.paramProb (d_y + m.1) (N_hid m) (a m) Real.sigmoid θ) n) ''
            paramBox (SoftmaxClassifierNet.paramDim (d_y + m.1) (N_hid m) (a m)) (R m))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Fin d_x, ε := Finset.sum_le_sum fun m _ ↦
        hNm m n (le_trans (Finset.le_sup (Finset.mem_univ m)) hn)
    _ = (d_x : ℝ) * ε := by simp

/-- Approximation-style strong consistency (`IsStronglyConsistentApprox`) of `cnjeeAlgoEst`. -/
theorem cnjeeAlgoEst_stronglyConsistentApprox {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {d_x d_y : ℕ} {a : Fin d_x → ℕ}
    [∀ m, NeZero (a m)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)} {Y_raw : ℕ → Ω → β}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y_raw k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, Y_raw i ω)) (fun ω ↦ (X j ω, Y_raw j ω)) μ)
    (hident : ∀ k,
      IdentDistrib (fun ω ↦ (X k ω, Y_raw k ω)) (fun ω ↦ (X 0 ω, Y_raw 0 ω)) μ μ)
    (ψ : β → Fin d_y → ℝ) (hψ : Function.Injective ψ) :
    IsStronglyConsistentApprox μ
      (fun (κ : Fin d_x → ℕ × ℝ) n ω ↦
        cnjeeAlgoEst
          (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim (d_y + m.1) (κ m).1 (a m)) (κ m).2)
          (fun m ↦ SoftmaxClassifierNet.paramProb (d_y + m.1) (κ m).1 (a m) Real.sigmoid)
          (fun i ↦ X i ω) (fun i ↦ ψ (Y_raw i ω)) n)
      (InformationTheory.condEntropyRVReal (X 0) (Y_raw 0) μ) := by
  intro ε hε δ hδ C hC
  let M : ℝ := max (d_x : ℝ) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε' : ℝ := (C * ε) / M
  obtain ⟨N_hid, R, _, hae⟩ := cnjeeAlgoEst_approx hX_meas hY_meas hindep hident ψ hψ
    (by positivity : 0 < ε')
  refine ⟨fun m ↦ (N_hid m, R m), ?_⟩
  filter_upwards [hae] with ω ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ (hN n hn).trans ?_⟩
  have hle : (d_x : ℝ) * ε' ≤ M * ε' :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hmul : M * ε' = C * ε := by
    dsimp [ε']
    field_simp [hM_pos.ne']
  linarith

/-- Finite-alphabet vector specialization of `cnjeeEstimator_approx` using `finVecToReal`. -/
theorem cnjeeEstimator_finVec_approx {Ω : Type*} [MeasurableSpace Ω] {d_x k_y : ℕ}
    {a : Fin d_x → ℕ} {b : Fin k_y → ℕ} [∀ m, NeZero (a m)] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)}
    {Y : ℕ → Ω → ∀ j : Fin k_y, Fin (b j)}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) μ)
    (hident : ∀ k,
      IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N_hid : Fin d_x → ℕ) (R : Fin d_x → ℝ)
      (net : ∀ m : Fin d_x, SoftmaxClassifierNet (k_y + m.1) (N_hid m) (a m)),
      (∀ m, 0 < N_hid m ∧ 0 ≤ R m ∧ (net m).toParam ∈
        paramBox (SoftmaxClassifierNet.paramDim (k_y + m.1) (N_hid m) (a m)) (R m)) ∧
      ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
        |InformationTheory.condEntropyRVReal (X 0) (Y 0) μ -
          cnjeeEstimator (fun m ↦ (net m).prob Real.sigmoid)
            (fun i ↦ X i ω) (fun i ↦ finVecToReal (Y i ω)) n| ≤ (d_x : ℝ) * ε :=
  cnjeeEstimator_approx hX_meas hY_meas hindep hident finVecToReal finVecToReal_injective hε

/-- Finite-alphabet vector specialization of `cnjeeEstimator_stronglyConsistentApprox` using
`finVecToReal`. -/
theorem cnjeeEstimator_finVec_stronglyConsistentApprox {Ω : Type*} [MeasurableSpace Ω]
    {d_x k_y : ℕ} {a : Fin d_x → ℕ} {b : Fin k_y → ℕ} [∀ m, NeZero (a m)] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)}
    {Y : ℕ → Ω → ∀ j : Fin k_y, Fin (b j)}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) μ)
    (hident : ∀ k,
      IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ) :
    IsStronglyConsistentApprox μ
      (fun (κ : ∀ m : Fin d_x, Σ N_hid : ℕ, SoftmaxClassifierNet (k_y + m.1) N_hid (a m))
        n ω ↦ cnjeeEstimator (fun m ↦ (κ m).2.prob Real.sigmoid)
          (fun i ↦ X i ω) (fun i ↦ finVecToReal (Y i ω)) n)
      (InformationTheory.condEntropyRVReal (X 0) (Y 0) μ) :=
  cnjeeEstimator_stronglyConsistentApprox hX_meas hY_meas hindep hident finVecToReal
    finVecToReal_injective

end CNJEEConsistency

/-! ### Mutual Information, Conditional Mutual Information, and Transfer Entropy Consistency -/

section InfoMeasuresConsistency

/-- **Strong consistency of neural mutual information estimation**: combining `NJEE` and `C-NJEE`
yields an estimator approximating `I(X; Y_raw)` within `(2 * d_x - 1) * ε + δ` eventually almost
surely. -/
theorem njeeMIEst_approx {Ω β : Type*} [MeasurableSpace Ω] [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {d_x d_y : ℕ} [NeZero d_x] {a : Fin d_x → ℕ}
    [∀ m, NeZero (a m)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)} {Y_raw : ℕ → Ω → β}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y_raw k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, Y_raw i ω)) (fun ω ↦ (X j ω, Y_raw j ω)) μ)
    (hident : ∀ k,
      IdentDistrib (fun ω ↦ (X k ω, Y_raw k ω)) (fun ω ↦ (X 0 ω, Y_raw 0 ω)) μ μ)
    {h1Est : (ℕ → Fin (a 0)) → ℕ → ℝ}
    (hh1 : ∀ δ > 0, ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
      |InformationTheory.shannonEntropyRVReal (fun ω' ↦ X 0 ω' 0) μ -
        h1Est (fun i ↦ X i ω 0) n| ≤ δ)
    (ψ : β → Fin d_y → ℝ) (hψ : Function.Injective ψ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (N_marg N_cond : Fin d_x → ℕ) (R_marg R_cond : Fin d_x → ℝ)
      (net_marg : ∀ m : Fin d_x, SoftmaxClassifierNet m.1 (N_marg m) (a m))
      (net_cond : ∀ m : Fin d_x, SoftmaxClassifierNet (d_y + m.1) (N_cond m) (a m)),
      (∀ m, 0 < N_marg m ∧ 0 ≤ R_marg m ∧ (net_marg m).toParam ∈
        paramBox (SoftmaxClassifierNet.paramDim m.1 (N_marg m) (a m)) (R_marg m)) ∧
      (∀ m, 0 < N_cond m ∧ 0 ≤ R_cond m ∧ (net_cond m).toParam ∈
        paramBox (SoftmaxClassifierNet.paramDim (d_y + m.1) (N_cond m) (a m)) (R_cond m)) ∧
      ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
        |mutualInfoReal (X 0) (Y_raw 0) μ -
          njeeMIEst h1Est (fun m ↦ (net_marg m).prob Real.sigmoid)
            (fun m ↦ (net_cond m).prob Real.sigmoid)
            (fun i ↦ X i ω) (fun i ↦ ψ (Y_raw i ω)) n| ≤ (2 * (d_x : ℝ) - 1) * ε + δ := by
  let _ : Fintype β := Fintype.ofFinite β
  obtain ⟨N_marg, R_marg, net_marg, hbox_marg, hae_marg⟩ := njeeEstimator_approx hX_meas
    (fun _ _ hij ↦ (hindep hij).comp measurable_fst measurable_fst)
    (fun k ↦ (hident k).comp measurable_fst) hh1 hε hδ
  obtain ⟨N_cond, R_cond, net_cond, hbox_cond, hae_cond⟩ :=
    cnjeeEstimator_approx hX_meas hY_meas hindep hident ψ hψ hε
  refine ⟨N_marg, N_cond, R_marg, R_cond, net_marg, net_cond, hbox_marg, hbox_cond, ?_⟩
  have hmi : mutualInfoReal (X 0) (Y_raw 0) μ =
      InformationTheory.shannonEntropyRVReal (X 0) μ -
        InformationTheory.condEntropyRVReal (X 0) (Y_raw 0) μ :=
    mutualInfoReal_eq_entropy_sub_condEntropy (hX_meas 0).aemeasurable (hY_meas 0).aemeasurable
  filter_upwards [hae_marg, hae_cond] with ω ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [hmi, njeeMIEst_def, sub_sub_sub_comm]
  linarith [abs_sub (InformationTheory.shannonEntropyRVReal (X 0) μ -
      njeeEstimator h1Est (fun m ↦ (net_marg m).prob Real.sigmoid) (fun i ↦ X i ω) n)
    (InformationTheory.condEntropyRVReal (X 0) (Y_raw 0) μ -
      cnjeeEstimator (fun m ↦ (net_cond m).prob Real.sigmoid)
        (fun i ↦ X i ω) (fun i ↦ ψ (Y_raw i ω)) n),
    hN₁ n (le_trans (le_max_left _ _) hn), hN₂ n (le_trans (le_max_right _ _) hn)]

/-- Approximation-style strong consistency (`IsStronglyConsistentApprox`) of `njeeMIEst`. -/
theorem njeeMIEst_stronglyConsistentApprox {Ω β : Type*} [MeasurableSpace Ω] [Finite β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {d_x d_y : ℕ} [NeZero d_x] {a : Fin d_x → ℕ}
    [∀ m, NeZero (a m)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)} {Y_raw : ℕ → Ω → β}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y_raw k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, Y_raw i ω)) (fun ω ↦ (X j ω, Y_raw j ω)) μ)
    (hident : ∀ k,
      IdentDistrib (fun ω ↦ (X k ω, Y_raw k ω)) (fun ω ↦ (X 0 ω, Y_raw 0 ω)) μ μ)
    {h1Est : (ℕ → Fin (a 0)) → ℕ → ℝ}
    (hh1 : ∀ δ > 0, ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
      |InformationTheory.shannonEntropyRVReal (fun ω' ↦ X 0 ω' 0) μ -
        h1Est (fun i ↦ X i ω 0) n| ≤ δ)
    (ψ : β → Fin d_y → ℝ) (hψ : Function.Injective ψ) :
    IsStronglyConsistentApprox μ
      (fun (κ : (∀ m : Fin d_x, Σ N_hid : ℕ, SoftmaxClassifierNet m.1 N_hid (a m)) ×
          (∀ m : Fin d_x, Σ N_hid : ℕ, SoftmaxClassifierNet (d_y + m.1) N_hid (a m))) n ω ↦
        njeeMIEst h1Est (fun m ↦ (κ.1 m).2.prob Real.sigmoid)
          (fun m ↦ (κ.2 m).2.prob Real.sigmoid) (fun i ↦ X i ω) (fun i ↦ ψ (Y_raw i ω)) n)
      (mutualInfoReal (X 0) (Y_raw 0) μ) := by
  intro ε hε δ hδ C hC
  have hdx_pos : (0 : ℝ) < d_x := Nat.cast_pos.mpr (NeZero.pos d_x)
  let ε' : ℝ := (C * ε) / (2 * (d_x : ℝ))
  obtain ⟨N_marg, N_cond, _, _, net_marg, net_cond, _, _, hae⟩ :=
    njeeMIEst_approx hX_meas hY_meas hindep hident hh1 ψ hψ (by positivity : 0 < ε') hδ
  refine ⟨(fun m ↦ ⟨N_marg m, net_marg m⟩, fun m ↦ ⟨N_cond m, net_cond m⟩), ?_⟩
  filter_upwards [hae] with ω ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ (hN n hn).trans ?_⟩
  have hmul : (2 * (d_x : ℝ)) * ε' = C * ε := by dsimp [ε']; field_simp [hdx_pos.ne']
  nlinarith [le_of_lt (by positivity : 0 < ε')]

/-- Unconditional strong consistency (`IsStronglyConsistentApprox`) of `njeeMIEst` using the
plug-in entropy estimator `plugInEntropyEst` for the first marginal. -/
theorem njeeMIEst_plugIn_stronglyConsistentApprox {Ω β : Type*} [MeasurableSpace Ω] [Finite β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {d_x d_y : ℕ} [NeZero d_x] {a : Fin d_x → ℕ}
    [∀ m, NeZero (a m)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)} {Y_raw : ℕ → Ω → β}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y_raw k))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, Y_raw i ω)) (fun ω ↦ (X j ω, Y_raw j ω)) μ)
    (hident : ∀ k,
      IdentDistrib (fun ω ↦ (X k ω, Y_raw k ω)) (fun ω ↦ (X 0 ω, Y_raw 0 ω)) μ μ)
    (ψ : β → Fin d_y → ℝ) (hψ : Function.Injective ψ) :
    IsStronglyConsistentApprox μ
      (fun (κ : (∀ m : Fin d_x, Σ N_hid : ℕ, SoftmaxClassifierNet m.1 N_hid (a m)) ×
          (∀ m : Fin d_x, Σ N_hid : ℕ, SoftmaxClassifierNet (d_y + m.1) N_hid (a m))) n ω ↦
        njeeMIEst plugInEntropyEst (fun m ↦ (κ.1 m).2.prob Real.sigmoid)
          (fun m ↦ (κ.2 m).2.prob Real.sigmoid) (fun i ↦ X i ω) (fun i ↦ ψ (Y_raw i ω)) n)
      (mutualInfoReal (X 0) (Y_raw 0) μ) :=
  njeeMIEst_stronglyConsistentApprox hX_meas hY_meas hindep hident
    (plugInEntropyEst_coord0_consistent hX_meas
      (fun _ _ hij ↦ (hindep hij).comp measurable_fst measurable_fst)
      (fun k ↦ (hident k).comp measurable_fst))
    ψ hψ

/-- **Strong consistency of `C-NJEE` conditional mutual information estimator**: approximating
`I(X; Y_raw | Z_raw)` within `2 * d_x * ε` eventually almost surely. -/
theorem cnjeeCMIEst_approx {Ω β γ : Type*} [MeasurableSpace Ω] [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {d_x d_y d_z : ℕ} {a : Fin d_x → ℕ} [∀ m, NeZero (a m)] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)}
    {Y_raw : ℕ → Ω → β} {Z_raw : ℕ → Ω → γ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y_raw k))
    (hZ_meas : ∀ k, Measurable (Z_raw k))
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, (Y_raw i ω, Z_raw i ω)))
      (fun ω ↦ (X j ω, (Y_raw j ω, Z_raw j ω))) μ)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (X k ω, (Y_raw k ω, Z_raw k ω)))
      (fun ω ↦ (X 0 ω, (Y_raw 0 ω, Z_raw 0 ω))) μ μ)
    (ψY : β → Fin d_y → ℝ) (hψY : Function.Injective ψY)
    (ψZ : γ → Fin d_z → ℝ) (hψZ : Function.Injective ψZ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N_Z N_ZY : Fin d_x → ℕ) (R_Z R_ZY : Fin d_x → ℝ)
      (net_Z : ∀ m : Fin d_x, SoftmaxClassifierNet (d_z + m.1) (N_Z m) (a m))
      (net_ZY : ∀ m : Fin d_x, SoftmaxClassifierNet (d_z + (d_y + m.1)) (N_ZY m) (a m)),
      (∀ m, 0 < N_Z m ∧ 0 ≤ R_Z m ∧ (net_Z m).toParam ∈
        paramBox (SoftmaxClassifierNet.paramDim (d_z + m.1) (N_Z m) (a m)) (R_Z m)) ∧
      (∀ m, 0 < N_ZY m ∧ 0 ≤ R_ZY m ∧ (net_ZY m).toParam ∈
        paramBox (SoftmaxClassifierNet.paramDim (d_z + (d_y + m.1)) (N_ZY m) (a m)) (R_ZY m)) ∧
      ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
        |InformationTheory.condMutualInfoRVReal (X 0) (Y_raw 0) (Z_raw 0) μ -
          cnjeeCMIEst (fun m ↦ (net_Z m).prob Real.sigmoid) (fun m ↦ (net_ZY m).prob Real.sigmoid)
            (fun i ↦ X i ω) (fun i ↦ ψY (Y_raw i ω)) (fun i ↦ ψZ (Z_raw i ω)) n| ≤
          2 * (d_x : ℝ) * ε := by
  let projXZ : (∀ j : Fin d_x, Fin (a j)) × (β × γ) → (∀ j : Fin d_x, Fin (a j)) × γ :=
    fun p ↦ (p.1, p.2.2)
  have hprojXZ : Measurable projXZ := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  obtain ⟨N_Z, R_Z, net_Z, hbox_Z, hae_Z⟩ := cnjeeEstimator_approx hX_meas hZ_meas
    (fun i j hij ↦ (hindep hij).comp hprojXZ hprojXZ) (fun k ↦ (hident k).comp hprojXZ)
    ψZ hψZ hε
  have hm_ZY : ∀ m : Fin d_x,
      ∃ (N_m : ℕ) (R_m : ℝ) (net_m : SoftmaxClassifierNet (d_z + (d_y + m.1)) N_m (a m)),
        0 < N_m ∧ 0 ≤ R_m ∧
        net_m.toParam ∈
          paramBox (SoftmaxClassifierNet.paramDim (d_z + (d_y + m.1)) N_m (a m)) R_m ∧
        |classifierCE μ ((fun p ↦ embedCondTwoPrefix m (ψZ p.1.1, ψY p.1.2, p.2)) ∘
            fun ω ↦ ((Z_raw 0 ω, Y_raw 0 ω), prefixCoords m (X 0 ω))) (fun ω ↦ X 0 ω m)
            (net_m.prob Real.sigmoid) -
          InformationTheory.condEntropyRVReal (fun ω ↦ X 0 ω m)
            (fun ω ↦ ((Z_raw 0 ω, Y_raw 0 ω), prefixCoords m (X 0 ω))) μ| ≤ ε / 2 ∧
        ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
          |InformationTheory.condEntropyRVReal (fun ω ↦ X 0 ω m)
              (fun ω ↦ ((Z_raw 0 ω, Y_raw 0 ω), prefixCoords m (X 0 ω))) μ -
            empiricalClassifierCE
              (fun i ↦ embedCondTwoPrefix m
                (ψZ (Z_raw i ω), ψY (Y_raw i ω), prefixCoords m (X i ω)))
              (fun i ↦ X i ω m) (net_m.prob Real.sigmoid) n| ≤ ε := fun m ↦ by
    let φ2 : (γ × β) × (∀ j : Fin m.1, Fin (a ⟨j.1, j.2.trans m.2⟩)) →
        Fin (d_z + (d_y + m.1)) → ℝ :=
      fun p ↦ embedCondTwoPrefix m (ψZ p.1.1, ψY p.1.2, p.2)
    have hφ2 : Function.Injective φ2 := by
      rintro ⟨⟨z₁, y₁⟩, u₁⟩ ⟨⟨z₂, y₂⟩, u₂⟩ h
      have hinj := embedCondTwoPrefix_injective m h
      have hz : z₁ = z₂ := hψZ (congrArg Prod.fst hinj)
      have hy : y₁ = y₂ := hψY (congrArg (fun p ↦ p.2.1) hinj)
      have hu : u₁ = u₂ := congrArg (fun p ↦ p.2.2) hinj
      subst hz; subst hy; subst hu; rfl
    let gm : (∀ j : Fin d_x, Fin (a j)) × (β × γ) →
        ((γ × β) × (∀ j : Fin m.1, Fin (a ⟨j.1, j.2.trans m.2⟩))) × Fin (a m) :=
      fun p ↦ (((p.2.2, p.2.1), prefixCoords m p.1), p.1 m)
    have hgm : Measurable gm :=
      (((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_prefixCoords m).comp measurable_fst)).prodMk
        ((measurable_pi_apply m).comp measurable_fst)
    exact ae_eventually_abs_empiricalClassifierCE_sub_condEntropyRVReal_le
      (U := fun k ω ↦ ((Z_raw k ω, Y_raw k ω), prefixCoords m (X k ω)))
      (Y := fun k ω ↦ X k ω m)
      (fun k ↦ ((hZ_meas k).prodMk (hY_meas k)).prodMk
        ((measurable_prefixCoords m).comp (hX_meas k)))
      (fun k ↦ (measurable_pi_apply m).comp (hX_meas k))
      (fun i j hij ↦ (hindep hij).comp hgm hgm) (fun k ↦ (hident k).comp hgm) φ2 hφ2 hε
  choose N_ZY R_ZY net_ZY hN_ZY hR_ZY hbox_ZY _ hae_ZY using hm_ZY
  refine ⟨N_Z, N_ZY, R_Z, R_ZY, net_Z, net_ZY, hbox_Z, fun m ↦ ⟨hN_ZY m, hR_ZY m, hbox_ZY m⟩, ?_⟩
  have hcmi : InformationTheory.condMutualInfoRVReal (X 0) (Y_raw 0) (Z_raw 0) μ =
      InformationTheory.condEntropyRVReal (X 0) (Z_raw 0) μ -
        InformationTheory.condEntropyRVReal (X 0) (fun ω ↦ (Z_raw 0 ω, Y_raw 0 ω)) μ :=
    condMutualInfoRVReal_eq_sub_left (hX_meas 0).aemeasurable (hY_meas 0).aemeasurable
      (hZ_meas 0).aemeasurable
  have hchain_ZY : InformationTheory.condEntropyRVReal (X 0) (fun ω ↦ (Z_raw 0 ω, Y_raw 0 ω)) μ =
      ∑ m : Fin d_x, InformationTheory.condEntropyRVReal (fun ω ↦ X 0 ω m)
        (fun ω ↦ ((Z_raw 0 ω, Y_raw 0 ω), prefixCoords m (X 0 ω))) μ :=
    condJointEntropy_chainRule ((hZ_meas 0).prodMk (hY_meas 0)).aemeasurable
      fun m ↦ ((measurable_pi_apply m).comp (hX_meas 0)).aemeasurable
  filter_upwards [hae_Z, ae_all_iff.mpr hae_ZY] with ω ⟨N₁, hN₁⟩ hωm
  choose Nm hNm using hωm
  refine ⟨max N₁ (Finset.univ.sup Nm), fun n hn ↦ ?_⟩
  have h2 : |InformationTheory.condEntropyRVReal (X 0) (fun ω' ↦ (Z_raw 0 ω', Y_raw 0 ω')) μ -
      ∑ m : Fin d_x, empiricalClassifierCE
        (fun i ↦ condTwoPrefixFinReal m (ψZ (Z_raw i ω)) (ψY (Y_raw i ω)) (X i ω))
        (fun i ↦ X i ω m) ((net_ZY m).prob Real.sigmoid) n| ≤ (d_x : ℝ) * ε := by
    rw [hchain_ZY, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ ↦
      hNm m n (le_trans (Finset.le_sup (Finset.mem_univ m)) (le_trans (le_max_right _ _) hn))).trans
      (by simp))
  rw [hcmi, cnjeeCMIEst_def, sub_sub_sub_comm]
  linarith [abs_sub (InformationTheory.condEntropyRVReal (X 0) (Z_raw 0) μ -
      cnjeeEstimator (fun m ↦ (net_Z m).prob Real.sigmoid)
        (fun i ↦ X i ω) (fun i ↦ ψZ (Z_raw i ω)) n)
    (InformationTheory.condEntropyRVReal (X 0) (fun ω' ↦ (Z_raw 0 ω', Y_raw 0 ω')) μ -
      ∑ m : Fin d_x, empiricalClassifierCE
        (fun i ↦ condTwoPrefixFinReal m (ψZ (Z_raw i ω)) (ψY (Y_raw i ω)) (X i ω))
        (fun i ↦ X i ω m) ((net_ZY m).prob Real.sigmoid) n),
    hN₁ n (le_trans (le_max_left _ _) hn)]

/-- Approximation-style strong consistency (`IsStronglyConsistentApprox`) of `cnjeeCMIEst`. -/
theorem cnjeeCMIEst_stronglyConsistentApprox {Ω β γ : Type*} [MeasurableSpace Ω] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {d_x d_y d_z : ℕ} {a : Fin d_x → ℕ} [∀ m, NeZero (a m)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ∀ m : Fin d_x, Fin (a m)}
    {Y_raw : ℕ → Ω → β} {Z_raw : ℕ → Ω → γ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y_raw k))
    (hZ_meas : ∀ k, Measurable (Z_raw k))
    (hindep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, (Y_raw i ω, Z_raw i ω)))
      (fun ω ↦ (X j ω, (Y_raw j ω, Z_raw j ω))) μ)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (X k ω, (Y_raw k ω, Z_raw k ω)))
      (fun ω ↦ (X 0 ω, (Y_raw 0 ω, Z_raw 0 ω))) μ μ)
    (ψY : β → Fin d_y → ℝ) (hψY : Function.Injective ψY)
    (ψZ : γ → Fin d_z → ℝ) (hψZ : Function.Injective ψZ) :
    IsStronglyConsistentApprox μ
      (fun (κ : (∀ m : Fin d_x, Σ N_hid : ℕ, SoftmaxClassifierNet (d_z + m.1) N_hid (a m)) ×
          (∀ m : Fin d_x,
            Σ N_hid : ℕ, SoftmaxClassifierNet (d_z + (d_y + m.1)) N_hid (a m))) n ω ↦
        cnjeeCMIEst (fun m ↦ (κ.1 m).2.prob Real.sigmoid) (fun m ↦ (κ.2 m).2.prob Real.sigmoid)
          (fun i ↦ X i ω) (fun i ↦ ψY (Y_raw i ω)) (fun i ↦ ψZ (Z_raw i ω)) n)
      (InformationTheory.condMutualInfoRVReal (X 0) (Y_raw 0) (Z_raw 0) μ) := by
  intro ε hε δ hδ C hC
  let M : ℝ := max (2 * (d_x : ℝ)) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε' : ℝ := (C * ε) / M
  obtain ⟨N_Z, N_ZY, _, _, net_Z, net_ZY, _, _, hae⟩ := cnjeeCMIEst_approx hX_meas hY_meas
    hZ_meas hindep hident ψY hψY ψZ hψZ (by positivity : 0 < ε')
  refine ⟨(fun m ↦ ⟨N_Z m, net_Z m⟩, fun m ↦ ⟨N_ZY m, net_ZY m⟩), ?_⟩
  filter_upwards [hae] with ω ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ (hN n hn).trans ?_⟩
  have hle : 2 * (d_x : ℝ) * ε' ≤ M * ε' :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hmul : M * ε' = C * ε := by dsimp [ε']; field_simp [hM_pos.ne']
  linarith

/-- **Strong consistency of `C-NJEE` transfer entropy estimation** on i.i.d. trajectory windows:
approximating `TE_{X → Y}(t, k, l)` within `2 * d_y * ε` eventually almost surely. -/
theorem cnjeeTEEst_approx {Ω : Type*} [MeasurableSpace Ω] {d_x d_y : ℕ} {a : Fin d_x → ℕ}
    {b : Fin d_y → ℕ} [∀ m, NeZero (b m)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X_samp : ℕ → Ω → ℤ → ∀ j : Fin d_x, Fin (a j)}
    {Y_samp : ℕ → Ω → ℤ → ∀ m : Fin d_y, Fin (b m)} (t : ℤ) (k l : ℕ)
    (h_meas : ∀ i, Measurable (fun ω ↦ (Y_samp i ω (t + 1),
      lagWindow (fun s ω' ↦ X_samp i ω' s) t k ω,
      lagWindow (fun s ω' ↦ Y_samp i ω' s) t l ω)))
    (hindep : Pairwise fun i j ↦ IndepFun
      (fun ω ↦ (Y_samp i ω (t + 1),
        lagWindow (fun s ω' ↦ X_samp i ω' s) t k ω,
        lagWindow (fun s ω' ↦ Y_samp i ω' s) t l ω))
      (fun ω ↦ (Y_samp j ω (t + 1),
        lagWindow (fun s ω' ↦ X_samp j ω' s) t k ω,
        lagWindow (fun s ω' ↦ Y_samp j ω' s) t l ω)) μ)
    (hident : ∀ i, IdentDistrib
      (fun ω ↦ (Y_samp i ω (t + 1),
        lagWindow (fun s ω' ↦ X_samp i ω' s) t k ω,
        lagWindow (fun s ω' ↦ Y_samp i ω' s) t l ω))
      (fun ω ↦ (Y_samp 0 ω (t + 1),
        lagWindow (fun s ω' ↦ X_samp 0 ω' s) t k ω,
        lagWindow (fun s ω' ↦ Y_samp 0 ω' s) t l ω)) μ μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N_Yp N_both : Fin d_y → ℕ) (R_Yp R_both : Fin d_y → ℝ)
      (net_Yp : ∀ m : Fin d_y, SoftmaxClassifierNet ((l + 1) * d_y + m.1) (N_Yp m) (b m))
      (net_both : ∀ m : Fin d_y,
        SoftmaxClassifierNet ((l + 1) * d_y + ((k + 1) * d_x + m.1)) (N_both m) (b m)),
      (∀ m, 0 < N_Yp m ∧ 0 ≤ R_Yp m ∧ (net_Yp m).toParam ∈
        paramBox (SoftmaxClassifierNet.paramDim ((l + 1) * d_y + m.1) (N_Yp m) (b m)) (R_Yp m)) ∧
      (∀ m, 0 < N_both m ∧ 0 ≤ R_both m ∧ (net_both m).toParam ∈ paramBox
        (SoftmaxClassifierNet.paramDim ((l + 1) * d_y + ((k + 1) * d_x + m.1)) (N_both m) (b m))
        (R_both m)) ∧
      ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
        |transferEntropyRVReal (fun s ω' ↦ X_samp 0 ω' s) (fun s ω' ↦ Y_samp 0 ω' s) t k l μ -
          cnjeeTEEst (fun m ↦ (net_Yp m).prob Real.sigmoid)
            (fun m ↦ (net_both m).prob Real.sigmoid) (fun i ↦ Y_samp i ω (t + 1))
            (fun i s ↦ finVecToReal (lagWindow (fun s' ω' ↦ X_samp i ω' s') t k ω s))
            (fun i s ↦ finVecToReal (lagWindow (fun s' ω' ↦ Y_samp i ω' s') t l ω s)) n| ≤
          2 * (d_y : ℝ) * ε := by
  let ψX : (Fin (k + 1) → ∀ j : Fin d_x, Fin (a j)) → Fin ((k + 1) * d_x) → ℝ :=
    fun w ↦ flattenSeq (fun s ↦ finVecToReal (w s))
  let ψY : (Fin (l + 1) → ∀ m : Fin d_y, Fin (b m)) → Fin ((l + 1) * d_y) → ℝ :=
    fun w ↦ flattenSeq (fun s ↦ finVecToReal (w s))
  have hψX : Function.Injective ψX := fun w₁ w₂ h ↦
    funext fun s ↦ finVecToReal_injective (congrFun (flattenSeq_injective h) s)
  have hψY : Function.Injective ψY := fun w₁ w₂ h ↦
    funext fun s ↦ finVecToReal_injective (congrFun (flattenSeq_injective h) s)
  have hYf_meas : ∀ i, Measurable (fun ω ↦ Y_samp i ω (t + 1)) :=
    fun i ↦ measurable_fst.comp (h_meas i)
  have hXp_meas : ∀ i, Measurable (fun ω ↦ lagWindow (fun s ω' ↦ X_samp i ω' s) t k ω) :=
    fun i ↦ (measurable_fst.comp measurable_snd).comp (h_meas i)
  have hYp_meas : ∀ i, Measurable (fun ω ↦ lagWindow (fun s ω' ↦ Y_samp i ω' s) t l ω) :=
    fun i ↦ (measurable_snd.comp measurable_snd).comp (h_meas i)
  have hcomm : transferEntropyRVReal (fun s ω' ↦ X_samp 0 ω' s)
      (fun s ω' ↦ Y_samp 0 ω' s) t k l μ = InformationTheory.condMutualInfoRVReal
        (fun ω ↦ Y_samp 0 ω (t + 1))
        (lagWindow (fun s ω' ↦ X_samp 0 ω' s) t k)
        (lagWindow (fun s ω' ↦ Y_samp 0 ω' s) t l) μ := by
    rw [transferEntropyRVReal_def, InformationTheory.condMutualInfoRVReal_comm
      (hXp_meas 0).aemeasurable (hYf_meas 0).aemeasurable (hYp_meas 0).aemeasurable]
  simpa only [hcomm, cnjeeTEEst_def, ψX, ψY] using
    cnjeeCMIEst_approx hYf_meas hXp_meas hYp_meas hindep hident ψX hψX ψY hψY hε

/-- Approximation-style strong consistency (`IsStronglyConsistentApprox`) of `cnjeeTEEst`. -/
theorem cnjeeTEEst_stronglyConsistentApprox {Ω : Type*} [MeasurableSpace Ω] {d_x d_y : ℕ}
    {a : Fin d_x → ℕ} {b : Fin d_y → ℕ} [∀ m, NeZero (b m)] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {X_samp : ℕ → Ω → ℤ → ∀ j : Fin d_x, Fin (a j)}
    {Y_samp : ℕ → Ω → ℤ → ∀ m : Fin d_y, Fin (b m)} (t : ℤ) (k l : ℕ)
    (h_meas : ∀ i, Measurable (fun ω ↦ (Y_samp i ω (t + 1),
      lagWindow (fun s ω' ↦ X_samp i ω' s) t k ω,
      lagWindow (fun s ω' ↦ Y_samp i ω' s) t l ω)))
    (hindep : Pairwise fun i j ↦ IndepFun
      (fun ω ↦ (Y_samp i ω (t + 1),
        lagWindow (fun s ω' ↦ X_samp i ω' s) t k ω,
        lagWindow (fun s ω' ↦ Y_samp i ω' s) t l ω))
      (fun ω ↦ (Y_samp j ω (t + 1),
        lagWindow (fun s ω' ↦ X_samp j ω' s) t k ω,
        lagWindow (fun s ω' ↦ Y_samp j ω' s) t l ω)) μ)
    (hident : ∀ i, IdentDistrib
      (fun ω ↦ (Y_samp i ω (t + 1),
        lagWindow (fun s ω' ↦ X_samp i ω' s) t k ω,
        lagWindow (fun s ω' ↦ Y_samp i ω' s) t l ω))
      (fun ω ↦ (Y_samp 0 ω (t + 1),
        lagWindow (fun s ω' ↦ X_samp 0 ω' s) t k ω,
        lagWindow (fun s ω' ↦ Y_samp 0 ω' s) t l ω)) μ μ) :
    IsStronglyConsistentApprox μ
      (fun (κ : (∀ m : Fin d_y,
            Σ N_hid : ℕ, SoftmaxClassifierNet ((l + 1) * d_y + m.1) N_hid (b m)) ×
          (∀ m : Fin d_y,
            Σ N_hid : ℕ, SoftmaxClassifierNet ((l + 1) * d_y + ((k + 1) * d_x + m.1))
              N_hid (b m))) n ω ↦
        cnjeeTEEst (fun m ↦ (κ.1 m).2.prob Real.sigmoid) (fun m ↦ (κ.2 m).2.prob Real.sigmoid)
          (fun i ↦ Y_samp i ω (t + 1))
          (fun i s ↦ finVecToReal (lagWindow (fun s' ω' ↦ X_samp i ω' s') t k ω s))
          (fun i s ↦ finVecToReal (lagWindow (fun s' ω' ↦ Y_samp i ω' s') t l ω s)) n)
      (transferEntropyRVReal (fun s ω' ↦ X_samp 0 ω' s) (fun s ω' ↦ Y_samp 0 ω' s) t k l μ) := by
  intro ε hε δ hδ C hC
  let M : ℝ := max (2 * (d_y : ℝ)) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε' : ℝ := (C * ε) / M
  obtain ⟨N_Yp, N_both, _, _, net_Yp, net_both, _, _, hae⟩ :=
    cnjeeTEEst_approx t k l h_meas hindep hident (by positivity : 0 < ε')
  refine ⟨(fun m ↦ ⟨N_Yp m, net_Yp m⟩, fun m ↦ ⟨N_both m, net_both m⟩), ?_⟩
  filter_upwards [hae] with ω ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ (hN n hn).trans ?_⟩
  have hle : 2 * (d_y : ℝ) * ε' ≤ M * ε' :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hmul : M * ε' = C * ε := by dsimp [ε']; field_simp [hM_pos.ne']
  linarith

end InfoMeasuresConsistency

/-! ### Concrete Non-Degenerate Intended-Domain Witness -/

section Witness

private lemma witnessJointMeasure_singleton_apply (y : Fin 2) (u : Fin 2 → Fin 2) :
    witnessJointMeasure {(y, u)} = (((if u 0 = y then (3 : ℕ) else 1 : ℕ) : ℝ≥0∞) / 16) := by
  rw [witnessJointMeasure_def,
    witnessJointPMF.toMeasure_apply_singleton (y, u) (measurableSet_singleton _),
    witnessJointPMF_apply]

private lemma witnessJointMeasure_singleton_pos (y : Fin 2) (u : Fin 2 → Fin 2) :
    0 < witnessJointMeasure {(y, u)} := by
  rw [witnessJointMeasure_singleton_apply]
  split_ifs <;> norm_num

/-- **Concrete non-degenerate intended-domain witness** instantiating strong consistency of
`NJEE` (`njeeEstimator` and `njeeAlgoEst`), `C-NJEE` (`cnjeeEstimator` and `cnjeeAlgoEst`), and
`njeeMIEst` jointly on the i.i.d. process `Measure.infinitePi fun _ : ℕ ↦ witnessJointMeasure`
over `Fin 2 × (Fin 2 → Fin 2)` with `0 < shannonEntropyRVReal`, `0 < condEntropyRVReal`, and
`0 < mutualInfoReal`. -/
theorem exists_njee_cnjee_mi_witness :
    let μ : Measure (ℕ → Fin 2 × (Fin 2 → Fin 2)) :=
      Measure.infinitePi fun _ : ℕ ↦ witnessJointMeasure
    let X : ℕ → (ℕ → Fin 2 × (Fin 2 → Fin 2)) → (Fin 2 → Fin 2) := fun i ω ↦ (ω i).2
    let Y : ℕ → (ℕ → Fin 2 × (Fin 2 → Fin 2)) → Fin 2 := fun i ω ↦ (ω i).1
    let ψ : Fin 2 → Fin 1 → ℝ := fun y _ ↦ (y : ℝ)
    IsProbabilityMeasure μ ∧
      0 < InformationTheory.shannonEntropyRVReal (X 0) μ ∧
      0 < InformationTheory.condEntropyRVReal (X 0) (Y 0) μ ∧
      0 < mutualInfoReal (X 0) (Y 0) μ ∧
      IsStronglyConsistentApprox μ
        (fun (κ : ∀ m : Fin 2, Σ N_hid : ℕ, SoftmaxClassifierNet m.1 N_hid 2) n ω ↦
          njeeEstimator plugInEntropyEst (fun m ↦ (κ m).2.prob Real.sigmoid) (fun i ↦ X i ω) n)
        (InformationTheory.shannonEntropyRVReal (X 0) μ) ∧
      IsStronglyConsistentApprox μ
        (fun (κ : Fin 2 → ℕ × ℝ) n ω ↦
          njeeAlgoEst plugInEntropyEst
            (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim m.1 (κ m).1 2) (κ m).2)
            (fun m ↦ SoftmaxClassifierNet.paramProb m.1 (κ m).1 2 Real.sigmoid)
            (fun i ↦ X i ω) n)
        (InformationTheory.shannonEntropyRVReal (X 0) μ) ∧
      IsStronglyConsistentApprox μ
        (fun (κ : ∀ m : Fin 2, Σ N_hid : ℕ, SoftmaxClassifierNet (1 + m.1) N_hid 2) n ω ↦
          cnjeeEstimator (fun m ↦ (κ m).2.prob Real.sigmoid)
            (fun i ↦ X i ω) (fun i ↦ ψ (Y i ω)) n)
        (InformationTheory.condEntropyRVReal (X 0) (Y 0) μ) ∧
      IsStronglyConsistentApprox μ
        (fun (κ : Fin 2 → ℕ × ℝ) n ω ↦
          cnjeeAlgoEst
            (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim (1 + m.1) (κ m).1 2) (κ m).2)
            (fun m ↦ SoftmaxClassifierNet.paramProb (1 + m.1) (κ m).1 2 Real.sigmoid)
            (fun i ↦ X i ω) (fun i ↦ ψ (Y i ω)) n)
        (InformationTheory.condEntropyRVReal (X 0) (Y 0) μ) ∧
      IsStronglyConsistentApprox μ
        (fun (κ : (∀ m : Fin 2, Σ N_hid : ℕ, SoftmaxClassifierNet m.1 N_hid 2) ×
            (∀ m : Fin 2, Σ N_hid : ℕ, SoftmaxClassifierNet (1 + m.1) N_hid 2)) n ω ↦
          njeeMIEst plugInEntropyEst (fun m ↦ (κ.1 m).2.prob Real.sigmoid)
            (fun m ↦ (κ.2 m).2.prob Real.sigmoid) (fun i ↦ X i ω) (fun i ↦ ψ (Y i ω)) n)
        (mutualInfoReal (X 0) (Y 0) μ) := by
  let μ : Measure (ℕ → Fin 2 × (Fin 2 → Fin 2)) :=
    Measure.infinitePi fun _ : ℕ ↦ witnessJointMeasure
  let X : ℕ → (ℕ → Fin 2 × (Fin 2 → Fin 2)) → (Fin 2 → Fin 2) := fun i ω ↦ (ω i).2
  let Y : ℕ → (ℕ → Fin 2 × (Fin 2 → Fin 2)) → Fin 2 := fun i ω ↦ (ω i).1
  let ψ : Fin 2 → Fin 1 → ℝ := fun y _ ↦ (y : ℝ)
  have hψ : Function.Injective ψ := fun y₁ y₂ h ↦ Fin.ext (Nat.cast_inj.mp (congrFun h 0))
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ measurable_snd.comp (measurable_pi_apply k)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have hindep_XY : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) μ := fun i j hij ↦
    ((TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ witnessJointMeasure)).indepFun hij).comp measurable_swap measurable_swap
  have hident_XY : ∀ k,
      IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ := fun k ↦
    (Measure.identDistrib_eval_infinitePi witnessJointMeasure k 0).comp measurable_swap
  have hindep_X : Pairwise fun i j ↦ IndepFun (X i) (X j) μ :=
    fun i j hij ↦ (hindep_XY hij).comp measurable_fst measurable_fst
  have hident_X : ∀ k, IdentDistrib (X k) (X 0) μ μ :=
    fun k ↦ (hident_XY k).comp measurable_fst
  have heval0 : μ.map (fun ω : ℕ → Fin 2 × (Fin 2 → Fin 2) ↦ ω 0) = witnessJointMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ witnessJointMeasure) 0
  have hmap_X0 : μ.map (X 0) = witnessJointMeasure.map Prod.snd := by
    rw [show X 0 = Prod.snd ∘ (fun ω : ℕ → Fin 2 × (Fin 2 → Fin 2) ↦ ω 0) from rfl,
      ← Measure.map_map measurable_snd (measurable_pi_apply 0), heval0]
  have hmap_Y0 : μ.map (Y 0) = witnessJointMeasure.map Prod.fst := by
    rw [show Y 0 = Prod.fst ∘ (fun ω : ℕ → Fin 2 × (Fin 2 → Fin 2) ↦ ω 0) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply 0), heval0]
  have hmap_XY0 : μ.map (fun ω ↦ (X 0 ω, Y 0 ω)) = witnessJointMeasure.map Prod.swap := by
    rw [show (fun ω ↦ (X 0 ω, Y 0 ω)) = Prod.swap ∘
        (fun ω : ℕ → Fin 2 × (Fin 2 → Fin 2) ↦ ω 0) from rfl,
      ← Measure.map_map measurable_swap (measurable_pi_apply 0), heval0]
  have hH_pos : 0 < InformationTheory.shannonEntropyRVReal (X 0) μ := by
    refine lt_of_le_of_ne (InformationTheory.shannonEntropyReal_nonneg _) (fun h0 ↦ ?_)
    obtain ⟨u, hu⟩ := (InformationTheory.shannonEntropyReal_eq_zero_iff (μ.map (X 0))).mp h0.symm
    let u₀ : Fin 2 → Fin 2 := fun _ ↦ 0
    let u₁ : Fin 2 → Fin 2 := fun _ ↦ 1
    have hmem_pos : ∀ v : Fin 2 → Fin 2, 0 < (μ.map (X 0)) {v} := fun v ↦ by
      rw [hmap_X0, Measure.map_apply measurable_snd (measurableSet_singleton v)]
      exact lt_of_lt_of_le (witnessJointMeasure_singleton_pos 0 v)
        (measure_mono (Set.singleton_subset_iff.mpr rfl))
    have hu₀ := hmem_pos u₀
    have hu₁ := hmem_pos u₁
    rw [hu, Measure.dirac_apply' _ (measurableSet_singleton _)] at hu₀ hu₁
    by_cases h0u : u₀ = u
    · have h1u : u₁ ≠ u := fun h ↦ by
        have := congrFun (h0u.trans h.symm) 0
        simp [u₀, u₁] at this
      simp [Set.indicator_of_notMem (show u ∉ ({u₁} : Set (Fin 2 → Fin 2)) by simp [h1u.symm])]
        at hu₁
    · simp [Set.indicator_of_notMem (show u ∉ ({u₀} : Set (Fin 2 → Fin 2)) by simp [Ne.symm h0u])]
        at hu₀
  have hcond_pos : 0 < InformationTheory.condEntropyRVReal (X 0) (Y 0) μ := by
    refine lt_of_le_of_ne (InformationTheory.condEntropyRVReal_nonneg (X 0) (Y 0) μ) (fun h0 ↦ ?_)
    have hY0_ne : μ.map (Y 0) {0} ≠ 0 := by
      rw [hmap_Y0, Measure.map_apply measurable_fst (measurableSet_singleton 0)]
      exact (lt_of_lt_of_le (witnessJointMeasure_singleton_pos 0 (fun _ ↦ 0))
        (measure_mono (Set.singleton_subset_iff.mpr rfl))).ne'
    obtain ⟨u, hu⟩ := (InformationTheory.condEntropyRVReal_eq_zero_iff
      (hX_meas 0).aemeasurable (hY_meas 0).aemeasurable).mp h0.symm 0 hY0_ne
    let u' : Fin 2 → Fin 2 := fun j ↦ if u j = 0 then 1 else 0
    have hu'_ne : u' ≠ u := fun h ↦ by
      have := congrFun h 0
      by_cases hu0 : u 0 = 0
      · simp [u', hu0] at this
      · simp [u', hu0] at this; exact hu0 this.symm
    have hle : witnessJointMeasure {(0, u')} + witnessJointMeasure {(0, u)} ≤
        witnessJointMeasure (Prod.fst ⁻¹' {0}) := by
      rw [← measure_union (by simp [hu'_ne]) (measurableSet_singleton _)]
      exact measure_mono (by rintro ⟨y, v⟩ (h | h) <;> simp_all)
    have hLHS : witnessJointMeasure {(0, u)} = witnessJointMeasure (Prod.fst ⁻¹' {0}) := by
      rw [← Measure.map_apply measurable_fst (measurableSet_singleton 0), ← hmap_Y0, ← hu,
        hmap_XY0, Measure.map_apply measurable_swap (measurableSet_singleton (u, 0)),
        show Prod.swap ⁻¹' ({(u, 0)} : Set ((Fin 2 → Fin 2) × Fin 2)) = {(0, u)} by
          ext ⟨y, v⟩; simp [and_comm]]
    rw [hLHS] at hle
    have htr := ENNReal.toReal_mono (measure_ne_top _ _) hle
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
    linarith [ENNReal.toReal_pos (witnessJointMeasure_singleton_pos 0 u').ne' (measure_ne_top _ _)]
  have hmi_pos : 0 < mutualInfoReal (X 0) (Y 0) μ := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg (fun h0 ↦ ?_)
    have hnot_indep : ¬ IndepFun (X 0) (Y 0) μ := fun hind ↦
      condEntropyRVReal_witnessJointMeasure_pos.2 <| by
        rw [indepFun_iff_measure_inter_preimage_eq_mul]
        intro s t hs ht
        have hind_yx := hind.symm
        rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind_yx
        have h1 : witnessJointMeasure (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t) =
            μ (Y 0 ⁻¹' s ∩ X 0 ⁻¹' t) := by
          rw [← heval0, Measure.map_apply
            (measurable_pi_apply (X := fun _ : ℕ ↦ Fin 2 × (Fin 2 → Fin 2)) 0)
            ((hs.preimage measurable_fst).inter (ht.preimage measurable_snd))]; rfl
        have h2 : witnessJointMeasure (Prod.fst ⁻¹' s) = μ (Y 0 ⁻¹' s) := by
          rw [← heval0, Measure.map_apply
            (measurable_pi_apply (X := fun _ : ℕ ↦ Fin 2 × (Fin 2 → Fin 2)) 0)
            (hs.preimage measurable_fst)]; rfl
        have h3 : witnessJointMeasure (Prod.snd ⁻¹' t) = μ (X 0 ⁻¹' t) := by
          rw [← heval0, Measure.map_apply
            (measurable_pi_apply (X := fun _ : ℕ ↦ Fin 2 × (Fin 2 → Fin 2)) 0)
            (ht.preimage measurable_snd)]; rfl
        rw [h1, h2, h3]
        exact hind_yx s t hs ht
    rw [mutualInfoReal_eq_entropy_sub_condEntropy (hX_meas 0).aemeasurable (hY_meas 0).aemeasurable,
      eq_comm, sub_eq_zero, eq_comm,
      InformationTheory.condEntropyRVReal_eq_shannonEntropyRVReal_iff
        (hX_meas 0).aemeasurable (hY_meas 0).aemeasurable] at h0
    exact hnot_indep h0
  exact ⟨inferInstance, hH_pos, hcond_pos, hmi_pos,
    njeeEstimator_plugIn_stronglyConsistentApprox hX_meas hindep_X hident_X,
    njeeAlgoEst_plugIn_stronglyConsistentApprox hX_meas hindep_X hident_X,
    cnjeeEstimator_stronglyConsistentApprox hX_meas hY_meas hindep_XY hident_XY ψ hψ,
    cnjeeAlgoEst_stronglyConsistentApprox hX_meas hY_meas hindep_XY hident_XY ψ hψ,
    njeeMIEst_plugIn_stronglyConsistentApprox hX_meas hY_meas hindep_XY hident_XY ψ hψ⟩

end Witness

end Papers.arxiv_2012_11197

end
