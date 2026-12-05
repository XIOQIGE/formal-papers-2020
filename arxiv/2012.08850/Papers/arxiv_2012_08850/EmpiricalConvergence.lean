module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Cherukuri, Ashish R. Hota,
   "Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under
   Wasserstein Ambiguity Sets", arXiv:2012.08850, https://arxiv.org/abs/2012.08850v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ashish Cherukuri and Ashish R. Hota,
"Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under
Wasserstein Ambiguity Sets", arXiv:2012.08850, https://arxiv.org/abs/2012.08850v1.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2012_08850.WassersteinBalls

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Finite-Sample Guarantees and Uniform Wasserstein Convergence

This module formalizes finite-sample concentration guarantees,
almost-sure uniform convergence of shrinking empirical Wasserstein ambiguity balls, and the
atomless uniform distribution
`Papers.arxiv_2012_08850.uniformUnitInterval` on `Set.Icc (0 : ℝ) 1` from Section III of Cherukuri
and Hota, *Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under
Wasserstein Ambiguity Sets* (`arXiv:2012.08850v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_08850.samplePrefix`, `Papers.arxiv_2012_08850.samplePrefix_def`,
  `Papers.arxiv_2012_08850.samplePrefix_apply`,
  `Papers.arxiv_2012_08850.measurable_samplePrefix`,
  `Papers.arxiv_2012_08850.measurePreserving_samplePrefix`.
* `Papers.arxiv_2012_08850.IsFiniteSampleGuarantee`,
  `Papers.arxiv_2012_08850.isFiniteSampleGuarantee_def`,
  `Papers.arxiv_2012_08850.isFiniteSampleGuarantee_iff`,
  `Papers.arxiv_2012_08850.ae_eventually_mem_wassersteinAmbiguityBall1`,
  `Papers.arxiv_2012_08850.prob_eventually_mem_wassersteinAmbiguityBall1`,
  `Papers.arxiv_2012_08850.bddAbove_dist_wassersteinAmbiguityBall1`,
  `Papers.arxiv_2012_08850.sup_dist_wassersteinAmbiguityBall1_le_two_mul`,
  `Papers.arxiv_2012_08850.ae_tendsto_sup_dist_wassersteinAmbiguityBall1`,
  `Papers.arxiv_2012_08850.uniform_convergence_distributions`.
* `Papers.arxiv_2012_08850.uniformUnitInterval`,
  `Papers.arxiv_2012_08850.uniformUnitInterval_def`,
  `Papers.arxiv_2012_08850.toProbabilityMeasure_uniformUnitInterval`,
  `Papers.arxiv_2012_08850.toMeasure_uniformUnitInterval`,
  `Papers.arxiv_2012_08850.instNullSingletonClassUniformUnitInterval`,
  `Papers.arxiv_2012_08850.integral_uniformUnitInterval`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2012.08850v1`), Section III:

*  and :
  `samplePrefix`, `samplePrefix_def`, `samplePrefix_apply`, `measurable_samplePrefix`,
  `measurePreserving_samplePrefix`, `IsFiniteSampleGuarantee`, `isFiniteSampleGuarantee_def`,
  `isFiniteSampleGuarantee_iff`.
* :
  `ae_eventually_mem_wassersteinAmbiguityBall1`, `prob_eventually_mem_wassersteinAmbiguityBall1`,
  `bddAbove_dist_wassersteinAmbiguityBall1`, `sup_dist_wassersteinAmbiguityBall1_le_two_mul`,
  `ae_tendsto_sup_dist_wassersteinAmbiguityBall1`, `uniform_convergence_distributions`.
* Atomless `[0, 1]` base distribution for witness constructions:
  `uniformUnitInterval`, `uniformUnitInterval_def`, `toProbabilityMeasure_uniformUnitInterval`,
  `toMeasure_uniformUnitInterval`, `instNullSingletonClassUniformUnitInterval`,
  `integral_uniformUnitInterval`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_08850

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

section SamplePrefix

/-- Prefix projection extracting the first `N` realizations `(ω 0, ..., ω (N - 1))` from an
infinite sample path `ω : ℕ → Ξ`. -/
def samplePrefix {Ξ : Type*} (N : ℕ+) (ω : ℕ → Ξ) : Fin N → Ξ := fun i ↦ ω i.val

/-- Definitional unfolding of `samplePrefix`. -/
theorem samplePrefix_def {Ξ : Type*} (N : ℕ+) (ω : ℕ → Ξ) :
    samplePrefix N ω = fun i ↦ ω i.val := rfl

/-- Coordinatewise evaluation of `samplePrefix`. -/
@[simp, grind =]
theorem samplePrefix_apply {Ξ : Type*} (N : ℕ+) (ω : ℕ → Ξ) (i : Fin N) :
    samplePrefix N ω i = ω i.val := rfl

/-- Measurability of `samplePrefix N` for the product σ-algebras. -/
@[fun_prop]
theorem measurable_samplePrefix {Ξ : Type*} [MeasurableSpace Ξ] (N : ℕ+) :
    Measurable (samplePrefix N : (ℕ → Ξ) → (Fin N → Ξ)) :=
  Measurable.of_eval fun i : Fin N ↦ measurable_pi_apply i.val

/-- Pushing the infinite i.i.d. product measure `Measure.infinitePi` forward along `samplePrefix N`
preserves measure onto the `N`-fold product `Measure.pi`. -/
theorem measurePreserving_samplePrefix {Ξ : Type*} [MeasurableSpace Ξ] [PseudoEMetricSpace Ξ]
    (P : TauCeti.WassersteinSpace 1 Ξ) (N : ℕ+) :
    MeasurePreserving (samplePrefix N)
      (Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ))
      (Measure.pi fun _ : Fin N ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ)) := by
  let μ : Measure Ξ := ((P : ProbabilityMeasure Ξ) : Measure Ξ)
  refine ⟨measurable_samplePrefix N, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_samplePrefix N) (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set Ξ := fun k ↦ if hk : k < N then s ⟨k, hk⟩ else Set.univ
  have hpre : samplePrefix N ⁻¹' Set.univ.pi s = Set.pi (Finset.range N) t := by
    ext ω
    simp only [Set.mem_preimage, samplePrefix_apply, Set.mem_pi, Set.mem_univ, forall_true_left,
      Finset.mem_coe, Finset.mem_range, t]
    exact ⟨fun h k hk ↦ by rw [dite_eq_left hk]; exact h ⟨k, hk⟩,
      fun h i ↦ by simpa only [dite_eq_left i.isLt] using h i.val i.isLt⟩
  have ht_meas : ∀ k ∈ Finset.range (N : ℕ), MeasurableSet (t k) := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    simpa only [t, dite_eq_left hk] using hs ⟨k, hk⟩
  rw [hpre, Measure.infinitePi_pi (fun _ : ℕ ↦ μ) ht_meas]
  have hrhs : (∏ i : Fin N, ((P : ProbabilityMeasure Ξ) : Measure Ξ) (s i)) =
      ∏ i : Fin N, μ (t i.val) :=
    Finset.prod_congr rfl fun i _ ↦ by simp only [t, dite_eq_left i.isLt, μ]
  rw [hrhs, Fin.prod_univ_eq_prod_range (fun k ↦ μ (t k)) (N : ℕ)]

end SamplePrefix

section FiniteSampleConvergence

variable {Ξ : Type*} [MetricSpace Ξ] [CompleteSpace Ξ] [SecondCountableTopology Ξ]
  [MeasurableSpace Ξ] [BorelSpace Ξ]

/-- Sequence of finite-sample `1`-Wasserstein concentration guarantees for `P` with confidence
parameters `β : ℕ+ → ℝ` and radii `ε : ℕ+ → ℝ`: `β N ∈ (0, 1)` is summable, `ε N > 0` tends to `0`,
and `P^⊗N(W₁(P, P̂_N) ≤ ε N) ≥ 1 - β N` for every `N : ℕ+`. -/
def IsFiniteSampleGuarantee (P : TauCeti.WassersteinSpace 1 Ξ) (β ε : ℕ+ → ℝ) : Prop :=
  (∀ N : ℕ+, β N ∈ Set.Ioo 0 1) ∧ (∀ N : ℕ+, 0 < ε N) ∧ Summable β ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ N : ℕ+, 1 - β N ≤
      (Measure.pi fun _ : Fin N ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ)).real
        {ξ : Fin N → Ξ | dist P (empiricalWasserstein1 N ξ) ≤ ε N}

/-- Definitional unfolding of `IsFiniteSampleGuarantee`. -/
theorem isFiniteSampleGuarantee_def (P : TauCeti.WassersteinSpace 1 Ξ) (β ε : ℕ+ → ℝ) :
    IsFiniteSampleGuarantee P β ε ↔
      (∀ N : ℕ+, β N ∈ Set.Ioo 0 1) ∧ (∀ N : ℕ+, 0 < ε N) ∧ Summable β ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ N : ℕ+, 1 - β N ≤
          (Measure.pi fun _ : Fin N ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ)).real
            {ξ : Fin N → Ξ | dist P (empiricalWasserstein1 N ξ) ≤ ε N} := Iff.rfl

/-- Equivalence characterization of `IsFiniteSampleGuarantee`. -/
@[simp, grind =]
theorem isFiniteSampleGuarantee_iff {P : TauCeti.WassersteinSpace 1 Ξ} {β ε : ℕ+ → ℝ} :
    IsFiniteSampleGuarantee P β ε ↔
      (∀ N : ℕ+, β N ∈ Set.Ioo 0 1) ∧ (∀ N : ℕ+, 0 < ε N) ∧ Summable β ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ N : ℕ+, 1 - β N ≤
          (Measure.pi fun _ : Fin N ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ)).real
            {ξ : Fin N → Ξ | dist P (empiricalWasserstein1 N ξ) ≤ ε N} := Iff.rfl

private lemma prob_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ s) :
    μ s = 1 := by
  have hc : μ sᶜ = 0 := ae_iff.mp h
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
    _ = μ (s ∪ sᶜ) := by rw [Set.union_compl_self]
    _ ≤ μ s + μ sᶜ := measure_union_le s sᶜ
    _ = μ s := by rw [hc, add_zero]

/-- Under `IsFiniteSampleGuarantee P β ε`, for `P^⊗∞`-almost every sample path `ω`, `P` eventually
belongs to the empirical Wasserstein ambiguity ball `wassersteinAmbiguityBall1 N (samplePrefix N ω)
(ε N)`. -/
theorem ae_eventually_mem_wassersteinAmbiguityBall1 {P : TauCeti.WassersteinSpace 1 Ξ}
    {β ε : ℕ+ → ℝ} (h : IsFiniteSampleGuarantee P β ε) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ)),
      ∀ᶠ N : ℕ+ in atTop, P ∈ wassersteinAmbiguityBall1 N (samplePrefix N ω) (ε N) := by
  rcases h with ⟨hβ_Ioo, _hε_pos, hβ_sum, _hε_lim, hprob⟩
  let μ : Measure Ξ := ((P : ProbabilityMeasure Ξ) : Measure Ξ)
  let P_inf : Measure (ℕ → Ξ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let B : ℕ+ → Set (ℕ → Ξ) := fun N ↦
    {ω : ℕ → Ξ | P ∉ wassersteinAmbiguityBall1 N (samplePrefix N ω) (ε N)}
  have hB_le : ∀ N : ℕ+, P_inf (B N) ≤ ENNReal.ofReal (β N) := fun N ↦ by
    let G : Set (Fin N → Ξ) := {ξ : Fin N → Ξ | dist P (empiricalWasserstein1 N ξ) ≤ ε N}
    have hG_meas : MeasurableSet G :=
      measurableSet_le (measurable_dist_empiricalWasserstein1 P N) measurable_const
    have hB_pre : B N = samplePrefix N ⁻¹' Gᶜ := by
      ext ω
      simp [B, G, mem_wassersteinAmbiguityBall1_iff]
    have hmp := measurePreserving_samplePrefix P N
    have hmap_eq : P_inf (samplePrefix N ⁻¹' Gᶜ) =
        (Measure.pi fun _ : Fin N ↦ μ) Gᶜ := by
      rw [← hmp.map_eq, Measure.map_apply hmp.measurable hG_meas.compl]
    have hreal : P_inf.real (B N) ≤ β N := by
      rw [hB_pre, measureReal_def, hmap_eq, ← measureReal_def, measureReal_compl hG_meas,
        probReal_univ]
      linarith [hprob N]
    rw [← ENNReal.ofReal_toReal (measure_ne_top P_inf (B N))]
    exact ENNReal.ofReal_le_ofReal hreal
  have htsum_fin : (∑' N : ℕ+, P_inf (B N)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' N : ℕ+, β N)) ?_
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    calc ∑ N ∈ F, P_inf (B N)
        ≤ ∑ N ∈ F, ENNReal.ofReal (β N) := Finset.sum_le_sum fun N _ ↦ hB_le N
      _ = ENNReal.ofReal (∑ N ∈ F, β N) :=
          (ENNReal.ofReal_sum_of_nonneg fun N _ ↦ (hβ_Ioo N).1.le).symm
      _ ≤ ENNReal.ofReal (∑' N : ℕ+, β N) :=
          ENNReal.ofReal_le_ofReal (hβ_sum.sum_le_tsum F fun N _ ↦ (hβ_Ioo N).1.le)
  filter_upwards [ae_finite_setOfPred_mem htsum_fin] with ω hω_fin
  obtain ⟨M, hM⟩ := hω_fin.bddAbove
  refine eventually_atTop.mpr ⟨M + 1, fun N hN ↦ ?_⟩
  by_contra hnot
  have hle : (N : ℕ) ≤ (M : ℕ) := hM hnot
  have hge : (M : ℕ) + 1 ≤ (N : ℕ) := hN
  omega

/-- Probability-`1` form of eventual containment of `P` in
`wassersteinAmbiguityBall1 N (samplePrefix N ω) (ε N)` under `IsFiniteSampleGuarantee P β ε`. -/
theorem prob_eventually_mem_wassersteinAmbiguityBall1 {P : TauCeti.WassersteinSpace 1 Ξ}
    {β ε : ℕ+ → ℝ} (h : IsFiniteSampleGuarantee P β ε) :
    (Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ))
      {ω : ℕ → Ξ | ∀ᶠ N : ℕ+ in atTop,
        P ∈ wassersteinAmbiguityBall1 N (samplePrefix N ω) (ε N)} = 1 :=
  prob_eq_one_of_ae (ae_eventually_mem_wassersteinAmbiguityBall1 h)

/-- The distances `dist Q P` for `Q` ranging over `wassersteinAmbiguityBall1 N ξ θ` are bounded
above. -/
theorem bddAbove_dist_wassersteinAmbiguityBall1 (P : TauCeti.WassersteinSpace 1 Ξ) (N : ℕ+)
    (ξ : Fin N → Ξ) (θ : ℝ) :
    BddAbove ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦ dist Q P) ''
      wassersteinAmbiguityBall1 N ξ θ) := by
  refine ⟨θ + dist (empiricalWasserstein1 N ξ) P, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact (dist_triangle Q (empiricalWasserstein1 N ξ) P).trans
    (add_le_add (mem_wassersteinAmbiguityBall1_iff.mp hQ) le_rfl)

/-- Whenever `P ∈ wassersteinAmbiguityBall1 N ξ θ`, the worst-case distance
`sSup ((fun Q ↦ dist Q P) '' wassersteinAmbiguityBall1 N ξ θ)` lies in `[0, 2 * θ]`. -/
theorem sup_dist_wassersteinAmbiguityBall1_le_two_mul {P : TauCeti.WassersteinSpace 1 Ξ}
    {N : ℕ+} {ξ : Fin N → Ξ} {θ : ℝ} (hP : P ∈ wassersteinAmbiguityBall1 N ξ θ) :
    0 ≤ sSup ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦ dist Q P) ''
        wassersteinAmbiguityBall1 N ξ θ) ∧
      sSup ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦ dist Q P) ''
        wassersteinAmbiguityBall1 N ξ θ) ≤ 2 * θ := by
  have hP_dist : dist P (empiricalWasserstein1 N ξ) ≤ θ := mem_wassersteinAmbiguityBall1_iff.mp hP
  refine ⟨(dist_self P).symm.trans_le
    (le_csSup (bddAbove_dist_wassersteinAmbiguityBall1 P N ξ θ) ⟨P, hP, rfl⟩),
    csSup_le ⟨dist P P, P, hP, rfl⟩ ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  have hQ_dist : dist Q (empiricalWasserstein1 N ξ) ≤ θ := mem_wassersteinAmbiguityBall1_iff.mp hQ
  have htri := dist_triangle Q (empiricalWasserstein1 N ξ) P
  rw [dist_comm (empiricalWasserstein1 N ξ) P] at htri
  linarith

/-- Almost-sure form of uniform convergence of distributions in the empirical Wasserstein ambiguity
balls: under `IsFiniteSampleGuarantee P β ε`, for `P^⊗∞`-almost every `ω`,
`sSup {dist Q P | Q ∈ wassersteinAmbiguityBall1 N (samplePrefix N ω) (ε N)} → 0` as `N → ∞`. -/
theorem ae_tendsto_sup_dist_wassersteinAmbiguityBall1 {P : TauCeti.WassersteinSpace 1 Ξ}
    {β ε : ℕ+ → ℝ} (h : IsFiniteSampleGuarantee P β ε) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ)),
      Tendsto (fun N : ℕ+ ↦
        sSup ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦ dist Q P) ''
          wassersteinAmbiguityBall1 N (samplePrefix N ω) (ε N))) atTop (𝓝 0) := by
  have h2ε : Tendsto (fun N : ℕ+ ↦ 2 * ε N) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.2.2.2.1.const_mul 2
  filter_upwards [ae_eventually_mem_wassersteinAmbiguityBall1 h] with ω hω
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2ε
    (hω.mono fun N hN ↦ (sup_dist_wassersteinAmbiguityBall1_le_two_mul hN).1)
    (hω.mono fun N hN ↦ (sup_dist_wassersteinAmbiguityBall1_le_two_mul hN).2)

/-- **Uniform convergence of distributions** over shrinking empirical `1`-Wasserstein ambiguity
balls: under `IsFiniteSampleGuarantee P β ε`, with `P^⊗∞`-probability `1`,
`sSup ((fun Q ↦ dist Q P) '' wassersteinAmbiguityBall1 N (samplePrefix N ω) (ε N)) → 0` as
`N → ∞`. -/
theorem uniform_convergence_distributions {P : TauCeti.WassersteinSpace 1 Ξ}
    {β ε : ℕ+ → ℝ} (h : IsFiniteSampleGuarantee P β ε) :
    (Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ))
      {ω : ℕ → Ξ | Tendsto (fun N : ℕ+ ↦
        sSup ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦ dist Q P) ''
          wassersteinAmbiguityBall1 N (samplePrefix N ω) (ε N))) atTop (𝓝 0)} = 1 :=
  prob_eq_one_of_ae (ae_tendsto_sup_dist_wassersteinAmbiguityBall1 h)

end FiniteSampleConvergence

section UnitIntervalBase

/-- Atomless uniform probability distribution on the compact unit interval `Set.Icc (0 : ℝ) 1`,
bundled as an element of `TauCeti.WassersteinSpace 1 (Set.Icc (0 : ℝ) 1)`. -/
noncomputable def uniformUnitInterval : TauCeti.WassersteinSpace 1 (Set.Icc (0 : ℝ) 1) :=
  TauCeti.WassersteinSpace.mk ⟨(volume : Measure (Set.Icc (0 : ℝ) 1)), inferInstance⟩
    (TauCeti.hasFiniteMoment_of_boundedSpace (volume : Measure (Set.Icc (0 : ℝ) 1)))

/-- Definitional unfolding of `uniformUnitInterval`. -/
theorem uniformUnitInterval_def :
    uniformUnitInterval =
      TauCeti.WassersteinSpace.mk ⟨(volume : Measure (Set.Icc (0 : ℝ) 1)), inferInstance⟩
        (TauCeti.hasFiniteMoment_of_boundedSpace (volume : Measure (Set.Icc (0 : ℝ) 1))) := rfl

/-- Coercing `uniformUnitInterval` to `ProbabilityMeasure (Set.Icc (0 : ℝ) 1)` yields the canonical
Lebesgue probability measure on the unit interval. -/
@[simp, grind =]
theorem toProbabilityMeasure_uniformUnitInterval :
    (uniformUnitInterval : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) =
      ⟨(volume : Measure (Set.Icc (0 : ℝ) 1)), inferInstance⟩ :=
  TauCeti.WassersteinSpace.coe_mk _ _

/-- The underlying `Measure (Set.Icc (0 : ℝ) 1)` of `uniformUnitInterval` is `volume`. -/
theorem toMeasure_uniformUnitInterval :
    ((uniformUnitInterval : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
      Measure (Set.Icc (0 : ℝ) 1)) = volume := by
  rw [toProbabilityMeasure_uniformUnitInterval, ProbabilityMeasure.coe_mk]

/-- `uniformUnitInterval` is atomless (`NullSingletonClass`). -/
scoped instance instNullSingletonClassUniformUnitInterval :
    NullSingletonClass ((uniformUnitInterval : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
      Measure (Set.Icc (0 : ℝ) 1)) := by
  rw [toMeasure_uniformUnitInterval]; infer_instance

/-- Integration against `uniformUnitInterval` equals Lebesgue set integration over
`Set.Icc (0 : ℝ) 1`. -/
theorem integral_uniformUnitInterval (f : ℝ → ℝ) :
    ∫ x : Set.Icc (0 : ℝ) 1, f (x : ℝ)
        ∂((uniformUnitInterval : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
          Measure (Set.Icc (0 : ℝ) 1)) =
      ∫ x in Set.Icc (0 : ℝ) 1, f x := by
  rw [toMeasure_uniformUnitInterval, unitInterval.volume_def,
    integral_subtype_comap measurableSet_Icc]

end UnitIntervalBase

end Papers.arxiv_2012_08850
