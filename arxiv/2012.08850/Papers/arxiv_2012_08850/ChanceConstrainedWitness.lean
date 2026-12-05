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
Wasserstein Ambiguity Sets", arXiv:2012.08850 (v1), https://arxiv.org/abs/2012.08850v1.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08850.ChanceConstrainedConsistency

import Papers.arxiv_2012_08850.UnitIntervalWitness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Two-Dimensional Continuous-Distribution Witness for DRCCP Consistency

This module constructs a non-degenerate continuous-distribution witness on
`EuclideanSpace ℝ (Fin 2)` under an atomless uniform `1`-Wasserstein distribution on
`[0, 1] ⊆ ℝ¹` (pushed forward from `Papers.arxiv_2012_08850.uniformUnitInterval`) satisfying
both branches of `Papers.arxiv_2012_08850.IsRegularCCP` and all hypotheses and conclusions of
`Papers.arxiv_2012_08850.asymptotic_consistency_drccp`
(`drccp_uniformUnitInterval_witness`) from Section IV of Cherukuri and Hota, *Consistency of
Distributionally Robust Risk- and Chance-Constrained Optimization under Wasserstein Ambiguity Sets*
(`arXiv:2012.08850v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_08850.drccp_uniformUnitInterval_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2012.08850v1`), Section IV:

*  and :
  `drccp_uniformUnitInterval_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_08850

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

section Witness

private lemma map_isometry_isFiniteSampleGuarantee
    {Ξ₁ Ξ₂ : Type*} [MetricSpace Ξ₁] [CompleteSpace Ξ₁] [SecondCountableTopology Ξ₁]
    [MeasurableSpace Ξ₁] [BorelSpace Ξ₁] [MetricSpace Ξ₂] [CompleteSpace Ξ₂]
    [SecondCountableTopology Ξ₂] [MeasurableSpace Ξ₂] [BorelSpace Ξ₂]
    {P : TauCeti.WassersteinSpace 1 Ξ₁} {β ε : ℕ+ → ℝ}
    (hfs : IsFiniteSampleGuarantee P β ε) (e : Ξ₁ ≃ᵐ Ξ₂) (he : Isometry e) :
    IsFiniteSampleGuarantee (TauCeti.WassersteinSpace.mapIsometryEquiv (p := 1) e he P) β ε := by
  rw [isFiniteSampleGuarantee_iff] at hfs ⊢
  rcases hfs with ⟨hβ, hε_pos, hβ_sum, hε_lim, hprob⟩
  refine ⟨hβ, hε_pos, hβ_sum, hε_lim, fun N ↦ ?_⟩
  let P₂ : TauCeti.WassersteinSpace 1 Ξ₂ :=
    TauCeti.WassersteinSpace.mapIsometryEquiv (p := 1) e he P
  let μ₁ : Measure Ξ₁ := ((P : ProbabilityMeasure Ξ₁) : Measure Ξ₁)
  let μ₂ : Measure Ξ₂ := ((P₂ : ProbabilityMeasure Ξ₂) : Measure Ξ₂)
  have hμ₂_eq : μ₂ = μ₁.map e := by
    dsimp only [μ₂, P₂]; rw [TauCeti.WassersteinSpace.mapIsometryEquiv_apply,
      TauCeti.WassersteinSpace.coe_map, ProbabilityMeasure.toMeasure_map]
  have hemp_map : ∀ ξ₁ : Fin N → Ξ₁,
      TauCeti.WassersteinSpace.mapIsometryEquiv (p := 1) e he (empiricalWasserstein1 N ξ₁) =
        empiricalWasserstein1 N (e ∘ ξ₁) := fun ξ₁ ↦ by
    apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [TauCeti.WassersteinSpace.mapIsometryEquiv_apply, TauCeti.WassersteinSpace.coe_map,
      ProbabilityMeasure.toMeasure_map, toMeasure_empiricalWasserstein1_eq_empiricalFiniteMeasure,
      toMeasure_empiricalWasserstein1_eq_empiricalFiniteMeasure]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply e.measurable hs,
      TauCeti.Probability.empiricalFiniteMeasure_apply (e.measurable hs),
      TauCeti.Probability.empiricalFiniteMeasure_apply hs]; congr 1
  let ePi : (Fin N → Ξ₁) → (Fin N → Ξ₂) := fun ξ₁ i ↦ e (ξ₁ i)
  have hePi_meas : Measurable ePi :=
    Measurable.of_eval fun i ↦ e.measurable.comp (measurable_pi_apply i)
  have hmp : MeasurePreserving ePi (Measure.pi fun _ : Fin N ↦ μ₁)
      (Measure.pi fun _ : Fin N ↦ μ₂) := by
    refine ⟨hePi_meas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply hePi_meas (MeasurableSet.univ_pi hs)]
    have hpre : ePi ⁻¹' Set.univ.pi s = Set.univ.pi (fun i ↦ e ⁻¹' s i) := by ext ξ₁; simp [ePi]
    rw [hpre, Measure.pi_pi]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hμ₂_eq, Measure.map_apply e.measurable (hs i)]
  let G₂ : Set (Fin N → Ξ₂) := {ξ₂ : Fin N → Ξ₂ | dist P₂ (empiricalWasserstein1 N ξ₂) ≤ ε N}
  have hG₂_meas : MeasurableSet G₂ :=
    measurableSet_le (measurable_dist_empiricalWasserstein1 P₂ N) measurable_const
  have hpre_G : ePi ⁻¹' G₂ = {ξ₁ : Fin N → Ξ₁ | dist P (empiricalWasserstein1 N ξ₁) ≤ ε N} := by
    ext ξ₁; simp only [Set.mem_preimage, G₂, Set.mem_ofPred_eq]
    have hcomp : ePi ξ₁ = e ∘ ξ₁ := rfl
    rw [hcomp, ← hemp_map ξ₁]; dsimp only [P₂]
    rw [(TauCeti.WassersteinSpace.mapIsometryEquiv (p := 1) e he).dist_eq]
  rw [measureReal_def, ← hmp.map_eq, Measure.map_apply hePi_meas hG₂_meas, hpre_G,
    ← measureReal_def]; exact hprob N

private abbrev unitBox1 : Set (EuclideanSpace ℝ (Fin 1)) :=
  {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (0 : ℝ) 1}

private lemma isClosed_unitBox1 : IsClosed unitBox1 :=
  isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)

private noncomputable def unitIntervalToBox1Homeomorph : Set.Icc (0 : ℝ) 1 ≃ₜ unitBox1 where
  toFun u := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (u : ℝ)), u.2⟩
  invFun z := ⟨(z : EuclideanSpace ℝ (Fin 1)) 0, z.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv z := by apply Subtype.ext; ext i; rw [Fin.fin_one_eq_zero i]
  continuous_toFun :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).subtype_mk _

private lemma isometry_unitIntervalToBox1 :
    Isometry unitIntervalToBox1Homeomorph.toMeasurableEquiv := by
  rw [isometry_iff_dist_eq]; intro u v
  change dist (WithLp.toLp 2 (fun _ : Fin 1 ↦ (u : ℝ)))
    (WithLp.toLp 2 (fun _ : Fin 1 ↦ (v : ℝ))) = dist u v
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg]; rfl

private lemma volume_unitInterval_le {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Set.Icc (0 : ℝ) 1)).real {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ r} =
      min r 1 := by
  have hmeas : MeasurableSet {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ r} :=
    (isClosed_Iic.preimage continuous_subtype_val).measurableSet
  rw [measureReal_def, unitInterval.volume_def, Measure.comap_apply _ Subtype.coe_injective
    (fun s hs ↦ measurableSet_Icc.subtype_image hs) _ hmeas]
  have himg : Subtype.val '' {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ r} = Set.Icc 0 (min r 1) := by
    ext t; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_Icc, le_min_iff]
    exact ⟨fun ⟨x, ⟨hx0, hx1⟩, hxr, hxt⟩ ↦ ⟨hxt ▸ hx0, hxt ▸ hxr, hxt ▸ hx1⟩,
      fun ⟨ht0, htr, ht1⟩ ↦ ⟨t, ⟨ht0, ht1⟩, htr, rfl⟩⟩
  rw [himg, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (le_min hr zero_le_one)]

private lemma witness_uniformContinuous :
    UniformContinuous (fun p : EuclideanSpace ℝ (Fin 2) × unitBox1 ↦
      (p.2 : EuclideanSpace ℝ (Fin 1)) 0 - p.1 0 - p.1 1) := by
  have h1 : LipschitzWith 1 (fun p : EuclideanSpace ℝ (Fin 2) × unitBox1 ↦
      (p.2 : EuclideanSpace ℝ (Fin 1)) 0) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro p q; rw [NNReal.coe_one, one_mul]
    have hd : dist ((p.2 : EuclideanSpace ℝ (Fin 1)) 0)
        ((q.2 : EuclideanSpace ℝ (Fin 1)) 0) = dist p.2 q.2 := by
      rw [Subtype.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg]
    exact hd.trans_le (le_max_right (dist p.1 q.1) (dist p.2 q.2))
  have h2 : LipschitzWith 1 (fun p : EuclideanSpace ℝ (Fin 2) × unitBox1 ↦ p.1 0) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro p q
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← PiLp.sub_apply, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (p.1 - q.1) (0 : Fin 2)).trans
      ((dist_eq_norm _ _).symm.trans_le (le_max_left (dist p.1 q.1) (dist p.2 q.2)))
  have h3 : LipschitzWith 1 (fun p : EuclideanSpace ℝ (Fin 2) × unitBox1 ↦ p.1 1) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro p q
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← PiLp.sub_apply, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (p.1 - q.1) (1 : Fin 2)).trans
      ((dist_eq_norm _ _).symm.trans_le (le_max_left (dist p.1 q.1) (dist p.2 q.2)))
  exact (h1.uniformContinuous.sub h2.uniformContinuous).sub h3.uniformContinuous

private lemma witness_innerSemicontinuous :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (0 : ℝ) 2 ∧ x 1 ∈ Set.Icc (0 : ℝ) 2}
    let F : EuclideanSpace ℝ (Fin 2) × unitBox1 → ℝ :=
      fun p ↦ (p.2 : EuclideanSpace ℝ (Fin 1)) 0 - p.1 0 - p.1 1
    IsInnerSemicontinuousSetMap X (fun x ↦ {ξ : unitBox1 | F (x, ξ) ≤ 0}) := by
  intro X F x _ y hy U hU
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hU
  have hcont_sum : Continuous fun x' : EuclideanSpace ℝ (Fin 2) ↦ x' 0 + x' 1 :=
    (PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)
  have hev_sum : ∀ᶠ x' in 𝓝[X] x, |(x' 0 + x' 1) - (x 0 + x 1)| < δ := by
    have hnhds : ∀ᶠ x' in 𝓝 x, dist (x' 0 + x' 1) (x 0 + x 1) < δ :=
      (hcont_sum.tendsto x).eventually (Metric.ball_mem_nhds _ hδ_pos)
    exact (hnhds.filter_mono nhdsWithin_le_nhds).mono fun x' hx' ↦ by rwa [Real.dist_eq] at hx'
  refine (hev_sum.and self_mem_nhdsWithin).mono fun x' ⟨hdiff, hx'⟩ ↦ ?_
  let y₀ : ℝ := (y : EuclideanSpace ℝ (Fin 1)) 0
  have hy₀_mem : y₀ ∈ Set.Icc (0 : ℝ) 1 := y.2
  have hy_le : y₀ ≤ x 0 + x 1 := by have h : y₀ - x 0 - x 1 ≤ 0 := hy; linarith
  have hx'_nn : 0 ≤ x' 0 + x' 1 := by linarith [hx'.1.1, hx'.2.1]
  let t' : ℝ := min y₀ (x' 0 + x' 1)
  have ht'_Icc : t' ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min hy₀_mem.1 hx'_nn, (min_le_left _ _).trans hy₀_mem.2⟩
  let y' : unitBox1 := unitIntervalToBox1Homeomorph ⟨t', ht'_Icc⟩
  have hy'_H : y' ∈ {ξ : unitBox1 | F (x', ξ) ≤ 0} := by
    change t' - x' 0 - x' 1 ≤ 0; linarith [min_le_right y₀ (x' 0 + x' 1)]
  refine ⟨y', hy'_H, hδ_ball ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_one,
    Real.sqrt_sq dist_nonneg, Real.dist_eq]
  change |t' - y₀| < δ; rw [abs_lt]
  have h1 : t' ≤ y₀ := min_le_left _ _
  have h2 : y₀ - δ < t' := lt_min (by linarith) (by linarith [(abs_lt.mp hdiff).1])
  constructor <;> linarith

/-- **Non-degenerate two-dimensional continuous-distribution witness** for `IsRegularCCP` and
`asymptotic_consistency_drccp`: on `X = [0, 2]² ⊆ EuclideanSpace ℝ (Fin 2)`,
`Ξsub = {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ [0, 1]}`, `c = (1, 1)`, `α = 1 / 4`, and
`F(x, ξ) = ξ₀ - x₀ - x₁`, there exists an atomless (`NullSingletonClass`) uniform `1`-Wasserstein
distribution `P_unif` on the complete closed uncertainty set `Ξsub` such that `X` is compact,
closed, and convex, **both** Branch (i) and Branch (ii) of `IsRegularCCP X P_unif F` hold
simultaneously, `P_unif` admits a finite-sample Wasserstein guarantee `(β, ε)`,
`ccpOptimalValueReal X c P_unif α F = 3 / 4` is attained at
`xStar = (3 / 4, 0) ∈ closure {x ∈ X | 1 - α < ccpProbFn P_unif F x}`, and the full almost-sure
consistency conclusion of `asymptotic_consistency_drccp` holds. -/
theorem drccp_uniformUnitInterval_witness :
    let Ξsub : Set (EuclideanSpace ℝ (Fin 1)) :=
      {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (0 : ℝ) 1}
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (0 : ℝ) 2 ∧ x 1 ∈ Set.Icc (0 : ℝ) 2}
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
    let α : ℝ := 1 / 4
    let F : EuclideanSpace ℝ (Fin 2) × Ξsub → ℝ :=
      fun p ↦ (p.2 : EuclideanSpace ℝ (Fin 1)) 0 - p.1 0 - p.1 1
    let xStar : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i.val = 0 then (3 / 4 : ℝ) else 0)
    IsClosed Ξsub ∧ IsCompact X ∧ IsClosed X ∧ Convex ℝ X ∧ α ∈ Set.Ioo 0 1 ∧
      ∃ (_ : CompleteSpace Ξsub) (P_unif : TauCeti.WassersteinSpace 1 Ξsub),
        NullSingletonClass ((P_unif : ProbabilityMeasure Ξsub) : Measure Ξsub) ∧
        (∀ x ∈ X, ccpProbFn P_unif F x = min (x 0 + x 1) 1) ∧
        (∀ x ∈ X, ((P_unif : ProbabilityMeasure Ξsub) : Measure Ξsub)
          {ξ : Ξsub | F (x, ξ) = 0} = 0) ∧
        (∀ x ∈ X, Convex ℝ ((Subtype.val : Ξsub → EuclideanSpace ℝ (Fin 1)) ''
          {ξ : Ξsub | F (x, ξ) ≤ 0})) ∧
        IsContinuousSetMap X (fun x ↦ {ξ : Ξsub | F (x, ξ) ≤ 0}) ∧
        (∀ x ∈ X, ((P_unif : ProbabilityMeasure Ξsub) : Measure Ξsub)
          (frontier {ξ : Ξsub | F (x, ξ) ≤ 0}) = 0) ∧
        IsRegularCCP X P_unif F ∧
        ccpOptimalValueReal X c P_unif α F = 3 / 4 ∧
        xStar ∈ ccpOptimizers X c P_unif α F ∧
        xStar ∈ closure {x ∈ X | 1 - α < ccpProbFn P_unif F x} ∧
        ∃ β ε : ℕ+ → ℝ, IsFiniteSampleGuarantee P_unif β ε ∧
          (Measure.infinitePi fun _ : ℕ ↦ ((P_unif : ProbabilityMeasure Ξsub) : Measure Ξsub))
            {ω : ℕ → Ξsub |
              (∀ᶠ N : ℕ+ in atTop,
                (drccpFeasibleSet X N (samplePrefix N ω) (ε N) α F).Nonempty ∧
                  ccpOptimalValue X c P_unif α F ≤
                    drccpOptimalValue X c N (samplePrefix N ω) (ε N) α F ∧
                  ccpOptimalValueReal X c P_unif α F ≤
                    drccpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F) ∧
              Tendsto (fun N : ℕ+ ↦ drccpOptimalValue X c N (samplePrefix N ω) (ε N) α F)
                atTop (𝓝 (ccpOptimalValue X c P_unif α F)) ∧
              Tendsto (fun N : ℕ+ ↦ drccpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F)
                atTop (𝓝 (ccpOptimalValueReal X c P_unif α F)) ∧
              ∀ xSeq : ℕ+ → EuclideanSpace ℝ (Fin 2),
                (∀ᶠ N : ℕ+ in atTop,
                  xSeq N ∈ drccpOptimizers X c N (samplePrefix N ω) (ε N) α F) →
                ∀ xBar : EuclideanSpace ℝ (Fin 2),
                  MapClusterPt xBar atTop xSeq → xBar ∈ ccpOptimizers X c P_unif α F} = 1 := by
  intro Ξsub X c α F xStar
  have hX_eq : X = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
      Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 2) := by
    ext x; simp only [X, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    refine ⟨fun ⟨h0, h1⟩ ↦ ⟨fun i ↦ x i, fun i ↦ ?_, rfl⟩,
      fun ⟨v, hv, hvx⟩ ↦ ⟨hvx ▸ hv 0, hvx ▸ hv 1⟩⟩
    fin_cases i <;> assumption
  have hX_compact : IsCompact X :=
    hX_eq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
  have hX_conv : Convex ℝ X := by
    intro x hx y hy a b ha hb hab
    simp only [X, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Set.mem_Icc] at hx hy ⊢
    exact ⟨⟨by nlinarith [hx.1.1, hy.1.1], by nlinarith [hx.1.2, hy.1.2]⟩,
      ⟨by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩⟩
  have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 := by dsimp only [α]; norm_num
  have hΞ_comp : CompleteSpace Ξsub := isClosed_unitBox1.completeSpace_coe
  let e : Set.Icc (0 : ℝ) 1 ≃ᵐ Ξsub := unitIntervalToBox1Homeomorph.toMeasurableEquiv
  let P_unif : TauCeti.WassersteinSpace 1 Ξsub :=
    TauCeti.WassersteinSpace.mapIsometryEquiv (p := 1) e isometry_unitIntervalToBox1
      uniformUnitInterval
  have hP_meas : ((P_unif : ProbabilityMeasure Ξsub) : Measure Ξsub) =
      (volume : Measure (Set.Icc (0 : ℝ) 1)).map e := by
    dsimp only [P_unif]; rw [TauCeti.WassersteinSpace.mapIsometryEquiv_apply,
      TauCeti.WassersteinSpace.coe_map, ProbabilityMeasure.toMeasure_map,
      toMeasure_uniformUnitInterval]
  have hno_atoms : NullSingletonClass ((P_unif : ProbabilityMeasure Ξsub) : Measure Ξsub) := by
    refine ⟨fun z ↦ ?_⟩
    rw [hP_meas, Measure.map_apply e.measurable (measurableSet_singleton z),
      ← toMeasure_uniformUnitInterval]
    have hsub : (e ⁻¹' ({z} : Set Ξsub)).Subsingleton :=
      fun u hu v hv ↦ e.injective (hu.trans hv.symm)
    exact hsub.measure_zero _
  have hF_uc : UniformContinuous F := witness_uniformContinuous
  have hzero_level : ∀ x ∈ X,
      ((P_unif : ProbabilityMeasure Ξsub) : Measure Ξsub) {ξ : Ξsub | F (x, ξ) = 0} = 0 := by
    intro x _
    have hsubsing : {ξ : Ξsub | F (x, ξ) = 0}.Subsingleton := fun u hu v hv ↦ by
      have hu' : (u : EuclideanSpace ℝ (Fin 1)) 0 - x 0 - x 1 = 0 := hu
      have hv' : (v : EuclideanSpace ℝ (Fin 1)) 0 - x 0 - x 1 = 0 := hv
      apply Subtype.ext; ext i; rw [Fin.fin_one_eq_zero i]; linarith
    exact hsubsing.measure_zero _
  have hH_conv : ∀ x ∈ X,
      Convex ℝ ((Subtype.val : Ξsub → EuclideanSpace ℝ (Fin 1)) '' {ξ : Ξsub | F (x, ξ) ≤ 0}) := by
    rintro x _ _ ⟨ξ₁, hξ₁, rfl⟩ _ ⟨ξ₂, hξ₂, rfl⟩ a b ha hb hab
    have hmem_box : a • (ξ₁ : EuclideanSpace ℝ (Fin 1)) +
        b • (ξ₂ : EuclideanSpace ℝ (Fin 1)) ∈ Ξsub := by
      simp only [Ξsub, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
      exact ⟨by nlinarith [ξ₁.2.1, ξ₂.2.1], by nlinarith [ξ₁.2.2, ξ₂.2.2]⟩
    refine ⟨⟨_, hmem_box⟩, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq, F, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hξ₁ hξ₂ ⊢
    have h1 := mul_nonpos_of_nonneg_of_nonpos ha hξ₁
    have h2 := mul_nonpos_of_nonneg_of_nonpos hb hξ₂
    have h3 : a * ((ξ₁ : EuclideanSpace ℝ (Fin 1)) 0 - x 0 - x 1) +
        b * ((ξ₂ : EuclideanSpace ℝ (Fin 1)) 0 - x 0 - x 1) =
        a * (ξ₁ : EuclideanSpace ℝ (Fin 1)) 0 + b * (ξ₂ : EuclideanSpace ℝ (Fin 1)) 0 -
          (a + b) * (x 0 + x 1) := by ring
    rw [hab, one_mul] at h3; linarith
  have hH_cont : IsContinuousSetMap X (fun x ↦ {ξ : Ξsub | F (x, ξ) ≤ 0}) :=
    ⟨witness_innerSemicontinuous,
      isOuterSemicontinuousSetMap_sublevel_of_continuous X hF_uc.continuous⟩
  have hreg : IsRegularCCP X P_unif F := ⟨hF_uc, Or.inl hzero_level⟩
  have hprob_eval : ∀ x ∈ X, ccpProbFn P_unif F x = min (x 0 + x 1) 1 := by
    intro x hx
    have hmeas_le : MeasurableSet {ξ : Ξsub | F (x, ξ) ≤ 0} :=
      (isClosed_Iic.preimage
        (hF_uc.continuous.comp (continuous_const.prodMk continuous_id))).measurableSet
    rw [ccpProbFn_apply, measureReal_def, hP_meas, Measure.map_apply e.measurable hmeas_le,
      ← measureReal_def]
    have hpre : e ⁻¹' {ξ : Ξsub | F (x, ξ) ≤ 0} =
        {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ x 0 + x 1} := by
      ext u; change (u : ℝ) - x 0 - x 1 ≤ 0 ↔ (u : ℝ) ≤ x 0 + x 1
      constructor <;> intro h <;> linarith
    rw [hpre, volume_unitInterval_le (by linarith [hx.1.1, hx.2.1])]
  have hc_inner : ∀ y : EuclideanSpace ℝ (Fin 2), inner ℝ c y = y 0 + y 1 := fun y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [c]
  have hxStar0 : xStar 0 = 3 / 4 := rfl
  have hxStar1 : xStar 1 = 0 := rfl
  have hxStar_X : xStar ∈ X := by
    change xStar 0 ∈ Set.Icc (0 : ℝ) 2 ∧ xStar 1 ∈ Set.Icc (0 : ℝ) 2
    rw [hxStar0, hxStar1, Set.mem_Icc, Set.mem_Icc]; norm_num
  have hxStar_opt : xStar ∈ ccpOptimizers X c P_unif α F := by
    refine ⟨⟨hxStar_X, ?_⟩, fun y hy ↦ ?_⟩
    · rw [hprob_eval xStar hxStar_X, hxStar0, hxStar1]; dsimp only [α]; norm_num
    · have hy_ge : 1 - α ≤ min (y 0 + y 1) 1 := by have h := hy.2; rwa [hprob_eval y hy.1] at h
      rw [hc_inner xStar, hc_inner y, hxStar0, hxStar1]; dsimp only [α] at hy_ge
      linarith [min_le_left (y 0 + y 1) 1]
  have hJ_val : ccpOptimalValueReal X c P_unif α F = 3 / 4 := by
    rw [ccpOptimalValueReal_eq_of_mem_ccpOptimizers hxStar_opt, hc_inner xStar, hxStar0, hxStar1,
      add_zero]
  have hxStar_cl : xStar ∈ closure {x ∈ X | 1 - α < ccpProbFn P_unif F x} := by
    rw [mem_closure_iff_seq_limit]
    let uSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i.val = 0 then 3 / 4 + 1 / ((k : ℝ) + 5) else 0)
    refine ⟨uSeq, fun k ↦ ?_, ?_⟩
    · have hu0 : uSeq k 0 = 3 / 4 + 1 / ((k : ℝ) + 5) := rfl
      have hu1 : uSeq k 1 = 0 := rfl
      have hk_pos : 0 < 1 / ((k : ℝ) + 5) := by positivity
      have hk_le : 1 / ((k : ℝ) + 5) ≤ 1 / 5 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hu_X : uSeq k ∈ X := by
        change uSeq k 0 ∈ Set.Icc (0 : ℝ) 2 ∧ uSeq k 1 ∈ Set.Icc (0 : ℝ) 2
        rw [hu0, hu1, Set.mem_Icc, Set.mem_Icc]
        exact ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, by norm_num⟩⟩
      refine ⟨hu_X, ?_⟩
      rw [hprob_eval (uSeq k) hu_X, hu0, hu1, add_zero, min_eq_left (by linarith)]
      dsimp only [α]; linarith
    · rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
      refine ⟨K, fun k hk ↦ ?_⟩
      have hu0 : uSeq k 0 = 3 / 4 + 1 / ((k : ℝ) + 5) := rfl
      have hu1 : uSeq k 1 = 0 := rfl
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hu0, hu1, hxStar0, hxStar1, dist_self,
        sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq dist_nonneg, Real.dist_eq,
        add_sub_cancel_left, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
      have hK' : 1 < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK
      have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      nlinarith
  obtain ⟨β, ε, hfs₀⟩ := exists_isFiniteSampleGuarantee_uniformUnitInterval
  have hfs_unif : IsFiniteSampleGuarantee P_unif β ε :=
    map_isometry_isFiniteSampleGuarantee hfs₀ e isometry_unitIntervalToBox1
  refine ⟨isClosed_unitBox1, hX_compact, hX_compact.isClosed, hX_conv, hα_mem, hΞ_comp, P_unif,
    hno_atoms, hprob_eval, hzero_level, hH_conv, hH_cont, hreg.measure_frontier_eq_zero, hreg,
    hJ_val, hxStar_opt, hxStar_cl, β, ε, hfs_unif, ?_⟩
  exact asymptotic_consistency_drccp hX_compact.isClosed hreg hfs_unif
    ⟨xStar, hxStar_opt, hxStar_cl⟩

end Witness

end Papers.arxiv_2012_08850
