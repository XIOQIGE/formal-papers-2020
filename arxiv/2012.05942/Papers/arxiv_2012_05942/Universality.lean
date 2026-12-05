module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin-Wei Huang, Ricky T. Q. Chen, Christos
   Tsirigotis, Aaron Courville, "Convex Potential Flows: Universal Probability Distributions
   with Optimal Transport and Convex Optimization", arXiv:2012.05942 (v1),
   https://arxiv.org/abs/2012.05942. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2012_05942.Approximation
public import TauCeti.MeasureTheory.OptimalTransport.Brenier
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.HasLaw
import Papers.arxiv_2012_05942.Modeling
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
import TauCeti.MeasureTheory.OptimalTransport.Cost.Quadratic
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic

/-!
# Brenier's Theorem and Distributional Universality of CP-Flows (`arXiv:2012.05942v1`)

Brenier's quadratic optimal transport theorem and distributional universality of CP-Flows
(`main.tex` §§2, 4; `appendix/universal_proof.tex`) under standard Lean axioms.

## Main declarations

- `thm_brenier`, `thm_brenier_withDensity`, `exists_convexOn_univ_brenier_of_bounded_target`,
  `not_exists_convexOn_univ_gradient_hasLaw_gaussian`
- `exists_seq_icnnPotential_tendstoInDistribution_of_bounded`, `ballUniformMeasure`,
  `truncateRedistributeLaw`, `truncateRedistributeLaw_eq_withDensity`, `truncateRedistributeRV`
- `tendstoInDistribution_of_ae_norm_sub_tendsto_zero`, `thm_cpflow_universal`,
  `thm_cpflow_universal_cpFlow`

## Source correspondence & errata

`main.tex` lines 201–205 (`eq:monge`) & 495–503 (`thm:cpflow_universal`);
`appendix/universal_proof.tex` lines 115–146. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2012_05942

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped InnerProductSpace ENNReal NNReal

private lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance

/-! ### 1. Brenier's Theorem for Quadratic Monge Optimal Transport (`main.tex` §2) -/

private lemma isKantorovichOptimalTransportMap_quadraticCost_iff {Y : Type*}
    [NormedAddCommGroup Y] [MeasurableSpace Y] {μ ν : Measure Y} {T : Y → Y} :
    TauCeti.IsKantorovichOptimalTransportMap quadraticCost μ ν T ↔
      TauCeti.IsKantorovichOptimalTransportMap halfQuadraticCost μ ν T := by
  have hcost : TauCeti.transportCost quadraticCost μ ν =
      2 * TauCeti.transportCost halfQuadraticCost μ ν := by
    rw [funext quadraticCost_eq_two_mul_halfQuadraticCost,
      TauCeti.transportCost_const_mul two_ne_zero ENNReal.ofNat_ne_top]
  rw [TauCeti.isKantorovichOptimalTransportMap_iff, TauCeti.isKantorovichOptimalTransportMap_iff,
    isMongeMinimizer_quadraticCost_iff, mongeCost_quadraticCost_eq, hcost]
  exact and_congr_right fun _ ↦ ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top

private lemma transportCost_halfQuadraticCost_ne_top {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) :
    TauCeti.transportCost (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞ :=
  ne_top_of_le_ne_top
    (by rw [(TauCeti.isCoupling_prod μ ν).lintegral_norm_sub_sq_div_two hμ2 hν2]; simp)
    (TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod μ ν) _)

/-- Brenier's theorem: for probability measures `μ, ν` on `ℝ^d` with finite second moments and
`μ ≪ volume`, there is a proper LSC convex potential `G` whose gradient uniquely solves the
Kantorovich and Monge problems for `quadraticCost`. -/
theorem thm_brenier {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) (hμ : μ ≪ volume) :
    ∃ G : EuclideanSpace ℝ (Fin d) → EReal,
      Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | G p.1 ≤ p.2} ∧ LowerSemicontinuous G ∧
      (∀ x, G x ≠ ⊥) ∧
      (∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, G x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun z ↦ (G z).toReal) x) ∧
      TauCeti.IsKantorovichOptimalTransportMap quadraticCost μ ν (gradient fun z ↦ (G z).toReal) ∧
      TauCeti.IsMongeMinimizer quadraticCost μ ν (gradient fun z ↦ (G z).toReal) ∧
      ∀ S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        TauCeti.IsMongeMinimizer quadraticCost μ ν S → S =ᵐ[μ] gradient fun z ↦ (G z).toReal := by
  obtain ⟨G, hconv, hlsc, hbot, hdiff, hKant_raw, -, huniq⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient (ρ := volume) hμ
      (transportCost_halfQuadraticCost_ne_top hμ2 hν2)
  have hcost : (halfQuadraticCost : EuclideanSpace ℝ (Fin d) × _ → ℝ≥0∞) =
      fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) := funext halfQuadraticCost_apply
  have hKant_half : TauCeti.IsKantorovichOptimalTransportMap halfQuadraticCost μ ν
      (gradient fun z ↦ (G z).toReal) := hcost.symm ▸ hKant_raw
  have hKant := isKantorovichOptimalTransportMap_quadraticCost_iff.mpr hKant_half
  exact ⟨G, hconv, hlsc, hbot, hdiff, hKant, hKant.isMongeMinimizer, fun S hS ↦
    huniq S (hcost ▸ TauCeti.isKantorovichOptimalTransportMap_iff.mpr
      ⟨isMongeMinimizer_quadraticCost_iff.mp hS, hKant_half.mongeCost_eq_transportCost⟩)⟩

/-- Brenier's theorem specialized to source measures given by a Lebesgue density. -/
theorem thm_brenier_withDensity {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) {pX : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpX : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (pX x))) :
    ∃ G : EuclideanSpace ℝ (Fin d) → EReal,
      Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | G p.1 ≤ p.2} ∧ LowerSemicontinuous G ∧
      (∀ x, G x ≠ ⊥) ∧
      (∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, G x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun z ↦ (G z).toReal) x) ∧
      TauCeti.IsKantorovichOptimalTransportMap quadraticCost μ ν (gradient fun z ↦ (G z).toReal) ∧
      TauCeti.IsMongeMinimizer quadraticCost μ ν (gradient fun z ↦ (G z).toReal) ∧
      ∀ S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        TauCeti.IsMongeMinimizer quadraticCost μ ν S → S =ᵐ[μ] gradient fun z ↦ (G z).toReal :=
  thm_brenier hμ2 hν2 (hpX ▸ withDensity_absolutelyContinuous volume _)

/-! ### 2. Bounded-Target Real-Valued Brenier Potential & Unbounded-Target Counterexample -/

private lemma memLp_id_of_compl_closedBall_eq_zero {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν] {R : ℝ}
    (hν : ν (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0) : MemLp id 2 ν :=
  MemLp.of_bound aestronglyMeasurable_id R <| ae_iff.mpr <| measure_mono_null
    (fun _ hy ↦ mt (fun h ↦ by rwa [Metric.mem_closedBall, dist_zero_right] at h) hy) hν

/-- Existence of a globally finite real-valued Lipschitz convex Brenier potential when the target
measure `ν` is supported inside a closed ball of radius `R`. -/
theorem exists_convexOn_univ_brenier_of_bounded_target {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp id 2 μ) (hμ : μ ≪ volume) {R : ℝ} (hR : 0 ≤ R)
    (hν : ν (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0) :
    ∃ G : EuclideanSpace ℝ (Fin d) → ℝ,
      ConvexOn ℝ Set.univ G ∧ LipschitzWith (Real.toNNReal R) G ∧ HasLaw (gradient G) ν μ ∧
      TauCeti.IsKantorovichOptimalTransportMap quadraticCost μ ν (gradient G) ∧
      TauCeti.IsMongeMinimizer quadraticCost μ ν (gradient G) := by
  have hν2 : MemLp id 2 ν := memLp_id_of_compl_closedBall_eq_zero hν
  obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling μ ν (ENNReal.continuous_ofReal.comp
    (((continuous_fst.sub continuous_snd).norm.pow 2).div_const 2)).lowerSemicontinuous
  obtain ⟨p₀, hp₀⟩ := Measure.nonempty_support (fun (h0 : π = 0) ↦ by
    have hu := hπ.toIsCoupling.measure_univ_left
    rw [h0, FunLike.coe_zero, Pi.zero_apply, measure_univ] at hu; exact one_ne_zero hu)
  have _ : Nonempty π.support := ⟨⟨p₀, hp₀⟩⟩
  have hsupp_ball : ∀ p ∈ π.support, ‖p.2‖ ≤ R := fun p hp ↦ by
    have hae_prod : ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) ∈ ae π := by
      rw [mem_ae_iff, show ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ =
          Prod.snd ⁻¹' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ by ext z; simp,
        ← Measure.map_apply measurable_snd isClosed_closedBall.measurableSet.compl]
      change π.snd (Metric.closedBall 0 R)ᶜ = 0; rw [hπ.snd_eq]; exact hν
    simpa [Metric.mem_closedBall, dist_zero_right] using (Measure.support_subset_of_isClosed
      (isClosed_univ.prod Metric.isClosed_closedBall) hae_prod hp).2
  obtain ⟨u, _, _, _, -, hsub⟩ :=
    hπ.exists_support_subset_subdifferential (transportCost_halfQuadraticCost_ne_top hμ2 hν2)
  have hu_ne_top : ∀ p ∈ π.support, u p.1 ≠ ⊤ :=
    fun p hp ↦ TauCeti.ne_top_of_mem_subdifferential (innerₗ _) (hsub hp)
  have hu_subgrad : ∀ p ∈ π.support, ∀ x, u x ≠ ⊤ →
      (u p.1).toReal + ⟪x - p.1, p.2⟫_ℝ ≤ (u x).toReal := fun p hp x hx ↦ by
    rw [← innerₗ_apply_apply]
    exact TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) (hsub hp) hx
  let φ (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (z : EuclideanSpace ℝ (Fin d)) : ℝ := (u p.1).toReal + ⟪z - p.1, p.2⟫_ℝ
  have hbdd : ∀ z, BddAbove (Set.range fun p : π.support ↦ φ p.1 z) := fun z ↦ by
    refine ⟨(u p₀.1).toReal + ‖z - p₀.1‖ * R, ?_⟩; rintro _ ⟨⟨p, hp⟩, rfl⟩
    have h1 := hu_subgrad p hp p₀.1 (hu_ne_top p₀ hp₀)
    have hsplit : ⟪z - p.1, p.2⟫_ℝ = ⟪p₀.1 - p.1, p.2⟫_ℝ + ⟪z - p₀.1, p.2⟫_ℝ := by
      rw [← inner_add_left]; congr 1; abel
    have hcs := (real_inner_le_norm (z - p₀.1) p.2).trans
      (mul_le_mul_of_nonneg_left (hsupp_ball p hp) (norm_nonneg _))
    dsimp [φ]; linarith
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ⨆ p : π.support, φ p.1 z
  have hG_eq : ∀ p : π.support, G p.1.1 = (u p.1.1).toReal := fun p ↦
    le_antisymm (ciSup_le fun q ↦ hu_subgrad q.1 q.2 p.1.1 (hu_ne_top p.1 p.2))
      ((show φ p.1 p.1.1 = (u p.1.1).toReal by simp [φ]) ▸ le_ciSup (hbdd p.1.1) p)
  have hG_lip_step : ∀ z₁ z₂, G z₁ - G z₂ ≤ R * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
    rw [sub_le_iff_le_add']; refine ciSup_le fun p ↦ ?_
    have hdiff : φ p.1 z₁ - φ p.1 z₂ = ⟪z₁ - z₂, p.1.2⟫_ℝ := by
      dsimp [φ]; rw [add_sub_add_left_eq_sub, ← inner_sub_left, sub_sub_sub_cancel_right]
    have hcs := (real_inner_le_norm (z₁ - z₂) p.1.2).trans
      ((mul_le_mul_of_nonneg_left (hsupp_ball p.1 p.2) (norm_nonneg _)).trans_eq (mul_comm _ _))
    linarith [le_ciSup (hbdd z₂) p]
  have hG_lip : LipschitzWith (Real.toNNReal R) G := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    rw [Real.coe_toNNReal R hR, Real.dist_eq, dist_eq_norm, abs_le]
    exact ⟨by have h := hG_lip_step z₂ z₁; rw [norm_sub_rev] at h; linarith, hG_lip_step z₁ z₂⟩
  have hG_conv : ConvexOn ℝ Set.univ G := ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦
    ciSup_le fun p ↦ by
      have haff : φ p.1 (a • z₁ + b • z₂) = a * φ p.1 z₁ + b * φ p.1 z₂ := by
        dsimp [φ]
        rw [show a • z₁ + b • z₂ - p.1.1 = a • (z₁ - p.1.1) + b • (z₂ - p.1.1) from by
          conv_lhs => rw [← one_smul ℝ p.1.1, ← hab, add_smul]
          rw [smul_sub, smul_sub]; abel,
          inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
        linear_combination (u p.1.1).toReal * hab.symm
      rw [haff, smul_eq_mul, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (hbdd z₁) p) ha)
        (mul_le_mul_of_nonneg_left (le_ciSup (hbdd z₂) p) hb)⟩
  have hdiff_μ : ∀ᵐ x ∂μ, DifferentiableAt ℝ G x :=
    hμ.ae_le ((hG_conv.ae_differentiableAt_of_mem (μ := volume)).mono fun x hx ↦ hx (mem_univ x))
  have hLaw : HasLaw (gradient G) ν μ := by
    refine ⟨(TauCeti.measurable_gradient G).aemeasurable, ?_⟩
    rw [← hπ.fst_eq]; change (π.map Prod.fst).map (gradient G) = ν
    rw [Measure.map_map (TauCeti.measurable_gradient G) measurable_fst]
    refine (Measure.map_congr (f := gradient G ∘ Prod.fst) (g := Prod.snd) ?_).trans hπ.snd_eq
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hπ.fst_eq.symm ▸ hdiff_μ),
      π.support_mem_ae] with p hp_diff hp_supp
    exact TauCeti.gradient_toReal_eq_of_mem_subdifferential
      ((TauCeti.mem_subdifferential_coe_iff (innerₗ _) G).mpr fun z ↦ by
        rw [innerₗ_apply_apply]; exact (hG_eq ⟨p, hp_supp⟩) ▸ le_ciSup (hbdd z) ⟨p, hp_supp⟩)
      (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) hp_diff
  have hG_epi : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | (G p.1 : EReal) ≤ p.2} :=
    fun p hp q hq _ _ ha hb hab ↦ EReal.coe_le_coe_iff.mpr
      ((hG_conv.2 (mem_univ p.1) (mem_univ q.1) ha hb hab).trans (add_le_add
        (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hp) ha)
        (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hq) hb)))
  have hKant_raw := TauCeti.isKantorovichOptimalTransportMap_gradient hμ2 hν2
    (u := fun z ↦ (G z : EReal)) hG_epi (fun _ ↦ EReal.coe_ne_bot _)
    (hdiff_μ.mono fun _ hx ↦ ⟨EReal.coe_ne_top _, hx⟩) hLaw
  have hcost : (halfQuadraticCost : EuclideanSpace ℝ (Fin d) × _ → ℝ≥0∞) =
      fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) := funext halfQuadraticCost_apply
  have hKant := isKantorovichOptimalTransportMap_quadraticCost_iff.mpr (hcost.symm ▸ hKant_raw)
  exact ⟨G, hG_conv, hG_lip, hLaw, hKant, hKant.isMongeMinimizer⟩

private lemma norm_euclidean_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

/-- Unbounded-target counterexample: on `EuclideanSpace ℝ (Fin 1)`, uniform `[0, 1]` and standard
Gaussian `ν` have finite second moments and `μ ≪ volume`, yet no globally real-valued convex `G`
satisfies `HasLaw (gradient G) ν μ`. -/
theorem not_exists_convexOn_univ_gradient_hasLaw_gaussian :
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.withDensity ((closedCube 1 0 1).indicator fun _ ↦ 1)
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (ProbabilityTheory.gaussianReal 0 1).map (fun t : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ t)
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ MemLp id 2 μ ∧ MemLp id 2 ν ∧ μ ≪ volume ∧
      ¬ ∃ G : EuclideanSpace ℝ (Fin 1) → ℝ, ConvexOn ℝ Set.univ G ∧ HasLaw (gradient G) ν μ := by
  intro μ ν
  have hK_meas := (isCompact_closedCube 1 0 1).isClosed.measurableSet
  have hμ_eq : μ = volume.restrict (closedCube 1 0 1) := withDensity_indicator_one hK_meas
  let ι : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ t
  have hι_cont : Continuous ι :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)
  have hball : closedCube 1 0 1 =
      Metric.closedBall (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (1 / 2) := by
    ext x; rw [mem_closedCube_iff, Metric.mem_closedBall, dist_eq_norm, norm_euclidean_fin_one]
    simp only [Fin.forall_fin_one, PiLp.sub_apply, mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  have hprob_μ : IsProbabilityMeasure μ := ⟨by
    rw [hμ_eq, Measure.restrict_apply_univ, hball,
      InnerProductSpace.volume_closedBall_of_dim_odd (k := 0) (by simp)]
    norm_num [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul]⟩
  have hK_norm : ∀ x ∈ closedCube 1 0 1, ‖x‖ ≤ 1 := fun x hx ↦ by
    rw [norm_euclidean_fin_one, abs_le]
    exact ⟨by linarith [((mem_closedCube_iff.mp hx) 0).1], ((mem_closedCube_iff.mp hx) 0).2⟩
  have hν2 : MemLp id 2 ν := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id hι_cont.measurable.aemeasurable]
    refine (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2).mono
      hι_cont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    change ‖ι t‖ ≤ ‖id t‖; rw [norm_euclidean_fin_one, id_eq, Real.norm_eq_abs]
  have hμ_ac : μ ≪ volume := withDensity_absolutelyContinuous volume _
  refine ⟨hprob_μ, isProb_map hι_cont.measurable.aemeasurable,
    MemLp.of_bound aestronglyMeasurable_id 1 (hμ_eq ▸ (ae_restrict_mem hK_meas).mono hK_norm),
    hν2, hμ_ac, fun ⟨G, hG_conv, hLaw⟩ ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2)
    |>.exists_bound_of_continuousOn ((hG_conv.continuousOn isOpen_univ).mono (subset_univ _))
  let M := max M₀ 0
  have hG_bdd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2, |G z| ≤ M := fun z hz ↦
    by simpa only [Real.norm_eq_abs] using (hM₀ z hz).trans (le_max_left M₀ 0)
  have hgrad_bdd : ∀ x ∈ closedCube 1 0 1, DifferentiableAt ℝ G x → ‖gradient G x‖ ≤ 2 * M := by
    intro x hx hd; rcases eq_or_ne (gradient G x) 0 with hg0 | hg0
    · rw [hg0, norm_zero]; exact mul_nonneg (by norm_num) (le_max_right M₀ 0)
    · have hg_pos : 0 < ‖gradient G x‖ := norm_pos_iff.mpr hg0
      let u := ‖gradient G x‖⁻¹ • gradient G x
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hg_pos.ne']
      have hsec := hG_conv.inner_gradient_sub_le hd (x + u); rw [add_sub_cancel_left] at hsec
      have hinner : ⟪gradient G x, u⟫_ℝ = ‖gradient G x‖ := by
        dsimp [u]; rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hg_pos.ne']
      have hxu := (abs_le.mp (hG_bdd (x + u) (by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_add_le x u).trans (by linarith [hK_norm x hx, hu_norm])))).2
      have hx_b := (abs_le.mp (hG_bdd x (by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith [hK_norm x hx]))).1
      linarith
  let C := 2 * M + 1; have hC_pos : 0 < C := by have : 0 ≤ M := le_max_right M₀ 0; positivity
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {y | C < ‖y‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hν_U_zero : ν U = 0 := by
    rw [← hLaw.map_eq, Measure.map_apply_of_aemeasurable hLaw.aemeasurable hU_open.measurableSet]
    exact measure_mono_null (t := {x | ¬ (x ∈ closedCube 1 0 1 ∧ DifferentiableAt ℝ G x)})
      (fun x hxU ⟨hxK, hxd⟩ ↦ by
        have hgt : 2 * M + 1 < ‖gradient G x‖ := hxU; linarith [hgrad_bdd x hxK hxd])
      (ae_iff.mp ((hμ_eq ▸ ae_restrict_mem hK_meas).and (hμ_ac.ae_le
        ((hG_conv.ae_differentiableAt_of_mem (μ := volume)).mono fun x hx ↦ hx (mem_univ x)))))
  rw [show ν = (ProbabilityTheory.gaussianReal 0 1).map ι from rfl,
    Measure.map_apply hι_cont.measurable hU_open.measurableSet] at hν_U_zero
  exact isOpen_Ioi.measure_ne_zero volume ⟨C + 1, lt_add_one C⟩
    (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero (measure_mono_null
      (fun t ht ↦ by
        change C < ‖ι t‖; rw [norm_euclidean_fin_one]
        exact (abs_of_pos (hC_pos.trans ht)).symm ▸ ht) hν_U_zero))

/-! ### 3. Distributional Universality of CP-Flows (`thm:cpflow_universal`) -/

/-- Bounded-target ICNN universality: when `μ ≪ volume` has finite second moment and `ν` is
supported in a closed ball of radius `R`, gradients of ICNN potentials with softplus-type
activation `s` converge in distribution (and almost surely) to the bounded-target Brenier map. -/
theorem exists_seq_icnnPotential_tendstoInDistribution_of_bounded {d : ℕ}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} {X : Ω → EuclideanSpace ℝ (Fin d)}
    {Y : Ω' → EuclideanSpace ℝ (Fin d)} (hX : HasLaw X μ P) (hY : HasLaw Y ν P')
    (hμ2 : MemLp id 2 μ) (hμ_ac : μ ≪ volume) {R : ℝ} (hR : 0 ≤ R)
    (hν : ν (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    {s : ℝ → ℝ} (hs : IsSoftplusType s) :
    ∃ (G : EuclideanSpace ℝ (Fin d) → ℝ) (F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ),
      ConvexOn ℝ Set.univ G ∧ HasLaw (gradient G) ν μ ∧ (∀ n, IsIcnnPotential s (F n)) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ gradient (F n) x) atTop (𝓝 (gradient G x))) ∧
      TendstoInDistribution (fun n ω ↦ gradient (F n) (X ω)) atTop Y (fun _ ↦ P) P' := by
  let _ : IsProbabilityMeasure μ := hX.map_eq ▸ isProb_map hX.aemeasurable
  let _ : IsProbabilityMeasure ν := hY.map_eq ▸ isProb_map hY.aemeasurable
  obtain ⟨G, hG_conv, _, hG_law, _, _⟩ :=
    exists_convexOn_univ_brenier_of_bounded_target hμ2 hμ_ac hR hν
  obtain ⟨F, hF_icnn, hF_conv, hFG⟩ := exists_seq_icnnPotential_tendsto hs hG_conv
  have hae_μ : ∀ᵐ x ∂μ, Tendsto (fun n ↦ gradient (F n) x) atTop (𝓝 (gradient G x)) :=
    hμ_ac.ae_le ((ae_tendsto_gradient_of_convexOn_tendsto hF_conv hG_conv hFG).mono fun _ hx ↦
      hx.2.2)
  have hmeas_Fn : ∀ n, AEMeasurable (fun ω ↦ gradient (F n) (X ω)) P :=
    fun n ↦ (TauCeti.measurable_gradient (F n)).comp_aemeasurable hX.aemeasurable
  have hdist_self := MeasureTheory.tendstoInDistribution_of_ae_tendsto hmeas_Fn
    ((TauCeti.measurable_gradient G).comp_aemeasurable hX.aemeasurable)
    (ae_of_ae_map hX.aemeasurable (hX.map_eq.symm ▸ hae_μ))
  refine ⟨G, F, hG_conv, hG_law, hF_icnn, hae_μ, ⟨hmeas_Fn, hY.aemeasurable, ?_⟩⟩
  convert hdist_self.tendsto using 2; congr 1
  exact ProbabilityMeasure.toMeasure_injective ((hG_law.comp hX).map_eq.trans hY.map_eq.symm).symm

private lemma volume_closedBall_ne_zero (d : ℕ) {r : ℝ} (hr : 0 < r) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) ≠ 0 := fun h0 ↦
  Metric.isOpen_ball.measure_ne_zero volume ⟨0, Metric.mem_ball_self hr⟩
    (measure_mono_null Metric.ball_subset_closedBall h0)

private lemma volume_closedBall_ne_top (d : ℕ) (r : ℝ) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) ≠ ⊤ :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).measure_lt_top.ne

/-- Normalized Lebesgue probability measure on `Metric.closedBall 0 r ⊆ ℝ^d`. -/
noncomputable def ballUniformMeasure (d : ℕ) (r : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r))⁻¹ •
    volume.restrict (Metric.closedBall 0 r)

theorem ballUniformMeasure_def (d : ℕ) (r : ℝ) :
    ballUniformMeasure d r = (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r))⁻¹ •
      volume.restrict (Metric.closedBall 0 r) := by rfl

@[simp, grind =] theorem ballUniformMeasure_apply (d : ℕ) (r : ℝ)
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    ballUniformMeasure d r s = (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r))⁻¹ *
      volume (s ∩ Metric.closedBall 0 r) := by
  rw [ballUniformMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' Metric.isClosed_closedBall.measurableSet]

theorem isProbabilityMeasure_ballUniformMeasure {d : ℕ} {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (ballUniformMeasure d r) := ⟨by
  rw [ballUniformMeasure_apply, Set.univ_inter]
  exact ENNReal.inv_mul_cancel (volume_closedBall_ne_zero d hr) (volume_closedBall_ne_top d r)⟩

theorem ballUniformMeasure_compl_closedBall (d : ℕ) (r : ℝ) :
    ballUniformMeasure d r (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ = 0 := by
  rw [ballUniformMeasure_apply, compl_inter_self, measure_empty, mul_zero]

theorem ballUniformMeasure_absolutelyContinuous (d : ℕ) (r : ℝ) :
    ballUniformMeasure d r ≪ volume := fun _ hs ↦ by
  rw [ballUniformMeasure_apply, measure_mono_null Set.inter_subset_left hs, mul_zero]

/-- Truncated-and-redistributed law `μ_r = μ|_{B_r} + μ(B_rᶜ) Unif(B_r)`. -/
noncomputable def truncateRedistributeLaw {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  μ.restrict (Metric.closedBall 0 r) + μ (Metric.closedBall 0 r)ᶜ • ballUniformMeasure d r

theorem truncateRedistributeLaw_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    truncateRedistributeLaw μ r = μ.restrict (Metric.closedBall 0 r) +
      μ (Metric.closedBall 0 r)ᶜ • ballUniformMeasure d r := by rfl

@[simp, grind =] theorem truncateRedistributeLaw_apply {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    truncateRedistributeLaw μ r s =
      μ (s ∩ Metric.closedBall 0 r) + μ (Metric.closedBall 0 r)ᶜ * ballUniformMeasure d r s := by
  rw [truncateRedistributeLaw_def, add_apply, smul_apply, smul_eq_mul,
    Measure.restrict_apply' Metric.isClosed_closedBall.measurableSet]

theorem isProbabilityMeasure_truncateRedistributeLaw {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (truncateRedistributeLaw μ r) := ⟨by
  rw [truncateRedistributeLaw_apply, Set.univ_inter,
    (isProbabilityMeasure_ballUniformMeasure (d := d) hr).measure_univ, mul_one,
    measure_add_measure_compl Metric.isClosed_closedBall.measurableSet, measure_univ]⟩

theorem truncateRedistributeLaw_compl_closedBall {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    truncateRedistributeLaw μ r (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ = 0 := by
  rw [truncateRedistributeLaw_apply, compl_inter_self, measure_empty,
    ballUniformMeasure_compl_closedBall, mul_zero, add_zero]

theorem truncateRedistributeLaw_absolutelyContinuous {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ ≪ volume) (r : ℝ) :
    truncateRedistributeLaw μ r ≪ volume := fun _ hs ↦ by
  rw [truncateRedistributeLaw_apply, hμ (measure_mono_null Set.inter_subset_left hs),
    ballUniformMeasure_absolutelyContinuous d r hs, mul_zero, add_zero]

/-- Exact Lebesgue density of `truncateRedistributeLaw` when the base measure `μ` has density
`pX` with respect to `volume`. -/
theorem truncateRedistributeLaw_eq_withDensity {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp_nonneg : ∀ x, 0 ≤ p x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) {r : ℝ} (hr : 0 < r) :
    truncateRedistributeLaw μ r = volume.withDensity (fun x ↦ ENNReal.ofReal
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r).indicator (fun z ↦ p z +
        μ.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ /
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)) x)) := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hvol_pos : 0 < volume.real B :=
    ENNReal.toReal_pos (volume_closedBall_ne_zero d hr) (volume_closedBall_ne_top d r)
  have hc_eq : ENNReal.ofReal (μ.real Bᶜ / volume.real B) = μ Bᶜ * (volume B)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos hvol_pos, Measure.real_def, Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top μ Bᶜ),
      ENNReal.ofReal_toReal (volume_closedBall_ne_top d r), div_eq_mul_inv]
  have hterm1 : μ.restrict B = volume.withDensity (B.indicator fun z ↦ ENNReal.ofReal (p z)) := by
    conv_lhs => rw [hμ]; rw [restrict_withDensity hB_meas, ← withDensity_indicator hB_meas]
  have hterm2 : μ Bᶜ • ballUniformMeasure d r =
      volume.withDensity (B.indicator fun _ ↦ ENNReal.ofReal (μ.real Bᶜ / volume.real B)) := by
    ext s hs; rw [smul_apply, smul_eq_mul, ballUniformMeasure_apply, ← mul_assoc, ← hc_eq,
      withDensity_apply _ hs, setLIntegral_indicator hB_meas, lintegral_const,
      Measure.restrict_apply_univ, Set.inter_comm]
  rw [truncateRedistributeLaw_def, show Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r = B
    from rfl, hterm1, hterm2, ← withDensity_add_right _ (measurable_const.indicator hB_meas)]
  congr 1; ext x; by_cases hxB : x ∈ B
  · simp only [Pi.add_apply, Set.indicator_of_mem hxB]
    exact (ENNReal.ofReal_add (hp_nonneg x) (div_nonneg ENNReal.toReal_nonneg hvol_pos.le)).symm
  · simp [Set.indicator_of_notMem hxB]

/-- Augmented probability measure `P.prod (∏_{k ∈ ℕ} ballUniformMeasure d (k + 1))`. -/
noncomputable def augmentedUniformSpaceMeasure (d : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) : Measure (Ω × (ℕ → EuclideanSpace ℝ (Fin d))) :=
  P.prod (Measure.infinitePi fun k : ℕ ↦ ballUniformMeasure d ((k : ℝ) + 1))

theorem augmentedUniformSpaceMeasure_def (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    augmentedUniformSpaceMeasure d P =
      P.prod (Measure.infinitePi fun k : ℕ ↦ ballUniformMeasure d ((k : ℝ) + 1)) := by rfl

instance instIsProbabilityMeasureAugmentedUniformSpaceMeasure (d : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (augmentedUniformSpaceMeasure d P) := by
  let _ : ∀ k : ℕ, IsProbabilityMeasure (ballUniformMeasure d ((k : ℝ) + 1)) :=
    fun _ ↦ isProbabilityMeasure_ballUniformMeasure (by positivity)
  rw [augmentedUniformSpaceMeasure_def]; infer_instance

/-- Random variable `X` lifted to the first coordinate of `Ω × (ℕ → ℝ^d)`. -/
def liftedRV {d : ℕ} {Ω : Type*} (X : Ω → EuclideanSpace ℝ (Fin d))
    (ωu : Ω × (ℕ → EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) := X ωu.1

@[simp, grind =] theorem liftedRV_apply {d : ℕ} {Ω : Type*} (X : Ω → EuclideanSpace ℝ (Fin d))
    (ωu : Ω × (ℕ → EuclideanSpace ℝ (Fin d))) : liftedRV X ωu = X ωu.1 := by rfl

/-- `k`-th independent uniform ball noise `U_k(ω, u) = u k` on `B_{k+1}`. -/
def ballNoiseRV {d : ℕ} {Ω : Type*} (k : ℕ)
    (ωu : Ω × (ℕ → EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) := ωu.2 k

@[simp, grind =] theorem ballNoiseRV_apply {d : ℕ} {Ω : Type*} (k : ℕ)
    (ωu : Ω × (ℕ → EuclideanSpace ℝ (Fin d))) : ballNoiseRV k ωu = ωu.2 k := by rfl

/-- Truncated-and-redistributed variable `X_k = X 1_{X ∈ B_{k+1}} + U_k 1_{X ∉ B_{k+1}}`. -/
noncomputable def truncateRedistributeRV {d : ℕ} {Ω : Type*} (X : Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ωu : Ω × (ℕ → EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if X ωu.1 ∈ Metric.closedBall 0 ((k : ℝ) + 1) then X ωu.1 else ωu.2 k

/-- Indicator-sum decomposition `X_k = X 1_{X ∈ B_{k+1}} + U_k 1_{X ∉ B_{k+1}}`. -/
theorem truncateRedistributeRV_eq_indicator_add {d : ℕ} {Ω : Type*}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ωu : Ω × (ℕ → EuclideanSpace ℝ (Fin d))) :
    truncateRedistributeRV X k ωu =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((k : ℝ) + 1)).indicator
        (fun _ ↦ liftedRV X ωu) (liftedRV X ωu) +
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((k : ℝ) + 1))ᶜ.indicator
        (fun _ ↦ ballNoiseRV k ωu) (liftedRV X ωu) := by
  classical
  dsimp [truncateRedistributeRV]; split_ifs with h <;> simp [h]

/-- `liftedRV X` has law `μ` and `ballNoiseRV k` is independent with law
`ballUniformMeasure d (k + 1)` under `augmentedUniformSpaceMeasure d P`. -/
theorem hasLaw_and_indepFun_ballNoiseRV {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : HasLaw X μ P) (k : ℕ) :
    HasLaw (liftedRV X) μ (augmentedUniformSpaceMeasure d P) ∧
      HasLaw (ballNoiseRV (Ω := Ω) k) (ballUniformMeasure d ((k : ℝ) + 1))
        (augmentedUniformSpaceMeasure d P) ∧
      ProbabilityTheory.IndepFun (liftedRV X) (ballNoiseRV k)
        (augmentedUniformSpaceMeasure d P) := by
  let _ : ∀ m : ℕ, IsProbabilityMeasure (ballUniformMeasure d ((m : ℝ) + 1)) :=
    fun _ ↦ isProbabilityMeasure_ballUniformMeasure (by positivity)
  rw [augmentedUniformSpaceMeasure_def]
  exact ⟨hX.comp ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩,
    HasLaw.comp ⟨(measurable_pi_apply k).aemeasurable,
      Measure.infinitePi_map_eval (fun m : ℕ ↦ ballUniformMeasure d ((m : ℝ) + 1)) k⟩
      ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩,
    ProbabilityTheory.indepFun_prod₀ hX.aemeasurable (measurable_pi_apply k).aemeasurable⟩

/-- `truncateRedistributeRV X k` has exact law `truncateRedistributeLaw μ (k + 1)`. -/
theorem hasLaw_truncateRedistributeRV {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : HasLaw X μ P) (k : ℕ) :
    HasLaw (truncateRedistributeRV X k) (truncateRedistributeLaw μ ((k : ℝ) + 1))
      (augmentedUniformSpaceMeasure d P) := by
  classical
  let _ : ∀ m : ℕ, IsProbabilityMeasure (ballUniformMeasure d ((m : ℝ) + 1)) :=
    fun _ ↦ isProbabilityMeasure_ballUniformMeasure (by positivity)
  let Q := Measure.infinitePi fun m : ℕ ↦ ballUniformMeasure d ((m : ℝ) + 1)
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((k : ℝ) + 1)
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  let X' := hX.aemeasurable.mk X
  have hX'_meas : Measurable X' := hX.aemeasurable.measurable_mk
  have hXX' : X =ᵐ[P] X' := hX.aemeasurable.ae_eq_mk
  let Z' : Ω × (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    Set.piecewise ((X' ∘ Prod.fst) ⁻¹' B) (X' ∘ Prod.fst) (fun ωu ↦ ωu.2 k)
  have hZ'_meas : Measurable Z' := Measurable.piecewise
    (hB_meas.preimage (hX'_meas.comp measurable_fst)) (hX'_meas.comp measurable_fst)
    ((measurable_pi_apply k).comp measurable_snd)
  have hae_Z : truncateRedistributeRV X k =ᵐ[P.prod Q] Z' := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable
      (Measure.fst_prod (μ := P) (ν := Q) ▸ hXX')] with ωu hωu
    dsimp [truncateRedistributeRV, Z', Set.piecewise, B]; rw [hωu]; rfl
  rw [augmentedUniformSpaceMeasure_def]; refine ⟨hZ'_meas.aemeasurable.congr hae_Z.symm, ?_⟩
  rw [Measure.map_congr hae_Z]; ext A hA
  rw [Measure.map_apply hZ'_meas hA, truncateRedistributeLaw_apply]
  let S₁ : Set (Ω × (ℕ → EuclideanSpace ℝ (Fin d))) := (X' ⁻¹' (A ∩ B)) ×ˢ Set.univ
  let S₂ : Set (Ω × (ℕ → EuclideanSpace ℝ (Fin d))) :=
    (X' ⁻¹' Bᶜ) ×ˢ ((fun u : ℕ → EuclideanSpace ℝ (Fin d) ↦ u k) ⁻¹' A)
  have hpre : Z' ⁻¹' A = S₁ ∪ S₂ := by
    ext ⟨ω, u⟩; by_cases hBω : X' ω ∈ B <;> simp [Z', Set.piecewise, S₁, S₂, hBω]
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1.2
  rw [hpre, measure_union hdisj
    ((hB_meas.compl.preimage hX'_meas).prod (hA.preimage (measurable_pi_apply k))),
    Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
    ← Measure.map_apply hX'_meas (hA.inter hB_meas),
    ← Measure.map_apply hX'_meas hB_meas.compl, (Measure.map_congr hXX').symm.trans hX.map_eq,
    ← Measure.map_apply (measurable_pi_apply k) hA,
    Measure.infinitePi_map_eval (fun m : ℕ ↦ ballUniformMeasure d ((m : ℝ) + 1)) k]

/-- Pointwise and almost-sure convergence `truncateRedistributeRV X k → liftedRV X` as `k → ∞`. -/
theorem ae_tendsto_truncateRedistributeRV {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) :
    (∀ ωu, Tendsto (fun k ↦ truncateRedistributeRV X k ωu) atTop (𝓝 (liftedRV X ωu))) ∧
      ∀ᵐ ωu ∂(augmentedUniformSpaceMeasure d P),
        Tendsto (fun k ↦ truncateRedistributeRV X k ωu) atTop (𝓝 (liftedRV X ωu)) := by
  have hpt : ∀ ωu,
      Tendsto (fun k ↦ truncateRedistributeRV X k ωu) atTop (𝓝 (liftedRV X ωu)) := fun ωu ↦ by
    obtain ⟨K, hK⟩ := exists_nat_gt ‖X ωu.1‖
    refine tendsto_const_nhds.congr' (eventually_ge_atTop K |>.mono fun k hk ↦ ?_)
    have hmem : X ωu.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((k : ℝ) + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [(Nat.cast_le (α := ℝ)).mpr hk]
    classical
    dsimp [truncateRedistributeRV, liftedRV]
    exact (ite_eq_left_iff.mpr fun hnot ↦ (hnot hmem).elim).symm
  exact ⟨hpt, Filter.Eventually.of_forall hpt⟩

/-- Weak convergence `ν_{k+1} → ν` in `ProbabilityMeasure (EuclideanSpace ℝ (Fin d))`. -/
theorem tendsto_truncateRedistributeLaw {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    Tendsto (fun k : ℕ ↦ @Measure.toProbabilityMeasure _ _
      (truncateRedistributeLaw ν ((k : ℝ) + 1))
      (isProbabilityMeasure_truncateRedistributeLaw ν (by positivity)))
      atTop (𝓝 ν.toProbabilityMeasure) := by
  have hId : HasLaw (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ν ν :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hLaw_k := fun k ↦ hasLaw_truncateRedistributeRV hId k
  have hLaw_lim := (hasLaw_and_indepFun_ballNoiseRV hId 0).1
  have hdist := MeasureTheory.tendstoInDistribution_of_ae_tendsto
    (fun k ↦ (hLaw_k k).aemeasurable) hLaw_lim.aemeasurable
    (ae_tendsto_truncateRedistributeRV ν id).2
  rw [show ν.toProbabilityMeasure =
      ⟨(augmentedUniformSpaceMeasure d ν).map (liftedRV id), isProb_map hLaw_lim.aemeasurable⟩
    from ProbabilityMeasure.toMeasure_injective (by simp [hLaw_lim.map_eq])]
  exact hdist.tendsto.congr fun k ↦
    ProbabilityMeasure.toMeasure_injective (by simp [(hLaw_k k).map_eq])

/-- If `W_k → Z` in distribution and `‖V_k ω - W_k ω‖ → 0` almost surely, then `V_k → Z` in
distribution. -/
theorem tendstoInDistribution_of_ae_norm_sub_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {V W : ℕ → Ω → E} {Z : Ω' → E} (hW : TendstoInDistribution W atTop Z (fun _ ↦ P) P')
    (hV : ∀ k, AEMeasurable (V k) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖V k ω - W k ω‖) atTop (𝓝 0)) :
    TendstoInDistribution V atTop Z (fun _ ↦ P) P' :=
  MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub V Z hW
    (MeasureTheory.tendstoInMeasure_of_tendsto_ae
      (fun k ↦ ((hV k).sub (hW.forall_aemeasurable k)).aestronglyMeasurable)
      (hae.mono fun _ hω ↦ tendsto_zero_iff_norm_tendsto_zero.mpr hω)) hV

/-- Tail event inclusion:
`{ωu | ε < ‖g(X_k ωu) - g(X ωu)‖} ⊆ {ωu | k + 1 < ‖X ωu‖}` for all `ε ≥ 0`. -/
theorem norm_map_truncateRedistributeRV_sub_gt_subset {d : ℕ} {Ω : Type*}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    {ωu : Ω × (ℕ → EuclideanSpace ℝ (Fin d)) |
      ε < ‖g (truncateRedistributeRV X k ωu) - g (liftedRV X ωu)‖} ⊆
      {ωu | (k : ℝ) + 1 < ‖liftedRV X ωu‖} := by
  intro ωu hgt; change (k : ℝ) + 1 < ‖liftedRV X ωu‖; by_contra hle; push Not at hle
  have hmem : X ωu.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((k : ℝ) + 1) := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have heq : truncateRedistributeRV X k ωu = liftedRV X ωu := by
    classical
    dsimp [truncateRedistributeRV, liftedRV]
    exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hmem).elim
  have hgt' : ε < ‖g (truncateRedistributeRV X k ωu) - g (liftedRV X ωu)‖ := hgt
  rw [heq, sub_self, norm_zero] at hgt'; linarith

/-- **Zero `limsup` probability and almost-sure vanishing of `‖g_k(X_k) - g_k(X)‖`**. -/
theorem measure_limsup_norm_map_truncateRedistributeRV_eq_zero {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 ≤ ε) :
    augmentedUniformSpaceMeasure d P (Filter.limsup (fun k ↦ {ωu |
        ε < ‖g k (truncateRedistributeRV X k ωu) - g k (liftedRV X ωu)‖}) atTop) = 0 ∧
      ∀ᵐ ωu ∂(augmentedUniformSpaceMeasure d P),
        Tendsto (fun k ↦ ‖g k (truncateRedistributeRV X k ωu) - g k (liftedRV X ωu)‖)
          atTop (𝓝 0) := by
  have hlimsup_tail : Filter.limsup (fun k : ℕ ↦
      {ωu : Ω × (ℕ → EuclideanSpace ℝ (Fin d)) | (k : ℝ) + 1 < ‖liftedRV X ωu‖}) atTop = ∅ := by
    ext ωu; simp only [Set.mem_empty_iff_false, iff_false]
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently]
    obtain ⟨K, hK⟩ := exists_nat_gt ‖liftedRV X ωu‖
    filter_upwards [eventually_ge_atTop K] with k hk hlt
    have hlt' : (k : ℝ) + 1 < ‖liftedRV X ωu‖ := hlt; linarith [(Nat.cast_le (α := ℝ)).mpr hk]
  refine ⟨measure_mono_null (fun ωu hmem ↦ by
    rw [Filter.mem_limsup_iff_frequently_mem] at hmem ⊢
    exact hmem.mono fun k hk ↦ norm_map_truncateRedistributeRV_sub_gt_subset X (g k) k hε hk)
      (by rw [hlimsup_tail, measure_empty]), Filter.Eventually.of_forall fun ωu ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_gt ‖liftedRV X ωu‖
  refine tendsto_const_nhds.congr' (eventually_ge_atTop K |>.mono fun k hk ↦ ?_)
  have hle : ‖g k (truncateRedistributeRV X k ωu) - g k (liftedRV X ωu)‖ ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hlt : (k : ℝ) + 1 < ‖liftedRV X ωu‖ :=
      norm_map_truncateRedistributeRV_sub_gt_subset X (g k) k le_rfl hpos
    linarith [(Nat.cast_le (α := ℝ)).mpr hk]
  exact (le_antisymm hle (norm_nonneg _)).symm

/-- Distributional universality of convex potential flows: given `X ~ μ` and `Y ~ ν` on `ℝ^d`
with `μ ≪ volume` (and no moment assumptions), for any softplus-type activation `s` there exists a
sequence of ICNN potentials `F_n` with activation `s` such that `∇ F_n(X) → Y` in distribution. -/
theorem thm_cpflow_universal {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} {X : Ω → EuclideanSpace ℝ (Fin d)}
    {Y : Ω' → EuclideanSpace ℝ (Fin d)} (hX : HasLaw X μ P) (hY : HasLaw Y ν P')
    (hμ_ac : μ ≪ volume) {s : ℝ → ℝ} (hs : IsSoftplusType s) :
    ∃ F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ, (∀ n, IsIcnnPotential s (F n)) ∧
      TendstoInDistribution (fun n ω ↦ gradient (F n) (X ω)) atTop Y (fun _ ↦ P) P' := by
  let _ : IsProbabilityMeasure μ := hX.map_eq ▸ isProb_map hX.aemeasurable
  let _ : IsProbabilityMeasure ν := hY.map_eq ▸ isProb_map hY.aemeasurable
  let P_aug := augmentedUniformSpaceMeasure d P
  let X_k := fun k ↦ truncateRedistributeRV X k
  let ν_k : ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ truncateRedistributeLaw ν ((k : ℝ) + 1)
  have hstep : ∀ k : ℕ, ∃ Gk : EuclideanSpace ℝ (Fin d) → ℝ, IsIcnnPotential s Gk ∧
      levyProkhorovDist (P_aug.map (fun ωu ↦ gradient Gk (X_k k ωu))) (ν_k k) ≤
        1 / ((k : ℝ) + 1) := fun k ↦ by
    have hXk_law := hasLaw_truncateRedistributeRV hX k
    have hYk_law := hasLaw_truncateRedistributeRV hY k
    let _ := isProbabilityMeasure_truncateRedistributeLaw μ (by positivity : (0 : ℝ) < k + 1)
    obtain ⟨_, Fseq, _, _, hFseq_icnn, _, hFseq_dist⟩ :=
      exists_seq_icnnPotential_tendstoInDistribution_of_bounded hXk_law hYk_law
        (memLp_id_of_compl_closedBall_eq_zero (truncateRedistributeLaw_compl_closedBall μ _))
        (truncateRedistributeLaw_absolutelyContinuous hμ_ac _)
        (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) (truncateRedistributeLaw_compl_closedBall ν _) hs
    have hLP := (LevyProkhorov.continuous_ofMeasure_probabilityMeasure
      (Ω := EuclideanSpace ℝ (Fin d))).continuousAt.tendsto.comp hFseq_dist.tendsto
    rw [tendsto_iff_dist_tendsto_zero] at hLP
    obtain ⟨n, hn⟩ :=
      (hLP.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))).exists
    change dist _ _ < _ at hn; rw [LevyProkhorov.dist_probabilityMeasure_def] at hn
    simp only [ProbabilityMeasure.coe_mk, hYk_law.map_eq] at hn
    exact ⟨Fseq n, hFseq_icnn n, hn.le⟩
  choose F hF_icnn hF_lp using hstep
  have hνk_lp : Tendsto (fun k ↦ levyProkhorovDist (ν_k k) ν) atTop (𝓝 0) := by
    have hcont := (LevyProkhorov.continuous_ofMeasure_probabilityMeasure
      (Ω := EuclideanSpace ℝ (Fin d))).continuousAt.tendsto.comp
      (tendsto_truncateRedistributeLaw ν)
    rw [tendsto_iff_dist_tendsto_zero] at hcont
    exact hcont.congr fun k ↦ by rw [LevyProkhorov.dist_probabilityMeasure_def]; simp [ν_k]
  have hmeas_FXk : ∀ k, AEMeasurable (fun ωu ↦ gradient (F k) (X_k k ωu)) P_aug := fun k ↦
    (TauCeti.measurable_gradient (F k)).comp_aemeasurable
      (hasLaw_truncateRedistributeRV hX k).aemeasurable
  have hdiag_lp : Tendsto (fun k ↦
      levyProkhorovDist (P_aug.map (fun ωu ↦ gradient (F k) (X_k k ωu))) ν) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add hνk_lp)
    · have hd : 0 ≤ dist (LevyProkhorov.ofMeasure (@Measure.toProbabilityMeasure _ _ _
          (isProb_map (hmeas_FXk k)))) (LevyProkhorov.ofMeasure ν.toProbabilityMeasure) :=
        dist_nonneg
      rw [LevyProkhorov.dist_probabilityMeasure_def] at hd; simpa using hd
    · let _ := isProb_map (hmeas_FXk k)
      let _ := isProbabilityMeasure_truncateRedistributeLaw ν (by positivity : (0 : ℝ) < k + 1)
      exact (MeasureTheory.levyProkhorovDist_triangle
        (P_aug.map (fun ωu ↦ gradient (F k) (X_k k ωu))) (ν_k k) ν).trans
        (add_le_add (by simpa [one_div] using hF_lp k) le_rfl)
  have hdiag_dist : TendstoInDistribution (fun k ωu ↦ gradient (F k) (X_k k ωu)) atTop Y
      (fun _ ↦ P_aug) P' := by
    refine ⟨hmeas_FXk, hY.aemeasurable, ?_⟩
    let pSeq : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun k ↦
      @Measure.toProbabilityMeasure _ _ (P_aug.map (fun ωu ↦ gradient (F k) (X_k k ωu)))
        (isProb_map (hmeas_FXk k))
    let pLim : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
      @Measure.toProbabilityMeasure _ _ (P'.map Y) (isProb_map hY.aemeasurable)
    have hLP : Tendsto (fun k ↦ LevyProkhorov.ofMeasure (pSeq k)) atTop
        (𝓝 (LevyProkhorov.ofMeasure pLim)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact hdiag_lp.congr fun k ↦ by
        rw [LevyProkhorov.dist_probabilityMeasure_def]; simp [pSeq, pLim, hY.map_eq]
    have hbase := (LevyProkhorov.continuous_toMeasure_probabilityMeasure
      (Ω := EuclideanSpace ℝ (Fin d))).continuousAt.tendsto.comp hLP
    rw [show (⟨P'.map Y, isProb_map hY.aemeasurable⟩ : ProbabilityMeasure _) = pLim from
      ProbabilityMeasure.toMeasure_injective (by simp [pLim])]
    exact hbase.congr fun k ↦ ProbabilityMeasure.toMeasure_injective (by simp [pSeq])
  have hlift_dist : TendstoInDistribution (fun k ωu ↦ gradient (F k) (liftedRV X ωu)) atTop Y
      (fun _ ↦ P_aug) P' :=
    tendstoInDistribution_of_ae_norm_sub_tendsto_zero hdiag_dist
      (fun k ↦ (TauCeti.measurable_gradient (F k)).comp_aemeasurable
        (hasLaw_and_indepFun_ballNoiseRV hX 0).1.aemeasurable)
      (((measure_limsup_norm_map_truncateRedistributeRV_eq_zero P X (fun k ↦ gradient (F k))
        le_rfl).2).mono fun _ hωu ↦ hωu.congr fun _ ↦ norm_sub_rev _ _)
  have hmeas_FX : ∀ k, AEMeasurable (fun ω ↦ gradient (F k) (X ω)) P :=
    fun k ↦ (TauCeti.measurable_gradient (F k)).comp_aemeasurable hX.aemeasurable
  refine ⟨F, hF_icnn, ⟨hmeas_FX, hY.aemeasurable, hlift_dist.tendsto.congr fun k ↦ ?_⟩⟩
  apply ProbabilityMeasure.toMeasure_injective
  let _ : ∀ m : ℕ, IsProbabilityMeasure (ballUniformMeasure d ((m : ℝ) + 1)) :=
    fun _ ↦ isProbabilityMeasure_ballUniformMeasure (by positivity)
  have hfst_eq : P_aug.map Prod.fst = P := by
    rw [show P_aug = augmentedUniformSpaceMeasure d P from rfl, augmentedUniformSpaceMeasure_def]
    exact Measure.fst_prod
  simp only [ProbabilityMeasure.coe_mk]; exact (AEMeasurable.map_map_of_aemeasurable
    (hg := hfst_eq.symm ▸ hmeas_FX k) measurable_fst.aemeasurable).symm.trans (by rw [hfst_eq])

/-- Strongly convex CP-Flow universality: for any vanishing quadratic weights `α n → 0`, there
exist ICNN potentials `F_n` whose regularized flows `cpFlow (α n) (F n)` push `X` to `Y` in
distribution and are globally bijective whenever `0 < α n` and `s` is differentiable. -/
theorem thm_cpflow_universal_cpFlow {d : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω' → EuclideanSpace ℝ (Fin d)}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P') (hμ_ac : μ ≪ volume)
    {s : ℝ → ℝ} (hs : IsSoftplusType s) {α : ℕ → ℝ} (hα : Tendsto α atTop (𝓝 0)) :
    ∃ F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ, (∀ n, IsIcnnPotential s (F n)) ∧
      (∀ n, 0 < α n → Differentiable ℝ s → Function.Bijective (cpFlow (α n) (F n))) ∧
      TendstoInDistribution (fun n ω ↦ cpFlow (α n) (F n) (X ω)) atTop Y (fun _ ↦ P) P' := by
  obtain ⟨F, hF_icnn, hF_dist⟩ := thm_cpflow_universal hX hY hμ_ac hs
  obtain ⟨_, hs_conv, _, _⟩ := (isSoftplusType_iff s).mp hs
  have hF_conv : ∀ n, ConvexOn ℝ Set.univ (F n) :=
    fun n ↦ (hF_icnn n).convexOn hs_conv hs.monotone
  have hdiff_P : ∀ᵐ ω ∂P, ∀ n, DifferentiableAt ℝ (F n) (X ω) :=
    ae_of_ae_map hX.aemeasurable (hX.map_eq.symm ▸ hμ_ac.ae_le (ae_all_iff.mpr fun n ↦
      ((hF_conv n).ae_differentiableAt_of_mem (μ := volume)).mono fun x hx ↦ hx (mem_univ x)))
  have hae_err : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ‖cpFlow (α n) (F n) (X ω) - gradient (F n) (X ω)‖) atTop (𝓝 0) := by
    filter_upwards [hdiff_P] with ω hω
    have h0 : Tendsto (fun n ↦ |α n| * ‖X ω‖) atTop (𝓝 (|0| * ‖X ω‖)) :=
      (continuous_abs.continuousAt.tendsto.comp hα).mul tendsto_const_nhds
    refine (by simpa using h0 : Tendsto (fun n ↦ |α n| * ‖X ω‖) atTop (𝓝 0)).congr fun n ↦ ?_
    rw [cpFlow_eq_smul_add_gradient (α n) (hω n), add_sub_cancel_right, norm_smul,
      Real.norm_eq_abs]
  have hmeas_cp : ∀ n, AEMeasurable (fun ω ↦ cpFlow (α n) (F n) (X ω)) P := fun n ↦ by
    rw [cpFlow_def]; exact (TauCeti.measurable_gradient
      (cpPotential (α n) (F n))).comp_aemeasurable hX.aemeasurable
  exact ⟨F, hF_icnn,
    fun n hαn hs_diff ↦ bijective_cpFlow hαn (hF_conv n) ((hF_icnn n).differentiable hs_diff),
    tendstoInDistribution_of_ae_norm_sub_tendsto_zero hF_dist hmeas_cp hae_err⟩

end Papers.arxiv_2012_05942
