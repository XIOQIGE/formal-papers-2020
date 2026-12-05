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

public import Papers.arxiv_2012_08850.RiskConstrainedConsistency

import Papers.arxiv_2012_08850.UnitIntervalWitness

/-!
# Slater Sharpness Counterexample and Continuous Two-Dimensional Witness

This module formalizes the Slater strict-feasibility sharpness counterexample and the continuous
two-dimensional witness illustrating the asymptotic consistency theorems in Section III of
Cherukuri and Hota, *Consistency of Distributionally Robust Risk- and Chance-Constrained
Optimization under Wasserstein Ambiguity Sets* (`arXiv:2012.08850v1`), proved in Lean with standard
axioms.

1. **Sharpness Counterexample Without Slater's Condition**: concrete compiling counterexample
   (`Papers.arxiv_2012_08850.drrcp_inconsistency_counterexample_nonempty_interior`) satisfying
   closedness, convexity, compactness, `Papers.arxiv_2012_08850.IsRegularDRRCP`,
   `Papers.arxiv_2012_08850.IsFiniteSampleGuarantee`, and nonempty interior of
   `Papers.arxiv_2012_08850.rcpFeasibleSet`, where optimal-value and optimizer consistency both
   fail.
2. **Continuous Two-Dimensional Witness**: non-degenerate instantiation
   (`Papers.arxiv_2012_08850.drrcp_uniformUnitInterval_witness`) on `EuclideanSpace ℝ (Fin 2)` and
   the atomless uniform distribution `Papers.arxiv_2012_08850.uniformUnitInterval` on
   `Set.Icc (0 : ℝ) 1`.

## Main declarations

* `Papers.arxiv_2012_08850.drrcp_inconsistency_counterexample_nonempty_interior`,
  `Papers.arxiv_2012_08850.drrcp_uniformUnitInterval_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2012.08850v1`), Section III:

*  and :
  `drrcp_inconsistency_counterexample_nonempty_interior`,
  `drrcp_uniformUnitInterval_witness`.

## Formalization Notes

* In `arXiv:2012.08850v1`,  assumes that the feasibility set of
   has nonempty interior in $\mathbb{R}^n$; however, nonempty interior of
  $\{x \in X \mid \mathrm{CVaR}_\alpha^{\mathbb{P}}(F(x, \xi)) \le 0\}$ does not imply Slater's
  strict feasibility condition
  $\exists x_0 \in X,\ \mathrm{CVaR}_\alpha^{\mathbb{P}}(F(x_0, \xi)) < 0$, and optimal-value and
  optimizer convergence fail without Slater's condition, as proved in
  `Papers.arxiv_2012_08850.drrcp_inconsistency_counterexample_nonempty_interior`.
-/

@[expose] public section

namespace Papers.arxiv_2012_08850

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Counterexample Without Slater's Condition and Continuous Witness -/

section CounterexampleAndWitness

private lemma prob_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ s) : μ s = 1 := by
  have hc : μ sᶜ = 0 := ae_iff.mp h
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
    _ = μ (s ∪ sᶜ) := by rw [Set.union_compl_self]
    _ ≤ μ s + μ sᶜ := measure_union_le s sᶜ
    _ = μ s := by rw [hc, add_zero]

private lemma integrable_max_add_const {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {g : Ξ → ℝ} (hg : Integrable g μ) (t : ℝ) :
    Integrable (fun ξ ↦ max (g ξ + t) 0) μ :=
  (hg.add (integrable_const t)).sup (integrable_const 0)

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_le]
  constructor <;> cases le_total a 0 <;> cases le_total b 0 <;>
    simp only [max_eq_left, max_eq_right, *] <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]

private lemma integrable_of_isRegularDRRCP {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] {n : ℕ} (P : TauCeti.WassersteinSpace 1 Ξ)
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    (hReg : IsRegularDRRCP X F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    Integrable (fun ξ ↦ F (x, ξ)) ((P : ProbabilityMeasure Ξ) : Measure Ξ) := by
  rw [isRegularDRRCP_iff] at hReg
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp (hReg.2.2.1 x hx)
  refine Integrable.of_bound
    (hReg.1.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable (max C 0)
    (Eventually.of_forall fun ω ↦ ?_)
  have hmem := hC ⟨ω, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans (le_max_left C 0)

private lemma tailCVaR_dirac_const {Ξ : Type*} [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    (ξ₀ : Ξ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (Y : Ξ → ℝ) :
    tailCVaR (⟨Measure.dirac ξ₀, inferInstance⟩ : ProbabilityMeasure Ξ) α Y =
      Y ξ₀ := by
  let P : ProbabilityMeasure Ξ := ⟨Measure.dirac ξ₀, inferInstance⟩
  have hY_int : Integrable Y (P : Measure Ξ) := integrable_dirac (by simp)
  change tailCVaR P α Y = Y ξ₀
  rw [tailCVaR_apply]
  refine le_antisymm ?_ ?_
  · have hbdd := bddBelow_range_tailCVaR_obj P hα hY_int
    refine (csInf_le hbdd ⟨-Y ξ₀, rfl⟩).trans_eq ?_
    dsimp only; have hP_m : (P : Measure Ξ) = Measure.dirac ξ₀ := rfl
    rw [hP_m, integral_dirac]; simp
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩; dsimp only
    have hP_m : (P : Measure Ξ) = Measure.dirac ξ₀ := rfl
    rw [hP_m, integral_dirac]
    have h1 : Y ξ₀ + t ≤ max (Y ξ₀ + t) 0 := le_max_left _ _
    have h2 : max (Y ξ₀ + t) 0 ≤ α⁻¹ * max (Y ξ₀ + t) 0 :=
      le_mul_of_one_le_left (le_max_right _ _) ((one_le_inv₀ hα.1).mpr hα.2.le)
    linarith

/-- **Counterexample showing failure of DRRCP consistency under nonempty interior without Slater's
condition**: on $n = 1$, $\Xi = [0, 1]$, $X = [-1, 2]$, $Y = [-1, 1] \subset X$, $c = 1$,
$\alpha = 1/2$, $\mathbb{P} = \delta_0$, $\varepsilon_N = 1 / (N + 1)$, $\beta_N = 2^{-N}$, and
$F(x, \xi) = \max(x_0 - 1, (1 - x_0)\xi)$, all regularity, finite-sample-guarantee, compactness,
and nonempty-interior assumptions hold, yet the RCP optimal value is $-1$ while every DRRCP
problem has optimal value $1$ and unique optimizer $1 \notin \mathrm{argmin}_{\mathrm{RCP}}$. -/
theorem drrcp_inconsistency_counterexample_nonempty_interior :
    let ξ₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    let P : TauCeti.WassersteinSpace 1 (Set.Icc (0 : ℝ) 1) :=
      TauCeti.WassersteinSpace.mk ⟨Measure.dirac ξ₀, inferInstance⟩
        (TauCeti.hasFiniteMoment_of_boundedSpace (Measure.dirac ξ₀))
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 2}
    let Y : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}
    let c : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let α : ℝ := 1 / 2
    let ε : ℕ+ → ℝ := fun N ↦ 1 / ((N : ℝ) + 1)
    let β : ℕ+ → ℝ := fun N ↦ (1 / 2 : ℝ) ^ (N : ℕ)
    let F : EuclideanSpace ℝ (Fin 1) × Set.Icc (0 : ℝ) 1 → ℝ :=
      fun p ↦ max (p.1 0 - 1) ((1 - p.1 0) * (p.2 : ℝ))
    IsClosed X ∧ Convex ℝ X ∧ IsCompact Y ∧ Y ⊂ X ∧
      IsRegularDRRCP X F ∧ IsFiniteSampleGuarantee P β ε ∧
      (interior (rcpFeasibleSet X P α F)).Nonempty ∧
      (rcpOptimizers X c P α F).Nonempty ∧
      rcpOptimizers X c P α F ⊆ Y ∧
      rcpOptimalValueReal X c P α F = -1 ∧
      (∀ (N : ℕ+) (ξ : Fin N → Set.Icc (0 : ℝ) 1),
        (drrcpOptimizers X c N ξ (ε N) α F).Nonempty ∧
          drrcpOptimizers X c N ξ (ε N) α F ⊆ Y) ∧
      (Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
        Measure (Set.Icc (0 : ℝ) 1)))
        {ω : ℕ → Set.Icc (0 : ℝ) 1 |
          (∀ N : ℕ+,
            drrcpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F = 1 ∧
            drrcpOptimizers X c N (samplePrefix N ω) (ε N) α F =
              {EuclideanSpace.single 0 1}) ∧
          ¬ Tendsto (fun N : ℕ+ ↦ drrcpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F)
            atTop (𝓝 (rcpOptimalValueReal X c P α F)) ∧
          EuclideanSpace.single 0 1 ∉ rcpOptimizers X c P α F} = 1 := by
  intro ξ₀ P X Y c α ε β F
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [α]
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hX_closed : IsClosed X := isClosed_Icc.preimage hcoord
  have hX_conv : Convex ℝ X := (convex_Icc (-1 : ℝ) 2).affine_preimage
    ({ toFun := fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ).toAffineMap
  let e1 : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun r ↦ EuclideanSpace.single 0 r
      invFun := fun x ↦ x 0
      left_inv := fun r ↦ by simp
      right_inv := fun x ↦ by ext i; fin_cases i; simp
      continuous_toFun := by
        have hlip : LipschitzWith 1 (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) :=
          LipschitzWith.of_dist_le_mul fun a b ↦ by
            rw [NNReal.coe_one, one_mul, dist_eq_norm,
              show EuclideanSpace.single (0 : Fin 1) a - EuclideanSpace.single 0 b =
                EuclideanSpace.single 0 (a - b) by ext i; fin_cases i; simp,
              EuclideanSpace.norm_eq, Fin.sum_univ_one]
            simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
        exact hlip.continuous
      continuous_invFun := hcoord }
  have hY_img : Y = e1 '' Set.Icc (-1 : ℝ) 1 := by
    ext x; simp only [Y, Set.mem_ofPred_eq, Set.mem_image, e1]
    exact ⟨fun hx ↦ ⟨x 0, hx, by ext i; fin_cases i; simp⟩,
      fun ⟨r, hr, hr_eq⟩ ↦ by rw [← hr_eq]; simpa using hr⟩
  have hY_comp : IsCompact Y := hY_img ▸ isCompact_Icc.image e1.continuous
  have hY_ssub : Y ⊂ X := ⟨fun x hx ↦ ⟨hx.1, hx.2.trans (by norm_num)⟩, fun hsub ↦ by
    have h2X : (EuclideanSpace.single 0 (2 : ℝ) : EuclideanSpace ℝ (Fin 1)) ∈ X := by
      simp only [X, Set.mem_ofPred_eq, Set.mem_Icc]
      have h0 : (EuclideanSpace.single 0 (2 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 = 2 := by simp
      rw [h0]; norm_num
    have h2Y := hsub h2X
    simp only [Y, Set.mem_ofPred_eq, Set.mem_Icc] at h2Y
    have h0 : (EuclideanSpace.single 0 (2 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 = 2 := by simp
    rw [h0] at h2Y; norm_num at h2Y⟩
  have hReg : IsRegularDRRCP X F := by
    rw [isRegularDRRCP_iff]
    refine ⟨?_, ?_, ?_, 3, by norm_num, ?_⟩
    · exact ((hcoord.comp continuous_fst).sub continuous_const).max
        ((continuous_const.sub (hcoord.comp continuous_fst)).mul
          (continuous_subtype_val.comp continuous_snd))
    · intro ξ; refine ⟨hX_conv, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
      dsimp only [F]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hlin1 : (a * x₁ 0 + b * x₂ 0) - 1 = a * (x₁ 0 - 1) + b * (x₂ 0 - 1) := by
        calc (a * x₁ 0 + b * x₂ 0) - 1 = (a * x₁ 0 + b * x₂ 0) - (a + b) := by rw [hab]
          _ = a * (x₁ 0 - 1) + b * (x₂ 0 - 1) := by ring
      have hlin2 : (1 - (a * x₁ 0 + b * x₂ 0)) * (ξ : ℝ) =
          a * ((1 - x₁ 0) * (ξ : ℝ)) + b * ((1 - x₂ 0) * (ξ : ℝ)) := by
        calc (1 - (a * x₁ 0 + b * x₂ 0)) * (ξ : ℝ)
            = ((a + b) - (a * x₁ 0 + b * x₂ 0)) * (ξ : ℝ) := by rw [hab]
          _ = a * ((1 - x₁ 0) * (ξ : ℝ)) + b * ((1 - x₂ 0) * (ξ : ℝ)) := by ring
      rw [hlin1, hlin2]
      exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
    · intro x _; rw [Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ))]
      refine ⟨|x 0 - 1| + |1 - x 0|, ?_⟩; rintro _ ⟨ξ, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      have hξ_abs : |(ξ : ℝ)| ≤ 1 := by rw [abs_of_nonneg ξ.2.1]; exact ξ.2.2
      have h2 : |(1 - x 0) * (ξ : ℝ)| ≤ |1 - x 0| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hξ_abs
      dsimp only [F]; cases le_total (x 0 - 1) ((1 - x 0) * (ξ : ℝ)) <;>
        simp only [max_eq_left, max_eq_right, *] <;>
        linarith [abs_nonneg (x 0 - 1), abs_nonneg (1 - x 0)]
    · intro ξ ξ' x hx
      have h1x : |1 - x 0| ≤ 3 := abs_le.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
      dsimp only [F]
      have hmax : |max (x 0 - 1) ((1 - x 0) * (ξ : ℝ)) -
          max (x 0 - 1) ((1 - x 0) * (ξ' : ℝ))| ≤
          |(1 - x 0) * (ξ : ℝ) - (1 - x 0) * (ξ' : ℝ)| := by
        rw [abs_le]
        constructor <;> cases le_total (x 0 - 1) ((1 - x 0) * (ξ : ℝ)) <;>
          cases le_total (x 0 - 1) ((1 - x 0) * (ξ' : ℝ)) <;>
          simp only [max_eq_left, max_eq_right, *] <;>
          linarith [le_abs_self ((1 - x 0) * (ξ : ℝ) - (1 - x 0) * (ξ' : ℝ)),
            neg_abs_le ((1 - x 0) * (ξ : ℝ) - (1 - x 0) * (ξ' : ℝ))]
      refine hmax.trans ?_
      rw [← mul_sub, abs_mul, Subtype.dist_eq, Real.dist_eq]
      exact mul_le_mul_of_nonneg_right h1x (abs_nonneg _)
  have hP_meas : (P : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) =
      ⟨Measure.dirac ξ₀, inferInstance⟩ := TauCeti.WassersteinSpace.coe_mk _ _
  have hFS : IsFiniteSampleGuarantee P β ε := by
    rw [isFiniteSampleGuarantee_iff]
    refine ⟨fun N ↦ ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) N.ne_zero⟩,
      fun N ↦ by dsimp only [ε]; positivity,
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective PNat.coe_injective,
      ?_, ?_⟩
    · rw [Metric.tendsto_atTop]; intro δ hδ
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
      refine ⟨⟨M + 1, Nat.succ_pos M⟩, fun N hN ↦ ?_⟩
      have hM_lt : (M : ℝ) < (N : ℝ) + 1 := by
        have hle : (M : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      rw [Real.dist_eq, sub_zero, abs_of_pos (by dsimp only [ε]; positivity)]
      dsimp only [ε]
      have h1 : 1 < δ * (M : ℝ) := by
        have h := (div_lt_iff₀ hδ).mp hM; linarith
      exact (div_lt_iff₀ (by positivity : 0 < (N : ℝ) + 1)).mpr (by nlinarith)
    · intro N
      have hμ_coe : ((P : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
          Measure (Set.Icc (0 : ℝ) 1)) = Measure.dirac ξ₀ := by rw [hP_meas]; rfl
      rw [hμ_coe]
      have hconst_mem : (fun _ : Fin N ↦ ξ₀) ∈ {ξ : Fin N → Set.Icc (0 : ℝ) 1 |
          dist P (empiricalWasserstein1 N ξ) ≤ ε N} := by
        rw [Set.mem_ofPred_eq]
        have hemp_eq : empiricalWasserstein1 N (fun _ : Fin N ↦ ξ₀) = P := by
          apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
          rw [toMeasure_empiricalWasserstein1_eq_empiricalFiniteMeasure,
            TauCeti.Probability.empiricalFiniteMeasure_toMeasure, hμ_coe]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr N.ne_zero) (ENNReal.natCast_ne_top N),
            one_smul]
        rw [hemp_eq, dist_self]; dsimp only [ε]; positivity
      have hsing : {fun _ : Fin N ↦ ξ₀} ⊆ {ξ : Fin N → Set.Icc (0 : ℝ) 1 |
          dist P (empiricalWasserstein1 N ξ) ≤ ε N} := Set.singleton_subset_iff.mpr hconst_mem
      have hpi_sing : (Measure.pi fun _ : Fin N ↦ Measure.dirac ξ₀) {fun _ : Fin N ↦ ξ₀} = 1 := by
        have hpi_eq : {fun _ : Fin N ↦ ξ₀} = Set.univ.pi (fun _ : Fin N ↦ ({ξ₀} : Set _)) := by
          ext f; simp [funext_iff]
        rw [hpi_eq, Measure.pi_pi]; simp
      have hprob1 : (Measure.pi fun _ : Fin N ↦ Measure.dirac ξ₀)
          {ξ : Fin N → Set.Icc (0 : ℝ) 1 | dist P (empiricalWasserstein1 N ξ) ≤ ε N} = 1 :=
        le_antisymm prob_le_one (hpi_sing.symm.trans_le (measure_mono hsing))
      rw [Measure.real_def, hprob1, ENNReal.toReal_one]
      have hβ_pos : 0 < β N := by dsimp only [β]; positivity
      linarith
  have h_cvar_P : ∀ x : EuclideanSpace ℝ (Fin 1),
      tailCVaR (P : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) α
        (fun ξ ↦ F (x, ξ)) = max (x 0 - 1) 0 := fun x ↦ by
    rw [hP_meas, tailCVaR_dirac_const ξ₀ hα]; simp [F, ξ₀]
  have h_rcp_feas : rcpFeasibleSet X P α F = Y := by
    ext x; rw [mem_rcpFeasibleSet_iff, h_cvar_P x]
    simp only [X, Y, Set.mem_ofPred_eq, Set.mem_Icc, max_le_iff, sub_nonpos, le_refl, and_true]
    exact ⟨fun ⟨hx, hx1⟩ ↦ ⟨hx.1, hx1⟩, fun hx ↦ ⟨⟨hx.1, hx.2.trans (by norm_num)⟩, hx.2⟩⟩
  have h_int_ne : (interior (rcpFeasibleSet X P α F)).Nonempty := by
    rw [h_rcp_feas]
    exact ⟨0, mem_interior.mpr ⟨(fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Set.Ioo (-1 : ℝ) 1,
      fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩, isOpen_Ioo.preimage hcoord, by simp⟩⟩
  have h_c_eval : ∀ x : EuclideanSpace ℝ (Fin 1), inner ℝ c x = x 0 := fun x ↦ by
    simp [c, EuclideanSpace.inner_single_left]
  let xNeg : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 : ℝ)
  let xOne : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hxNeg_opt : xNeg ∈ rcpOptimizers X c P α F := by
    rw [mem_rcpOptimizers_iff, h_rcp_feas]
    exact ⟨by simp [Y, xNeg], fun y hy ↦ by rw [h_c_eval, h_c_eval]; simpa [xNeg] using hy.1⟩
  have h_rcp_opt_eq : rcpOptimizers X c P α F = {xNeg} := by
    ext x; rw [Set.mem_singleton_iff]
    exact ⟨fun hx ↦ by
      rw [mem_rcpOptimizers_iff, h_rcp_feas] at hx
      have hle := hx.2 xNeg (by simp [Y, xNeg]); rw [h_c_eval, h_c_eval] at hle
      have hx0 : x 0 = -1 := le_antisymm (by simpa [xNeg] using hle) hx.1.1
      ext i; fin_cases i; simp [xNeg, hx0], fun h ↦ h ▸ hxNeg_opt⟩
  have h_rcp_val : rcpOptimalValueReal X c P α F = -1 := by
    rw [rcpOptimalValueReal_eq_of_mem_rcpOptimizers hxNeg_opt, h_c_eval]; simp [xNeg]
  have h_drrcp_eq_sing : ∀ (N : ℕ+) (ξ : Fin N → Set.Icc (0 : ℝ) 1),
      drrcpFeasibleSet X N ξ (ε N) α F = {xOne} := fun N ξ ↦ by
    have hε_pos : 0 < ε N := by dsimp only [ε]; positivity
    have hReg' := isRegularDRRCP_iff.mp hReg
    have hxOne_X : xOne ∈ X := by
      simp only [X, xOne, Set.mem_ofPred_eq, Set.mem_Icc]
      have h0 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by simp
      rw [h0]; norm_num
    have hxOne_feas : xOne ∈ drrcpFeasibleSet X N ξ (ε N) α F := by
      rw [mem_drrcpFeasibleSet_iff_exists_epigraph N ξ hα hε_pos.le hReg'.1 hReg'.2.2.1]
      refine ⟨0, mem_drrcpEpigraphFeasibleSet_iff.mpr ⟨hxOne_X, ?_⟩⟩
      rw [drrcpConstraintFn_apply]
      refine csSup_le ((nonempty_wassersteinAmbiguityBall1 N ξ hε_pos.le).image _) ?_
      rintro _ ⟨Q, -, rfl⟩
      simp [F, xOne]
    ext x; rw [Set.mem_singleton_iff]; constructor
    · intro hx
      have hx_X := (mem_drrcpFeasibleSet_iff.mp hx).1
      have hx_eq1 : x 0 = 1 := by
        apply le_antisymm
        · by_contra hx_gt
          have hx1 : 1 < x 0 := lt_of_not_ge hx_gt
          obtain ⟨t, ht⟩ := (mem_drrcpFeasibleSet_iff_exists_epigraph N ξ hα hε_pos.le
            hReg'.1 hReg'.2.2.1).mp hx
          have ht_le := (mem_drrcpEpigraphFeasibleSet_iff.mp ht).2
          let emp := empiricalWasserstein1 N ξ
          let μ_emp : Measure (Set.Icc (0 : ℝ) 1) :=
            ((emp : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) : Measure (Set.Icc (0 : ℝ) 1))
          have hemp_mem : emp ∈ wassersteinAmbiguityBall1 N ξ (ε N) :=
            empiricalWasserstein1_mem_wassersteinAmbiguityBall1 N ξ hε_pos.le
          have hF_ge : ∀ ω : Set.Icc (0 : ℝ) 1, x 0 - 1 ≤ F (x, ω) := fun ω ↦ le_max_left _ _
          have hemp_le : ∫ ω, (max (F (x, ω) + t) 0 - t * α) ∂μ_emp ≤ 0 := by
            rw [drrcpConstraintFn_apply] at ht_le
            have hbdd : BddAbove ((fun Q : TauCeti.WassersteinSpace 1 (Set.Icc (0 : ℝ) 1) ↦
                ∫ ω, (max (F (x, ω) + t) 0 - t * α)
                  ∂((Q : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
                    Measure (Set.Icc (0 : ℝ) 1))) '' wassersteinAmbiguityBall1 N ξ (ε N)) := by
              refine ⟨|x 0 - 1| + |1 - x 0| + |t| + |t * α|, ?_⟩; rintro _ ⟨Q, -, rfl⟩
              have hF_abs : ∀ ω : Set.Icc (0 : ℝ) 1, |F (x, ω)| ≤ |x 0 - 1| + |1 - x 0| :=
                fun ω ↦ by
                  have hξa : |(ω : ℝ)| ≤ 1 := by rw [abs_of_nonneg ω.2.1]; exact ω.2.2
                  have h2 : |(1 - x 0) * (ω : ℝ)| ≤ |1 - x 0| := by
                    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hξa
                  dsimp only [F]; cases le_total (x 0 - 1) ((1 - x 0) * (ω : ℝ)) <;>
                    simp only [max_eq_left, max_eq_right, *] <;>
                    linarith [abs_nonneg (x 0 - 1), abs_nonneg (1 - x 0)]
              have hbd_pt : ∀ ω : Set.Icc (0 : ℝ) 1,
                  |max (F (x, ω) + t) 0 - t * α| ≤ |x 0 - 1| + |1 - x 0| + |t| + |t * α| :=
                fun ω ↦ by
                  have hm : |max (F (x, ω) + t) 0| ≤ |x 0 - 1| + |1 - x 0| + |t| := by
                    rw [abs_of_nonneg (le_max_right _ _)]
                    exact max_le ((le_abs_self _).trans ((abs_add_le _ _).trans (by
                      linarith [hF_abs ω]))) (by positivity)
                  exact (abs_sub _ _).trans (by linarith)
              have hint_abs : Integrable (fun ω ↦ |max (F (x, ω) + t) 0 - t * α|)
                  ((Q : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
                    Measure (Set.Icc (0 : ℝ) 1)) :=
                (Integrable.of_bound
                  (((hReg'.1.comp (continuous_const.prodMk continuous_id)).add
                    continuous_const).sup continuous_const |>.sub
                      continuous_const).aestronglyMeasurable
                  (|x 0 - 1| + |1 - x 0| + |t| + |t * α|)
                  (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hbd_pt ω)).abs
              exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans
                ((integral_mono (g := fun _ ↦ |x 0 - 1| + |1 - x 0| + |t| + |t * α|) hint_abs
                  (integrable_const _) hbd_pt).trans_eq
                  (by rw [integral_const, probReal_univ, one_smul])))
            exact (le_csSup hbdd ⟨emp, hemp_mem, rfl⟩).trans ht_le
          have hpos_val : max (x 0 - 1 + t) 0 - t * α ≤
              ∫ ω, (max (F (x, ω) + t) 0 - t * α) ∂μ_emp := by
            calc max (x 0 - 1 + t) 0 - t * α
                = ∫ _ω, (max (x 0 - 1 + t) 0 - t * α) ∂μ_emp := by
                  rw [integral_const, probReal_univ, one_smul]
              _ ≤ _ := integral_mono (integrable_const _) (integrable_empiricalWasserstein1 N ξ _)
                  fun ω ↦ sub_le_sub_right (max_le_max_right 0 (add_le_add_left (hF_ge ω) t)) _
          have hstrict : 0 < max (x 0 - 1 + t) 0 - t * α := by
            dsimp only [α]
            rcases le_or_gt t 0 with ht0 | ht0
            · rcases le_or_gt (x 0 - 1 + t) 0 with h1 | h1
              · rw [max_eq_right h1]; linarith
              · rw [max_eq_left h1.le]; linarith
            · rw [max_eq_left (by linarith)]; linarith
          linarith
        · by_contra hx_lt
          have hx1 : x 0 < 1 := lt_of_not_ge hx_lt
          obtain ⟨t, ht⟩ := (mem_drrcpFeasibleSet_iff_exists_epigraph N ξ hα hε_pos.le
            hReg'.1 hReg'.2.2.1).mp hx
          have ht_le := (mem_drrcpEpigraphFeasibleSet_iff.mp ht).2
          let ξ₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
          let emp := empiricalWasserstein1 N ξ
          let P₁ : TauCeti.WassersteinSpace 1 (Set.Icc (0 : ℝ) 1) :=
            TauCeti.WassersteinSpace.mk ⟨Measure.dirac ξ₁, inferInstance⟩
              (TauCeti.hasFiniteMoment_of_boundedSpace (Measure.dirac ξ₁))
          let μ_emp : Measure (Set.Icc (0 : ℝ) 1) :=
            ((emp : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) : Measure (Set.Icc (0 : ℝ) 1))
          let μ_P₁ : Measure (Set.Icc (0 : ℝ) 1) :=
            ((P₁ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) : Measure (Set.Icc (0 : ℝ) 1))
          let lam : ℝ := min 1 (ε N)
          have hlam_pos : 0 < lam := lt_min zero_lt_one hε_pos
          have hlam_le1 : lam ≤ 1 := min_le_left _ _
          have hlam_le_ε : lam ≤ ε N := min_le_right _ _
          have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam_le1
          have hab : ENNReal.ofReal (1 - lam) + ENNReal.ofReal lam = 1 := by
            rw [← ENNReal.ofReal_add h1lam hlam_pos.le, sub_add_cancel, ENNReal.ofReal_one]
          obtain ⟨Q, hQ_meas⟩ := TauCeti.WassersteinSpace.exists_coe_eq_smul_add_smul hab emp P₁
          let μ_Q : Measure (Set.Icc (0 : ℝ) 1) :=
            ((Q : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) : Measure (Set.Icc (0 : ℝ) 1))
          have hQ_dist : dist Q emp ≤ ε N := by
            rw [dist_comm, TauCeti.WassersteinSpace.dist_def]
            let π₀ : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
              ENNReal.ofReal (1 - lam) • TauCeti.graphPlan id μ_emp +
                ENNReal.ofReal lam • (μ_emp.prod μ_P₁)
            have hπ₀_coup : TauCeti.IsCoupling π₀ μ_emp μ_Q := by
              have hc1 := (TauCeti.isCoupling_graphPlan_id μ_emp).smul (ENNReal.ofReal (1 - lam))
              have hc2 := (TauCeti.isCoupling_prod μ_emp μ_P₁).smul (ENNReal.ofReal lam)
              have hc_add := hc1.add hc2
              have hfst : ENNReal.ofReal (1 - lam) • μ_emp + ENNReal.ofReal lam • μ_emp =
                  μ_emp := by
                rw [← add_smul, hab, one_smul]
              rw [hfst, ← hQ_meas] at hc_add
              exact hc_add
            have hwed : TauCeti.wassersteinEDist 1 μ_emp μ_Q ≤ ENNReal.ofReal (ε N) := by
              refine (TauCeti.wassersteinEDist_le hπ₀_coup 1).trans ?_
              rw [eLpNorm_one_eq_lintegral_eNorm, lintegral_add_measure, lintegral_smul_measure,
                lintegral_smul_measure]
              · have hdiag : ∫⁻ z, ‖edist z.1 z.2‖ₑ ∂(TauCeti.graphPlan id μ_emp) = 0 := by
                  rw [TauCeti.graphPlan_def, lintegral_map (by fun_prop) (by fun_prop)]
                  simp
                have hprod : ∫⁻ z, ‖edist z.1 z.2‖ₑ ∂(μ_emp.prod μ_P₁) ≤ 1 := by
                  calc ∫⁻ z, ‖edist z.1 z.2‖ₑ ∂(μ_emp.prod μ_P₁)
                      ≤ ∫⁻ _z, (1 : ℝ≥0∞) ∂(μ_emp.prod μ_P₁) := lintegral_mono fun z ↦ by
                        simp only [eNorm_eq_self, edist_dist, Subtype.dist_eq, Real.dist_eq]
                        exact ENNReal.ofReal_le_one.mpr (abs_le.mpr
                          ⟨by linarith [z.1.2.1, z.2.2.2], by linarith [z.1.2.2, z.2.2.1]⟩)
                    _ = 1 := by simp
                rw [hdiag, smul_eq_mul, mul_zero, zero_add, smul_eq_mul]
                calc ENNReal.ofReal lam * ∫⁻ z, ‖edist z.1 z.2‖ₑ ∂(μ_emp.prod μ_P₁)
                    ≤ ENNReal.ofReal lam * 1 := mul_le_mul_right hprod _
                  _ = ENNReal.ofReal lam := mul_one _
                  _ ≤ ENNReal.ofReal (ε N) := ENNReal.ofReal_le_ofReal hlam_le_ε
              · exact measurable_edist.aestronglyMeasurable
            exact ENNReal.toReal_le_of_le_ofReal hε_pos.le hwed
          have hQ_mem : Q ∈ wassersteinAmbiguityBall1 N ξ (ε N) :=
            mem_wassersteinAmbiguityBall1_iff.mpr hQ_dist
          have hF_abs : ∀ ω : Set.Icc (0 : ℝ) 1, |F (x, ω)| ≤ |x 0 - 1| + |1 - x 0| := fun ω ↦ by
            have hξa : |(ω : ℝ)| ≤ 1 := by rw [abs_of_nonneg ω.2.1]; exact ω.2.2
            have h2 : |(1 - x 0) * (ω : ℝ)| ≤ |1 - x 0| := by
              rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hξa
            dsimp only [F]; cases le_total (x 0 - 1) ((1 - x 0) * (ω : ℝ)) <;>
              simp only [max_eq_left, max_eq_right, *] <;>
              linarith [abs_nonneg (x 0 - 1), abs_nonneg (1 - x 0)]
          have hbdd_Q : BddAbove ((fun Q' : TauCeti.WassersteinSpace 1 (Set.Icc (0 : ℝ) 1) ↦
              ∫ ω, (max (F (x, ω) + t) 0 - t * α)
                ∂((Q' : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
                  Measure (Set.Icc (0 : ℝ) 1))) '' wassersteinAmbiguityBall1 N ξ (ε N)) := by
            refine ⟨|x 0 - 1| + |1 - x 0| + |t| + |t * α|, ?_⟩; rintro _ ⟨Q', -, rfl⟩
            have hbd_pt : ∀ ω : Set.Icc (0 : ℝ) 1,
                |max (F (x, ω) + t) 0 - t * α| ≤ |x 0 - 1| + |1 - x 0| + |t| + |t * α| := fun ω ↦ by
              have hm : |max (F (x, ω) + t) 0| ≤ |x 0 - 1| + |1 - x 0| + |t| := by
                rw [abs_of_nonneg (le_max_right _ _)]
                exact max_le ((le_abs_self _).trans ((abs_add_le _ _).trans (by
                  linarith [hF_abs ω]))) (by positivity)
              exact (abs_sub _ _).trans (by linarith)
            have hint_abs : Integrable (fun ω ↦ |max (F (x, ω) + t) 0 - t * α|)
                ((Q' : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) : Measure (Set.Icc (0 : ℝ) 1)) :=
              (Integrable.of_bound
                (((hReg'.1.comp (continuous_const.prodMk continuous_id)).add
                  continuous_const).sup continuous_const |>.sub
                    continuous_const).aestronglyMeasurable
                (|x 0 - 1| + |1 - x 0| + |t| + |t * α|)
                (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hbd_pt ω)).abs
            exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans
              ((integral_mono (g := fun _ ↦ |x 0 - 1| + |1 - x 0| + |t| + |t * α|) hint_abs
                (integrable_const _) hbd_pt).trans_eq
                (by rw [integral_const, probReal_univ, one_smul])))
          have hQ_le : ∫ ω, (max (F (x, ω) + t) 0 - t * α) ∂μ_Q ≤ 0 := by
            rw [drrcpConstraintFn_apply] at ht_le
            exact (le_csSup hbdd_Q ⟨Q, hQ_mem, rfl⟩).trans ht_le
          have hF_nn : ∀ ω : Set.Icc (0 : ℝ) 1, 0 ≤ F (x, ω) := fun ω ↦
            le_max_of_le_right (mul_nonneg (sub_nonneg.mpr hx1.le) ω.2.1)
          have hF_ξ₁ : F (x, ξ₁) = 1 - x 0 := by
            simp only [F, ξ₁, mul_one]; exact max_eq_right (by linarith)
          have hpos_int_Q : Integrable (fun ω ↦ max (F (x, ω) + t) 0) μ_Q :=
            Integrable.of_bound ((hReg'.1.comp (continuous_const.prodMk continuous_id)).add
              continuous_const |>.sup continuous_const).aestronglyMeasurable
              (|x 0 - 1| + |1 - x 0| + |t|) (Eventually.of_forall fun ω ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
                exact max_le ((le_abs_self _).trans ((abs_add_le _ _).trans (by
                  linarith [hF_abs ω]))) (by positivity))
          rw [integral_sub hpos_int_Q (integrable_const _), integral_const, probReal_univ,
            one_smul] at hQ_le
          have hQ_meas' : μ_Q = ENNReal.ofReal (1 - lam) • μ_emp + ENNReal.ofReal lam • μ_P₁ :=
            hQ_meas
          rw [hQ_meas'] at hQ_le
          have hpos_emp : Integrable (fun ω ↦ max (F (x, ω) + t) 0) μ_emp :=
            integrable_empiricalWasserstein1 N ξ _
          have hP₁_pm : (P₁ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) =
              ⟨Measure.dirac ξ₁, inferInstance⟩ := TauCeti.WassersteinSpace.coe_mk _ _
          have hP₁_m : μ_P₁ = Measure.dirac ξ₁ := by
            change ((P₁ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) : Measure (Set.Icc (0 : ℝ) 1)) = _
            rw [hP₁_pm]; rfl
          have hpos_P₁ : Integrable (fun ω ↦ max (F (x, ω) + t) 0) μ_P₁ := by
            rw [hP₁_m]; exact integrable_dirac (by simp)
          have hadd_pos : ∫ ω, max (F (x, ω) + t) 0
                ∂(ENNReal.ofReal (1 - lam) • μ_emp + ENNReal.ofReal lam • μ_P₁) =
              (1 - lam) * (∫ ω, max (F (x, ω) + t) 0 ∂μ_emp) +
                lam * (∫ ω, max (F (x, ω) + t) 0 ∂μ_P₁) := by
            rw [integral_add_measure (hpos_emp.smul_measure ENNReal.ofReal_ne_top)
                (hpos_P₁.smul_measure ENNReal.ofReal_ne_top),
              integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal h1lam,
              ENNReal.toReal_ofReal hlam_pos.le, smul_eq_mul, smul_eq_mul]
          rw [hadd_pos] at hQ_le
          have hemp_lb : max t 0 ≤ ∫ ω, max (F (x, ω) + t) 0 ∂μ_emp :=
            (by rw [integral_const, probReal_univ, one_smul] :
              max t 0 = ∫ _ω, max t 0 ∂μ_emp).trans_le
              (integral_mono (integrable_const _) hpos_emp fun ω ↦
                max_le_max_right 0 (le_add_of_nonneg_left (hF_nn ω)))
          have hP₁_eq : ∫ ω, max (F (x, ω) + t) 0 ∂μ_P₁ = max (1 - x 0 + t) 0 := by
            rw [hP₁_m, integral_dirac, hF_ξ₁]
          rw [hP₁_eq] at hQ_le
          have hcomb : (1 - lam) * max t 0 + lam * max (1 - x 0 + t) 0 - t * α ≤ 0 := by
            have h1 : (1 - lam) * max t 0 ≤ (1 - lam) * ∫ ω, max (F (x, ω) + t) 0 ∂μ_emp :=
              mul_le_mul_of_nonneg_left hemp_lb h1lam
            linarith
          have hstrict : 0 < (1 - lam) * max t 0 + lam * max (1 - x 0 + t) 0 - t * α := by
            dsimp only [α]
            rcases le_or_gt t (-(1 - x 0)) with ht1 | ht1
            · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
            · rcases le_or_gt t 0 with ht2 | ht2
              · rw [max_eq_right ht2, max_eq_left (by linarith)]
                nlinarith [mul_pos hlam_pos (by linarith : 0 < 1 - x 0 + t)]
              · rw [max_eq_left ht2.le, max_eq_left (by linarith)]
                nlinarith [mul_pos hlam_pos (sub_pos.mpr hx1)]
          linarith
      ext i; fin_cases i; simp [xOne, hx_eq1]
    · rintro rfl; exact hxOne_feas
  have h_drrcp_opt_eq : ∀ (N : ℕ+) (ξ : Fin N → Set.Icc (0 : ℝ) 1),
      drrcpOptimizers X c N ξ (ε N) α F = {xOne} := fun N ξ ↦ by
    ext x; rw [mem_drrcpOptimizers_iff, h_drrcp_eq_sing N ξ, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, _⟩ ↦ hx, fun h ↦ ⟨h, fun y hy ↦ by rw [h, hy]⟩⟩
  have h_drrcp_val_eq : ∀ (N : ℕ+) (ξ : Fin N → Set.Icc (0 : ℝ) 1),
      drrcpOptimalValueReal X c N ξ (ε N) α F = 1 := fun N ξ ↦ by
    have hxOne_opt : xOne ∈ drrcpOptimizers X c N ξ (ε N) α F := by
      rw [h_drrcp_opt_eq N ξ]; exact Set.mem_singleton xOne
    rw [drrcpOptimalValueReal_eq_of_mem_drrcpOptimizers hxOne_opt, h_c_eval]; simp [xOne]
  refine ⟨hX_closed, hX_conv, hY_comp, hY_ssub, hReg, hFS, h_int_ne,
    ⟨xNeg, hxNeg_opt⟩, by rw [h_rcp_opt_eq]; rintro _ rfl; simp [Y, xNeg], h_rcp_val,
    fun N ξ ↦ ⟨⟨xOne, by rw [h_drrcp_opt_eq]; exact Set.mem_singleton _⟩, by
      rw [h_drrcp_opt_eq]; rintro _ rfl; simp [Y, xOne]⟩, ?_⟩
  refine prob_eq_one_of_ae (Eventually.of_forall fun ω ↦ ?_)
  refine ⟨fun N ↦ ⟨h_drrcp_val_eq N _, h_drrcp_opt_eq N _⟩, ?_, ?_⟩
  · intro htend
    have hconst : Tendsto (fun N : ℕ+ ↦ drrcpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F)
        atTop (𝓝 (1 : ℝ)) := by
      simpa only [h_drrcp_val_eq] using tendsto_const_nhds
    have heq := tendsto_nhds_unique hconst htend
    rw [h_rcp_val] at heq; norm_num at heq
  · rw [h_rcp_opt_eq, Set.mem_singleton_iff]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [xNeg] at h0; norm_num at h0

/-- **Non-degenerate 2D continuous-distribution witness**: on `EuclideanSpace ℝ (Fin 2)` and the
atomless uniform distribution `Papers.arxiv_2012_08850.uniformUnitInterval` on
`Set.Icc (0 : ℝ) 1`, with `X = [0, 2] × [0, 2]`, `c = (1, 2)`, `α = 1 / 4`, and
`F (x, ξ) = (ξ : ℝ) - x 0 - x 1`, all hypotheses of `asymptotic_consistency_drrcp` and
`asymptotic_consistency_drrcp_real` hold jointly, with strict Slater witness `(2, 2) ∈ X`. -/
theorem drrcp_uniformUnitInterval_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (0 : ℝ) 2 ∧ x 1 ∈ Set.Icc (0 : ℝ) 2}
    let c : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![1, 2]
    let α : ℝ := 1 / 4
    let F : EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1 → ℝ :=
      fun p ↦ (p.2 : ℝ) - p.1 0 - p.1 1
    IsClosed X ∧ IsCompact X ∧ Convex ℝ X ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsRegularDRRCP X F ∧
      (∃ x₀ ∈ X, tailCVaR
        (uniformUnitInterval : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) α
        (fun ξ ↦ F (x₀, ξ)) < 0) ∧
      (rcpOptimizers X c uniformUnitInterval α F).Nonempty ∧
      ∃ β ε : ℕ+ → ℝ, IsFiniteSampleGuarantee uniformUnitInterval β ε ∧
        (Measure.infinitePi fun _ : ℕ ↦
          ((uniformUnitInterval : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
            Measure (Set.Icc (0 : ℝ) 1)))
          {ω : ℕ → Set.Icc (0 : ℝ) 1 |
            (∀ᶠ N : ℕ+ in atTop,
              rcpOptimalValue X c uniformUnitInterval α F ≤
                drrcpOptimalValue X c N (samplePrefix N ω) (ε N) α F) ∧
            Tendsto (fun N : ℕ+ ↦ drrcpOptimalValue X c N (samplePrefix N ω) (ε N) α F)
              atTop (𝓝 (rcpOptimalValue X c uniformUnitInterval α F)) ∧
            Tendsto (fun N : ℕ+ ↦ drrcpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F)
              atTop (𝓝 (rcpOptimalValueReal X c uniformUnitInterval α F))} = 1 := by
  intro X c α F
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [α]
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hX_closed : IsClosed X := (isClosed_Icc.preimage hc0).inter (isClosed_Icc.preimage hc1)
  have hX_conv : Convex ℝ X :=
    ((convex_Icc (0 : ℝ) 2).affine_preimage
      ({ toFun := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ).toAffineMap).inter
      ((convex_Icc (0 : ℝ) 2).affine_preimage
        ({ toFun := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ).toAffineMap)
  have hX_bdd : Bornology.IsBounded X := by
    rw [Metric.isBounded_iff_subset_closedBall (c := (0 : EuclideanSpace ℝ (Fin 2)))]
    refine ⟨4, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖x i‖ ^ 2 ≤ 4 ^ 2 := by
      rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hx.1.1, abs_of_nonneg hx.2.1]
      nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by norm_num))
  have hX_comp : IsCompact X := Metric.isCompact_of_isClosed_isBounded hX_closed hX_bdd
  have hReg : IsRegularDRRCP X F := by
    rw [isRegularDRRCP_iff]
    refine ⟨((continuous_subtype_val.comp continuous_snd).sub (hc0.comp continuous_fst)).sub
        (hc1.comp continuous_fst), ?_, ?_, 1, zero_lt_one, ?_⟩
    · intro ξ; refine ⟨hX_conv, fun x₁ _ x₂ _ a b _ _ hab ↦ ?_⟩
      dsimp only [F]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : (ξ : ℝ) = a * (ξ : ℝ) + b * (ξ : ℝ) := by
        calc (ξ : ℝ) = (a + b) * (ξ : ℝ) := by rw [hab, one_mul]
          _ = a * (ξ : ℝ) + b * (ξ : ℝ) := by ring
      linarith
    · intro x _; rw [Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ))]
      refine ⟨1 + |x 0| + |x 1|, ?_⟩; rintro _ ⟨ξ, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      dsimp only [F]
      have hξa : |(ξ : ℝ)| ≤ 1 := by rw [abs_of_nonneg ξ.2.1]; exact ξ.2.2
      calc |(ξ : ℝ) - x 0 - x 1| ≤ |(ξ : ℝ) - x 0| + |x 1| := abs_sub _ _
        _ ≤ (|(ξ : ℝ)| + |x 0|) + |x 1| := add_le_add_left (abs_sub _ _) _
        _ ≤ 1 + |x 0| + |x 1| := by linarith
    · intro ξ ξ' x _; dsimp only [F]
      rw [one_mul, Subtype.dist_eq, Real.dist_eq]
      have heq : ((ξ : ℝ) - x 0 - x 1) - ((ξ' : ℝ) - x 0 - x 1) = (ξ : ℝ) - (ξ' : ℝ) := by ring
      rw [heq]
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  have hx₂_X : x₂ ∈ X := by simp [X, x₂]
  have hSlater : ∃ x₀ ∈ X, tailCVaR
      (uniformUnitInterval : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) α (fun ξ ↦ F (x₀, ξ)) < 0 :=
    ⟨x₂, hx₂_X, tailCVaR_lt_zero_of_forall_lt_zero _ hα
      (integrable_of_isRegularDRRCP uniformUnitInterval hReg hx₂_X) fun ξ ↦ by
        simp only [F, x₂, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith [ξ.2.2]⟩
  have hclosed_feas : IsClosed (rcpFeasibleSet X uniformUnitInterval α F) := by
    rw [← isSeqClosed_iff_isClosed]; intro xSeq x₀ hxSeq hx_lim
    have hx₀_X : x₀ ∈ X :=
      hX_closed.isSeqClosed (fun k ↦ (mem_rcpFeasibleSet_iff.mp (hxSeq k)).1) hx_lim
    have hx₀_int := integrable_of_isRegularDRRCP uniformUnitInterval hReg hx₀_X
    let μ : Measure (Set.Icc (0 : ℝ) 1) :=
      ((uniformUnitInterval : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) : Measure (Set.Icc (0 : ℝ) 1))
    rw [mem_rcpFeasibleSet_iff]
    refine ⟨hx₀_X, ge_of_tendsto (x := atTop)
      (f := fun k : ℕ ↦ α⁻¹ * |(xSeq k 0 - x₀ 0) + (xSeq k 1 - x₀ 1)|) ?_
      (Eventually.of_forall fun k ↦ ?_)⟩
    · have h0 : Tendsto (fun k : ℕ ↦ (xSeq k 0 - x₀ 0) + (xSeq k 1 - x₀ 1)) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, sub_self, add_zero] using
          (((hc0.tendsto x₀).comp hx_lim).sub (tendsto_const_nhds (x := x₀ 0))).add
            (((hc1.tendsto x₀).comp hx_lim).sub (tendsto_const_nhds (x := x₀ 1)))
      simpa only [abs_zero, mul_zero] using h0.abs.const_mul α⁻¹
    · have hk_mem := mem_rcpFeasibleSet_iff.mp (hxSeq k)
      have hk_int := integrable_of_isRegularDRRCP uniformUnitInterval hReg hk_mem.1
      obtain ⟨t, ht⟩ := exists_eq_tailCVaR _ hα hk_int
      let d : ℝ := |(xSeq k 0 - x₀ 0) + (xSeq k 1 - x₀ 1)|
      have hle_int : ∫ ξ, max (F (x₀, ξ) + t) 0 ∂μ ≤
          (∫ ξ, max (F (xSeq k, ξ) + t) 0 ∂μ) + d := by
        have hconst : ∫ _ξ, d ∂μ = d := by rw [integral_const, probReal_univ, one_smul]
        rw [← hconst, ← integral_add (integrable_max_add_const hk_int t) (integrable_const d)]
        exact integral_mono (integrable_max_add_const hx₀_int t)
          ((integrable_max_add_const hk_int t).add (integrable_const d)) fun ξ ↦ by
            have hm := abs_max_zero_sub_le (F (x₀, ξ) + t) (F (xSeq k, ξ) + t)
            have heq : (F (x₀, ξ) + t) - (F (xSeq k, ξ) + t) =
                (xSeq k 0 - x₀ 0) + (xSeq k 1 - x₀ 1) := by dsimp only [F]; ring
            rw [heq] at hm; dsimp only [d]; linarith [(abs_le.mp hm).2]
      have hmul := mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hα.1.le)
      have hcs : tailCVaR (uniformUnitInterval : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) α
          (fun ξ ↦ F (x₀, ξ)) ≤ α⁻¹ * ∫ ξ, max (F (x₀, ξ) + t) 0 ∂μ - t := by
        rw [tailCVaR_apply]
        exact csInf_le (bddBelow_range_tailCVaR_obj _ hα hx₀_int) ⟨t, rfl⟩
      linarith [ht, hk_mem.2]
  have hOpt : (rcpOptimizers X c uniformUnitInterval α F).Nonempty := by
    have hcomp_feas : IsCompact (rcpFeasibleSet X uniformUnitInterval α F) :=
      hX_comp.of_isClosed_subset hclosed_feas (fun _ hx ↦ (mem_rcpFeasibleSet_iff.mp hx).1)
    obtain ⟨x₀, hx₀_X, hx₀_lt⟩ := hSlater
    have hne_feas : (rcpFeasibleSet X uniformUnitInterval α F).Nonempty :=
      ⟨x₀, mem_rcpFeasibleSet_iff.mpr ⟨hx₀_X, hx₀_lt.le⟩⟩
    obtain ⟨xStar, hxStar_mem, hxStar_min⟩ := hcomp_feas.exists_isMinOn hne_feas
      (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ c x)
      (continuous_const.inner continuous_id).continuousOn
    exact ⟨xStar, mem_rcpOptimizers_iff.mpr ⟨hxStar_mem, fun y hy ↦ hxStar_min hy⟩⟩
  obtain ⟨β, ε, hFS⟩ := exists_isFiniteSampleGuarantee_uniformUnitInterval
  refine ⟨hX_closed, hX_comp, hX_conv, hα, hReg, hSlater, hOpt, β, ε, hFS, ?_⟩
  obtain ⟨xStar, hxStar⟩ := hOpt
  have hrcp_val : rcpOptimalValue X c uniformUnitInterval α F =
      ((rcpOptimalValueReal X c uniformUnitInterval α F : ℝ) : EReal) := by
    rw [rcpOptimalValue_eq_coe_of_mem_rcpOptimizers hxStar,
      rcpOptimalValueReal_eq_of_mem_rcpOptimizers hxStar]
  have hX_bdd_img : BddBelow ((fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ c x) '' X) :=
    (hX_comp.image (continuous_const.inner continuous_id)).bddBelow
  have hsub :
      {ω : ℕ → Set.Icc (0 : ℝ) 1 |
        (∀ᶠ N : ℕ+ in atTop,
          (drrcpFeasibleSet X N (samplePrefix N ω) (ε N) α F).Nonempty ∧
            rcpOptimalValueReal X c uniformUnitInterval α F ≤
              drrcpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F) ∧
        Tendsto (fun N : ℕ+ ↦ drrcpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F)
          atTop (𝓝 (rcpOptimalValueReal X c uniformUnitInterval α F))} ⊆
      {ω : ℕ → Set.Icc (0 : ℝ) 1 |
        (∀ᶠ N : ℕ+ in atTop,
          rcpOptimalValue X c uniformUnitInterval α F ≤
            drrcpOptimalValue X c N (samplePrefix N ω) (ε N) α F) ∧
        Tendsto (fun N : ℕ+ ↦ drrcpOptimalValue X c N (samplePrefix N ω) (ε N) α F)
          atTop (𝓝 (rcpOptimalValue X c uniformUnitInterval α F)) ∧
        Tendsto (fun N : ℕ+ ↦ drrcpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F)
          atTop (𝓝 (rcpOptimalValueReal X c uniformUnitInterval α F))} := by
    rintro ω ⟨h1, h2⟩
    have hev_eq : ∀ᶠ N : ℕ+ in atTop,
        ((drrcpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F : ℝ) : EReal) =
          drrcpOptimalValue X c N (samplePrefix N ω) (ε N) α F :=
      h1.mono fun N hN ↦ (drrcpOptimalValue_eq_coe_drrcpOptimalValueReal hN.1
        (hX_bdd_img.mono (Set.image_mono fun _ hx ↦ (mem_drrcpFeasibleSet_iff.mp hx).1))).symm
    refine ⟨?_, ?_, h2⟩
    · filter_upwards [h1, hev_eq] with N hN heq
      rw [hrcp_val, ← heq]
      exact EReal.coe_le_coe_iff.mpr hN.2
    · have hlim_coe : Tendsto (fun N : ℕ+ ↦
          ((drrcpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F : ℝ) : EReal))
          atTop (𝓝 ((rcpOptimalValueReal X c uniformUnitInterval α F : ℝ) : EReal)) := by
        refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
        · induction a using EReal.rec with
          | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
          | coe a =>
            filter_upwards [h2 (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mp ha))] with N hN
            exact EReal.coe_lt_coe_iff.mpr hN
          | top => exact False.elim (not_top_lt ha)
        · induction b using EReal.rec with
          | bot => exact False.elim (not_lt_bot hb)
          | coe b =>
            filter_upwards [h2 (Iio_mem_nhds (EReal.coe_lt_coe_iff.mp hb))] with N hN
            exact EReal.coe_lt_coe_iff.mpr hN
          | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
      rw [hrcp_val]
      exact hlim_coe.congr' hev_eq
  exact le_antisymm prob_le_one
    ((asymptotic_consistency_drrcp_real c hα hReg hSlater hFS ⟨xStar, hxStar⟩).symm.trans_le
      (measure_mono hsub))

end CounterexampleAndWitness

end Papers.arxiv_2012_08850
