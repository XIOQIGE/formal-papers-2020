module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitra C. Antonopoulou, Marina Bitsaki, and Georgia Karali, "The multi-dimensional Stochastic
Stefan Financial Model for a portfolio of assets", arXiv:2012.13432 (v1),
https://arxiv.org/abs/2012.13432v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.CorrelatedOpenIto
public import Papers.arxiv_2012_13432.SphericalReynolds

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Stochastic Moving-Boundary Reynolds Transport and Multi-Sphere Exterior Itô–Stefan Balance

Stochastic moving-ball and moving-exterior Itô–Reynolds transport in `ℝ³`, genuine counterexamples
to the literal mixed-derivative boundary formulas for deterministic time, and the multi-sphere
exterior Itô–Stefan drift balance from Dimitra C. Antonopoulou, Marina Bitsaki, and
Georgia Karali, *The multi-dimensional Stochastic Stefan Financial Model for a portfolio of
assets* (`arXiv:2012.13432v1`), under standard Lean axioms.

## Source correspondence and errata

* Appendix Lemma 5.1 (, `\eqref{formito2}`): `ito_moving_ball_correlated`,
  `ito_moving_ball_spacetime`, `lemma51_formito2_counterexample`,
  `lemma51_formito2_semimartingale_counterexample`.
* Appendix Lemma 5.2 (, `\eqref{formito}`): `ito_moving_exterior_correlated`,
  `ito_moving_exterior_spacetime`, `lemma52_formito_counterexample`.
* Section 4.3 (`\eqref{fineq}`–`\eqref{fineq11}`): `setIntegral_compl_solidPhase_eq_sub_sum`,
  `setIntegral_sphere_eq_four_pi_mul_of_eq_inv`, `ito_moving_compl_solidPhase_spacetime`,
  `fineq_exterior_stefan_drift_identity`.
* Errata: `\eqref{formito2}` and `\eqref{formito}` retain `± Ṙ(t) ∫_{∂B(R(t))} u_t(s, t) ds` for
  deterministic time `t` and write `(Ṙ(t))²` for `σ_R(t)²`.
-/

public section
noncomputable section

namespace Papers.arxiv_2012_13432

open Filter Function InnerProductSpace Laplacian MeasureTheory Measure Metric Module
  ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

private lemma volumeReal_ball (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball c r) =
      r ^ 3 * (Real.pi * 4 / 3) := by
  simp only [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow]
  rw [ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]

private lemma continuous_space_slice {n : WithTop ℕ∞} {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : ContDiff ℝ n (Function.uncurry u)) (t : ℝ) : Continuous fun x ↦ u x t :=
  hu.continuous.comp (continuous_id.prodMk continuous_const)

private lemma contDiff_space_slice_one {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) : ContDiff ℝ 1 fun x ↦ u x t :=
  (hu.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_uncurry_deriv_time {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    ContDiff ℝ 1 (Function.uncurry fun x t ↦ deriv (u x) t) := by
  rw [show (Function.uncurry fun x t ↦ deriv (u x) t) = fun p ↦
      fderiv ℝ (Function.uncurry u) p (0, 1) from by
    ext ⟨x, t⟩; exact (((hu.of_le one_le_two).differentiable one_ne_zero (x, t)).hasFDerivAt
      |>.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))).deriv]
  exact (hu.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

private lemma contDiffOn_partial_fst {F : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)} {n : ℕ} (hV : IsOpen V)
    (hF : ContDiffOn ℝ (n + 1) F V) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ deriv (fun r ↦ F (r, p.2)) p.1) V := by
  refine ((hF.fderivWithin hV.uniqueDiffOn (m := n) (by norm_cast)).clm_apply
    (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun p hp ↦ ?_
  rw [fderivWithin_of_isOpen hV hp]
  exact (((hF.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hp)).hasFDerivAt
    |>.comp_hasDerivAt p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

private lemma measurable_indicator_pos {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ioi 0 ×ˢ Set.univ)) :
    Measurable ((Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)).indicator g) := by
  classical
  have hV : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  refine measurable_of_isOpen fun U hU ↦ ?_
  rw [show (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)).indicator g ⁻¹' U =
      ((Set.Ioi 0 ×ˢ Set.univ) ∩ g ⁻¹' U) ∪
        (if (0 : ℝ) ∈ U then (Set.Ioi 0 ×ˢ Set.univ)ᶜ else ∅) by
    ext p; by_cases hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) <;>
      by_cases h0 : (0 : ℝ) ∈ U <;> simp [hp, h0]]
  split_ifs <;> exact (hg.isOpen_inter_preimage hV hU).measurableSet.union
    (by first | exact hV.isClosed_compl.measurableSet | exact .empty)

private lemma measurable_sphereIntegral (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u)) :
    Measurable fun p : ℝ × ℝ ↦ ∫ y in Metric.sphere c p.1, u y p.2 ∂μHE[2] := by
  let V : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.univ
  rw [show (fun p : ℝ × ℝ ↦ ∫ y in Metric.sphere c p.1, u y p.2 ∂μHE[2]) =
      V.indicator (fun p ↦ deriv (fun ρ ↦ ballSpaceTimeIntegral c u (ρ, p.2)) p.1) +
      (({0} : Set ℝ) ×ˢ .univ).indicator fun p : ℝ × ℝ ↦
        ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).real {c}) * u c p.2 from by
    ext ⟨r, t⟩; rcases lt_trichotomy r 0 with hr | rfl | hr
    · simp [V, hr.not_gt, hr.ne, Metric.sphere_eq_empty_of_neg hr]
    · simp [V, Metric.sphere_zero, Measure.real]
    · rw [Pi.add_apply, indicator_of_mem (show (r, t) ∈ V from ⟨hr, trivial⟩),
        indicator_of_notMem (by simp [hr.ne']), add_zero,
        deriv_fst_ballSpaceTimeIntegral c t (continuous_space_slice hu t) hr]]
  exact (measurable_indicator_pos (contDiffOn_partial_fst (n := 0) (isOpen_Ioi.prod isOpen_univ)
      (by simpa using contDiffOn_ballSpaceTimeIntegral c hu)).continuousOn).add
    ((continuous_const.mul (hu.continuous.comp
      (continuous_const.prodMk continuous_snd))).measurable.indicator
      ((measurableSet_singleton 0).prod .univ))

private lemma measurable_ballTimeDerivIntegral (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    Measurable fun p : ℝ × ℝ ↦ ∫ x in Metric.ball c p.1, deriv (u x) p.2 := by
  rw [show (fun p : ℝ × ℝ ↦ ∫ x in Metric.ball c p.1, deriv (u x) p.2) =
      (Set.Ioi (0 : ℝ) ×ˢ .univ).indicator (ballSpaceTimeIntegral c fun x t ↦ deriv (u x) t)
      from by
    ext ⟨r, t⟩; by_cases hr : 0 < r
    · simp [indicator_of_mem (show (r, t) ∈ Set.Ioi 0 ×ˢ Set.univ from ⟨hr, trivial⟩)]
    · rw [indicator_of_notMem (fun h : (r, t) ∈ Set.Ioi 0 ×ˢ Set.univ ↦ hr h.1),
        ← ballSpaceTimeIntegral_apply c (fun x τ ↦ deriv (u x) τ) r t,
        ballSpaceTimeIntegral_of_nonpos c _ (not_lt.mp hr) t]]
  exact measurable_indicator_pos
    (contDiffOn_ballSpaceTimeIntegral c (contDiff_uncurry_deriv_time hu)).continuousOn

private lemma measurable_exteriorTimeDerivIntegral (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hsupp : ∃ M, ∀ x t, M ≤ ‖x - c‖ → u x t = 0) :
    Measurable fun p : ℝ × ℝ ↦ ∫ x in (Metric.ball c p.1)ᶜ, deriv (u x) p.2 := by
  obtain ⟨M, hM⟩ := hsupp; let R₀ : ℝ := max M 0 + 1
  have hm := measurable_ballTimeDerivIntegral c hu
  rw [show (fun p : ℝ × ℝ ↦ ∫ x in (Metric.ball c p.1)ᶜ, deriv (u x) p.2) = fun p ↦
      (∫ x in Metric.ball c R₀, deriv (u x) p.2) -
        ∫ x in Metric.ball c p.1, deriv (u x) p.2 from by
    ext ⟨r, t⟩
    have hM_du x (hx : R₀ ≤ ‖x - c‖) : deriv (u x) t = 0 := by
      simp [show u x = 0 by ext s; exact hM x s (by linarith [le_max_left M 0])]
    have hint := (continuous_space_slice (contDiff_uncurry_deriv_time hu) t)
      |>.integrable_of_hasCompactSupport (μ := volume)
        (.of_support_subset_isCompact (isCompact_closedBall c R₀) fun x hx ↦ by
          rw [mem_closedBall, dist_eq_norm]; by_contra h; exact hx (hM_du x (by linarith)))
    have htot := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) fun x hx ↦ hM_du x
      (by rw [mem_ball, dist_eq_norm, not_lt] at hx; exact hx)
    linarith [integral_add_compl (s := Metric.ball c r) measurableSet_ball hint, htot]]
  exact (hm.comp (measurable_const.prodMk measurable_snd)).sub hm

private lemma isStronglyPredictable_indicator_Iic_mul {X Y σ : ℝ≥0 → Ω → ℝ} {g : ℝ × ℝ → ℝ}
    (T : ℝ≥0) (hg : Measurable g) (hX : IsStronglyPredictable ℱ X)
    (hY : IsStronglyPredictable ℱ Y) (hσ : IsStronglyPredictable ℱ σ) :
    IsStronglyPredictable ℱ fun s ω ↦
      (Set.Iic T).indicator (fun _ ↦ g (X s ω, Y s ω) * σ s ω) s := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; change StronglyMeasurable[ℱ.predictable] _
  rw [show Function.uncurry (fun s ω ↦ (Set.Iic T).indicator
        (fun _ ↦ g (X s ω, Y s ω) * σ s ω) s) = ((Set.Iic T : Set ℝ≥0) ×ˢ .univ).indicator
        fun p : ℝ≥0 × Ω ↦ g (X p.1 p.2, Y p.1 p.2) * σ p.1 p.2 by
    ext ⟨s, _⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, hs]]
  exact ((hg.comp (hX.measurable.prodMk hY.measurable)).stronglyMeasurable.mul hσ).indicator
    ((show (Set.Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) = ({0} ×ˢ .univ) ∪ (Set.Ioc 0 T ×ˢ .univ)
      from by ext ⟨s, _⟩; simp only [mem_prod, mem_Iic, mem_univ, and_true, mem_union,
        mem_singleton_iff, mem_Ioc]; exact ⟨fun h ↦ (zero_le.eq_or_lt).imp Eq.symm (⟨·, h⟩),
        fun h ↦ h.elim (· ▸ zero_le) And.right⟩) ▸ (measurableSet_predictable_singleton_bot_prod
        .univ).union (measurableSet_predictable_Ioc_prod 0 T .univ))

private lemma const_add_mul_time_ito (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) (T : ℝ≥0) (a b : ℝ) :
    IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ a + b * (s : ℝ)) ∧
      LocallyBrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) ∧
      (∀ᵐ _ ∂P, IntegrableOn (fun _ : ℝ≥0 ↦ b) (Set.Iic T) nnvolume) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, a + b * (t : ℝ) = (a + b * (0 : ℝ)) +
        hW.localItoIntegral 0 t ω + ∫ _ in Set.Iic t, b ∂nnvolume) := by
  refine ⟨(show StronglyAdapted ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ a + b * (s : ℝ)) from
      fun _ ↦ stronglyMeasurable_const).isStronglyPredictable_of_continuous fun _ ↦
        continuous_const.add (continuous_const.mul NNReal.continuous_coe),
    locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const,
    .of_forall fun _ ↦ integrableOn_const (by simp [nnvolume_Iic]), ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t _
  rw [h0 t]; simp [Measure.real, nnvolume_Iic, mul_comm]

private lemma ito_correlated_pos_congr (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) {F g₁ g₂ : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Set.Ioi 0 ×ˢ Set.univ)) (hg₁_meas : Measurable g₁)
    (hg₂_meas : Measurable g₂) (hg₁_eq : ∀ y > 0, ∀ z : ℝ, deriv (fun ρ ↦ F (ρ, z)) y = g₁ (y, z))
    (hg₂_eq : ∀ y > 0, ∀ z : ℝ, deriv (fun τ ↦ F (y, τ)) z = g₂ (y, z))
    {T : ℝ≥0} {R Y σR σY bR bY : ℝ≥0 → Ω → ℝ} (hR_pred : IsStronglyPredictable ℱ R)
    (hR_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ R t ω) (hY_pred : IsStronglyPredictable ℱ Y)
    (hY_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) (hR_pos : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < R t ω)
    (hσR : LocallyBrownianIntegrable ℱ P σR) (hσY : LocallyBrownianIntegrable ℱ P σY)
    (hbR : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bR s ω) (Set.Iic T) nnvolume)
    (hbY : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bY s ω) (Set.Iic T) nnvolume)
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ T,
      R t ω = R 0 ω + hW.localItoIntegral σR t ω + ∫ s in Set.Iic t, bR s ω ∂nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + hW.localItoIntegral σY t ω + ∫ s in Set.Iic t, bY s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (R t ω, Y t ω) - F (R 0 ω, Y 0 ω) =
      hW.localItoIntegral (fun s ω' ↦ (Set.Iic T).indicator (fun _ ↦
        g₁ (R s ω', Y s ω') * σR s ω' + g₂ (R s ω', Y s ω') * σY s ω') s) t ω +
      ∫ s in Set.Iic t, (g₁ (R s ω, Y s ω) * bR s ω + g₂ (R s ω, Y s ω) * bY s ω +
        (1 / 2) * deriv (fun ρ ↦ deriv (fun ρ' ↦ F (ρ', Y s ω)) ρ) (R s ω) * (σR s ω) ^ 2 +
        (1 / 2) * deriv (fun τ ↦ deriv (fun τ' ↦ F (R s ω, τ')) τ) (Y s ω) * (σY s ω) ^ 2 +
        deriv (fun τ ↦ deriv (fun ρ ↦ F (ρ, τ)) (R s ω)) (Y s ω) *
          (σR s ω * σY s ω)) ∂nnvolume := by
  have hV : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hmem : ∀ᵐ ω ∂P, ∀ t ≤ T, (R t ω, Y t ω) ∈ Set.Ioi 0 ×ˢ Set.univ :=
    hR_pos.mono fun _ hω t ht ↦ ⟨hω t ht, trivial⟩
  have hH₀ := (locallyBrownianIntegrable_partial_fst_comp_mul_on hV hF
    (fun t ↦ (hR_pred.stronglyAdapted t).measurable) hR_cont
    (fun t ↦ (hY_pred.stronglyAdapted t).measurable) hY_cont hmem hσR).add
    (locallyBrownianIntegrable_partial_snd_comp_mul_on hV hF
      (fun t ↦ (hR_pred.stronglyAdapted t).measurable) hR_cont
      (fun t ↦ (hY_pred.stronglyAdapted t).measurable) hY_cont hmem hσY)
  have hG_pred := (isStronglyPredictable_indicator_Iic_mul T hg₁_meas hR_pred hY_pred
    hσR.isStronglyPredictable).add (isStronglyPredictable_indicator_Iic_mul T hg₂_meas hR_pred
      hY_pred hσY.isStronglyPredictable)
  have hsum {a b : ℝ≥0 → Ω → ℝ} : (fun s ω' ↦ (Set.Iic T).indicator (fun _ ↦ a s ω') s +
      (Set.Iic T).indicator (fun _ ↦ b s ω') s) =
      fun s ω' ↦ (Set.Iic T).indicator (fun _ ↦ a s ω' + b s ω') s := by
    ext s _; by_cases hs : s ≤ T <;> simp [hs]
  rw [hsum] at hH₀ hG_pred
  have hae : ∀ᵐ ω' ∂P, ∀ s : ℝ≥0, (Set.Iic T).indicator (fun _ ↦
        (Set.Ioi 0 ×ˢ Set.univ).indicator (fun p : ℝ × ℝ ↦ deriv (fun ρ ↦ F (ρ, p.2)) p.1)
          (predictableLeftSample R s ω', predictableLeftSample Y s ω') * σR s ω' +
        (Set.Ioi 0 ×ˢ Set.univ).indicator (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ F (p.1, τ)) p.2)
          (predictableLeftSample R s ω', predictableLeftSample Y s ω') * σY s ω') s =
      (Set.Iic T).indicator (fun _ ↦
        g₁ (R s ω', Y s ω') * σR s ω' + g₂ (R s ω', Y s ω') * σY s ω') s := by
    filter_upwards [hR_cont, hY_cont, hR_pos] with ω' hcR hcY hpos s
    rw [predictableLeftSample_eq_of_continuous hcR s, predictableLeftSample_eq_of_continuous hcY s]
    by_cases hs : s ≤ T
    · have hp : (R s ω', Y s ω') ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) := ⟨hpos s hs, trivial⟩
      simp only [show s ∈ Set.Iic T from hs, hp, indicator_of_mem,
        hg₁_eq (R s ω') (hpos s hs) (Y s ω'), hg₂_eq (R s ω') (hpos s hs) (Y s ω')]
    · simp [hs]
  filter_upwards [hW.ito_formula_contDiffOn_correlated hc hV hF
      (fun t ↦ (hR_pred.stronglyAdapted t).measurable) hR_cont
      (fun t ↦ (hY_pred.stronglyAdapted t).measurable) hY_cont hmem hσR hσY hbR hbY hR hY,
    hW.localItoIntegral_congr_indist hc hH₀ hG_pred fun _ ↦ hae.mono fun _ h ↦ .of_forall h,
    hR_pos] with ω hito heq hpos t ht
  rw [hito t ht, heq t]
  exact congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by
    rw [hg₁_eq (R s ω) (hpos s (hs.trans ht)) (Y s ω),
      hg₂_eq (R s ω) (hpos s (hs.trans ht)) (Y s ω)])

private lemma locallyBrownianIntegrable_finset_sum {ι : Type*} (s : Finset ι)
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (H i)) :
    LocallyBrownianIntegrable ℱ P fun t ω ↦ ∑ i ∈ s, H i t ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P)
      (ξ := fun _ ↦ (0 : ℝ))).mpr stronglyMeasurable_const
  | @insert a s' ha ih =>
    simpa [Finset.sum_insert ha] using (hH a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))

private lemma localItoIntegral_finset_sum_indist {ι : Type*}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (s : Finset ι) {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (H i)) :
    hW.localItoIntegral (fun t ω ↦ ∑ i ∈ s, H i t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ i ∈ s, hW.localItoIntegral (H i) t ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact hW.localItoIntegral_zero_indist hc
  | @insert a s' ha ih =>
    have hsH := fun i (hi : i ∈ s') ↦ hH i (Finset.mem_insert_of_mem hi)
    rw [show (fun t ω ↦ ∑ i ∈ insert a s', H i t ω) = H a + fun t ω ↦ ∑ i ∈ s', H i t ω by
      ext; simp [Finset.sum_insert ha]]
    filter_upwards [hW.localItoIntegral_add_indist hc (hH a (Finset.mem_insert_self a s'))
      (locallyBrownianIntegrable_finset_sum s' hsH), ih hsH] with ω hadd hih t
    simp [hadd t, hih t, Finset.sum_insert ha]

/-! ### Moving-Ball Stochastic Reynolds Transport and Discrepancy Witnesses -/

/-- **Correlated moving-ball Itô–Wentzell–Reynolds transport in `ℝ³`** for
`∫_{B(c, R_t)} u(x, Y_t)`, with cross-variation `σR_s * σY_s * ∫_{∂B(c, R_s)} ∂_y u(z, Y_s)`. -/
theorem ito_moving_ball_correlated (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u)) {T : ℝ≥0}
    {R Y σR σY bR bY : ℝ≥0 → Ω → ℝ} (hR_pred : IsStronglyPredictable ℱ R)
    (hR_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ R t ω) (hY_pred : IsStronglyPredictable ℱ Y)
    (hY_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) (hR_pos : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < R t ω)
    (hσR : LocallyBrownianIntegrable ℱ P σR) (hσY : LocallyBrownianIntegrable ℱ P σY)
    (hbR : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bR s ω) (Set.Iic T) nnvolume)
    (hbY : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bY s ω) (Set.Iic T) nnvolume)
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ T,
      R t ω = R 0 ω + hW.localItoIntegral σR t ω + ∫ s in Set.Iic t, bR s ω ∂nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + hW.localItoIntegral σY t ω + ∫ s in Set.Iic t, bY s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      (∫ x in Metric.ball c (R t ω), u x (Y t ω)) - (∫ x in Metric.ball c (R 0 ω), u x (Y 0 ω)) =
      hW.localItoIntegral (fun s ω' ↦ (Set.Iic T).indicator (fun _ ↦
        (∫ y in Metric.sphere c (R s ω'), u y (Y s ω') ∂μHE[2]) * σR s ω' +
        (∫ x in Metric.ball c (R s ω'), deriv (u x) (Y s ω')) * σY s ω') s) t ω +
      ∫ s in Set.Iic t, (bR s ω * (∫ y in Metric.sphere c (R s ω), u y (Y s ω) ∂μHE[2]) +
        bY s ω * (∫ x in Metric.ball c (R s ω), deriv (u x) (Y s ω)) +
        (σR s ω) ^ 2 / 2 * ((2 / R s ω) * (∫ y in Metric.sphere c (R s ω), u y (Y s ω) ∂μHE[2]) +
          ∫ y in Metric.sphere c (R s ω),
            ⟪∇ (fun x ↦ u x (Y s ω)) y, sphereOutwardNormal c y⟫_ℝ ∂μHE[2]) +
        (σY s ω) ^ 2 / 2 * (∫ x in Metric.ball c (R s ω), deriv (deriv (u x)) (Y s ω)) +
        σR s ω * σY s ω *
          ∫ y in Metric.sphere c (R s ω), deriv (u y) (Y s ω) ∂μHE[2]) ∂nnvolume := by
  filter_upwards [ito_correlated_pos_congr hW hc (contDiffOn_ballSpaceTimeIntegral c hu)
    (measurable_sphereIntegral c (hu.of_le one_le_two)) (measurable_ballTimeDerivIntegral c hu)
    (fun y hy z ↦ deriv_fst_ballSpaceTimeIntegral c z (continuous_space_slice hu z) hy)
    (fun y _ z ↦ deriv_snd_ballSpaceTimeIntegral c (hu.of_le one_le_two) y z)
    hR_pred hR_cont hY_pred hY_cont hR_pos hσR hσY hbR hbY hR hY, hR_pos] with ω hito hpos t ht
  rw [← ballSpaceTimeIntegral_apply, ← ballSpaceTimeIntegral_apply]
  refine (hito t ht).trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_))
  rw [iterated_deriv_fst_ballSpaceTimeIntegral c (Y s ω) (contDiff_space_slice_one hu (Y s ω))
      (hpos s (hs.trans ht)), iterated_deriv_snd_ballSpaceTimeIntegral c hu (R s ω) (Y s ω),
    mixed_deriv_ballSpaceTimeIntegral c (hu.of_le one_le_two) (hpos s (hs.trans ht)) (Y s ω)]; ring

/-- **Space-time moving-ball Itô–Reynolds transport in `ℝ³`** on `Metric.ball c (R t ω)`, with
spherical stochastic integrand, radial curvature-flux drift, and zero mixed time-radius term. -/
theorem ito_moving_ball_spacetime (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    {T : ℝ≥0} {R σR bR : ℝ≥0 → Ω → ℝ} (hR_pred : IsStronglyPredictable ℱ R)
    (hR_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ R t ω) (hR_pos : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < R t ω)
    (hσR : LocallyBrownianIntegrable ℱ P σR)
    (hbR : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bR s ω) (Set.Iic T) nnvolume)
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ T,
      R t ω = R 0 ω + hW.localItoIntegral σR t ω + ∫ s in Set.Iic t, bR s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      (∫ x in Metric.ball c (R t ω), u x (t : ℝ)) - (∫ x in Metric.ball c (R 0 ω), u x 0) =
      hW.localItoIntegral (fun s ω' ↦ (Set.Iic T).indicator (fun _ ↦
        (∫ y in Metric.sphere c (R s ω'), u y (s : ℝ) ∂μHE[2]) * σR s ω') s) t ω +
      ∫ s in Set.Iic t, ((∫ x in Metric.ball c (R s ω), deriv (u x) (s : ℝ)) +
        bR s ω * (∫ y in Metric.sphere c (R s ω), u y (s : ℝ) ∂μHE[2]) +
        (σR s ω) ^ 2 / 2 * ((2 / R s ω) * (∫ y in Metric.sphere c (R s ω), u y (s : ℝ) ∂μHE[2]) +
          ∫ y in Metric.sphere c (R s ω),
            ⟪∇ (fun x ↦ u x (s : ℝ)) y, sphereOutwardNormal c y⟫_ℝ ∂μHE[2])) ∂nnvolume := by
  obtain ⟨hYp, hσ0, hb1, hY⟩ := const_add_mul_time_ito hW hc T 0 1
  simp only [zero_add, one_mul, mul_zero] at hYp hY
  filter_upwards [ito_moving_ball_correlated hW hc c hu hR_pred hR_cont hYp
    (.of_forall fun _ ↦ NNReal.continuous_coe) hR_pos hσR hσ0 hbR hb1 hR
    (hY.mono fun _ h t ht ↦ by simp only [NNReal.coe_zero, zero_add]; exact h t ht)]
    with ω hito t ht
  have h1 := hito t ht; simp only [NNReal.coe_zero, Pi.zero_apply, mul_zero, add_zero] at h1
  exact h1.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by ring))

/-- **Counterexample to the literal moving-ball formula at `t = 0`** (`u(x, t) = t`,
`R(t) = 1 + t`). -/
theorem lemma51_formito2_counterexample (c : EuclideanSpace ℝ (Fin 3)) :
    let u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ t ↦ t
    let R : ℝ → ℝ := fun t ↦ 1 + t
    let literalRHS : ℝ := (∫ x in Metric.ball c (R 0), deriv (u x) 0) +
      1 * (1 + 1 / R 0) * (∫ s in Metric.sphere c (R 0), u s 0 ∂μHE[2]) +
      1 ^ 2 / 2 * (∫ s in Metric.sphere c (R 0),
        ⟪∇ (fun x ↦ u x 0) s, sphereOutwardNormal c s⟫_ℝ ∂μHE[2]) +
      1 * ∫ s in Metric.sphere c (R 0), deriv (u s) 0 ∂μHE[2]
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u) ∧ 0 < R 0 ∧ HasDerivAt R 1 0 ∧
      HasDerivAt (fun τ ↦ ∫ x in Metric.ball c (R τ), u x τ) (4 / 3 * Real.pi) 0 ∧
      literalRHS = 4 / 3 * Real.pi + 4 * Real.pi ∧ literalRHS ≠ 4 / 3 * Real.pi := by
  intro u R literalRHS; have hdu : ∀ x, deriv (u x) 0 = 1 := fun _ ↦ deriv_id 0
  have hball : ∫ x in Metric.ball c (R 0), deriv (u x) 0 = 4 / 3 * Real.pi := by
    simp only [hdu, R, add_zero, setIntegral_const, smul_eq_mul, mul_one,
      volumeReal_ball c zero_le_one]; ring
  have hu0 : ∫ s in Metric.sphere c (R 0), u s 0 ∂μHE[2] = 0 := by simp [u]
  have hRd : HasDerivAt R 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add 1
  have hlit : literalRHS = 4 / 3 * Real.pi + 4 * Real.pi := by
    dsimp only [literalRHS]
    rw [hball, hu0, show ∫ s in Metric.sphere c (R 0), deriv (u s) 0 ∂μHE[2] = 4 * Real.pi by
      simp [hdu, R, measureReal_sphere_fin_three c zero_lt_one]]; simp [u, gradient]
  refine ⟨contDiff_snd, by simp [R], hRd, ?_, hlit, by rw [hlit]; linarith [Real.pi_pos]⟩
  have hd := hasDerivAt_moving_ball_integral c (u := u)
    (contDiff_snd : ContDiff ℝ 1 (Prod.snd : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)) (by simp [R]) hRd
  rwa [hball, hu0, mul_zero, add_zero] at hd

/-- **Integrated semimartingale disproof of the literal moving-ball formula on `[0, T]`**
(`T > 0`) for `R t ω = 1 + t` (`σR = 0`, `bR = 1`) and `u(x, t) = t`. -/
theorem lemma51_formito2_semimartingale_counterexample (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) (c : EuclideanSpace ℝ (Fin 3))
    {T : ℝ≥0} (hT : 0 < T) :
    let u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ t ↦ t
    let R : ℝ≥0 → Ω → ℝ := fun t _ ↦ 1 + (t : ℝ)
    IsStronglyPredictable ℱ R ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, 0 < R t ω) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T,
        R t ω = R 0 ω + hW.localItoIntegral 0 t ω + ∫ _ in Set.Iic t, (1 : ℝ) ∂nnvolume) ∧
      ¬ (∀ᵐ ω ∂P, ∀ t ≤ T,
        (∫ x in Metric.ball c (R t ω), u x (t : ℝ)) - (∫ x in Metric.ball c (R 0 ω), u x 0) =
        hW.localItoIntegral 0 t ω + ∫ s in Set.Iic t,
          ((∫ x in Metric.ball c (R s ω), deriv (u x) (s : ℝ)) +
           1 * (1 + 1 / R s ω) * (∫ y in Metric.sphere c (R s ω), u y (s : ℝ) ∂μHE[2]) +
           1 ^ 2 / 2 * (∫ y in Metric.sphere c (R s ω),
             ⟪∇ (fun x ↦ u x (s : ℝ)) y, sphereOutwardNormal c y⟫_ℝ ∂μHE[2]) +
           1 * ∫ y in Metric.sphere c (R s ω), deriv (u y) (s : ℝ) ∂μHE[2]) ∂nnvolume) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure; intro u R
  obtain ⟨hR_pred, hσ0, hb1, hR0⟩ := const_add_mul_time_ito hW hc T 1 1
  simp only [one_mul] at hR_pred
  have hR_semi : ∀ᵐ ω ∂P, ∀ t ≤ T,
      R t ω = R 0 ω + hW.localItoIntegral 0 t ω + ∫ _ in Set.Iic t, (1 : ℝ) ∂nnvolume :=
    hR0.mono fun _ h t ht ↦ by dsimp [R]; linarith [h t ht]
  have hR_pos : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < R t ω := .of_forall fun _ _ _ ↦ by dsimp [R]; positivity
  refine ⟨hR_pred, hR_pos, hR_semi, fun hbad ↦ ?_⟩
  obtain ⟨ω, ⟨ht_eq, hb_eq⟩, hz⟩ := ((ito_moving_ball_spacetime hW hc c (u := u)
    (contDiff_snd : ContDiff ℝ 2 (Prod.snd : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)) hR_pred
    (.of_forall fun _ ↦ continuous_const.add NNReal.continuous_coe) hR_pos hσ0 hb1 hR_semi
    |>.and hbad).and (hW.localItoIntegral_zero_indist hc)).exists
  have h1 := ht_eq T le_rfl; have h2 := hb_eq T le_rfl
  rw [show (fun (s : ℝ≥0) (ω' : Ω) ↦ (Set.Iic T).indicator (fun _ ↦
    (∫ y in Metric.sphere c (R s ω'), u y (s : ℝ) ∂μHE[2]) * (0 : ℝ≥0 → Ω → ℝ) s ω') s) = 0 by
      ext; simp, hz T] at h1
  rw [hz T] at h2; simp only [Pi.zero_apply, zero_add] at h1 h2
  let f₁ : ℝ≥0 → ℝ := fun s ↦
    (1 + (s : ℝ)) ^ 3 * (Real.pi * 4 / 3) + 4 * Real.pi * (s : ℝ) * (1 + (s : ℝ)) ^ 2
  let f₂ : ℝ≥0 → ℝ := fun s ↦ 4 * Real.pi * ((s : ℝ) * (1 + (s : ℝ)) + (1 + (s : ℝ)) ^ 2)
  have hK : IsCompact (Set.Iic T) := (Set.Icc_bot (a := T)) ▸ isCompact_Icc
  have hf₂ : IntegrableOn f₂ (Set.Iic T) nnvolume :=
    (Continuous.continuousOn (by dsimp [f₂]; fun_prop)).integrableOn_compact hK
  have hdu x (s : ℝ≥0) : deriv (u x) (s : ℝ) = 1 := deriv_id (s : ℝ)
  rw [setIntegral_congr_fun measurableSet_Iic (g := f₁) fun s _ ↦ by
      have hRp : 0 < 1 + (s : ℝ) := by positivity
      simp only [hdu]; dsimp only [R, u, f₁]; simp only [setIntegral_const, smul_eq_mul, mul_one,
        volumeReal_ball c hRp.le, measureReal_sphere_fin_three c hRp]; ring] at h1
  rw [setIntegral_congr_fun measurableSet_Iic (g := fun s ↦ f₁ s + f₂ s) fun s _ ↦ by
      have hRp : 0 < 1 + (s : ℝ) := by positivity
      simp only [hdu, show ∀ y, ∇ (fun x ↦ u x (s : ℝ)) y = 0 by simp [u, gradient],
        inner_zero_left, integral_zero, mul_zero, add_zero]
      dsimp only [R, u, f₁, f₂]; simp only [setIntegral_const, smul_eq_mul, mul_one,
        volumeReal_ball c hRp.le, measureReal_sphere_fin_three c hRp]
      have : (1 : ℝ) + (s : ℝ) ≠ 0 := hRp.ne'; field_simp; ring,
    integral_add ((Continuous.continuousOn (by dsimp [f₁]; fun_prop)).integrableOn_compact hK)
      hf₂, h1] at h2
  have hmono := setIntegral_mono_on (integrableOn_const (by simp [nnvolume_Iic]) :
      IntegrableOn (fun _ : ℝ≥0 ↦ 4 * Real.pi) (Set.Iic T) nnvolume) hf₂ measurableSet_Iic
    fun s _ ↦ by
      dsimp [f₂]; nlinarith [s.coe_nonneg, Real.pi_pos, mul_nonneg Real.pi_pos.le s.coe_nonneg]
  rw [setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Iic, ENNReal.coe_toReal] at hmono
  linarith [mul_pos (NNReal.coe_pos.mpr hT) (show (0 : ℝ) < 4 * Real.pi by positivity)]

/-! ### Moving-Exterior Stochastic Reynolds Transport and Discrepancy Witness -/

/-- **Correlated moving-exterior Itô–Wentzell–Reynolds transport in `ℝ³`** for
`∫_{(B(c, R_t))ᶜ} u(x, Y_t) dx`, exhibiting `-σR_s * σY_s * ∫_{∂B(c, R_s)} ∂_y u(z, Y_s)`. -/
theorem ito_moving_exterior_correlated (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hsupp : ∃ M, ∀ x t, M ≤ ‖x - c‖ → u x t = 0) {T : ℝ≥0} {R Y σR σY bR bY : ℝ≥0 → Ω → ℝ}
    (hR_pred : IsStronglyPredictable ℱ R) (hR_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ R t ω)
    (hY_pred : IsStronglyPredictable ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω)
    (hR_pos : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < R t ω) (hσR : LocallyBrownianIntegrable ℱ P σR)
    (hσY : LocallyBrownianIntegrable ℱ P σY)
    (hbR : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bR s ω) (Set.Iic T) nnvolume)
    (hbY : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bY s ω) (Set.Iic T) nnvolume)
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ T,
      R t ω = R 0 ω + hW.localItoIntegral σR t ω + ∫ s in Set.Iic t, bR s ω ∂nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + hW.localItoIntegral σY t ω + ∫ s in Set.Iic t, bY s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, (∫ x in (Metric.ball c (R t ω))ᶜ, u x (Y t ω)) -
        (∫ x in (Metric.ball c (R 0 ω))ᶜ, u x (Y 0 ω)) =
      hW.localItoIntegral (fun s ω' ↦ (Set.Iic T).indicator (fun _ ↦
        -(∫ y in Metric.sphere c (R s ω'), u y (Y s ω') ∂μHE[2]) * σR s ω' +
        (∫ x in (Metric.ball c (R s ω'))ᶜ, deriv (u x) (Y s ω')) * σY s ω') s) t ω +
      ∫ s in Set.Iic t, (-bR s ω * (∫ y in Metric.sphere c (R s ω), u y (Y s ω) ∂μHE[2]) +
        bY s ω * (∫ x in (Metric.ball c (R s ω))ᶜ, deriv (u x) (Y s ω)) -
        (σR s ω) ^ 2 / 2 * ((2 / R s ω) * (∫ y in Metric.sphere c (R s ω), u y (Y s ω) ∂μHE[2]) +
          ∫ y in Metric.sphere c (R s ω),
            ⟪∇ (fun x ↦ u x (Y s ω)) y, sphereOutwardNormal c y⟫_ℝ ∂μHE[2]) +
        (σY s ω) ^ 2 / 2 * (∫ x in (Metric.ball c (R s ω))ᶜ, deriv (deriv (u x)) (Y s ω)) -
        σR s ω * σY s ω *
          ∫ y in Metric.sphere c (R s ω), deriv (u y) (Y s ω) ∂μHE[2]) ∂nnvolume := by
  filter_upwards [ito_correlated_pos_congr hW hc (contDiffOn_exteriorSpaceTimeIntegral c hu hsupp)
    (measurable_sphereIntegral c (hu.of_le one_le_two)).neg
    (measurable_exteriorTimeDerivIntegral c hu hsupp)
    (fun y hy z ↦ deriv_fst_exteriorSpaceTimeIntegral c z (continuous_space_slice hu z) hsupp hy)
    (fun y _ z ↦ deriv_snd_exteriorSpaceTimeIntegral c (hu.of_le one_le_two) hsupp y z)
    hR_pred hR_cont hY_pred hY_cont hR_pos hσR hσY hbR hbY hR hY, hR_pos] with ω hito hpos t ht
  have h1 := hito t ht; dsimp only [Pi.neg_apply] at h1
  rw [← exteriorSpaceTimeIntegral_apply, ← exteriorSpaceTimeIntegral_apply]
  refine h1.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_))
  rw [iterated_deriv_fst_exteriorSpaceTimeIntegral c (Y s ω) (contDiff_space_slice_one hu (Y s ω))
      hsupp (hpos s (hs.trans ht)),
    iterated_deriv_snd_exteriorSpaceTimeIntegral c hu hsupp (R s ω) (Y s ω),
    mixed_deriv_exteriorSpaceTimeIntegral c (hu.of_le one_le_two) hsupp (hpos s (hs.trans ht))
      (Y s ω)]; ring

/-- **Space-time moving-exterior Itô–Reynolds transport in `ℝ³`** on `(Metric.ball c (R t ω))ᶜ`
under uniform spatial support bounds, with zero mixed time-radius term. -/
theorem ito_moving_exterior_spacetime (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) (c : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hsupp : ∃ M, ∀ x t, M ≤ ‖x - c‖ → u x t = 0) {T : ℝ≥0} {R σR bR : ℝ≥0 → Ω → ℝ}
    (hR_pred : IsStronglyPredictable ℱ R) (hR_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ R t ω)
    (hR_pos : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 < R t ω) (hσR : LocallyBrownianIntegrable ℱ P σR)
    (hbR : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bR s ω) (Set.Iic T) nnvolume)
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ T,
      R t ω = R 0 ω + hW.localItoIntegral σR t ω + ∫ s in Set.Iic t, bR s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      (∫ x in (Metric.ball c (R t ω))ᶜ, u x (t : ℝ)) - (∫ x in (Metric.ball c (R 0 ω))ᶜ, u x 0) =
      hW.localItoIntegral (fun s ω' ↦ (Set.Iic T).indicator (fun _ ↦
        -(∫ y in Metric.sphere c (R s ω'), u y (s : ℝ) ∂μHE[2]) * σR s ω') s) t ω +
      ∫ s in Set.Iic t, ((∫ x in (Metric.ball c (R s ω))ᶜ, deriv (u x) (s : ℝ)) -
        bR s ω * (∫ y in Metric.sphere c (R s ω), u y (s : ℝ) ∂μHE[2]) -
        (σR s ω) ^ 2 / 2 * ((2 / R s ω) * (∫ y in Metric.sphere c (R s ω), u y (s : ℝ) ∂μHE[2]) +
          ∫ y in Metric.sphere c (R s ω),
            ⟪∇ (fun x ↦ u x (s : ℝ)) y, sphereOutwardNormal c y⟫_ℝ ∂μHE[2])) ∂nnvolume := by
  obtain ⟨hYp, hσ0, hb1, hY⟩ := const_add_mul_time_ito hW hc T 0 1
  simp only [zero_add, one_mul, mul_zero] at hYp hY
  filter_upwards [ito_moving_exterior_correlated hW hc c hu hsupp hR_pred hR_cont hYp
    (.of_forall fun _ ↦ NNReal.continuous_coe) hR_pos hσR hσ0 hbR hb1 hR
    (hY.mono fun _ h t ht ↦ by simp only [NNReal.coe_zero, zero_add]; exact h t ht)]
    with ω hito t ht
  have h1 := hito t ht; simp only [NNReal.coe_zero, Pi.zero_apply, mul_zero, add_zero] at h1
  exact h1.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by ring))

/-- **Counterexample to the literal moving-exterior formula on `(B(c, R(t)))ᶜ`** using a
compactly supported radial bump `χ ∈ C^∞_c(ℝ³)` equal to `1` on `closedBall c 2`. -/
theorem lemma52_formito_counterexample (c : EuclideanSpace ℝ (Fin 3)) :
    ∃ χ : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ EqOn χ 1 (Metric.closedBall c 2) ∧
      let u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦ t * χ x
      let R : ℝ → ℝ := fun t ↦ 1 + t
      let literalRHS : ℝ := (∫ x in (Metric.ball c (R 0))ᶜ, deriv (u x) 0) -
        1 * (1 + 1 / R 0) * (∫ s in Metric.sphere c (R 0), u s 0 ∂μHE[2]) -
        1 ^ 2 / 2 * (∫ s in Metric.sphere c (R 0),
          ⟪∇ (fun x ↦ u x 0) s, sphereOutwardNormal c s⟫_ℝ ∂μHE[2]) -
        1 * ∫ s in Metric.sphere c (R 0), deriv (u s) 0 ∂μHE[2]
      IntegrableOn (fun x ↦ u x 0) (Metric.ball c 1)ᶜ volume ∧
        IntegrableOn (fun x ↦ deriv (u x) 0) (Metric.ball c 1)ᶜ volume ∧
        HasDerivAt (fun τ ↦ ∫ x in (Metric.ball c (R τ))ᶜ, u x τ)
          (∫ x in (Metric.ball c 1)ᶜ, χ x) 0 ∧
        literalRHS = (∫ x in (Metric.ball c 1)ᶜ, χ x) - 4 * Real.pi ∧
        literalRHS ≠ ∫ x in (Metric.ball c 1)ᶜ, χ x := by
  let b : ContDiffBump c := ⟨2, 3, by norm_num, by norm_num⟩
  let χ : EuclideanSpace ℝ (Fin 3) → ℝ := b; have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := b.contDiff
  refine ⟨χ, hχ, b.hasCompactSupport, fun _ hx ↦ b.one_of_mem_closedBall hx, ?_⟩
  let u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦ t * χ x
  let R : ℝ → ℝ := fun t ↦ 1 + t
  have hsupp : ∃ M, ∀ x τ, M ≤ ‖x - c‖ → u x τ = 0 := ⟨3, fun x τ hx ↦ by
    simp [u, show χ x = 0 from b.zero_of_le_dist (by simpa [dist_eq_norm] using hx)]⟩
  have hdu x : deriv (u x) 0 = χ x := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (χ x)).deriv
  have hint_du0 : IntegrableOn (fun x ↦ deriv (u x) 0) (Metric.ball c 1)ᶜ volume := by
    simpa only [hdu] using (hχ.continuous.integrable_of_hasCompactSupport
      (μ := volume) b.hasCompactSupport).integrableOn
  have htrue : HasDerivAt (fun τ ↦ ∫ x in (Metric.ball c (R τ))ᶜ, u x τ)
      (∫ x in (Metric.ball c 1)ᶜ, χ x) 0 := by
    have hd := hasDerivAt_moving_exterior_integral c
      ((contDiff_snd.mul (hχ.comp contDiff_fst)).of_le (by simp)) hsupp (by simp)
      ((hasDerivAt_id' (0 : ℝ)).const_add 1)
    rw [show 1 + (0 : ℝ) = 1 by norm_num, show ∫ s in Metric.sphere c 1, u s 0 ∂μHE[2] = 0 by
      simp [u], mul_zero, sub_zero] at hd; simpa only [hdu] using hd
  have hsphere_du : ∫ s in Metric.sphere c 1, deriv (u s) 0 ∂μHE[2] = 4 * Real.pi := by
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet fun s hs ↦ (hdu s).trans
      (b.one_of_mem_closedBall (mem_closedBall.mpr (by rw [mem_sphere.mp hs]; norm_num))),
      setIntegral_const, smul_eq_mul, mul_one, measureReal_sphere_fin_three c zero_lt_one]; ring
  have hlit : (∫ x in (Metric.ball c (R 0))ᶜ, deriv (u x) 0) -
      1 * (1 + 1 / R 0) * (∫ s in Metric.sphere c (R 0), u s 0 ∂μHE[2]) -
      1 ^ 2 / 2 * (∫ s in Metric.sphere c (R 0),
        ⟪∇ (fun x ↦ u x 0) s, sphereOutwardNormal c s⟫_ℝ ∂μHE[2]) -
      1 * ∫ s in Metric.sphere c (R 0), deriv (u s) 0 ∂μHE[2] =
      (∫ x in (Metric.ball c 1)ᶜ, χ x) - 4 * Real.pi := by
    rw [show ∫ s in Metric.sphere c (R 0), u s 0 ∂μHE[2] = 0 by simp [u],
      show R 0 = 1 by simp [R], show ∫ s in Metric.sphere c 1,
          ⟪∇ (fun x ↦ u x 0) s, sphereOutwardNormal c s⟫_ℝ ∂μHE[2] = 0 by simp [u, gradient],
      hsphere_du]; simp only [hdu]; ring
  exact ⟨by simp, hint_du0, htrue, hlit, by rw [hlit]; linarith [Real.pi_pos]⟩

/-! ### Multi-Sphere Exterior Itô–Reynolds Transport and Instantaneous Stefan Drift Balance -/

/-- **Complement-of-solid-phase integral decomposition** for pairwise disjoint open balls. -/
theorem setIntegral_compl_solidPhase_eq_sub_sum {I : ℕ}
    (xc : Fin I → EuclideanSpace ℝ (Fin 3)) (R : Fin I → ℝ)
    (hdisj : Pairwise fun i j ↦ Disjoint (Metric.ball (xc i) (R i)) (Metric.ball (xc j) (R j)))
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Integrable f volume) :
    ∫ x in (solidPhase xc R)ᶜ, f x =
      (∫ x, f x) - ∑ i : Fin I, ∫ x in Metric.ball (xc i) (R i), f x := by
  have := integral_add_compl (isOpen_solidPhase xc R).measurableSet hf
  have := solidPhase_def xc R ▸ integral_iUnion_fintype (fun _ ↦ measurableSet_ball) hdisj
    fun _ ↦ hf.integrableOn
  linarith

/-- **Gibbs–Thomson spherical surface integral**: `f = 1 / R` on `∂B(c, R)` gives `4πR`. -/
theorem setIntegral_sphere_eq_four_pi_mul_of_eq_inv (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (hR : 0 < R) {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ∀ s ∈ Metric.sphere c R, f s = 1 / R) :
    ∫ s in Metric.sphere c R, f s ∂μHE[2] = 4 * Real.pi * R := by
  rw [setIntegral_congr_fun isClosed_sphere.measurableSet hf, setIntegral_const, smul_eq_mul,
    measureReal_sphere_fin_three c hR]; have : R ≠ 0 := hR.ne'; field_simp

/-- **Multi-sphere exterior space-time Itô–Reynolds transport in `ℝ³`** on
`(solidPhase xc (R t ω))ᶜ`. -/
theorem ito_moving_compl_solidPhase_spacetime {I : ℕ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) (xc : Fin I → EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hsupp : ∃ M, ∀ x t, M ≤ ‖x‖ → u x t = 0) {T : ℝ≥0} {R σR bR : ℝ≥0 → Ω → Fin I → ℝ}
    (hR_pred : ∀ i, IsStronglyPredictable ℱ fun t ω ↦ R t ω i)
    (hR_cont : ∀ i, ∀ᵐ ω ∂P, Continuous fun t ↦ R t ω i)
    (hR_pos : ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, 0 < R t ω i)
    (hdisj : ∀ᵐ ω ∂P, ∀ t ≤ T, Pairwise fun i j ↦
      Disjoint (Metric.closedBall (xc i) (R t ω i)) (Metric.closedBall (xc j) (R t ω j)))
    (hσR : ∀ i, LocallyBrownianIntegrable ℱ P fun t ω ↦ σR t ω i)
    (hbR : ∀ i, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bR s ω i) (Set.Iic T) nnvolume)
    (hR : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T, R t ω i = R 0 ω i +
      hW.localItoIntegral (fun s ω' ↦ σR s ω' i) t ω + ∫ s in Set.Iic t, bR s ω i ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      (∫ x in (solidPhase xc (R t ω))ᶜ, u x (t : ℝ)) - (∫ x in (solidPhase xc (R 0 ω))ᶜ, u x 0) =
      hW.localItoIntegral (fun s ω' ↦ (Set.Iic T).indicator (fun _ ↦ -∑ i : Fin I,
        (∫ y in Metric.sphere (xc i) (R s ω' i), u y (s : ℝ) ∂μHE[2]) * σR s ω' i) s) t ω +
      ∫ s in Set.Iic t, ((∫ x in (solidPhase xc (R s ω))ᶜ, deriv (u x) (s : ℝ)) - ∑ i : Fin I,
        (bR s ω i * (∫ y in Metric.sphere (xc i) (R s ω i), u y (s : ℝ) ∂μHE[2]) +
         (σR s ω i) ^ 2 / 2 * ((2 / R s ω i) *
           (∫ y in Metric.sphere (xc i) (R s ω i), u y (s : ℝ) ∂μHE[2]) +
           ∫ y in Metric.sphere (xc i) (R s ω i), ⟪∇ (fun x ↦ u x (s : ℝ)) y,
             sphereOutwardNormal (xc i) y⟫_ℝ ∂μHE[2]))) ∂nnvolume := by
  obtain ⟨M, hM⟩ := hsupp; let R₀ : ℝ := max M 0 + 1
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  have hball_eq {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : Continuous g)
      (h0 : ∀ x, R₀ ≤ ‖x‖ → g x = 0) :
      Integrable g volume ∧ ∫ x in Metric.ball 0 R₀, g x = ∫ x, g x :=
    ⟨hg.integrable_of_hasCompactSupport (.of_support_subset_isCompact (isCompact_closedBall 0 R₀)
        fun x hx ↦ by
          rw [mem_closedBall, dist_zero_right]; by_contra h; exact hx (h0 x (by linarith))),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ h0 x
        (by rw [mem_ball, dist_zero_right, not_lt] at hx; exact hx)⟩
  have hbu τ :=
    hball_eq (continuous_space_slice hu τ) fun x hx ↦ hM x τ (by linarith [le_max_left M 0])
  have hbdu τ := hball_eq (continuous_space_slice (contDiff_uncurry_deriv_time hu) τ) fun x hx ↦ by
    simp [show u x = 0 by ext τ'; exact hM x τ' (by linarith [le_max_left M 0])]
  obtain ⟨hR0p, hσ0, hb0, hR0s⟩ := const_add_mul_time_ito hW hc T R₀ 0
  simp only [zero_mul, add_zero] at hR0p hR0s
  have htot_ito : ∀ᵐ ω ∂P, ∀ t ≤ T, (∫ x, u x (t : ℝ)) - (∫ x, u x 0) =
      ∫ s in Set.Iic t, (∫ x, deriv (u x) (s : ℝ)) ∂nnvolume := by
    filter_upwards [ito_moving_ball_spacetime hW hc 0 hu hR0p
      (.of_forall fun _ ↦ continuous_const) (.of_forall fun _ _ _ ↦ hR₀_pos) hσ0 hb0 hR0s,
      hW.localItoIntegral_zero_indist hc] with ω h0_ito hz t ht
    have h1 := h0_ito t ht
    rw [show (fun (s : ℝ≥0) (ω' : Ω) ↦ (Set.Iic T).indicator (fun _ ↦
        (∫ y in Metric.sphere 0 R₀, u y (s : ℝ) ∂μHE[2]) * (0 : ℝ≥0 → Ω → ℝ) s ω') s) = 0 by
      ext; simp, hz t] at h1
    simpa only [Pi.zero_apply, zero_add, zero_mul, add_zero, zero_pow two_ne_zero, zero_div,
      (hbu _).2, (hbdu _).2] using h1
  let Hi : Fin I → ℝ≥0 → Ω → ℝ := fun i s ω' ↦ (Set.Iic T).indicator (fun _ ↦
    (∫ y in Metric.sphere (xc i) (R s ω' i), u y (s : ℝ) ∂μHE[2]) * σR s ω' i) s
  have hHi_int (i : Fin I) : LocallyBrownianIntegrable ℱ P (Hi i) := by
    let Ri : ℝ≥0 → Ω → ℝ := fun t ω ↦ R t ω i; let Yt : ℝ≥0 → Ω → ℝ := fun s _ ↦ (s : ℝ)
    have hRi_pos := hR_pos.mono fun _ h t ht ↦ h t ht i
    refine (locallyBrownianIntegrable_partial_fst_comp_mul_on (isOpen_Ioi.prod isOpen_univ)
      (contDiffOn_ballSpaceTimeIntegral (xc i) hu)
      (fun t ↦ ((hR_pred i).stronglyAdapted t).measurable) (hR_cont i)
      (fun _ ↦ measurable_const) (.of_forall fun _ ↦ NNReal.continuous_coe)
      (hRi_pos.mono fun _ h t ht ↦ ⟨h t ht, trivial⟩) (hσR i)).congr
      (isStronglyPredictable_indicator_Iic_mul T
        (measurable_sphereIntegral (xc i) (hu.of_le one_le_two)) (hR_pred i)
        ((show StronglyAdapted ℱ Yt from fun _ ↦ stronglyMeasurable_const)
          |>.isStronglyPredictable_of_continuous fun _ ↦ NNReal.continuous_coe)
        (hσR i).isStronglyPredictable) ?_
    filter_upwards [hR_cont i, hRi_pos] with ω' hcRi hpi _; refine .of_forall fun s ↦ ?_
    change (Set.Iic T).indicator (fun _ ↦ (Set.Ioi 0 ×ˢ Set.univ).indicator (fun p : ℝ × ℝ ↦
      deriv (fun ρ ↦ ballSpaceTimeIntegral (xc i) u (ρ, p.2)) p.1)
        (predictableLeftSample Ri s ω', predictableLeftSample Yt s ω') * σR s ω' i) s = Hi i s ω'
    have hL1 : predictableLeftSample Ri s ω' = Ri s ω' :=
      predictableLeftSample_eq_of_continuous hcRi s
    have hL2 : predictableLeftSample Yt s ω' = Yt s ω' :=
      predictableLeftSample_eq_of_continuous NNReal.continuous_coe s
    rw [hL1, hL2]; by_cases hs : s ≤ T
    · have hp : (R s ω' i, (s : ℝ)) ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) := ⟨hpi s hs, trivial⟩
      simp only [Hi, Ri, Yt, show s ∈ Set.Iic T from hs, hp, indicator_of_mem,
        deriv_fst_ballSpaceTimeIntegral (xc i) (s : ℝ) (continuous_space_slice hu (s : ℝ))
          (hpi s hs)]
    · simp [Hi, hs]
  have hσ_sq : ∀ᵐ ω ∂P, ∀ i : Fin I, IntegrableOn (fun s ↦ (σR s ω i) ^ 2) (Set.Iic T) nnvolume :=
    ae_all_iff.mpr fun i ↦ ((hσR i).ae_integrableOn_sq).mono fun ω hω ↦ by
      rw [IntegrableOn, show nnvolume.restrict (Set.Iic T) = nnvolume.restrict (Set.Ioc 0 T) by
        rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl]; exact hω T
  filter_upwards [htot_ito, ae_all_iff.mpr fun i ↦ ito_moving_ball_spacetime hW hc (xc i) hu
      (hR_pred i) (hR_cont i) (hR_pos.mono fun _ h t ht ↦ h t ht i) (hσR i) (hbR i) (hR i),
    localItoIntegral_finset_sum_indist hW hc Finset.univ fun i _ ↦ hHi_int i,
    hW.localItoIntegral_neg_indist hc (locallyBrownianIntegrable_finset_sum Finset.univ
      fun i _ ↦ hHi_int i), hdisj, hR_pos, ae_all_iff.mpr hR_cont, ae_all_iff.mpr hbR, hσ_sq]
    with ω htot hbi hsum hneg hdj hpos hcR hbω hσω t ht
  have hdj_open s (hs : s ≤ T) : Pairwise fun i j ↦
      Disjoint (Metric.ball (xc i) (R s ω i)) (Metric.ball (xc j) (R s ω j)) :=
    fun _ _ hij ↦ (hdj s hs hij).mono ball_subset_closedBall ball_subset_closedBall
  rw [setIntegral_compl_solidPhase_eq_sub_sum xc (R t ω) (hdj_open t ht) (hbu (t : ℝ)).1,
    setIntegral_compl_solidPhase_eq_sub_sum xc (R 0 ω) (hdj_open 0 (zero_le : 0 ≤ T)) (hbu 0).1,
    sub_sub_sub_comm, ← Finset.sum_sub_distrib, htot t ht]
  have hKt : IsCompact (Set.Iic t) := (Set.Icc_bot (a := t)) ▸ isCompact_Icc
  let Gi : Fin I → ℝ≥0 → ℝ := fun i s ↦
    (∫ x in Metric.ball (xc i) (R s ω i), deriv (u x) (s : ℝ)) +
    bR s ω i * (∫ y in Metric.sphere (xc i) (R s ω i), u y (s : ℝ) ∂μHE[2]) +
    (σR s ω i) ^ 2 / 2 * ((2 / R s ω i) *
      (∫ y in Metric.sphere (xc i) (R s ω i), u y (s : ℝ) ∂μHE[2]) +
      ∫ y in Metric.sphere (xc i) (R s ω i),
        ⟪∇ (fun x ↦ u x (s : ℝ)) y, sphereOutwardNormal (xc i) y⟫_ℝ ∂μHE[2])
  have hdrift_int (i : Fin I) : IntegrableOn (Gi i) (Set.Iic t) nnvolume := by
    have hV : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
    have hp_cont := ((hcR i).prodMk NNReal.continuous_coe).continuousOn (s := Set.Iic t)
    have hp_maps : Set.MapsTo (fun s : ℝ≥0 ↦ (R s ω i, (s : ℝ))) (Set.Iic t)
        (Set.Ioi 0 ×ˢ Set.univ) := fun s (hs : s ≤ t) ↦ ⟨hpos s (hs.trans ht) i, trivial⟩
    have hd1 := contDiffOn_partial_fst (n := 1) hV (contDiffOn_ballSpaceTimeIntegral (xc i) hu)
    refine (((((contDiffOn_ballSpaceTimeIntegral (xc i) (contDiff_uncurry_deriv_time hu))
        |>.continuousOn.comp hp_cont hp_maps).integrableOn_compact hKt).add
        (IntegrableOn.mul_continuousOn ((hbω i).mono_set (Iic_subset_Iic.mpr ht))
        (hd1.continuousOn.comp hp_cont hp_maps) hKt)).add
        (IntegrableOn.mul_continuousOn (((hσω i).mono_set (Iic_subset_Iic.mpr ht)).div_const 2)
        ((contDiffOn_partial_fst (n := 0) hV hd1).continuousOn.comp hp_cont hp_maps)
        hKt)).congr_fun (fun s (hs : s ≤ t) ↦ ?_) measurableSet_Iic
    dsimp only [Pi.add_apply, Function.comp_def, Gi]
    rw [ballSpaceTimeIntegral_apply, deriv_fst_ballSpaceTimeIntegral (xc i) (s : ℝ)
        (continuous_space_slice hu (s : ℝ)) (hpos s (hs.trans ht) i),
      iterated_deriv_fst_ballSpaceTimeIntegral (xc i) (s : ℝ)
        (contDiff_space_slice_one hu (s : ℝ)) (hpos s (hs.trans ht) i)]
  have hito_neg_eval : -(∑ i : Fin I, hW.localItoIntegral (Hi i) t ω) =
      hW.localItoIntegral (fun s ω' ↦ (Set.Iic T).indicator (fun _ ↦ -∑ i : Fin I,
        (∫ y in Metric.sphere (xc i) (R s ω' i), u y (s : ℝ) ∂μHE[2]) * σR s ω' i) s) t ω := by
    have h1 := hsum t; have h2 := hneg t
    rw [show (-(fun s ω' ↦ ∑ i : Fin I, Hi i s ω')) = fun s ω' ↦ (Set.Iic T).indicator (fun _ ↦
        -∑ i : Fin I, (∫ y in Metric.sphere (xc i) (R s ω' i), u y (s : ℝ) ∂μHE[2]) *
          σR s ω' i) s by ext s _; by_cases hs : s ≤ T <;> simp [Hi, hs]] at h2
    simp only [Pi.neg_apply] at h2; linarith
  have htot_int : IntegrableOn (fun s : ℝ≥0 ↦ ∫ x, deriv (u x) (s : ℝ)) (Set.Iic t) nnvolume := by
    simp_rw [← (hbdu _).2, ← ballSpaceTimeIntegral_apply]
    exact ((contDiffOn_ballSpaceTimeIntegral 0 (contDiff_uncurry_deriv_time hu)).continuousOn.comp
      (continuous_const.prodMk NNReal.continuous_coe).continuousOn
      fun _ _ ↦ ⟨hR₀_pos, trivial⟩).integrableOn_compact hKt
  rw [Finset.sum_congr rfl fun i _ ↦ (hbi i t ht : _ = hW.localItoIntegral (Hi i) t ω +
      ∫ s in Set.Iic t, Gi i s ∂nnvolume), Finset.sum_add_distrib,
    ← integral_finsetSum Finset.univ fun i _ ↦ hdrift_int i, sub_add_eq_sub_sub, sub_right_comm,
    ← integral_sub htot_int (integrable_finsetSum Finset.univ fun i _ ↦ hdrift_int i),
    sub_eq_neg_add, hito_neg_eval]
  exact congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by
    dsimp only [Gi]; rw [setIntegral_compl_solidPhase_eq_sub_sum xc (R s ω)
      (hdj_open s (hs.trans ht)) (hbdu (s : ℝ)).1]
    simp only [add_assoc, Finset.sum_add_distrib]; ring)

/-- **Instantaneous multi-sphere exterior Itô–Stefan drift identity** under Gibbs–Thomson
(`1 / R_i`) and Stefan normal-flux laws on pairwise disjoint closed balls. -/
theorem fineq_exterior_stefan_drift_identity {I : ℕ}
    (xc : Fin I → EuclideanSpace ℝ (Fin 3)) (R Rdot bR σR : Fin I → ℝ) (α : ℝ) (hR : ∀ i, 0 < R i)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.closedBall (xc i) (R i)) (Metric.closedBall (xc j) (R j)))
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hsub : (solidPhase xc R)ᶜ ⊆ W)
    {v vt : EuclideanSpace ℝ (Fin 3) → ℝ} (hv : ContDiffOn ℝ 2 v W) (hsupp : HasCompactSupport v)
    (hvt : ∀ x ∈ (solidPhase xc R)ᶜ, vt x = α * Δ v x)
    (hGT : ∀ i, ∀ s ∈ Metric.sphere (xc i) (R i), v s = 1 / R i)
    (hStefan : ∀ i, Rdot i = (1 / (4 * Real.pi * (R i) ^ 2)) *
      ∫ s in Metric.sphere (xc i) (R i), ⟪∇ v s, sphereOutwardNormal (xc i) s⟫_ℝ ∂μHE[2]) :
    (∫ x in (solidPhase xc R)ᶜ, vt x) - ∑ i : Fin I,
        (bR i * (∫ s in Metric.sphere (xc i) (R i), v s ∂μHE[2]) +
         (σR i) ^ 2 / 2 * ((2 / R i) * (∫ s in Metric.sphere (xc i) (R i), v s ∂μHE[2]) +
           ∫ s in Metric.sphere (xc i) (R i),
             ⟪∇ v s, sphereOutwardNormal (xc i) s⟫_ℝ ∂μHE[2])) =
      -α * 4 * Real.pi * (∑ i : Fin I, (R i) ^ 2 * Rdot i) -
        4 * Real.pi * (∑ i : Fin I, R i * bR i) -
        ∑ i : Fin I, (σR i) ^ 2 * (4 * Real.pi + 2 * Real.pi * (R i) ^ 2 * Rdot i) := by
  rw [setIntegral_congr_fun (isOpen_solidPhase xc R).isClosed_compl.measurableSet hvt,
    integral_const_mul_laplacian_compl_solidPhase_of_stefan xc R Rdot α hR hdisj hW hsub hv
      hsupp hStefan]
  have hterm i : bR i * (∫ s in Metric.sphere (xc i) (R i), v s ∂μHE[2]) +
      (σR i) ^ 2 / 2 * ((2 / R i) * (∫ s in Metric.sphere (xc i) (R i), v s ∂μHE[2]) +
        ∫ s in Metric.sphere (xc i) (R i), ⟪∇ v s, sphereOutwardNormal (xc i) s⟫_ℝ ∂μHE[2]) =
      4 * Real.pi * (R i * bR i) +
        (σR i) ^ 2 * (4 * Real.pi + 2 * Real.pi * (R i) ^ 2 * Rdot i) := by
    have hRi : R i ≠ 0 := (hR i).ne'; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [setIntegral_sphere_eq_four_pi_mul_of_eq_inv (xc i) (hR i) (hGT i),
      show ∫ s in Metric.sphere (xc i) (R i), ⟪∇ v s, sphereOutwardNormal (xc i) s⟫_ℝ ∂μHE[2] =
        4 * Real.pi * (R i) ^ 2 * Rdot i by rw [hStefan i]; field_simp]; field_simp; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

end Papers.arxiv_2012_13432
end
