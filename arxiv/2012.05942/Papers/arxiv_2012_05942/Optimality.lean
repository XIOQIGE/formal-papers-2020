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
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2012_05942.Approximation
public import Papers.arxiv_2012_05942.Modeling
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Optimality of Convex Potential Flows (`arXiv:2012.05942v1`)

Complete formalization of Theorem 3 (`thm:optimal`) and Appendix C (`app:optim`) of
`arXiv:2012.05942v1` under standard Lean axioms, establishing that distributional matching by
convergent sequences of differentiable convex potentials uniquely recovers the quadratic optimal
transport map almost surely.

## Main declarations

- **Rüschendorf–Rachev Fenchel–Young Inequality, Covariance Maximization, and Uniqueness**:
  - `Papers.arxiv_2012_05942.transportCost_quadraticCost_eq`,
    `Papers.arxiv_2012_05942.isKantorovichOptimalTransportMap_quadraticCost_iff`: Kantorovich
    optimal transport equivalence between `quadraticCost` (`‖x - y‖²`) and `halfQuadraticCost`
    (`‖x - y‖² / 2`).
  - `Papers.arxiv_2012_05942.integral_norm_sub_sq_eq_moments_sub_two_inner`: second-moment
    decomposition `E[‖X - Z'‖²] = (E_μ[‖x‖²] + E_ν[‖y‖²]) - 2 E[⟪X, Z'⟫]`.
  - `Papers.arxiv_2012_05942.fenchelYoung_eq_of_convexOn_differentiableAt`,
    `Papers.arxiv_2012_05942.integral_inner_le_via_fenchelConjugate`,
    `Papers.arxiv_2012_05942.integral_inner_le_of_convex_gradient_hasLaw`: pointwise
    Fenchel–Young equality at differentiability points, four-step Fenchel–Young expectation chain,
    and covariance maximization / quadratic Monge–Kantorovich optimality of `∇ F`.
  - `Papers.arxiv_2012_05942.ruschendorf_rachev_ae_eq_ereal`,
    `Papers.arxiv_2012_05942.ruschendorf_rachev_ae_eq`: uniqueness of convex gradient maps
    realizing target law `ν` up to `μ`-almost-everywhere equality.
- **Pointwise Limit Convexity and Lévy–Prokhorov Law Identification**:
  - `Papers.arxiv_2012_05942.convexOn_univ_of_tendsto`: convexity of pointwise limits of convex
    potentials on `ℝ^d`.
  - `Papers.arxiv_2012_05942.levyProkhorovDist_map_le_add`,
    `Papers.arxiv_2012_05942.hasLaw_limit_of_ae_tendsto_and_tendstoInDistribution`:
    Lévy–Prokhorov triangle inequality and identification `levyProkhorovDist (P.map W_inf) ν = 0`
    and `HasLaw W_inf ν P` from almost-sure and distributional convergence.
- **Theorem 3 — Optimality of CP-Flows and Non-Convex Counterexample**:
  - `Papers.arxiv_2012_05942.thm_optimal_ereal`, `Papers.arxiv_2012_05942.thm_optimal`:
    Monge–Kantorovich optimality of `∇ F_inf` and both `μ`-almost-everywhere and `P`-almost-sure
    gradient convergence `∇ F_n → ∇ G`.
  - `Papers.arxiv_2012_05942.exists_not_ae_eq_without_convex`: sharpness counterexample on
    `EuclideanSpace ℝ (Fin 2)` showing that dropping convexity of `F_n` breaks convergence to `∇ G`
    and Monge optimality even under exact distributional matching.
- **Joint `d = 2` Intended-Domain Non-Vacuity Witness**:
  - `Papers.arxiv_2012_05942.exists_d2_cpflow_joint_witness`: anisotropic `2`-dimensional
    Gaussian CP-Flow witness simultaneously satisfying all hypotheses and conclusions of
    `thm_optimal`, `bijective_cpFlow`, `det_fderiv_cpFlow_pos`, and `map_cpFlow_withDensity_eq`.

## Source correspondence

- `appendix/optimality_proof.tex` lines 5–17: `integral_norm_sub_sq_eq_moments_sub_two_inner`,
  `fenchelYoung_eq_of_convexOn_differentiableAt`, `integral_inner_le_via_fenchelConjugate`,
  `integral_inner_le_of_convex_gradient_hasLaw`, `ruschendorf_rachev_ae_eq_ereal`,
  `ruschendorf_rachev_ae_eq`.
- `appendix/optimality_proof.tex` lines 18–34: `convexOn_univ_of_tendsto`,
  `levyProkhorovDist_map_le_add`, `hasLaw_limit_of_ae_tendsto_and_tendstoInDistribution`.
- `main.tex` lines 503–524 (`thm:optimal`) & `appendix/optimality_proof.tex` lines 3–37:
  `thm_optimal_ereal`, `thm_optimal`, `exists_not_ae_eq_without_convex`,
  `exists_d2_cpflow_joint_witness`.

## Formalization Notes

None in this file (finite second moments `MemLp id 2 μ`, `MemLp id 2 ν` and `μ ≪ volume` are the
standing Brenier assumptions from `main.tex` §2, lines 200–205).
-/

public section

namespace Papers.arxiv_2012_05942

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped InnerProductSpace ENNReal NNReal

/-! ### 1. Rüschendorf–Rachev Fenchel–Young Inequality, Covariance Maximization & Uniqueness -/

/-- Kantorovich optimal transport cost scaling between `quadraticCost` (`‖x - y‖²`) and
`halfQuadraticCost` (`‖x - y‖² / 2`). -/
theorem transportCost_quadraticCost_eq {Y : Type*} [NormedAddCommGroup Y] [MeasurableSpace Y]
    (μ ν : Measure Y) :
    TauCeti.transportCost quadraticCost μ ν = 2 * TauCeti.transportCost halfQuadraticCost μ ν := by
  rw [funext quadraticCost_eq_two_mul_halfQuadraticCost,
    TauCeti.transportCost_const_mul two_ne_zero ENNReal.ofNat_ne_top]

/-- A transport map `T` is Kantorovich-optimal for `quadraticCost` if and only if it is
Kantorovich-optimal for `halfQuadraticCost`. -/
theorem isKantorovichOptimalTransportMap_quadraticCost_iff {Y : Type*} [NormedAddCommGroup Y]
    [MeasurableSpace Y] {μ ν : Measure Y} {T : Y → Y} :
    TauCeti.IsKantorovichOptimalTransportMap quadraticCost μ ν T ↔
      TauCeti.IsKantorovichOptimalTransportMap halfQuadraticCost μ ν T := by
  rw [TauCeti.isKantorovichOptimalTransportMap_iff, TauCeti.isKantorovichOptimalTransportMap_iff,
    isMongeMinimizer_quadraticCost_iff, mongeCost_quadraticCost_eq, transportCost_quadraticCost_eq,
    ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top]

private lemma integrable_norm_sq_of_hasLaw {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure E} {W : Ω → E} (hW : HasLaw W μ P) (hμ2 : MemLp id 2 μ) :
    Integrable (fun ω ↦ ‖W ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm (hW.memLp hμ2).aestronglyMeasurable).mp (hW.memLp hμ2)

private lemma integrable_inner_of_hasLaw {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} {μ ν : Measure E} {X Z : Ω → E}
    (hX : HasLaw X μ P) (hZ : HasLaw Z ν P) (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) :
    Integrable (fun ω ↦ ⟪X ω, Z ω⟫_ℝ) P := by
  have hsum : Integrable (fun ω ↦ ‖X ω‖ ^ 2 + ‖Z ω‖ ^ 2) P :=
    (integrable_norm_sq_of_hasLaw hX hμ2).add (integrable_norm_sq_of_hasLaw hZ hν2)
  refine hsum.mono' ((hX.memLp hμ2).aestronglyMeasurable.inner (hZ.memLp hν2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  nlinarith [abs_real_inner_le_norm (X ω) (Z ω), sq_nonneg (‖X ω‖ - ‖Z ω‖)]

/-- Second-moment and covariance decomposition for expected squared Euclidean transport distance:
if `X` has law `μ` and `Z'` has law `ν` with finite second moments, then
`E[‖X - Z'‖²] = (∫ ‖x‖² dμ + ∫ ‖y‖² dν) - 2 E[⟪X, Z'⟫]`. -/
theorem integral_norm_sub_sq_eq_moments_sub_two_inner {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Z' : Ω → EuclideanSpace ℝ (Fin d)}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} (hX : HasLaw X μ P) (hZ' : HasLaw Z' ν P)
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) :
    ∫ ω, ‖X ω - Z' ω‖ ^ 2 ∂P =
      (∫ x, ‖x‖ ^ 2 ∂μ + ∫ y, ‖y‖ ^ 2 ∂ν) - 2 * ∫ ω, ⟪X ω, Z' ω⟫_ℝ ∂P := by
  have hintX := integrable_norm_sq_of_hasLaw hX hμ2
  have hintZ := integrable_norm_sq_of_hasLaw hZ' hν2
  have hintXZ := integrable_inner_of_hasLaw hX hZ' hμ2 hν2
  have hint_sum : Integrable (fun ω ↦ ‖X ω‖ ^ 2 + ‖Z' ω‖ ^ 2) P := hintX.add hintZ
  have heq : (fun ω ↦ ‖X ω - Z' ω‖ ^ 2) = fun ω ↦ (‖X ω‖ ^ 2 + ‖Z' ω‖ ^ 2) - 2 * ⟪X ω, Z' ω⟫_ℝ :=
    funext fun ω ↦ by linarith [norm_sub_sq_real (X ω) (Z' ω)]
  have hcompX : ∫ ω, ‖X ω‖ ^ 2 ∂P = ∫ x, ‖x‖ ^ 2 ∂μ :=
    hX.integral_comp (continuous_norm.pow 2).aestronglyMeasurable
  have hcompZ : ∫ ω, ‖Z' ω‖ ^ 2 ∂P = ∫ y, ‖y‖ ^ 2 ∂ν :=
    hZ'.integral_comp (continuous_norm.pow 2).aestronglyMeasurable
  rw [heq, integral_sub hint_sum (hintXZ.const_mul 2), integral_add hintX hintZ,
    integral_const_mul, hcompX, hcompZ]

private lemma convex_epigraph_coe_of_convexOn {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ConvexOn ℝ Set.univ F) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | (F p.1 : EReal) ≤ p.2} := by
  simpa only [mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.mp hF

private lemma gradient_mem_subdifferential_of_convexOn {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ConvexOn ℝ Set.univ F) {x : EuclideanSpace ℝ (Fin d)} (hd : DifferentiableAt ℝ F x) :
    gradient F x ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (fun w ↦ (F w : EReal)) x := by
  simpa only [EReal.toReal_coe] using TauCeti.gradient_toReal_mem_subdifferential
    (convex_epigraph_coe_of_convexOn hF) (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top (F x)) hd

private lemma ae_comp_of_hasLaw {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {μ : Measure β} {X : α → β} (hX : HasLaw X μ P) {p : β → Prop}
    (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ ω ∂P, p (X ω) := by
  rw [ae_iff] at hp ⊢
  obtain ⟨t, hst, ht_meas, ht_null⟩ := exists_measurable_superset_of_null hp
  refine measure_mono_null (Set.preimage_mono hst) ?_
  rwa [← Measure.map_apply_of_aemeasurable hX.aemeasurable ht_meas, hX.map_eq]

private lemma ae_diff_coe_of_convexOn {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ_ac : μ ≪ volume) {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ConvexOn ℝ Set.univ F) :
    ∀ᵐ x ∂μ, (F x : EReal) ≠ ⊤ ∧ DifferentiableAt ℝ (fun z ↦ ((F z : EReal)).toReal) x := by
  filter_upwards [(hF.ae_differentiableAt_of_mem (μ := volume)).filter_mono hμ_ac.ae_le] with x hx
  exact ⟨EReal.coe_ne_top (F x), by simpa only [EReal.toReal_coe] using hx (mem_univ x)⟩

private lemma measurable_quadraticCost {Y : Type*} [NormedAddCommGroup Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [SecondCountableTopology Y] :
    Measurable (quadraticCost (Y := Y)) := by
  rw [funext quadraticCost_apply]
  exact ((continuous_fst.sub continuous_snd).norm.pow 2).measurable.ennreal_ofReal

/-- Pointwise Fenchel–Young equality at every differentiability point of a convex potential
`F : EuclideanSpace ℝ (Fin d) → ℝ`: `(F x : EReal) + F^*(∇ F(x)) = ⟪x, ∇ F(x)⟫_ℝ`. -/
theorem fenchelYoung_eq_of_convexOn_differentiableAt {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ConvexOn ℝ Set.univ F) {x : EuclideanSpace ℝ (Fin d)} (hd : DifferentiableAt ℝ F x) :
    (F x : EReal) +
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun w ↦ (F w : EReal)) (gradient F x) =
      (⟪x, gradient F x⟫_ℝ : EReal) := by
  simpa only [innerₗ_apply_apply] using
    (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ _)).mp
      (gradient_mem_subdifferential_of_convexOn hF hd)

/-- Four-step Fenchel–Young expectation chain for a convex potential `F` with `∇ F(X) ~ ν` when `F`
and `(F^*).toReal` are integrable under `μ` and `ν`:
`E[⟪X, Z'⟫] ≤ E[F(X) + F^*(Z')] = E[F(X) + F^*(∇ F(X))] = E[⟪X, ∇ F(X)⟫]`. -/
theorem integral_inner_le_via_fenchelConjugate {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Z' : Ω → EuclideanSpace ℝ (Fin d)}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hX : HasLaw X μ P) (hμ_ac : μ ≪ volume)
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) (hgrad : HasLaw (gradient F) ν μ)
    (hZ' : HasLaw Z' ν P) (hF_int : Integrable F μ)
    (hFstar_ne_top : ∀ᵐ y ∂ν,
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (fun w ↦ (F w : EReal)) y ≠ ⊤)
    (hFstar_int : Integrable (fun y ↦
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun w ↦ (F w : EReal)) y).toReal) ν) :
    let Fstar : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun w ↦ (F w : EReal)) y).toReal
    ∫ ω, ⟪X ω, Z' ω⟫_ℝ ∂P ≤ ∫ ω, (F (X ω) + Fstar (Z' ω)) ∂P ∧
      ∫ ω, (F (X ω) + Fstar (Z' ω)) ∂P = ∫ ω, (F (X ω) + Fstar (gradient F (X ω))) ∂P ∧
      ∫ ω, (F (X ω) + Fstar (gradient F (X ω))) ∂P = ∫ ω, ⟪X ω, gradient F (X ω)⟫_ℝ ∂P := by
  intro Fstar
  have hZ : HasLaw (fun ω ↦ gradient F (X ω)) ν P := hgrad.fun_comp hX
  have hintFX : Integrable (fun ω ↦ F (X ω)) P := hX.integrable_comp hF_int
  have hintFstarZ' : Integrable (fun ω ↦ Fstar (Z' ω)) P := hZ'.integrable_comp hFstar_int
  have hintFstarZ : Integrable (fun ω ↦ Fstar (gradient F (X ω))) P := hZ.integrable_comp hFstar_int
  have hle1 : ∫ ω, ⟪X ω, Z' ω⟫_ℝ ∂P ≤ ∫ ω, (F (X ω) + Fstar (Z' ω)) ∂P := by
    refine integral_mono_ae (integrable_inner_of_hasLaw hX hZ' hμ2 hν2)
      (hintFX.add hintFstarZ') ?_
    filter_upwards [ae_comp_of_hasLaw hZ' hFstar_ne_top] with ω htop
    simpa [Fstar, EReal.toReal_coe, innerₗ_apply_apply] using
      TauCeti.le_toReal_add_toReal_fenchelConjugate (B := innerₗ (EuclideanSpace ℝ (Fin d)))
        (f := fun w ↦ (F w : EReal)) (EReal.coe_ne_top (F (X ω))) htop
  have heq2 : ∫ ω, (F (X ω) + Fstar (Z' ω)) ∂P = ∫ ω, (F (X ω) + Fstar (gradient F (X ω))) ∂P := by
    rw [integral_add hintFX hintFstarZ', integral_add hintFX hintFstarZ]
    exact congrArg _ ((hZ'.integral_comp hFstar_int.aestronglyMeasurable).trans
      (hZ.integral_comp hFstar_int.aestronglyMeasurable).symm)
  have hae_diff_μ : ∀ᵐ x ∂μ, DifferentiableAt ℝ F x := by
    filter_upwards [(hF_conv.ae_differentiableAt_of_mem (μ := volume)).filter_mono hμ_ac.ae_le]
      with x hx using hx (mem_univ x)
  have heq3 :
      ∫ ω, (F (X ω) + Fstar (gradient F (X ω))) ∂P = ∫ ω, ⟪X ω, gradient F (X ω)⟫_ℝ ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [ae_comp_of_hasLaw hX hae_diff_μ] with ω hd
    simpa [Fstar, EReal.toReal_coe, innerₗ_apply_apply] using
      TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential
        (innerₗ (EuclideanSpace ℝ (Fin d))) (gradient_mem_subdifferential_of_convexOn hF_conv hd)
  exact ⟨hle1, heq2, heq3⟩

/-- **Quadratic Optimal Transport & Covariance Maximization for Convex Gradients**:
if `F : EuclideanSpace ℝ (Fin d) → ℝ` is convex on `ℝ^d` and `∇ F` pushes `μ` to `ν` where
`μ ≪ volume` and `μ, ν` have finite second moments, then `∇ F` is both Kantorovich-optimal and
Monge-optimal for `quadraticCost`, minimizes `E[‖X - Z'‖²]`, maximizes `E[⟪X, Z'⟫]` over all
random variables `Z' ~ ν`, and satisfies the pointwise Fenchel–Young equality at every
differentiability point of `F`. -/
theorem integral_inner_le_of_convex_gradient_hasLaw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z' : Ω → EuclideanSpace ℝ (Fin d)}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hX : HasLaw X μ P) (hμ_ac : μ ≪ volume)
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    (hgrad : HasLaw (gradient F) ν μ) (hZ' : HasLaw Z' ν P) :
    TauCeti.IsKantorovichOptimalTransportMap quadraticCost μ ν (gradient F) ∧
      TauCeti.IsMongeMinimizer quadraticCost μ ν (gradient F) ∧
      (∫ ω, ‖X ω - gradient F (X ω)‖ ^ 2 ∂P ≤ ∫ ω, ‖X ω - Z' ω‖ ^ 2 ∂P) ∧
      (∫ ω, ⟪X ω, Z' ω⟫_ℝ ∂P ≤ ∫ ω, ⟪X ω, gradient F (X ω)⟫_ℝ ∂P) ∧
      ∀ x, DifferentiableAt ℝ F x →
        (F x : EReal) +
            TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
              (fun w ↦ (F w : EReal)) (gradient F x) =
          (⟪x, gradient F x⟫_ℝ : EReal) := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.mp inferInstance
  have hK_half : TauCeti.IsKantorovichOptimalTransportMap halfQuadraticCost μ ν (gradient F) := by
    have hK' := TauCeti.isKantorovichOptimalTransportMap_gradient hμ2 hν2
      (convex_epigraph_coe_of_convexOn hF_conv) (fun _ ↦ EReal.coe_ne_bot _)
      (ae_diff_coe_of_convexOn hμ_ac hF_conv) (by simpa only [EReal.toReal_coe] using hgrad)
    rw [funext halfQuadraticCost_apply]; simpa only [EReal.toReal_coe] using hK'
  have hK : TauCeti.IsKantorovichOptimalTransportMap quadraticCost μ ν (gradient F) :=
    isKantorovichOptimalTransportMap_quadraticCost_iff.mpr hK_half
  have hpair_meas : AEMeasurable (fun ω ↦ (X ω, Z' ω)) P :=
    hX.aemeasurable.prodMk hZ'.aemeasurable
  let π' : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    P.map (fun ω ↦ (X ω, Z' ω))
  have hπ'_coup : TauCeti.IsCoupling π' μ ν :=
    ⟨(AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair_meas).trans hX.map_eq,
     (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair_meas).trans hZ'.map_eq⟩
  have hZ : HasLaw (fun ω ↦ gradient F (X ω)) ν P := hgrad.fun_comp hX
  have hint_grad : Integrable (fun ω ↦ ‖X ω - gradient F (X ω)‖ ^ 2) P := by
    have hm : MemLp (fun ω ↦ X ω - gradient F (X ω)) 2 P := (hX.memLp hμ2).sub (hZ.memLp hν2)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hint_Z' : Integrable (fun ω ↦ ‖X ω - Z' ω‖ ^ 2) P := by
    have hm : MemLp (fun ω ↦ X ω - Z' ω) 2 P := (hX.memLp hμ2).sub (hZ'.memLp hν2)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hlin_grad :
      ENNReal.ofReal (∫ ω, ‖X ω - gradient F (X ω)‖ ^ 2 ∂P) =
        TauCeti.transportCost quadraticCost μ ν := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_grad
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    calc ∫⁻ ω, ENNReal.ofReal (‖X ω - gradient F (X ω)‖ ^ 2) ∂P
        = ∫⁻ ω, quadraticCost (X ω, gradient F (X ω)) ∂P :=
          lintegral_congr fun ω ↦ (quadraticCost_apply (X ω, gradient F (X ω))).symm
      _ = ∫⁻ x, quadraticCost (x, gradient F x) ∂μ :=
          hX.lintegral_comp (f := fun x ↦ quadraticCost (x, gradient F x))
            (measurable_quadraticCost.comp
              (measurable_id.prodMk (TauCeti.measurable_gradient F))).aemeasurable
      _ = TauCeti.transportCost quadraticCost μ ν :=
          TauCeti.transportMapCost_def.symm.trans hK.transportMapCost_eq
  have hlin_Z' :
      TauCeti.transportCost quadraticCost μ ν ≤ ENNReal.ofReal (∫ ω, ‖X ω - Z' ω‖ ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_Z'
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    calc TauCeti.transportCost quadraticCost μ ν
        ≤ ∫⁻ z, quadraticCost z ∂π' := TauCeti.transportCost_le_lintegral hπ'_coup quadraticCost
      _ = ∫⁻ ω, quadraticCost (X ω, Z' ω) ∂P :=
          lintegral_map' measurable_quadraticCost.aemeasurable hpair_meas
      _ = ∫⁻ ω, ENNReal.ofReal (‖X ω - Z' ω‖ ^ 2) ∂P :=
          lintegral_congr fun ω ↦ quadraticCost_apply (X ω, Z' ω)
  have hcost_le : ∫ ω, ‖X ω - gradient F (X ω)‖ ^ 2 ∂P ≤ ∫ ω, ‖X ω - Z' ω‖ ^ 2 ∂P :=
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp
      (hlin_grad.trans_le hlin_Z')
  have hcov_le : ∫ ω, ⟪X ω, Z' ω⟫_ℝ ∂P ≤ ∫ ω, ⟪X ω, gradient F (X ω)⟫_ℝ ∂P := by
    linarith [integral_norm_sub_sq_eq_moments_sub_two_inner hX hZ hμ2 hν2,
      integral_norm_sub_sq_eq_moments_sub_two_inner hX hZ' hμ2 hν2]
  exact ⟨hK, hK.isMongeMinimizer, hcost_le, hcov_le,
    fun _ hd ↦ fenchelYoung_eq_of_convexOn_differentiableAt hF_conv hd⟩

/-- **Rüschendorf–Rachev Uniqueness Claim (Extended-Real Brenier Potential)**:
if `F : EuclideanSpace ℝ (Fin d) → ℝ` is convex with `HasLaw (gradient F) ν μ` (`μ ≪ volume`,
finite second moments), and `G : EuclideanSpace ℝ (Fin d) → EReal` is a convex extended-real
Brenier potential pushing `μ` to `ν`, then `gradient F =ᵐ[μ] gradient (fun z ↦ (G z).toReal)`. -/
theorem ruschendorf_rachev_ae_eq_ereal {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ_ac : μ ≪ volume) (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF_conv : ConvexOn ℝ Set.univ F)
    (hF_law : HasLaw (gradient F) ν μ) {G : EuclideanSpace ℝ (Fin d) → EReal}
    (hG_epi : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | G p.1 ≤ p.2}) (hG_bot : ∀ x, G x ≠ ⊥)
    (hG_diff : ∀ᵐ x ∂μ, G x ≠ ⊤ ∧ DifferentiableAt ℝ (fun z ↦ (G z).toReal) x)
    (hG_law : HasLaw (gradient fun z ↦ (G z).toReal) ν μ) :
    gradient F =ᵐ[μ] gradient fun z ↦ (G z).toReal := by
  simpa only [EReal.toReal_coe] using TauCeti.gradient_ae_eq_gradient_of_hasLaw hμ2 hν2 hμ_ac
    (convex_epigraph_coe_of_convexOn hF_conv) (fun _ ↦ EReal.coe_ne_bot _)
    (ae_diff_coe_of_convexOn hμ_ac hF_conv)
    (by simpa only [EReal.toReal_coe] using hF_law) hG_epi hG_bot hG_diff hG_law

/-- **Rüschendorf–Rachev Uniqueness Claim (Real-Valued Brenier Potential)**:
if `F, G : EuclideanSpace ℝ (Fin d) → ℝ` are convex potentials on `ℝ^d` whose gradients both push
`μ` to `ν` (`μ ≪ volume`, finite second moments), then `gradient F =ᵐ[μ] gradient G`. -/
theorem ruschendorf_rachev_ae_eq {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ_ac : μ ≪ volume) (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    {F G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_law : HasLaw (gradient F) ν μ)
    (hG_conv : ConvexOn ℝ Set.univ G) (hG_law : HasLaw (gradient G) ν μ) :
    gradient F =ᵐ[μ] gradient G := by
  simpa only [EReal.toReal_coe] using ruschendorf_rachev_ae_eq_ereal hμ_ac hμ2 hν2 hF_conv hF_law
    (convex_epigraph_coe_of_convexOn hG_conv) (fun _ ↦ EReal.coe_ne_bot _)
    (ae_diff_coe_of_convexOn hμ_ac hG_conv) (by simpa only [EReal.toReal_coe] using hG_law)

/-! ### 2. Pointwise Limit Convexity and Lévy–Prokhorov Law Identification -/

/-- Pointwise limits of convex potentials on `EuclideanSpace ℝ (Fin d)` are convex on `ℝ^d`. -/
theorem convexOn_univ_of_tendsto {d : ℕ} {F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {F_inf : EuclideanSpace ℝ (Fin d) → ℝ} (hF_conv : ∀ n, ConvexOn ℝ Set.univ (F n))
    (hF_lim : ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (F_inf x))) :
    ConvexOn ℝ Set.univ F_inf :=
  ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦
    le_of_tendsto_of_tendsto (hF_lim (a • x₁ + b • x₂))
      (((hF_lim x₁).const_smul a).add ((hF_lim x₂).const_smul b))
      (Filter.Eventually.of_forall fun n ↦ (hF_conv n).2 (mem_univ x₁) (mem_univ x₂) ha hb hab)⟩

/-- Triangle inequality for the Lévy–Prokhorov distance between pushforward laws of `W_inf`,
`W n`, and `Y`. -/
theorem levyProkhorovDist_map_le_add {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure P']
    (W_inf W_n : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω' → EuclideanSpace ℝ (Fin d)) :
    levyProkhorovDist (P.map W_inf) (P'.map Y) ≤
      levyProkhorovDist (P.map W_inf) (P.map W_n) + levyProkhorovDist (P.map W_n) (P'.map Y) :=
  levyProkhorovDist_triangle (P.map W_inf) (P.map W_n) (P'.map Y)

/-- **Lévy–Prokhorov Law Identification**: if `W_n : Ω → EuclideanSpace ℝ (Fin d)` converges
`P`-almost surely to `W_inf` and converges in distribution to `Y ~ ν`, then the Lévy–Prokhorov
distance `levyProkhorovDist (P.map W_inf) ν` vanishes and `W_inf` has law `ν` under `P`. -/
theorem hasLaw_limit_of_ae_tendsto_and_tendstoInDistribution {d : ℕ}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W_inf : Ω → EuclideanSpace ℝ (Fin d)}
    {Y : Ω' → EuclideanSpace ℝ (Fin d)} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hW_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ W n ω) atTop (𝓝 (W_inf ω)))
    (hW_dist : TendstoInDistribution W atTop Y (fun _ ↦ P) P') (hY : HasLaw Y ν P') :
    levyProkhorovDist (P.map W_inf) ν = 0 ∧ HasLaw W_inf ν P := by
  have hW_inf_meas : AEMeasurable W_inf P :=
    aemeasurable_of_tendsto_metrizable_ae atTop hW_dist.forall_aemeasurable hW_ae
  have h_ae_dist : TendstoInDistribution W atTop W_inf (fun _ ↦ P) P :=
    tendstoInDistribution_of_ae_tendsto hW_dist.forall_aemeasurable hW_inf_meas hW_ae
  have hof_cont := LevyProkhorov.continuous_ofMeasure_probabilityMeasure
    (Ω := EuclideanSpace ℝ (Fin d))
  let Q_n : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun n ↦
    ⟨P.map (W n), (Measure.isProbabilityMeasure_map_iff (hW_dist.forall_aemeasurable n)).mpr
      inferInstance⟩
  let Q_inf : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    ⟨P.map W_inf, (Measure.isProbabilityMeasure_map_iff hW_inf_meas).mpr inferInstance⟩
  let Q_Y : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    ⟨P'.map Y, (Measure.isProbabilityMeasure_map_iff hW_dist.aemeasurable_limit).mpr inferInstance⟩
  have hLP_inf : Tendsto (fun n ↦ levyProkhorovDist (P.map W_inf) (P.map (W n))) atTop (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.mp ((hof_cont.tendsto Q_inf).comp h_ae_dist.tendsto)).congr
      fun n ↦ by rw [dist_comm, LevyProkhorov.dist_probabilityMeasure_def]; rfl
  have hLP_Y : Tendsto (fun n ↦ levyProkhorovDist (P.map (W n)) ν) atTop (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.mp ((hof_cont.tendsto Q_Y).comp hW_dist.tendsto)).congr
      fun n ↦ by
        rw [LevyProkhorov.dist_probabilityMeasure_def]
        change levyProkhorovDist (P.map (W n)) (P'.map Y) = _
        rw [hY.map_eq]
  have hle_zero : levyProkhorovDist (P.map W_inf) ν ≤ 0 := by
    have hsum := hLP_inf.add hLP_Y; rw [add_zero] at hsum
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hsum (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [← hY.map_eq]; exact levyProkhorovDist_map_le_add P P' W_inf (W n) Y
  have hdist_eq :
      dist (LevyProkhorov.ofMeasure Q_inf) (LevyProkhorov.ofMeasure Q_Y) =
        levyProkhorovDist (P.map W_inf) ν := by
    rw [LevyProkhorov.dist_probabilityMeasure_def]
    change levyProkhorovDist (P.map W_inf) (P'.map Y) = _
    rw [hY.map_eq]
  have hzero : levyProkhorovDist (P.map W_inf) ν = 0 :=
    le_antisymm hle_zero (hdist_eq ▸ dist_nonneg)
  have hQ_eq : Q_inf = Q_Y :=
    congrArg LevyProkhorov.toMeasure (dist_eq_zero.mp (hdist_eq.trans hzero))
  exact ⟨hzero, ⟨hW_inf_meas, (congrArg Subtype.val hQ_eq).trans hY.map_eq⟩⟩

/-! ### 3. Theorem 3 — Optimality of Convex Potential Flows & Non-Convex Sharpness -/

/-- **Optimality of CP-Flows (Extended-Real Brenier Potential)**:
let `G : EuclideanSpace ℝ (Fin d) → EReal` be a Brenier potential for `X ~ μ` and `Y ~ ν`
(`μ ≪ volume`, finite second moments), and let `F_n` be differentiable convex potentials on `ℝ^d`
converging pointwise everywhere to `F_inf` such that `∇ F_n ∘ X → Y` in distribution. Then:
1. `∇ F_inf` is Kantorovich-optimal and Monge-optimal for `quadraticCost`,
2. `∇ F_n(x) → ∇(G.toReal)(x)` for `μ`-almost every `x`, and
3. `∇ F_n(X(ω)) → ∇(G.toReal)(X(ω))` for `P`-almost every `ω`. -/
theorem thm_optimal_ereal {d : ℕ}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω' → EuclideanSpace ℝ (Fin d)}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P')
    (hμ_ac : μ ≪ volume) (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    {G : EuclideanSpace ℝ (Fin d) → EReal}
    (hG_epi : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | G p.1 ≤ p.2}) (hG_bot : ∀ x, G x ≠ ⊥)
    (hG_diff : ∀ᵐ x ∂μ, G x ≠ ⊤ ∧ DifferentiableAt ℝ (fun z ↦ (G z).toReal) x)
    (hG_law : HasLaw (gradient fun z ↦ (G z).toReal) ν μ)
    {F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {F_inf : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_diff : ∀ n, Differentiable ℝ (F n)) (hF_conv : ∀ n, ConvexOn ℝ Set.univ (F n))
    (hF_lim : ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (F_inf x)))
    (h_dist : TendstoInDistribution (fun n ω ↦ gradient (F n) (X ω)) atTop Y (fun _ ↦ P) P') :
    TauCeti.IsKantorovichOptimalTransportMap quadraticCost μ ν (gradient F_inf) ∧
      TauCeti.IsMongeMinimizer quadraticCost μ ν (gradient F_inf) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ gradient (F n) x) atTop
        (𝓝 (gradient (fun z ↦ (G z).toReal) x))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ gradient (F n) (X ω)) atTop
        (𝓝 (gradient (fun z ↦ (G z).toReal) (X ω)))) := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.mp inferInstance
  have hFinf_conv : ConvexOn ℝ Set.univ F_inf := convexOn_univ_of_tendsto hF_conv hF_lim
  have h_ae_μ : ∀ᵐ x ∂μ, Tendsto (fun n ↦ gradient (F n) x) atTop (𝓝 (gradient F_inf x)) := by
    filter_upwards [(thm_diff_convex_converge hF_diff hF_conv hFinf_conv hF_lim).filter_mono
      hμ_ac.ae_le] with _ hx using hx.2
  obtain ⟨_, hLaw_Finf_P⟩ :=
    hasLaw_limit_of_ae_tendsto_and_tendstoInDistribution (ae_comp_of_hasLaw hX h_ae_μ) h_dist hY
  have hLaw_Finf_μ : HasLaw (gradient F_inf) ν μ := by
    refine ⟨(TauCeti.measurable_gradient F_inf).aemeasurable, ?_⟩
    rw [← hX.map_eq, AEMeasurable.map_map_of_aemeasurable
      (TauCeti.measurable_gradient F_inf).aemeasurable hX.aemeasurable]
    exact hLaw_Finf_P.map_eq
  obtain ⟨hK, hM, _, _, _⟩ := integral_inner_le_of_convex_gradient_hasLaw hFinf_conv hX hμ_ac
    hμ2 hν2 hLaw_Finf_μ hLaw_Finf_P
  have hae_eq := ruschendorf_rachev_ae_eq_ereal hμ_ac hμ2 hν2 hFinf_conv hLaw_Finf_μ hG_epi hG_bot
    hG_diff hG_law
  have h_tendsto_μ : ∀ᵐ x ∂μ,
      Tendsto (fun n ↦ gradient (F n) x) atTop (𝓝 (gradient (fun z ↦ (G z).toReal) x)) := by
    filter_upwards [h_ae_μ, hae_eq] with x hlim heq using heq ▸ hlim
  exact ⟨hK, hM, h_tendsto_μ, ae_comp_of_hasLaw hX h_tendsto_μ⟩

/-- **Optimality of CP-Flows (Real-Valued Brenier Potential)**:
let `G : EuclideanSpace ℝ (Fin d) → ℝ` be a convex Brenier potential for `X ~ μ` and `Y ~ ν`
(`μ ≪ volume`, finite second moments, `HasLaw (gradient G) ν μ`), and let `F_n` be differentiable
convex potentials on `ℝ^d` converging pointwise everywhere to `F_inf` such that `∇ F_n ∘ X → Y` in
distribution. Then:
1. `∇ F_inf` is Kantorovich-optimal and Monge-optimal for `quadraticCost`,
2. `∇ F_n(x) → ∇ G(x)` for `μ`-almost every `x`, and
3. `∇ F_n(X(ω)) → ∇ G(X(ω))` for `P`-almost every `ω`. -/
theorem thm_optimal {d : ℕ}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω' → EuclideanSpace ℝ (Fin d)}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P')
    (hμ_ac : μ ≪ volume) (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_conv : ConvexOn ℝ Set.univ G) (hG_law : HasLaw (gradient G) ν μ)
    {F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {F_inf : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_diff : ∀ n, Differentiable ℝ (F n)) (hF_conv : ∀ n, ConvexOn ℝ Set.univ (F n))
    (hF_lim : ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (F_inf x)))
    (h_dist : TendstoInDistribution (fun n ω ↦ gradient (F n) (X ω)) atTop Y (fun _ ↦ P) P') :
    TauCeti.IsKantorovichOptimalTransportMap quadraticCost μ ν (gradient F_inf) ∧
      TauCeti.IsMongeMinimizer quadraticCost μ ν (gradient F_inf) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ gradient (F n) x) atTop (𝓝 (gradient G x))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ gradient (F n) (X ω)) atTop (𝓝 (gradient G (X ω)))) := by
  simpa only [EReal.toReal_coe] using thm_optimal_ereal hX hY hμ_ac hμ2 hν2
    (convex_epigraph_coe_of_convexOn hG_conv) (fun _ ↦ EReal.coe_ne_bot _)
    (ae_diff_coe_of_convexOn hμ_ac hG_conv)
    (by simpa only [EReal.toReal_coe] using hG_law) hF_diff hF_conv hF_lim h_dist

private noncomputable def projCLM2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private noncomputable def stdGaussianPDF2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)

/-- **Sharpness Counterexample Without Convexity**: on `EuclideanSpace ℝ (Fin 2)` equipped with
`stdGaussian (EuclideanSpace ℝ (Fin 2))`, there exist a convex Brenier potential `G(x) = ‖x‖² / 2`
(`∇ G = id`) and smooth (non-convex) potentials `F_n(x) = -‖x‖² / 2` converging pointwise to
`F_inf` whose gradients `∇ F_n(x) = -x` push `μ` to `μ` and converge in distribution to `id`, yet
`∇ F_n` fails to converge `μ`-almost everywhere to `∇ G` and `∇ F_inf` is not a Monge minimizer. -/
theorem exists_not_ae_eq_without_convex :
    let μ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))
    ∃ (G : EuclideanSpace ℝ (Fin 2) → ℝ) (F : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (F_inf : EuclideanSpace ℝ (Fin 2) → ℝ),
      μ ≪ volume ∧ MemLp id 2 μ ∧ ConvexOn ℝ Set.univ G ∧ HasLaw (gradient G) μ μ ∧
      TauCeti.IsKantorovichOptimalTransportMap quadraticCost μ μ (gradient G) ∧
      (∀ n, Differentiable ℝ (F n)) ∧ (∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (F_inf x))) ∧
      TendstoInDistribution (fun n x ↦ gradient (F n) x) atTop id (fun _ ↦ μ) μ ∧
      ¬ (∀ᵐ x ∂μ, Tendsto (fun n ↦ gradient (F n) x) atTop (𝓝 (gradient G x))) ∧
      ¬ TauCeti.IsMongeMinimizer quadraticCost μ μ (gradient F_inf) := by
  intro μ
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 : ℝ) / 2 * ‖x‖ ^ 2
  let F_inf : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (-1 : ℝ) / 2 * ‖x‖ ^ 2
  let F : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ F_inf
  have hμ_dens : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (stdGaussianPDF2 x)) :=
    TauCeti.Probability.stdGaussian_eq_withDensity
  have hμ_ac : μ ≪ volume := hμ_dens ▸ withDensity_absolutelyContinuous _ _
  have hG_conv : ConvexOn ℝ Set.univ G :=
    ((convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2).smul
      (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
  have hG_grad : gradient G = id := funext fun x ↦ by
    simpa [G] using TauCeti.gradient_mul_norm_sq_add 1 0 x
  have hG_law : HasLaw (gradient G) μ μ := hG_grad ▸ HasLaw.id
  have hG_opt : TauCeti.IsKantorovichOptimalTransportMap quadraticCost μ μ (gradient G) := by
    rw [hG_grad]
    exact TauCeti.isKantorovichOptimalTransportMap_id (fun x ↦ by simp [quadraticCost_apply]) μ
  have hFinf_diff : Differentiable ℝ F_inf := fun x ↦
    ((TauCeti.hasGradientAt_mul_norm_sq_add (-1) 0 x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp [F_inf])).differentiableAt
  have hFinf_grad : gradient F_inf = fun x ↦ -x := funext fun x ↦ by
    simpa [F_inf] using TauCeti.gradient_mul_norm_sq_add (-1) 0 x
  have hneg_law : HasLaw (gradient F_inf) μ μ := by
    rw [hFinf_grad]
    exact ⟨measurable_neg.aemeasurable, by
      simpa using ProbabilityTheory.stdGaussian_map
        (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2)))⟩
  have h_dist : TendstoInDistribution (fun n x ↦ gradient (F n) x) atTop id (fun _ ↦ μ) μ :=
    tendstoInDistribution_of_identDistrib 0 (fun _ ↦ IdentDistrib.refl hneg_law.aemeasurable)
      ⟨hneg_law.aemeasurable, measurable_id.aemeasurable, hneg_law.map_eq.trans Measure.map_id.symm⟩
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | (0 : ℝ) < x 0}
  have hU_open : IsOpen U := isOpen_Ioi.preimage (projCLM2 0).continuous
  have hμU_pos : μ U ≠ 0 := by
    have hvol_U : volume U ≠ 0 := hU_open.measure_ne_zero volume
      ⟨!₂[(1 : ℝ), 0], by change (0 : ℝ) < !₂[(1 : ℝ), 0] 0; norm_num⟩
    have hp_meas : Measurable fun x ↦ ENNReal.ofReal (stdGaussianPDF2 x) :=
      (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_norm.pow 2).neg.div_const 2))).measurable.ennreal_ofReal
    intro h0
    rw [hμ_dens, withDensity_apply _ hU_open.measurableSet, lintegral_eq_zero_iff hp_meas] at h0
    have huniv :
        ({x | ENNReal.ofReal (stdGaussianPDF2 x) = 0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) =
          Set.univ := by
      ext x; simp only [mem_compl_iff, mem_ofPred_eq, mem_univ, iff_true, ENNReal.ofReal_eq_zero,
        not_le]; dsimp [stdGaussianPDF2]; positivity
    have hres0 : (volume.restrict U) Set.univ = 0 := huniv ▸ ae_iff.mp h0
    exact hvol_U (Measure.restrict_apply_univ U ▸ hres0)
  have hnot_ae : ¬ (∀ᵐ x ∂μ, Tendsto (fun n ↦ gradient (F n) x) atTop (𝓝 (gradient G x))) := by
    intro hae
    have hsub : U ⊆ {x | ¬ Tendsto (fun n ↦ gradient (F n) x) atTop (𝓝 (gradient G x))} :=
      fun x hx hlim ↦ by
        have heq : gradient F_inf x = gradient G x := tendsto_nhds_unique tendsto_const_nhds hlim
        rw [hFinf_grad, hG_grad, id_eq] at heq
        have hx0 : -(x 0) = x 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
        have hpos : (0 : ℝ) < x 0 := hx
        linarith
    exact hμU_pos (measure_mono_null hsub (ae_iff.mp hae))
  have hnot_monge : ¬ TauCeti.IsMongeMinimizer quadraticCost μ μ (gradient F_inf) := by
    intro hM
    have hcost0 : TauCeti.transportMapCost quadraticCost μ (gradient F_inf) = 0 := by
      rw [hM.transportMapCost_eq, TauCeti.mongeCost_self_eq_zero]
      intro x; simp [quadraticCost_apply]
    have hmeas_cost : Measurable fun x ↦ quadraticCost (x, gradient F_inf x) :=
      measurable_quadraticCost.comp (measurable_id.prodMk (TauCeti.measurable_gradient F_inf))
    rw [TauCeti.transportMapCost_def, lintegral_eq_zero_iff hmeas_cost] at hcost0
    have hsub : U ⊆ {x | quadraticCost (x, gradient F_inf x) ≠ 0} := fun x hx h0 ↦ by
      rw [quadraticCost_apply, hFinf_grad, ENNReal.ofReal_eq_zero] at h0
      have hpos0 : (0 : ℝ) < x 0 := hx
      have hsq_pos : 0 < ‖x - -x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have hcoord : (x - -x) 0 = 2 * x 0 := by simp; ring
        nlinarith [sq_nonneg ((x - -x) 1)]
      linarith
    exact hμU_pos (measure_mono_null hsub (ae_iff.mp hcost0))
  exact ⟨G, F, F_inf, hμ_ac, ProbabilityTheory.IsGaussian.memLp_two_id, hG_conv, hG_law, hG_opt,
    fun _ ↦ hFinf_diff, fun _ ↦ tendsto_const_nhds, h_dist, hnot_ae, hnot_monge⟩

/-! ### 4. Concrete `d = 2` Intended-Domain Joint Non-Vacuity Witness -/

private noncomputable def diagScale23CLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • (projCLM2 0).smulRight (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) +
    (3 : ℝ) • (projCLM2 1).smulRight (!₂[0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 2))

private lemma diagScale23CLM_apply (x : EuclideanSpace ℝ (Fin 2)) :
    diagScale23CLM x = !₂[2 * x 0, 3 * x 1] := by
  ext i; fin_cases i <;> simp [diagScale23CLM, projCLM2]

private lemma hasGradientAt_anisotropicQuad2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2 + (3 / 2 : ℝ) * z 1 ^ 2)
      (diagScale23CLM x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf := (((projCLM2 0).hasFDerivAt (x := x)).pow 2).add
    ((((projCLM2 1).hasFDerivAt (x := x)).pow 2).const_mul (3 / 2 : ℝ))
  refine hf.congr_fderiv ?_
  ext v; simp [projCLM2, diagScale23CLM_apply, PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- **Joint `d = 2` Intended-Domain Witness**: on `EuclideanSpace ℝ (Fin 2)` with standard Gaussian
source `μ = stdGaussian (EuclideanSpace ℝ (Fin 2))`, anisotropic quadratic Brenier potential
`G(x) = x₀² + (3 / 2) x₁²` (`∇ G(x) = (2 x₀, 3 x₁)`), target Gaussian `ν = μ.map (∇ G)`, and
strongly convex CP-Flow potentials `F_n = cpPotential (1 / (n + 1)) G`, all hypotheses and
conclusions of `thm_optimal`, `bijective_cpFlow`, `det_fderiv_cpFlow_pos`, and
`map_cpFlow_withDensity_eq` hold simultaneously on a single non-degenerate 2D system. -/
theorem exists_d2_cpflow_joint_witness :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin 2))) (pX : EuclideanSpace ℝ (Fin 2) → ℝ)
      (G : EuclideanSpace ℝ (Fin 2) → ℝ) (α : ℕ → ℝ) (F : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν) (hG_conv : ConvexOn ℝ Set.univ G),
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (pX x)) ∧
      μ ≪ volume ∧ MemLp id 2 μ ∧ MemLp id 2 ν ∧ ContDiff ℝ 2 G ∧ HasLaw (gradient G) ν μ ∧
      gradient G !₂[1, 1] = !₂[2, 3] ∧ (∀ n, 0 < α n ∧ F n = cpPotential (α n) G) ∧
      (∀ n, Differentiable ℝ (F n) ∧ ConvexOn ℝ Set.univ (F n)) ∧
      (∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (G x))) ∧
      TendstoInDistribution (fun n x ↦ gradient (F n) x) atTop id (fun _ ↦ μ) ν ∧
      TauCeti.IsKantorovichOptimalTransportMap quadraticCost μ ν (gradient G) ∧
      TauCeti.IsMongeMinimizer quadraticCost μ ν (gradient G) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ gradient (F n) x) atTop (𝓝 (gradient G x))) ∧
      (∀ n, Function.Bijective (cpFlow (α n) G)) ∧
      (∀ n x, 0 < (fderiv ℝ (cpFlow (α n) G) x).det) ∧
      (∀ n (hα : 0 < α n), Measure.map (cpFlow (α n) G) μ =
        volume.withDensity (fun y ↦ ENNReal.ofReal (cpFlowDensity (α n) G hα hG_conv pX y))) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 + (3 / 2 : ℝ) * x 1 ^ 2
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) := μ.map (gradient G)
  let α : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let F : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n ↦ cpPotential (α n) G
  have hμ_dens : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (stdGaussianPDF2 x)) :=
    TauCeti.Probability.stdGaussian_eq_withDensity
  have hμ_ac : μ ≪ volume := hμ_dens ▸ withDensity_absolutelyContinuous _ _
  have hμ2 : MemLp id 2 μ := ProbabilityTheory.IsGaussian.memLp_two_id
  have hG_smooth : ContDiff ℝ 2 G :=
    ((projCLM2 0).contDiff.pow 2).add (contDiff_const.mul ((projCLM2 1).contDiff.pow 2))
  have hG_diff : Differentiable ℝ G := hG_smooth.differentiable (by decide)
  have hG_grad : gradient G = diagScale23CLM :=
    funext fun x ↦ (hasGradientAt_anisotropicQuad2 x).gradient
  have hG_conv : ConvexOn ℝ Set.univ G := by
    have hsq2 : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := Even.convexOn_pow (by decide)
    exact (hsq2.comp_linearMap (projCLM2 0).toLinearMap).add
      ((hsq2.comp_linearMap (projCLM2 1).toLinearMap).smul (by norm_num : (0 : ℝ) ≤ 3 / 2))
  have hG_law : HasLaw (gradient G) ν μ :=
    ⟨by rw [hG_grad]; exact diagScale23CLM.continuous.measurable.aemeasurable, rfl⟩
  have hν_prob : IsProbabilityMeasure ν := hG_law.isProbabilityMeasure_iff.mp inferInstance
  have hν2 : MemLp id 2 ν := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id hG_law.aemeasurable, hG_grad]
    exact diagScale23CLM.comp_memLp' hμ2
  have hG_eval : gradient G !₂[1, 1] = !₂[2, 3] := by
    rw [hG_grad, diagScale23CLM_apply]; ext i; fin_cases i <;> norm_num
  have hα_pos : ∀ n, 0 < α n := fun n ↦ by dsimp [α]; positivity
  have hF_diff : ∀ n, Differentiable ℝ (F n) := fun n x ↦ by
    have hq : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ α n / 2 * ‖z‖ ^ 2) x :=
      ((TauCeti.hasGradientAt_mul_norm_sq_add (α n) 0 x).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by simp)).differentiableAt
    dsimp only [F]; rw [cpPotential_def (α n) G]; exact hq.add (hG_diff x)
  have hF_conv : ∀ n, ConvexOn ℝ Set.univ (F n) := fun n ↦
    ((((convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2).smul
      (by have := hα_pos n; positivity : 0 ≤ α n / 2)).add hG_conv).congr
      fun x _ ↦ (cpPotential_apply (α n) G x).symm
  have hα_lim : Tendsto α atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hF_lim : ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (G x)) := fun x ↦ by
    simpa [F, cpPotential_apply] using
      (((hα_lim.div_const 2).mul_const (‖x‖ ^ 2)).add (tendsto_const_nhds (x := G x)))
  have hgrad_lim_all : ∀ x, Tendsto (fun n ↦ gradient (F n) x) atTop (𝓝 (gradient G x)) :=
    fun x ↦ by
      have heq : (fun n ↦ gradient (F n) x) = fun n ↦ α n • x + gradient G x :=
        funext fun n ↦ (cpFlow_apply (α n) G x).symm.trans
          (cpFlow_eq_smul_add_gradient (α n) (hG_diff x))
      rw [heq]; simpa using (hα_lim.smul_const x).add tendsto_const_nhds
  have h_dist : TendstoInDistribution (fun n x ↦ gradient (F n) x) atTop id (fun _ ↦ μ) ν := by
    have h_ae : TendstoInDistribution (fun n x ↦ gradient (F n) x) atTop (gradient G)
        (fun _ ↦ μ) μ :=
      tendstoInDistribution_of_ae_tendsto
        (fun n ↦ (TauCeti.measurable_gradient (F n)).aemeasurable)
        hG_law.aemeasurable (Filter.Eventually.of_forall hgrad_lim_all)
    refine ⟨h_ae.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
    have hprob_eq : (⟨ν.map id, (Measure.isProbabilityMeasure_map_iff
          measurable_id.aemeasurable).mpr hν_prob⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) =
        ⟨μ.map (gradient G), (Measure.isProbabilityMeasure_map_iff
          hG_law.aemeasurable).mpr inferInstance⟩ := Subtype.ext Measure.map_id
    rw [hprob_eq]; exact h_ae.tendsto
  obtain ⟨hK, hM, h_tendsto_μ, _⟩ := thm_optimal HasLaw.id HasLaw.id hμ_ac hμ2 hν2
    hG_conv hG_law hF_diff hF_conv hF_lim h_dist
  refine ⟨μ, ν, stdGaussianPDF2, G, α, F, inferInstance, hν_prob, hG_conv, hμ_dens, hμ_ac, hμ2,
    hν2, hG_smooth, hG_law, hG_eval, fun n ↦ ⟨hα_pos n, rfl⟩,
    fun n ↦ ⟨hF_diff n, hF_conv n⟩, hF_lim, h_dist, hK, hM, h_tendsto_μ,
    fun n ↦ bijective_cpFlow (hα_pos n) hG_conv hG_diff,
    fun n x ↦ det_fderiv_cpFlow_pos (hα_pos n) hG_conv hG_smooth x,
    fun n hα ↦ hμ_dens ▸ map_cpFlow_withDensity_eq volume hα hG_conv hG_smooth stdGaussianPDF2⟩

end Papers.arxiv_2012_05942
