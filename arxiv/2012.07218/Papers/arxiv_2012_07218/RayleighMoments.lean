module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunlong Cai, Ming-Min Zhao, Kaidi Xu, Rui
   Zhang, "Intelligent Reflecting Surface Aided Full-Duplex Communication: Passive Beamforming
   and Deployment Design", arXiv:2012.07218 (v1), https://arxiv.org/abs/2012.07218, DOI:
   https://doi.org/10.1109/TWC.2021.3095939. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07218.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.Distributions.Chi.Moments
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.StrongLaw

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Rayleigh Fading Moments, Strong-Law Limits, and Channel Processes

Formalizes the probabilistic Rayleigh fading preliminaries used in Section III and Appendices A–C
of Cai, Zhao, Xu, and Zhang (`arXiv:2012.07218v1`) under standard Lean axioms:

1. **Exact Rayleigh moments from proper complex Gaussians**: first and second modulus moments
   $\mathbb{E}[\|Z\|] = \frac{\sqrt{\pi}\,\varrho}{2}$ and $\mathbb{E}[\|Z\|^2] = \varrho^2$ for
   $Z \sim \mathcal{CN}(0, \varrho^2)$ modeled via
   `TauCeti.Probability.properComplexGaussianMeasure`.
2. **Strong-law limits and Cauchy–Schwarz cascaded bounds**: almost-sure convergence of empirical
   product-modulus and squared-product-modulus averages via
   `ProbabilityTheory.strong_law_ae_real`, deterministic Cauchy–Schwarz bounds for cascaded
   channels, and zero-mean triple strong-law cancellation for cross-interference inner products.
3. **Rayleigh channel processes and canonical product-measure realizations**:
   `RayleighChannelProcess` (Case 1), `Case2RayleighProcess` (Case 2),
   `Case3RayleighProcess` (Case 3), and `canonicalRayleighChannelProcess`.

## Main declarations

- `Papers.arxiv_2012_07218.integral_norm_rayleigh`,
  `Papers.arxiv_2012_07218.integral_norm_sq_rayleigh`,
  `Papers.arxiv_2012_07218.integral_eval_rayleigh_eq_zero`.
- `Papers.arxiv_2012_07218.tendsto_avg_norm_mul_ae`,
  `Papers.arxiv_2012_07218.tendsto_avg_norm_sq_mul_ae`,
  `Papers.arxiv_2012_07218.tendsto_avg_zero_mean_triple_ae`,
  `Papers.arxiv_2012_07218.norm_sq_star_dotProduct_cascadedChannel_le`.
- `Papers.arxiv_2012_07218.RayleighChannelProcess`,
  `Papers.arxiv_2012_07218.Case2RayleighProcess`,
  `Papers.arxiv_2012_07218.Case3RayleighProcess`,
  `Papers.arxiv_2012_07218.canonicalRayleighChannelProcess`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2012.07218v1`):
- `\label{theorem_1}`, Section III-A.3 (`:482`): Rayleigh
  fading channel specifications $\mathcal{CN}(\mathbf{0}, \varrho^2 \mathbf{I})$ across Cases 1–3.
- `\label{proof_of_The1}`, `\label{appendixBB}`: Rayleigh product-modulus
  expectations, strong-law limits, and cross-interference cancellation.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for asymptotic formula notes in
Section III and Appendices A–C.
-/

@[expose] public section

open Filter Function Matrix MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ComplexOrder Topology

namespace Papers.arxiv_2012_07218

/-! ### Exact Rayleigh Moments from Proper Complex Gaussian Laws -/

private theorem posSemidef_smul_one_unit (ϱ : ℝ) :
    (((ϱ ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))).PosSemidef := by
  have heq : ((ϱ ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ)) =
      (ϱ ^ 2 : ℝ) • (1 : Matrix Unit Unit ℂ) := by
    ext
    simp
  rw [heq]
  exact Matrix.PosSemidef.one.smul (sq_nonneg ϱ)

private theorem hasLaw_norm_rayleigh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Unit → ℂ} {ϱ : ℝ} (hϱ : 0 < ϱ)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((ϱ ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ) :
    HasLaw (fun ω ↦ ‖Z ω ()‖) (chiMeasure 2 (Real.sqrt (ϱ ^ 2 / 2))) μ := by
  have hC := posSemidef_smul_one_unit ϱ
  have hre : ((((ϱ ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) () ()).re = ϱ ^ 2 := by
    simp [sq]
  have hi : 0 < ((((ϱ ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) () ()).re := by
    rw [hre]
    positivity
  simpa only [Pi.zero_apply, sub_zero, hre] using
    hZ.norm_sub_eval_properComplexGaussianMeasure hC () hi

private theorem integrable_norm_rayleigh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Unit → ℂ} {ϱ : ℝ} (hϱ : 0 < ϱ)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((ϱ ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ) :
    Integrable (fun ω ↦ ‖Z ω ()‖) μ := by
  have hlaw := hasLaw_norm_rayleigh hϱ hZ
  simpa using hlaw.integrable_fun_comp (integrable_pow_chiMeasure 2 (Real.sqrt (ϱ ^ 2 / 2)) 1)

private theorem integrable_norm_sq_rayleigh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Unit → ℂ} {ϱ : ℝ} (hϱ : 0 < ϱ)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((ϱ ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ) :
    Integrable (fun ω ↦ ‖Z ω ()‖ ^ 2) μ := by
  have hlaw := hasLaw_norm_rayleigh hϱ hZ
  exact hlaw.integrable_fun_comp (integrable_pow_chiMeasure 2 (Real.sqrt (ϱ ^ 2 / 2)) 2)

/-- Zero mean of a circularly symmetric complex Gaussian variable
$Z \sim \mathcal{CN}(0, \varrho^2)$ evaluated at `()`. -/
theorem integral_eval_rayleigh_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Unit → ℂ} {ϱ : ℝ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((ϱ ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ) :
    ∫ ω, Z ω () ∂μ = 0 := by
  let ν := properComplexGaussianMeasure (0 : Unit → ℂ) ((ϱ ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))
  have hint_eval : Integrable (fun z : Unit → ℂ ↦ z ()) ν :=
    (memLp_apply_properComplexGaussianMeasure 0 _ () 1 (by simp)).integrable le_rfl
  have hint_id : Integrable (id : (Unit → ℂ) → (Unit → ℂ)) ν :=
    integrable_pi_iff.mpr fun _ ↦ hint_eval
  have heval : ∫ ω, Z ω () ∂μ = ∫ z, z () ∂ν :=
    hZ.integral_comp (f := fun z : Unit → ℂ ↦ z ())
      (continuous_apply ()).measurable.aestronglyMeasurable
  rw [heval]
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℂ) ()).integral_comp_comm
    hint_id
  simpa [ν, integral_id_properComplexGaussianMeasure] using hproj

/-- First moment of the Rayleigh modulus $\|Z()\|$ of a circularly symmetric complex Gaussian
variable $Z \sim \mathcal{CN}(0, \varrho^2)$ with $\varrho > 0$:
$\mathbb{E}[\|Z()\|] = \frac{\sqrt{\pi}\,\varrho}{2}$. -/
theorem integral_norm_rayleigh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Unit → ℂ} {ϱ : ℝ} (hϱ : 0 < ϱ)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((ϱ ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ) :
    ∫ ω, ‖Z ω ()‖ ∂μ = Real.sqrt Real.pi * ϱ / 2 := by
  have hlaw := hasLaw_norm_rayleigh hϱ hZ
  have hs : 0 < Real.sqrt (ϱ ^ 2 / 2) := by positivity
  rw [hlaw.integral_eq, integral_id_chiMeasure (by norm_num) hs]
  have hsqrt : Real.sqrt (ϱ ^ 2 / 2) * Real.sqrt 2 = ϱ := by
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : ϱ ^ 2 / 2 * 2 = ϱ ^ 2 := by ring
    rw [hmul, Real.sqrt_sq hϱ.le]
  have hGamma32 : Real.Gamma ((2 + 1 : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
    have heq : ((2 + 1 : ℝ) / 2) = 1 / 2 + 1 := by ring
    rw [heq, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hGamma1 : Real.Gamma ((2 : ℝ) / 2) = 1 := by
    norm_num [Real.Gamma_one]
  rw [hsqrt, hGamma32, hGamma1]
  ring

/-- Second moment of the Rayleigh modulus $\|Z()\|$ of a circularly symmetric complex Gaussian
variable $Z \sim \mathcal{CN}(0, \varrho^2)$ with $\varrho > 0$:
$\mathbb{E}[\|Z()\|^2] = \varrho^2$. -/
theorem integral_norm_sq_rayleigh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Unit → ℂ} {ϱ : ℝ} (hϱ : 0 < ϱ)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((ϱ ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ) :
    ∫ ω, ‖Z ω ()‖ ^ 2 ∂μ = ϱ ^ 2 := by
  have hlaw := hasLaw_norm_rayleigh hϱ hZ
  have hs : 0 < Real.sqrt (ϱ ^ 2 / 2) := by positivity
  have heq := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2)
    (continuous_pow 2).measurable.aestronglyMeasurable
  change (∫ ω, ‖Z ω ()‖ ^ 2 ∂μ) = ∫ x, x ^ 2 ∂chiMeasure 2 (Real.sqrt (ϱ ^ 2 / 2)) at heq
  rw [heq, integral_sq_chiMeasure (by norm_num) hs, Real.sq_sqrt (by positivity)]
  ring

/-! ### Product-Modulus Strong Law, Cauchy–Schwarz Bound, and Cross-Interference Cancellation -/

private theorem identDistrib_pair_of_sum_elim {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → Unit → ℂ} {νX νY : Measure (Unit → ℂ)}
    (hX : ∀ n, HasLaw (X n) νX μ) (hY : ∀ n, HasLaw (Y n) νY μ)
    (hindep : iIndepFun (Sum.elim X Y) μ) (n : ℕ) :
    IdentDistrib (fun ω ↦ (X n ω, Y n ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hlaw_pair (k : ℕ) : HasLaw (fun ω ↦ (X k ω, Y k ω)) (νX.prod νY) μ := by
    have hXYk : X k ⟂ᵢ[μ] Y k :=
      hindep.indepFun (i := Sum.inl k) (j := Sum.inr k) Sum.inl_ne_inr
    refine ⟨(hX k).aemeasurable.prodMk (hY k).aemeasurable, ?_⟩
    rw [hXYk.map_prod_eq_prod_map_map (hX k).aemeasurable (hY k).aemeasurable,
      (hX k).map_eq, (hY k).map_eq]
  exact (hlaw_pair n).identDistrib (hlaw_pair 0)

private theorem pairwise_indepFun_pair_of_sum_elim {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → Unit → ℂ} {νX νY : Measure (Unit → ℂ)}
    (hX : ∀ n, HasLaw (X n) νX μ) (hY : ∀ n, HasLaw (Y n) νY μ)
    (hindep : iIndepFun (Sum.elim X Y) μ) :
    Pairwise ((· ⟂ᵢ[μ] ·) on fun n ω ↦ (X n ω, Y n ω)) := by
  have hae : ∀ s : ℕ ⊕ ℕ, AEMeasurable (Sum.elim X Y s) μ := by
    rintro (n | n)
    · exact (hX n).aemeasurable
    · exact (hY n).aemeasurable
  intro m n hmn
  exact hindep.indepFun_prodMk_prodMk₀ hae (Sum.inl m) (Sum.inr m) (Sum.inl n) (Sum.inr n)
    (by simp [hmn]) Sum.inl_ne_inr Sum.inr_ne_inl (by simp [hmn])

/-- **Product-modulus Strong Law of Large Numbers.**
For independent i.i.d. circularly symmetric complex Gaussian sequences
$X_n \sim \mathcal{CN}(0, \varrho_X^2)$ and $Y_n \sim \mathcal{CN}(0, \varrho_Y^2)$, the empirical
product-modulus average converges almost surely to $\frac{\pi\,\varrho_X \varrho_Y}{4}$. -/
theorem tendsto_avg_norm_mul_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → Unit → ℂ} {ϱX ϱY : ℝ} (hϱX : 0 < ϱX) (hϱY : 0 < ϱY)
    (hX : ∀ n, HasLaw (X n)
      (properComplexGaussianMeasure 0 ((ϱX ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ)
    (hY : ∀ n, HasLaw (Y n)
      (properComplexGaussianMeasure 0 ((ϱY ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ)
    (hindep : iIndepFun (Sum.elim X Y) μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun M : ℕ ↦ (∑ n ∈ Finset.range M, ‖X n ω ()‖ * ‖Y n ω ()‖) / (M : ℝ))
      atTop (𝓝 (Real.pi * ϱX * ϱY / 4)) := by
  let φ : (Unit → ℂ) × (Unit → ℂ) → ℝ := fun p ↦ ‖p.1 ()‖ * ‖p.2 ()‖
  have hφ_meas : Measurable φ :=
    (continuous_norm.measurable.comp ((measurable_pi_apply ()).comp measurable_fst)).mul
      (continuous_norm.measurable.comp ((measurable_pi_apply ()).comp measurable_snd))
  let U : ℕ → Ω → ℝ := fun n ω ↦ ‖X n ω ()‖ * ‖Y n ω ()‖
  have hm_norm : Measurable (fun z : Unit → ℂ ↦ ‖z ()‖) :=
    continuous_norm.measurable.comp (measurable_pi_apply ())
  have hXY0 : (fun ω ↦ ‖X 0 ω ()‖) ⟂ᵢ[μ] (fun ω ↦ ‖Y 0 ω ()‖) :=
    (hindep.indepFun (i := Sum.inl 0) (j := Sum.inr 0) Sum.inl_ne_inr).comp hm_norm hm_norm
  have hintX0 := integrable_norm_rayleigh hϱX (hX 0)
  have hintY0 := integrable_norm_rayleigh hϱY (hY 0)
  have hintU0 : Integrable (U 0) μ := IndepFun.integrable_mul hXY0 hintX0 hintY0
  have hindepU : Pairwise ((· ⟂ᵢ[μ] ·) on U) := by
    intro m n hmn
    exact (pairwise_indepFun_pair_of_sum_elim hX hY hindep hmn).comp hφ_meas hφ_meas
  have hidentU : ∀ n, IdentDistrib (U n) (U 0) μ μ := fun n ↦
    (identDistrib_pair_of_sum_elim hX hY hindep n).comp hφ_meas
  have hmean : ∫ ω, U 0 ω ∂μ = Real.pi * ϱX * ϱY / 4 := by
    rw [show (∫ ω, U 0 ω ∂μ) = ∫ ω, ‖X 0 ω ()‖ * ‖Y 0 ω ()‖ ∂μ from rfl,
      IndepFun.integral_fun_mul_eq_mul_integral hXY0 hintX0.aestronglyMeasurable
        hintY0.aestronglyMeasurable,
      integral_norm_rayleigh hϱX (hX 0), integral_norm_rayleigh hϱY (hY 0)]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    calc
      (Real.sqrt Real.pi * ϱX / 2) * (Real.sqrt Real.pi * ϱY / 2)
        = (Real.sqrt Real.pi * Real.sqrt Real.pi) * ϱX * ϱY / 4 := by ring
      _ = Real.pi * ϱX * ϱY / 4 := by rw [hsq]
  simpa [U, hmean] using strong_law_ae_real U hintU0 hindepU hidentU

/-- **Squared product-modulus Strong Law of Large Numbers.**
For independent i.i.d. circularly symmetric complex Gaussian sequences
$X_n \sim \mathcal{CN}(0, \varrho_X^2)$ and $Y_n \sim \mathcal{CN}(0, \varrho_Y^2)$, the empirical
squared-product-modulus average converges almost surely to $\varrho_X^2 \varrho_Y^2$. -/
theorem tendsto_avg_norm_sq_mul_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → Unit → ℂ} {ϱX ϱY : ℝ} (hϱX : 0 < ϱX) (hϱY : 0 < ϱY)
    (hX : ∀ n, HasLaw (X n)
      (properComplexGaussianMeasure 0 ((ϱX ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ)
    (hY : ∀ n, HasLaw (Y n)
      (properComplexGaussianMeasure 0 ((ϱY ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ)
    (hindep : iIndepFun (Sum.elim X Y) μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun M : ℕ ↦ (∑ n ∈ Finset.range M, ‖X n ω ()‖ ^ 2 * ‖Y n ω ()‖ ^ 2) / (M : ℝ))
      atTop (𝓝 (ϱX ^ 2 * ϱY ^ 2)) := by
  let hm_sq : Measurable (fun z : Unit → ℂ ↦ ‖z ()‖ ^ 2) :=
    (continuous_pow 2).measurable.comp (continuous_norm.measurable.comp (measurable_pi_apply ()))
  let φ : (Unit → ℂ) × (Unit → ℂ) → ℝ := fun p ↦ ‖p.1 ()‖ ^ 2 * ‖p.2 ()‖ ^ 2
  have hφ_meas : Measurable φ := (hm_sq.comp measurable_fst).mul (hm_sq.comp measurable_snd)
  let U : ℕ → Ω → ℝ := fun n ω ↦ ‖X n ω ()‖ ^ 2 * ‖Y n ω ()‖ ^ 2
  have hXY0 : (fun ω ↦ ‖X 0 ω ()‖ ^ 2) ⟂ᵢ[μ] (fun ω ↦ ‖Y 0 ω ()‖ ^ 2) :=
    (hindep.indepFun (i := Sum.inl 0) (j := Sum.inr 0) Sum.inl_ne_inr).comp hm_sq hm_sq
  have hintX0 := integrable_norm_sq_rayleigh hϱX (hX 0)
  have hintY0 := integrable_norm_sq_rayleigh hϱY (hY 0)
  have hintU0 : Integrable (U 0) μ := IndepFun.integrable_mul hXY0 hintX0 hintY0
  have hindepU : Pairwise ((· ⟂ᵢ[μ] ·) on U) := by
    intro m n hmn
    exact (pairwise_indepFun_pair_of_sum_elim hX hY hindep hmn).comp hφ_meas hφ_meas
  have hidentU : ∀ n, IdentDistrib (U n) (U 0) μ μ := fun n ↦
    (identDistrib_pair_of_sum_elim hX hY hindep n).comp hφ_meas
  have hmean : ∫ ω, U 0 ω ∂μ = ϱX ^ 2 * ϱY ^ 2 := by
    rw [show (∫ ω, U 0 ω ∂μ) = ∫ ω, ‖X 0 ω ()‖ ^ 2 * ‖Y 0 ω ()‖ ^ 2 ∂μ from rfl,
      IndepFun.integral_fun_mul_eq_mul_integral hXY0 hintX0.aestronglyMeasurable
        hintY0.aestronglyMeasurable,
      integral_norm_sq_rayleigh hϱX (hX 0), integral_norm_sq_rayleigh hϱY (hY 0)]
  simpa [U, hmean] using strong_law_ae_real U hintU0 hindepU hidentU

/-- **Deterministic Cauchy–Schwarz bound for cascaded IRS inner products.**
For any unit-modulus vector $\boldsymbol{\theta} \in \mathbb{C}^M$ and channel realizations
$f_1, f_2 \in \mathbb{C}^M$,
$\|\mathrm{cascadedChannel}(f_1, f_2)^H \boldsymbol{\theta}\|^2 \le M \sum_{i} \|f_{1,i}\|^2
\|f_{2,i}\|^2$. -/
theorem norm_sq_star_dotProduct_cascadedChannel_le {M : ℕ} (f₁ f₂ θ : Fin M → ℂ)
    (hθ : IsUnitModulus θ) :
    ‖star (cascadedChannel f₁ f₂) ⬝ᵥ θ‖ ^ 2 ≤ (M : ℝ) * ∑ i : Fin M, ‖f₁ i‖ ^ 2 * ‖f₂ i‖ ^ 2 := by
  have h1 : ‖star (cascadedChannel f₁ f₂) ⬝ᵥ θ‖ ≤ ∑ i : Fin M, ‖f₁ i‖ * ‖f₂ i‖ := by
    calc
      ‖star (cascadedChannel f₁ f₂) ⬝ᵥ θ‖
        = ‖∑ i : Fin M, star (cascadedChannel f₁ f₂ i) * θ i‖ := rfl
      _ ≤ ∑ i : Fin M, ‖star (cascadedChannel f₁ f₂ i) * θ i‖ := norm_sum_le _ _
      _ = ∑ i : Fin M, ‖f₁ i‖ * ‖f₂ i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_star, cascadedChannel_apply, norm_mul, norm_star, hθ i, mul_one]
  have hcs : (∑ i : Fin M, (‖f₁ i‖ * ‖f₂ i‖) * (1 : ℝ)) ^ 2 ≤
      (∑ i : Fin M, (‖f₁ i‖ * ‖f₂ i‖) ^ 2) * (∑ _i : Fin M, (1 : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖f₁ i‖ * ‖f₂ i‖) (fun _ ↦ (1 : ℝ))
  have h2 : (∑ i : Fin M, ‖f₁ i‖ * ‖f₂ i‖) ^ 2 ≤
      (M : ℝ) * ∑ i : Fin M, ‖f₁ i‖ ^ 2 * ‖f₂ i‖ ^ 2 := by
    simpa [mul_pow, mul_comm (M : ℝ)] using hcs
  have hsq : ‖star (cascadedChannel f₁ f₂) ⬝ᵥ θ‖ ^ 2 ≤ (∑ i : Fin M, ‖f₁ i‖ * ‖f₂ i‖) ^ 2 := by
    nlinarith [norm_nonneg (star (cascadedChannel f₁ f₂) ⬝ᵥ θ)]
  exact hsq.trans h2

/-- Unit-modulus normalization `if z = 0 then 1 else z / ‖z‖`. -/
noncomputable def unitPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

theorem unitPhase_def (z : ℂ) :
    unitPhase z = if z = 0 then 1 else z / (‖z‖ : ℂ) := rfl

theorem norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  simp only [unitPhase]
  split_ifs with hz
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr hz)]

theorem measurable_unitPhase : Measurable unitPhase :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_id.div (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable))

/-- Zero-mean Strong Law for cross-interference inner products: when $Z_n \sim \mathcal{CN}(0,
\varrho_Z^2)$ is independent of $(X_n, Y_n)$ across an i.i.d. triple sequence, any product
$\alpha(Z_n) \cdot \beta(X_n, Y_n)$ with zero-mean factor $\alpha(Z_n)$ (`id` or `star`)
and $\|\beta(x, y)\| = \|x\|$ has empirical average converging almost surely to $0$. -/
theorem tendsto_avg_zero_mean_triple_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Fin 3 × ℕ → Ω → Unit → ℂ} {ϱ0 ϱ1 ϱ2 : ℝ}
    (hϱ0 : 0 < ϱ0) (hϱ2 : 0 < ϱ2)
    (h0 : ∀ n, HasLaw (F (0, n))
      (properComplexGaussianMeasure 0 ((ϱ0 ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ)
    (h1 : ∀ n, HasLaw (F (1, n))
      (properComplexGaussianMeasure 0 ((ϱ1 ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ)
    (h2 : ∀ n, HasLaw (F (2, n))
      (properComplexGaussianMeasure 0 ((ϱ2 ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ)
    (hindep : iIndepFun F μ)
    (α : ℂ → ℂ) (hα_meas : Measurable α) (hα_norm : ∀ z, ‖α z‖ = ‖z‖)
    (hα_int : ∫ ω, α (F (2, 0) ω ()) ∂μ = 0)
    (β : ℂ × ℂ → ℂ) (hβ_meas : Measurable β) (hβ_norm : ∀ p, ‖β p‖ = ‖p.1‖) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun M : ℕ ↦ ‖∑ n ∈ Finset.range M,
        α (F (2, n) ω ()) * β (F (0, n) ω (), F (1, n) ω ())‖ / (M : ℝ))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hae : ∀ p : Fin 3 × ℕ, AEMeasurable (F p) μ := by
    rintro ⟨i, n⟩
    fin_cases i
    · exact (h0 n).aemeasurable
    · exact (h1 n).aemeasurable
    · exact (h2 n).aemeasurable
  let evalUnit : (Unit → ℂ) → ℂ := fun z ↦ z ()
  have heval_meas : Measurable evalUnit := measurable_pi_apply ()
  let W : ℕ → Ω → ℂ := fun n ω ↦ α (F (2, n) ω ()) * β (F (0, n) ω (), F (1, n) ω ())
  have hInd0 : (fun ω ↦ α (F (2, 0) ω ())) ⟂ᵢ[μ] (fun ω ↦ β (F (0, 0) ω (), F (1, 0) ω ())) := by
    have hbase := (hindep.indepFun_prodMk₀ hae (0, 0) (1, 0) (2, 0)
      (by decide) (by decide)).symm
    exact hbase.comp (hα_meas.comp heval_meas)
      (hβ_meas.comp ((heval_meas.comp measurable_fst).prodMk (heval_meas.comp measurable_snd)))
  have hintA : Integrable (fun ω ↦ α (F (2, 0) ω ())) μ := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ α (F (2, 0) ω ())) μ :=
      (hα_meas.comp heval_meas).aestronglyMeasurable.comp_aemeasurable (h2 0).aemeasurable
    rw [← integrable_norm_iff hmeas]
    simpa [hα_norm] using integrable_norm_rayleigh hϱ2 (h2 0)
  have hintB : Integrable (fun ω ↦ β (F (0, 0) ω (), F (1, 0) ω ())) μ := by
    have hpair : AEMeasurable (fun ω ↦ (F (0, 0) ω (), F (1, 0) ω ())) μ :=
      (heval_meas.aemeasurable.comp_aemeasurable (h0 0).aemeasurable).prodMk
        (heval_meas.aemeasurable.comp_aemeasurable (h1 0).aemeasurable)
    have hmeas : AEStronglyMeasurable (fun ω ↦ β (F (0, 0) ω (), F (1, 0) ω ())) μ :=
      hβ_meas.aestronglyMeasurable.comp_aemeasurable hpair
    rw [← integrable_norm_iff hmeas]
    simpa [hβ_norm] using integrable_norm_rayleigh hϱ0 (h0 0)
  have hintW0 : Integrable (W 0) μ := IndepFun.integrable_mul hInd0 hintA hintB
  have hindepW : Pairwise ((· ⟂ᵢ[μ] ·) on W) := by
    intro m n hmn
    let S : Finset (Fin 3 × ℕ) := {(0, m), (1, m), (2, m)}
    let T : Finset (Fin 3 × ℕ) := {(0, n), (1, n), (2, n)}
    have hST : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro p hpS hpT
      simp only [S, T, Finset.mem_insert, Finset.mem_singleton] at hpS hpT
      rcases hpS with rfl | rfl | rfl <;> rcases hpT with h | h | h <;>
        exact hmn (Prod.ext_iff.mp h).2
    have hfin := hindep.indepFun_finset₀ S T hST hae
    let gm : (S → Unit → ℂ) → ℂ := fun u ↦
      α (u ⟨(2, m), by simp [S]⟩ ()) *
        β (u ⟨(0, m), by simp [S]⟩ (), u ⟨(1, m), by simp [S]⟩ ())
    let gn : (T → Unit → ℂ) → ℂ := fun u ↦
      α (u ⟨(2, n), by simp [T]⟩ ()) *
        β (u ⟨(0, n), by simp [T]⟩ (), u ⟨(1, n), by simp [T]⟩ ())
    have hgm : Measurable gm :=
      (hα_meas.comp (heval_meas.comp (measurable_pi_apply _))).mul
        (hβ_meas.comp ((heval_meas.comp (measurable_pi_apply _)).prodMk
          (heval_meas.comp (measurable_pi_apply _))))
    have hgn : Measurable gn :=
      (hα_meas.comp (heval_meas.comp (measurable_pi_apply _))).mul
        (hβ_meas.comp ((heval_meas.comp (measurable_pi_apply _)).prodMk
          (heval_meas.comp (measurable_pi_apply _))))
    exact hfin.comp hgm hgn
  have hidentW : ∀ n, IdentDistrib (W n) (W 0) μ μ := by
    let ν : Fin 3 → Measure (Unit → ℂ) :=
      ![properComplexGaussianMeasure 0 ((ϱ0 ^ 2 : ℂ) • 1),
        properComplexGaussianMeasure 0 ((ϱ1 ^ 2 : ℂ) • 1),
        properComplexGaussianMeasure 0 ((ϱ2 ^ 2 : ℂ) • 1)]
    have hlaw_tup (k : ℕ) : HasLaw (fun ω (i : Fin 3) ↦ F (i, k) ω) (Measure.pi ν) μ := by
      have hind_k : iIndepFun (fun i : Fin 3 ↦ F (i, k)) μ :=
        hindep.precomp (fun i j hij ↦ (Prod.ext_iff.mp hij).1)
      have hae_k : ∀ i : Fin 3, AEMeasurable (F (i, k)) μ := fun i ↦ hae (i, k)
      refine ⟨AEMeasurable.of_eval hae_k, ?_⟩
      rw [hind_k.map_fun_eq_pi_map hae_k]
      congr 1
      funext i
      fin_cases i
      · exact (h0 k).map_eq
      · exact (h1 k).map_eq
      · exact (h2 k).map_eq
    let ψ : (Fin 3 → Unit → ℂ) → ℂ := fun u ↦ α (u 2 ()) * β (u 0 (), u 1 ())
    have hψ : Measurable ψ :=
      (hα_meas.comp (heval_meas.comp (measurable_pi_apply 2))).mul
        (hβ_meas.comp ((heval_meas.comp (measurable_pi_apply 0)).prodMk
          (heval_meas.comp (measurable_pi_apply 1))))
    intro n
    exact ((hlaw_tup n).identDistrib (hlaw_tup 0)).comp hψ
  have hmeanW0 : ∫ ω, W 0 ω ∂μ = 0 := by
    rw [show (∫ ω, W 0 ω ∂μ) =
        ∫ ω, α (F (2, 0) ω ()) * β (F (0, 0) ω (), F (1, 0) ω ()) ∂μ from rfl,
      IndepFun.integral_fun_mul_eq_mul_integral hInd0 hintA.aestronglyMeasurable
        hintB.aestronglyMeasurable,
      hα_int, zero_mul]
  filter_upwards [strong_law_ae W hintW0 hindepW hidentW] with ω hω
  rw [hmeanW0] at hω
  have hnorm := hω.norm
  rw [norm_zero] at hnorm
  refine hnorm.congr' (Filter.Eventually.of_forall fun M ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg M), inv_mul_eq_div]

/-! ### Rayleigh Channel Processes and Canonical Product-Measure Realizations -/

/-- Probabilistic **Case 1** channel process on $(\Omega, \mu)$ holding direct channels
$(h_{AU}, h_{DA}, g)$ and six mutually independent i.i.d. Rayleigh fading link sequences
$(\mathbf{f}_{IU}, \mathbf{f}_{AI}, \mathbf{f}_{DI}, \mathbf{g}_{IA}, \mathbf{g}_{DI},
\mathbf{g}_{IU})$ modeled via `properComplexGaussianMeasure`. -/
structure RayleighChannelProcess (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- Direct UL-to-AP channel coefficient $h_{AU}$. -/
  hAU : ℂ
  /-- Direct AP-to-DL channel coefficient $h_{DA}$. -/
  hDA : ℂ
  /-- Direct UL-to-DL interference coefficient $g$. -/
  g : ℂ
  /-- Standard deviation $\varrho_{f_{IU}} > 0$. -/
  ϱfIU : ℝ
  /-- Standard deviation $\varrho_{f_{AI}} > 0$. -/
  ϱfAI : ℝ
  /-- Standard deviation $\varrho_{f_{DI}} > 0$. -/
  ϱfDI : ℝ
  /-- Standard deviation $\varrho_{g_{IA}} > 0$. -/
  ϱgIA : ℝ
  /-- Standard deviation $\varrho_{g_{DI}} > 0$. -/
  ϱgDI : ℝ
  /-- Standard deviation $\varrho_{g_{IU}} > 0$. -/
  ϱgIU : ℝ
  ϱfIU_pos : 0 < ϱfIU
  ϱfAI_pos : 0 < ϱfAI
  ϱfDI_pos : 0 < ϱfDI
  ϱgIA_pos : 0 < ϱgIA
  ϱgDI_pos : 0 < ϱgDI
  ϱgIU_pos : 0 < ϱgIU
  /-- i.i.d. UL-to-IRS 1 sequence $f_{IU,n} \sim \mathcal{CN}(0, \varrho_{f_{IU}}^2)$. -/
  fIU : ℕ → Ω → Unit → ℂ
  /-- i.i.d. IRS 1-to-AP sequence $f_{AI,n} \sim \mathcal{CN}(0, \varrho_{f_{AI}}^2)$. -/
  fAI : ℕ → Ω → Unit → ℂ
  /-- i.i.d. IRS 1-to-DL sequence $f_{DI,n} \sim \mathcal{CN}(0, \varrho_{f_{DI}}^2)$. -/
  fDI : ℕ → Ω → Unit → ℂ
  /-- i.i.d. AP-to-IRS 2 sequence $g_{IA,n} \sim \mathcal{CN}(0, \varrho_{g_{IA}}^2)$. -/
  gIA : ℕ → Ω → Unit → ℂ
  /-- i.i.d. IRS 2-to-DL sequence $g_{DI,n} \sim \mathcal{CN}(0, \varrho_{g_{DI}}^2)$. -/
  gDI : ℕ → Ω → Unit → ℂ
  /-- i.i.d. UL-to-IRS 2 sequence $g_{IU,n} \sim \mathcal{CN}(0, \varrho_{g_{IU}}^2)$. -/
  gIU : ℕ → Ω → Unit → ℂ
  hasLaw_fIU : ∀ n, HasLaw (fIU n)
    (properComplexGaussianMeasure 0 ((ϱfIU ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ
  hasLaw_fAI : ∀ n, HasLaw (fAI n)
    (properComplexGaussianMeasure 0 ((ϱfAI ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ
  hasLaw_fDI : ∀ n, HasLaw (fDI n)
    (properComplexGaussianMeasure 0 ((ϱfDI ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ
  hasLaw_gIA : ∀ n, HasLaw (gIA n)
    (properComplexGaussianMeasure 0 ((ϱgIA ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ
  hasLaw_gDI : ∀ n, HasLaw (gDI n)
    (properComplexGaussianMeasure 0 ((ϱgDI ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ
  hasLaw_gIU : ∀ n, HasLaw (gIU n)
    (properComplexGaussianMeasure 0 ((ϱgIU ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ
  /-- Joint mutual independence of all IRS link elements across the six links and indices. -/
  indepLinks : iIndepFun (fun p : Fin 6 × ℕ ↦
    match p.1 with
    | 0 => fIU p.2
    | 1 => fAI p.2
    | 2 => fDI p.2
    | 3 => gIA p.2
    | 4 => gDI p.2
    | 5 => gIU p.2) μ

/-- Specialization of a `RayleighChannelProcess` at element counts $(N_1, N_2)$ and sample point
$\omega \in \Omega$ to `Case1Channels N₁ N₂`. -/
def RayleighChannelProcess.channels {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : RayleighChannelProcess Ω μ) (N₁ N₂ : ℕ) (ω : Ω) : Case1Channels N₁ N₂ where
  hAU := R.hAU
  hDA := R.hDA
  g := R.g
  fIU := fun i ↦ R.fIU i.1 ω ()
  fAI := fun i ↦ R.fAI i.1 ω ()
  fDI := fun i ↦ R.fDI i.1 ω ()
  gIA := fun i ↦ R.gIA i.1 ω ()
  gDI := fun i ↦ R.gDI i.1 ω ()
  gIU := fun i ↦ R.gIU i.1 ω ()

theorem RayleighChannelProcess.channels_fIU {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : RayleighChannelProcess Ω μ) (N₁ N₂ : ℕ) (ω : Ω) (i : Fin N₁) :
    (R.channels N₁ N₂ ω).fIU i = R.fIU i.1 ω () := rfl

theorem RayleighChannelProcess.channels_fAI {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : RayleighChannelProcess Ω μ) (N₁ N₂ : ℕ) (ω : Ω) (i : Fin N₁) :
    (R.channels N₁ N₂ ω).fAI i = R.fAI i.1 ω () := rfl

theorem RayleighChannelProcess.channels_fDI {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : RayleighChannelProcess Ω μ) (N₁ N₂ : ℕ) (ω : Ω) (i : Fin N₁) :
    (R.channels N₁ N₂ ω).fDI i = R.fDI i.1 ω () := rfl

theorem RayleighChannelProcess.channels_gIA {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : RayleighChannelProcess Ω μ) (N₁ N₂ : ℕ) (ω : Ω) (i : Fin N₂) :
    (R.channels N₁ N₂ ω).gIA i = R.gIA i.1 ω () := rfl

theorem RayleighChannelProcess.channels_gDI {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : RayleighChannelProcess Ω μ) (N₁ N₂ : ℕ) (ω : Ω) (i : Fin N₂) :
    (R.channels N₁ N₂ ω).gDI i = R.gDI i.1 ω () := rfl

theorem RayleighChannelProcess.channels_gIU {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : RayleighChannelProcess Ω μ) (N₁ N₂ : ℕ) (ω : Ω) (i : Fin N₂) :
    (R.channels N₁ N₂ ω).gIU i = R.gIU i.1 ω () := rfl

/-- Probabilistic **Case 2** channel process on $(\Omega, \mu)$ holding direct channels
$(h_{AU}, h_{DA}, g)$ and three mutually independent i.i.d. Rayleigh fading link sequences
$(\tilde{\mathbf{g}}_{IA}, \tilde{\mathbf{g}}_{DI}, \tilde{\mathbf{g}}_{IU})$.
-/
structure Case2RayleighProcess (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- Direct UL-to-AP channel coefficient $h_{AU}$. -/
  hAU : ℂ
  /-- Direct AP-to-DL channel coefficient $h_{DA}$. -/
  hDA : ℂ
  /-- Direct UL-to-DL interference coefficient $g$. -/
  g : ℂ
  /-- Standard deviation $\varrho_{\tilde{g}_{IA}} > 0$. -/
  ϱgTildeIA : ℝ
  /-- Standard deviation $\varrho_{\tilde{g}_{DI}} > 0$. -/
  ϱgTildeDI : ℝ
  /-- Standard deviation $\varrho_{\tilde{g}_{IU}} > 0$. -/
  ϱgTildeIU : ℝ
  ϱgTildeIA_pos : 0 < ϱgTildeIA
  ϱgTildeDI_pos : 0 < ϱgTildeDI
  ϱgTildeIU_pos : 0 < ϱgTildeIU
  /-- i.i.d. AP-to-IRS sequence $\tilde{g}_{IA,n} \sim \mathcal{CN}(0, \varrho_{\tilde{g}_{IA}}^2)$.
  -/
  gTildeIA : ℕ → Ω → Unit → ℂ
  /-- i.i.d. IRS-to-DL sequence $\tilde{g}_{DI,n} \sim \mathcal{CN}(0, \varrho_{\tilde{g}_{DI}}^2)$.
  -/
  gTildeDI : ℕ → Ω → Unit → ℂ
  /-- i.i.d. UL-to-IRS sequence $\tilde{g}_{IU,n} \sim \mathcal{CN}(0, \varrho_{\tilde{g}_{IU}}^2)$.
  -/
  gTildeIU : ℕ → Ω → Unit → ℂ
  hasLaw_gTildeIA : ∀ n, HasLaw (gTildeIA n)
    (properComplexGaussianMeasure 0 ((ϱgTildeIA ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ
  hasLaw_gTildeDI : ∀ n, HasLaw (gTildeDI n)
    (properComplexGaussianMeasure 0 ((ϱgTildeDI ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ
  hasLaw_gTildeIU : ∀ n, HasLaw (gTildeIU n)
    (properComplexGaussianMeasure 0 ((ϱgTildeIU ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ
  /-- Joint mutual independence of the three Case 2 IRS link sequences. -/
  indepLinks : iIndepFun (fun p : Fin 3 × ℕ ↦
    match p.1 with
    | 0 => gTildeIA p.2
    | 1 => gTildeDI p.2
    | 2 => gTildeIU p.2) μ

/-- Specialization of a `Case2RayleighProcess` at element count $N$ and sample point $\omega$ to
`Case2Channels N`. -/
def Case2RayleighProcess.channels {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : Case2RayleighProcess Ω μ) (N : ℕ) (ω : Ω) : Case2Channels N where
  hAU := R.hAU
  hDA := R.hDA
  g := R.g
  gTildeIA := fun i ↦ R.gTildeIA i.1 ω ()
  gTildeDI := fun i ↦ R.gTildeDI i.1 ω ()
  gTildeIU := fun i ↦ R.gTildeIU i.1 ω ()

theorem Case2RayleighProcess.channels_gTildeIA {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : Case2RayleighProcess Ω μ) (N : ℕ) (ω : Ω) (i : Fin N) :
    (R.channels N ω).gTildeIA i = R.gTildeIA i.1 ω () := rfl

theorem Case2RayleighProcess.channels_gTildeDI {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : Case2RayleighProcess Ω μ) (N : ℕ) (ω : Ω) (i : Fin N) :
    (R.channels N ω).gTildeDI i = R.gTildeDI i.1 ω () := rfl

theorem Case2RayleighProcess.channels_gTildeIU {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : Case2RayleighProcess Ω μ) (N : ℕ) (ω : Ω) (i : Fin N) :
    (R.channels N ω).gTildeIU i = R.gTildeIU i.1 ω () := rfl

/-- Projection of a `RayleighChannelProcess` onto its DL-side `Case2RayleighProcess`. -/
def RayleighChannelProcess.toCase2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : RayleighChannelProcess Ω μ) : Case2RayleighProcess Ω μ where
  hAU := R.hAU
  hDA := R.hDA
  g := R.g
  ϱgTildeIA := R.ϱgIA
  ϱgTildeDI := R.ϱgDI
  ϱgTildeIU := R.ϱgIU
  ϱgTildeIA_pos := R.ϱgIA_pos
  ϱgTildeDI_pos := R.ϱgDI_pos
  ϱgTildeIU_pos := R.ϱgIU_pos
  gTildeIA := R.gIA
  gTildeDI := R.gDI
  gTildeIU := R.gIU
  hasLaw_gTildeIA := R.hasLaw_gIA
  hasLaw_gTildeDI := R.hasLaw_gDI
  hasLaw_gTildeIU := R.hasLaw_gIU
  indepLinks := by
    let emb : Fin 3 × ℕ → Fin 6 × ℕ := fun p ↦
      (match p.1 with | 0 => 3 | 1 => 4 | 2 => 5, p.2)
    have hemb : Function.Injective emb := by
      rintro ⟨i, m⟩ ⟨j, n⟩ h
      have h1 := (Prod.ext_iff.mp h).1
      have h2 := (Prod.ext_iff.mp h).2
      subst h2
      fin_cases i <;> fin_cases j <;> simp [emb] at h1 ⊢
    refine (R.indepLinks.precomp hemb).congr fun ⟨i, n⟩ ↦ ?_
    fin_cases i <;> rfl

/-- Canonical Kolmogorov product-measure realization of `RayleighChannelProcess` for arbitrary
direct channels and positive fading standard deviations, witnessing joint satisfiability. -/
noncomputable def canonicalRayleighChannelProcess (hAU hDA g : ℂ)
    {ϱfIU ϱfAI ϱfDI ϱgIA ϱgDI ϱgIU : ℝ}
    (h1 : 0 < ϱfIU) (h2 : 0 < ϱfAI) (h3 : 0 < ϱfDI)
    (h4 : 0 < ϱgIA) (h5 : 0 < ϱgDI) (h6 : 0 < ϱgIU) :
    RayleighChannelProcess (Fin 6 × ℕ → Unit → ℂ)
      (Measure.infinitePi fun p : Fin 6 × ℕ ↦
        properComplexGaussianMeasure 0
          ((![ϱfIU, ϱfAI, ϱfDI, ϱgIA, ϱgDI, ϱgIU] p.1 ^ 2 : ℂ) •
            (1 : Matrix Unit Unit ℂ))) where
  hAU := hAU
  hDA := hDA
  g := g
  ϱfIU := ϱfIU
  ϱfAI := ϱfAI
  ϱfDI := ϱfDI
  ϱgIA := ϱgIA
  ϱgDI := ϱgDI
  ϱgIU := ϱgIU
  ϱfIU_pos := h1
  ϱfAI_pos := h2
  ϱfDI_pos := h3
  ϱgIA_pos := h4
  ϱgDI_pos := h5
  ϱgIU_pos := h6
  fIU := fun n ω ↦ ω (0, n)
  fAI := fun n ω ↦ ω (1, n)
  fDI := fun n ω ↦ ω (2, n)
  gIA := fun n ω ↦ ω (3, n)
  gDI := fun n ω ↦ ω (4, n)
  gIU := fun n ω ↦ ω (5, n)
  hasLaw_fIU := fun n ↦ by
    simpa using (measurePreserving_eval_infinitePi
      (fun p : Fin 6 × ℕ ↦ properComplexGaussianMeasure 0
        ((![ϱfIU, ϱfAI, ϱfDI, ϱgIA, ϱgDI, ϱgIU] p.1 ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ)))
      ((0 : Fin 6), n)).hasLaw
  hasLaw_fAI := fun n ↦ by
    simpa using (measurePreserving_eval_infinitePi
      (fun p : Fin 6 × ℕ ↦ properComplexGaussianMeasure 0
        ((![ϱfIU, ϱfAI, ϱfDI, ϱgIA, ϱgDI, ϱgIU] p.1 ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ)))
      ((1 : Fin 6), n)).hasLaw
  hasLaw_fDI := fun n ↦ by
    simpa using (measurePreserving_eval_infinitePi
      (fun p : Fin 6 × ℕ ↦ properComplexGaussianMeasure 0
        ((![ϱfIU, ϱfAI, ϱfDI, ϱgIA, ϱgDI, ϱgIU] p.1 ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ)))
      ((2 : Fin 6), n)).hasLaw
  hasLaw_gIA := fun n ↦ by
    simpa using (measurePreserving_eval_infinitePi
      (fun p : Fin 6 × ℕ ↦ properComplexGaussianMeasure 0
        ((![ϱfIU, ϱfAI, ϱfDI, ϱgIA, ϱgDI, ϱgIU] p.1 ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ)))
      ((3 : Fin 6), n)).hasLaw
  hasLaw_gDI := fun n ↦ by
    simpa using (measurePreserving_eval_infinitePi
      (fun p : Fin 6 × ℕ ↦ properComplexGaussianMeasure 0
        ((![ϱfIU, ϱfAI, ϱfDI, ϱgIA, ϱgDI, ϱgIU] p.1 ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ)))
      ((4 : Fin 6), n)).hasLaw
  hasLaw_gIU := fun n ↦ by
    simpa using (measurePreserving_eval_infinitePi
      (fun p : Fin 6 × ℕ ↦ properComplexGaussianMeasure 0
        ((![ϱfIU, ϱfAI, ϱfDI, ϱgIA, ϱgDI, ϱgIU] p.1 ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ)))
      ((5 : Fin 6), n)).hasLaw
  indepLinks := by
    have hpi := iIndepFun_infinitePi
      (P := fun p : Fin 6 × ℕ ↦ properComplexGaussianMeasure 0
        ((![ϱfIU, ϱfAI, ϱfDI, ϱgIA, ϱgDI, ϱgIU] p.1 ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ)))
      (X := fun _ (z : Unit → ℂ) ↦ z) (fun _ ↦ measurable_id)
    refine hpi.congr fun ⟨i, n⟩ ↦ ?_
    fin_cases i <;> rfl

@[simp]
theorem RayleighChannelProcess.toCase2_hDA {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : RayleighChannelProcess Ω μ) : R.toCase2.hDA = R.hDA := rfl

@[simp]
theorem RayleighChannelProcess.toCase2_ϱgTildeIA {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : RayleighChannelProcess Ω μ) : R.toCase2.ϱgTildeIA = R.ϱgIA := rfl

@[simp]
theorem RayleighChannelProcess.toCase2_ϱgTildeDI {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : RayleighChannelProcess Ω μ) : R.toCase2.ϱgTildeDI = R.ϱgDI := rfl

@[simp]
theorem RayleighChannelProcess.toCase2_ϱgTildeIU {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : RayleighChannelProcess Ω μ) : R.toCase2.ϱgTildeIU = R.ϱgIU := rfl

@[simp]
theorem canonicalRayleighChannelProcess_hDA (hAU hDA g : ℂ)
    {ϱfIU ϱfAI ϱfDI ϱgIA ϱgDI ϱgIU : ℝ}
    (h1 : 0 < ϱfIU) (h2 : 0 < ϱfAI) (h3 : 0 < ϱfDI)
    (h4 : 0 < ϱgIA) (h5 : 0 < ϱgDI) (h6 : 0 < ϱgIU) :
    (canonicalRayleighChannelProcess hAU hDA g h1 h2 h3 h4 h5 h6).hDA = hDA := rfl

@[simp]
theorem canonicalRayleighChannelProcess_ϱfIU (hAU hDA g : ℂ)
    {ϱfIU ϱfAI ϱfDI ϱgIA ϱgDI ϱgIU : ℝ}
    (h1 : 0 < ϱfIU) (h2 : 0 < ϱfAI) (h3 : 0 < ϱfDI)
    (h4 : 0 < ϱgIA) (h5 : 0 < ϱgDI) (h6 : 0 < ϱgIU) :
    (canonicalRayleighChannelProcess hAU hDA g h1 h2 h3 h4 h5 h6).ϱfIU = ϱfIU := rfl

@[simp]
theorem canonicalRayleighChannelProcess_ϱfAI (hAU hDA g : ℂ)
    {ϱfIU ϱfAI ϱfDI ϱgIA ϱgDI ϱgIU : ℝ}
    (h1 : 0 < ϱfIU) (h2 : 0 < ϱfAI) (h3 : 0 < ϱfDI)
    (h4 : 0 < ϱgIA) (h5 : 0 < ϱgDI) (h6 : 0 < ϱgIU) :
    (canonicalRayleighChannelProcess hAU hDA g h1 h2 h3 h4 h5 h6).ϱfAI = ϱfAI := rfl

@[simp]
theorem canonicalRayleighChannelProcess_ϱgIA (hAU hDA g : ℂ)
    {ϱfIU ϱfAI ϱfDI ϱgIA ϱgDI ϱgIU : ℝ}
    (h1 : 0 < ϱfIU) (h2 : 0 < ϱfAI) (h3 : 0 < ϱfDI)
    (h4 : 0 < ϱgIA) (h5 : 0 < ϱgDI) (h6 : 0 < ϱgIU) :
    (canonicalRayleighChannelProcess hAU hDA g h1 h2 h3 h4 h5 h6).ϱgIA = ϱgIA := rfl

@[simp]
theorem canonicalRayleighChannelProcess_ϱgDI (hAU hDA g : ℂ)
    {ϱfIU ϱfAI ϱfDI ϱgIA ϱgDI ϱgIU : ℝ}
    (h1 : 0 < ϱfIU) (h2 : 0 < ϱfAI) (h3 : 0 < ϱfDI)
    (h4 : 0 < ϱgIA) (h5 : 0 < ϱgDI) (h6 : 0 < ϱgIU) :
    (canonicalRayleighChannelProcess hAU hDA g h1 h2 h3 h4 h5 h6).ϱgDI = ϱgDI := rfl

/-- Probabilistic **Case 3** channel process on $(\Omega, \mu)$ holding direct channels
$(h_{AU}, h_{DA}, g)$ and three mutually independent i.i.d. Rayleigh fading link sequences
$(\tilde{\mathbf{f}}_{IU}, \tilde{\mathbf{f}}_{AI}, \tilde{\mathbf{f}}_{DI})$
(Section III-A.3, `manuscript.tex:482`). -/
structure Case3RayleighProcess (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- Direct UL-to-AP channel coefficient $h_{AU}$. -/
  hAU : ℂ
  /-- Direct AP-to-DL channel coefficient $h_{DA}$. -/
  hDA : ℂ
  /-- Direct UL-to-DL interference coefficient $g$. -/
  g : ℂ
  /-- Standard deviation $\varrho_{\tilde{f}_{IU}} > 0$. -/
  ϱfTildeIU : ℝ
  /-- Standard deviation $\varrho_{\tilde{f}_{AI}} > 0$. -/
  ϱfTildeAI : ℝ
  /-- Standard deviation $\varrho_{\tilde{f}_{DI}} > 0$. -/
  ϱfTildeDI : ℝ
  ϱfTildeIU_pos : 0 < ϱfTildeIU
  ϱfTildeAI_pos : 0 < ϱfTildeAI
  ϱfTildeDI_pos : 0 < ϱfTildeDI
  /-- i.i.d. UL-to-IRS sequence $\tilde{f}_{IU,n} \sim \mathcal{CN}(0, \varrho_{\tilde{f}_{IU}}^2)$.
  -/
  fTildeIU : ℕ → Ω → Unit → ℂ
  /-- i.i.d. IRS-to-AP sequence $\tilde{f}_{AI,n} \sim \mathcal{CN}(0, \varrho_{\tilde{f}_{AI}}^2)$.
  -/
  fTildeAI : ℕ → Ω → Unit → ℂ
  /-- i.i.d. IRS-to-DL sequence $\tilde{f}_{DI,n} \sim \mathcal{CN}(0, \varrho_{\tilde{f}_{DI}}^2)$.
  -/
  fTildeDI : ℕ → Ω → Unit → ℂ
  hasLaw_fTildeIU : ∀ n, HasLaw (fTildeIU n)
    (properComplexGaussianMeasure 0 ((ϱfTildeIU ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ
  hasLaw_fTildeAI : ∀ n, HasLaw (fTildeAI n)
    (properComplexGaussianMeasure 0 ((ϱfTildeAI ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ
  hasLaw_fTildeDI : ∀ n, HasLaw (fTildeDI n)
    (properComplexGaussianMeasure 0 ((ϱfTildeDI ^ 2 : ℂ) • (1 : Matrix Unit Unit ℂ))) μ
  /-- Joint mutual independence of the three Case 3 IRS link sequences. -/
  indepLinks : iIndepFun (fun p : Fin 3 × ℕ ↦
    match p.1 with
    | 0 => fTildeIU p.2
    | 1 => fTildeAI p.2
    | 2 => fTildeDI p.2) μ

/-- Specialization of a `Case3RayleighProcess` at element count $N$ and sample point $\omega$ to
`Case3Channels N`. -/
def Case3RayleighProcess.channels {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : Case3RayleighProcess Ω μ) (N : ℕ) (ω : Ω) : Case3Channels N where
  hAU := R.hAU
  hDA := R.hDA
  g := R.g
  fTildeIU := fun i ↦ R.fTildeIU i.1 ω ()
  fTildeAI := fun i ↦ R.fTildeAI i.1 ω ()
  fTildeDI := fun i ↦ R.fTildeDI i.1 ω ()

theorem Case3RayleighProcess.channels_fTildeIU {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : Case3RayleighProcess Ω μ) (N : ℕ) (ω : Ω) (i : Fin N) :
    (R.channels N ω).fTildeIU i = R.fTildeIU i.1 ω () := rfl

theorem Case3RayleighProcess.channels_fTildeAI {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : Case3RayleighProcess Ω μ) (N : ℕ) (ω : Ω) (i : Fin N) :
    (R.channels N ω).fTildeAI i = R.fTildeAI i.1 ω () := rfl

theorem Case3RayleighProcess.channels_fTildeDI {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : Case3RayleighProcess Ω μ) (N : ℕ) (ω : Ω) (i : Fin N) :
    (R.channels N ω).fTildeDI i = R.fTildeDI i.1 ω () := rfl

/-- Projection of a `RayleighChannelProcess` onto its UL-side `Case3RayleighProcess`. -/
def RayleighChannelProcess.toCase3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : RayleighChannelProcess Ω μ) : Case3RayleighProcess Ω μ where
  hAU := R.hAU
  hDA := R.hDA
  g := R.g
  ϱfTildeIU := R.ϱfIU
  ϱfTildeAI := R.ϱfAI
  ϱfTildeDI := R.ϱfDI
  ϱfTildeIU_pos := R.ϱfIU_pos
  ϱfTildeAI_pos := R.ϱfAI_pos
  ϱfTildeDI_pos := R.ϱfDI_pos
  fTildeIU := R.fIU
  fTildeAI := R.fAI
  fTildeDI := R.fDI
  hasLaw_fTildeIU := R.hasLaw_fIU
  hasLaw_fTildeAI := R.hasLaw_fAI
  hasLaw_fTildeDI := R.hasLaw_fDI
  indepLinks := by
    let emb : Fin 3 × ℕ → Fin 6 × ℕ := fun p ↦
      (match p.1 with | 0 => 0 | 1 => 1 | 2 => 2, p.2)
    have hemb : Function.Injective emb := by
      rintro ⟨i, m⟩ ⟨j, n⟩ h
      have h1 := (Prod.ext_iff.mp h).1
      have h2 := (Prod.ext_iff.mp h).2
      subst h2
      fin_cases i <;> fin_cases j <;> simp [emb] at h1 ⊢
    refine (R.indepLinks.precomp hemb).congr fun ⟨i, n⟩ ↦ ?_
    fin_cases i <;> rfl

@[simp]
theorem RayleighChannelProcess.toCase3_hAU {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : RayleighChannelProcess Ω μ) : R.toCase3.hAU = R.hAU := rfl

@[simp]
theorem RayleighChannelProcess.toCase3_hDA {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : RayleighChannelProcess Ω μ) : R.toCase3.hDA = R.hDA := rfl

@[simp]
theorem RayleighChannelProcess.toCase3_ϱfTildeIU {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : RayleighChannelProcess Ω μ) : R.toCase3.ϱfTildeIU = R.ϱfIU := rfl

@[simp]
theorem RayleighChannelProcess.toCase3_ϱfTildeAI {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : RayleighChannelProcess Ω μ) : R.toCase3.ϱfTildeAI = R.ϱfAI := rfl

@[simp]
theorem RayleighChannelProcess.toCase3_ϱfTildeDI {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : RayleighChannelProcess Ω μ) : R.toCase3.ϱfTildeDI = R.ϱfDI := rfl

end Papers.arxiv_2012_07218
