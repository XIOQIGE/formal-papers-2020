/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Lin Chen, Sen Na, Mladen Kolar,
   "Convergence Analysis of Accelerated Stochastic Gradient Descent Under the Growth Condition",
   arXiv:2006.06782, https://arxiv.org/abs/2006.06782, DOI:
   https://doi.org/10.1287/moor.2021.0293. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_06782.ConvexConjugate
public import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Growth Conditions and Least-Squares Regression Variance Bounds

Formalization of the multiplicative-plus-additive gradient noise growth condition
(`Definition 1.1`), weak growth condition, motivating stochastic optimization examples, and
least-squares regression fourth-moment bounds from Chen–Na–Kolar (arXiv:2006.06782v4):

1. **Growth condition & weak growth condition** (`SatisfiesGrowthCondition`,
   `SatisfiesWeakGrowthCondition`): bounded-noise SGD, unbiased randomized coordinate descent
   (`rcdGrad`, `rcdErr`), and strong-convexity reduction from weak growth to the growth condition.
2. **Least-squares regression & coordinate-Gaussian model** (`lsrObj`, `lsrGrad`, `lsrStochGrad`):
   general noiseless fourth-moment growth bound (Section 1.1, eq. (1.4)), univariate fourth
   Gaussian moment, and coordinate-Gaussian fourth-moment identity.

## Main declarations

- **Growth conditions and examples**:
  `uniformFinMeasure`, `SatisfiesGrowthCondition`, `SatisfiesWeakGrowthCondition`,
  `exists_growthCondition_witness_of_nontrivial`, `satisfiesGrowthCondition_of_ae_norm_sq_le`,
  `rcdGrad`, `rcdErr`, `uniform_sum_abs_sq_coord_eq`, `rcdGrad_avg_eq`, `rcdErr_variance_eq`,
  `satisfiesGrowthCondition_rcdErr`,
  `satisfiesGrowthCondition_of_satisfiesWeakGrowthCondition`.
- **Least-squares regression and coordinate-Gaussian model**:
  `lsrObj`, `lsrGrad`, `lsrStochGrad`, `integral_norm_sub_integral_sq`, `hasFDerivAt_lsrObj`,
  `lsr_variance_le`, `satisfiesGrowthCondition_lsr`, `integral_pow_four_gaussianReal_sq`,
  `coordGaussian_expected_grad_eq`, `coordGaussian_fourth_moment_eq`.

## Source correspondence

Read against `main.tex` (arXiv:2006.06782v4):
- Section 1 (`Definition 1.1`, eq. (1.3)):
  `SatisfiesGrowthCondition`, `SatisfiesWeakGrowthCondition`,
  `satisfiesGrowthCondition_of_ae_norm_sq_le`, `uniform_sum_abs_sq_coord_eq`,
  `rcdErr_variance_eq`, `satisfiesGrowthCondition_rcdErr`,
  `satisfiesGrowthCondition_of_satisfiesWeakGrowthCondition`.
- Section 1.1 (least-squares regression, eq. (1.4)):
  `lsrObj`, `lsrGrad`, `lsrStochGrad`, `lsr_variance_le`, `satisfiesGrowthCondition_lsr`,
  `integral_pow_four_gaussianReal_sq`, `coordGaussian_fourth_moment_eq`.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2006_06782

/-! ### 1. Uniform Finite Measures and Growth Conditions -/

section UniformFinMeasure

/-- Uniform probability measure on `Fin n` (scaling `Measure.count` by `(n : ℝ≥0∞)⁻¹`). -/
def uniformFinMeasure (n : ℕ) : Measure (Fin n) :=
  ((n : ℝ≥0∞))⁻¹ • Measure.count

/-- Defining formula for `uniformFinMeasure`. -/
theorem uniformFinMeasure_def (n : ℕ) :
    uniformFinMeasure n = ((n : ℝ≥0∞))⁻¹ • Measure.count := rfl

/-- Singleton measure under `uniformFinMeasure`. -/
@[simp, grind =]
theorem uniformFinMeasure_singleton (n : ℕ) (i : Fin n) :
    uniformFinMeasure n {i} = ((n : ℝ≥0∞))⁻¹ := by
  rw [uniformFinMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.count_singleton, mul_one]

/-- Whenever `0 < n`, `uniformFinMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_uniformFinMeasure {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (uniformFinMeasure n) := by
  refine ⟨?_⟩
  rw [uniformFinMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hn.ne') (ENNReal.natCast_ne_top n)

/-- Bochner integral against `uniformFinMeasure n` equals the uniform finite
average. -/
theorem integral_uniformFinMeasure {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (φ : Fin n → F) :
    ∫ i, φ i ∂uniformFinMeasure n = (n : ℝ)⁻¹ • ∑ i : Fin n, φ i := by
  rw [uniformFinMeasure_def, integral_smul_measure, integral_fintype Integrable.of_finite,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.smul_sum]
  simp [Measure.real, Finset.smul_sum]

/-- Real-valued integral against `uniformFinMeasure n` equals `(1 / n) * ∑ i, φ i`. -/
theorem integral_uniformFinMeasure_real {n : ℕ} (φ : Fin n → ℝ) :
    ∫ i, φ i ∂uniformFinMeasure n = (1 / (n : ℝ)) * ∑ i : Fin n, φ i := by
  rw [integral_uniformFinMeasure, smul_eq_mul, one_div]

end UniformFinMeasure

section GrowthConditions

/-- Multiplicative-plus-additive gradient noise **growth condition** (`\label{eq:GC}`):
for every iterate `ζ`, the squared norm `‖ε ζ s‖ ^ 2` is `μ`-integrable and satisfies
`∫ s, ‖ε ζ s‖ ^ 2 ∂μ ≤ δ * ‖g ζ‖ ^ 2 + σ_sq`. -/
def SatisfiesGrowthCondition {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (μ : Measure Ω) (g : E → E) (ε : E → Ω → E) (δ σ_sq : ℝ) : Prop :=
  (∀ ζ, Integrable (fun s ↦ ‖ε ζ s‖ ^ 2) μ) ∧
    ∀ ζ, ∫ s, ‖ε ζ s‖ ^ 2 ∂μ ≤ δ * ‖g ζ‖ ^ 2 + σ_sq

/-- Defining formula for `SatisfiesGrowthCondition`. -/
theorem satisfiesGrowthCondition_def {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (μ : Measure Ω) (g : E → E) (ε : E → Ω → E) (δ σ_sq : ℝ) :
    SatisfiesGrowthCondition μ g ε δ σ_sq =
      ((∀ ζ, Integrable (fun s ↦ ‖ε ζ s‖ ^ 2) μ) ∧
        ∀ ζ, ∫ s, ‖ε ζ s‖ ^ 2 ∂μ ≤ δ * ‖g ζ‖ ^ 2 + σ_sq) := rfl

/-- Characterization of `SatisfiesGrowthCondition`. -/
@[simp, grind =]
theorem satisfiesGrowthCondition_iff {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {μ : Measure Ω} {g : E → E} {ε : E → Ω → E} {δ σ_sq : ℝ} :
    SatisfiesGrowthCondition μ g ε δ σ_sq ↔
      (∀ ζ, Integrable (fun s ↦ ‖ε ζ s‖ ^ 2) μ) ∧
        ∀ ζ, ∫ s, ‖ε ζ s‖ ^ 2 ∂μ ≤ δ * ‖g ζ‖ ^ 2 + σ_sq := Iff.rfl

/-- **Weak growth condition** (`\label{eq:WGC}`): for every iterate `ζ`, the squared norm
`‖ε ζ s‖ ^ 2` is `μ`-integrable and satisfies
`∫ s, ‖ε ζ s‖ ^ 2 ∂μ ≤ 2 * τ * L * (f ζ - f x_star)`. -/
def SatisfiesWeakGrowthCondition {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (μ : Measure Ω) (f : E → ℝ) (x_star : E) (ε : E → Ω → E) (τ L : ℝ) : Prop :=
  (∀ ζ, Integrable (fun s ↦ ‖ε ζ s‖ ^ 2) μ) ∧
    ∀ ζ, ∫ s, ‖ε ζ s‖ ^ 2 ∂μ ≤ 2 * τ * L * (f ζ - f x_star)

/-- Defining formula for `SatisfiesWeakGrowthCondition`. -/
theorem satisfiesWeakGrowthCondition_def {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] (μ : Measure Ω) (f : E → ℝ) (x_star : E) (ε : E → Ω → E)
    (τ L : ℝ) :
    SatisfiesWeakGrowthCondition μ f x_star ε τ L =
      ((∀ ζ, Integrable (fun s ↦ ‖ε ζ s‖ ^ 2) μ) ∧
        ∀ ζ, ∫ s, ‖ε ζ s‖ ^ 2 ∂μ ≤ 2 * τ * L * (f ζ - f x_star)) := rfl

/-- Characterization of `SatisfiesWeakGrowthCondition`. -/
@[simp, grind =]
theorem satisfiesWeakGrowthCondition_iff {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} {f : E → ℝ} {x_star : E} {ε : E → Ω → E}
    {τ L : ℝ} :
    SatisfiesWeakGrowthCondition μ f x_star ε τ L ↔
      (∀ ζ, Integrable (fun s ↦ ‖ε ζ s‖ ^ 2) μ) ∧
        ∀ ζ, ∫ s, ‖ε ζ s‖ ^ 2 ∂μ ≤ 2 * τ * L * (f ζ - f x_star) := Iff.rfl

/-- Non-vacuity and non-tautology witnesses for `SatisfiesGrowthCondition` on any
nontrivial normed group `E`: a purely multiplicative error (`σ_sq = 0`, `δ = 1`) with strictly
positive expected squared norm, and a nonzero constant noise violating `SatisfiesGrowthCondition`
for every `δ` when `σ_sq = 0`. -/
theorem exists_growthCondition_witness_of_nontrivial {E : Type*} [NormedAddCommGroup E]
    [Nontrivial E] :
    ∃ (v : E), v ≠ 0 ∧
      SatisfiesGrowthCondition (Measure.dirac ()) (id : E → E) (fun ζ _ ↦ ζ) 1 0 ∧
      0 < ∫ s : Unit, ‖(fun (ζ : E) (_ : Unit) ↦ ζ) v s‖ ^ 2 ∂Measure.dirac () ∧
      SatisfiesGrowthCondition (Measure.dirac ()) (id : E → E) (fun _ _ ↦ v) 0 (‖v‖ ^ 2) ∧
      ∀ δ : ℝ,
        ¬ SatisfiesGrowthCondition (Measure.dirac ()) (id : E → E) (fun _ _ ↦ v) δ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  refine ⟨v, hv, ⟨fun ζ ↦ integrable_const _, fun ζ ↦ by simp⟩, by simpa using hvpos,
    ⟨fun _ ↦ integrable_const _, fun _ ↦ by simp⟩, fun δ h ↦ ?_⟩
  have h0 := h.2 0
  simp only [integral_dirac, id_eq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at h0
  linarith

/-- **Bounded almost-sure noise**: on any probability space `(Ω, μ)`, if `ε ζ` is measurable and
`‖ε ζ s‖ ^ 2 ≤ σ_sq` almost surely, then `ε` satisfies the growth condition with `δ = 0`. -/
theorem satisfiesGrowthCondition_of_ae_norm_sq_le {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} [IsProbabilityMeasure μ] (g : E → E)
    {ε : E → Ω → E} {σ_sq : ℝ} (hmeas : ∀ ζ, AEStronglyMeasurable (ε ζ) μ)
    (hle : ∀ ζ, ∀ᵐ s ∂μ, ‖ε ζ s‖ ^ 2 ≤ σ_sq) :
    SatisfiesGrowthCondition μ g ε 0 σ_sq := by
  refine ⟨fun ζ ↦ ?_, fun ζ ↦ ?_⟩
  · have hbound : ∀ᵐ s ∂μ, ‖‖ε ζ s‖ ^ 2‖ ≤ σ_sq := by
      filter_upwards [hle ζ] with s hs
      simpa [Real.norm_of_nonneg (sq_nonneg ‖ε ζ s‖)] using hs
    exact (integrable_const σ_sq).mono' ((hmeas ζ).norm.pow 2) hbound
  · have hbound : ∀ᵐ s ∂μ, ‖ε ζ s‖ ^ 2 ≤ σ_sq := hle ζ
    have hint : Integrable (fun s ↦ ‖ε ζ s‖ ^ 2) μ := by
      refine (integrable_const σ_sq).mono' ((hmeas ζ).norm.pow 2) ?_
      filter_upwards [hbound] with s hs
      simpa [Real.norm_of_nonneg (sq_nonneg ‖ε ζ s‖)] using hs
    have hmono := integral_mono_ae hint (integrable_const σ_sq) hbound
    simpa [integral_const, probReal_univ] using hmono

end GrowthConditions

section RandomizedCoordinateDescent

/-- Unbiased randomized coordinate descent gradient estimator
`rcdGrad g i ζ = d • e_i * (g ζ) i` on `EuclideanSpace ℝ (Fin d)`. -/
def rcdGrad {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (i : Fin d) (ζ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (d : ℝ) • EuclideanSpace.single i (g ζ i)

/-- Defining formula for `rcdGrad`. -/
theorem rcdGrad_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (i : Fin d) (ζ : EuclideanSpace ℝ (Fin d)) :
    rcdGrad g i ζ = (d : ℝ) • EuclideanSpace.single i (g ζ i) := rfl

/-- Evaluation formula for `rcdGrad`. -/
@[simp, grind =]
theorem rcdGrad_apply {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (i : Fin d) (ζ : EuclideanSpace ℝ (Fin d)) :
    rcdGrad g i ζ = (d : ℝ) • EuclideanSpace.single i (g ζ i) := rfl

/-- Randomized coordinate descent error `rcdErr g i ζ = rcdGrad g i ζ - g ζ`. -/
def rcdErr {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (i : Fin d) (ζ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  rcdGrad g i ζ - g ζ

/-- Defining formula for `rcdErr`. -/
theorem rcdErr_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (i : Fin d) (ζ : EuclideanSpace ℝ (Fin d)) :
    rcdErr g i ζ = rcdGrad g i ζ - g ζ := rfl

/-- Evaluation formula for `rcdErr`. -/
@[simp, grind =]
theorem rcdErr_apply {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (i : Fin d) (ζ : EuclideanSpace ℝ (Fin d)) :
    rcdErr g i ζ = rcdGrad g i ζ - g ζ := rfl

/-- Uniform coordinate partial-derivative norm identity:
`(1 / d) * ∑ i, |g ζ i| ^ 2 = (1 / d) * ‖g ζ‖ ^ 2`. -/
theorem uniform_sum_abs_sq_coord_eq {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ζ : EuclideanSpace ℝ (Fin d)) :
    (1 / (d : ℝ)) * ∑ i : Fin d, |g ζ i| ^ 2 = (1 / (d : ℝ)) * ‖g ζ‖ ^ 2 := by
  have hnorm : ∑ i : Fin d, |g ζ i| ^ 2 = ‖g ζ‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
  rw [hnorm]

/-- For `0 < d`, `rcdGrad` is an unbiased estimator of `g ζ` under uniform coordinate
sampling. -/
theorem rcdGrad_avg_eq {d : ℕ} (hd : 0 < d)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ζ : EuclideanSpace ℝ (Fin d)) :
    (1 / (d : ℝ)) • ∑ i : Fin d, rcdGrad g i ζ = g ζ := by
  have hdR : (d : ℝ) ≠ 0 := (Nat.cast_pos.2 hd).ne'
  have hsum : ∑ i : Fin d, EuclideanSpace.single i (g ζ i) = g ζ := by
    ext k
    simp
  simp only [rcdGrad_def, ← Finset.smul_sum, smul_smul, one_div, inv_mul_cancel₀ hdR, one_smul]
  exact hsum

/-- Exact variance identity for the randomized coordinate descent error (`0 < d`):
`(1 / d) * ∑ i, ‖rcdErr g i ζ‖ ^ 2 = (d - 1) * ‖g ζ‖ ^ 2`. -/
theorem rcdErr_variance_eq {d : ℕ} (hd : 0 < d)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ζ : EuclideanSpace ℝ (Fin d)) :
    (1 / (d : ℝ)) * ∑ i : Fin d, ‖rcdErr g i ζ‖ ^ 2 = ((d : ℝ) - 1) * ‖g ζ‖ ^ 2 := by
  have hdR : (d : ℝ) ≠ 0 := (Nat.cast_pos.2 hd).ne'
  have havg : (d : ℝ)⁻¹ • ∑ j : Fin d, rcdGrad g j ζ = g ζ := by
    simpa [one_div] using rcdGrad_avg_eq hd g ζ
  have hsub : ∑ i : Fin d, ‖rcdErr g i ζ‖ ^ 2 =
      (∑ i : Fin d, ‖rcdGrad g i ζ‖ ^ 2) - (d : ℝ) * ‖g ζ‖ ^ 2 := by
    have hexp : ∀ i : Fin d, ‖rcdErr g i ζ‖ ^ 2 =
        ‖rcdGrad g i ζ‖ ^ 2 - 2 * ⟪rcdGrad g i ζ, g ζ⟫ + ‖g ζ‖ ^ 2 := fun i ↦ by
      simpa only [rcdErr_def] using norm_sub_sq_real (rcdGrad g i ζ) (g ζ)
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner]
    have hsum_eq : ∑ i : Fin d, rcdGrad g i ζ = (d : ℝ) • g ζ := by
      have h1 := congrArg ((d : ℝ) • ·) havg
      rwa [smul_smul, mul_inv_cancel₀ hdR, one_smul] at h1
    rw [hsum_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsingle : ∀ i : Fin d, ‖rcdGrad g i ζ‖ ^ 2 = (d : ℝ) ^ 2 * |g ζ i| ^ 2 := fun i ↦ by
    rw [rcdGrad_def, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg d), PiLp.norm_single,
      Real.norm_eq_abs, mul_pow]
  have hsq_sum : ∑ i : Fin d, ‖rcdGrad g i ζ‖ ^ 2 = (d : ℝ) ^ 2 * ‖g ζ‖ ^ 2 := by
    simp_rw [hsingle, ← Finset.mul_sum, ← Real.norm_eq_abs]
    rw [← EuclideanSpace.norm_sq_eq]
  rw [hsub, hsq_sum]
  field_simp [hdR]

/-- Randomized coordinate descent satisfies `SatisfiesGrowthCondition` under
`uniformFinMeasure d` with `δ = d - 1` and `σ_sq = 0` when `0 < d`. -/
theorem satisfiesGrowthCondition_rcdErr {d : ℕ} (hd : 0 < d)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    SatisfiesGrowthCondition (uniformFinMeasure d) g (fun ζ i ↦ rcdErr g i ζ)
      ((d : ℝ) - 1) 0 := by
  have : IsProbabilityMeasure (uniformFinMeasure d) := isProbabilityMeasure_uniformFinMeasure hd
  refine ⟨fun _ ↦ Integrable.of_finite, fun ζ ↦ ?_⟩
  rw [integral_uniformFinMeasure_real, rcdErr_variance_eq hd g ζ, add_zero]

end RandomizedCoordinateDescent

section WeakBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Under `m`-strong convexity (`0 < m`) with stationary point `g x_star = 0`,
`SatisfiesWeakGrowthCondition` with constants `τ ≥ 0, L ≥ 0` implies `SatisfiesGrowthCondition`
with `δ = τ * L / m` and `σ_sq = 0`. -/
theorem satisfiesGrowthCondition_of_satisfiesWeakGrowthCondition {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : E → ℝ} {g : E → E} {x_star : E} {ε : E → Ω → E} {m τ L : ℝ}
    (hm : 0 < m) (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hstrong : StrongConvexOn univ m f)
    (hd : ∀ ζ : E, HasFDerivAt f (innerSL ℝ (g ζ)) ζ) (hstat : g x_star = 0)
    (hwgc : SatisfiesWeakGrowthCondition μ f x_star ε τ L) :
    SatisfiesGrowthCondition μ g ε (τ * L / m) 0 := by
  refine ⟨hwgc.1, fun ζ ↦ ?_⟩
  have hpl := sub_le_norm_grad_sq_div_two_mul_of_strongConvexOn hm hstrong hd hstat ζ
  have hmul : 2 * τ * L * (f ζ - f x_star) ≤ 2 * τ * L * (‖g ζ‖ ^ 2 / (2 * m)) :=
    mul_le_mul_of_nonneg_left hpl (by positivity)
  have heq : 2 * τ * L * (‖g ζ‖ ^ 2 / (2 * m)) = (τ * L / m) * ‖g ζ‖ ^ 2 + 0 := by
    field_simp [hm.ne']
    ring
  exact (hwgc.2 ζ).trans (hmul.trans_eq heq)

end WeakBridge

/-! ### 2. Least-Squares Regression and the Coordinate-Gaussian Model -/

section LeastSquaresRegression

/-- Population noiseless least-squares regression objective
`(1 / 2) * ∫ s, ⟪a s, x - x_star⟫ ^ 2 ∂μ`. -/
def lsrObj {Ω E : Type*} [MeasurableSpace Ω] [Inner ℝ E] [Sub E] (μ : Measure Ω) (a : Ω → E)
    (x_star x : E) : ℝ :=
  (1 / 2 : ℝ) * ∫ s, ⟪a s, x - x_star⟫ ^ 2 ∂μ

/-- Defining formula for `lsrObj`. -/
theorem lsrObj_def {Ω E : Type*} [MeasurableSpace Ω] [Inner ℝ E] [Sub E] (μ : Measure Ω)
    (a : Ω → E) (x_star x : E) :
    lsrObj μ a x_star x = (1 / 2 : ℝ) * ∫ s, ⟪a s, x - x_star⟫ ^ 2 ∂μ := rfl

/-- Evaluation formula for `lsrObj`. -/
@[simp, grind =]
theorem lsrObj_apply {Ω E : Type*} [MeasurableSpace Ω] [Inner ℝ E] [Sub E] (μ : Measure Ω)
    (a : Ω → E) (x_star x : E) :
    lsrObj μ a x_star x = (1 / 2 : ℝ) * ∫ s, ⟪a s, x - x_star⟫ ^ 2 ∂μ := rfl

/-- Population least-squares regression gradient `∫ s, ⟪a s, x - x_star⟫ • a s ∂μ`. -/
def lsrGrad {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) (a : Ω → E) (x_star x : E) : E :=
  ∫ s, ⟪a s, x - x_star⟫ • a s ∂μ

/-- Defining formula for `lsrGrad`. -/
theorem lsrGrad_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure Ω) (a : Ω → E) (x_star x : E) :
    lsrGrad μ a x_star x = ∫ s, ⟪a s, x - x_star⟫ • a s ∂μ := rfl

/-- Evaluation formula for `lsrGrad`. -/
@[simp, grind =]
theorem lsrGrad_apply {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure Ω) (a : Ω → E) (x_star x : E) :
    lsrGrad μ a x_star x = ∫ s, ⟪a s, x - x_star⟫ • a s ∂μ := rfl

/-- Single-sample noiseless least-squares stochastic gradient `⟪a, x - x_star⟫ • a`. -/
def lsrStochGrad {E : Type*} [Inner ℝ E] [Sub E] [SMul ℝ E] (a x_star x : E) : E :=
  ⟪a, x - x_star⟫ • a

/-- Defining formula for `lsrStochGrad`. -/
theorem lsrStochGrad_def {E : Type*} [Inner ℝ E] [Sub E] [SMul ℝ E] (a x_star x : E) :
    lsrStochGrad a x_star x = ⟪a, x - x_star⟫ • a := rfl

/-- Evaluation formula for `lsrStochGrad`. -/
@[simp, grind =]
theorem lsrStochGrad_apply {E : Type*} [Inner ℝ E] [Sub E] [SMul ℝ E] (a x_star x : E) :
    lsrStochGrad a x_star x = ⟪a, x - x_star⟫ • a := rfl

/-- Hilbert-space variance decomposition `∫ s, ‖X s - ∫ t, X t ∂μ‖ ^ 2 ∂μ = ∫ s, ‖X s‖ ^ 2 ∂μ -
‖∫ t, X t ∂μ‖ ^ 2` under probability measure `μ`. -/
theorem integral_norm_sub_integral_sq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E}
    (hmeas : AEStronglyMeasurable X μ) (hsq : Integrable (fun s ↦ ‖X s‖ ^ 2) μ) :
    Integrable X μ ∧
      Integrable (fun s ↦ ‖X s - ∫ t, X t ∂μ‖ ^ 2) μ ∧
      ∫ s, ‖X s - ∫ t, X t ∂μ‖ ^ 2 ∂μ = (∫ s, ‖X s‖ ^ 2 ∂μ) - ‖∫ t, X t ∂μ‖ ^ 2 := by
  set m : E := ∫ t, X t ∂μ
  have hXint : Integrable X μ := by
    refine ((integrable_const (1 : ℝ)).add hsq).mono' hmeas ?_
    filter_upwards with s
    have hpt_le : ‖X s‖ ≤ 1 + ‖X s‖ ^ 2 := by nlinarith [sq_nonneg (‖X s‖ - 1 / 2)]
    simpa [Pi.add_apply, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖X s‖ ^ 2)] using hpt_le
  have hinner_int : Integrable (fun s ↦ ⟪X s, m⟫) μ := by
    simpa [real_inner_comm] using (innerSL ℝ m).integrable_comp hXint
  have hsub_int : Integrable (fun s ↦ ‖X s - m‖ ^ 2) μ := by
    have heq : (fun s ↦ ‖X s - m‖ ^ 2) =
        fun s ↦ ‖X s‖ ^ 2 - 2 * ⟪X s, m⟫ + ‖m‖ ^ 2 := by
      ext s; exact norm_sub_sq_real (X s) m
    rw [heq]
    exact (hsq.sub (hinner_int.const_mul 2)).add (integrable_const _)
  have hinner_eq : ∫ s, ⟪X s, m⟫ ∂μ = ‖m‖ ^ 2 := by
    have hcomp := (innerSL ℝ m).integral_comp_comm hXint
    simpa [m, real_inner_comm, real_inner_self_eq_norm_sq] using hcomp
  have hvar : ∫ s, ‖X s - m‖ ^ 2 ∂μ = (∫ s, ‖X s‖ ^ 2 ∂μ) - ‖m‖ ^ 2 := by
    have hsub_int' : Integrable (fun s ↦ ‖X s‖ ^ 2 - 2 * ⟪X s, m⟫) μ :=
      hsq.sub (hinner_int.const_mul 2)
    have heq : (fun s ↦ ‖X s - m‖ ^ 2) =
        fun s ↦ (‖X s‖ ^ 2 - 2 * ⟪X s, m⟫) + ‖m‖ ^ 2 :=
      funext fun s ↦ norm_sub_sq_real (X s) m
    rw [heq, integral_add hsub_int' (integrable_const _),
      integral_sub hsq (hinner_int.const_mul 2), integral_const_mul, hinner_eq,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  exact ⟨hXint, hsub_int, hvar⟩

/-- Fréchet differentiability of `lsrObj` with gradient `lsrGrad` under
finite second moment `Integrable (fun s ↦ ‖a s‖ ^ 2) μ`. -/
theorem hasFDerivAt_lsrObj {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} {a : Ω → E}
    (ha : AEStronglyMeasurable a μ) (ha2 : Integrable (fun s ↦ ‖a s‖ ^ 2) μ)
    (x_star x : E) :
    HasFDerivAt (lsrObj μ a x_star) (innerSL ℝ (lsrGrad μ a x_star x)) x := by
  have hint_sq : ∀ u : E, Integrable (fun s ↦ ⟪a s, u⟫ ^ 2) μ := fun u ↦ by
    refine (ha2.mul_const (‖u‖ ^ 2)).mono'
      ((ha.inner aestronglyMeasurable_const).pow 2) ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hcs := abs_real_inner_le_norm (a s) u
    rw [← sq_abs ⟪a s, u⟫]
    exact (pow_le_pow_left₀ (abs_nonneg _) hcs 2).trans_eq (mul_pow _ _ 2)
  have hint_grad : Integrable (fun s ↦ ⟪a s, x - x_star⟫ • a s) μ := by
    refine (ha2.mul_const ‖x - x_star‖).mono'
      ((ha.inner aestronglyMeasurable_const).smul ha) ?_
    filter_upwards with s
    rw [norm_smul, Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (a s) (x - x_star)
    nlinarith [norm_nonneg (a s)]
  have hint_cross : ∀ h : E, Integrable (fun s ↦ ⟪a s, x - x_star⟫ * ⟪a s, h⟫) μ :=
    fun h ↦ by
      simpa [real_inner_comm, real_inner_smul_left] using (innerSL ℝ h).integrable_comp hint_grad
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hdiff : ∀ h : E, lsrObj μ a x_star (x + h) - lsrObj μ a x_star x -
      innerSL ℝ (lsrGrad μ a x_star x) h = (1 / 2 : ℝ) * ∫ s, ⟪a s, h⟫ ^ 2 ∂μ := by
    intro h
    have h12 : Integrable (fun s ↦ ⟪a s, x - x_star⟫ ^ 2 +
        2 * (⟪a s, x - x_star⟫ * ⟪a s, h⟫)) μ :=
      (hint_sq (x - x_star)).add ((hint_cross h).const_mul 2)
    have hpt : (fun s ↦ ⟪a s, x + h - x_star⟫ ^ 2) =
        fun s ↦ (⟪a s, x - x_star⟫ ^ 2 + 2 * (⟪a s, x - x_star⟫ * ⟪a s, h⟫)) +
          ⟪a s, h⟫ ^ 2 := by
      ext s
      rw [show x + h - x_star = (x - x_star) + h by abel, inner_add_right]
      ring
    have hcomp : innerSL ℝ (lsrGrad μ a x_star x) h =
        ∫ s, ⟪a s, x - x_star⟫ * ⟪a s, h⟫ ∂μ := by
      have hcomm := (innerSL ℝ h).integral_comp_comm hint_grad
      simpa [lsrGrad_def, real_inner_comm, real_inner_smul_left] using hcomm.symm
    rw [lsrObj_def, lsrObj_def, hpt, integral_add h12 (hint_sq h),
      integral_add (hint_sq (x - x_star)) ((hint_cross h).const_mul 2), integral_const_mul,
      hcomp]
    ring
  simp_rw [hdiff]
  have hbound : ∀ h : E, ‖(1 / 2 : ℝ) * ∫ s, ⟪a s, h⟫ ^ 2 ∂μ‖ ≤
      ((1 / 2 : ℝ) * ∫ s, ‖a s‖ ^ 2 ∂μ) * ‖h‖ ^ 2 := fun h ↦ by
    have hnn : 0 ≤ ∫ s, ⟪a s, h⟫ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) hnn)]
    have hmono := integral_mono (hint_sq h) (ha2.mul_const (‖h‖ ^ 2)) fun s ↦ by
      have hcs := abs_real_inner_le_norm (a s) h
      rw [← sq_abs ⟪a s, h⟫]
      exact (pow_le_pow_left₀ (abs_nonneg _) hcs 2).trans_eq (mul_pow _ _ 2)
    rw [integral_mul_const] at hmono
    nlinarith
  have hlo : (fun h : E ↦ ‖h‖ ^ 2) =o[𝓝 (0 : E)] (fun h : E ↦ h) := by
    rw [← Asymptotics.isLittleO_norm_right]
    have hn0 : (fun h : E ↦ ‖h‖) =o[𝓝 (0 : E)] (fun _ ↦ (1 : ℝ)) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 (by simpa using continuous_norm.tendsto (0 : E))
    simpa [sq] using (Asymptotics.isBigO_refl (norm : E → ℝ) (𝓝 (0 : E))).mul_isLittleO hn0
  exact (Asymptotics.isBigO_of_le' (𝓝 (0 : E)) (g := fun h : E ↦ ‖h‖ ^ 2) fun h ↦
    (hbound h).trans_eq (by rw [Real.norm_of_nonneg (sq_nonneg ‖h‖)])).trans_isLittleO hlo

/-- **General noiseless LSR fourth-moment growth bound**: if
`∫ s, ‖a s‖ ^ 2 * ⟪a s, u⟫ ^ 2 ∂μ ≤ δ * ‖∫ s, ⟪a s, u⟫ • a s ∂μ‖ ^ 2` for all `u`, then the
stochastic gradient variance at `x` is bounded by `(δ - 1) * ‖lsrGrad μ a x_star x‖ ^ 2` (and hence
also by `δ * ‖lsrGrad μ a x_star x‖ ^ 2`). -/
theorem lsr_variance_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → E} (ha : AEStronglyMeasurable a μ)
    (hint : ∀ u : E, Integrable (fun s ↦ ‖a s‖ ^ 2 * ⟪a s, u⟫ ^ 2) μ)
    {δ : ℝ} (hquad : ∀ u : E,
      ∫ s, ‖a s‖ ^ 2 * ⟪a s, u⟫ ^ 2 ∂μ ≤ δ * ‖∫ s, ⟪a s, u⟫ • a s ∂μ‖ ^ 2)
    (x_star x : E) :
    ∫ s, ‖lsrStochGrad (a s) x_star x - lsrGrad μ a x_star x‖ ^ 2 ∂μ ≤
        (δ - 1) * ‖lsrGrad μ a x_star x‖ ^ 2 ∧
      ∫ s, ‖lsrStochGrad (a s) x_star x - lsrGrad μ a x_star x‖ ^ 2 ∂μ ≤
        δ * ‖lsrGrad μ a x_star x‖ ^ 2 := by
  let X : Ω → E := fun s ↦ lsrStochGrad (a s) x_star x
  have hXmeas : AEStronglyMeasurable X μ := (ha.inner aestronglyMeasurable_const).smul ha
  have hXnorm : (fun s ↦ ‖X s‖ ^ 2) = fun s ↦ ‖a s‖ ^ 2 * ⟪a s, x - x_star⟫ ^ 2 := by
    ext s
    simp only [X, lsrStochGrad_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hXsq : Integrable (fun s ↦ ‖X s‖ ^ 2) μ := by
    rw [hXnorm]; exact hint (x - x_star)
  obtain ⟨_, _, hvar⟩ := integral_norm_sub_integral_sq hXmeas hXsq
  have hm_eq : ∫ t, X t ∂μ = lsrGrad μ a x_star x := rfl
  rw [hm_eq] at hvar
  have h1 : ∫ s, ‖X s - lsrGrad μ a x_star x‖ ^ 2 ∂μ ≤
      (δ - 1) * ‖lsrGrad μ a x_star x‖ ^ 2 := by
    rw [hvar, hXnorm]
    have hq := hquad (x - x_star)
    rw [← lsrGrad_def] at hq
    linarith
  exact ⟨h1, h1.trans (by nlinarith [sq_nonneg ‖lsrGrad μ a x_star x‖])⟩

/-- Under the fourth-moment domination condition, noiseless LSR satisfies
`SatisfiesGrowthCondition` with constant `δ - 1` and `σ_sq = 0`. -/
theorem satisfiesGrowthCondition_lsr {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → E} (ha : AEStronglyMeasurable a μ)
    (hint : ∀ u : E, Integrable (fun s ↦ ‖a s‖ ^ 2 * ⟪a s, u⟫ ^ 2) μ)
    {δ : ℝ} (hquad : ∀ u : E,
      ∫ s, ‖a s‖ ^ 2 * ⟪a s, u⟫ ^ 2 ∂μ ≤ δ * ‖∫ s, ⟪a s, u⟫ • a s ∂μ‖ ^ 2)
    (x_star : E) :
    SatisfiesGrowthCondition μ (lsrGrad μ a x_star)
      (fun x s ↦ lsrStochGrad (a s) x_star x - lsrGrad μ a x_star x) (δ - 1) 0 := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have hXmeas : AEStronglyMeasurable (fun s ↦ lsrStochGrad (a s) x_star x) μ :=
      (ha.inner aestronglyMeasurable_const).smul ha
    have hXsq : Integrable (fun s ↦ ‖lsrStochGrad (a s) x_star x‖ ^ 2) μ := by
      have hXnorm : (fun s ↦ ‖lsrStochGrad (a s) x_star x‖ ^ 2) =
          fun s ↦ ‖a s‖ ^ 2 * ⟪a s, x - x_star⟫ ^ 2 := by
        ext s; simp only [lsrStochGrad_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      rw [hXnorm]; exact hint (x - x_star)
    exact (integral_norm_sub_integral_sq hXmeas hXsq).2.1
  · simpa only [add_zero] using (lsr_variance_le ha hint hquad x_star x).1

end LeastSquaresRegression

section CoordinateGaussian

/-- Fourth moment of a centered univariate Gaussian `gaussianReal 0 (v ^ 2)` equals `3 * v ^ 4`. -/
theorem integral_pow_four_gaussianReal_sq (v : ℝ) :
    ∫ c, c ^ 4 ∂gaussianReal 0 ⟨v ^ 2, sq_nonneg v⟩ = 3 * v ^ 4 := by
  have h := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 ⟨v ^ 2, sq_nonneg v⟩
  simp only [sub_zero] at h
  change _ = 3 * (v ^ 2) ^ 2 at h
  exact h.trans (by ring)

/-- Expected gradient vector `(1 / d) • ∑ i, 𝔼[⟪c_i e_i, u⟫ • (c_i e_i)]` under the
coordinate-Gaussian model with `c_i ~ N(0, s_i ^ 2)` equals `(1 / d) • ∑ i, (s_i ^ 2 * u_i) • e_i`.
-/
theorem coordGaussian_expected_grad_eq {d : ℕ} (s : Fin d → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    (1 / (d : ℝ)) • ∑ i : Fin d,
        ∫ c, ⟪c • EuclideanSpace.single i (1 : ℝ), u⟫ • (c • EuclideanSpace.single i (1 : ℝ))
          ∂gaussianReal 0 ⟨s i ^ 2, sq_nonneg (s i)⟩ =
      (1 / (d : ℝ)) • ∑ i : Fin d, (s i ^ 2 * u i) • EuclideanSpace.single i (1 : ℝ) := by
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint_eq : (fun c : ℝ ↦ ⟪c • EuclideanSpace.single i (1 : ℝ), u⟫ •
      (c • EuclideanSpace.single i (1 : ℝ))) =
      fun c : ℝ ↦ (c ^ 2 * u i) • EuclideanSpace.single i (1 : ℝ) := by
    ext c k
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul, smul_smul,
      mul_right_comm, ← sq]
  rw [hint_eq, integral_smul_const, integral_mul_const,
    TauCeti.Probability.integral_sq_gaussianReal (v := (⟨s i ^ 2, sq_nonneg (s i)⟩ : ℝ≥0))]
  simp only [zero_pow two_ne_zero, add_zero]
  rfl

/-- Coordinate-Gaussian fourth-moment identity:
when `i` is uniform on `Fin d` (`0 < d`) and `c_i ~ N(0, s_i ^ 2)`, the expected fourth-moment
quadratic form equals `3 * d * ‖𝔼[⟪a, u⟫ a]‖ ^ 2`. -/
theorem coordGaussian_fourth_moment_eq {d : ℕ} (hd : 0 < d) (s : Fin d → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    (1 / (d : ℝ)) * ∑ i : Fin d,
        ∫ c, ‖c • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 *
            ⟪c • EuclideanSpace.single i (1 : ℝ), u⟫ ^ 2
          ∂gaussianReal 0 ⟨s i ^ 2, sq_nonneg (s i)⟩ =
      3 * (d : ℝ) *
        ‖(1 / (d : ℝ)) • ∑ i : Fin d, (s i ^ 2 * u i) • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 := by
  have hdR : (d : ℝ) ≠ 0 := (Nat.cast_pos.2 hd).ne'
  have hlhs : ∀ i : Fin d,
      (∫ c, ‖c • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 *
          ⟪c • EuclideanSpace.single i (1 : ℝ), u⟫ ^ 2
        ∂gaussianReal 0 ⟨s i ^ 2, sq_nonneg (s i)⟩) = 3 * s i ^ 4 * u i ^ 2 := fun i ↦ by
    have heq : (fun c : ℝ ↦ ‖c • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 *
        ⟪c • EuclideanSpace.single i (1 : ℝ), u⟫ ^ 2) = fun c : ℝ ↦ u i ^ 2 * c ^ 4 := by
      ext c
      rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, sq_abs,
        real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul]
      ring
    rw [heq, integral_const_mul, integral_pow_four_gaussianReal_sq]
    ring
  have hrhs_vec : ∑ i : Fin d, (s i ^ 2 * u i) • EuclideanSpace.single i (1 : ℝ) =
      WithLp.toLp 2 (fun i ↦ s i ^ 2 * u i) := by
    ext k
    simp [Pi.single_apply]
  have hrhs_norm : ‖(1 / (d : ℝ)) • ∑ i : Fin d,
      (s i ^ 2 * u i) • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 =
      (1 / (d : ℝ)) ^ 2 * ∑ i : Fin d, s i ^ 4 * u i ^ 2 := by
    rw [hrhs_vec, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [hlhs, mul_assoc (3 : ℝ), ← Finset.mul_sum]
  rw [hrhs_norm]
  field_simp [hdR]

end CoordinateGaussian

end Papers.arxiv_2006_06782

end
