module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, "Localised time-periodic
   solutions of discrete nonlinear Klein-Gordon systems with convex on-site potentials",
   arXiv:2011.09738 (v1), https://arxiv.org/abs/2011.09738v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09738.SpatialOperators
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Periodic `L^2` Hilbert Space `X^0` and Temporal-Spatial Fourier Plancherel Identities

This module formalizes the `T`-periodic square-integrable space `L^2_{per}((0, T); ℓ^2(ℤ))`, the
zero-time-average Hilbert subspace `X^0` (`ZeroMeanPeriodicL2`, `main.tex:171-182`), the orthogonal
mean-subtraction projection `projZeroMean`, the temporal cosine/sine Hilbert-sum isomorphism
`fourierEquivX0 : X^0 ≃ₗᵢ[ℝ] ℓ^2(ℕ+ ⊕ ℕ+; ℓ^2(ℤ))` (`eq:FTX2`), and the joint temporal-spatial
Plancherel identity (`eq:norml2`, `eq:FTst`) from Dirk Hennig, *Localised time-periodic solutions
of discrete nonlinear Klein-Gordon systems with convex on-site potentials* (`arXiv:2011.09738v1`,
lines 170–221).

All declarations live strictly inside `namespace Papers.arxiv_2011_09738`.
-/

namespace Papers.arxiv_2011_09738

open Real Complex Filter Topology ENNReal MeasureTheory
open scoped NNReal ComplexConjugate InnerProductSpace

noncomputable section

public section

/-! ### 1. Periodic `L^2` Space and Zero-Mean Hilbert Subspace `X^0` (`eq:norml2`) -/

/-- Normalized Haar probability measure on `AddCircle (period Ω)` (equal to
`AddCircle.haarAddCircle` whenever `0 < Ω`). -/
def periodMeasure (Ω : ℝ) : Measure (AddCircle (period Ω)) :=
  if hΩ : 0 < Ω then
    have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
    AddCircle.haarAddCircle
  else 0

lemma periodMeasure_eq_haarAddCircle {Ω : ℝ} (hΩ : 0 < Ω) :
    have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
    periodMeasure Ω = AddCircle.haarAddCircle :=
  dite_eq_left_of_eq_true (eq_true hΩ)

private lemma isProbabilityMeasure_periodMeasure {Ω : ℝ} (hΩ : 0 < Ω) :
    IsProbabilityMeasure (periodMeasure Ω) := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  rw [periodMeasure_eq_haarAddCircle hΩ]
  infer_instance

/-- Space `L^2_{per}((0, T); ℓ^2(ℤ))` of `T`-periodic square-integrable `ℓ^2(ℤ)`-valued
functions (`main.tex:171`). -/
abbrev PeriodicL2 (Ω : ℝ) := MeasureTheory.Lp L2Seq 2 (periodMeasure Ω)

lemma periodicL2_integrable {Ω : ℝ} (hΩ : 0 < Ω) (f : PeriodicL2 Ω) :
    Integrable (f : AddCircle (period Ω) → L2Seq) (periodMeasure Ω) := by
  have hprob : IsProbabilityMeasure (periodMeasure Ω) := isProbabilityMeasure_periodMeasure hΩ
  exact (Lp.memLp f).integrable one_le_two

private lemma norm_integral_periodicL2_le {Ω : ℝ} (hΩ : 0 < Ω) (f : PeriodicL2 Ω) :
    ‖∫ t : AddCircle (period Ω), f t ∂periodMeasure Ω‖ ≤ ‖f‖ := by
  have hprob : IsProbabilityMeasure (periodMeasure Ω) := isProbabilityMeasure_periodMeasure hΩ
  have h1 : ‖∫ t : AddCircle (period Ω), f t ∂periodMeasure Ω‖ ≤
      ∫ t : AddCircle (period Ω), ‖f t‖ ∂periodMeasure Ω :=
    norm_integral_le_integral_norm _
  set c : ℝ := ∫ t : AddCircle (period Ω), ‖f t‖ ∂periodMeasure Ω
  have hc_nn : 0 ≤ c := integral_nonneg fun _ => norm_nonneg _
  have hint_norm : Integrable (fun t : AddCircle (period Ω) => ‖f t‖) (periodMeasure Ω) :=
    (periodicL2_integrable hΩ f).norm
  have hint_sq : Integrable (fun t : AddCircle (period Ω) => ‖f t‖ ^ 2) (periodMeasure Ω) :=
    (Lp.memLp f).norm.integrable_sq
  have hnonneg : 0 ≤ ∫ t : AddCircle (period Ω), (‖f t‖ - c) ^ 2 ∂periodMeasure Ω :=
    integral_nonneg fun _ => sq_nonneg _
  have hexp :
      (∫ t : AddCircle (period Ω), (‖f t‖ - c) ^ 2 ∂periodMeasure Ω) =
        (∫ t : AddCircle (period Ω), ‖f t‖ ^ 2 ∂periodMeasure Ω) - c ^ 2 := by
    have hfn : (fun t : AddCircle (period Ω) => (‖f t‖ - c) ^ 2) =
        fun t => ‖f t‖ ^ 2 - 2 * c * ‖f t‖ + c ^ 2 := by
      ext t; ring
    rw [hfn,
      integral_add (f := fun t => ‖f t‖ ^ 2 - 2 * c * ‖f t‖) (g := fun _ => c ^ 2)
        (hint_sq.sub (hint_norm.const_mul (2 * c))) (integrable_const _),
      integral_sub hint_sq (hint_norm.const_mul (2 * c)), integral_const_mul, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul]
    ring
  have hnorm_sq : (∫ t : AddCircle (period Ω), ‖f t‖ ^ 2 ∂periodMeasure Ω) = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    exact (real_inner_self_eq_norm_sq (f t)).symm
  rw [hexp, hnorm_sq] at hnonneg
  have hcs : c ≤ ‖f‖ := by nlinarith [norm_nonneg f]
  exact h1.trans hcs

/-- Time-average operator `f ↦ (1 / T) ∫_0^T f(t) dt` on `L^2_{per}((0, T); ℓ^2)`. -/
def meanL2 (Ω : ℝ) : PeriodicL2 Ω →L[ℝ] L2Seq :=
  if hΩ : 0 < Ω then
    LinearMap.mkContinuous
      { toFun := fun f => ∫ t : AddCircle (period Ω), f t ∂periodMeasure Ω
        map_add' := fun f g => by
          rw [← integral_add (periodicL2_integrable hΩ f) (periodicL2_integrable hΩ g)]
          refine integral_congr_ae ((Lp.coeFn_add f g).mono fun t ht => ?_)
          rw [ht, Pi.add_apply]
        map_smul' := fun c f => by
          rw [RingHom.id_apply, ← integral_smul]
          refine integral_congr_ae ((Lp.coeFn_smul c f).mono fun t ht => ?_)
          rw [ht, Pi.smul_apply] }
      1
      (fun f => by rw [one_mul]; exact norm_integral_periodicL2_le hΩ f)
  else 0

lemma meanL2_apply {Ω : ℝ} (hΩ : 0 < Ω) (f : PeriodicL2 Ω) :
    meanL2 Ω f = ∫ t : AddCircle (period Ω), f t ∂periodMeasure Ω := by
  simp [meanL2, dite_eq_left_of_eq_true (eq_true hΩ)]

/-- Closed subspace of zero-time-average `T`-periodic `L^2` functions (`main.tex:171`). -/
def zeroMeanSubmodule (Ω : ℝ) : Submodule ℝ (PeriodicL2 Ω) :=
  LinearMap.ker (meanL2 Ω).toLinearMap

lemma mem_zeroMeanSubmodule_ker_iff (Ω : ℝ) (f : PeriodicL2 Ω) :
    f ∈ zeroMeanSubmodule Ω ↔ meanL2 Ω f = 0 := Iff.rfl

instance instIsClosedZeroMeanSubmodule (Ω : ℝ) :
    IsClosed (zeroMeanSubmodule Ω : Set (PeriodicL2 Ω)) :=
  (meanL2 Ω).isClosed_ker

/-- Real Hilbert space `X^0` of `T`-periodic square-integrable `ℓ^2(ℤ)`-valued functions with
zero time average (`main.tex:171-182`). -/
abbrev ZeroMeanPeriodicL2 (Ω : ℝ) := zeroMeanSubmodule Ω

lemma mem_zeroMeanSubmodule_iff {Ω : ℝ} (hΩ : 0 < Ω) (f : PeriodicL2 Ω) :
    f ∈ zeroMeanSubmodule Ω ↔
      ∀ n : ℤ, ∫ t : AddCircle (period Ω), (f t) n ∂periodMeasure Ω = 0 := by
  rw [mem_zeroMeanSubmodule_ker_iff, meanL2_apply hΩ]
  constructor
  · intro h n
    have heval := ContinuousLinearMap.integral_comp_comm
      (lp.evalCLM ℝ (fun _ : ℤ => ℝ) 2 n) (periodicL2_integrable hΩ f)
    rw [h, map_zero] at heval
    exact heval
  · intro h
    ext n
    change (lp.evalCLM ℝ (fun _ : ℤ => ℝ) 2 n) (∫ t, f t ∂periodMeasure Ω) = 0
    rw [← ContinuousLinearMap.integral_comp_comm (lp.evalCLM ℝ (fun _ : ℤ => ℝ) 2 n)
      (periodicL2_integrable hΩ f)]
    exact h n

/-- Squared `X^0` norm `‖q‖_{X^0}^2 = (1 / T) ∫_0^T ‖q(t)‖_{ℓ^2}^2 dt` (`eq:norml2`). -/
@[expose] def normX0Sq (Ω : ℝ) (u : ZeroMeanPeriodicL2 Ω) : ℝ :=
  ∫ t : AddCircle (period Ω), ‖(u.1 : AddCircle (period Ω) → L2Seq) t‖ ^ 2 ∂periodMeasure Ω

lemma normX0Sq_def (Ω : ℝ) (u : ZeroMeanPeriodicL2 Ω) :
    normX0Sq Ω u =
      ∫ t : AddCircle (period Ω), ‖(u.1 : AddCircle (period Ω) → L2Seq) t‖ ^ 2 ∂periodMeasure Ω :=
  rfl

lemma normX0Sq_nonneg (Ω : ℝ) (u : ZeroMeanPeriodicL2 Ω) : 0 ≤ normX0Sq Ω u :=
  integral_nonneg fun _ => sq_nonneg _

theorem normX0Sq_eq_norm_sq (Ω : ℝ) (u : ZeroMeanPeriodicL2 Ω) :
    normX0Sq Ω u = ‖u‖ ^ 2 := by
  change normX0Sq Ω u = ‖u.1‖ ^ 2
  rw [← real_inner_self_eq_norm_sq, L2.inner_def u.1 u.1, normX0Sq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  exact (real_inner_self_eq_norm_sq (u.1 t)).symm

theorem normX0Sq_eq_intervalIntegral {Ω : ℝ} (hΩ : 0 < Ω) (u : ZeroMeanPeriodicL2 Ω) :
    normX0Sq Ω u = (1 / period Ω) *
      ∫ t in (0 : ℝ)..period Ω, ‖(u.1 : AddCircle (period Ω) → L2Seq) t‖ ^ 2 := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  have hμ : periodMeasure Ω = AddCircle.haarAddCircle := periodMeasure_eq_haarAddCircle hΩ
  have heq : normX0Sq Ω u =
      ∫ t : AddCircle (period Ω),
        ‖(u.1 : AddCircle (period Ω) → L2Seq) t‖ ^ 2 ∂AddCircle.haarAddCircle :=
    congrArg (fun μ => ∫ t : AddCircle (period Ω),
      ‖(u.1 : AddCircle (period Ω) → L2Seq) t‖ ^ 2 ∂μ) hμ
  rw [heq, AddCircle.integral_haarAddCircle, smul_eq_mul, one_div]
  congr 1
  have hpre := AddCircle.intervalIntegral_preimage (period Ω) 0
    (fun t : AddCircle (period Ω) => ‖(u.1 : AddCircle (period Ω) → L2Seq) t‖ ^ 2)
  rw [zero_add] at hpre
  exact hpre.symm

/-- Constant `T`-periodic function `t ↦ c` in `PeriodicL2 Ω` (for `0 < Ω`). -/
def constPeriodicL2 (Ω : ℝ) (c : L2Seq) : PeriodicL2 Ω :=
  if hΩ : 0 < Ω then
    have : IsProbabilityMeasure (periodMeasure Ω) := isProbabilityMeasure_periodMeasure hΩ
    MemLp.toLp (fun _ : AddCircle (period Ω) => c) (memLp_const c)
  else 0

private lemma constPeriodicL2_ae {Ω : ℝ} (hΩ : 0 < Ω) (c : L2Seq) :
    (constPeriodicL2 Ω c : AddCircle (period Ω) → L2Seq) =ᵐ[periodMeasure Ω] fun _ => c := by
  have : IsProbabilityMeasure (periodMeasure Ω) := isProbabilityMeasure_periodMeasure hΩ
  simp only [constPeriodicL2, dite_eq_left_of_eq_true (eq_true hΩ)]
  exact MemLp.coeFn_toLp (memLp_const c)

private lemma meanL2_constPeriodicL2 {Ω : ℝ} (hΩ : 0 < Ω) (c : L2Seq) :
    meanL2 Ω (constPeriodicL2 Ω c) = c := by
  have hprob : IsProbabilityMeasure (periodMeasure Ω) := isProbabilityMeasure_periodMeasure hΩ
  rw [meanL2_apply hΩ, integral_congr_ae (constPeriodicL2_ae hΩ c), integral_const]
  simp [Measure.real, measure_univ]

private lemma constPeriodicL2_add {Ω : ℝ} (hΩ : 0 < Ω) (c₁ c₂ : L2Seq) :
    constPeriodicL2 Ω (c₁ + c₂) = constPeriodicL2 Ω c₁ + constPeriodicL2 Ω c₂ := by
  rw [Lp.ext_iff]
  filter_upwards [constPeriodicL2_ae hΩ (c₁ + c₂), constPeriodicL2_ae hΩ c₁,
    constPeriodicL2_ae hΩ c₂,
    Lp.coeFn_add (constPeriodicL2 Ω c₁) (constPeriodicL2 Ω c₂)] with t h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3]

private lemma constPeriodicL2_smul {Ω : ℝ} (hΩ : 0 < Ω) (r : ℝ) (c : L2Seq) :
    constPeriodicL2 Ω (r • c) = r • constPeriodicL2 Ω c := by
  rw [Lp.ext_iff]
  filter_upwards [constPeriodicL2_ae hΩ (r • c), constPeriodicL2_ae hΩ c,
    Lp.coeFn_smul r (constPeriodicL2 Ω c)] with t h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2]

private lemma norm_sub_const_mean_le {Ω : ℝ} (hΩ : 0 < Ω) (f : PeriodicL2 Ω) :
    ‖f - constPeriodicL2 Ω (meanL2 Ω f)‖ ≤ ‖f‖ := by
  have hprob : IsProbabilityMeasure (periodMeasure Ω) := isProbabilityMeasure_periodMeasure hΩ
  have horth :
      ⟪f - constPeriodicL2 Ω (meanL2 Ω f), constPeriodicL2 Ω (meanL2 Ω f)⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hae1 : (fun t => ⟪(f - constPeriodicL2 Ω (meanL2 Ω f)) t,
        (constPeriodicL2 Ω (meanL2 Ω f)) t⟫_ℝ) =ᵐ[periodMeasure Ω]
        fun t => ⟪f t - meanL2 Ω f, meanL2 Ω f⟫_ℝ := by
      filter_upwards [Lp.coeFn_sub f (constPeriodicL2 Ω (meanL2 Ω f)),
        constPeriodicL2_ae hΩ (meanL2 Ω f)] with t ht1 ht2
      rw [ht1, Pi.sub_apply, ht2]
    rw [integral_congr_ae hae1]
    have hint1 : Integrable (fun t => ⟪f t, meanL2 Ω f⟫_ℝ) (periodMeasure Ω) :=
      (periodicL2_integrable hΩ f).inner_const _
    have hint2 : Integrable (fun _ : AddCircle (period Ω) =>
        ⟪meanL2 Ω f, meanL2 Ω f⟫_ℝ) (periodMeasure Ω) :=
      integrable_const _
    have hsub : (fun t => ⟪f t - meanL2 Ω f, meanL2 Ω f⟫_ℝ) =
        fun t => ⟪f t, meanL2 Ω f⟫_ℝ - ⟪meanL2 Ω f, meanL2 Ω f⟫_ℝ := by
      ext t; exact inner_sub_left (f t) (meanL2 Ω f) (meanL2 Ω f)
    have hcomm : (fun t => ⟪f t, meanL2 Ω f⟫_ℝ) =
        fun t => ⟪meanL2 Ω f, f t⟫_ℝ := funext fun t => real_inner_comm _ _
    rw [hsub, integral_sub hint1 hint2, hcomm,
      integral_inner (periodicL2_integrable hΩ f) (meanL2 Ω f),
      ← meanL2_apply hΩ f, integral_const]
    simp [Measure.real, measure_univ]
  have hpyth := norm_add_sq_real (f - constPeriodicL2 Ω (meanL2 Ω f))
    (constPeriodicL2 Ω (meanL2 Ω f))
  rw [sub_add_cancel, horth] at hpyth
  have hsq : ‖f - constPeriodicL2 Ω (meanL2 Ω f)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    nlinarith [sq_nonneg ‖constPeriodicL2 Ω (meanL2 Ω f)‖]
  nlinarith [norm_nonneg (f - constPeriodicL2 Ω (meanL2 Ω f)), norm_nonneg f]

private def subMeanCLM {Ω : ℝ} (hΩ : 0 < Ω) : PeriodicL2 Ω →L[ℝ] PeriodicL2 Ω :=
  LinearMap.mkContinuous
    { toFun := fun f => f - constPeriodicL2 Ω (meanL2 Ω f)
      map_add' := fun f g => by
        change (f + g) - constPeriodicL2 Ω (meanL2 Ω (f + g)) =
          (f - constPeriodicL2 Ω (meanL2 Ω f)) + (g - constPeriodicL2 Ω (meanL2 Ω g))
        rw [map_add, constPeriodicL2_add hΩ]
        abel
      map_smul' := fun r f => by
        change r • f - constPeriodicL2 Ω (meanL2 Ω (r • f)) =
          r • (f - constPeriodicL2 Ω (meanL2 Ω f))
        rw [map_smul, constPeriodicL2_smul hΩ, smul_sub] }
    1
    (fun f => by rw [one_mul]; exact norm_sub_const_mean_le hΩ f)

private def projZeroMeanAux {Ω : ℝ} (hΩ : 0 < Ω) : PeriodicL2 Ω →L[ℝ] ZeroMeanPeriodicL2 Ω :=
  (subMeanCLM hΩ).codRestrict (zeroMeanSubmodule Ω) fun f => by
    change f - constPeriodicL2 Ω (meanL2 Ω f) ∈ zeroMeanSubmodule Ω
    rw [mem_zeroMeanSubmodule_ker_iff, map_sub, meanL2_constPeriodicL2 hΩ, sub_self]

/-- Orthogonal projection `P_0 : L^2_{per}((0, T); ℓ^2) →L[ℝ] X^0` subtracting the time mean. -/
def projZeroMean (Ω : ℝ) : PeriodicL2 Ω →L[ℝ] ZeroMeanPeriodicL2 Ω :=
  if hΩ : 0 < Ω then projZeroMeanAux hΩ else 0

lemma projZeroMean_apply {Ω : ℝ} (hΩ : 0 < Ω) (f : PeriodicL2 Ω) :
    (projZeroMean Ω f : PeriodicL2 Ω) = f - constPeriodicL2 Ω (meanL2 Ω f) := by
  simp [projZeroMean, projZeroMeanAux, subMeanCLM, dite_eq_left_of_eq_true (eq_true hΩ)]

lemma norm_projZeroMean_le {Ω : ℝ} (hΩ : 0 < Ω) (f : PeriodicL2 Ω) :
    ‖projZeroMean Ω f‖ ≤ ‖f‖ := by
  have hop : ‖subMeanCLM hΩ‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  have h1 : ‖projZeroMean Ω f‖ = ‖subMeanCLM hΩ f‖ := by
    simp [projZeroMean, projZeroMeanAux, dite_eq_left_of_eq_true (eq_true hΩ)]
  rw [h1]
  exact ((subMeanCLM hΩ).le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg f) hop)

lemma projZeroMean_of_mem {Ω : ℝ} (hΩ : 0 < Ω) {f : PeriodicL2 Ω} (hf : f ∈ zeroMeanSubmodule Ω) :
    projZeroMean Ω f = ⟨f, hf⟩ := by
  apply Subtype.ext
  rw [projZeroMean_apply hΩ]
  have h0 : meanL2 Ω f = 0 := hf
  rw [h0]
  have hc0 : constPeriodicL2 Ω 0 = 0 := by
    rw [Lp.ext_iff]
    filter_upwards [constPeriodicL2_ae hΩ 0,
      Lp.coeFn_zero L2Seq 2 (periodMeasure Ω)] with t ht1 ht2
    rw [ht1, ht2, Pi.zero_apply]
  rw [hc0, sub_zero]

/-! ### 2. Temporal Fourier Expansion and Hilbert-Sum Equivalence (`eq:FTX2`) -/

/-- `m`-th temporal Fourier coefficient `\hat{f}_{n,m} = (1/T) ∫_0^T f_n(t) e^{-i Ω m t} dt`
(`eq:FTX2`, `main.tex:192`). -/
def temporalFourierCoeff (Ω : ℝ) (f : PeriodicL2 Ω) (n m : ℤ) : ℂ :=
  if hΩ : 0 < Ω then
    have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
    fourierCoeff (fun t : AddCircle (period Ω) => ((f t) n : ℂ)) m
  else 0

/-- Conjugate symmetry `\hat{f}_{n,-m} = \overline{\hat{f}_{n,m}}` for real-valued `f`
(`eq:FTX2`, `main.tex:193`). -/
theorem temporalFourierCoeff_conj_symm {Ω : ℝ} (hΩ : 0 < Ω) (f : PeriodicL2 Ω) (n m : ℤ) :
    temporalFourierCoeff Ω f n (-m) = starRingEnd ℂ (temporalFourierCoeff Ω f n m) := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  simp only [temporalFourierCoeff, dite_eq_left_of_eq_true (eq_true hΩ), fourierCoeff]
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [neg_neg, fourier_neg, smul_eq_mul, smul_eq_mul, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]

/-- Vanishing of the `0`-th temporal Fourier coefficient characterizes zero time average. -/
theorem temporalFourierCoeff_zero_iff {Ω : ℝ} (hΩ : 0 < Ω) (f : PeriodicL2 Ω) (n : ℤ) :
    temporalFourierCoeff Ω f n 0 = 0 ↔
      ∫ t : AddCircle (period Ω), (f t) n ∂periodMeasure Ω = 0 := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  simp only [temporalFourierCoeff, dite_eq_left_of_eq_true (eq_true hΩ), fourierCoeff,
    neg_zero, fourier_zero, one_smul, periodMeasure_eq_haarAddCircle hΩ]
  change ∫ t : AddCircle (period Ω), RCLike.ofReal ((f t) n) ∂AddCircle.haarAddCircle = 0 ↔ _
  rw [integral_ofReal, RCLike.ofReal_eq_zero]

/-- Normalized cosine basis function `√2 * cos(Ω m t)` on `AddCircle (period Ω)` for `m : ℕ+`. -/
def cosBasis (Ω : ℝ) (m : ℕ+) (t : AddCircle (period Ω)) : ℝ :=
  Real.sqrt 2 * (fourier (m : ℤ) t).re

/-- Normalized sine basis function `√2 * sin(Ω m t)` on `AddCircle (period Ω)` for `m : ℕ+`. -/
def sinBasis (Ω : ℝ) (m : ℕ+) (t : AddCircle (period Ω)) : ℝ :=
  Real.sqrt 2 * (fourier (m : ℤ) t).im

lemma cosBasis_apply (Ω : ℝ) (m : ℕ+) (t : AddCircle (period Ω)) :
    cosBasis Ω m t = Real.sqrt 2 * (fourier (m : ℤ) t).re := by
  unfold cosBasis; rfl

lemma sinBasis_apply (Ω : ℝ) (m : ℕ+) (t : AddCircle (period Ω)) :
    sinBasis Ω m t = Real.sqrt 2 * (fourier (m : ℤ) t).im := by
  unfold sinBasis; rfl

lemma continuous_cosBasis (Ω : ℝ) (m : ℕ+) : Continuous (cosBasis Ω m) :=
  continuous_const.mul (Complex.continuous_re.comp (fourier (m : ℤ)).continuous)

lemma continuous_sinBasis (Ω : ℝ) (m : ℕ+) : Continuous (sinBasis Ω m) :=
  continuous_const.mul (Complex.continuous_im.comp (fourier (m : ℤ)).continuous)

private lemma integrable_fourier_haar {Ω : ℝ} (hΩ : 0 < Ω) (l : ℤ) :
    Integrable (fun t : AddCircle (period Ω) => fourier l t) (periodMeasure Ω) := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  rw [periodMeasure_eq_haarAddCircle hΩ]
  exact (fourier l).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma fourier_inner_fourier {Ω : ℝ} (hΩ : 0 < Ω) (j k : ℤ) :
    ∫ t : AddCircle (period Ω),
      fourier j t * fourier k t ∂periodMeasure Ω =
      if j + k = 0 then 1 else 0 := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  rw [periodMeasure_eq_haarAddCircle hΩ]
  have hprod : ∀ t : AddCircle (period Ω),
      fourier j t * fourier k t = fourier (j + k) t :=
    fun t => (fourier_add).symm
  simp_rw [hprod]
  have h1 := fourierCoeff_fourier (T := period Ω) (0 : ℤ)
  have h2 := congr_fun h1 (-(j + k))
  simp only [fourierCoeff, neg_neg, fourier_zero, smul_eq_mul, mul_one,
    Pi.single_apply, neg_eq_zero] at h2
  convert h2 using 2

private lemma integral_fourier_single {Ω : ℝ} (hΩ : 0 < Ω) (l : ℤ) :
    ∫ t : AddCircle (period Ω), fourier l t ∂periodMeasure Ω =
      if l = 0 then 1 else 0 := by
  simpa using fourier_inner_fourier hΩ l 0

private lemma fourier_re_complex {Ω : ℝ} (j : ℤ) (t : AddCircle (period Ω)) :
    ((fourier j t).re : ℂ) =
      (1 / 2 : ℂ) * (fourier j t + fourier (-j) t) := by
  rw [fourier_neg, Complex.add_conj]
  push_cast
  ring

private lemma fourier_im_complex {Ω : ℝ} (j : ℤ) (t : AddCircle (period Ω)) :
    ((fourier j t).im : ℂ) =
      -(Complex.I / 2) * (fourier j t - fourier (-j) t) := by
  rw [fourier_neg, Complex.sub_conj]
  push_cast
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    (((fourier j t).im : ℝ) : ℂ)
        = -((Complex.I * Complex.I) * ((fourier j t).im : ℝ)) := by rw [hI]; ring
    _ = -(Complex.I / 2) * (2 * ((fourier j t).im : ℂ) * Complex.I) := by ring

private lemma integral_fourier_signed_combo {Ω : ℝ} (hΩ : 0 < Ω) (s₁ s₂ s₃ : ℂ) (m k : ℕ+) :
    (∫ t : AddCircle (period Ω),
      (fourier ((m : ℤ) + (k : ℤ)) t +
       s₁ * fourier ((m : ℤ) + -(k : ℤ)) t +
       s₂ * fourier (-(m : ℤ) + (k : ℤ)) t +
       s₃ * fourier (-(m : ℤ) + -(k : ℤ)) t) ∂periodMeasure Ω) =
    if m = k then s₁ + s₂ else 0 := by
  have hint := integrable_fourier_haar hΩ
  rw [integral_add
      (f := fun t => fourier ((m : ℤ) + (k : ℤ)) t +
        s₁ * fourier ((m : ℤ) + -(k : ℤ)) t +
        s₂ * fourier (-(m : ℤ) + (k : ℤ)) t)
      (g := fun t => s₃ * fourier (-(m : ℤ) + -(k : ℤ)) t)
      (((hint _).add ((hint _).const_mul s₁)).add ((hint _).const_mul s₂))
      ((hint _).const_mul s₃),
    integral_add
      (f := fun t => fourier ((m : ℤ) + (k : ℤ)) t +
        s₁ * fourier ((m : ℤ) + -(k : ℤ)) t)
      (g := fun t => s₂ * fourier (-(m : ℤ) + (k : ℤ)) t)
      ((hint _).add ((hint _).const_mul s₁)) ((hint _).const_mul s₂),
    integral_add
      (f := fun t => fourier ((m : ℤ) + (k : ℤ)) t)
      (g := fun t => s₁ * fourier ((m : ℤ) + -(k : ℤ)) t)
      (hint _) ((hint _).const_mul s₁),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_fourier_single hΩ, integral_fourier_single hΩ,
    integral_fourier_single hΩ, integral_fourier_single hΩ]
  have hm : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr m.pos
  have hk : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr k.pos
  have h1 : (m : ℤ) + (k : ℤ) ≠ 0 := by omega
  have h2 : -(m : ℤ) + -(k : ℤ) ≠ 0 := by omega
  simp only [h1, h2, ↓reduceIte]
  by_cases hmk : m = k
  · subst hmk; simp
  · have hne : (m : ℤ) ≠ (k : ℤ) := Nat.cast_injective.ne (PNat.coe_injective.ne hmk)
    have h3 : (m : ℤ) + -(k : ℤ) ≠ 0 := by omega
    have h4 : -(m : ℤ) + (k : ℤ) ≠ 0 := by omega
    simp [hmk, h3, h4]

private lemma cosBasis_inner_cosBasis {Ω : ℝ} (hΩ : 0 < Ω) (m k : ℕ+) :
    ∫ t : AddCircle (period Ω), cosBasis Ω m t * cosBasis Ω k t ∂periodMeasure Ω =
      if m = k then 1 else 0 := by
  have hcast :
      RCLike.ofReal (∫ t : AddCircle (period Ω), cosBasis Ω m t * cosBasis Ω k t ∂periodMeasure Ω) =
        if m = k then (1 : ℂ) else 0 := by
    rw [← integral_ofReal]
    have hfn : (fun t : AddCircle (period Ω) => ((cosBasis Ω m t * cosBasis Ω k t : ℝ) : ℂ)) =
        fun t => (1 / 2 : ℂ) *
          (fourier ((m : ℤ) + (k : ℤ)) t +
           1 * fourier ((m : ℤ) + -(k : ℤ)) t +
           1 * fourier (-(m : ℤ) + (k : ℤ)) t +
           1 * fourier (-(m : ℤ) + -(k : ℤ)) t) := by
      ext t
      simp only [cosBasis, Complex.ofReal_mul, fourier_re_complex, fourier_add]
      have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [sq]
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      ring_nf
      rw [hsq2]
      ring
    change ∫ t : AddCircle (period Ω),
        ((cosBasis Ω m t * cosBasis Ω k t : ℝ) : ℂ) ∂periodMeasure Ω = _
    rw [hfn, integral_const_mul, integral_fourier_signed_combo hΩ 1 1 1 m k]
    split_ifs <;> ring
  have hre := congrArg Complex.re hcast
  simpa [apply_ite Complex.re] using hre

private lemma sinBasis_inner_sinBasis {Ω : ℝ} (hΩ : 0 < Ω) (m k : ℕ+) :
    ∫ t : AddCircle (period Ω), sinBasis Ω m t * sinBasis Ω k t ∂periodMeasure Ω =
      if m = k then 1 else 0 := by
  have hcast :
      RCLike.ofReal (∫ t : AddCircle (period Ω), sinBasis Ω m t * sinBasis Ω k t ∂periodMeasure Ω) =
        if m = k then (1 : ℂ) else 0 := by
    rw [← integral_ofReal]
    have hfn : (fun t : AddCircle (period Ω) => ((sinBasis Ω m t * sinBasis Ω k t : ℝ) : ℂ)) =
        fun t => -(1 / 2 : ℂ) *
          (fourier ((m : ℤ) + (k : ℤ)) t +
           (-1) * fourier ((m : ℤ) + -(k : ℤ)) t +
           (-1) * fourier (-(m : ℤ) + (k : ℤ)) t +
           1 * fourier (-(m : ℤ) + -(k : ℤ)) t) := by
      ext t
      simp only [sinBasis, Complex.ofReal_mul, fourier_im_complex, fourier_add]
      have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [sq]
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      ring_nf
      rw [hsq2, hI]
      ring
    change ∫ t : AddCircle (period Ω),
        ((sinBasis Ω m t * sinBasis Ω k t : ℝ) : ℂ) ∂periodMeasure Ω = _
    rw [hfn, integral_const_mul, integral_fourier_signed_combo hΩ (-1) (-1) 1 m k]
    split_ifs <;> ring
  have hre := congrArg Complex.re hcast
  simpa [apply_ite Complex.re] using hre

private lemma cosBasis_inner_sinBasis {Ω : ℝ} (hΩ : 0 < Ω) (m k : ℕ+) :
    ∫ t : AddCircle (period Ω), cosBasis Ω m t * sinBasis Ω k t ∂periodMeasure Ω = 0 := by
  have hcast :
      RCLike.ofReal (∫ t : AddCircle (period Ω), cosBasis Ω m t * sinBasis Ω k t ∂periodMeasure Ω) =
        (0 : ℂ) := by
    rw [← integral_ofReal]
    have hfn : (fun t : AddCircle (period Ω) => ((cosBasis Ω m t * sinBasis Ω k t : ℝ) : ℂ)) =
        fun t => -(Complex.I / 2) *
          (fourier ((m : ℤ) + (k : ℤ)) t +
           (-1) * fourier ((m : ℤ) + -(k : ℤ)) t +
           1 * fourier (-(m : ℤ) + (k : ℤ)) t +
           (-1) * fourier (-(m : ℤ) + -(k : ℤ)) t) := by
      ext t
      simp only [cosBasis, sinBasis, Complex.ofReal_mul, fourier_re_complex,
        fourier_im_complex, fourier_add]
      have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [sq]
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      ring_nf
      rw [hsq2]
      ring
    change ∫ t : AddCircle (period Ω),
        ((cosBasis Ω m t * sinBasis Ω k t : ℝ) : ℂ) ∂periodMeasure Ω = _
    rw [hfn, integral_const_mul, integral_fourier_signed_combo hΩ (-1) 1 (-1) m k]
    split_ifs <;> ring
  exact RCLike.ofReal_eq_zero.mp hcast

private lemma integral_cosBasis_zero {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) :
    ∫ t : AddCircle (period Ω), cosBasis Ω m t ∂periodMeasure Ω = 0 := by
  have hcast :
      RCLike.ofReal (∫ t : AddCircle (period Ω), cosBasis Ω m t ∂periodMeasure Ω) = (0 : ℂ) := by
    rw [← integral_ofReal]
    have hfn : (fun t : AddCircle (period Ω) => ((cosBasis Ω m t : ℝ) : ℂ)) =
        fun t => (((Real.sqrt 2 : ℝ) : ℂ) / 2) *
          (fourier (m : ℤ) t + fourier (-(m : ℤ)) t) := by
      ext t
      simp only [cosBasis, Complex.ofReal_mul, fourier_re_complex]
      ring
    change ∫ t : AddCircle (period Ω), ((cosBasis Ω m t : ℝ) : ℂ) ∂periodMeasure Ω = _
    rw [hfn, integral_const_mul]
    have hint := integrable_fourier_haar hΩ
    rw [integral_add (hint _) (hint _), integral_fourier_single hΩ, integral_fourier_single hΩ]
    have hm : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr m.pos
    have hm2 : -(m : ℤ) ≠ 0 := by omega
    simp [hm2]
  exact RCLike.ofReal_eq_zero.mp hcast

private lemma integral_sinBasis_zero {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) :
    ∫ t : AddCircle (period Ω), sinBasis Ω m t ∂periodMeasure Ω = 0 := by
  have hcast :
      RCLike.ofReal (∫ t : AddCircle (period Ω), sinBasis Ω m t ∂periodMeasure Ω) = (0 : ℂ) := by
    rw [← integral_ofReal]
    have hfn : (fun t : AddCircle (period Ω) => ((sinBasis Ω m t : ℝ) : ℂ)) =
        fun t => (-(((Real.sqrt 2 : ℝ) : ℂ) * Complex.I / 2)) *
          (fourier (m : ℤ) t - fourier (-(m : ℤ)) t) := by
      ext t
      simp only [sinBasis, Complex.ofReal_mul, fourier_im_complex]
      ring
    change ∫ t : AddCircle (period Ω), ((sinBasis Ω m t : ℝ) : ℂ) ∂periodMeasure Ω = _
    rw [hfn, integral_const_mul]
    have hint := integrable_fourier_haar hΩ
    rw [integral_sub (hint _) (hint _), integral_fourier_single hΩ, integral_fourier_single hΩ]
    have hm : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr m.pos
    have hm2 : -(m : ℤ) ≠ 0 := by omega
    simp [hm2]
  exact RCLike.ofReal_eq_zero.mp hcast

private lemma memLp_profile_smul {Ω : ℝ} (hΩ : 0 < Ω) (φ : C(AddCircle (period Ω), ℝ)) (a : L2Seq) :
    MemLp (fun t : AddCircle (period Ω) => φ t • a) 2 (periodMeasure Ω) := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  have hprob : IsProbabilityMeasure (periodMeasure Ω) := isProbabilityMeasure_periodMeasure hΩ
  exact (φ.continuous.smul continuous_const).memLp_of_hasCompactSupport (.of_compactSpace _)

private def profileModeIsometry {Ω : ℝ} (hΩ : 0 < Ω) (φ : C(AddCircle (period Ω), ℝ))
    (hmean : ∫ t : AddCircle (period Ω), φ t ∂periodMeasure Ω = 0)
    (hnorm1 : ∫ t : AddCircle (period Ω), (φ t) ^ 2 ∂periodMeasure Ω = 1) :
    L2Seq →ₗᵢ[ℝ] ZeroMeanPeriodicL2 Ω where
  toLinearMap :=
    { toFun := fun a =>
        ⟨MemLp.toLp (fun t => φ t • a) (memLp_profile_smul hΩ φ a), by
          rw [mem_zeroMeanSubmodule_ker_iff, meanL2_apply hΩ]
          rw [integral_congr_ae (MemLp.coeFn_toLp (memLp_profile_smul hΩ φ a)),
            integral_smul_const, hmean, zero_smul]⟩
      map_add' := fun a b => by
        ext1
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (memLp_profile_smul hΩ φ (a + b)),
          MemLp.coeFn_toLp (memLp_profile_smul hΩ φ a),
          MemLp.coeFn_toLp (memLp_profile_smul hΩ φ b),
          Lp.coeFn_add (MemLp.toLp (fun t => φ t • a) (memLp_profile_smul hΩ φ a))
            (MemLp.toLp (fun t => φ t • b) (memLp_profile_smul hΩ φ b))] with t h1 h2 h3 h4
        simp only [Submodule.coe_add, Pi.add_apply] at h4 ⊢
        rw [h1, h4, h2, h3, smul_add]
      map_smul' := fun r a => by
        ext1
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (memLp_profile_smul hΩ φ (r • a)),
          MemLp.coeFn_toLp (memLp_profile_smul hΩ φ a),
          Lp.coeFn_smul r (MemLp.toLp (fun t => φ t • a) (memLp_profile_smul hΩ φ a))]
          with t h1 h2 h3
        simp only [Submodule.coe_smul, RingHom.id_apply, Pi.smul_apply] at h3 ⊢
        rw [h1, h3, h2, smul_comm] }
  norm_map' := fun a => by
    let elem : ZeroMeanPeriodicL2 Ω :=
      ⟨MemLp.toLp (fun t => φ t • a) (memLp_profile_smul hΩ φ a), by
        rw [mem_zeroMeanSubmodule_ker_iff, meanL2_apply hΩ]
        rw [integral_congr_ae (MemLp.coeFn_toLp (memLp_profile_smul hΩ φ a)),
          integral_smul_const, hmean, zero_smul]⟩
    change ‖elem‖ = ‖a‖
    have hsq : ‖elem‖ ^ 2 = ‖a‖ ^ 2 := by
      rw [← normX0Sq_eq_norm_sq, normX0Sq]
      have hae2 : (fun t : AddCircle (period Ω) =>
          ‖(elem.1 : AddCircle (period Ω) → L2Seq) t‖ ^ 2)
          =ᵐ[periodMeasure Ω] fun t => (φ t) ^ 2 * ‖a‖ ^ 2 := by
        filter_upwards [MemLp.coeFn_toLp (memLp_profile_smul hΩ φ a)] with t ht
        change ‖(MemLp.toLp (fun s => φ s • a) (memLp_profile_smul hΩ φ a)) t‖ ^ 2 = _
        rw [ht, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [integral_congr_ae hae2, integral_mul_const, hnorm1, one_mul]
    nlinarith [norm_nonneg a, norm_nonneg elem]

/-- Isometric embedding of the `m`-th cosine spatial coefficient `a ∈ ℓ^2(ℤ)` into `X^0`:
`t ↦ √2 cos(Ω m t) a`. -/
def cosMode {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) : L2Seq →ₗᵢ[ℝ] ZeroMeanPeriodicL2 Ω :=
  profileModeIsometry hΩ ⟨cosBasis Ω m, continuous_cosBasis Ω m⟩
    (integral_cosBasis_zero hΩ m)
    (by simpa [sq] using cosBasis_inner_cosBasis hΩ m m)

/-- Isometric embedding of the `m`-th sine spatial coefficient `b ∈ ℓ^2(ℤ)` into `X^0`:
`t ↦ √2 sin(Ω m t) b`. -/
def sinMode {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) : L2Seq →ₗᵢ[ℝ] ZeroMeanPeriodicL2 Ω :=
  profileModeIsometry hΩ ⟨sinBasis Ω m, continuous_sinBasis Ω m⟩
    (integral_sinBasis_zero hΩ m)
    (by simpa [sq] using sinBasis_inner_sinBasis hΩ m m)

lemma cosMode_ae {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) (a : L2Seq) :
    ((cosMode hΩ m a : ZeroMeanPeriodicL2 Ω).1 : AddCircle (period Ω) → L2Seq)
      =ᵐ[periodMeasure Ω] fun t => cosBasis Ω m t • a :=
  MemLp.coeFn_toLp (memLp_profile_smul hΩ ⟨cosBasis Ω m, continuous_cosBasis Ω m⟩ a)

lemma sinMode_ae {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) (b : L2Seq) :
    ((sinMode hΩ m b : ZeroMeanPeriodicL2 Ω).1 : AddCircle (period Ω) → L2Seq)
      =ᵐ[periodMeasure Ω] fun t => sinBasis Ω m t • b :=
  MemLp.coeFn_toLp (memLp_profile_smul hΩ ⟨sinBasis Ω m, continuous_sinBasis Ω m⟩ b)

/-- Real Fourier mode space `ℓ^2(ℕ+ ⊕ ℕ+; ℓ^2(ℤ))` storing cosine modes `(a_m)_{m ≥ 1}`
on `Sum.inl m` and sine modes `(b_m)_{m ≥ 1}` on `Sum.inr m`. -/
abbrev FourierModeSeq := lp (fun _ : ℕ+ ⊕ ℕ+ => L2Seq) 2

/-- Indexing family of cosine and sine mode isometries `ℕ+ ⊕ ℕ+ → (ℓ^2(ℤ) →ₗᵢ[ℝ] X^0)`. -/
def modeEmbed {Ω : ℝ} (hΩ : 0 < Ω) : ℕ+ ⊕ ℕ+ → (L2Seq →ₗᵢ[ℝ] ZeroMeanPeriodicL2 Ω)
  | Sum.inl m => cosMode hΩ m
  | Sum.inr m => sinMode hΩ m

private lemma inner_profileMode_eq {Ω : ℝ} (hΩ : 0 < Ω)
    (φ ψ : C(AddCircle (period Ω), ℝ))
    (hφ0 : ∫ t, φ t ∂periodMeasure Ω = 0) (hφ1 : ∫ t, (φ t) ^ 2 ∂periodMeasure Ω = 1)
    (hψ0 : ∫ t, ψ t ∂periodMeasure Ω = 0) (hψ1 : ∫ t, (ψ t) ^ 2 ∂periodMeasure Ω = 1)
    (a b : L2Seq) :
    ⟪(profileModeIsometry hΩ φ hφ0 hφ1 a : PeriodicL2 Ω),
     (profileModeIsometry hΩ ψ hψ0 hψ1 b : PeriodicL2 Ω)⟫_ℝ =
      (∫ t : AddCircle (period Ω), φ t * ψ t ∂periodMeasure Ω) * ⟪a, b⟫_ℝ := by
  rw [L2.inner_def]
  have hae : (fun t : AddCircle (period Ω) =>
      ⟪(profileModeIsometry hΩ φ hφ0 hφ1 a : PeriodicL2 Ω) t,
       (profileModeIsometry hΩ ψ hψ0 hψ1 b : PeriodicL2 Ω) t⟫_ℝ) =ᵐ[periodMeasure Ω]
      fun t => (φ t * ψ t) * ⟪a, b⟫_ℝ := by
    filter_upwards [MemLp.coeFn_toLp (memLp_profile_smul hΩ φ a),
      MemLp.coeFn_toLp (memLp_profile_smul hΩ ψ b)] with t ht1 ht2
    change ⟪(MemLp.toLp (fun s => φ s • a) (memLp_profile_smul hΩ φ a)) t,
      (MemLp.toLp (fun s => ψ s • b) (memLp_profile_smul hΩ ψ b)) t⟫_ℝ = _
    rw [ht1, ht2, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    ring
  rw [integral_congr_ae hae, integral_mul_const]

private lemma orthogonalFamily_modeEmbed {Ω : ℝ} (hΩ : 0 < Ω) :
    OrthogonalFamily ℝ (fun _ : ℕ+ ⊕ ℕ+ => L2Seq) (modeEmbed hΩ) := by
  intro i j hij a b
  change ⟪((modeEmbed hΩ i a : ZeroMeanPeriodicL2 Ω) : PeriodicL2 Ω),
    ((modeEmbed hΩ j b : ZeroMeanPeriodicL2 Ω) : PeriodicL2 Ω)⟫_ℝ = 0
  cases i with
  | inl m =>
    cases j with
    | inl k =>
      have hmk : m ≠ k := fun h => hij (congrArg Sum.inl h)
      simp only [modeEmbed, cosMode]
      rw [inner_profileMode_eq]
      simp only [ContinuousMap.coe_mk]
      rw [cosBasis_inner_cosBasis hΩ m k]
      simp [hmk]
    | inr k =>
      simp only [modeEmbed, cosMode, sinMode]
      rw [inner_profileMode_eq]
      simp only [ContinuousMap.coe_mk]
      rw [cosBasis_inner_sinBasis hΩ m k, zero_mul]
  | inr m =>
    cases j with
    | inl k =>
      simp only [modeEmbed, sinMode, cosMode]
      rw [inner_profileMode_eq]
      simp only [ContinuousMap.coe_mk]
      have hcomm : (fun t => sinBasis Ω m t * cosBasis Ω k t) =
          (fun t => cosBasis Ω k t * sinBasis Ω m t) := by ext t; ring
      rw [hcomm, cosBasis_inner_sinBasis hΩ k m, zero_mul]
    | inr k =>
      have hmk : m ≠ k := fun h => hij (congrArg Sum.inr h)
      simp only [modeEmbed, sinMode]
      rw [inner_profileMode_eq]
      simp only [ContinuousMap.coe_mk]
      rw [sinBasis_inner_sinBasis hΩ m k]
      simp [hmk]

/-- Orthogonal Fourier synthesis map `ℓ^2(ℕ+ ⊕ ℕ+; ℓ^2(ℤ)) →ₗᵢ[ℝ] X^0`. -/
def fourierSynth {Ω : ℝ} (hΩ : 0 < Ω) : FourierModeSeq →ₗᵢ[ℝ] ZeroMeanPeriodicL2 Ω :=
  (orthogonalFamily_modeEmbed hΩ).linearIsometry

/-- Fourier analysis map `X^0 → FourierModeSeq` extracting cosine/sine modes `(a_m, b_m)`. -/
def fourierAnalysis (Ω : ℝ) (u : ZeroMeanPeriodicL2 Ω) (i : ℕ+ ⊕ ℕ+) : L2Seq :=
  if _ : 0 < Ω then
    match i with
    | Sum.inl m => ∫ t : AddCircle (period Ω), cosBasis Ω m t • u.1 t ∂periodMeasure Ω
    | Sum.inr m => ∫ t : AddCircle (period Ω), sinBasis Ω m t • u.1 t ∂periodMeasure Ω
  else 0

lemma fourierAnalysis_of_nonpos {Ω : ℝ} (hΩ : ¬ 0 < Ω) (u : ZeroMeanPeriodicL2 Ω)
    (i : ℕ+ ⊕ ℕ+) :
    fourierAnalysis Ω u i = 0 :=
  dite_eq_right_iff.mpr fun h => absurd h hΩ

lemma fourierAnalysis_inl {Ω : ℝ} (hΩ : 0 < Ω) (u : ZeroMeanPeriodicL2 Ω) (m : ℕ+) :
    fourierAnalysis Ω u (Sum.inl m) =
      ∫ t : AddCircle (period Ω), cosBasis Ω m t • u.1 t ∂periodMeasure Ω :=
  dite_eq_left_of_eq_true (eq_true hΩ)

lemma fourierAnalysis_inr {Ω : ℝ} (hΩ : 0 < Ω) (u : ZeroMeanPeriodicL2 Ω) (m : ℕ+) :
    fourierAnalysis Ω u (Sum.inr m) =
      ∫ t : AddCircle (period Ω), sinBasis Ω m t • u.1 t ∂periodMeasure Ω :=
  dite_eq_left_of_eq_true (eq_true hΩ)

private lemma integrable_continuous_smul_periodicL2 {Ω : ℝ} (hΩ : 0 < Ω)
    (φ : C(AddCircle (period Ω), ℝ)) (u : ZeroMeanPeriodicL2 Ω) :
    Integrable (fun t : AddCircle (period Ω) => φ t • u.1 t) (periodMeasure Ω) := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
  exact (periodicL2_integrable hΩ u.1).bdd_smul C φ.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => hC t (Set.mem_univ t))

private lemma inner_modeEmbed_eq_inner_fourierAnalysis {Ω : ℝ} (hΩ : 0 < Ω)
    (i : ℕ+ ⊕ ℕ+) (a : L2Seq) (u : ZeroMeanPeriodicL2 Ω) :
    ⟪modeEmbed hΩ i a, u⟫_ℝ = ⟪a, fourierAnalysis Ω u i⟫_ℝ := by
  have hgen : ∀ (φ : C(AddCircle (period Ω), ℝ))
      (hφ0 : ∫ t, φ t ∂periodMeasure Ω = 0) (hφ1 : ∫ t, (φ t) ^ 2 ∂periodMeasure Ω = 1),
      ⟪(profileModeIsometry hΩ φ hφ0 hφ1 a : PeriodicL2 Ω), u.1⟫_ℝ =
        ⟪a, ∫ t : AddCircle (period Ω), φ t • u.1 t ∂periodMeasure Ω⟫_ℝ := by
    intro φ hφ0 hφ1
    rw [L2.inner_def]
    have hae : (fun t : AddCircle (period Ω) =>
        ⟪(profileModeIsometry hΩ φ hφ0 hφ1 a : PeriodicL2 Ω) t, u.1 t⟫_ℝ) =ᵐ[periodMeasure Ω]
        fun t => ⟪a, φ t • u.1 t⟫_ℝ := by
      filter_upwards [MemLp.coeFn_toLp (memLp_profile_smul hΩ φ a)] with t ht
      change ⟪(MemLp.toLp (fun s => φ s • a) (memLp_profile_smul hΩ φ a)) t, u.1 t⟫_ℝ = _
      rw [ht, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [integral_congr_ae hae]
    exact integral_inner (integrable_continuous_smul_periodicL2 hΩ φ u) a
  cases i with
  | inl m =>
    simp only [modeEmbed, cosMode, fourierAnalysis, dite_eq_left_of_eq_true (eq_true hΩ)]
    exact hgen ⟨cosBasis Ω m, continuous_cosBasis Ω m⟩ (integral_cosBasis_zero hΩ m)
      (by simpa [sq] using cosBasis_inner_cosBasis hΩ m m)
  | inr m =>
    simp only [modeEmbed, sinMode, fourierAnalysis, dite_eq_left_of_eq_true (eq_true hΩ)]
    exact hgen ⟨sinBasis Ω m, continuous_sinBasis Ω m⟩ (integral_sinBasis_zero hΩ m)
      (by simpa [sq] using sinBasis_inner_sinBasis hΩ m m)

private lemma fourierAnalysis_eq_zero_imp_zero {Ω : ℝ} (hΩ : 0 < Ω) (u : ZeroMeanPeriodicL2 Ω)
    (h : ∀ i : ℕ+ ⊕ ℕ+, fourierAnalysis Ω u i = 0) : u = 0 := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  ext1
  rw [Lp.ext_iff]
  have hcoord : ∀ n : ℤ, ∀ᵐ t : AddCircle (period Ω) ∂periodMeasure Ω, (u.1 t) n = 0 := by
    intro n
    let fn : AddCircle (period Ω) → ℂ := fun t => ((u.1 t) n : ℂ)
    have hreal : MemLp (fun t : AddCircle (period Ω) => (u.1 t) n) 2 (periodMeasure Ω) :=
      (Lp.memLp u.1).of_le_mul (c := 1)
        ((lp.evalCLM ℝ (fun _ : ℤ => ℝ) 2 n).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable u.1))
        (Filter.Eventually.of_forall fun t => by
          rw [one_mul]
          simpa [Real.norm_eq_abs] using
            lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (u.1 t) n)
    have hmem : MemLp fn 2 (periodMeasure Ω) :=
      hreal.of_le_mul (c := 1)
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hreal.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t => by simp [fn])
    have hcoeff0 : fourierCoeff fn 0 = 0 := by
      have h0 := (temporalFourierCoeff_zero_iff hΩ u.1 n).mpr
        ((mem_zeroMeanSubmodule_iff hΩ u.1).mp u.2 n)
      simpa [fn, temporalFourierCoeff, dite_eq_left_of_eq_true (eq_true hΩ)] using h0
    have hcoeff_pos : ∀ m : ℕ+, fourierCoeff fn (m : ℤ) = 0 := by
      intro m
      have hc := congr_fun (congrArg Subtype.val (h (Sum.inl m))) n
      have hs := congr_fun (congrArg Subtype.val (h (Sum.inr m))) n
      simp only [fourierAnalysis, dite_eq_left_of_eq_true (eq_true hΩ), lp.coeFn_zero,
        Pi.zero_apply] at hc hs
      have heval_c : (∫ t : AddCircle (period Ω), cosBasis Ω m t • u.1 t ∂periodMeasure Ω) n =
          ∫ t : AddCircle (period Ω), cosBasis Ω m t * (u.1 t) n ∂periodMeasure Ω :=
        (ContinuousLinearMap.integral_comp_comm (lp.evalCLM ℝ (fun _ : ℤ => ℝ) 2 n)
          (integrable_continuous_smul_periodicL2 hΩ
            ⟨cosBasis Ω m, continuous_cosBasis Ω m⟩ u)).symm
      have heval_s : (∫ t : AddCircle (period Ω), sinBasis Ω m t • u.1 t ∂periodMeasure Ω) n =
          ∫ t : AddCircle (period Ω), sinBasis Ω m t * (u.1 t) n ∂periodMeasure Ω :=
        (ContinuousLinearMap.integral_comp_comm (lp.evalCLM ℝ (fun _ : ℤ => ℝ) 2 n)
          (integrable_continuous_smul_periodicL2 hΩ
            ⟨sinBasis Ω m, continuous_sinBasis Ω m⟩ u)).symm
      rw [heval_c] at hc
      rw [heval_s] at hs
      have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hcos_int : ∫ t : AddCircle (period Ω),
          (fourier (m : ℤ) t).re * (u.1 t) n ∂periodMeasure Ω = 0 := by
        have h1 : ∫ t : AddCircle (period Ω), cosBasis Ω m t * (u.1 t) n ∂periodMeasure Ω =
            Real.sqrt 2 * ∫ t : AddCircle (period Ω),
              (fourier (m : ℤ) t).re * (u.1 t) n ∂periodMeasure Ω := by
          simp_rw [cosBasis, mul_assoc]; exact integral_const_mul _ _
        rw [h1, mul_eq_zero] at hc
        exact hc.resolve_left hsq2
      have hsin_int : ∫ t : AddCircle (period Ω),
          (fourier (m : ℤ) t).im * (u.1 t) n ∂periodMeasure Ω = 0 := by
        have h1 : ∫ t : AddCircle (period Ω), sinBasis Ω m t * (u.1 t) n ∂periodMeasure Ω =
            Real.sqrt 2 * ∫ t : AddCircle (period Ω),
              (fourier (m : ℤ) t).im * (u.1 t) n ∂periodMeasure Ω := by
          simp_rw [sinBasis, mul_assoc]; exact integral_const_mul _ _
        rw [h1, mul_eq_zero] at hs
        exact hs.resolve_left hsq2
      have hprob : IsProbabilityMeasure (periodMeasure Ω) := isProbabilityMeasure_periodMeasure hΩ
      have hint_real : Integrable (fun t : AddCircle (period Ω) => (u.1 t) n) (periodMeasure Ω) :=
        hreal.integrable one_le_two
      simp only [fourierCoeff, fourier_neg, smul_eq_mul, ← periodMeasure_eq_haarAddCircle hΩ]
      have hdecomp : (fun t : AddCircle (period Ω) =>
          starRingEnd ℂ (fourier (m : ℤ) t) * fn t) =
          fun t => RCLike.ofReal ((fourier (m : ℤ) t).re * (u.1 t) n) +
            (RCLike.ofReal (-((fourier (m : ℤ) t).im * (u.1 t) n)) * Complex.I) := by
        ext t; dsimp [fn]; apply Complex.ext <;> simp
      have hint_re : Integrable (fun t : AddCircle (period Ω) =>
          (fourier (m : ℤ) t).re * (u.1 t) n) (periodMeasure Ω) :=
        hint_real.bdd_mul
          (Complex.continuous_re.comp (fourier (m : ℤ)).continuous).aestronglyMeasurable
          (Filter.Eventually.of_forall fun t =>
            (Complex.abs_re_le_norm _).trans_eq (by rw [fourier_apply, Circle.norm_coe]))
      have hint_im : Integrable (fun t : AddCircle (period Ω) =>
          (fourier (m : ℤ) t).im * (u.1 t) n) (periodMeasure Ω) :=
        hint_real.bdd_mul
          (Complex.continuous_im.comp (fourier (m : ℤ)).continuous).aestronglyMeasurable
          (Filter.Eventually.of_forall fun t =>
            (Complex.abs_im_le_norm _).trans_eq (by rw [fourier_apply, Circle.norm_coe]))
      have hint_im_neg : Integrable (fun t : AddCircle (period Ω) =>
          -((fourier (m : ℤ) t).im * (u.1 t) n)) (periodMeasure Ω) := hint_im.neg
      rw [hdecomp, integral_add hint_re.ofReal (hint_im_neg.ofReal.mul_const Complex.I),
        integral_mul_const, integral_ofReal, integral_ofReal, integral_neg, hcos_int, hsin_int]
      simp
    have hcoeff_all : ∀ k : ℤ, fourierCoeff fn k = 0 := by
      intro k
      rcases lt_trichotomy k 0 with hneg | rfl | hpos
      · have hm : ((⟨(-k).toNat, by omega⟩ : ℕ+) : ℤ) = -k := by simp; omega
        have hconj := temporalFourierCoeff_conj_symm hΩ u.1 n (-k)
        rw [neg_neg] at hconj
        have hpos_tf : temporalFourierCoeff Ω u.1 n (-k) = 0 := by
          simp only [temporalFourierCoeff, dite_eq_left_of_eq_true (eq_true hΩ)]
          rw [← hm]; exact hcoeff_pos _
        rw [hpos_tf, map_zero] at hconj
        simpa [temporalFourierCoeff, dite_eq_left_of_eq_true (eq_true hΩ)] using hconj
      · exact hcoeff0
      · have hm : ((⟨k.toNat, by omega⟩ : ℕ+) : ℤ) = k := by simp; omega
        rw [← hm]; exact hcoeff_pos _
    have hmem_haar : MemLp fn 2 AddCircle.haarAddCircle := by
      rwa [← periodMeasure_eq_haarAddCircle hΩ]
    have hpars := tsum_sq_fourierCoeff (hmem_haar.toLp fn)
    have hcoeff_lp : ∀ k : ℤ, fourierCoeff (hmem_haar.toLp fn) k = 0 := by
      intro k
      rw [fourierCoeff_congr_ae hmem_haar.coeFn_toLp]
      exact hcoeff_all k
    simp_rw [hcoeff_lp, norm_zero, sq, mul_zero, tsum_zero] at hpars
    simp_rw [← sq] at hpars
    have hae0 : (fun t : AddCircle (period Ω) => ‖(hmem_haar.toLp fn) t‖ ^ 2) =ᵐ[
        AddCircle.haarAddCircle] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        ((Lp.memLp (hmem_haar.toLp fn)).norm.integrable_sq)).mp hpars.symm
    have hae0' : (fun t : AddCircle (period Ω) => (u.1 t) n) =ᵐ[AddCircle.haarAddCircle] 0 := by
      filter_upwards [hae0, hmem_haar.coeFn_toLp] with t ht1 ht2
      have hsq0 : ‖fn t‖ ^ 2 = 0 := by simpa [ht2] using ht1
      exact Complex.ofReal_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    have hμ : ae (periodMeasure Ω) = ae AddCircle.haarAddCircle :=
      congrArg ae (periodMeasure_eq_haarAddCircle hΩ)
    rw [Filter.Eventually, hμ]
    exact hae0'
  filter_upwards [ae_all_iff.mpr hcoord,
    Lp.coeFn_zero L2Seq 2 (periodMeasure Ω)] with t ht hzero
  change u.1 t = ((0 : PeriodicL2 Ω) : AddCircle (period Ω) → L2Seq) t
  rw [hzero, Pi.zero_apply]
  ext n
  simpa using ht n

theorem isHilbertSum_modeEmbed {Ω : ℝ} (hΩ : 0 < Ω) :
    IsHilbertSum ℝ (fun _ : ℕ+ ⊕ ℕ+ => L2Seq) (modeEmbed hΩ) := by
  refine IsHilbertSum.mk (orthogonalFamily_modeEmbed hΩ) ?_
  intro u _
  by_contra hnotmem
  let K := (⨆ i : ℕ+ ⊕ ℕ+, LinearMap.range (modeEmbed hΩ i).toLinearMap).topologicalClosure
  have hclosure : IsClosed (K : Set (ZeroMeanPeriodicL2 Ω)) :=
    Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hclosure.completeSpace_coe
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let p := K.starProjection u
  have hv_ne : u - p ≠ 0 :=
    sub_ne_zero.mpr (fun heq => hnotmem (heq ▸ K.starProjection_apply_mem u))
  apply hv_ne
  refine fourierAnalysis_eq_zero_imp_zero hΩ (u - p) fun i => ?_
  have horth_a : ∀ a : L2Seq, ⟪a, fourierAnalysis Ω (u - p) i⟫_ℝ = 0 := by
    intro a
    rw [← inner_modeEmbed_eq_inner_fourierAnalysis hΩ i a (u - p), real_inner_comm]
    exact K.starProjection_inner_eq_zero u (modeEmbed hΩ i a)
      (Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem i ⟨a, rfl⟩))
  exact inner_self_eq_zero.mp (horth_a (fourierAnalysis Ω (u - p) i))

/-- Canonical linear isometry equivalence `X^0 ≃ₗᵢ[ℝ] ℓ^2(ℕ+ ⊕ ℕ+; ℓ^2(ℤ))` via real
cosine/sine Fourier expansion (`eq:FTX2`, `eq:norml2`). -/
def fourierEquivX0 {Ω : ℝ} (hΩ : 0 < Ω) : ZeroMeanPeriodicL2 Ω ≃ₗᵢ[ℝ] FourierModeSeq :=
  (isHilbertSum_modeEmbed hΩ).linearIsometryEquiv

lemma fourierEquivX0_apply {Ω : ℝ} (hΩ : 0 < Ω) (u : ZeroMeanPeriodicL2 Ω) (i : ℕ+ ⊕ ℕ+) :
    fourierEquivX0 hΩ u i = fourierAnalysis Ω u i := by
  apply ext_inner_left ℝ
  intro a
  rw [← inner_modeEmbed_eq_inner_fourierAnalysis hΩ i a u]
  dsimp only [fourierEquivX0]
  have h1 :=
    IsHilbertSum.linearIsometryEquiv_symm_apply_single (isHilbertSum_modeEmbed hΩ) (i := i) a
  have h2 :=
    (isHilbertSum_modeEmbed hΩ).linearIsometryEquiv.inner_map_map (modeEmbed hΩ i a) u
  rw [← h1] at h2
  rw [LinearIsometryEquiv.apply_symm_apply, lp.inner_single_left, h1] at h2
  exact h2

lemma cosMode_eq_symm_single {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) (a : L2Seq) :
    cosMode hΩ m a = (fourierEquivX0 hΩ).symm (lp.single 2 (Sum.inl m) a) :=
  (IsHilbertSum.linearIsometryEquiv_symm_apply_single
    (isHilbertSum_modeEmbed hΩ) (i := Sum.inl m) a).symm

lemma sinMode_eq_symm_single {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) (b : L2Seq) :
    sinMode hΩ m b = (fourierEquivX0 hΩ).symm (lp.single 2 (Sum.inr m) b) :=
  (IsHilbertSum.linearIsometryEquiv_symm_apply_single
    (isHilbertSum_modeEmbed hΩ) (i := Sum.inr m) b).symm

/-- Parseval identity for `normX0Sq` in terms of real Fourier modes (`eq:norml2`). -/
theorem fourier_normX0Sq {Ω : ℝ} (hΩ : 0 < Ω) (u : ZeroMeanPeriodicL2 Ω) :
    normX0Sq Ω u =
      ∑' m : ℕ+,
        (‖fourierAnalysis Ω u (Sum.inl m)‖ ^ 2 + ‖fourierAnalysis Ω u (Sum.inr m)‖ ^ 2) := by
  rw [normX0Sq_eq_norm_sq, ← (fourierEquivX0 hΩ).norm_map u]
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum : Summable (fun i : ℕ+ ⊕ ℕ+ => ‖fourierEquivX0 hΩ u i‖ ^ 2) := by
    simpa [Real.norm_eq_abs] using (lp.memℓp (fourierEquivX0 hΩ u)).summable hp2
  have hsum' : Summable (fun i : ℕ+ ⊕ ℕ+ => ‖fourierAnalysis Ω u i‖ ^ 2) := by
    simpa [fourierEquivX0_apply hΩ u] using hsum
  have hnorm : ‖fourierEquivX0 hΩ u‖ ^ 2 = ∑' i : ℕ+ ⊕ ℕ+, ‖fourierEquivX0 hΩ u i‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum hp2 (fourierEquivX0 hΩ u)
  rw [hnorm, Summable.tsum_sum (hsum.comp_injective Sum.inl_injective)
    (hsum.comp_injective Sum.inr_injective)]
  simp_rw [fourierEquivX0_apply hΩ u]
  exact (Summable.tsum_add (hsum'.comp_injective Sum.inl_injective)
    (hsum'.comp_injective Sum.inr_injective)).symm

/-! ### 3. Joint Temporal-Spatial Plancherel Identity (`eq:norml2`, `eq:FTst`) -/

local instance instFactTwoPiPosPeriodic : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Joint temporal-spatial Fourier transform `\hat{\tilde{f}}_{k,m}` (`eq:FTst`, `main.tex:219`)
for temporal mode `m : ℕ+`. -/
def jointFourierCoeff (Ω : ℝ) (f : ZeroMeanPeriodicL2 Ω) (m : ℕ+) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
  (1 / Real.sqrt 2 : ℝ) •
    (spatialFourierLp (fourierAnalysis Ω f (Sum.inl m)) -
     Complex.I • spatialFourierLp (fourierAnalysis Ω f (Sum.inr m)))

lemma jointFourierCoeff_def (Ω : ℝ) (f : ZeroMeanPeriodicL2 Ω) (m : ℕ+) :
    jointFourierCoeff Ω f m =
      (1 / Real.sqrt 2 : ℝ) •
        (spatialFourierLp (fourierAnalysis Ω f (Sum.inl m)) -
         Complex.I • spatialFourierLp (fourierAnalysis Ω f (Sum.inr m))) := by
  unfold jointFourierCoeff; rfl

/-- Joint temporal-spatial Plancherel identity for `normX0Sq` (`eq:norml2`, `main.tex:182`). -/
theorem plancherel_normX0Sq {Ω : ℝ} (hΩ : 0 < Ω) (u : ZeroMeanPeriodicL2 Ω) :
    normX0Sq Ω u =
      ∑' m : ℕ+, 2 * ∫ k : AddCircle (2 * Real.pi),
        ‖jointFourierCoeff Ω u m k‖ ^ 2 ∂AddCircle.haarAddCircle := by
  rw [fourier_normX0Sq hΩ u]
  congr 1; ext m
  have hfa : ‖spatialFourierLp (fourierAnalysis Ω u (Sum.inl m))‖ ^ 2 =
      ‖fourierAnalysis Ω u (Sum.inl m)‖ ^ 2 := by
    rw [spatialFourierLp_def, LinearIsometryEquiv.norm_map, toComplexL2.norm_map]
  have hfb : ‖spatialFourierLp (fourierAnalysis Ω u (Sum.inr m))‖ ^ 2 =
      ‖fourierAnalysis Ω u (Sum.inr m)‖ ^ 2 := by
    rw [spatialFourierLp_def, LinearIsometryEquiv.norm_map, toComplexL2.norm_map]
  have him : (⟪spatialFourierLp (fourierAnalysis Ω u (Sum.inl m)),
      spatialFourierLp (fourierAnalysis Ω u (Sum.inr m))⟫_ℂ).im = 0 := by
    rw [spatialFourierLp_def, spatialFourierLp_def,
      LinearIsometryEquiv.inner_map_map, lp.inner_eq_tsum, ← Complex.imCLM_apply,
      Complex.imCLM.map_tsum (lp.summable_inner _ _)]
    simp [toComplexL2_apply]
  set fa := spatialFourierLp (fourierAnalysis Ω u (Sum.inl m))
  set fb := spatialFourierLp (fourierAnalysis Ω u (Sum.inr m))
  have horth_c : (⟪fa, Complex.I • fb⟫_ℂ).re = 0 := by
    rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      him, neg_zero]
  have horth_r : ⟪fa, Complex.I • fb⟫_ℝ = 0 := by
    rw [L2.inner_def, ← horth_c, L2.inner_def]
    have hre_int := integral_re (L2.integrable_inner (𝕜 := ℂ) fa (Complex.I • fb))
    change ∫ k : AddCircle (2 * Real.pi),
        (⟪fa k, (Complex.I • fb) k⟫_ℂ).re ∂AddCircle.haarAddCircle =
      (∫ k : AddCircle (2 * Real.pi),
        ⟪fa k, (Complex.I • fb) k⟫_ℂ ∂AddCircle.haarAddCircle).re at hre_int
    rw [← hre_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    simp [RCLike.inner_apply, Complex.mul_re]
  have hpyth := norm_sub_sq_real fa (Complex.I • fb)
  rw [horth_r, norm_smul, Complex.norm_I, one_mul] at hpyth
  have hnorm_jf : ‖jointFourierCoeff Ω u m‖ ^ 2 = (1 / 2 : ℝ) * (‖fa‖ ^ 2 + ‖fb‖ ^ 2) := by
    dsimp [jointFourierCoeff]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      one_div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hinner_jf : ⟪jointFourierCoeff Ω u m, jointFourierCoeff Ω u m⟫_ℂ =
      ∫ k : AddCircle (2 * Real.pi),
        ⟪jointFourierCoeff Ω u m k, jointFourierCoeff Ω u m k⟫_ℂ
          ∂AddCircle.haarAddCircle := L2.inner_def _ _
  rw [inner_self_eq_norm_sq_to_K (jointFourierCoeff Ω u m)] at hinner_jf
  have hcast_lhs : (RCLike.ofReal ‖jointFourierCoeff Ω u m‖ ^ 2 : ℂ) =
      ((‖jointFourierCoeff Ω u m‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast_lhs] at hinner_jf
  have hpt : ∀ k : AddCircle (2 * Real.pi),
      ⟪jointFourierCoeff Ω u m k, jointFourierCoeff Ω u m k⟫_ℂ =
        ((‖jointFourierCoeff Ω u m k‖ ^ 2 : ℝ) : ℂ) := fun _ => by simp
  have hφ : Integrable (fun k : AddCircle (2 * Real.pi) =>
      ⟪jointFourierCoeff Ω u m k, jointFourierCoeff Ω u m k⟫_ℂ) AddCircle.haarAddCircle :=
    L2.integrable_inner (𝕜 := ℂ) (jointFourierCoeff Ω u m) (jointFourierCoeff Ω u m)
  have hre := congrArg Complex.re hinner_jf
  have hre2 := integral_re hφ
  change ∫ k : AddCircle (2 * Real.pi),
      (⟪jointFourierCoeff Ω u m k, jointFourierCoeff Ω u m k⟫_ℂ).re ∂AddCircle.haarAddCircle =
    (∫ k : AddCircle (2 * Real.pi),
      ⟪jointFourierCoeff Ω u m k, jointFourierCoeff Ω u m k⟫_ℂ ∂AddCircle.haarAddCircle).re at hre2
  rw [← hre2] at hre
  simp only [hpt, Complex.ofReal_re] at hre
  rw [← hre, hnorm_jf, hfa, hfb]
  ring

end

end

end Papers.arxiv_2011_09738
