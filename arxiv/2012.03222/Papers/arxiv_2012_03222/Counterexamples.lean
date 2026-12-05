module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Mikhail Lifshits, "On the
   distribution of the last exit time over a slowly growing linear boundary for a Gaussian
   process", arXiv:2012.03222 (v1), https://arxiv.org/abs/2012.03222. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.StationaryGaussian
public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2012_03222.Defs

import PaperLib.Probability.BrownianMotion.ParabolicDrift
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.FoldedNormal.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-! # Counterexamples to the Uncorrected Pickands--Piterbarg Statement

This module formalizes two explicit, genuine-carrier counterexamples showing why the uncorrected
statement of the Pickands--Piterbarg asymptotics requires both variance-normalized covariance
separation ($\limsup_{t \to \infty} \rho(t) < v^2$) and a growth/decay control (such as
logarithmic covariance decay at infinity):

1. **Unnormalized `limsup` counterexample (`cosineProcess`)**: the scaled trigonometric process
   $Y(t) = \frac{1}{2}(Z_0 \cos t + Z_1 \sin t)$ on $(\mathbb{R}^2, \mathcal{N}(0, I_2))$ has
   covariance $\rho(t) = \frac{1}{4}\cos t$, local expansion with $v = \frac{1}{2}$,
   $Q = \frac{1}{2}$, $\alpha = 2$, and satisfies $\limsup_{t \to \infty} \rho(t) \le \frac{1}{4}
   < 1$, yet for $t_n = 2\pi(n + 1)$ and $x_n = n + 1$ the exact excursion probability
   $e^{-2 x_n^2}$ divided by the Pickands--Piterbarg expression $(n + 1) e^{-2 x_n^2}$ tends to
   $0 \neq 1$.
2. **Exponential-horizon counterexample without covariance decay (`mixedOUProcess`)**: mixing a
   standard Gaussian variable with an independent everywhere-continuous stationary
   Ornstein--Uhlenbeck process gives $Y(t) = \frac{1}{\sqrt{2}}\xi + \frac{1}{\sqrt{2}} U(t)$ with
   covariance $\rho(t) = \frac{1}{2} + \frac{1}{2} e^{-|t|}$, local expansion with $v = 1$,
   $Q = \frac{1}{2}$, $\alpha = 1$, and $\limsup_{t \to \infty} \rho(t) = \frac{1}{2} < v^2 = 1$,
   yet for $x_n = n + 1$ and $t_n = e^{0.49 x_n^2}$ the excursion probability divided by the
   Pickands--Piterbarg expression tends to $0 \neq 1$.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_03222

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped NNReal ENNReal

public section

/-! ## Private Measure and Gaussian Helpers -/

private lemma hasGaussianLaw_comp_mp {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {X : Ω₂ → E} {f : Ω₁ → Ω₂}
    (hX : HasGaussianLaw X μ₂) (hf : MeasurePreserving f μ₁ μ₂) :
    HasGaussianLaw (X ∘ f) μ₁ := by
  have hm : AEMeasurable (X ∘ f) μ₁ :=
    hX.aemeasurable.comp_quasiMeasurePreserving hf.quasiMeasurePreserving
  have hmap : μ₁.map (X ∘ f) = μ₂.map X := by
    have h1 : (μ₁.map f).map X = μ₁.map (X ∘ f) := by
      refine AEMeasurable.map_map_of_aemeasurable ?_ hf.aemeasurable
      rw [hf.map_eq]
      exact hX.aemeasurable
    rw [← h1, hf.map_eq]
  have : IsGaussian (μ₁.map (X ∘ f)) := by
    rw [hmap]
    exact hX.isGaussian_map
  exact IsGaussian.hasGaussianLaw hm

private lemma integral_comp_mp_real {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {g : Ω₂ → ℝ} {f : Ω₁ → Ω₂}
    (hf : MeasurePreserving f μ₁ μ₂) (hg : AEMeasurable g μ₂) :
    ∫ x, g (f x) ∂μ₁ = ∫ y, g y ∂μ₂ := by
  have h := integral_map hf.aemeasurable (by rw [hf.map_eq]; exact hg.aestronglyMeasurable)
  rw [hf.map_eq] at h
  exact h.symm

private lemma covariance_comp_mp_real {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {g₁ g₂ : Ω₂ → ℝ} {f : Ω₁ → Ω₂}
    (hf : MeasurePreserving f μ₁ μ₂) (hg₁ : AEMeasurable g₁ μ₂) (hg₂ : AEMeasurable g₂ μ₂) :
    cov[g₁ ∘ f, g₂ ∘ f; μ₁] = cov[g₁, g₂; μ₂] := by
  have h := covariance_map (μ := μ₁) (Z := f) (X := g₁) (Y := g₂)
    (by rw [hf.map_eq]; exact hg₁.aestronglyMeasurable)
    (by rw [hf.map_eq]; exact hg₂.aestronglyMeasurable)
    hf.aemeasurable
  rw [hf.map_eq] at h
  exact h.symm

private lemma gaussianReal_measureReal_Ici (a : ℝ) :
    (gaussianReal 0 1).real (Set.Ici a) = gaussianQ a := by
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hset : Set.Ici a = {a} ∪ Set.Ioi a := by
    ext x
    simp [le_iff_eq_or_lt]
  have hmeas : gaussianReal 0 1 (Set.Ici a) = gaussianReal 0 1 (Set.Ioi a) := by
    refine le_antisymm ?_ (measure_mono Set.Ioi_subset_Ici_self)
    calc gaussianReal 0 1 (Set.Ici a)
        = gaussianReal 0 1 ({a} ∪ Set.Ioi a) := by rw [hset]
      _ ≤ gaussianReal 0 1 {a} + gaussianReal 0 1 (Set.Ioi a) := measure_union_le _ _
      _ = gaussianReal 0 1 (Set.Ioi a) := by rw [measure_singleton, zero_add]
  rw [Measure.real, hmeas, ← Measure.real, ← gaussianQ_eq_measureReal_Ioi]

private lemma gaussianReal_measureReal_Iic_neg (a : ℝ) :
    (gaussianReal 0 1).real (Set.Iic (-a)) = gaussianQ a := by
  have hneg : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (-a) = Set.Ici a := by
    ext x
    simp
  rw [← hneg, Measure.real, Measure.map_apply measurable_neg measurableSet_Iic, hpre,
    ← Measure.real, gaussianReal_measureReal_Ici]

private lemma tendsto_exp_neg_const_mul_sq_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.exp (-c * ((n : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp h1
  have hmul : Tendsto (fun n : ℕ ↦ c * ((n : ℝ) + 1) ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop hc hsq
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(c * ((n : ℝ) + 1) ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  simpa [neg_mul] using hexp

private lemma tendsto_mul_exp_neg_const_mul_sq_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * Real.exp (-c * ((n : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) (?_ :
      Tendsto (fun n : ℕ ↦ (c * ((n : ℝ) + 1))⁻¹) atTop (𝓝 0))
  · set u : ℝ := (n : ℝ) + 1
    have hu : 0 < u := by positivity
    have h1 : c * u ^ 2 + 1 ≤ Real.exp (c * u ^ 2) := Real.add_one_le_exp (c * u ^ 2)
    have hpos : 0 < c * u ^ 2 := by positivity
    have hexp_le : Real.exp (-c * u ^ 2) ≤ (c * u ^ 2)⁻¹ := by
      rw [neg_mul, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) hpos]
      linarith
    calc u * Real.exp (-c * u ^ 2)
        ≤ u * (c * u ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hexp_le hu.le
      _ = (c * u)⁻¹ := by
          field_simp [hc.ne', hu.ne']
  · have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop hc h1)

/-! ## Counterexample 1: Unnormalized `limsup ρ < 1` -/

/-- Scaled trigonometric Gaussian process
$Y(t, \omega) = \frac{1}{2}(\omega_0 \cos t + \omega_1 \sin t)$ on $\mathbb{R}^2$. -/
@[expose] noncomputable def cosineProcess (t : ℝ) (ω : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (ω 0 * Real.cos t + ω 1 * Real.sin t)

/-- Unapplied definitional equation for `cosineProcess`. -/
theorem cosineProcess_def :
    cosineProcess = fun t ω ↦ (1 / 2 : ℝ) * (ω 0 * Real.cos t + ω 1 * Real.sin t) := rfl

/-- Evaluation formula for `cosineProcess`. -/
@[simp, grind =]
theorem cosineProcess_apply (t : ℝ) (ω : Fin 2 → ℝ) :
    cosineProcess t ω = (1 / 2 : ℝ) * (ω 0 * Real.cos t + ω 1 * Real.sin t) := rfl

/-- Every sample path of `cosineProcess` is continuous on `ℝ`. -/
theorem continuous_cosineProcess (ω : Fin 2 → ℝ) : Continuous (cosineProcess · ω) := by
  simp only [cosineProcess_apply]
  exact continuous_const.mul
    ((continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin))

/-- Under the standard two-dimensional product Gaussian measure, `cosineProcess` is a centered
stationary Gaussian process with covariance function `t ↦ (1 / 4) * cos t`. -/
theorem isCenteredStationaryGaussianProcess_cosineProcess :
    IsCenteredStationaryGaussianProcess cosineProcess
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) (fun t ↦ (1 / 4 : ℝ) * Real.cos t) := by
  set P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  have hmp (i : Fin 2) :
      MeasurePreserving (fun ω : Fin 2 → ℝ ↦ ω i) P (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i
  have hcoord_law (i : Fin 2) : HasGaussianLaw (fun ω : Fin 2 → ℝ ↦ ω i) P := by
    have : IsGaussian (P.map (fun ω : Fin 2 → ℝ ↦ ω i)) := by
      rw [(hmp i).map_eq]
      infer_instance
    exact IsGaussian.hasGaussianLaw (hmp i).aemeasurable
  have hcoord_indep : iIndepFun (fun i (ω : Fin 2 → ℝ) ↦ ω i) P :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ gaussianReal 0 1) (fun _ ↦ aemeasurable_id)
  have hcoord_int (i : Fin 2) : Integrable (fun ω : Fin 2 → ℝ ↦ ω i) P :=
    (hmp i).integrable_comp_of_integrable (IsGaussian.integrable_id (μ := gaussianReal 0 1))
  have hcoord_mean (i : Fin 2) : ∫ ω, ω i ∂P = 0 := by
    have h := integral_comp_mp_real (hmp i) (g := id) aemeasurable_id
    simpa [integral_id_gaussianReal] using h
  have hcoord_memLp (i : Fin 2) : MemLp (fun ω : Fin 2 → ℝ ↦ ω i) 2 P :=
    (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).comp_measurePreserving (hmp i)
  have hcov_self (i : Fin 2) : cov[fun ω : Fin 2 → ℝ ↦ ω i, fun ω : Fin 2 → ℝ ↦ ω i; P] = 1 := by
    have h := covariance_comp_mp_real (hmp i) (g₁ := id) (g₂ := id)
      aemeasurable_id aemeasurable_id
    rw [covariance_self aemeasurable_id, variance_id_gaussianReal] at h
    simpa using h
  have hcov_01 : cov[fun ω : Fin 2 → ℝ ↦ ω 0, fun ω : Fin 2 → ℝ ↦ ω 1; P] = 0 :=
    (hcoord_indep.indepFun (by decide : (0 : Fin 2) ≠ 1)).covariance_eq_zero
      (hcoord_memLp 0) (hcoord_memLp 1)
  have hcov_10 : cov[fun ω : Fin 2 → ℝ ↦ ω 1, fun ω : Fin 2 → ℝ ↦ ω 0; P] = 0 := by
    rw [covariance_comm]
    exact hcov_01
  refine ⟨⟨fun I ↦ ?_⟩, fun t ↦ ?_, fun s t ↦ ?_,
    Filter.Eventually.of_forall continuous_cosineProcess⟩
  · let T : (Fin 2 → ℝ) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun t : I ↦
        ((1 / 2 : ℝ) * Real.cos (t : ℝ)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
        ((1 / 2 : ℝ) * Real.sin (t : ℝ)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
    have hres := (hcoord_indep.hasGaussianLaw hcoord_law).map_fun T
    have heq : (fun ω : Fin 2 → ℝ ↦ T (fun i ↦ ω i)) =
        fun ω ↦ I.restrict (cosineProcess · ω) := by
      ext ω t
      simp only [T, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.restrict_def, cosineProcess_apply]
      ring
    rwa [heq] at hres
  · simp only [cosineProcess_apply]
    rw [integral_const_mul,
      integral_add ((hcoord_int 0).mul_const _) ((hcoord_int 1).mul_const _),
      integral_mul_const, integral_mul_const, hcoord_mean 0, hcoord_mean 1]
    ring
  · have hfn (u : ℝ) : cosineProcess u =
        (fun ω : Fin 2 → ℝ ↦ ((1 / 2 : ℝ) * Real.cos u) * ω 0) +
        (fun ω : Fin 2 → ℝ ↦ ((1 / 2 : ℝ) * Real.sin u) * ω 1) := by
      ext ω
      simp only [cosineProcess_apply, Pi.add_apply]
      ring
    rw [hfn s, hfn t,
      covariance_add_left ((hcoord_memLp 0).const_mul _) ((hcoord_memLp 1).const_mul _)
        (((hcoord_memLp 0).const_mul _).add ((hcoord_memLp 1).const_mul _)),
      covariance_add_right ((hcoord_memLp 0).const_mul _) ((hcoord_memLp 0).const_mul _)
        ((hcoord_memLp 1).const_mul _),
      covariance_add_right ((hcoord_memLp 1).const_mul _) ((hcoord_memLp 0).const_mul _)
        ((hcoord_memLp 1).const_mul _),
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right,
      hcov_self 0, hcov_self 1, hcov_01, hcov_10, Real.cos_sub]
    ring

/-- Local quadratic covariance expansion for `cosineProcess`:
`(1 / 4) * cos t = (1 / 2)^2 * (1 - (1 / 2) * |t|^2 + o(|t|^2))` as `t → 0`. -/
theorem hasLocalCovExpansion_cosineProcess :
    HasLocalCovExpansion (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.cos t) (1 / 2) (1 / 2) 2 := by
  rw [hasLocalCovExpansion_iff, Asymptotics.isLittleO_iff_tendsto']
  · have hsin : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
      have hderiv := (Real.hasDerivAt_sin 0).tendsto_slope_zero
      simpa [Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using hderiv
    have hhalf_map : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun t : ℝ ↦ t / 2) := continuous_id.div_const 2
        have h0 := hc.tendsto (0 : ℝ)
        rw [zero_div] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact div_ne_zero ht two_ne_zero
    have hcomp : Tendsto (fun t : ℝ ↦ Real.sin (t / 2) / (t / 2)) (𝓝[≠] 0) (𝓝 1) :=
      hsin.comp hhalf_map
    have hlim : Tendsto
        (fun t : ℝ ↦ (1 / 8 : ℝ) * (1 - (Real.sin (t / 2) / (t / 2)) ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ 1 - (Real.sin (t / 2) / (t / 2)) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hcomp.pow 2)
      simpa using h1.const_mul (1 / 8 : ℝ)
    let g : ℝ → ℝ := fun t ↦
      ((1 / 4 : ℝ) * Real.cos t - (1 / 2 : ℝ) ^ 2 * (1 - (1 / 2 : ℝ) * |t| ^ (2 : ℝ))) /
        |t| ^ (2 : ℝ)
    have hg0 : g 0 = 0 := by simp [g]
    have hlim_full : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_ne : t ≠ 0 := ht
      have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        have h := Real.cos_two_mul' (t / 2)
        have h2 : 2 * (t / 2) = t := by ring
        rw [h2, Real.cos_sq'] at h
        linarith
      dsimp only [g]
      rw [Real.rpow_two, sq_abs, hcos]
      field_simp [ht_ne]
      ring
    have hcont : ContinuousAt g 0 :=
      continuousWithinAt_compl_self.mp (by rw [ContinuousWithinAt, hg0]; exact hlim_full)
    simpa [g, hg0] using hcont.tendsto
  · filter_upwards with t ht
    have ht0 : t = 0 := by
      rw [Real.rpow_two, sq_abs] at ht
      exact sq_eq_zero_iff.mp ht
    rw [ht0]
    norm_num

/-- The unnormalized condition `limsup ρ atTop < 1` holds for `cosineProcess` (its covariance
is bounded above by `1 / 4`). -/
theorem limsup_cov_cosineProcess_lt_one :
    Filter.limsup (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.cos t) atTop < 1 := by
  have hle : Filter.limsup (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.cos t) atTop ≤ 1 / 4 := by
    refine Filter.limsup_le_of_le ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
    · exact isCoboundedUnder_le_of_le atTop (x := -(1 / 4 : ℝ)) fun t ↦ by
        nlinarith [Real.neg_one_le_cos t]
    · nlinarith [Real.cos_le_one t]
  linarith

/-- For every `t ≥ 2π` and every `ω : Fin 2 → ℝ`, the supremum of `cosineProcess · ω` on `[0, t]`
equals `(1 / 2) * √(ω 0 ^ 2 + ω 1 ^ 2)`. -/
theorem sSup_cosineProcess_Icc {t : ℝ} (ht : 2 * Real.pi ≤ t) (ω : Fin 2 → ℝ) :
    sSup ((cosineProcess · ω) '' Set.Icc 0 t) =
      (1 / 2 : ℝ) * Real.sqrt (ω 0 ^ 2 + ω 1 ^ 2) := by
  set r : ℝ := Real.sqrt (ω 0 ^ 2 + ω 1 ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = ω 0 ^ 2 + ω 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hle_all : ∀ s : ℝ, cosineProcess s ω ≤ (1 / 2 : ℝ) * r := by
    intro s
    rw [cosineProcess_apply]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hid : (ω 0 * Real.cos s + ω 1 * Real.sin s) ^ 2 +
        (ω 0 * Real.sin s - ω 1 * Real.cos s) ^ 2 = r ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq s
      nlinarith [hr_sq]
    have hsq_le : (ω 0 * Real.cos s + ω 1 * Real.sin s) ^ 2 ≤ r ^ 2 := by
      nlinarith [sq_nonneg (ω 0 * Real.sin s - ω 1 * Real.cos s)]
    exact le_of_sq_le_sq hsq_le hr_nonneg
  have h0t : (0 : ℝ) ≤ t := le_trans (by positivity) ht
  have hne : ((cosineProcess · ω) '' Set.Icc 0 t).Nonempty :=
    ⟨cosineProcess 0 ω, 0, left_mem_Icc.mpr h0t, rfl⟩
  have hbdd : BddAbove ((cosineProcess · ω) '' Set.Icc 0 t) :=
    ⟨(1 / 2 : ℝ) * r, by rintro _ ⟨s, _, rfl⟩; exact hle_all s⟩
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro _ ⟨s, _, rfl⟩
    exact hle_all s
  · by_cases hr0 : r = 0
    · have h0_eq : ω 0 ^ 2 + ω 1 ^ 2 = 0 := by
        rw [← hr_sq, hr0]
        ring
      have hw0 : ω 0 = 0 := by nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1)]
      have hw1 : ω 1 = 0 := by nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1)]
      have hval : (1 / 2 : ℝ) * r = cosineProcess 0 ω := by
        simp [cosineProcess_apply, hr0, hw0, hw1]
      rw [hval]
      exact le_csSup hbdd ⟨0, left_mem_Icc.mpr h0t, rfl⟩
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
      let z : ℂ := ⟨ω 0, ω 1⟩
      have hznorm : ‖z‖ = r := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp [z, r, sq]
      set θ : ℝ := Complex.arg z
      set s₀ : ℝ := if 0 ≤ θ then θ else θ + 2 * Real.pi
      have hθ_mem := Complex.arg_mem_Ioc z
      have hs₀_mem : s₀ ∈ Set.Icc 0 t := by
        dsimp only [s₀]
        split_ifs with hθ
        · exact ⟨hθ, le_trans hθ_mem.2 (by linarith [Real.pi_pos])⟩
        · push Not at hθ
          exact ⟨by linarith [hθ_mem.1], by linarith⟩
      have hcos_s₀ : Real.cos s₀ = Real.cos θ := by
        dsimp only [s₀]
        split_ifs
        · rfl
        · exact Real.cos_add_two_pi θ
      have hsin_s₀ : Real.sin s₀ = Real.sin θ := by
        dsimp only [s₀]
        split_ifs
        · rfl
        · exact Real.sin_add_two_pi θ
      have hcos_eq : r * Real.cos θ = ω 0 := by
        simpa [hznorm, z] using Complex.norm_mul_cos_arg z
      have hsin_eq : r * Real.sin θ = ω 1 := by
        simpa [hznorm, z] using Complex.norm_mul_sin_arg z
      have hval : cosineProcess s₀ ω = (1 / 2 : ℝ) * r := by
        rw [cosineProcess_apply, hcos_s₀, hsin_s₀]
        have hdot : ω 0 * Real.cos θ + ω 1 * Real.sin θ = r := by
          have h1 : r * (ω 0 * Real.cos θ + ω 1 * Real.sin θ) = r * r := by
            calc r * (ω 0 * Real.cos θ + ω 1 * Real.sin θ)
                = ω 0 * (r * Real.cos θ) + ω 1 * (r * Real.sin θ) := by ring
              _ = ω 0 ^ 2 + ω 1 ^ 2 := by rw [hcos_eq, hsin_eq]; ring
              _ = r * r := by rw [← sq, hr_sq]
          exact mul_left_cancel₀ hr_pos.ne' h1
        rw [hdot]
      rw [← hval]
      exact le_csSup hbdd ⟨s₀, hs₀_mem, rfl⟩

/-- Exact tail probability of the supremum of `cosineProcess` on `[0, t]` for `t ≥ 2π` and
`x ≥ 0`: `P {ω | x ≤ sup_{s ∈ [0, t]} cosineProcess s ω} = exp (-2 * x^2)`. -/
theorem measureReal_sSup_cosineProcess_Icc {t x : ℝ} (ht : 2 * Real.pi ≤ t) (hx : 0 ≤ x) :
    (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).real
        {ω | x ≤ sSup ((cosineProcess · ω) '' Set.Icc 0 t)} =
      Real.exp (-2 * x ^ 2) := by
  set P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let f : (Fin 2 → ℝ) → ℝ := fun ω ↦ ∑ i : Fin 2, ω i ^ 2
  have hf_meas : Measurable f :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2
  have hset :
      {ω : Fin 2 → ℝ | x ≤ sSup ((cosineProcess · ω) '' Set.Icc 0 t)} =
        f ⁻¹' Set.Ici (4 * x ^ 2) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici,
      sSup_cosineProcess_Icc ht ω, f, Fin.sum_univ_two]
    constructor
    · intro h
      have h2x : 2 * x ≤ Real.sqrt (ω 0 ^ 2 + ω 1 ^ 2) := by linarith
      have hsq := mul_self_le_mul_self (by positivity) h2x
      rw [Real.mul_self_sqrt (by positivity)] at hsq
      linarith
    · intro h
      have hsq : (2 * x) ^ 2 ≤ ω 0 ^ 2 + ω 1 ^ 2 := by linarith
      have h2x : 2 * x ≤ Real.sqrt (ω 0 ^ 2 + ω 1 ^ 2) :=
        Real.le_sqrt_of_sq_le hsq
      linarith
  have hmap : P.map f = expMeasure (1 / 2) := by
    have h1 := TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin 2) (v := 1)
    change P.map f = (TauCeti.Probability.chiSquaredMeasure (Fintype.card (Fin 2))).map
      (((1 : ℝ≥0) : ℝ) * ·) at h1
    rw [h1, Fintype.card_fin, Nat.cast_ofNat, TauCeti.Probability.chiSquaredMeasure_two]
    have hid : (fun y : ℝ ↦ ((1 : ℝ≥0) : ℝ) * y) = id := by
      ext y
      simp
    rw [hid, Measure.map_id]
  have hIci : (expMeasure (1 / 2)).real (Set.Ici (4 * x ^ 2)) =
      (expMeasure (1 / 2)).real (Set.Ioi (4 * x ^ 2)) := by
    have hsplit : Set.Ici (4 * x ^ 2) = {4 * x ^ 2} ∪ Set.Ioi (4 * x ^ 2) := by
      ext y
      simp [le_iff_eq_or_lt]
    have hmeas : expMeasure (1 / 2) (Set.Ici (4 * x ^ 2)) =
        expMeasure (1 / 2) (Set.Ioi (4 * x ^ 2)) := by
      refine le_antisymm ?_ (measure_mono Set.Ioi_subset_Ici_self)
      calc expMeasure (1 / 2) (Set.Ici (4 * x ^ 2))
          = expMeasure (1 / 2) ({4 * x ^ 2} ∪ Set.Ioi (4 * x ^ 2)) := by rw [hsplit]
        _ ≤ expMeasure (1 / 2) {4 * x ^ 2} + expMeasure (1 / 2) (Set.Ioi (4 * x ^ 2)) :=
            measure_union_le _ _
        _ = expMeasure (1 / 2) (Set.Ioi (4 * x ^ 2)) := by rw [measure_singleton, zero_add]
    rw [Measure.real, hmeas, ← Measure.real]
  rw [hset, Measure.real, ← Measure.map_apply hf_meas measurableSet_Ici, hmap, ← Measure.real,
    hIci, TauCeti.Probability.measureReal_Ioi_expMeasure (by norm_num : (0 : ℝ) < 1 / 2),
    ite_eq_left_iff.mpr (fun h ↦ absurd (by positivity : (0 : ℝ) ≤ 4 * x ^ 2) h)]
  congr 1
  ring

/-- **Counterexample 1 (unnormalized `limsup` condition)**: there exist a centered stationary
Gaussian process with everywhere-continuous trajectories, local covariance expansion parameters
`v = 1 / 2`, `Q = 1 / 2`, `α = 2` (with Pickands constant `H = π^(-1/2)`), and sequences
`t_n, x_n > 0` satisfying `limsup ρ atTop < 1`, Pickands--Piterbarg right-hand side tending to
`0`, and `t_n * x_n^(2 / α) → ∞`, yet the ratio of the true excursion probability to the
Pickands--Piterbarg expression tends to `0` (and hence not to `1`). -/
theorem counterexample_pickandsPiterbarg_unnormalized_limsup :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℝ → Ω → ℝ) (ρ : ℝ → ℝ) (v Q α H : ℝ) (t x : ℕ → ℝ),
      IsCenteredStationaryGaussianProcess Y P ρ ∧
      (∀ ω, Continuous (Y · ω)) ∧
      0 < v ∧ 0 < Q ∧ 0 < α ∧ α ≤ 2 ∧
      α = 2 ∧ H = (Real.sqrt Real.pi)⁻¹ ∧
      HasLocalCovExpansion ρ v Q α ∧
      Filter.limsup ρ atTop < 1 ∧
      (∀ n, 0 < t n) ∧ (∀ n, 0 < x n) ∧
      Tendsto (fun n ↦
        (Q ^ (1 / α) * H / Real.sqrt (2 * Real.pi)) * t n *
          (x n / v) ^ (2 / α - 1) * Real.exp (-(x n) ^ 2 / (2 * v ^ 2)))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ t n * (x n) ^ (2 / α)) atTop atTop ∧
      Tendsto (fun n ↦
        P.real {ω | x n ≤ sSup ((Y · ω) '' Set.Icc 0 (t n))} /
          ((Q ^ (1 / α) * H / Real.sqrt (2 * Real.pi)) * t n *
            (x n / v) ^ (2 / α - 1) * Real.exp (-(x n) ^ 2 / (2 * v ^ 2))))
        atTop (𝓝 0) ∧
      ¬ Tendsto (fun n ↦
        P.real {ω | x n ≤ sSup ((Y · ω) '' Set.Icc 0 (t n))} /
          ((Q ^ (1 / α) * H / Real.sqrt (2 * Real.pi)) * t n *
            (x n / v) ^ (2 / α - 1) * Real.exp (-(x n) ^ 2 / (2 * v ^ 2))))
        atTop (𝓝 1) := by
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let t : ℕ → ℝ := fun n ↦ 2 * Real.pi * ((n : ℝ) + 1)
  let x : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hconst :
      ((1 / 2 : ℝ) ^ (1 / (2 : ℝ)) * (Real.sqrt Real.pi)⁻¹ / Real.sqrt (2 * Real.pi)) *
        (2 * Real.pi) = 1 := by
    have hsqrt2 : (1 / 2 : ℝ) ^ (1 / (2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
    rw [hsqrt2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    field_simp [h2, hpi]
    nlinarith [hsq2, hsqpi]
  have hrhs_eq (n : ℕ) :
      ((1 / 2 : ℝ) ^ (1 / (2 : ℝ)) * (Real.sqrt Real.pi)⁻¹ / Real.sqrt (2 * Real.pi)) *
          t n * (x n / (1 / 2 : ℝ)) ^ (2 / (2 : ℝ) - 1) *
          Real.exp (-(x n) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2)) =
        ((n : ℝ) + 1) * Real.exp (-2 * ((n : ℝ) + 1) ^ 2) := by
    have hexp0 : (2 / (2 : ℝ) - 1) = 0 := by norm_num
    have hexp_arg : -(x n) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2) = -2 * ((n : ℝ) + 1) ^ 2 := by
      dsimp only [x]
      ring
    rw [hexp0, Real.rpow_zero, mul_one, hexp_arg]
    dsimp only [t]
    calc ((1 / 2 : ℝ) ^ (1 / (2 : ℝ)) * (Real.sqrt Real.pi)⁻¹ / Real.sqrt (2 * Real.pi)) *
            (2 * Real.pi * ((n : ℝ) + 1)) * Real.exp (-2 * ((n : ℝ) + 1) ^ 2)
        = (((1 / 2 : ℝ) ^ (1 / (2 : ℝ)) * (Real.sqrt Real.pi)⁻¹ / Real.sqrt (2 * Real.pi)) *
            (2 * Real.pi)) * ((n : ℝ) + 1) * Real.exp (-2 * ((n : ℝ) + 1) ^ 2) := by ring
      _ = ((n : ℝ) + 1) * Real.exp (-2 * ((n : ℝ) + 1) ^ 2) := by rw [hconst, one_mul]
  have hratio_tendsto :
      Tendsto (fun n ↦
        P.real {ω | x n ≤ sSup ((cosineProcess · ω) '' Set.Icc 0 (t n))} /
          (((1 / 2 : ℝ) ^ (1 / (2 : ℝ)) * (Real.sqrt Real.pi)⁻¹ / Real.sqrt (2 * Real.pi)) *
            t n * (x n / (1 / 2 : ℝ)) ^ (2 / (2 : ℝ) - 1) *
            Real.exp (-(x n) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2))))
        atTop (𝓝 0) := by
    have hfun : (fun n : ℕ ↦
        P.real {ω | x n ≤ sSup ((cosineProcess · ω) '' Set.Icc 0 (t n))} /
          (((1 / 2 : ℝ) ^ (1 / (2 : ℝ)) * (Real.sqrt Real.pi)⁻¹ / Real.sqrt (2 * Real.pi)) *
            t n * (x n / (1 / 2 : ℝ)) ^ (2 / (2 : ℝ) - 1) *
            Real.exp (-(x n) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2)))) =
        fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
      ext n
      have ht_ge : 2 * Real.pi ≤ t n := by
        dsimp only [t]
        nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
      have hx_nonneg : 0 ≤ x n := by positivity
      rw [hrhs_eq n, measureReal_sSup_cosineProcess_Icc ht_ge hx_nonneg]
      dsimp only [x]
      have hexp_ne : Real.exp (-2 * ((n : ℝ) + 1) ^ 2) ≠ 0 := (Real.exp_pos _).ne'
      have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hexp_ne, hn_ne]
    rw [hfun]
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp h1
  refine ⟨Fin 2 → ℝ, inferInstance, P, inferInstance, cosineProcess,
    (fun s ↦ (1 / 4 : ℝ) * Real.cos s), 1 / 2, 1 / 2, 2, (Real.sqrt Real.pi)⁻¹, t, x,
    isCenteredStationaryGaussianProcess_cosineProcess, continuous_cosineProcess,
    by norm_num, by norm_num, by norm_num, by norm_num, rfl, rfl,
    hasLocalCovExpansion_cosineProcess, limsup_cov_cosineProcess_lt_one,
    (fun n ↦ by dsimp only [t]; positivity), (fun n ↦ by dsimp only [x]; positivity),
    ?_, ?_, hratio_tendsto, ?_⟩
  · simp_rw [hrhs_eq]
    exact tendsto_mul_exp_neg_const_mul_sq_zero (by norm_num : (0 : ℝ) < 2)
  · have htx : (fun n : ℕ ↦ t n * (x n) ^ (2 / (2 : ℝ))) =
        fun n : ℕ ↦ (2 * Real.pi) * ((n : ℝ) + 1) ^ 2 := by
      ext n
      have h1 : (2 / (2 : ℝ)) = 1 := by norm_num
      rw [h1, Real.rpow_one]
      dsimp only [t, x]
      ring
    rw [htx]
    have hsq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact Tendsto.const_mul_atTop (by positivity) hsq
  · intro h1
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hratio_tendsto h1
    norm_num at h01

/-! ## Counterexample 2: Exponential Horizon Without Covariance Decay -/

/-- Stationary mixture of an independent standard Gaussian variable and a process `U`:
`mixedOUProcess U t (ξ, ω) = (√2)⁻¹ * ξ + (√2)⁻¹ * U t ω`. -/
@[expose] noncomputable def mixedOUProcess {Ω : Type*} (U : ℝ → Ω → ℝ)
    (t : ℝ) (p : ℝ × Ω) : ℝ :=
  (Real.sqrt 2)⁻¹ * p.1 + (Real.sqrt 2)⁻¹ * U t p.2

/-- Unapplied definitional equation for `mixedOUProcess`. -/
theorem mixedOUProcess_def {Ω : Type*} (U : ℝ → Ω → ℝ) :
    mixedOUProcess U = fun t p ↦ (Real.sqrt 2)⁻¹ * p.1 + (Real.sqrt 2)⁻¹ * U t p.2 := rfl

/-- Evaluation formula for `mixedOUProcess`. -/
@[simp, grind =]
theorem mixedOUProcess_apply {Ω : Type*} (U : ℝ → Ω → ℝ) (t : ℝ) (p : ℝ × Ω) :
    mixedOUProcess U t p = (Real.sqrt 2)⁻¹ * p.1 + (Real.sqrt 2)⁻¹ * U t p.2 := rfl

/-- If every trajectory of `U` is continuous, then every trajectory of `mixedOUProcess U` is
continuous. -/
theorem continuous_mixedOUProcess {Ω : Type*} {U : ℝ → Ω → ℝ}
    (hU : ∀ ω, Continuous (U · ω)) (p : ℝ × Ω) :
    Continuous (mixedOUProcess U · p) := by
  simp only [mixedOUProcess_apply]
  exact continuous_const.add (continuous_const.mul (hU p.2))

/-- If `U` is a centered stationary Gaussian process with covariance `t ↦ exp (-|t|)` under `P`,
then `mixedOUProcess U` is a centered stationary Gaussian process with covariance
`t ↦ 1 / 2 + (1 / 2) * exp (-|t|)` under `(gaussianReal 0 1).prod P`. -/
theorem isCenteredStationaryGaussianProcess_mixedOUProcess {Ω : Type*} [MeasurableSpace Ω]
    {U : ℝ → Ω → ℝ} {P : Measure Ω}
    (hU : IsCenteredStationaryGaussianProcess U P (fun t ↦ Real.exp (-|t|))) :
    IsCenteredStationaryGaussianProcess (mixedOUProcess U) ((gaussianReal 0 1).prod P)
      (fun t ↦ 1 / 2 + (1 / 2 : ℝ) * Real.exp (-|t|)) := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  set Q : Measure (ℝ × Ω) := (gaussianReal 0 1).prod P
  have hfst : MeasurePreserving (Prod.fst : ℝ × Ω → ℝ) Q (gaussianReal 0 1) :=
    measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : ℝ × Ω → Ω) Q P :=
    measurePreserving_snd
  have hξ_memLp : MemLp (Prod.fst : ℝ × Ω → ℝ) 2 Q :=
    (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).comp_measurePreserving hfst
  have hξ_int : Integrable (Prod.fst : ℝ × Ω → ℝ) Q :=
    hfst.integrable_comp_of_integrable (IsGaussian.integrable_id (μ := gaussianReal 0 1))
  have hξ_mean : ∫ p : ℝ × Ω, p.1 ∂Q = 0 := by
    have h := integral_comp_mp_real hfst (g := id) aemeasurable_id
    simpa [integral_id_gaussianReal] using h
  have hξ_cov : cov[Prod.fst, Prod.fst; Q] = 1 := by
    have h := covariance_comp_mp_real hfst (g₁ := id) (g₂ := id) aemeasurable_id aemeasurable_id
    rw [covariance_self aemeasurable_id, variance_id_gaussianReal] at h
    simpa using h
  refine ⟨⟨fun I ↦ ?_⟩, fun t ↦ ?_, fun s t ↦ ?_, ?_⟩
  · have h1 : HasGaussianLaw (Prod.fst : ℝ × Ω → ℝ) Q := by
      have : IsGaussian (Q.map (Prod.fst : ℝ × Ω → ℝ)) := by
        rw [hfst.map_eq]
        infer_instance
      exact IsGaussian.hasGaussianLaw hfst.aemeasurable
    have h2 : HasGaussianLaw (fun p : ℝ × Ω ↦ I.restrict (U · p.2)) Q :=
      hasGaussianLaw_comp_mp (hU.isGaussianProcess.hasGaussianLaw I) hsnd
    have hindep : IndepFun (Prod.fst : ℝ × Ω → ℝ)
        (fun p : ℝ × Ω ↦ I.restrict (U · p.2)) Q :=
      indepFun_prod₀ aemeasurable_id (hU.isGaussianProcess.hasGaussianLaw I).aemeasurable
    let T : ℝ × (I → ℝ) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun t : I ↦
        (Real.sqrt 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (I → ℝ) +
        (Real.sqrt 2)⁻¹ •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) t).comp
            (ContinuousLinearMap.snd ℝ ℝ (I → ℝ)))
    have hres := (hindep.hasGaussianLaw h1 h2).map_fun T
    have heq : (fun p : ℝ × Ω ↦ T (p.1, I.restrict (U · p.2))) =
        fun p ↦ I.restrict (mixedOUProcess U · p) := by
      ext p t
      simp [T, mixedOUProcess_apply]
    rwa [heq] at hres
  · have hU_int : Integrable (fun p : ℝ × Ω ↦ U t p.2) Q :=
      hsnd.integrable_comp_of_integrable (hU.integrable_eval t)
    simp only [mixedOUProcess_apply]
    rw [integral_add (hξ_int.const_mul _) (hU_int.const_mul _),
      integral_const_mul, integral_const_mul, hξ_mean,
      integral_comp_mp_real hsnd (hU.aemeasurable t), hU.integral_eval t]
    ring
  · have hUs : MemLp (fun p : ℝ × Ω ↦ U s p.2) 2 Q :=
      (hU.memLp_eval s ENNReal.ofNat_ne_top).comp_measurePreserving hsnd
    have hUt : MemLp (fun p : ℝ × Ω ↦ U t p.2) 2 Q :=
      (hU.memLp_eval t ENNReal.ofNat_ne_top).comp_measurePreserving hsnd
    have hfn (u : ℝ) : mixedOUProcess U u =
        (fun p : ℝ × Ω ↦ (Real.sqrt 2)⁻¹ * p.1) +
        (fun p : ℝ × Ω ↦ (Real.sqrt 2)⁻¹ * U u p.2) := rfl
    have hc12 : cov[Prod.fst, fun p : ℝ × Ω ↦ U t p.2; Q] = 0 :=
      (indepFun_prod₀ aemeasurable_id (hU.aemeasurable t)).covariance_eq_zero hξ_memLp hUt
    have hc21 : cov[fun p : ℝ × Ω ↦ U s p.2, Prod.fst; Q] = 0 := by
      rw [covariance_comm]
      exact (indepFun_prod₀ aemeasurable_id (hU.aemeasurable s)).covariance_eq_zero hξ_memLp hUs
    have hc22 : cov[fun p : ℝ × Ω ↦ U s p.2, fun p : ℝ × Ω ↦ U t p.2; Q] =
        Real.exp (-|s - t|) :=
      (covariance_comp_mp_real hsnd (hU.aemeasurable s) (hU.aemeasurable t)).trans
        (hU.covariance_eval s t)
    rw [hfn s, hfn t,
      covariance_add_left (hξ_memLp.const_mul _) (hUs.const_mul _)
        ((hξ_memLp.const_mul _).add (hUt.const_mul _)),
      covariance_add_right (hξ_memLp.const_mul _) (hξ_memLp.const_mul _) (hUt.const_mul _),
      covariance_add_right (hUs.const_mul _) (hξ_memLp.const_mul _) (hUt.const_mul _),
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right,
      hξ_cov, hc12, hc21, hc22]
    have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    calc (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * 1) + (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * 0) +
            ((Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * 0) +
              (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * Real.exp (-|s - t|)))
        = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) +
            ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * Real.exp (-|s - t|) := by ring
      _ = 1 / 2 + (1 / 2 : ℝ) * Real.exp (-|s - t|) := by rw [hsq2]
  · exact (hsnd.quasiMeasurePreserving.ae hU.ae_continuous).mono fun p hp ↦ by
      simp only [mixedOUProcess_apply]
      exact continuous_const.add (continuous_const.mul hp)

/-- Local linear covariance expansion for `mixedOUProcess`:
`1 / 2 + (1 / 2) * exp (-|t|) = 1^2 * (1 - (1 / 2) * |t| + o(|t|))` as `t → 0`. -/
theorem hasLocalCovExpansion_mixedOUProcess :
    HasLocalCovExpansion (fun t : ℝ ↦ 1 / 2 + (1 / 2 : ℝ) * Real.exp (-|t|)) 1 (1 / 2) 1 := by
  rw [hasLocalCovExpansion_iff]
  have h := ornsteinUhlenbeck_local_cov.const_mul_left (1 / 2 : ℝ)
  refine h.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  · dsimp only
    rw [Real.rpow_one]
    ring
  · dsimp only
    rw [Real.rpow_one]

/-- The covariance of `mixedOUProcess` satisfies `limsup ρ atTop = 1 / 2`. -/
theorem limsup_cov_mixedOUProcess :
    Filter.limsup (fun t : ℝ ↦ 1 / 2 + (1 / 2 : ℝ) * Real.exp (-|t|)) atTop = 1 / 2 := by
  have htend : Tendsto (fun t : ℝ ↦ 1 / 2 + (1 / 2 : ℝ) * Real.exp (-|t|)) atTop (𝓝 (1 / 2)) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-|t|)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_neg_atTop_nhds_zero.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [abs_of_nonneg ht]
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (hexp.const_mul (1 / 2 : ℝ))
  exact htend.limsup_eq

/-- Tail bound for the supremum of an everywhere-continuous stationary Ornstein--Uhlenbeck
process on `[0, 1 / 10]`: for `u > 0`,
`P {ω | u ≤ sup_{t ∈ [0, 1 / 10]} U t ω} ≤ exp (-u^2 / (2 * exp (1 / 5)))`. -/
theorem measureReal_sSup_ornsteinUhlenbeck_Icc_tenth_le {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFractionalBrownianMotion (1 / 2) W P) (hW_cont : ∀ ω, Continuous (W · ω))
    {u : ℝ} (hu : 0 < u) :
    P.real {ω | u ≤ sSup ((ornsteinUhlenbeckProcess W · ω) '' Set.Icc 0 (1 / 10))} ≤
      Real.exp (-u ^ 2 / (2 * Real.exp (1 / 5))) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hB : IsBrownianReal W P := isBrownianReal_iff_isFractionalBrownianMotion_half.mpr hW
  set R : ℝ≥0 := (Real.exp (1 / 5 : ℝ)).toNNReal
  have hR_coe : (R : ℝ) = Real.exp (1 / 5 : ℝ) :=
    Real.coe_toNNReal _ (Real.exp_pos _).le
  have hR_pos : (0 : ℝ≥0) < R := by
    exact_mod_cast (show (0 : ℝ) < (R : ℝ) by rw [hR_coe]; exact Real.exp_pos _)
  have hsub :
      {ω | u ≤ sSup ((ornsteinUhlenbeckProcess W · ω) '' Set.Icc 0 (1 / 10))} ⊆
        {ω | u ≤ processRunningMax W R ω} := by
    intro ω hω
    change u ≤ sSup ((ornsteinUhlenbeckProcess W · ω) '' Set.Icc 0 (1 / 10)) at hω
    have hU_cont : Continuous (ornsteinUhlenbeckProcess W · ω) := by
      simp only [ornsteinUhlenbeckProcess_apply]
      exact (Real.continuous_exp.comp continuous_neg).mul
        ((hW_cont ω).comp (continuous_real_toNNReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
    have hne : (Set.Icc (0 : ℝ) (1 / 10)).Nonempty := ⟨0, by norm_num⟩
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hU_cont.continuousOn
    have hu_le : u ≤ ornsteinUhlenbeckProcess W t₀ ω := by
      refine le_trans hω (csSup_le (hne.image _) ?_)
      rintro _ ⟨t, ht, rfl⟩
      exact ht₀_max ht
    rw [ornsteinUhlenbeckProcess_apply] at hu_le
    have hexp_le_one : Real.exp (-t₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht₀_mem.1])
    have hexp_pos : 0 < Real.exp (-t₀) := Real.exp_pos _
    have hW_pos : 0 < W (Real.exp (2 * t₀)).toNNReal ω := by
      by_contra h
      push Not at h
      have : Real.exp (-t₀) * W (Real.exp (2 * t₀)).toNNReal ω ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hexp_pos.le h
      linarith
    have hu_le_W : u ≤ W (Real.exp (2 * t₀)).toNNReal ω :=
      le_trans hu_le (by nlinarith)
    have hmem_R : (Real.exp (2 * t₀)).toNNReal ∈ Set.Icc (0 : ℝ≥0) R := by
      refine ⟨zero_le, ?_⟩
      exact_mod_cast (show ((Real.exp (2 * t₀)).toNNReal : ℝ) ≤ (R : ℝ) by
        rw [Real.coe_toNNReal _ (Real.exp_pos _).le, hR_coe]
        exact Real.exp_le_exp.mpr (by linarith [ht₀_mem.2]))
    have hbdd_W : BddAbove ((W · ω) '' Set.Icc (0 : ℝ≥0) R) :=
      (isCompact_Icc.image_of_continuousOn (hW_cont ω).continuousOn).bddAbove
    change u ≤ processRunningMax W R ω
    rw [processRunningMax_def]
    exact le_trans hu_le_W (le_csSup hbdd_W ⟨_, hmem_R, rfl⟩)
  have hlaw := hB.hasLaw_processRunningMax_foldedNormalMeasure hR_pos
  set s : ℝ := Real.exp (1 / 10 : ℝ)
  have hs_pos : 0 < s := Real.exp_pos _
  have hsqrt_R : Real.sqrt (R : ℝ) = s := by
    rw [hR_coe]
    have hsq : s ^ 2 = Real.exp (1 / 5 : ℝ) := by
      dsimp only [s]
      rw [sq, ← Real.exp_add]
      congr 1
      norm_num
    rw [← hsq, Real.sqrt_sq hs_pos.le]
  have hfolded :
      (TauCeti.Probability.foldedNormalMeasure 0 s).real (Set.Ici u) ≤
        Real.exp (-u ^ 2 / (2 * Real.exp (1 / 5))) := by
    rw [TauCeti.Probability.foldedNormalMeasure_of_scale_pos hs_pos]
    have hscale : (gaussianReal 0 1).map (s * ·) = gaussianReal 0 (s ^ 2).toNNReal := by
      have h := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) s
      simpa [Real.toNNReal, max_eq_left (sq_nonneg s)] using h
    have habs : Measurable (fun x : ℝ ↦ |x|) := continuous_abs.measurable
    have hmul : Measurable (fun x : ℝ ↦ s * x) := measurable_const_mul s
    rw [← hscale, Measure.map_map habs hmul]
    have hpre : ((fun x : ℝ ↦ |x|) ∘ (s * ·)) ⁻¹' Set.Ici u =
        Set.Iic (-(u / s)) ∪ Set.Ici (u / s) := by
      ext z
      simp only [Function.comp_apply, Set.mem_preimage, Set.mem_Ici, Set.mem_union, Set.mem_Iic]
      rw [abs_mul, abs_of_pos hs_pos, ← div_le_iff₀' hs_pos, le_abs, le_neg]
      tauto
    rw [Measure.real, Measure.map_apply (habs.comp hmul) measurableSet_Ici, hpre, ← Measure.real]
    have hunion :
        (gaussianReal 0 1).real (Set.Iic (-(u / s)) ∪ Set.Ici (u / s)) ≤
          2 * gaussianQ (u / s) := by
      calc (gaussianReal 0 1).real (Set.Iic (-(u / s)) ∪ Set.Ici (u / s))
          ≤ (gaussianReal 0 1).real (Set.Iic (-(u / s))) +
              (gaussianReal 0 1).real (Set.Ici (u / s)) := measureReal_union_le _ _
        _ = 2 * gaussianQ (u / s) := by
            rw [gaussianReal_measureReal_Iic_neg, gaussianReal_measureReal_Ici]
            ring
    have hQ := gaussianQ_le_half_mul_exp_neg_sq_div_two (div_nonneg hu.le hs_pos.le)
    have hsq : s ^ 2 = Real.exp (1 / 5 : ℝ) := by
      dsimp only [s]
      rw [sq, ← Real.exp_add]
      congr 1
      norm_num
    have hexp_eq : -(u / s) ^ 2 / 2 = -u ^ 2 / (2 * Real.exp (1 / 5 : ℝ)) := by
      rw [← hsq]
      field_simp [hs_pos.ne']
    calc (gaussianReal 0 1).real (Set.Iic (-(u / s)) ∪ Set.Ici (u / s))
        ≤ 2 * gaussianQ (u / s) := hunion
      _ ≤ 2 * ((1 / 2 : ℝ) * Real.exp (-(u / s) ^ 2 / 2)) := by linarith
      _ = Real.exp (-u ^ 2 / (2 * Real.exp (1 / 5 : ℝ))) := by rw [hexp_eq]; ring
  calc P.real {ω | u ≤ sSup ((ornsteinUhlenbeckProcess W · ω) '' Set.Icc 0 (1 / 10))}
      ≤ P.real {ω | u ≤ processRunningMax W R ω} := measureReal_mono hsub
    _ = (TauCeti.Probability.foldedNormalMeasure 0 s).real (Set.Ici u) := by
        have hpre : {ω | u ≤ processRunningMax W R ω} = processRunningMax W R ⁻¹' Set.Ici u := rfl
        rw [hpre, Measure.real, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
          measurableSet_Ici, hlaw.map_eq, hsqrt_R, ← Measure.real]
    _ ≤ Real.exp (-u ^ 2 / (2 * Real.exp (1 / 5))) := hfolded

/-- Union-bound tail estimate for the supremum of an everywhere-continuous stationary
Ornstein--Uhlenbeck process on `[0, t]` (`t > 0`, `u > 0`):
`P {ω | u ≤ sup_{s ∈ [0, t]} U s ω} ≤ (10 * t + 1) * exp (-u^2 / (2 * exp (1 / 5)))`. -/
theorem measureReal_sSup_ornsteinUhlenbeck_Icc_le {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFractionalBrownianMotion (1 / 2) W P) (hW_cont : ∀ ω, Continuous (W · ω))
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    P.real {ω | u ≤ sSup ((ornsteinUhlenbeckProcess W · ω) '' Set.Icc 0 t)} ≤
      (10 * t + 1) * Real.exp (-u ^ 2 / (2 * Real.exp (1 / 5))) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hU := isCenteredStationaryGaussianProcess_ornsteinUhlenbeckProcess hW
  set N : ℕ := ⌈10 * t⌉₊
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hN_le : (N : ℝ) ≤ 10 * t + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hcov : Set.Icc 0 t ⊆
      ⋃ k ∈ Finset.range N, Set.Icc ((k : ℝ) * (1 / 10)) ((k : ℝ) * (1 / 10) + 1 / 10) := by
    intro s ⟨hs0, hst⟩
    simp only [Set.mem_iUnion, Finset.mem_range]
    by_cases hst_eq : s = t
    · refine ⟨N - 1, Nat.sub_lt hN_pos zero_lt_one, ?_, ?_⟩
      · have hlt : ((N - 1 : ℕ) : ℝ) < 10 * t := by
          by_contra h
          push Not at h
          have hle : N ≤ N - 1 := Nat.ceil_le.mpr h
          omega
        rw [hst_eq]
        linarith
      · have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
          have : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
          exact_mod_cast this
        have h10t : 10 * t ≤ (N : ℝ) := Nat.le_ceil (10 * t)
        rw [hst_eq]
        linarith
    · have hs_lt : s < t := lt_of_le_of_ne hst hst_eq
      set k : ℕ := ⌊10 * s⌋₊
      have hk_lt : k < N := by
        have hk_le : (k : ℝ) ≤ 10 * s := Nat.floor_le (by positivity)
        have h10t : 10 * t ≤ (N : ℝ) := Nat.le_ceil (10 * t)
        have hcast : (k : ℝ) < (N : ℝ) := by linarith
        exact_mod_cast hcast
      refine ⟨k, hk_lt, ?_, ?_⟩
      · have hk_le : (k : ℝ) ≤ 10 * s := Nat.floor_le (by positivity)
        linarith
      · have hk_gt : 10 * s < (k : ℝ) + 1 := Nat.lt_floor_add_one (10 * s)
        linarith
  have hU_cont (ω : Ω) : Continuous (ornsteinUhlenbeckProcess W · ω) := by
    simp only [ornsteinUhlenbeckProcess_apply]
    exact (Real.continuous_exp.comp continuous_neg).mul
      ((hW_cont ω).comp (continuous_real_toNNReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
  have hevent_sub :
      {ω | u ≤ sSup ((ornsteinUhlenbeckProcess W · ω) '' Set.Icc 0 t)} ⊆
        ⋃ k ∈ Finset.range N,
          {ω | u ≤ sSup ((ornsteinUhlenbeckProcess W · ω) ''
            Set.Icc (0 + (k : ℝ) * (1 / 10)) ((1 / 10) + (k : ℝ) * (1 / 10)))} := by
    intro ω hω
    change u ≤ sSup ((ornsteinUhlenbeckProcess W · ω) '' Set.Icc 0 t) at hω
    have hne : (Set.Icc 0 t).Nonempty := ⟨0, left_mem_Icc.mpr ht.le⟩
    obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn hne (hU_cont ω).continuousOn
    have hu_le : u ≤ ornsteinUhlenbeckProcess W s₀ ω := by
      refine le_trans hω (csSup_le (hne.image _) ?_)
      rintro _ ⟨s, hs, rfl⟩
      exact hs₀_max hs
    have hs₀_cov := hcov hs₀_mem
    simp only [Set.mem_iUnion] at hs₀_cov ⊢
    obtain ⟨k, hk, hs₀_k⟩ := hs₀_cov
    refine ⟨k, hk, ?_⟩
    have hIcc_eq : Set.Icc ((k : ℝ) * (1 / 10)) ((k : ℝ) * (1 / 10) + 1 / 10) =
        Set.Icc (0 + (k : ℝ) * (1 / 10)) ((1 / 10) + (k : ℝ) * (1 / 10)) := by
      congr 1 <;> ring
    rw [hIcc_eq] at hs₀_k
    have hbdd : BddAbove ((ornsteinUhlenbeckProcess W · ω) ''
        Set.Icc (0 + (k : ℝ) * (1 / 10)) ((1 / 10) + (k : ℝ) * (1 / 10))) :=
      (isCompact_Icc.image_of_continuousOn (hU_cont ω).continuousOn).bddAbove
    exact le_trans hu_le (le_csSup hbdd ⟨s₀, hs₀_k, rfl⟩)
  calc P.real {ω | u ≤ sSup ((ornsteinUhlenbeckProcess W · ω) '' Set.Icc 0 t)}
      ≤ P.real (⋃ k ∈ Finset.range N,
          {ω | u ≤ sSup ((ornsteinUhlenbeckProcess W · ω) ''
            Set.Icc (0 + (k : ℝ) * (1 / 10)) ((1 / 10) + (k : ℝ) * (1 / 10)))}) :=
        measureReal_mono hevent_sub (measure_ne_top P _)
    _ ≤ ∑ k ∈ Finset.range N,
          P.real {ω | u ≤ sSup ((ornsteinUhlenbeckProcess W · ω) ''
            Set.Icc (0 + (k : ℝ) * (1 / 10)) ((1 / 10) + (k : ℝ) * (1 / 10)))} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _k ∈ Finset.range N,
          P.real {ω | u ≤ sSup ((ornsteinUhlenbeckProcess W · ω) '' Set.Icc 0 (1 / 10))} := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact hU.measureReal_sSup_Icc_shift_eq ((k : ℝ) * (1 / 10)) (by norm_num) u
    _ = (N : ℝ) *
          P.real {ω | u ≤ sSup ((ornsteinUhlenbeckProcess W · ω) '' Set.Icc 0 (1 / 10))} := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * Real.exp (-u ^ 2 / (2 * Real.exp (1 / 5))) :=
        mul_le_mul_of_nonneg_left
          (measureReal_sSup_ornsteinUhlenbeck_Icc_tenth_le hW hW_cont hu) (Nat.cast_nonneg N)
    _ ≤ (10 * t + 1) * Real.exp (-u ^ 2 / (2 * Real.exp (1 / 5))) :=
        mul_le_mul_of_nonneg_right hN_le (Real.exp_pos _).le

/-- **Counterexample 2 (exponential horizon without covariance decay)**: even with unit variance
`v = 1` and strict separation `limsup ρ atTop = 1 / 2 < v^2 = 1`, there exist a centered
stationary Gaussian process with everywhere-continuous trajectories, local covariance expansion
parameters `v = 1`, `Q = 1 / 2`, `α = 1` (with Pickands constant `H = 1`), and sequences
`t_n, x_n > 0` satisfying Pickands--Piterbarg right-hand side tending to `0` and
`t_n * x_n^(2 / α) → ∞`, yet the ratio of the true excursion probability to the
Pickands--Piterbarg expression tends to `0` (and hence not to `1`). -/
theorem counterexample_pickandsPiterbarg_without_berman_decay :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℝ → Ω → ℝ) (ρ : ℝ → ℝ) (v Q α H : ℝ) (t x : ℕ → ℝ),
      IsCenteredStationaryGaussianProcess Y P ρ ∧
      (∀ ω, Continuous (Y · ω)) ∧
      v = 1 ∧ 0 < Q ∧ 0 < α ∧ α ≤ 2 ∧
      α = 1 ∧ H = 1 ∧
      HasLocalCovExpansion ρ v Q α ∧
      Filter.limsup ρ atTop < v ^ 2 ∧
      (∀ n, 0 < t n) ∧ (∀ n, 0 < x n) ∧
      Tendsto (fun n ↦
        (Q ^ (1 / α) * H / Real.sqrt (2 * Real.pi)) * t n *
          (x n / v) ^ (2 / α - 1) * Real.exp (-(x n) ^ 2 / (2 * v ^ 2)))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ t n * (x n) ^ (2 / α)) atTop atTop ∧
      Tendsto (fun n ↦
        P.real {ω | x n ≤ sSup ((Y · ω) '' Set.Icc 0 (t n))} /
          ((Q ^ (1 / α) * H / Real.sqrt (2 * Real.pi)) * t n *
            (x n / v) ^ (2 / α - 1) * Real.exp (-(x n) ^ 2 / (2 * v ^ 2))))
        atTop (𝓝 0) ∧
      ¬ Tendsto (fun n ↦
        P.real {ω | x n ≤ sSup ((Y · ω) '' Set.Icc 0 (t n))} /
          ((Q ^ (1 / α) * H / Real.sqrt (2 * Real.pi)) * t n *
            (x n / v) ^ (2 / α - 1) * Real.exp (-(x n) ^ 2 / (2 * v ^ 2))))
        atTop (𝓝 1) := by
  obtain ⟨P_W, hP_W, W, hW, hW_cont, _, _⟩ :=
    exists_continuous_isFractionalBrownianMotion (H := 1 / 2) (by norm_num) (by norm_num)
  let U : ℝ → (ℝ≥0 → ℝ) → ℝ := ornsteinUhlenbeckProcess W
  have hU_sgp : IsCenteredStationaryGaussianProcess U P_W (fun s ↦ Real.exp (-|s|)) :=
    isCenteredStationaryGaussianProcess_ornsteinUhlenbeckProcess hW
  have hU_cont : ∀ ω, Continuous (U · ω) := fun ω ↦ by
    simp only [U, ornsteinUhlenbeckProcess_apply]
    exact (Real.continuous_exp.comp continuous_neg).mul
      ((hW_cont ω).comp (continuous_real_toNNReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
  let P : Measure (ℝ × (ℝ≥0 → ℝ)) := (gaussianReal 0 1).prod P_W
  let Y : ℝ → (ℝ × (ℝ≥0 → ℝ)) → ℝ := mixedOUProcess U
  let x : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let t : ℕ → ℝ := fun n ↦ Real.exp ((49 / 100 : ℝ) * (x n) ^ 2)
  have hsqrt2_gt : (141 / 100 : ℝ) < Real.sqrt 2 := by
    have h : (141 / 100 : ℝ) ^ 2 < 2 := by norm_num
    rw [Real.lt_sqrt (by norm_num)]
    exact h
  have hc1_pos : 0 < Real.sqrt 2 - 6 / 5 := by linarith
  have hexp1 : (2 / 100 : ℝ) < (Real.sqrt 2 - 6 / 5) ^ 2 / 2 := by nlinarith
  have hexp_fifth_lt : Real.exp (1 / 5 : ℝ) < 5 / 4 := by
    have hpow : Real.exp (1 / 5 : ℝ) ^ 5 < (5 / 4 : ℝ) ^ 5 := by
      rw [← Real.exp_nat_mul]
      have h1 : (5 : ℕ) * (1 / 5 : ℝ) = 1 := by norm_num
      rw [h1]
      linarith [Real.exp_one_lt_d9]
    by_contra h
    push Not at h
    have hge : (5 / 4 : ℝ) ^ 5 ≤ Real.exp (1 / 5 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) h 5
    linarith
  have hexp2 : (2 / 100 : ℝ) < (6 / 5 : ℝ) ^ 2 / (2 * Real.exp (1 / 5 : ℝ)) - 49 / 100 := by
    have hden : 0 < 2 * Real.exp (1 / 5 : ℝ) := by positivity
    have hfrac : (6 / 5 : ℝ) ^ 2 / (2 * (5 / 4 : ℝ)) <
        (6 / 5 : ℝ) ^ 2 / (2 * Real.exp (1 / 5 : ℝ)) := by
      exact div_lt_div_of_pos_left (by norm_num) hden (by linarith)
    linarith [show (2 / 100 : ℝ) + 49 / 100 < (6 / 5 : ℝ) ^ 2 / (2 * (5 / 4 : ℝ)) by norm_num]
  have hrhs_eq (n : ℕ) :
      ((1 / 2 : ℝ) ^ (1 / (1 : ℝ)) * 1 / Real.sqrt (2 * Real.pi)) * t n *
          (x n / 1) ^ (2 / (1 : ℝ) - 1) * Real.exp (-(x n) ^ 2 / (2 * (1 : ℝ) ^ 2)) =
        (2 * Real.sqrt (2 * Real.pi))⁻¹ * x n * Real.exp (-(1 / 100 : ℝ) * (x n) ^ 2) := by
    have h1 : (1 / (1 : ℝ)) = 1 := by norm_num
    have h2 : (2 / (1 : ℝ) - 1) = 1 := by norm_num
    rw [h1, h2, Real.rpow_one, Real.rpow_one, div_one, mul_one]
    dsimp only [t]
    have hprod : Real.exp ((49 / 100 : ℝ) * (x n) ^ 2) *
        Real.exp (-(x n) ^ 2 / (2 * (1 : ℝ) ^ 2)) =
        Real.exp (-(1 / 100 : ℝ) * (x n) ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc ((1 / 2 : ℝ) / Real.sqrt (2 * Real.pi)) *
            Real.exp ((49 / 100 : ℝ) * (x n) ^ 2) * x n *
            Real.exp (-(x n) ^ 2 / (2 * (1 : ℝ) ^ 2))
        = ((1 / 2 : ℝ) / Real.sqrt (2 * Real.pi)) * x n *
            (Real.exp ((49 / 100 : ℝ) * (x n) ^ 2) *
              Real.exp (-(x n) ^ 2 / (2 * (1 : ℝ) ^ 2))) := by ring
      _ = (2 * Real.sqrt (2 * Real.pi))⁻¹ * x n * Real.exp (-(1 / 100 : ℝ) * (x n) ^ 2) := by
          rw [hprod]
          ring
  have hratio_tendsto :
      Tendsto (fun n ↦
        P.real {p | x n ≤ sSup ((Y · p) '' Set.Icc 0 (t n))} /
          (((1 / 2 : ℝ) ^ (1 / (1 : ℝ)) * 1 / Real.sqrt (2 * Real.pi)) * t n *
            (x n / 1) ^ (2 / (1 : ℝ) - 1) * Real.exp (-(x n) ^ 2 / (2 * (1 : ℝ) ^ 2))))
        atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ by rw [hrhs_eq n]; positivity) (fun n ↦ ?_) (?_ :
        Tendsto (fun n : ℕ ↦
          (23 * Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 100 : ℝ) * ((n : ℝ) + 1) ^ 2))
          atTop (𝓝 0))
    · have hxn_pos : 0 < x n := by dsimp only [x]; positivity
      have hxn_ge1 : 1 ≤ x n := by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have htn_ge1 : 1 ≤ t n := Real.one_le_exp (by positivity)
      have htn_pos : 0 < t n := lt_of_lt_of_le zero_lt_one htn_ge1
      have hsplit :
          {p : ℝ × (ℝ≥0 → ℝ) | x n ≤ sSup ((Y · p) '' Set.Icc 0 (t n))} ⊆
            (Prod.fst ⁻¹' Set.Ici ((Real.sqrt 2 - 6 / 5) * x n)) ∪
            (Prod.snd ⁻¹' {ω | (6 / 5 : ℝ) * x n ≤ sSup ((U · ω) '' Set.Icc 0 (t n))}) := by
        intro p hp
        change x n ≤ sSup ((Y · p) '' Set.Icc 0 (t n)) at hp
        have hY_cont : Continuous (Y · p) := continuous_mixedOUProcess hU_cont p
        have hne : (Set.Icc 0 (t n)).Nonempty := ⟨0, left_mem_Icc.mpr htn_pos.le⟩
        obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hY_cont.continuousOn
        have hle_s₀ : x n ≤ Y s₀ p := by
          refine le_trans hp (csSup_le (hne.image _) ?_)
          rintro _ ⟨s, hs, rfl⟩
          exact hs₀_max hs
        simp only [Y, mixedOUProcess_apply] at hle_s₀
        have hsum : Real.sqrt 2 * x n ≤ p.1 + U s₀ p.2 := by
          have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
          have hmul := mul_le_mul_of_nonneg_left hle_s₀ hpos2.le
          have hcancel : Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * p.1 + (Real.sqrt 2)⁻¹ * U s₀ p.2) =
              p.1 + U s₀ p.2 := by
            field_simp [hpos2.ne']
          linarith
        by_cases h1 : (Real.sqrt 2 - 6 / 5) * x n ≤ p.1
        · exact Or.inl h1
        · right
          push Not at h1
          have hU_s₀ : (6 / 5 : ℝ) * x n ≤ U s₀ p.2 := by linarith
          have hbdd : BddAbove ((U · p.2) '' Set.Icc 0 (t n)) :=
            (isCompact_Icc.image_of_continuousOn (hU_cont p.2).continuousOn).bddAbove
          exact le_trans hU_s₀ (le_csSup hbdd ⟨s₀, hs₀_mem, rfl⟩)
      have hterm1 :
          P.real (Prod.fst ⁻¹' Set.Ici ((Real.sqrt 2 - 6 / 5) * x n)) ≤
            (1 / 2 : ℝ) * Real.exp (-(2 / 100 : ℝ) * (x n) ^ 2) := by
        have hfst : P.real (Prod.fst ⁻¹' Set.Ici ((Real.sqrt 2 - 6 / 5) * x n)) =
            (gaussianReal 0 1).real (Set.Ici ((Real.sqrt 2 - 6 / 5) * x n)) := by
          have hprod : Prod.fst ⁻¹' Set.Ici ((Real.sqrt 2 - 6 / 5) * x n) =
              Set.Ici ((Real.sqrt 2 - 6 / 5) * x n) ×ˢ (Set.univ : Set (ℝ≥0 → ℝ)) := by
            ext p; simp
          rw [hprod, Measure.real, Measure.prod_prod, measure_univ, mul_one, ← Measure.real]
        rw [hfst, gaussianReal_measureReal_Ici]
        have hQ := gaussianQ_le_half_mul_exp_neg_sq_div_two
          (mul_nonneg hc1_pos.le hxn_pos.le)
        refine le_trans hQ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        have hrew : -((Real.sqrt 2 - 6 / 5) * x n) ^ 2 / 2 =
            -((Real.sqrt 2 - 6 / 5) ^ 2 / 2) * (x n) ^ 2 := by ring
        rw [hrew]
        nlinarith [sq_pos_of_pos hxn_pos]
      have hterm2 :
          P.real (Prod.snd ⁻¹' {ω | (6 / 5 : ℝ) * x n ≤ sSup ((U · ω) '' Set.Icc 0 (t n))}) ≤
            11 * Real.exp (-(2 / 100 : ℝ) * (x n) ^ 2) := by
        have hsnd :
            P.real (Prod.snd ⁻¹' {ω | (6 / 5 : ℝ) * x n ≤ sSup ((U · ω) '' Set.Icc 0 (t n))}) =
              P_W.real {ω | (6 / 5 : ℝ) * x n ≤ sSup ((U · ω) '' Set.Icc 0 (t n))} := by
          have hprod :
              Prod.snd ⁻¹' {ω | (6 / 5 : ℝ) * x n ≤ sSup ((U · ω) '' Set.Icc 0 (t n))} =
                (Set.univ : Set ℝ) ×ˢ
                  {ω | (6 / 5 : ℝ) * x n ≤ sSup ((U · ω) '' Set.Icc 0 (t n))} := by
            ext p; simp
          rw [hprod, Measure.real, Measure.prod_prod, measure_univ, one_mul, ← Measure.real]
        rw [hsnd]
        have hou := measureReal_sSup_ornsteinUhlenbeck_Icc_le hW hW_cont htn_pos
          (u := (6 / 5 : ℝ) * x n) (by positivity)
        have h11 : 10 * t n + 1 ≤ 11 * t n := by linarith
        have hmul_exp :
            11 * t n * Real.exp (-((6 / 5 : ℝ) * x n) ^ 2 / (2 * Real.exp (1 / 5))) ≤
              11 * Real.exp (-(2 / 100 : ℝ) * (x n) ^ 2) := by
          dsimp only [t]
          rw [mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have hrew : (49 / 100 : ℝ) * (x n) ^ 2 +
              -((6 / 5 : ℝ) * x n) ^ 2 / (2 * Real.exp (1 / 5)) =
              (49 / 100 - (6 / 5 : ℝ) ^ 2 / (2 * Real.exp (1 / 5))) * (x n) ^ 2 := by ring
          rw [hrew]
          nlinarith [sq_pos_of_pos hxn_pos]
        exact le_trans hou
          (le_trans (mul_le_mul_of_nonneg_right h11 (Real.exp_pos _).le) hmul_exp)
      have hlhs_le :
          P.real {p | x n ≤ sSup ((Y · p) '' Set.Icc 0 (t n))} ≤
            (23 / 2 : ℝ) * Real.exp (-(2 / 100 : ℝ) * (x n) ^ 2) := by
        calc P.real {p | x n ≤ sSup ((Y · p) '' Set.Icc 0 (t n))}
            ≤ P.real ((Prod.fst ⁻¹' Set.Ici ((Real.sqrt 2 - 6 / 5) * x n)) ∪
                (Prod.snd ⁻¹' {ω | (6 / 5 : ℝ) * x n ≤ sSup ((U · ω) '' Set.Icc 0 (t n))})) :=
              measureReal_mono hsplit
          _ ≤ P.real (Prod.fst ⁻¹' Set.Ici ((Real.sqrt 2 - 6 / 5) * x n)) +
                P.real (Prod.snd ⁻¹'
                  {ω | (6 / 5 : ℝ) * x n ≤ sSup ((U · ω) '' Set.Icc 0 (t n))}) :=
              measureReal_union_le _ _
          _ ≤ (1 / 2 : ℝ) * Real.exp (-(2 / 100 : ℝ) * (x n) ^ 2) +
                11 * Real.exp (-(2 / 100 : ℝ) * (x n) ^ 2) := add_le_add hterm1 hterm2
          _ = (23 / 2 : ℝ) * Real.exp (-(2 / 100 : ℝ) * (x n) ^ 2) := by ring
      rw [hrhs_eq n]
      have hden_pos :
          0 < (2 * Real.sqrt (2 * Real.pi))⁻¹ * x n * Real.exp (-(1 / 100 : ℝ) * (x n) ^ 2) := by
        positivity
      have hexp_split :
          Real.exp (-(2 / 100 : ℝ) * (x n) ^ 2) =
            Real.exp (-(1 / 100 : ℝ) * (x n) ^ 2) * Real.exp (-(1 / 100 : ℝ) * (x n) ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hdiv_le :
          ((23 / 2 : ℝ) * Real.exp (-(2 / 100 : ℝ) * (x n) ^ 2)) /
            ((2 * Real.sqrt (2 * Real.pi))⁻¹ * x n * Real.exp (-(1 / 100 : ℝ) * (x n) ^ 2)) ≤
          (23 * Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 100 : ℝ) * ((n : ℝ) + 1) ^ 2) := by
        rw [hexp_split]
        have hexp_ne : Real.exp (-(1 / 100 : ℝ) * (x n) ^ 2) ≠ 0 := (Real.exp_pos _).ne'
        have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hsimp :
            ((23 / 2 : ℝ) *
              (Real.exp (-(1 / 100 : ℝ) * (x n) ^ 2) * Real.exp (-(1 / 100 : ℝ) * (x n) ^ 2))) /
              ((2 * Real.sqrt (2 * Real.pi))⁻¹ * x n * Real.exp (-(1 / 100 : ℝ) * (x n) ^ 2)) =
            (23 * Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 100 : ℝ) * (x n) ^ 2) * (x n)⁻¹ := by
          field_simp [hexp_ne, hsqrt_ne, hxn_pos.ne']
        rw [hsimp]
        have hinv_le : (x n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hxn_ge1
        have hfac_nonneg :
            0 ≤ (23 * Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 100 : ℝ) * (x n) ^ 2) := by
          positivity
        calc (23 * Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 100 : ℝ) * (x n) ^ 2) * (x n)⁻¹
            ≤ (23 * Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 100 : ℝ) * (x n) ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left hinv_le hfac_nonneg
          _ = (23 * Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 100 : ℝ) * ((n : ℝ) + 1) ^ 2) := by
              simp [x]
      exact le_trans (div_le_div_of_nonneg_right hlhs_le hden_pos.le) hdiv_le
    · simpa using (tendsto_exp_neg_const_mul_sq_zero (by norm_num : (0 : ℝ) < 1 / 100)).const_mul
        (23 * Real.sqrt (2 * Real.pi))
  refine ⟨ℝ × (ℝ≥0 → ℝ), inferInstance, P, inferInstance, Y,
    (fun s ↦ 1 / 2 + (1 / 2 : ℝ) * Real.exp (-|s|)), 1, 1 / 2, 1, 1, t, x,
    isCenteredStationaryGaussianProcess_mixedOUProcess hU_sgp,
    continuous_mixedOUProcess hU_cont,
    rfl, by norm_num, by norm_num, by norm_num, rfl, rfl,
    hasLocalCovExpansion_mixedOUProcess,
    by rw [limsup_cov_mixedOUProcess]; norm_num,
    (fun n ↦ Real.exp_pos _), (fun n ↦ by dsimp only [x]; positivity),
    ?_, ?_, hratio_tendsto, ?_⟩
  · simp_rw [hrhs_eq]
    simpa [mul_assoc] using
      (tendsto_mul_exp_neg_const_mul_sq_zero (by norm_num : (0 : ℝ) < 1 / 100)).const_mul
        (2 * Real.sqrt (2 * Real.pi))⁻¹
  · refine tendsto_atTop_mono (fun n ↦ ?_)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds :
        Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop)
    have h2 : (2 / (1 : ℝ)) = 2 := by norm_num
    rw [h2, Real.rpow_two]
    have hxn_ge1 : 1 ≤ x n := by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have htn_ge1 : 1 ≤ t n := Real.one_le_exp (by positivity)
    have hsq_ge : x n ≤ (x n) ^ 2 := by nlinarith
    have : x n ≤ t n * (x n) ^ 2 := by nlinarith
    exact this
  · intro h1
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hratio_tendsto h1
    norm_num at h01

end

end Papers.arxiv_2012_03222
