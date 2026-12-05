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

public import Papers.arxiv_2011_09738.NemitskiiFixedPoint
public import Papers.arxiv_2011_09738.Counterexamples
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries

/-!
# Sobolev Embedding `X^2 ↪ C^1`, Classical-to-`X^2` Bridge, and Remark (i) `C^3` Bootstrap

Formalizes:
1. `classicalPeriodicToH2` + a.e. characterizations and `normX2Sq_classicalPeriodicToH2`.
2. `sobolev_embedding_X2_contDiff1`: explicit `C^1` Fourier representative `fourierSeriesRep Ω u`.
3. `projected_wave_bootstrap_contDiff3`, `weak_fixed_point_bootstrap_remark_i`,
   `antisymm_nemitskiiOp_bootstrap_remark_i`, `weak_wave_eq_of_fixedPointOp`,
   `fixedPointOp_bootstrap_contDiff3`, and `weak_solution_eq_zero_of_linear_growth_bound`:
   Remark (i) `C^3` bootstrap under Condition **A** and high-frequency weak rigidity.

All declarations live strictly inside `namespace Papers.arxiv_2011_09738`.
-/

namespace Papers.arxiv_2011_09738

open Real Filter Topology ENNReal MeasureTheory
open scoped NNReal InnerProductSpace

noncomputable section
public section

/-! ### 0. Periodic Lifting, Basis Orthogonality, and Upstream Operator Identities -/

/-- Derivative of a differentiable `T`-periodic function is `T`-periodic. -/
lemma periodic_deriv {T : ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hper : Function.Periodic f T) : Function.Periodic (deriv f) T := fun t => by
  have hc : HasDerivAt (fun x : ℝ => f (x + T)) (deriv f (t + T) * 1) t :=
    hf.differentiableAt.hasDerivAt.comp t ((hasDerivAt_id t).add_const T)
  rw [show (fun x : ℝ => f (x + T)) = f from funext hper] at hc
  simpa using hc.unique hf.differentiableAt.hasDerivAt

private lemma periodic_lift_continuous {T : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f T) : Continuous hp.lift :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr <| by
    rwa [show hp.lift ∘ QuotientAddGroup.mk = f from funext hp.lift_coe]

private lemma integrable_of_continuous_periodMeasure {Ω : ℝ} (hΩ : 0 < Ω)
    {φ : AddCircle (period Ω) → ℝ} (hφ : Continuous φ) : Integrable φ (periodMeasure Ω) := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩; rw [periodMeasure_eq_haarAddCircle hΩ]
  exact hφ.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma integral_periodMeasure_eq_intervalIntegral {Ω : ℝ} (hΩ : 0 < Ω) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : AddCircle (period Ω) → E) :
    ∫ t : AddCircle (period Ω), g t ∂periodMeasure Ω =
      (1 / period Ω) • ∫ t in (0 : ℝ)..period Ω, g (t : AddCircle (period Ω)) := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  rw [periodMeasure_eq_haarAddCircle hΩ, AddCircle.integral_haarAddCircle, one_div]; congr 1
  simpa using (AddCircle.intervalIntegral_preimage (period Ω) 0 g).symm

private lemma integral_eq_zero_of_zeroMean_ae {Ω : ℝ} (hΩ : 0 < Ω) (v : ZeroMeanPeriodicL2 Ω)
    (n : ℤ) {φ : AddCircle (period Ω) → ℝ}
    (hae : (fun t : AddCircle (period Ω) => (v.1 t) n) =ᵐ[periodMeasure Ω] φ) :
    ∫ t in (0 : ℝ)..period Ω, φ (t : AddCircle (period Ω)) = 0 := by
  have hzm := (mem_zeroMeanSubmodule_iff hΩ v.1).mp v.2 n
  rw [integral_congr_ae hae, integral_periodMeasure_eq_intervalIntegral hΩ, smul_eq_mul,
    mul_eq_zero] at hzm; exact hzm.resolve_left (one_div_ne_zero (period_pos hΩ).ne')

private lemma intervalIntegral_tsum_of_uniform_bound {α : Type*} [Countable α] {a b : ℝ}
    (hab : a ≤ b) {g : α → ℝ → ℝ} {u : α → ℝ} (hg : ∀ i, Continuous (g i)) (hu : Summable u)
    (hb : ∀ i t, |g i t| ≤ u i) : ∫ t in a..b, ∑' i, g i t = ∑' i, ∫ t in a..b, g i t := by
  have hi : ∀ i, Integrable (g i) (volume.restrict (Set.Ioc a b)) :=
    fun i => ((hg i).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hs : Summable fun i => ∫ t, ‖g i t‖ ∂(volume.restrict (Set.Ioc a b)) :=
    (hu.mul_left (b - a)).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      fun i => (integral_mono (hi i).norm (integrable_const (u i)) fun t => by
        simpa [Real.norm_eq_abs] using hb i t).trans_eq (by
          simp [smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab)])
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (integral_tsum_of_summable_integral_norm hi hs).symm

private lemma integrable_continuous_smul_periodicL2 {Ω : ℝ} (hΩ : 0 < Ω)
    (φ : AddCircle (period Ω) → ℝ) (hφ : Continuous φ) (u : ZeroMeanPeriodicL2 Ω) :
    Integrable (fun t => φ t • u.1 t) (periodMeasure Ω) := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  exact (periodicL2_integrable hΩ u.1).bdd_smul C hφ.aestronglyMeasurable
    (Eventually.of_forall fun t => hC t (Set.mem_univ t))

private lemma summable_intervalIntegral_sq_of_bound {T : ℝ} (hT : 0 ≤ T) {f : ℤ → ℝ → ℝ}
    {B : ℤ → ℝ} (hc : ∀ n, Continuous (f n)) (hB : Summable B) (hb : ∀ n t, f n t ^ 2 ≤ B n) :
    Summable fun n : ℤ => ∫ t in (0 : ℝ)..T, f n t ^ 2 :=
  (hB.mul_left T).of_nonneg_of_le (fun _ => intervalIntegral.integral_nonneg hT fun _ _ =>
    sq_nonneg _) fun n => (intervalIntegral.integral_mono_on hT (((hc n).pow 2).intervalIntegrable
    0 T) intervalIntegrable_const fun t _ => hb n t).trans_eq (by simp)

private lemma zeroMeanPeriodicL2_ext_fourier {Ω : ℝ} (hΩ : 0 < Ω) {u v : ZeroMeanPeriodicL2 Ω}
    (hl : ∀ m : ℕ+, fourierAnalysis Ω u (Sum.inl m) = fourierAnalysis Ω v (Sum.inl m))
    (hr : ∀ m : ℕ+, fourierAnalysis Ω u (Sum.inr m) = fourierAnalysis Ω v (Sum.inr m)) : u = v :=
  (fourierEquivX0 hΩ).injective <| lp.ext <| funext fun
    | .inl m => by simpa [fourierEquivX0_apply hΩ] using hl m
    | .inr m => by simpa [fourierEquivX0_apply hΩ] using hr m

private lemma zeroMeanPeriodicL2_ext_fourier_coord {Ω : ℝ} (hΩ : 0 < Ω)
    {u v : ZeroMeanPeriodicL2 Ω}
    (hl : ∀ m : ℕ+, ∀ n : ℤ,
      fourierAnalysis Ω u (Sum.inl m) n = fourierAnalysis Ω v (Sum.inl m) n)
    (hr : ∀ m : ℕ+, ∀ n : ℤ,
      fourierAnalysis Ω u (Sum.inr m) n = fourierAnalysis Ω v (Sum.inr m) n) :
    u = v :=
  zeroMeanPeriodicL2_ext_fourier hΩ (fun m => lp.ext (funext (hl m)))
    (fun m => lp.ext (funext (hr m)))

private lemma lp_coord_sq_le_norm_sq (x : L2Seq) (n : ℤ) : x n ^ 2 ≤ ‖x‖ ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg (x n)) (by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x n) 2

private lemma basis_abs_le {Ω : ℝ} (m : ℕ+) (t : AddCircle (period Ω)) :
    |cosBasis Ω m t| ≤ Real.sqrt 2 ∧ |sinBasis Ω m t| ≤ Real.sqrt 2 := by
  have h1 : ‖fourier (m : ℤ) t‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  rw [cosBasis_apply, sinBasis_apply, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact ⟨mul_le_of_le_one_right (Real.sqrt_nonneg 2) ((Complex.abs_re_le_norm _).trans_eq h1),
    mul_le_of_le_one_right (Real.sqrt_nonneg 2) ((Complex.abs_im_le_norm _).trans_eq h1)⟩

private lemma abs_comb_basis_le {Ω : ℝ} (m : ℕ+) (a b : ℝ) (t : AddCircle (period Ω)) :
    |a * cosBasis Ω m t + b * sinBasis Ω m t| ≤ Real.sqrt 2 * (|a| + |b|) := by
  have h := basis_abs_le m t; have h1 := mul_le_mul_of_nonneg_left h.1 (abs_nonneg a)
  have h2 := mul_le_mul_of_nonneg_left h.2 (abs_nonneg b)
  linarith [(abs_add_le (a * cosBasis Ω m t) (b * sinBasis Ω m t)).trans_eq
    (by rw [abs_mul, abs_mul])]

private lemma hasDerivAt_cosBasis_coe {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) (t : ℝ) :
    HasDerivAt (fun s : ℝ => cosBasis Ω m (s : AddCircle (period Ω)))
      (-(Ω * (m : ℝ)) * sinBasis Ω m (t : AddCircle (period Ω))) t := by
  have hd : DifferentiableAt ℝ (fun s : ℝ => cosBasis Ω m (s : AddCircle (period Ω))) t := by
    rw [show (fun s : ℝ => cosBasis Ω m (s : AddCircle (period Ω))) =
      fun s => Real.sqrt 2 * Real.cos (Ω * (m : ℝ) * s) from funext (cosBasis_coe hΩ m)]; fun_prop
  simpa [deriv_cosBasis_coe hΩ m t] using hd.hasDerivAt

private lemma hasDerivAt_sinBasis_coe {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) (t : ℝ) :
    HasDerivAt (fun s : ℝ => sinBasis Ω m (s : AddCircle (period Ω)))
      ((Ω * (m : ℝ)) * cosBasis Ω m (t : AddCircle (period Ω))) t := by
  have hd : DifferentiableAt ℝ (fun s : ℝ => sinBasis Ω m (s : AddCircle (period Ω))) t := by
    rw [show (fun s : ℝ => sinBasis Ω m (s : AddCircle (period Ω))) =
      fun s => Real.sqrt 2 * Real.sin (Ω * (m : ℝ) * s) from funext (sinBasis_coe hΩ m)]; fun_prop
  simpa [deriv_sinBasis_coe hΩ m t] using hd.hasDerivAt

private lemma basis_inner_basis {Ω : ℝ} (hΩ : 0 < Ω) (m k : ℕ+) :
    (∫ t, cosBasis Ω m t * cosBasis Ω k t ∂periodMeasure Ω = if m = k then 1 else 0) ∧
    (∫ t, sinBasis Ω m t * sinBasis Ω k t ∂periodMeasure Ω = if m = k then 1 else 0) ∧
    (∫ t, cosBasis Ω m t * sinBasis Ω k t ∂periodMeasure Ω = 0) := by
  let e0 : L2Seq := lp.single 2 (0 : ℤ) (1 : ℝ)
  have he0 : ⟪e0, e0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
      norm_one, one_pow]
  have hs : ∀ i j : ℕ+ ⊕ ℕ+, ⟪(fourierEquivX0 hΩ).symm (lp.single 2 i e0),
      (fourierEquivX0 hΩ).symm (lp.single 2 j e0)⟫_ℝ = if i = j then 1 else 0 := fun i j => by
    rw [(fourierEquivX0 hΩ).symm.inner_map_map, lp.inner_single_left, lp.single_apply]
    split_ifs with hij; · rw [hij, Pi.single_eq_same]; exact he0
    · rw [Pi.single_eq_of_ne hij]; exact inner_zero_right _
  have hc : ∀ (u v : ZeroMeanPeriodicL2 Ω) (φ ψ : AddCircle (period Ω) → ℝ),
      (u.1 : AddCircle (period Ω) → L2Seq) =ᵐ[periodMeasure Ω] (fun t => φ t • e0) →
      (v.1 : AddCircle (period Ω) → L2Seq) =ᵐ[periodMeasure Ω] (fun t => ψ t • e0) →
      ∫ t, φ t * ψ t ∂periodMeasure Ω = ⟪u, v⟫_ℝ := fun u v φ ψ hu hv => by
    change _ = ⟪u.1, v.1⟫_ℝ; rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hu, hv] with t h1 h2
    rw [h1, h2, inner_smul_left, inner_smul_right, RCLike.conj_to_real, he0]; ring
  refine ⟨?_, ?_, ?_⟩ <;> [
    rw [hc _ _ _ _ (cosMode_ae hΩ m e0) (cosMode_ae hΩ k e0), cosMode_eq_symm_single hΩ m e0,
      cosMode_eq_symm_single hΩ k e0, hs];
    rw [hc _ _ _ _ (sinMode_ae hΩ m e0) (sinMode_ae hΩ k e0), sinMode_eq_symm_single hΩ m e0,
      sinMode_eq_symm_single hΩ k e0, hs];
    rw [hc _ _ _ _ (cosMode_ae hΩ m e0) (sinMode_ae hΩ k e0), cosMode_eq_symm_single hΩ m e0,
      sinMode_eq_symm_single hΩ k e0, hs]] <;> simp

private lemma integral_basis_interval {Ω : ℝ} (hΩ : 0 < Ω) (m : ℕ+) :
    (∫ t in (0 : ℝ)..period Ω, cosBasis Ω m (t : AddCircle (period Ω)) = 0) ∧
    (∫ t in (0 : ℝ)..period Ω, sinBasis Ω m (t : AddCircle (period Ω)) = 0) :=
  let hz : ∀ (u : ZeroMeanPeriodicL2 Ω) (φ : AddCircle (period Ω) → ℝ),
      (u.1 : AddCircle (period Ω) → L2Seq) =ᵐ[periodMeasure Ω] (fun t => φ t • lp.single 2 (0 : ℤ)
        (1 : ℝ)) → ∫ t in (0 : ℝ)..period Ω, φ (t : AddCircle (period Ω)) = 0 := fun u φ hu =>
    integral_eq_zero_of_zeroMean_ae hΩ u 0 (hu.mono fun _ ht => by
      simpa [lp.single_apply] using congrArg (fun x : L2Seq => x 0) ht)
  ⟨hz _ _ (cosMode_ae hΩ m _), hz _ _ (sinMode_ae hΩ m _)⟩

private lemma periodicL2_coord_integral_eq {Ω : ℝ} (hΩ : 0 < Ω) (v : ZeroMeanPeriodicL2 Ω)
    (n : ℤ) (f : ℝ → ℝ) (hf_per : Function.Periodic f (period Ω))
    (hae : (fun t : AddCircle (period Ω) => (v.1 t) n) =ᵐ[periodMeasure Ω] hf_per.lift)
    (φ : AddCircle (period Ω) → ℝ) (hφ : Continuous φ) :
    (1 / period Ω) * ∫ t in (0 : ℝ)..period Ω, φ (t : AddCircle (period Ω)) * f t =
      (∫ t : AddCircle (period Ω), φ t • v.1 t ∂periodMeasure Ω) n := by
  symm; change (lp.evalCLM ℝ (fun _ : ℤ => ℝ) 2 n)
    (∫ t : AddCircle (period Ω), φ t • v.1 t ∂periodMeasure Ω) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_continuous_smul_periodicL2 hΩ φ hφ v),
    integral_congr_ae (hae.mono fun t ht => by
      change (φ t • v.1 t) n = φ t * hf_per.lift t
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; exact congrArg (φ t * ·) ht),
    integral_periodMeasure_eq_intervalIntegral hΩ, smul_eq_mul]
  simp_rw [Function.Periodic.lift_coe]

private structure PeriodicL2Data (Ω : ℝ) (f : ℤ → ℝ → ℝ) : Prop where
  cont : ∀ n : ℤ, Continuous (f n)
  per : ∀ n : ℤ, Function.Periodic (f n) (period Ω)
  pt : ∀ t : ℝ, Summable fun n : ℤ => (f n t) ^ 2
  int_sum : Summable fun n : ℤ => ∫ t in (0 : ℝ)..period Ω, (f n t) ^ 2
  mean : ∀ n : ℤ, ∫ t in (0 : ℝ)..period Ω, f n t = 0

private def liftPeriodicSeq (Ω : ℝ) {f : ℤ → ℝ → ℝ} (hf : PeriodicL2Data Ω f)
    (t : AddCircle (period Ω)) : L2Seq :=
  ⟨fun n => (hf.per n).lift t, by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t; change Memℓp (fun n : ℤ => f n s) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [Real.norm_eq_abs] using hf.pt s⟩

private lemma lintegral_tsum_sq_lt_top {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] {μ : Measure α} (g : ℤ → α → ℝ) (hc : ∀ n, Continuous (g n))
    (hi : ∀ n, Integrable (fun x => (g n x) ^ 2) μ) (hs : Summable fun n => ∫ x, (g n x) ^ 2 ∂μ) :
    ∫⁻ x : α, ∑' n : ℤ, ENNReal.ofReal ((g n x) ^ 2) ∂μ < ⊤ := by
  rw [lintegral_tsum (f := fun n x => ENNReal.ofReal ((g n x) ^ 2)) fun n =>
    (ENNReal.continuous_ofReal.comp ((hc n).pow 2) :
      Continuous fun x => ENNReal.ofReal ((g n x) ^ 2)).aemeasurable]
  simp_rw [fun n : ℤ => (ofReal_integral_eq_lintegral_ofReal (hi n)
    (Eventually.of_forall fun _ => sq_nonneg _)).symm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => sq_nonneg _) hs]
  exact ENNReal.ofReal_lt_top

private lemma memLp_liftPeriodicSeq {Ω : ℝ} (hΩ : 0 < Ω) {f : ℤ → ℝ → ℝ}
    (hf : PeriodicL2Data Ω f) : MemLp (liftPeriodicSeq Ω hf) 2 (periodMeasure Ω) := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩; have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let g := liftPeriodicSeq Ω hf
  have hm : AEStronglyMeasurable g (periodMeasure Ω) := aestronglyMeasurable_of_tendsto_ae atTop
    (fun N : ℕ => (by
      have hc : ∀ n : ℤ, Continuous (fun t : AddCircle (period Ω) =>
          (lp.single 2 n ((hf.per n).lift t) : L2Seq)) := fun n =>
        (lp.isometry_single (E := fun _ : ℤ => ℝ) (p := 2) n).continuous.comp
          (periodic_lift_continuous (hf.cont n) (hf.per n))
      fun_prop : Continuous fun t : AddCircle (period Ω) => ∑ n ∈ Finset.Icc (-(N : ℤ))
        (N : ℤ), lp.single 2 n ((hf.per n).lift t)).aestronglyMeasurable)
    (Eventually.of_forall fun t => (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (g t)).comp
      (tendsto_atTop_atTop.mpr fun s => ⟨s.sup Int.natAbs, fun N hN n hn => Finset.mem_Icc.mpr ⟨by
        have := (Finset.le_sup hn).trans hN; omega, by
        have := (Finset.le_sup hn).trans hN; omega⟩⟩ :
        Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop))
  rw [memLp_two_iff_integrable_sq_norm hm]; refine ⟨hm.norm.pow 2, ?_⟩
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  change ∫⁻ t : AddCircle (period Ω), ‖‖g t‖ ^ 2‖ₑ ∂periodMeasure Ω < ⊤
  have hgn : (fun t : AddCircle (period Ω) => ‖‖g t‖ ^ 2‖ₑ) =
      fun t => ∑' n : ℤ, ENNReal.ofReal (((hf.per n).lift t) ^ 2) := funext fun t => by
    have hsq := lp.norm_rpow_eq_tsum hp2 (g t)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hsq
    rw [eNorm_eq_ofReal (sq_nonneg _), hsq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
      (by simpa [Real.norm_eq_abs] using (lp.memℓp (g t)).summable hp2)
  rw [hgn]
  exact lintegral_tsum_sq_lt_top (fun n => (hf.per n).lift)
    (fun n => periodic_lift_continuous (hf.cont n) (hf.per n))
    (fun n => integrable_of_continuous_periodMeasure hΩ
      ((periodic_lift_continuous (hf.cont n) (hf.per n)).pow 2))
    ((hf.int_sum.mul_left (1 / period Ω)).congr fun n => by
      rw [integral_periodMeasure_eq_intervalIntegral hΩ, smul_eq_mul]
      simp_rw [Function.Periodic.lift_coe])

private def liftPeriodicL2 {Ω : ℝ} (hΩ : 0 < Ω) {f : ℤ → ℝ → ℝ} (hf : PeriodicL2Data Ω f) :
    ZeroMeanPeriodicL2 Ω :=
  let hm := memLp_liftPeriodicSeq hΩ hf
  ⟨MemLp.toLp _ hm, (mem_zeroMeanSubmodule_iff hΩ _).mpr fun n => by
    rw [integral_congr_ae ((MemLp.coeFn_toLp hm).mono fun t ht => by
        change (MemLp.toLp _ hm t) n = (hf.per n).lift t; rw [ht]; rfl),
      integral_periodMeasure_eq_intervalIntegral hΩ, smul_eq_mul]
    simp_rw [Function.Periodic.lift_coe]; rw [hf.mean n, mul_zero]⟩

private lemma liftPeriodicL2_spec {Ω : ℝ} (hΩ : 0 < Ω) {f : ℤ → ℝ → ℝ} (hf : PeriodicL2Data Ω f) :
    let u := liftPeriodicL2 hΩ hf
    (∀ n : ℤ, (fun t : AddCircle (period Ω) => (u.1 t) n) =ᵐ[periodMeasure Ω] (hf.per n).lift) ∧
    (normX0Sq Ω u = (1 / period Ω) * ∫ t in (0 : ℝ)..period Ω, ∑' n : ℤ, (f n t) ^ 2 ∧
      IntervalIntegrable (fun t : ℝ => ∑' n : ℤ, (f n t) ^ 2) volume 0 (period Ω)) ∧
    ∀ (m : ℕ+) (n : ℤ),
      fourierAnalysis Ω u (Sum.inl m) n = (1 / period Ω) *
        ∫ t in (0 : ℝ)..period Ω, cosBasis Ω m (t : AddCircle (period Ω)) * f n t ∧
      fourierAnalysis Ω u (Sum.inr m) n = (1 / period Ω) *
        ∫ t in (0 : ℝ)..period Ω, sinBasis Ω m (t : AddCircle (period Ω)) * f n t := by
  intro u; have hm := memLp_liftPeriodicSeq hΩ hf
  have hae : ∀ n, (fun t => (u.1 t) n) =ᵐ[periodMeasure Ω] (hf.per n).lift :=
    fun n => (MemLp.coeFn_toLp hm).mono fun _ ht => congrArg (fun x : L2Seq => x n) ht
  refine ⟨hae, ⟨?_, (intervalIntegrable_iff_integrableOn_Ioc_of_le (period_pos hΩ).le).mpr
    ⟨(Measurable.tsum fun n => ((hf.cont n).pow 2).measurable).aestronglyMeasurable, by
      change ∫⁻ t, ‖∑' n : ℤ, (f n t) ^ 2‖ₑ ∂volume.restrict (Set.Ioc 0 (period Ω)) < ⊤
      have hfn : (fun t : ℝ => ‖∑' n : ℤ, (f n t) ^ 2‖ₑ) =
          fun t => ∑' n : ℤ, ENNReal.ofReal ((f n t) ^ 2) := funext fun t => by
        rw [eNorm_eq_ofReal (tsum_nonneg fun _ => sq_nonneg _),
          ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hf.pt t)]
      rw [hfn]
      exact lintegral_tsum_sq_lt_top f hf.cont (fun n => (((hf.cont n).pow 2).continuousOn
        |>.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
        (hf.int_sum.congr fun n => intervalIntegral.integral_of_le (period_pos hΩ).le)⟩⟩,
    fun m n => ⟨by
        rw [fourierAnalysis_inl hΩ]
        exact (periodicL2_coord_integral_eq hΩ u n (f n) (hf.per n) (hae n) _
          (continuous_cosBasis Ω m)).symm,
      by
        rw [fourierAnalysis_inr hΩ]
        exact (periodicL2_coord_integral_eq hΩ u n (f n) (hf.per n) (hae n) _
          (continuous_sinBasis Ω m)).symm⟩⟩
  have hae_norm : (fun t : AddCircle (period Ω) => ‖(u.1 t : L2Seq)‖ ^ 2) =ᵐ[periodMeasure Ω]
      fun t => ∑' n : ℤ, ((hf.per n).lift t) ^ 2 :=
    (MemLp.coeFn_toLp hm).mono fun t ht => by
      change ‖(MemLp.toLp (liftPeriodicSeq Ω hf) hm t : L2Seq)‖ ^ 2 = _
      rw [ht]
      simpa [liftPeriodicSeq, Real.norm_eq_abs, sq_abs] using
        lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          (liftPeriodicSeq Ω hf t)
  rw [normX0Sq_def, integral_congr_ae hae_norm, integral_periodMeasure_eq_intervalIntegral hΩ,
    smul_eq_mul]
  simp_rw [Function.Periodic.lift_coe]

private lemma summable_fourier_l2 {Ω : ℝ} (hΩ : 0 < Ω) (f : ZeroMeanPeriodicL2 Ω) :
    Summable fun m : ℕ+ =>
      ‖fourierAnalysis Ω f (Sum.inl m)‖ ^ 2 + ‖fourierAnalysis Ω f (Sum.inr m)‖ ^ 2 := by
  have hs : Summable fun i : ℕ+ ⊕ ℕ+ => ‖fourierEquivX0 hΩ f i‖ ^ 2 := by
    simpa using (lp.memℓp (fourierEquivX0 hΩ f)).summable
      (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  simp_rw [fourierEquivX0_apply hΩ f] at hs
  exact (hs.comp_injective Sum.inl_injective).add (hs.comp_injective Sum.inr_injective)

private lemma fourier_deriv_mode_sq {Ω : ℝ} (u : ZeroMeanPeriodicH2 Ω) (m : ℕ+) :
    (‖fourierAnalysis Ω u.val (Sum.inl m)‖ ^ 2 + ‖fourierAnalysis Ω u.val (Sum.inr m)‖ ^ 2) +
    (‖fourierAnalysis Ω u.deriv1 (Sum.inl m)‖ ^ 2 + ‖fourierAnalysis Ω u.deriv1 (Sum.inr m)‖ ^ 2) +
    (‖fourierAnalysis Ω u.deriv2 (Sum.inl m)‖ ^ 2 + ‖fourierAnalysis Ω u.deriv2 (Sum.inr m)‖ ^ 2) =
    (1 + ((m : ℝ) * Ω) ^ 2 + ((m : ℝ) * Ω) ^ 4) *
      (‖fourierAnalysis Ω u.val (Sum.inl m)‖ ^ 2 + ‖fourierAnalysis Ω u.val (Sum.inr m)‖ ^ 2) := by
  obtain ⟨h1a, h1b⟩ := u.fourier_deriv1 m; obtain ⟨h2a, h2b⟩ := u.fourier_deriv2 m
  rw [h1a, h1b, h2a, h2b, norm_smul, norm_smul, norm_smul, norm_smul]
  simp_rw [Real.norm_eq_abs, mul_pow, sq_abs]; ring

private lemma linearWaveOp_eq {Ω κ : ℝ} (hΩ : 0 < Ω) (u : ZeroMeanPeriodicH2 Ω) :
    linearWaveOp Ω κ u = u.deriv2 + u.val - κ • liftSpatialOpX0 Ω discreteLaplacianOp u.val := by
  refine zeroMeanPeriodicL2_ext_fourier_coord hΩ (fun m n => ?_) (fun m n => ?_) <;>
  · rw [fourierAnalysis_linearWaveOp hΩ]; simp_rw [← fourierEquivX0_apply hΩ]
    simp only [map_sub, map_add, map_smul, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [fourierEquivX0_apply hΩ, fourierAnalysis_liftSpatialOpX0 hΩ]
    first | rw [(u.fourier_deriv2 m).1] | rw [(u.fourier_deriv2 m).2]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, spatialModeOp_apply,
      discreteLaplacianOp_apply]; push_cast; ring

private lemma liftSpatialOpX0_ae {Ω : ℝ} (hΩ : 0 < Ω) (T : L2Seq →L[ℝ] L2Seq)
    (u : ZeroMeanPeriodicL2 Ω) : ((liftSpatialOpX0 Ω T u).1 : AddCircle (period Ω) → L2Seq)
      =ᵐ[periodMeasure Ω] fun t => T (u.1 t) := by
  have hm : MemLp (fun t : AddCircle (period Ω) => T (u.1 t)) 2 (periodMeasure Ω) :=
    (Lp.memLp u.1).of_le_mul (c := ‖T‖) (T.continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u.1)) (Eventually.of_forall fun t => T.le_opNorm (u.1 t))
  let v : ZeroMeanPeriodicL2 Ω := ⟨MemLp.toLp (fun t => T (u.1 t)) hm, by
    rw [mem_zeroMeanSubmodule_ker_iff, meanL2_apply hΩ, integral_congr_ae (MemLp.coeFn_toLp hm),
      ContinuousLinearMap.integral_comp_comm T (periodicL2_integrable hΩ u.1), ← meanL2_apply hΩ,
      (mem_zeroMeanSubmodule_ker_iff Ω u.1).mp u.2, map_zero]⟩
  have hv : ∀ (φ : AddCircle (period Ω) → ℝ), Continuous φ →
      ∫ t, φ t • v.1 t ∂periodMeasure Ω = T (∫ t, φ t • u.1 t ∂periodMeasure Ω) := fun φ hφ => by
    rw [← ContinuousLinearMap.integral_comp_comm T
      (integrable_continuous_smul_periodicL2 hΩ φ hφ u)]
    exact integral_congr_ae ((MemLp.coeFn_toLp hm).mono fun t ht => by
      change φ t • (MemLp.toLp (fun s => T (u.1 s)) hm) t = T (φ t • u.1 t); rw [ht, map_smul])
  rw [show liftSpatialOpX0 Ω T u = v from zeroMeanPeriodicL2_ext_fourier hΩ
    (fun m => by rw [fourierAnalysis_liftSpatialOpX0 hΩ, fourierAnalysis_inl hΩ,
      fourierAnalysis_inl hΩ]; exact (hv _ (continuous_cosBasis Ω m)).symm)
    (fun m => by rw [fourierAnalysis_liftSpatialOpX0 hΩ, fourierAnalysis_inr hΩ,
      fourierAnalysis_inr hΩ]; exact (hv _ (continuous_sinBasis Ω m)).symm)]
  exact MemLp.coeFn_toLp hm

private lemma constPeriodicL2_ae_eq {Ω : ℝ} (hΩ : 0 < Ω) (c : L2Seq) :
    (constPeriodicL2 Ω c : AddCircle (period Ω) → L2Seq) =ᵐ[periodMeasure Ω] fun _ => c := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  have : IsProbabilityMeasure (periodMeasure Ω) := by
    rw [periodMeasure_eq_haarAddCircle hΩ]; infer_instance
  let c0 : PeriodicL2 Ω := MemLp.toLp (fun _ : AddCircle (period Ω) => c) (memLp_const c)
  let s : ZeroMeanPeriodicL2 Ω := projZeroMean Ω c0
  have hm : meanL2 Ω c0 = c := by
    rw [meanL2_apply hΩ, integral_congr_ae (MemLp.coeFn_toLp (memLp_const c)), integral_const]
    simp [Measure.real, measure_univ]
  have ho : ⟪c0, s.1⟫_ℝ = 0 := by
    rw [L2.inner_def, integral_congr_ae ((MemLp.coeFn_toLp (memLp_const c)).mono fun t h => by
        change ⟪c0 t, s.1 t⟫_ℝ = ⟪c, s.1 t⟫_ℝ; rw [h]),
      integral_inner (periodicL2_integrable hΩ s.1) c, ← meanL2_apply hΩ,
      (mem_zeroMeanSubmodule_ker_iff Ω s.1).mp s.2, inner_zero_right]
  have hs : s = 0 := by
    by_contra hne
    have hsn : ‖(s : PeriodicL2 Ω)‖ ≠ 0 := norm_ne_zero_iff.mpr (Subtype.coe_ne_coe.mpr hne)
    set t : ℝ := ‖c0‖ ^ 2 / ‖(s : PeriodicL2 Ω)‖ ^ 2
    have hq := pow_le_pow_left₀ (norm_nonneg _) ((show projZeroMean Ω (c0 + t • s.1) = (1 + t) • s
      by rw [map_add, map_smul, projZeroMean_of_mem hΩ s.2]; module) ▸
        norm_projZeroMean_le hΩ (c0 + t • s.1)) 2
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real, inner_smul_right, ho,
      mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hq
    change (1 + t) ^ 2 * ‖(s : PeriodicL2 Ω)‖ ^ 2 ≤ _ at hq
    have hv : t * ‖(s : PeriodicL2 Ω)‖ ^ 2 = ‖c0‖ ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hsn)
    nlinarith [sq_nonneg ‖c0‖, sq_pos_of_pos (norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hne))]
  have hd := projZeroMean_apply hΩ c0; change s.1 = c0 - constPeriodicL2 Ω (meanL2 Ω c0) at hd
  rw [hs, Submodule.coe_zero, hm] at hd; rw [← sub_eq_zero.mp hd.symm]
  exact MemLp.coeFn_toLp (memLp_const c)

private lemma periodic_eq_zero_of_orthogonal_basis {Ω : ℝ} (hΩ : 0 < Ω) {D : ℝ → ℝ}
    (hDc : Continuous D) (hDp : Function.Periodic D (period Ω))
    (hDm : ∫ t in (0 : ℝ)..period Ω, D t = 0)
    (hDc_o : ∀ m : ℕ+,
      ∫ t in (0 : ℝ)..period Ω, cosBasis Ω m (t : AddCircle (period Ω)) * D t = 0)
    (hDs_o : ∀ m : ℕ+,
      ∫ t in (0 : ℝ)..period Ω, sinBasis Ω m (t : AddCircle (period Ω)) * D t = 0) :
    ∀ t : ℝ, D t = 0 := by
  let f : ℤ → ℝ → ℝ := fun n t => if n = 0 then D t else 0
  have hf : PeriodicL2Data Ω f :=
    ⟨fun n => by by_cases h : n = 0 <;> simp [f, h, hDc, continuous_const],
     fun n t => by by_cases h : n = 0 <;> simp [f, h, hDp t],
     fun _ => summable_of_ne_finset_zero (s := {0}) fun n h => by
       simp [f, Finset.notMem_singleton.mp h],
     summable_of_ne_finset_zero (s := {0}) fun n h => by simp [f, Finset.notMem_singleton.mp h],
     fun n => by by_cases h : n = 0 <;> simp [f, h, hDm]⟩
  have hw0 : liftPeriodicL2 hΩ hf = 0 := zeroMeanPeriodicL2_ext_fourier_coord hΩ
    (fun m n => by
      rw [((liftPeriodicL2_spec hΩ hf).2.2 m n).1, ← fourierEquivX0_apply hΩ, map_zero]
      by_cases hn : n = 0 <;> simp [f, hn, hDc_o m])
    (fun m n => by
      rw [((liftPeriodicL2_spec hΩ hf).2.2 m n).2, ← fourierEquivX0_apply hΩ, map_zero]
      by_cases hn : n = 0 <;> simp [f, hn, hDs_o m])
  have hval0 : (liftPeriodicL2 hΩ hf).1 = (0 : PeriodicL2 Ω) :=
    (congrArg Subtype.val hw0).trans Submodule.coe_zero
  have hzero : ((liftPeriodicL2 hΩ hf).1 : AddCircle (period Ω) → L2Seq)
      =ᵐ[periodMeasure Ω] 0 := by
    rw [hval0]; exact Lp.coeFn_zero L2Seq 2 (periodMeasure Ω)
  have hae : hDp.lift =ᵐ[periodMeasure Ω] 0 :=
    ((liftPeriodicL2_spec hΩ hf).1 0).symm.trans (hzero.mono fun _ ht => by
      simpa using congrArg (fun x : L2Seq => x 0) ht)
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩; rw [periodMeasure_eq_haarAddCircle hΩ] at hae
  have hz := Measure.eq_of_ae_eq hae (periodic_lift_continuous hDc hDp) continuous_const
  intro t; simpa [Function.Periodic.lift_coe] using congrFun hz (t : AddCircle (period Ω))

/-! ### 1. Classical `C^2` State → `ZeroMeanPeriodicH2` Bridge -/

private lemma ibp_basis_deriv {Ω : ℝ} (hΩ : 0 < Ω) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f (period Ω)) (m : ℕ+) :
    (∫ t in (0 : ℝ)..period Ω, cosBasis Ω m (t : AddCircle (period Ω)) * deriv f t = (Ω *
      (m : ℝ)) * ∫ t in (0 : ℝ)..period Ω, sinBasis Ω m (t : AddCircle (period Ω)) * f t) ∧
    (∫ t in (0 : ℝ)..period Ω, sinBasis Ω m (t : AddCircle (period Ω)) * deriv f t = -(Ω *
      (m : ℝ)) * ∫ t in (0 : ℝ)..period Ω, cosBasis Ω m (t : AddCircle (period Ω)) * f t) := by
  set T : ℝ := period Ω
  have hibp : ∀ (φ ψ : AddCircle T → ℝ) (c : ℝ), Continuous ψ →
      (∀ x : ℝ, HasDerivAt (fun s : ℝ => φ (s : AddCircle T)) (c * ψ (x : AddCircle T)) x) →
      ∫ t in (0 : ℝ)..T, φ (t : AddCircle T) * deriv f t =
        -c * ∫ t in (0 : ℝ)..T, ψ (t : AddCircle T) * f t := fun φ ψ c hψ hd => by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hd x)
      (fun x _ => (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt)
      ((continuous_const.mul (hψ.comp (AddCircle.continuous_mk' T))).intervalIntegrable 0 T)
      ((ContDiff.deriv' (n := 0) hf).continuous.intervalIntegrable 0 T)
    rw [AddCircle.coe_period T, AddCircle.coe_zero, show f T = f 0 by simpa using hper 0,
      sub_self, zero_sub, show (fun x : ℝ => (c * ψ (x : AddCircle T)) * f x) =
        fun x : ℝ => c * (ψ (x : AddCircle T) * f x) from funext fun x => mul_assoc _ _ _,
      intervalIntegral.integral_const_mul] at h; linarith
  refine ⟨?_, hibp _ _ (Ω * (m : ℝ)) (continuous_cosBasis Ω m) (hasDerivAt_sinBasis_coe hΩ m)⟩
  simpa using hibp _ _ (-(Ω * (m : ℝ))) (continuous_sinBasis Ω m) (hasDerivAt_cosBasis_coe hΩ m)

private def projSite0 (n : ℤ) : L2Seq →L[ℝ] L2Seq :=
  LinearMap.mkContinuous
    { toFun := fun x => lp.single (E := fun _ : ℤ => ℝ) 2 (0 : ℤ) (x n)
      map_add' := fun x y => by ext k; simp [lp.single_apply, Pi.single_apply]
      map_smul' := fun c x => by ext k; simp [lp.single_apply, Pi.single_apply] }
    1
    (fun x => by
      change ‖lp.single (E := fun _ : ℤ => ℝ) 2 (0 : ℤ) (x n)‖ ≤ 1 * ‖x‖
      rw [one_mul, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
      exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x n)

private lemma projSite0_apply (n : ℤ) (x : L2Seq) (k : ℤ) :
    projSite0 n x k = if k = 0 then x n else 0 := by
  change (lp.single (E := fun _ : ℤ => ℝ) 2 (0 : ℤ) (x n)) k = _
  simp [lp.single_apply, Pi.single_apply]

private lemma coord_ae_eq_lift_of_fourier {Ω : ℝ} (hΩ : 0 < Ω) (v : ZeroMeanPeriodicL2 Ω)
    (n : ℤ) {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_per : Function.Periodic g (period Ω))
    (hg_mean : ∫ t in (0 : ℝ)..period Ω, g t = 0)
    (hl : ∀ m : ℕ+, fourierAnalysis Ω v (Sum.inl m) n = (1 / period Ω) *
      ∫ t in (0 : ℝ)..period Ω, cosBasis Ω m (t : AddCircle (period Ω)) * g t)
    (hr : ∀ m : ℕ+, fourierAnalysis Ω v (Sum.inr m) n = (1 / period Ω) *
      ∫ t in (0 : ℝ)..period Ω, sinBasis Ω m (t : AddCircle (period Ω)) * g t) :
    (fun t : AddCircle (period Ω) => (v.1 t) n) =ᵐ[periodMeasure Ω] hg_per.lift := by
  let f : ℤ → ℝ → ℝ := fun k t => if k = 0 then g t else 0
  have hf : PeriodicL2Data Ω f :=
    ⟨fun k => by by_cases h : k = 0 <;> simp [f, h, hg_cont, continuous_const],
     fun k t => by by_cases h : k = 0 <;> simp [f, h, hg_per t],
     fun _ => summable_of_ne_finset_zero (s := {0}) fun k h => by
       simp [f, Finset.notMem_singleton.mp h],
     summable_of_ne_finset_zero (s := {0}) fun k h => by simp [f, Finset.notMem_singleton.mp h],
     fun k => by by_cases h : k = 0 <;> simp [f, h, hg_mean]⟩
  have hproj : liftSpatialOpX0 Ω (projSite0 n) v = liftPeriodicL2 hΩ hf :=
    zeroMeanPeriodicL2_ext_fourier_coord hΩ
      (fun m k => by
        rw [fourierAnalysis_liftSpatialOpX0 hΩ, projSite0_apply,
          ((liftPeriodicL2_spec hΩ hf).2.2 m k).1]
        by_cases hk : k = 0 <;> simp [f, hk, hl m])
      (fun m k => by
        rw [fourierAnalysis_liftSpatialOpX0 hΩ, projSite0_apply,
          ((liftPeriodicL2_spec hΩ hf).2.2 m k).2]
        by_cases hk : k = 0 <;> simp [f, hk, hr m])
  have hspec := (liftPeriodicL2_spec hΩ hf).1 0
  rw [← hproj] at hspec
  filter_upwards [liftSpatialOpX0_ae hΩ (projSite0 n) v, hspec] with t h1 h2
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  have h0 := congrArg (fun x : L2Seq => x 0) h1
  rw [projSite0_apply] at h0
  simp only [↓reduceIte] at h0
  rw [← h0, h2]

private lemma integral_deriv_periodic_zero_sr {T : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hpg : Function.Periodic g T) : ∫ t in (0 : ℝ)..T, deriv g t = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hg.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    ((ContDiff.deriv' (n := 0) hg).continuous.intervalIntegrable 0 T)]
  simpa using sub_eq_zero.mpr (by simpa using hpg 0)

/-- Lift a classical `C^2` state `q` satisfying `IsZeroMeanPeriodicH2State` to `X^2`. -/
def classicalPeriodicToH2 {Ω : ℝ} (hΩ : 0 < Ω) (q : ℤ → ℝ → ℝ)
    (_hq_c2 : ∀ n : ℤ, ContDiff ℝ 2 (q n))
    (hq_state : IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q) : ZeroMeanPeriodicH2 Ω :=
  Classical.choose (hq_state.exists_h2 hΩ)

/-- A.e. coordinate equality for `classicalPeriodicToH2.val`. -/
lemma classicalPeriodicToH2_val_ae {Ω : ℝ} (hΩ : 0 < Ω) (q : ℤ → ℝ → ℝ)
    (hq_c2 : ∀ n : ℤ, ContDiff ℝ 2 (q n))
    (hq_state : IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q) (n : ℤ) :
    (fun t : AddCircle (period Ω) => ((classicalPeriodicToH2 hΩ q hq_c2 hq_state).val.1 t) n)
      =ᵐ[periodMeasure Ω] (hq_state.periodic n).lift :=
  Classical.choose_spec (hq_state.exists_h2 hΩ) n (hq_state.periodic n)

/-- A.e. coordinate equality for `classicalPeriodicToH2.deriv1`. -/
lemma classicalPeriodicToH2_deriv1_ae {Ω : ℝ} (hΩ : 0 < Ω) (q : ℤ → ℝ → ℝ)
    (hq_c2 : ∀ n : ℤ, ContDiff ℝ 2 (q n))
    (hq_state : IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q) (n : ℤ) :
    (fun t : AddCircle (period Ω) => ((classicalPeriodicToH2 hΩ q hq_c2 hq_state).deriv1.1 t) n)
      =ᵐ[periodMeasure Ω]
        (periodic_deriv ((hq_c2 n).differentiable (by norm_num)) (hq_state.periodic n)).lift := by
  let u := classicalPeriodicToH2 hΩ q hq_c2 hq_state
  have hval := classicalPeriodicToH2_val_ae hΩ q hq_c2 hq_state n
  have hper0 : Function.Periodic (q n) (period Ω) := hq_state.periodic n
  have hq1 : ContDiff ℝ 1 (q n) := (hq_c2 n).of_le (by norm_num)
  have hper1 : Function.Periodic (deriv (q n)) (period Ω) :=
    periodic_deriv ((hq_c2 n).differentiable (by norm_num)) hper0
  refine coord_ae_eq_lift_of_fourier hΩ u.deriv1 n (ContDiff.deriv' (n := 1) (hq_c2 n)).continuous
    hper1 (integral_deriv_periodic_zero_sr hq1 hper0) (fun m => ?_) (fun m => ?_)
  · have hfd := congrArg (fun x : L2Seq => x n) (u.fourier_deriv1 m).1
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hfd
    rw [hfd, fourierAnalysis_inr hΩ, ← periodicL2_coord_integral_eq hΩ u.val n (q n) hper0 hval _
      (continuous_sinBasis Ω m), (ibp_basis_deriv hΩ hq1 hper0 m).1]
    ring
  · have hfd := congrArg (fun x : L2Seq => x n) (u.fourier_deriv1 m).2
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hfd
    rw [hfd, fourierAnalysis_inl hΩ, ← periodicL2_coord_integral_eq hΩ u.val n (q n) hper0 hval _
      (continuous_cosBasis Ω m), (ibp_basis_deriv hΩ hq1 hper0 m).2]
    ring

/-- A.e. coordinate equality for `classicalPeriodicToH2.deriv2`. -/
lemma classicalPeriodicToH2_deriv2_ae {Ω : ℝ} (hΩ : 0 < Ω) (q : ℤ → ℝ → ℝ)
    (hq_c2 : ∀ n : ℤ, ContDiff ℝ 2 (q n))
    (hq_state : IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q) (n : ℤ) :
    (fun t : AddCircle (period Ω) => ((classicalPeriodicToH2 hΩ q hq_c2 hq_state).deriv2.1 t) n)
      =ᵐ[periodMeasure Ω]
        (periodic_deriv ((ContDiff.deriv' (n := 1) (hq_c2 n)).differentiable (by norm_num))
          (periodic_deriv ((hq_c2 n).differentiable (by norm_num)) (hq_state.periodic n))).lift :=
  by
  let u := classicalPeriodicToH2 hΩ q hq_c2 hq_state
  have hval := classicalPeriodicToH2_val_ae hΩ q hq_c2 hq_state n
  have hper0 : Function.Periodic (q n) (period Ω) := hq_state.periodic n
  have hq1 : ContDiff ℝ 1 (q n) := (hq_c2 n).of_le (by norm_num)
  have hq'1 : ContDiff ℝ 1 (deriv (q n)) := ContDiff.deriv' (n := 1) (hq_c2 n)
  have hper1 : Function.Periodic (deriv (q n)) (period Ω) :=
    periodic_deriv ((hq_c2 n).differentiable (by norm_num)) hper0
  have hper2 : Function.Periodic (deriv (deriv (q n))) (period Ω) :=
    periodic_deriv (hq'1.differentiable (by norm_num)) hper1
  refine coord_ae_eq_lift_of_fourier hΩ u.deriv2 n (ContDiff.deriv' (n := 0) hq'1).continuous
    hper2 (integral_deriv_periodic_zero_sr hq'1 hper1) (fun m => ?_) (fun m => ?_)
  · have hfd := congrArg (fun x : L2Seq => x n) (u.fourier_deriv2 m).1
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hfd
    rw [hfd, fourierAnalysis_inl hΩ, ← periodicL2_coord_integral_eq hΩ u.val n (q n) hper0 hval _
      (continuous_cosBasis Ω m), (ibp_basis_deriv hΩ hq'1 hper1 m).1,
      (ibp_basis_deriv hΩ hq1 hper0 m).2]
    ring
  · have hfd := congrArg (fun x : L2Seq => x n) (u.fourier_deriv2 m).2
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hfd
    rw [hfd, fourierAnalysis_inr hΩ, ← periodicL2_coord_integral_eq hΩ u.val n (q n) hper0 hval _
      (continuous_sinBasis Ω m), (ibp_basis_deriv hΩ hq'1 hper1 m).2,
      (ibp_basis_deriv hΩ hq1 hper0 m).1]
    ring

/-- Equality between the Hilbert `X^2` norm of `classicalPeriodicToH2` and `x2NormSq`. -/
theorem normX2Sq_classicalPeriodicToH2 {Ω : ℝ} (hΩ : 0 < Ω) (q : ℤ → ℝ → ℝ)
    (hq_c2 : ∀ n : ℤ, ContDiff ℝ 2 (q n))
    (hq_state : IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q) :
    normX2Sq Ω (classicalPeriodicToH2 hΩ q hq_c2 hq_state) = x2NormSq (2 * Real.pi / Ω) q := by
  let u := classicalPeriodicToH2 hΩ q hq_c2 hq_state
  have hp0 : ∀ n : ℤ, Function.Periodic (q n) (period Ω) := fun n => hq_state.periodic n
  have hp1 : ∀ n : ℤ, Function.Periodic (deriv (q n)) (period Ω) := fun n =>
    periodic_deriv ((hq_c2 n).differentiable (by norm_num)) (hp0 n)
  have hp2 : ∀ n : ℤ, Function.Periodic (deriv (deriv (q n))) (period Ω) := fun n =>
    periodic_deriv ((ContDiff.deriv' (n := 1) (hq_c2 n)).differentiable (by norm_num)) (hp1 n)
  have hae : (fun t : AddCircle (period Ω) =>
      ‖(u.val.1 t : L2Seq)‖ ^ 2 + ‖(u.deriv1.1 t : L2Seq)‖ ^ 2 + ‖(u.deriv2.1 t : L2Seq)‖ ^ 2)
      =ᵐ[periodMeasure Ω] fun t => ∑' n : ℤ,
        (((hp0 n).lift t) ^ 2 + ((hp1 n).lift t) ^ 2 + ((hp2 n).lift t) ^ 2) := by
    have hp2_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hnorm_tsum : ∀ x : L2Seq,
        ‖x‖ ^ 2 = ∑' n : ℤ, x n ^ 2 ∧ Summable fun n : ℤ => x n ^ 2 := fun x => by
      have h1 := lp.norm_rpow_eq_tsum hp2_pos x
      have h2 := (lp.memℓp x).summable hp2_pos
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h1 h2
      exact ⟨h1, h2⟩
    filter_upwards [ae_all_iff.mpr (classicalPeriodicToH2_val_ae hΩ q hq_c2 hq_state),
      ae_all_iff.mpr (classicalPeriodicToH2_deriv1_ae hΩ q hq_c2 hq_state),
      ae_all_iff.mpr (classicalPeriodicToH2_deriv2_ae hΩ q hq_c2 hq_state)] with t ht0 ht1 ht2
    obtain ⟨hn0, hs0⟩ := hnorm_tsum (u.val.1 t)
    obtain ⟨hn1, hs1⟩ := hnorm_tsum (u.deriv1.1 t)
    obtain ⟨hn2, hs2⟩ := hnorm_tsum (u.deriv2.1 t)
    rw [hn0, hn1, hn2, ← hs0.tsum_add hs1, ← (hs0.add hs1).tsum_add hs2]
    exact tsum_congr fun n => by rw [ht0 n, ht1 n, ht2 n]; rfl
  have hnx : normX2Sq Ω u = normX0Sq Ω u.val + normX0Sq Ω u.deriv1 + normX0Sq Ω u.deriv2 := by
    rw [normX2Sq_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪u.val, u.val⟫_ℝ + ⟪u.deriv1, u.deriv1⟫_ℝ + ⟪u.deriv2, u.deriv2⟫_ℝ = _
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ← normX0Sq_eq_norm_sq, ← normX0Sq_eq_norm_sq, ← normX0Sq_eq_norm_sq]
  have hi0 : Integrable (fun t : AddCircle (period Ω) => ‖(u.val.1 t : L2Seq)‖ ^ 2)
      (periodMeasure Ω) := (Lp.memLp u.val.1).norm.integrable_sq
  have hi1 : Integrable (fun t : AddCircle (period Ω) => ‖(u.deriv1.1 t : L2Seq)‖ ^ 2)
      (periodMeasure Ω) := (Lp.memLp u.deriv1.1).norm.integrable_sq
  have hi2 : Integrable (fun t : AddCircle (period Ω) => ‖(u.deriv2.1 t : L2Seq)‖ ^ 2)
      (periodMeasure Ω) := (Lp.memLp u.deriv2.1).norm.integrable_sq
  rw [hnx, normX0Sq_def, normX0Sq_def, normX0Sq_def, ← integral_add hi0 hi1,
    ← integral_add (f := fun t => ‖(u.val.1 t : L2Seq)‖ ^ 2 + ‖(u.deriv1.1 t : L2Seq)‖ ^ 2)
      (hi0.add hi1) hi2,
    integral_congr_ae hae, integral_periodMeasure_eq_intervalIntegral hΩ,
    smul_eq_mul, x2NormSq_def]
  simp_rw [Function.Periodic.lift_coe]
  rfl

/-! ### 2. 1D Sobolev Embedding `X^2 ↪ C^1` (`sobolev_embedding_X2_contDiff1`) -/

private def fourierTerm (Ω : ℝ) (u : ZeroMeanPeriodicH2 Ω) (n : ℤ) (m : ℕ+) (t : ℝ) : ℝ :=
  fourierAnalysis Ω u.val (Sum.inl m) n * cosBasis Ω m (t : AddCircle (period Ω)) +
  fourierAnalysis Ω u.val (Sum.inr m) n * sinBasis Ω m (t : AddCircle (period Ω))

/-- Explicit pointwise temporal Fourier series representative of `u : ZeroMeanPeriodicH2 Ω`. -/
def fourierSeriesRep (Ω : ℝ) (u : ZeroMeanPeriodicH2 Ω) (n : ℤ) (t : ℝ) : ℝ :=
  ∑' m : ℕ+, (fourierAnalysis Ω u.val (Sum.inl m) n * cosBasis Ω m (t : AddCircle (period Ω)) +
    fourierAnalysis Ω u.val (Sum.inr m) n * sinBasis Ω m (t : AddCircle (period Ω)))

/-- Pointwise evaluation lemma for `fourierSeriesRep`. -/
@[simp] lemma fourierSeriesRep_apply (Ω : ℝ) (u : ZeroMeanPeriodicH2 Ω) (n : ℤ) (t : ℝ) :
    fourierSeriesRep Ω u n t = ∑' m : ℕ+, (fourierAnalysis Ω u.val (Sum.inl m) n *
      cosBasis Ω m (t : AddCircle (period Ω)) +
      fourierAnalysis Ω u.val (Sum.inr m) n * sinBasis Ω m (t : AddCircle (period Ω))) := by
  rw [fourierSeriesRep]

private lemma summable_h2_weight {Ω : ℝ} (hΩ : 0 < Ω) (u : ZeroMeanPeriodicH2 Ω) :
    Summable fun m : ℕ+ => (1 + ((m : ℝ) * Ω) ^ 2 + ((m : ℝ) * Ω) ^ 4) *
      (‖fourierAnalysis Ω u.val (Sum.inl m)‖ ^ 2 + ‖fourierAnalysis Ω u.val (Sum.inr m)‖ ^ 2) :=
  (((summable_fourier_l2 hΩ u.val).add (summable_fourier_l2 hΩ u.deriv1)).add
    (summable_fourier_l2 hΩ u.deriv2)).congr fun m => fourier_deriv_mode_sq u m

private lemma summable_pnat_inv_sq : Summable fun m : ℕ+ => 1 / (m : ℝ) ^ 2 :=
  (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective PNat.coe_injective

private lemma hasDerivAt_fourierTerm {Ω : ℝ} (hΩ : 0 < Ω) (u : ZeroMeanPeriodicH2 Ω) (n : ℤ)
    (m : ℕ+) (t : ℝ) : HasDerivAt (fourierTerm Ω u n m) ((Ω * (m : ℝ)) *
      (fourierAnalysis Ω u.val (Sum.inr m) n * cosBasis Ω m (t : AddCircle (period Ω)) -
       fourierAnalysis Ω u.val (Sum.inl m) n * sinBasis Ω m (t : AddCircle (period Ω)))) t :=
  (((hasDerivAt_cosBasis_coe hΩ m t).const_mul _).add
    ((hasDerivAt_sinBasis_coe hΩ m t).const_mul _)).congr_deriv (by ring)

private lemma fourierSeriesRep_term_bound {Ω : ℝ} (hΩ : 0 < Ω) (u : ZeroMeanPeriodicH2 Ω)
    (n : ℤ) : let bound : ℕ+ → ℝ := fun m => Real.sqrt 2 * (1 + 1 / Ω) *
      (1 / (Ω * (m : ℝ)) ^ 2 + (Ω * (m : ℝ)) ^ 4 *
        (‖fourierAnalysis Ω u.val (Sum.inl m)‖ ^ 2 + ‖fourierAnalysis Ω u.val (Sum.inr m)‖ ^ 2))
    Summable bound ∧ (∀ m : ℕ+, ContDiff ℝ (1 : ℕ∞) (fourierTerm Ω u n m)) ∧
    ∀ (k : ℕ) (m : ℕ+) (t : ℝ), (k : ℕ∞) ≤ 1 →
      ‖iteratedFDeriv ℝ k (fourierTerm Ω u n m) t‖ ≤ bound m := by
  intro bound
  have hsw : Summable fun m : ℕ+ => (Ω * (m : ℝ)) ^ 4 *
      (‖fourierAnalysis Ω u.val (Sum.inl m)‖ ^ 2 + ‖fourierAnalysis Ω u.val (Sum.inr m)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => by
      rw [mul_comm Ω (m : ℝ)]; exact mul_le_mul_of_nonneg_right
        (by linarith [sq_nonneg ((m : ℝ) * Ω)]) (by positivity)) (summable_h2_weight hΩ u)
  refine ⟨(((summable_pnat_inv_sq.mul_left (1 / Ω ^ 2)).congr fun m => by ring).add hsw).mul_left
    _, fun m => by
    rw [show fourierTerm Ω u n m = fun s => fourierAnalysis Ω u.val (Sum.inl m) n * (Real.sqrt 2 *
        Real.cos (Ω * (m : ℝ) * s)) + fourierAnalysis Ω u.val (Sum.inr m) n * (Real.sqrt 2 *
        Real.sin (Ω * (m : ℝ) * s)) from funext fun s => by
      simp only [fourierTerm, cosBasis_coe hΩ, sinBasis_coe hΩ]]; fun_prop, fun k m t hk => ?_⟩
  set fa := fourierAnalysis Ω u.val (Sum.inl m); set fb := fourierAnalysis Ω u.val (Sum.inr m)
  set x : ℝ := Ω * (m : ℝ); have hx : 0 < x := by positivity
  have ham : ∀ y : ℝ, 2 * (x * |y|) ≤ 1 / x ^ 2 + x ^ 4 * y ^ 2 := fun y => by
    have hsq : (1 / x - x ^ 2 * |y|) ^ 2 = 1 / x ^ 2 - 2 * (x * |y|) + x ^ 4 * y ^ 2 := by
      rw [← sq_abs y]; field_simp [hx.ne']; ring
    linarith [sq_nonneg (1 / x - x ^ 2 * |y|)]
  have hamgm : x * (|fa n| + |fb n|) ≤ 1 / x ^ 2 + x ^ 4 * (‖fa‖ ^ 2 + ‖fb‖ ^ 2) := by
    have hp4 := mul_le_mul_of_nonneg_left (add_le_add (lp_coord_sq_le_norm_sq fa n)
      (lp_coord_sq_le_norm_sq fb n)) (pow_nonneg hx.le 4)
    linarith [ham (fa n), ham (fb n), show 0 ≤ x ^ 4 * (‖fa‖ ^ 2 + ‖fb‖ ^ 2) by positivity]
  have hwrap : ∀ c : ℝ, 0 ≤ c → c ≤ 1 + 1 / Ω →
      Real.sqrt 2 * (c * (x * (|fa n| + |fb n|))) ≤ bound m := fun c _ hc =>
    (mul_le_mul_of_nonneg_left (mul_le_mul hc hamgm (by positivity) (by positivity))
      (Real.sqrt_nonneg 2)).trans_eq (by dsimp [bound, x]; ring)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by exact_mod_cast hk : k ≤ 1) with rfl | rfl
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have hle1 : |fa n| + |fb n| ≤ (1 / Ω) * (x * (|fa n| + |fb n|)) := by
      rw [show 1 / Ω * (x * (|fa n| + |fb n|)) = (m : ℝ) * (|fa n| + |fb n|) by
        dsimp [x]; field_simp [hΩ.ne']]; exact le_mul_of_one_le_left (by positivity)
          (by exact_mod_cast m.2)
    exact (abs_comb_basis_le m (fa n) (fb n) _).trans ((mul_le_mul_of_nonneg_left hle1
      (Real.sqrt_nonneg 2)).trans (hwrap (1 / Ω) (by positivity) (by linarith)))
  · rw [norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs,
      (hasDerivAt_fourierTerm hΩ u n m t).deriv, abs_mul, abs_of_nonneg hx.le]
    have htri : |fb n * cosBasis Ω m (t : AddCircle (period Ω)) - fa n * sinBasis Ω m
        (t : AddCircle (period Ω))| ≤ Real.sqrt 2 * (|fa n| + |fb n|) := by
      simpa [sub_eq_add_neg, neg_mul, abs_neg, add_comm] using
        abs_comb_basis_le m (fb n) (-fa n) (t : AddCircle (period Ω))
    exact ((mul_le_mul_of_nonneg_left htri hx.le).trans_eq (by ring)).trans
      (hwrap 1 zero_le_one (le_add_of_nonneg_right (by positivity)))

private lemma fourierSeriesRep_c1_props {Ω : ℝ} (hΩ : 0 < Ω) (u : ZeroMeanPeriodicH2 Ω) (n : ℤ) :
    ContDiff ℝ 1 (fourierSeriesRep Ω u n) ∧
    (deriv (fourierSeriesRep Ω u n) = fun t : ℝ => ∑' m : ℕ+, (Ω * (m : ℝ)) *
      (fourierAnalysis Ω u.val (Sum.inr m) n * cosBasis Ω m (t : AddCircle (period Ω)) -
       fourierAnalysis Ω u.val (Sum.inl m) n * sinBasis Ω m (t : AddCircle (period Ω)))) ∧
    Function.Periodic (fourierSeriesRep Ω u n) (2 * Real.pi / Ω) ∧
    ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), fourierSeriesRep Ω u n t = 0 := by
  obtain ⟨hsum, hcd, hbnd⟩ := fourierSeriesRep_term_bound hΩ u n
  have hrep : fourierSeriesRep Ω u n = fun t => ∑' m : ℕ+, fourierTerm Ω u n m t :=
    funext (fourierSeriesRep_apply Ω u n)
  refine ⟨hrep ▸ contDiff_tsum hcd (fun _ _ => hsum) hbnd, ?_, fun t => ?_, ?_⟩
  · rw [hrep, deriv_tsum hsum (fun m => (hcd m).differentiable (by norm_num)) (fun m t => by
        simpa [norm_deriv_eq_norm_fderiv, ← norm_iteratedFDeriv_one] using hbnd 1 m t le_rfl)
      (Summable.of_norm_bounded hsum fun m => by
        simpa [norm_iteratedFDeriv_zero] using hbnd 0 m 0 (by norm_num))]
    exact funext fun t => tsum_congr fun m => (hasDerivAt_fourierTerm hΩ u n m t).deriv
  · simp [fourierSeriesRep_apply, show ((t + 2 * Real.pi / Ω : ℝ) : AddCircle (period Ω)) =
      (t : AddCircle (period Ω)) from by
        rw [show (t + 2 * Real.pi / Ω : ℝ) = t + period Ω from rfl, AddCircle.coe_add_period]]
  · change ∫ t in (0 : ℝ)..period Ω, fourierSeriesRep Ω u n t = 0
    have hi : ∀ (a : ℝ) (φ : AddCircle (period Ω) → ℝ), Continuous φ → IntervalIntegrable
        (fun t : ℝ => a * φ (t : AddCircle (period Ω))) volume 0 (period Ω) := fun _ _ hφ =>
      (continuous_const.mul (hφ.comp (AddCircle.continuous_mk' _))).intervalIntegrable 0 _
    rw [hrep, intervalIntegral_tsum_of_uniform_bound (period_pos hΩ).le (fun m =>
      (hcd m).continuous) hsum (fun m t => by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hbnd 0 m t (by norm_num)),
      tsum_congr fun m => by
        change ∫ t in (0 : ℝ)..period Ω, (_ + _) = 0
        rw [intervalIntegral.integral_add (hi _ _ (continuous_cosBasis Ω m))
          (hi _ _ (continuous_sinBasis Ω m)), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, (integral_basis_interval hΩ m).1,
          (integral_basis_interval hΩ m).2]; ring]; exact tsum_zero

private lemma pnat_tsum_sq_le {g w B : ℕ+ → ℝ} {c C : ℝ} (hB : Summable B)
    (hg : ∀ m : ℕ+, |g m| ≤ c * |w m|) (hle : ∀ m : ℕ+, (m : ℝ) ^ 2 * (w m) ^ 2 ≤ C * B m) :
    (∑' m : ℕ+, g m) ^ 2 ≤ c ^ 2 * (∑' m : ℕ+, 1 / (m : ℝ) ^ 2) * C * ∑' m : ℕ+, B m := by
  have hw := Summable.of_nonneg_of_le (fun _ => by positivity) hle (hB.mul_left C)
  have ht : ∀ (r : ℝ) (m : ℕ+),
      2 * r * |w m| ≤ r ^ 2 * (1 / (m : ℝ) ^ 2) + (m : ℝ) ^ 2 * (w m) ^ 2 := fun r m => by
    have hm : (m : ℝ) ≠ 0 := by positivity
    have h2 : (r / (m : ℝ) - (m : ℝ) * |w m|) ^ 2 =
        r ^ 2 * (1 / (m : ℝ) ^ 2) - 2 * r * |w m| + (m : ℝ) ^ 2 * (w m) ^ 2 := by
      rw [sub_sq, div_pow, mul_pow, sq_abs]; field_simp [hm]
    linarith [sq_nonneg (r / (m : ℝ) - (m : ℝ) * |w m|)]
  have ha : Summable fun m : ℕ+ => |w m| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun m => by simpa using mul_le_mul_of_nonneg_left (ht 1 m) (by norm_num : (0 : ℝ) ≤ 1 / 2))
    ((summable_pnat_inv_sq.add hw).mul_left (1 / 2 : ℝ))
  set S₂ : ℝ := ∑' m : ℕ+, 1 / (m : ℝ) ^ 2; set A : ℝ := ∑' m : ℕ+, |w m|
  have hS₂ : 0 < S₂ := lt_of_lt_of_le (by norm_num)
    (summable_pnat_inv_sq.le_tsum (1 : ℕ+) fun _ _ => by positivity)
  have hts := (ha.mul_left (2 * (A / S₂))).tsum_le_tsum (ht (A / S₂))
    ((summable_pnat_inv_sq.mul_left ((A / S₂) ^ 2)).add hw)
  rw [tsum_mul_left, Summable.tsum_add (summable_pnat_inv_sq.mul_left _) hw, tsum_mul_left] at hts
  field_simp [hS₂.ne'] at hts
  have hcs : A ^ 2 ≤ S₂ * ∑' m : ℕ+, (m : ℝ) ^ 2 * (w m) ^ 2 := by nlinarith [sq_nonneg A]
  have hBm : ∑' m : ℕ+, (m : ℝ) ^ 2 * (w m) ^ 2 ≤ C * ∑' m : ℕ+, B m := by
    simpa [tsum_mul_left] using hw.tsum_le_tsum hle (hB.mul_left C)
  have hn : Summable fun m : ℕ+ => ‖g m‖ := (ha.mul_left c).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun m => by simpa [Real.norm_eq_abs] using hg m
  have hsum_le : |∑' m : ℕ+, g m| ≤ c * A := by
    rw [← Real.norm_eq_abs, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun m => by
      simpa [Real.norm_eq_abs] using hg m) (ha.mul_left c))
  have hright : (c * A) ^ 2 ≤ c ^ 2 * S₂ * C * ∑' m : ℕ+, B m := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hBm hS₂.le))
      (sq_nonneg _)).trans_eq (by ring)
  exact ((pow_le_pow_left₀ (abs_nonneg _) hsum_le 2).trans_eq' (by rw [sq_abs])).trans hright

private lemma summable_mode_weighted_spatial {Ω : ℝ} (hΩ : 0 < Ω) (u : ZeroMeanPeriodicH2 Ω) :
    let G : ℤ → ℝ := fun n => ∑' m : ℕ+, (1 + ((m : ℝ) * Ω) ^ 2 + ((m : ℝ) * Ω) ^ 4) *
      (fourierAnalysis Ω u.val (Sum.inl m) n ^ 2 + fourierAnalysis Ω u.val (Sum.inr m) n ^ 2)
    Summable G ∧ ∀ n : ℤ, Summable fun m : ℕ+ => (1 + ((m : ℝ) * Ω) ^ 2 + ((m : ℝ) * Ω) ^ 4) *
      (fourierAnalysis Ω u.val (Sum.inl m) n ^ 2 + fourierAnalysis Ω u.val (Sum.inr m) n ^ 2) := by
  intro G; have hw := summable_h2_weight hΩ u; have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsm : ∀ n : ℤ, Summable fun m : ℕ+ => (1 + ((m : ℝ) * Ω) ^ 2 + ((m : ℝ) * Ω) ^ 4) *
      (fourierAnalysis Ω u.val (Sum.inl m) n ^ 2 + fourierAnalysis Ω u.val (Sum.inr m) n ^ 2) :=
    fun n => Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => mul_le_mul_of_nonneg_left
      (add_le_add (lp_coord_sq_le_norm_sq _ n) (lp_coord_sq_le_norm_sq _ n)) (by positivity)) hw
  have hco : ∀ x : L2Seq, Summable fun n : ℤ => x n ^ 2 := fun x => by
    simpa [Real.norm_eq_abs] using (lp.memℓp x).summable hp2
  let F : ℕ+ → ℤ → ℝ≥0∞ := fun m n => ENNReal.ofReal ((1 + ((m : ℝ) * Ω) ^ 2 +
    ((m : ℝ) * Ω) ^ 4) * (fourierAnalysis Ω u.val (Sum.inl m) n ^ 2 +
      fourierAnalysis Ω u.val (Sum.inr m) n ^ 2))
  have hFm : ∀ m : ℕ+, ∑' n : ℤ, F m n = ENNReal.ofReal ((1 + ((m : ℝ) * Ω) ^ 2 +
      ((m : ℝ) * Ω) ^ 4) * (‖fourierAnalysis Ω u.val (Sum.inl m)‖ ^ 2 +
        ‖fourierAnalysis Ω u.val (Sum.inr m)‖ ^ 2)) := fun m => by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (((hco _).add (hco _)).mul_left _), tsum_mul_left]; congr 2
    have ha := lp.norm_rpow_eq_tsum hp2 (fourierAnalysis Ω u.val (Sum.inl m))
    have hb := lp.norm_rpow_eq_tsum hp2 (fourierAnalysis Ω u.val (Sum.inr m))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at ha hb
    rw [ha, hb]; exact (hco _).tsum_add (hco _)
  have hlt : ∑' n : ℤ, ENNReal.ofReal (G n) < ⊤ := by
    dsimp only [G]; simp_rw [fun n => ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (hsm n)]
    change ∑' n : ℤ, ∑' m : ℕ+, F m n < ⊤; rw [tsum_comm]; simp_rw [hFm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hw]; exact ENNReal.ofReal_lt_top
  exact ⟨(ENNReal.summable_toReal hlt.ne).congr fun n =>
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => by positivity), hsm⟩

private lemma fourierSeriesRep_uniform_spatial_bounds {Ω : ℝ} (hΩ : 0 < Ω)
    (u : ZeroMeanPeriodicH2 Ω) : ∃ B : ℤ → ℝ, Summable B ∧ ∀ (n : ℤ) (t : ℝ),
      (fourierSeriesRep Ω u n t) ^ 2 ≤ B n ∧ (deriv (fourierSeriesRep Ω u n) t) ^ 2 ≤ B n := by
  obtain ⟨hG_sum, hG_term⟩ := summable_mode_weighted_spatial hΩ u
  set S₂ : ℝ := ∑' m : ℕ+, 1 / (m : ℝ) ^ 2; set C : ℝ := 4 * S₂ / Ω ^ 2
  refine ⟨fun n => C * ∑' m : ℕ+, (1 + ((m : ℝ) * Ω) ^ 2 + ((m : ℝ) * Ω) ^ 4) *
    (fourierAnalysis Ω u.val (Sum.inl m) n ^ 2 + fourierAnalysis Ω u.val (Sum.inr m) n ^ 2),
    hG_sum.mul_left C, fun n t => ?_⟩
  set fa := fun m : ℕ+ => fourierAnalysis Ω u.val (Sum.inl m) n
  set fb := fun m : ℕ+ => fourierAnalysis Ω u.val (Sum.inr m) n
  set G_t : ℕ+ → ℝ := fun m => (1 + ((m : ℝ) * Ω) ^ 2 + ((m : ℝ) * Ω) ^ 4) * (fa m ^ 2 + fb m ^ 2)
  have hsq : ∀ m : ℕ+, (|fa m| + |fb m|) ^ 2 ≤ 2 * (fa m ^ 2 + fb m ^ 2) := fun m => by
    nlinarith [sq_nonneg (|fa m| - |fb m|), sq_abs (fa m), sq_abs (fb m)]
  have hw0 : ∀ m : ℕ+, (m : ℝ) ^ 2 * (|fa m| + |fb m|) ^ 2 ≤ (2 / Ω ^ 2) * G_t m := fun m => by
    have hm2 : (m : ℝ) ^ 2 ≤ (1 + ((m : ℝ) * Ω) ^ 2 + ((m : ℝ) * Ω) ^ 4) / Ω ^ 2 := by
      rw [le_div_iff₀ (pow_pos hΩ 2)]; nlinarith [show ((m : ℝ) * Ω) ^ 2 = (m : ℝ) ^ 2 * Ω ^ 2
        by ring, pow_nonneg (by positivity : 0 ≤ (m : ℝ) * Ω) 4]
    exact (mul_le_mul_of_nonneg_left (hsq m) (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right hm2 (by positivity)).trans_eq (by dsimp [G_t]; ring))
  have hw1 : ∀ m : ℕ+, (m : ℝ) ^ 2 * ((m : ℝ) * (|fa m| + |fb m|)) ^ 2 ≤
      (2 / Ω ^ 4) * G_t m := fun m => by
    have hm4 : (m : ℝ) ^ 4 ≤ (1 + ((m : ℝ) * Ω) ^ 2 + ((m : ℝ) * Ω) ^ 4) / Ω ^ 4 := by
      rw [le_div_iff₀ (pow_pos hΩ 4)]; nlinarith [show ((m : ℝ) * Ω) ^ 4 = (m : ℝ) ^ 4 * Ω ^ 4
        by ring, sq_nonneg ((m : ℝ) * Ω)]
    exact ((mul_le_mul_of_nonneg_left (hsq m) (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 4)).trans_eq'
      (by ring)).trans ((mul_le_mul_of_nonneg_right hm4 (by positivity)).trans_eq
        (by dsimp [G_t]; ring))
  refine ⟨?_, ?_⟩
  · refine (pnat_tsum_sq_le (c := Real.sqrt 2) (C := 2 / Ω ^ 2) (hG_term n) (fun m =>
      (abs_comb_basis_le m (fa m) (fb m) _).trans_eq
        (by congr 1; exact (abs_of_nonneg (by positivity)).symm)) hw0).trans_eq ?_
    rw [Real.sq_sqrt (by norm_num)]; dsimp [C, S₂, G_t]; ring
  · rw [(fourierSeriesRep_c1_props hΩ u n).2.1]
    refine (pnat_tsum_sq_le (g := fun m => (Ω * (m : ℝ)) * (fb m * cosBasis Ω m
        (t : AddCircle (period Ω)) - fa m * sinBasis Ω m (t : AddCircle (period Ω))))
      (c := Real.sqrt 2 * Ω) (C := 2 / Ω ^ 4) (hG_term n) (fun m => ?_) hw1).trans_eq ?_
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Ω * (m : ℝ)),
        abs_of_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ m) (by positivity))]
      have htri : |fb m * cosBasis Ω m (t : AddCircle (period Ω)) - fa m * sinBasis Ω m
          (t : AddCircle (period Ω))| ≤ Real.sqrt 2 * (|fa m| + |fb m|) := by
        simpa [sub_eq_add_neg, neg_mul, abs_neg, add_comm] using
          abs_comb_basis_le m (fb m) (-fa m) (t : AddCircle (period Ω))
      nlinarith [mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ Ω * (m : ℝ))]
    · rw [mul_pow, Real.sq_sqrt (by norm_num)]; dsimp [C, S₂, G_t]; field_simp [hΩ.ne']; ring

private lemma integral_fourierSeriesRep_basis {Ω : ℝ} (hΩ : 0 < Ω) (u : ZeroMeanPeriodicH2 Ω)
    (n : ℤ) (k : ℕ+) :
    (1 / period Ω) * ∫ t in (0 : ℝ)..period Ω,
      cosBasis Ω k (t : AddCircle (period Ω)) * fourierSeriesRep Ω u n t =
        fourierAnalysis Ω u.val (Sum.inl k) n ∧
    (1 / period Ω) * ∫ t in (0 : ℝ)..period Ω,
      sinBasis Ω k (t : AddCircle (period Ω)) * fourierSeriesRep Ω u n t =
        fourierAnalysis Ω u.val (Sum.inr k) n := by
  obtain ⟨hsum, hcd, hbnd⟩ := fourierSeriesRep_term_bound hΩ u n
  have hgen : ∀ (φ : AddCircle (period Ω) → ℝ), Continuous φ → (∀ t, |φ t| ≤ Real.sqrt 2) →
      (1 / period Ω) * ∫ t in (0 : ℝ)..period Ω, φ (t : AddCircle (period Ω)) *
        fourierSeriesRep Ω u n t = ∑' m : ℕ+, (fourierAnalysis Ω u.val (Sum.inl m) n *
          (∫ t : AddCircle (period Ω), φ t * cosBasis Ω m t ∂periodMeasure Ω) +
        fourierAnalysis Ω u.val (Sum.inr m) n * (∫ t : AddCircle (period Ω),
          φ t * sinBasis Ω m t ∂periodMeasure Ω)) := fun φ hφ hb => by
    have hts : ∫ t in (0 : ℝ)..period Ω,
        ∑' m : ℕ+, φ (t : AddCircle (period Ω)) * fourierTerm Ω u n m t =
        ∑' m : ℕ+, ∫ t in (0 : ℝ)..period Ω,
          φ (t : AddCircle (period Ω)) * fourierTerm Ω u n m t :=
      intervalIntegral_tsum_of_uniform_bound (period_pos hΩ).le
        (fun m => (hφ.comp (AddCircle.continuous_mk' _)).mul (hcd m).continuous)
        (hsum.mul_left (Real.sqrt 2)) fun m t => by
          rw [abs_mul]; exact mul_le_mul (hb _) (by
            simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hbnd 0 m t (by norm_num))
            (abs_nonneg _) (Real.sqrt_nonneg 2)
    rw [show (fun t : ℝ => φ (t : AddCircle (period Ω)) * fourierSeriesRep Ω u n t) =
        fun t : ℝ => ∑' m : ℕ+, φ (t : AddCircle (period Ω)) * fourierTerm Ω u n m t from
      funext fun t => by simp only [fourierSeriesRep_apply, tsum_mul_left]; rfl,
      hts, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have hi : ∀ c (ψ : AddCircle (period Ω) → ℝ), Continuous ψ →
        Integrable (fun t => c * (φ t * ψ t)) (periodMeasure Ω) := fun _ _ hψ =>
      integrable_of_continuous_periodMeasure hΩ (continuous_const.mul (hφ.mul hψ))
    have heq := integral_periodMeasure_eq_intervalIntegral hΩ fun t =>
      fourierAnalysis Ω u.val (Sum.inl m) n * (φ t * cosBasis Ω m t) +
      fourierAnalysis Ω u.val (Sum.inr m) n * (φ t * sinBasis Ω m t)
    rw [smul_eq_mul, integral_add (hi _ _ (continuous_cosBasis Ω m))
      (hi _ _ (continuous_sinBasis Ω m)), integral_const_mul, integral_const_mul] at heq
    rw [show (fun t : ℝ => φ (t : AddCircle (period Ω)) * fourierTerm Ω u n m t) = fun t =>
      fourierAnalysis Ω u.val (Sum.inl m) n * (φ _ * cosBasis Ω m _) +
      fourierAnalysis Ω u.val (Sum.inr m) n * (φ _ * sinBasis Ω m _) from funext fun t => by
        dsimp only [fourierTerm]; ring, ← heq]
  have hcm : ∀ m, (fun t => sinBasis Ω k t * cosBasis Ω m t) =
      fun t => cosBasis Ω m t * sinBasis Ω k t := fun m => funext fun t => mul_comm _ _
  refine ⟨?_, ?_⟩
  · rw [hgen _ (continuous_cosBasis Ω k) fun t => (basis_abs_le k t).1,
      tsum_eq_single k fun m hm => by
        rw [(basis_inner_basis hΩ k m).1, (basis_inner_basis hΩ k m).2.2]; simp [Ne.symm hm]]
    simp [(basis_inner_basis hΩ k k).1, (basis_inner_basis hΩ k k).2.2]
  · rw [hgen _ (continuous_sinBasis Ω k) fun t => (basis_abs_le k t).2,
      tsum_eq_single k fun m hm => by
        rw [hcm m, (basis_inner_basis hΩ m k).2.2, (basis_inner_basis hΩ k m).2.1]
        simp [Ne.symm hm]]
    simp [hcm k, (basis_inner_basis hΩ k k).2.2, (basis_inner_basis hΩ k k).2.1]

/-- **1D Sobolev Embedding `X^2 ↪ C^1`**: every `u : ZeroMeanPeriodicH2 Ω` admits the explicit
`C^1` `T`-periodic representative `q = fourierSeriesRep Ω u` with `q, q̇ ∈ C([0, T]; ℓ^2)` and
a.e. agreement of `(q, q̇)` with `(u.val, u.deriv1)`. -/
theorem sobolev_embedding_X2_contDiff1 {Ω : ℝ} (hΩ : 0 < Ω) (u : ZeroMeanPeriodicH2 Ω) :
    let q : ℤ → ℝ → ℝ := fourierSeriesRep Ω u
    (∀ n : ℤ, ContDiff ℝ 1 (q n)) ∧ (∀ n : ℤ, Function.Periodic (q n) (2 * Real.pi / Ω)) ∧
    (∀ n : ℤ, ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), q n t = 0) ∧
    (∀ t : ℝ, Summable (fun n : ℤ => (q n t) ^ 2) ∧ Summable (fun n : ℤ => (deriv (q n) t) ^ 2)) ∧
    (Summable (fun n : ℤ => ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), (q n t) ^ 2) ∧
      Summable (fun n : ℤ => ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), (deriv (q n) t) ^ 2)) ∧
    (∀ n : ℤ, ∀ (hp0 : Function.Periodic (q n) (period Ω))
      (hp1 : Function.Periodic (deriv (q n)) (period Ω)),
      (fun t : AddCircle (period Ω) => (u.val.1 t) n) =ᵐ[periodMeasure Ω] hp0.lift ∧
      (fun t : AddCircle (period Ω) => (u.deriv1.1 t) n) =ᵐ[periodMeasure Ω] hp1.lift) := by
  intro q; have hc1 := fun n => (fourierSeriesRep_c1_props hΩ u n).1
  have hper := fun n => (fourierSeriesRep_c1_props hΩ u n).2.2.1
  have hmean := fun n => (fourierSeriesRep_c1_props hΩ u n).2.2.2
  obtain ⟨B, hB_sum, hB⟩ := fourierSeriesRep_uniform_spatial_bounds hΩ u
  have hpt : ∀ t, Summable (fun n => (q n t) ^ 2) ∧ Summable (fun n => (deriv (q n) t) ^ 2) :=
    fun t => ⟨Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => (hB n t).1) hB_sum,
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => (hB n t).2) hB_sum⟩
  have hint : Summable (fun n => ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), (q n t) ^ 2) ∧
      Summable (fun n => ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), (deriv (q n) t) ^ 2) :=
    ⟨summable_intervalIntegral_sq_of_bound (period_pos hΩ).le (fun n => (hc1 n).continuous)
        hB_sum (fun n t => (hB n t).1),
     summable_intervalIntegral_sq_of_bound (period_pos hΩ).le
        (fun n => (ContDiff.deriv' (n := 0) (hc1 n)).continuous) hB_sum (fun n t => (hB n t).2)⟩
  refine ⟨hc1, hper, hmean, hpt, hint, fun n hp0 hp1 => ?_⟩
  have hd0 : PeriodicL2Data Ω q :=
    ⟨fun k => (hc1 k).continuous, hper, fun t => (hpt t).1, hint.1, hmean⟩
  have hd1 : PeriodicL2Data Ω (fun k => deriv (q k)) :=
    ⟨fun k => (ContDiff.deriv' (n := 0) (hc1 k)).continuous,
      fun k => periodic_deriv ((hc1 k).differentiable (by norm_num)) (hper k),
      fun t => (hpt t).2, hint.2, fun k => by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => ((hc1 k).differentiable (by norm_num)).differentiableAt.hasDerivAt)
          ((ContDiff.deriv' (n := 0) (hc1 k)).continuous.intervalIntegrable 0 (period Ω))]
        exact sub_eq_zero.mpr (by
          change q k (2 * Real.pi / Ω) = q k 0; simpa only [zero_add] using hper k 0)⟩
  have hv_eq : u.val = liftPeriodicL2 hΩ hd0 := zeroMeanPeriodicL2_ext_fourier_coord hΩ
    (fun m k => by rw [((liftPeriodicL2_spec hΩ hd0).2.2 m k).1,
      (integral_fourierSeriesRep_basis hΩ u k m).1])
    (fun m k => by rw [((liftPeriodicL2_spec hΩ hd0).2.2 m k).2,
      (integral_fourierSeriesRep_basis hΩ u k m).2])
  have hv1_eq : u.deriv1 = liftPeriodicL2 hΩ hd1 := zeroMeanPeriodicL2_ext_fourier_coord hΩ
    (fun m k => by
      have hco := congrArg (fun x : L2Seq => x k) (u.fourier_deriv1 m).1
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hco
      rw [((liftPeriodicL2_spec hΩ hd1).2.2 m k).1, (ibp_basis_deriv hΩ (hc1 k) (hper k) m).1,
        mul_left_comm, (integral_fourierSeriesRep_basis hΩ u k m).2, hco])
    (fun m k => by
      have hco := congrArg (fun x : L2Seq => x k) (u.fourier_deriv1 m).2
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hco
      rw [((liftPeriodicL2_spec hΩ hd1).2.2 m k).2, (ibp_basis_deriv hΩ (hc1 k) (hper k) m).2,
        mul_left_comm, (integral_fourierSeriesRep_basis hΩ u k m).1, hco])
  exact ⟨hv_eq ▸ (liftPeriodicL2_spec hΩ hd0).1 n, hv1_eq ▸ (liftPeriodicL2_spec hΩ hd1).1 n⟩

/-! ### 3. Full Remark (i) `C^3` Regularity Bootstrap (`main.tex:368`) -/

private lemma antiderivative_periodic_succ {T : ℝ} (hT : 0 < T) (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (k : ℕ∞) f) (hper : Function.Periodic f T)
    (hmean : ∫ t in (0 : ℝ)..T, f t = 0) : ∃ F : ℝ → ℝ, ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) F ∧
      Function.Periodic F T ∧ (∫ t in (0 : ℝ)..T, F t = 0) ∧ deriv F = f := by
  let F₁ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, f s
  have hd : ∀ t, HasDerivAt F₁ (f t) t := fun t => intervalIntegral.integral_hasDerivAt_right
    (hf.continuous.intervalIntegrable 0 t) (hf.continuous.stronglyMeasurableAtFilter _ _)
    hf.continuous.continuousAt
  have hper1 : Function.Periodic F₁ T := fun t => by
    change ∫ s in (0 : ℝ)..(t + T), f s = ∫ s in (0 : ℝ)..t, f s
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.continuous.intervalIntegrable 0 t)
      (hf.continuous.intervalIntegrable t (t + T)), hper.intervalIntegral_add_eq t 0, zero_add,
      hmean, add_zero]
  let F : ℝ → ℝ := fun t => F₁ t - (1 / T) * ∫ s in (0 : ℝ)..T, F₁ s
  have hderiv : deriv F = f := funext fun t => ((hd t).sub_const _).deriv
  have hc : (((k + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((k : ℕ∞) : WithTop ℕ∞) + 1 := by push_cast; rfl
  refine ⟨F, hc ▸ contDiff_succ_iff_deriv.mpr ⟨fun t => ((hd t).sub_const _).differentiableAt,
    fun hk => by simp at hk, by rwa [hderiv]⟩, fun t => by simp [F, hper1 t], ?_, hderiv⟩
  rw [intervalIntegral.integral_sub ((continuous_iff_continuousAt.mpr fun t =>
    (hd t).continuousAt).intervalIntegrable 0 T) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]; field_simp [hT.ne']; ring

private lemma ibp_second_deriv_basis {Ω : ℝ} (hΩ : 0 < Ω) {G : ℝ → ℝ} (hG : ContDiff ℝ 3 G)
    (hper : Function.Periodic G (period Ω)) (m : ℕ+) :
    (∫ t in (0 : ℝ)..period Ω, cosBasis Ω m (t : AddCircle (period Ω)) * deriv (deriv G) t =
      -(Ω * (m : ℝ)) ^ 2 * ∫ t in (0 : ℝ)..period Ω,
        cosBasis Ω m (t : AddCircle (period Ω)) * G t) ∧
    (∫ t in (0 : ℝ)..period Ω, sinBasis Ω m (t : AddCircle (period Ω)) * deriv (deriv G) t =
      -(Ω * (m : ℝ)) ^ 2 * ∫ t in (0 : ℝ)..period Ω,
        sinBasis Ω m (t : AddCircle (period Ω)) * G t) :=
  let h1 := ibp_basis_deriv hΩ (hG.of_le (by norm_num)) hper m
  let h2 := ibp_basis_deriv hΩ (ContDiff.deriv' (n := 1) (hG.of_le (by norm_num)))
    (periodic_deriv (hG.differentiable (by norm_num)) hper) m
  ⟨by rw [h2.1, h1.2]; ring, by rw [h2.2, h1.1]; ring⟩

private lemma fourierSeriesRep_eq_of_deriv2_ae {Ω : ℝ} (hΩ : 0 < Ω) (u : ZeroMeanPeriodicH2 Ω)
    (n : ℤ) {G : ℝ → ℝ} (hG_cd : ContDiff ℝ 3 G) (hG_per : Function.Periodic G (period Ω))
    (hG_mean : ∫ t in (0 : ℝ)..period Ω, G t = 0)
    (hp : Function.Periodic (deriv (deriv G)) (period Ω))
    (hd2_ae : (fun t : AddCircle (period Ω) => (u.deriv2.1 t) n) =ᵐ[periodMeasure Ω] hp.lift) :
    fourierSeriesRep Ω u n = G := by
  obtain ⟨hc1, _, hper, hmean⟩ := fourierSeriesRep_c1_props hΩ u n
  have ho : ∀ (φ : AddCircle (period Ω) → ℝ), Continuous φ → ((1 / period Ω) *
      ∫ t in (0 : ℝ)..period Ω, φ (t : AddCircle (period Ω)) * G t = (1 / period Ω) *
        ∫ t in (0 : ℝ)..period Ω, φ (t : AddCircle (period Ω)) * fourierSeriesRep Ω u n t) →
      ∫ t in (0 : ℝ)..period Ω,
        φ (t : AddCircle (period Ω)) * (G t - fourierSeriesRep Ω u n t) = 0 := fun φ hφ he => by
    have hi : ∀ g, Continuous g → IntervalIntegrable (fun t =>
        φ (t : AddCircle (period Ω)) * g t) volume 0 (period Ω) := fun g hg =>
      ((hφ.comp (AddCircle.continuous_mk' _)).mul hg).intervalIntegrable 0 _
    simp_rw [mul_sub]; rw [intervalIntegral.integral_sub (hi G hG_cd.continuous)
      (hi _ hc1.continuous), mul_left_cancel₀ (one_div_ne_zero (period_pos hΩ).ne') he, sub_self]
  have hD_mean : ∫ t in (0 : ℝ)..period Ω, (G t - fourierSeriesRep Ω u n t) = 0 := by
    rw [intervalIntegral.integral_sub (hG_cd.continuous.intervalIntegrable 0 _)
      (hc1.continuous.intervalIntegrable 0 _), hG_mean, show period Ω = 2 * Real.pi / Ω from rfl,
      hmean, sub_self]
  have hD : ∀ t : ℝ, G t - fourierSeriesRep Ω u n t = 0 := by
    refine periodic_eq_zero_of_orthogonal_basis hΩ (hG_cd.continuous.sub hc1.continuous)
      (hG_per.sub hper) hD_mean (fun m => ho _ (continuous_cosBasis Ω m) ?_)
      (fun m => ho _ (continuous_sinBasis Ω m) ?_)
    all_goals refine mul_left_cancel₀ (neg_ne_zero.mpr (by positivity) : -(Ω * (m : ℝ)) ^ 2 ≠ 0) ?_
    · have hf := periodicL2_coord_integral_eq hΩ u.deriv2 n _ hp hd2_ae _ (continuous_cosBasis Ω m)
      have hc := congrArg (fun x : L2Seq => x n) (u.fourier_deriv2 m).1
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fourierAnalysis_inl hΩ] at hc
      rw [hc, ← (integral_fourierSeriesRep_basis hΩ u n m).1,
        (ibp_second_deriv_basis hΩ hG_cd hG_per m).1] at hf; linarith
    · have hf := periodicL2_coord_integral_eq hΩ u.deriv2 n _ hp hd2_ae _ (continuous_sinBasis Ω m)
      have hc := congrArg (fun x : L2Seq => x n) (u.fourier_deriv2 m).2
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fourierAnalysis_inr hΩ] at hc
      rw [hc, ← (integral_fourierSeriesRep_basis hΩ u n m).2,
        (ibp_second_deriv_basis hΩ hG_cd hG_per m).2] at hf; linarith
  exact funext fun t => (sub_eq_zero.mp (hD t)).symm

/-- **Remark (i) `C^3` Bootstrap (Projected Weak Equation)** (`main.tex:368`): any `u : X^2`
solving `M u = P_0(N_{raw}(u))` under Condition **A** (`V ∈ C^2`) has `q = fourierSeriesRep Ω u`
in `C^3` satisfying `IsZeroMeanPeriodicH2State` and the projected lattice ODE everywhere. -/
theorem projected_wave_bootstrap_contDiff3 {Ω κ : ℝ} (hΩ : 0 < Ω) {V : ℝ → ℝ}
    {K_low K_high : ℝ} (hA : PotentialConditionAWith V K_low K_high) {u : ZeroMeanPeriodicH2 Ω}
    (heq : linearWaveOp Ω κ u = projZeroMean Ω (nemitskiiRaw Ω V u.val.1)) :
    let q : ℤ → ℝ → ℝ := fourierSeriesRep Ω u
    (∀ n : ℤ, ContDiff ℝ 3 (q n)) ∧ IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q ∧
    (∀ (n : ℤ) (t : ℝ), deriv (deriv (q n)) t = κ * discreteLaplacian (fun m => q m t) n -
      deriv V (q n t) - (meanL2 Ω (nemitskiiRaw Ω V u.val.1)) n) ∧
    (∀ n : ℤ, ∀ (hp0 : Function.Periodic (q n) (period Ω)),
      (fun t : AddCircle (period Ω) => (u.val.1 t) n) =ᵐ[periodMeasure Ω] hp0.lift) := by
  intro q; obtain ⟨hc1, hper, _, _, _, hae⟩ := sobolev_embedding_X2_contDiff1 hΩ u
  have hae0 : ∀ n, (fun t => (u.val.1 t) n) =ᵐ[periodMeasure Ω] (hper n).lift :=
    fun n => (hae n (hper n) (periodic_deriv ((hc1 n).differentiable (by norm_num)) (hper n))).1
  have hae_all := ae_all_iff.mpr hae0; set c : L2Seq := meanL2 Ω (nemitskiiRaw Ω V u.val.1)
  have hwave : (u.deriv2.1 + u.val.1 - (κ • liftSpatialOpX0 Ω discreteLaplacianOp u.val).1 :
      PeriodicL2 Ω) = nemitskiiRaw Ω V u.val.1 - constPeriodicL2 Ω c := by
    have h1 := congrArg (fun x : ZeroMeanPeriodicL2 Ω => (x : PeriodicL2 Ω)) heq
    rwa [linearWaveOp_eq hΩ u, projZeroMean_apply hΩ] at h1
  have hraw_ae : (nemitskiiRaw Ω V u.val.1 : AddCircle (period Ω) → L2Seq) =ᵐ[periodMeasure Ω]
      fun t => nemitskiiL2 V (u.val.1 t) := (nemitskiiRaw_eq hA.toConditionA u.val.1) ▸
    MemLp.coeFn_toLp (memLp_nemitskiiRaw hA.toConditionA u.val.1)
  have hpde_n : ∀ n : ℤ, ContDiff ℝ 3 (q n) ∧ ∀ t : ℝ, deriv (deriv (q n)) t =
      κ * discreteLaplacian (fun m => q m t) n - deriv V (q n t) - c n := fun n => by
    let h : ℝ → ℝ := fun t => κ * discreteLaplacian (fun m => q m t) n - deriv V (q n t) - c n
    have hh_c1 : ContDiff ℝ 1 h := ((contDiff_const.mul (by
      change ContDiff ℝ 1 (fun t => q (n + 1) t - 2 * q n t + q (n - 1) t)
      exact ((hc1 (n + 1)).sub (contDiff_const.mul (hc1 n))).add (hc1 (n - 1)))).sub
      ((ContDiff.deriv' (n := 1) hA.contDiff).comp (hc1 n))).sub contDiff_const
    have hh_per : Function.Periodic h (period Ω) := fun t => by
      dsimp only [q, h, discreteLaplacian_apply]
      rw [show period Ω = 2 * Real.pi / Ω from rfl, hper (n + 1) t, hper n t, hper (n - 1) t]
    have hd2_ae : (fun t : AddCircle (period Ω) => (u.deriv2.1 t) n) =ᵐ[periodMeasure Ω]
        hh_per.lift := by
      filter_upwards [hae_all, hraw_ae, liftSpatialOpX0_ae hΩ discreteLaplacianOp u.val,
        constPeriodicL2_ae_eq hΩ c, Lp.coeFn_sub (u.deriv2.1 + u.val.1) (κ • liftSpatialOpX0 Ω
          discreteLaplacianOp u.val).1, Lp.coeFn_add u.deriv2.1 u.val.1, Lp.coeFn_smul κ
          (liftSpatialOpX0 Ω discreteLaplacianOp u.val).1, Lp.coeFn_sub (nemitskiiRaw Ω V u.val.1)
          (constPeriodicL2 Ω c)] with t ht hraw hlap hconst hs1 ha hsm hs2
      have hc := congrArg (fun p : PeriodicL2 Ω => (p : AddCircle (period Ω) → L2Seq) t n) hwave
      rw [hs1, Pi.sub_apply, ha, Pi.add_apply, Submodule.coe_smul, hsm, Pi.smul_apply, hs2,
        Pi.sub_apply, hraw, hlap, hconst] at hc
      simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, discreteLaplacianOp_apply, nemitskiiL2_apply hA,
        hA.deriv_remainder_eq] at hc
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t; rw [hh_per.lift_coe s]
      have hl : ∀ m : ℤ, (hper m).lift (s : AddCircle (period Ω)) = q m s :=
        fun m => (hper m).lift_coe s
      simp only [discreteLaplacian_apply, ht, hl] at hc; dsimp only [h, discreteLaplacian_apply]
      linarith
    have hm_int : ∫ t in (0 : ℝ)..period Ω, h t = 0 := by
      simpa [Function.Periodic.lift_coe] using
        integral_eq_zero_of_zeroMean_ae hΩ u.deriv2 n hd2_ae
    obtain ⟨G₁, h1, hp1, hm1, hd1⟩ := antiderivative_periodic_succ (period_pos hΩ) 1 hh_c1 hh_per
      hm_int
    obtain ⟨G, hG_cd, hG_per, hG_mean, hd2⟩ := antiderivative_periodic_succ (period_pos hΩ) 2 h1
      hp1 hm1
    have hGq : q n = G := fourierSeriesRep_eq_of_deriv2_ae hΩ u n hG_cd hG_per hG_mean
      (by rw [hd2, hd1]; exact hh_per) (hd2_ae.mono fun t ht => by
        obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
        simpa [Function.Periodic.lift_coe, hd2, hd1] using ht)
    exact ⟨hGq ▸ hG_cd, fun t => by rw [hGq, hd2, hd1]; dsimp only [h]; rw [hGq]⟩
  exact ⟨fun n => (hpde_n n).1, isZeroMeanPeriodicH2State_of_h2 hΩ u hc1 hper hae0,
    fun n t => (hpde_n n).2 t, fun n _ => hae0 n⟩

/-- **Remark (i) Weak-to-`C^3` Bootstrap** (`main.tex:368`): without `ContDiff ℝ 3 V`, any weak
solution `(linearWaveOp Ω κ u).1 = nemitskiiRaw Ω V u.val.1` under Condition **A** has a `C^3`
`IsClassicalLatticeSolution` representative `q` satisfying `IsZeroMeanPeriodicH2State`. -/
theorem weak_fixed_point_bootstrap_remark_i {Ω κ : ℝ} (hΩ : 0 < Ω) {V : ℝ → ℝ}
    {K_low K_high : ℝ} (hA : PotentialConditionAWith V K_low K_high) {u : ZeroMeanPeriodicH2 Ω}
    (heq : (linearWaveOp Ω κ u).1 = nemitskiiRaw Ω V u.val.1) :
    ∃ q : ℤ → ℝ → ℝ, (∀ n : ℤ, ContDiff ℝ 3 (q n)) ∧ IsClassicalLatticeSolution V κ q ∧
      IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q ∧ ∀ n : ℤ,
        ∀ (hp0 : Function.Periodic (q n) (period Ω)),
          (fun t : AddCircle (period Ω) => (u.val.1 t) n) =ᵐ[periodMeasure Ω] hp0.lift := by
  have hzm : nemitskiiRaw Ω V u.val.1 ∈ zeroMeanSubmodule Ω := heq ▸ (linearWaveOp Ω κ u).2
  have hc0 : meanL2 Ω (nemitskiiRaw Ω V u.val.1) = 0 := (mem_zeroMeanSubmodule_ker_iff _ _).mp hzm
  obtain ⟨hc3, hstate, hdd, hae⟩ := projected_wave_bootstrap_contDiff3 hΩ hA
    (Subtype.ext (by rw [heq]; exact (congrArg Subtype.val (projZeroMean_of_mem hΩ hzm)).symm))
  exact ⟨fourierSeriesRep Ω u, hc3, (isClassicalLatticeSolution_iff V κ _).mpr fun n =>
    ⟨(hc3 n).of_le (by norm_num), fun t => by simpa [hc0] using hdd n t⟩, hstate, hae⟩

/-- Half-period anti-symmetric Remark (i) bootstrap: `M u = N(u.val)` with
`IsHalfPeriodAntisymm Ω u.val.1` upgrades to a `C^3` classical solution. -/
theorem antisymm_nemitskiiOp_bootstrap_remark_i {Ω κ : ℝ} (hΩ : 0 < Ω) {V : ℝ → ℝ}
    {K_low K_high : ℝ} (hA : PotentialConditionAWith V K_low K_high) {u : ZeroMeanPeriodicH2 Ω}
    (hanti : IsHalfPeriodAntisymm Ω u.val.1) (heq : linearWaveOp Ω κ u = nemitskiiOp Ω V u.val) :
    ∃ q : ℤ → ℝ → ℝ, (∀ n : ℤ, ContDiff ℝ 3 (q n)) ∧ IsClassicalLatticeSolution V κ q ∧
      IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q ∧ ∀ n : ℤ,
        ∀ (hp0 : Function.Periodic (q n) (period Ω)),
          (fun t : AddCircle (period Ω) => (u.val.1 t) n) =ᵐ[periodMeasure Ω] hp0.lift :=
  weak_fixed_point_bootstrap_remark_i hΩ hA ((congrArg Subtype.val heq).trans
    (nemitskiiOp_eq_nemitskiiRaw_of_halfPeriodAntisymm hΩ hA hanti).2)

/-- Any `X^2` fixed point `u.val = S(u.val)` satisfies the weak wave equation `M u = N(u.val)`. -/
theorem weak_wave_eq_of_fixedPointOp {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) (V : ℝ → ℝ) {u : ZeroMeanPeriodicH2 Ω}
    (hfp : u.val = fixedPointOp Ω κ V u.val) : linearWaveOp Ω κ u = nemitskiiOp Ω V u.val := by
  rw [fixedPointOp_def] at hfp
  rw [h2_ext_val (hΩ := hΩpos) hfp, linearWaveOp_inv_left hΩpos hκ hΩ, ← hfp]

/-- **Remark (i) `C^3` Bootstrap for Fixed Points of `S = M^{-1} ∘ N`** (`main.tex:368`): without
`ContDiff ℝ 3 V`, any fixed point `u.val = fixedPointOp Ω κ V u.val` under Condition **A**
admits a `C^3` representative solving the projected ODE (and classical if antisymm). -/
theorem fixedPointOp_bootstrap_contDiff3 {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) {u : ZeroMeanPeriodicH2 Ω}
    (hfp : u.val = fixedPointOp Ω κ V u.val) :
    let q : ℤ → ℝ → ℝ := fourierSeriesRep Ω u
    (∀ n : ℤ, ContDiff ℝ 3 (q n)) ∧ IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q ∧
    (∀ (n : ℤ) (t : ℝ), deriv (deriv (q n)) t = κ * discreteLaplacian (fun m => q m t) n -
      deriv V (q n t) - (meanL2 Ω (nemitskiiRaw Ω V u.val.1)) n) ∧
    (IsHalfPeriodAntisymm Ω u.val.1 → IsClassicalLatticeSolution V κ q) ∧
    (∀ n : ℤ, ∀ (hp0 : Function.Periodic (q n) (period Ω)),
      (fun t : AddCircle (period Ω) => (u.val.1 t) n) =ᵐ[periodMeasure Ω] hp0.lift) := by
  have heq := weak_wave_eq_of_fixedPointOp hΩpos hκ hΩ V hfp
  obtain ⟨hc3, hstate, hdd, hae⟩ :=
    projected_wave_bootstrap_contDiff3 hΩpos hA (heq.trans (nemitskiiOp_def Ω V u.val))
  refine ⟨hc3, hstate, hdd, fun hanti => ?_, hae⟩
  have hc0 : meanL2 Ω (nemitskiiRaw Ω V u.val.1) = 0 := (mem_zeroMeanSubmodule_ker_iff _ _).mp
    (((congrArg Subtype.val heq).trans
      (nemitskiiOp_eq_nemitskiiRaw_of_halfPeriodAntisymm hΩpos hA hanti).2) ▸
        (linearWaveOp Ω κ u).2)
  exact (isClassicalLatticeSolution_iff V κ _).mpr fun n =>
    ⟨(hc3 n).of_le (by norm_num), fun t => by simpa [hc0] using hdd n t⟩

/-- High-frequency rigidity for `X^2` weak solutions: combining
`weak_fixed_point_bootstrap_remark_i` with `trivial_solution_of_linear_growth_bound`, any weak
solution `(linearWaveOp Ω κ u).1 = nemitskiiRaw Ω V u.val.1` under `x * V'(x) ≤ C_high * x^2`
and `C_high + 4 * κ < Ω ^ 2` vanishes identically (`u = 0`). -/
theorem weak_solution_eq_zero_of_linear_growth_bound {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high)
    {C_high κ Ω : ℝ} (hκ : 0 ≤ κ) (hΩ : 0 < Ω)
    (hV_bound : ∀ x : ℝ, x * deriv V x ≤ C_high * x ^ 2) (hfreq : C_high + 4 * κ < Ω ^ 2)
    {u : ZeroMeanPeriodicH2 Ω} (heq : (linearWaveOp Ω κ u).1 = nemitskiiRaw Ω V u.val.1) :
    u = 0 := by
  obtain ⟨q, _, hsol, hstate, hae⟩ := weak_fixed_point_bootstrap_remark_i hΩ hA heq
  have hq0 := trivial_solution_of_linear_growth_bound hA hκ hΩ hV_bound hfreq hsol hstate
  have hper_q : ∀ n : ℤ, Function.Periodic (q n) (period Ω) := hstate.periodic
  have hcoord : ∀ n : ℤ, (fun t : AddCircle (period Ω) => (u.val.1 t) n) =ᵐ[periodMeasure Ω] 0 :=
    fun n => (hae n (hper_q n)).mono fun t ht => by
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
      simpa [Function.Periodic.lift_coe, hq0 n s] using ht
  have hval0 : u.val = 0 := by
    apply Subtype.ext; rw [Submodule.coe_zero, Lp.ext_iff]
    filter_upwards [ae_all_iff.mpr hcoord, Lp.coeFn_zero L2Seq 2 (periodMeasure Ω)] with t ht h0
    rw [h0]; ext n; exact ht n
  exact h2_ext_val (hΩ := hΩ) (by simpa using hval0)

/-- High-frequency rigidity for half-period anti-symmetric fixed points `u.val = S(u.val)` of
`fixedPointOp` when `C_high + 4 * κ < Ω ^ 2` and `1 + 4 * κ < Ω ^ 2`. -/
theorem antisymm_fixedPoint_eq_zero_of_linear_growth_bound {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high)
    {C_high κ Ω : ℝ} (hκ : 0 ≤ κ) (hΩpos : 0 < Ω) (hΩ : 1 + 4 * κ < Ω ^ 2)
    (hV_bound : ∀ x : ℝ, x * deriv V x ≤ C_high * x ^ 2) (hfreq : C_high + 4 * κ < Ω ^ 2)
    {u : ZeroMeanPeriodicH2 Ω} (hanti : IsHalfPeriodAntisymm Ω u.val.1)
    (hfp : u.val = fixedPointOp Ω κ V u.val) :
    u = 0 :=
  weak_solution_eq_zero_of_linear_growth_bound hA hκ hΩpos hV_bound hfreq
    ((congrArg Subtype.val (weak_wave_eq_of_fixedPointOp hΩpos hκ hΩ V hfp)).trans
      (nemitskiiOp_eq_nemitskiiRaw_of_halfPeriodAntisymm hΩpos hA hanti).2)

end
end

end Papers.arxiv_2011_09738
