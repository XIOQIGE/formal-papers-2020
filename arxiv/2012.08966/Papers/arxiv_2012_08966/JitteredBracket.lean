module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Tania Roa, Soledad Torres, and Ciprian Tudor, "Limit
distribution of the least square estimator with observations sampled at random
times driven by standard Brownian motion", arXiv:2012.08966v1 (2020-12-16),
https://arxiv.org/abs/2012.08966v1. Original paper copyright (c) 2020 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2012_08966.Defs
public import Papers.arxiv_2012_08966.StoppedBrownian

import Mathlib.Probability.Independence.Integration

/-!
# Stopped-Grid Bridge and Bracket Bounds for Jittered Sampling (`arXiv:2012.08966`)

Supporting grid-embedding, bracket-expansion, and step-integrand approximation lemmas for
`Papers.«arxiv-2012.08966».Jittered`.

## Main declarations

- Stopped-grid bridge: `jitteredCoeff`, `jitteredCoeff_def`, `jitteredCoeff_apply`,
  `jitteredGrid`, `jitteredGrid_def`, `jitteredGrid_apply`, `measurable_jitteredCoeff`,
  `aemeasurable_jitteredGrid`, `ae_monotone_jitteredGrid`, `indepFun_jitteredGrid`,
  `stoppedIncSum_jitteredGrid`, `stoppedIncBracket_jitteredGrid`.
- Discrete helpers: `obsCount_le_self`, `tendsto_sub_one_div`, `six_mul_sum_sq`,
  `tendsto_sum_sq_div_cube_of_tendsto`, `integral_sq_sub_le_of_ae_abs_le`,
  `ae_forall_jitteredNoise_props`.
- Bracket and LSE measurability/bounds: `scaledJitteredNoise`, `scaledJitteredNoise_def`,
  `scaledJitteredNoise_apply`, `ae_bracketStat_eq_scaled`, `integrable_scaled_bracket_term`,
  `integral_bracketStat_term_eq`, `aemeasurable_scaledJitteredNoise`,
  `ae_abs_scaledJitteredNoise_le`, `ae_abs_bracketStat_sub_det_le`, `ae_bracketStat_nonneg_le`,
  `aemeasurable_bracketStat_jittered`, `integrable_bracketStat_jittered`,
  `integrable_sq_bracketStat_jittered`, `ae_abs_bracketStat_sub_one_third_le`,
  `aemeasurable_lse_jittered`.
- Step-integrand bounds: `aemeasurable_integral_stepIntegrand_sub_sq`,
  `ae_integral_stepIntegrand_sub_sq_le`.

## Source correspondence

Internal support lemmas for `RandomTimes-ARXIV.tex`
(`\label{pp1}`, `\label{L2-conv}`, `\label{ll1}`, Remark, and `\label{6d-1}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_08966

section GridBridge

variable {Ω : Type*}

/-- Coefficient map `(x i.succ : ℝ)` embedding `bracketStat` and `N * numStat` into
`stoppedIncBracket` and `stoppedIncSum`. -/
def jitteredCoeff (m : ℕ) (x : Fin (m + 1) → ℝ≥0) (i : Fin m) : ℝ := (x i.succ : ℝ)

/-- Definitional expansion of `jitteredCoeff`. -/
theorem jitteredCoeff_def (m : ℕ) :
    jitteredCoeff m = fun x i ↦ (x i.succ : ℝ) := rfl

/-- Pointwise evaluation of `jitteredCoeff`. -/
@[simp, grind =]
theorem jitteredCoeff_apply (m : ℕ) (x : Fin (m + 1) → ℝ≥0) (i : Fin m) :
    jitteredCoeff m x i = (x i.succ : ℝ) := rfl

/-- Finite observation grid `Fin (m + 1) → ℝ≥0` of jittered times. -/
def jitteredGrid (N m : ℕ) (ν : ℕ → ℕ → Ω → ℝ) (ω : Ω) (i : Fin (m + 1)) : ℝ≥0 :=
  jitteredTime N i.1 ν ω

/-- Definitional expansion of `jitteredGrid`. -/
theorem jitteredGrid_def (N m : ℕ) (ν : ℕ → ℕ → Ω → ℝ) :
    jitteredGrid N m ν = fun ω i ↦ jitteredTime N i.1 ν ω := rfl

/-- Pointwise evaluation of `jitteredGrid`. -/
@[simp, grind =]
theorem jitteredGrid_apply (N m : ℕ) (ν : ℕ → ℕ → Ω → ℝ) (ω : Ω) (i : Fin (m + 1)) :
    jitteredGrid N m ν ω i = jitteredTime N i.1 ν ω := rfl

/-- Measurability of the coefficient map `jitteredCoeff m`. -/
theorem measurable_jitteredCoeff (m : ℕ) : Measurable (jitteredCoeff m) := by
  rw [jitteredCoeff_def]
  exact measurable_pi_iff.mpr fun i ↦
    NNReal.continuous_coe.measurable.comp (measurable_pi_apply i.succ)

/-- Identification of `stoppedIncSum` along `jitteredGrid` with `(N : ℝ) * numStat` for `1 ≤ N`.
-/
theorem stoppedIncSum_jitteredGrid {N m : ℕ} (hN : 1 ≤ N) (W : ℝ≥0 → Ω → ℝ)
    (ν : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    stoppedIncSum m (jitteredCoeff m) W (jitteredGrid N m ν) ω =
      (N : ℝ) * numStat N m W (jitteredTime N · ν) ω := by
  rw [stoppedIncSum_apply, mul_numStat_eq_sum (Nat.ne_of_gt hN)]
  change (∑ i : Fin m, (jitteredTime N (i.1 + 1) ν ω : ℝ) *
      (W (jitteredTime N (i.1 + 1) ν ω) ω - W (jitteredTime N i.1 ν ω) ω)) = _
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (jitteredTime N (i + 1) ν ω : ℝ) *
    (W (jitteredTime N (i + 1) ν ω) ω - W (jitteredTime N i ν ω) ω)) m

/-- Identification of `stoppedIncBracket` along `jitteredGrid` with `bracketStat`. -/
theorem stoppedIncBracket_jitteredGrid (N m : ℕ) (ν : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    stoppedIncBracket m (jitteredCoeff m) (jitteredGrid N m ν ω) =
      bracketStat m (jitteredTime N · ν) ω := by
  rw [stoppedIncBracket_apply, bracketStat_def]
  change (∑ i : Fin m, (jitteredTime N (i.1 + 1) ν ω : ℝ) ^ 2 *
      ((jitteredTime N (i.1 + 1) ν ω : ℝ) - (jitteredTime N i.1 ν ω : ℝ))) = _
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (jitteredTime N (i + 1) ν ω : ℝ) ^ 2 *
    ((jitteredTime N (i + 1) ν ω : ℝ) - (jitteredTime N i ν ω : ℝ))) m

end GridBridge

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {ν : ℕ → ℕ → Ω → ℝ} {c₁ : ℝ}

/-- Almost-everywhere measurability of the finite jittered grid `jitteredGrid N m ν` for `m ≤ N`.
-/
theorem aemeasurable_jitteredGrid (hν : IsJitteredNoise P ν c₁) {N m : ℕ} (hm : m ≤ N) :
    AEMeasurable (jitteredGrid N m ν) P := by
  rw [jitteredGrid_def, aemeasurable_pi_iff]; intro i
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hi0 : i.1 = 0 := by omega
    have hfun : (fun ω ↦ jitteredTime 0 i.1 ν ω) = fun _ ↦ 0 := by ext ω; simp [hi0]
    rw [hfun]; exact aemeasurable_const
  · exact hν.aemeasurable_jitteredTime hN (Nat.le_trans (Nat.le_of_lt_succ i.2) hm)

/-- Almost-everywhere monotonicity of `jitteredGrid N m ν` when `m ≤ N`. -/
theorem ae_monotone_jitteredGrid (hν : IsJitteredNoise P ν c₁) {N m : ℕ} (hm : m ≤ N) :
    ∀ᵐ ω ∂P, Monotone (jitteredGrid N m ν ω) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · filter_upwards with ω i j _
    have hi : i.1 = 0 := by omega
    have hj : j.1 = 0 := by omega
    simp [jitteredGrid_apply, hi, hj]
  · filter_upwards [hν.ae_monotone_jitteredTime hN] with ω hω i j hij
    simp only [jitteredGrid_apply]
    exact hω (Set.mem_Iic.mpr (Nat.le_trans (Nat.le_of_lt_succ i.2) hm))
      (Set.mem_Iic.mpr (Nat.le_trans (Nat.le_of_lt_succ j.2) hm)) hij

/-- Independence between `jitteredGrid N m ν` (`m ≤ N`) and the Brownian motion `W`. -/
theorem indepFun_jitteredGrid (hν : IsJitteredNoise P ν c₁)
    (hind : ∀ N : ℕ, 1 ≤ N →
      IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω t ↦ W t ω) P)
    {N m : ℕ} (hm : m ≤ N) :
    IndepFun (jitteredGrid N m ν) (fun ω t ↦ W t ω) P := by
  have _ : IsProbabilityMeasure P := hν.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hconst : jitteredGrid 0 m ν = fun _ _ ↦ 0 := by
      funext ω i; have hi : i.1 = 0 := by omega
      rw [jitteredGrid_apply, hi, jitteredTime_zero]
    rw [hconst]; exact indepFun_const_left (0 : Fin (m + 1) → ℝ≥0) _
  · let φ (v : Fin N → ℝ) (i : Fin (m + 1)) : ℝ≥0 :=
      if h0 : i.1 = 0 then 0 else Real.toNNReal ((i.1 : ℝ) / N + v ⟨i.1 - 1, by omega⟩)
    have hφ_meas : Measurable φ := by
      rw [measurable_pi_iff]; intro i
      by_cases h0 : i.1 = 0
      · simp only [φ, h0, ↓reduceDIte]; exact measurable_const
      · simp only [φ, h0, ↓reduceDIte]
        exact continuous_real_toNNReal.measurable.comp
          (measurable_const.add (measurable_pi_apply _))
    have hcomp : jitteredGrid N m ν = φ ∘ (fun ω (j : Fin N) ↦ ν N (j.1 + 1) ω) := by
      ext ω i; simp only [Function.comp_apply, jitteredGrid_apply, φ]
      by_cases h0 : i.1 = 0
      · simp [h0]
      · simp only [h0, ↓reduceDIte]
        rw [jitteredTime_of_ne_zero h0, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    rw [hcomp]; exact (hind N hN).comp hφ_meas measurable_id

/-- Bound `obsCount α N ≤ N` whenever `α ≤ 1`. -/
theorem obsCount_le_self {α : ℝ} (hα : α ≤ 1) (N : ℕ) : obsCount α N ≤ N := by
  rw [obsCount_def]
  exact Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) N])

/-- Limit `((N - 1 : ℕ) : ℝ) / N → 1` as `N → ∞`. -/
theorem tendsto_sub_one_div :
    Tendsto (fun N : ℕ ↦ ((N - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
  have heq : ∀ᶠ N : ℕ in atTop, ((N - 1 : ℕ) : ℝ) / (N : ℝ) = 1 - (N : ℝ)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    rw [Nat.cast_sub hN, Nat.cast_one]; field_simp
  have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa using (tendsto_const_nhds.sub hinv).congr' (EventuallyEq.symm heq)

/-- Exact Faulhaber identity `6 * ∑ i < n, (i + 1)² = n (n + 1) (2n + 1)` over `ℝ`. -/
theorem six_mul_sum_sq (n : ℕ) :
    6 * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- General Riemann-sum limit `(∑ i < m N, (i + 1)²) / N³ → α³ / 3` whenever `m N / N → α`. -/
theorem tendsto_sum_sq_div_cube_of_tendsto {m : ℕ → ℕ} {α : ℝ}
    (hm : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ ↦ (∑ i ∈ Finset.range (m N), ((i : ℝ) + 1) ^ 2) / (N : ℝ) ^ 3)
      atTop (𝓝 (α ^ 3 / 3)) := by
  have heq : ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ Finset.range (m N), ((i : ℝ) + 1) ^ 2) / (N : ℝ) ^ 3 =
        ((m N : ℝ) / (N : ℝ)) * ((m N : ℝ) / (N : ℝ) + (N : ℝ)⁻¹) *
          (2 * ((m N : ℝ) / (N : ℝ)) + (N : ℝ)⁻¹) / 6 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have hsum := six_mul_sum_sq (m N); field_simp; linarith [hsum]
  have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim := ((hm.mul (hm.add hinv)).mul ((hm.const_mul 2).add hinv)).div_const 6
  rw [show α * (α + 0) * (2 * α + 0) / 6 = α ^ 3 / 3 by ring] at hlim
  exact hlim.congr' (EventuallyEq.symm heq)

/-- If `|f ω - c| ≤ B` a.e. under a probability measure `P`, then `(f - c)²` is integrable and
`∫ (f ω - c)² ∂P ≤ B²`. -/
theorem integral_sq_sub_le_of_ae_abs_le [IsProbabilityMeasure P] {f : Ω → ℝ} {c B : ℝ}
    (hf : AEMeasurable f P) (hae : ∀ᵐ ω ∂P, |f ω - c| ≤ B) :
    Integrable (fun ω ↦ (f ω - c) ^ 2) P ∧ ∫ ω, (f ω - c) ^ 2 ∂P ≤ B ^ 2 := by
  have hint : Integrable (fun ω ↦ (f ω - c) ^ 2) P := by
    refine Integrable.of_bound ((hf.sub_const c).pow_const 2).aestronglyMeasurable (B ^ 2) ?_
    filter_upwards [hae] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  refine ⟨hint, ?_⟩
  calc ∫ ω, (f ω - c) ^ 2 ∂P ≤ ∫ _ : Ω, (B ^ 2) ∂P := by
        refine integral_mono_ae hint (integrable_const _) ?_
        filter_upwards [hae] with ω hω
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    _ = B ^ 2 := by simp

/-- Simultaneous almost-everywhere support and grid representation for `ν N i` and
`jitteredTime N i ν` across all `N ≥ 1` and `1 ≤ i ≤ N`. -/
theorem ae_forall_jitteredNoise_props (hν : IsJitteredNoise P ν c₁) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, 1 ≤ N → ∀ i : ℕ, 1 ≤ i → i ≤ N →
      ν N i ω ∈ Set.Icc (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ))) ∧
        (jitteredTime N i ν ω : ℝ) = (i : ℝ) / N + ν N i ω := by
  refine ae_all_iff.2 fun N ↦ ?_
  by_cases hN : 1 ≤ N
  · have hIcc := (Filter.eventually_all_finset (Finset.Icc 1 N)).2 fun i hi ↦
      hν.ae_mem_Icc hN (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
    filter_upwards [hIcc, hν.ae_forall_jitteredTime_coe hN] with ω h1 h2 _ i hi1 hiN
    exact ⟨h1 i (Finset.mem_Icc.mpr ⟨hi1, hiN⟩), h2 i hi1 hiN⟩
  · exact ae_of_all _ fun _ hN1 ↦ absurd hN1 hN

/-! ### 2. Scaled perturbations and bracket bounds -/

section ScaledNoiseDef

/-- Rescaled jittered noise `X j ω = N * ν N j ω` for `j ≥ 1` and `X 0 ω = 0`. -/
def scaledJitteredNoise {Ω : Type*} (N : ℕ) (ν : ℕ → ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  if j = 0 then 0 else (N : ℝ) * ν N j ω

/-- Definitional expansion of `scaledJitteredNoise`. -/
theorem scaledJitteredNoise_def {Ω : Type*} (N : ℕ) (ν : ℕ → ℕ → Ω → ℝ) (j : ℕ) :
    scaledJitteredNoise N ν j = fun ω ↦ if j = 0 then 0 else (N : ℝ) * ν N j ω := rfl

/-- Pointwise evaluation of `scaledJitteredNoise`. -/
@[simp, grind =]
theorem scaledJitteredNoise_apply {Ω : Type*} (N : ℕ) (ν : ℕ → ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) :
    scaledJitteredNoise N ν j ω = if j = 0 then 0 else (N : ℝ) * ν N j ω := rfl

end ScaledNoiseDef

/-- Almost-everywhere measurability of `scaledJitteredNoise N ν j` for `1 ≤ N` and `j ≤ N`. -/
theorem aemeasurable_scaledJitteredNoise (hν : IsJitteredNoise P ν c₁) {N j : ℕ}
    (hN : 1 ≤ N) (hjN : j ≤ N) :
    AEMeasurable (scaledJitteredNoise N ν j) P := by
  rw [scaledJitteredNoise_def]
  by_cases hj0 : j = 0
  · subst hj0; simp only [↓reduceIte]; exact aemeasurable_const
  · simp only [hj0, ↓reduceIte]
    exact (hν.aemeasurable_noise hN (Nat.pos_of_ne_zero hj0) hjN).const_mul _

/-- Almost-everywhere bound `|scaledJitteredNoise N ν j ω| ≤ 1 / 2` for `1 ≤ N` and `j ≤ N`. -/
theorem ae_abs_scaledJitteredNoise_le (hν : IsJitteredNoise P ν c₁) {N j : ℕ}
    (hN : 1 ≤ N) (hjN : j ≤ N) :
    ∀ᵐ ω ∂P, |scaledJitteredNoise N ν j ω| ≤ 1 / 2 := by
  by_cases hj0 : j = 0
  · subst hj0; filter_upwards with ω; norm_num
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    filter_upwards [hν.ae_mem_Icc hN (Nat.pos_of_ne_zero hj0) hjN] with ω hω
    simp only [scaledJitteredNoise_apply, hj0, ↓reduceIte, abs_mul, abs_of_nonneg hNpos.le]
    calc (N : ℝ) * |ν N j ω| ≤ (N : ℝ) * (1 / (2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (abs_le.mpr hω) hNpos.le
      _ = 1 / 2 := by field_simp

private lemma integrable_scaled_pow_mul (hν : IsJitteredNoise P ν c₁) {N j : ℕ}
    (hN : 1 ≤ N) (hjN : j + 1 ≤ N) (a b : ℕ) :
    Integrable (fun ω ↦ scaledJitteredNoise N ν (j + 1) ω ^ a *
      scaledJitteredNoise N ν j ω ^ b) P := by
  have _ : IsProbabilityMeasure P := hν.isProbabilityMeasure
  refine Integrable.of_bound
    (((aemeasurable_scaledJitteredNoise hν hN hjN).pow_const a).mul
      ((aemeasurable_scaledJitteredNoise hν hN (Nat.le_of_succ_le hjN)).pow_const
        b)).aestronglyMeasurable 1 ?_
  filter_upwards [ae_abs_scaledJitteredNoise_le hν hN hjN,
    ae_abs_scaledJitteredNoise_le hν hN (Nat.le_of_succ_le hjN)] with ω hx1 hx0
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  have h1 : |scaledJitteredNoise N ν (j + 1) ω| ^ a ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (by linarith)
  have h0 : |scaledJitteredNoise N ν j ω| ^ b ≤ 1 := pow_le_one₀ (abs_nonneg _) (by linarith)
  simpa only [mul_one] using mul_le_mul h1 h0 (pow_nonneg (abs_nonneg _) b) zero_le_one

private lemma integral_scaledJitteredNoise_eq_zero (hν : IsJitteredNoise P ν c₁) {N j : ℕ}
    (hN : 1 ≤ N) (hjN : j ≤ N) :
    ∫ ω, scaledJitteredNoise N ν j ω ∂P = 0 := by
  by_cases hj0 : j = 0
  · subst hj0; simp
  · simp only [scaledJitteredNoise_apply, hj0, ↓reduceIte, integral_const_mul]
    rw [hν.integral_noise_eq_zero hN (Nat.pos_of_ne_zero hj0) hjN, mul_zero]

private lemma indepFun_scaledJitteredNoise_succ (hν : IsJitteredNoise P ν c₁) {N j : ℕ}
    (hN : 1 ≤ N) (hj1 : 1 ≤ j) (hjN : j + 1 ≤ N) :
    IndepFun (scaledJitteredNoise N ν (j + 1)) (scaledJitteredNoise N ν j) P := by
  let i₁ : Fin N := ⟨j, hjN⟩
  let i₂ : Fin N := ⟨j - 1, by omega⟩
  have hne : i₁ ≠ i₂ := by intro h; have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
  have hν_ind : IndepFun (ν N (j + 1)) (ν N j) P := by
    simpa [i₁, i₂, Nat.sub_add_cancel hj1] using (hν.iIndepFun hN).indepFun hne
  have heq1 : scaledJitteredNoise N ν (j + 1) = fun ω ↦ (N : ℝ) * ν N (j + 1) ω := by
    ext ω; simp
  have heq2 : scaledJitteredNoise N ν j = fun ω ↦ (N : ℝ) * ν N j ω := by
    ext ω; simp [Nat.ne_of_gt hj1]
  rw [heq1, heq2]
  exact hν_ind.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)

/-- Almost-sure scaled representation of `bracketStat m (jitteredTime N · ν)` in terms of
`scaledJitteredNoise`. -/
theorem ae_bracketStat_eq_scaled (hν : IsJitteredNoise P ν c₁) {N m : ℕ} (hN : 1 ≤ N)
    (hm : m ≤ N) :
    ∀ᵐ ω ∂P, bracketStat m (jitteredTime N · ν) ω =
      (∑ j ∈ Finset.range m,
        (((j : ℝ) + 1 + scaledJitteredNoise N ν (j + 1) ω) ^ 2 *
          (1 + scaledJitteredNoise N ν (j + 1) ω - scaledJitteredNoise N ν j ω))) /
        (N : ℝ) ^ 3 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  filter_upwards [hν.ae_forall_jitteredTime_coe hN] with ω hcoe
  rw [bracketStat_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjN : j + 1 ≤ N := (Finset.mem_range.mp hj).trans_le hm
  have h1 : (jitteredTime N (j + 1) ν ω : ℝ) =
      ((j : ℝ) + 1 + scaledJitteredNoise N ν (j + 1) ω) / (N : ℝ) := by
    rw [hcoe (j + 1) (Nat.succ_pos j) hjN]
    simp only [scaledJitteredNoise_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.cast_add, Nat.cast_one]
    field_simp
  have h0 : (jitteredTime N j ν ω : ℝ) = ((j : ℝ) + scaledJitteredNoise N ν j ω) / (N : ℝ) := by
    by_cases hj0 : j = 0
    · subst hj0; simp
    · rw [hcoe j (Nat.pos_of_ne_zero hj0) (Nat.le_of_succ_le hjN)]
      simp only [scaledJitteredNoise_apply, hj0, ↓reduceIte]; field_simp
  rw [h1, h0]; field_simp; ring

/-- Integrability of each rescaled bracket summand in `ae_bracketStat_eq_scaled`. -/
theorem integrable_scaled_bracket_term (hν : IsJitteredNoise P ν c₁) {N m j : ℕ}
    (hN : 1 ≤ N) (hm : m ≤ N) (hj : j ∈ Finset.range m) :
    Integrable (fun ω ↦ ((j : ℝ) + 1 + scaledJitteredNoise N ν (j + 1) ω) ^ 2 *
      (1 + scaledJitteredNoise N ν (j + 1) ω - scaledJitteredNoise N ν j ω)) P := by
  have _ : IsProbabilityMeasure P := hν.isProbabilityMeasure
  have hjN : j + 1 ≤ N := (Finset.mem_range.mp hj).trans_le hm
  refine Integrable.of_bound
    ((((aemeasurable_const.add (aemeasurable_scaledJitteredNoise hν hN hjN)).pow_const 2).mul
      ((aemeasurable_const.add (aemeasurable_scaledJitteredNoise hν hN hjN)).sub
        (aemeasurable_scaledJitteredNoise hν hN
          (Nat.le_of_succ_le hjN))))).aestronglyMeasurable (((j : ℝ) + 3 / 2) ^ 2 * 2) ?_
  filter_upwards [ae_abs_scaledJitteredNoise_le hν hN hjN,
    ae_abs_scaledJitteredNoise_le hν hN (Nat.le_of_succ_le hjN)] with ω hx1 hx0
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have h1 : |(j : ℝ) + 1 + scaledJitteredNoise N ν (j + 1) ω| ≤ (j : ℝ) + 3 / 2 :=
    (abs_add_le ((j : ℝ) + 1) _).trans (by rw [abs_of_nonneg (by positivity)]; linarith)
  have h2 : |1 + scaledJitteredNoise N ν (j + 1) ω - scaledJitteredNoise N ν j ω| ≤ 2 := by
    rw [add_sub_assoc]
    have htri := abs_add_le (1 : ℝ)
      (scaledJitteredNoise N ν (j + 1) ω - scaledJitteredNoise N ν j ω)
    rw [abs_one] at htri
    linarith [abs_sub (scaledJitteredNoise N ν (j + 1) ω) (scaledJitteredNoise N ν j ω)]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 2) h2 (abs_nonneg _) (by positivity)

/-- Exact expectation of each rescaled summand in `ae_bracketStat_eq_scaled`. -/
theorem integral_bracketStat_term_eq (hν : IsJitteredNoise P ν c₁) {N j : ℕ}
    (hN : 1 ≤ N) (hjN : j + 1 ≤ N) :
    ∫ ω, ((j : ℝ) + 1 + scaledJitteredNoise N ν (j + 1) ω) ^ 2 *
        (1 + scaledJitteredNoise N ν (j + 1) ω - scaledJitteredNoise N ν j ω) ∂P =
      ((j : ℝ) + 1) ^ 2 + 2 * ((j : ℝ) + 1) * c₁ + c₁ := by
  have _ : IsProbabilityMeasure P := hν.isProbabilityMeasure
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hi (a b : ℕ) := integrable_scaled_pow_mul hν hN hjN a b
  have hexp :
      (fun ω ↦ ((j : ℝ) + 1 + scaledJitteredNoise N ν (j + 1) ω) ^ 2 *
          (1 + scaledJitteredNoise N ν (j + 1) ω - scaledJitteredNoise N ν j ω)) =
        fun ω ↦
          ((j : ℝ) + 1) ^ 2 +
          (((j : ℝ) + 1) ^ 2 + 2 * ((j : ℝ) + 1)) *
            (scaledJitteredNoise N ν (j + 1) ω ^ 1 * scaledJitteredNoise N ν j ω ^ 0) -
          ((j : ℝ) + 1) ^ 2 *
            (scaledJitteredNoise N ν (j + 1) ω ^ 0 * scaledJitteredNoise N ν j ω ^ 1) +
          (2 * ((j : ℝ) + 1) + 1) *
            (scaledJitteredNoise N ν (j + 1) ω ^ 2 * scaledJitteredNoise N ν j ω ^ 0) -
          2 * ((j : ℝ) + 1) *
            (scaledJitteredNoise N ν (j + 1) ω ^ 1 * scaledJitteredNoise N ν j ω ^ 1) +
          scaledJitteredNoise N ν (j + 1) ω ^ 3 * scaledJitteredNoise N ν j ω ^ 0 -
          scaledJitteredNoise N ν (j + 1) ω ^ 2 * scaledJitteredNoise N ν j ω ^ 1 := by
    ext ω; simp only [pow_one, pow_zero, mul_one, one_mul]; ring
  have h10 :
      ∫ ω, scaledJitteredNoise N ν (j + 1) ω ^ 1 * scaledJitteredNoise N ν j ω ^ 0 ∂P = 0 := by
    simpa using integral_scaledJitteredNoise_eq_zero hν hN hjN
  have h01 :
      ∫ ω, scaledJitteredNoise N ν (j + 1) ω ^ 0 * scaledJitteredNoise N ν j ω ^ 1 ∂P = 0 := by
    simpa using integral_scaledJitteredNoise_eq_zero hν hN (Nat.le_of_succ_le hjN)
  have h20 :
      ∫ ω, scaledJitteredNoise N ν (j + 1) ω ^ 2 * scaledJitteredNoise N ν j ω ^ 0 ∂P = c₁ := by
    simp only [pow_zero, mul_one, scaledJitteredNoise_apply, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, mul_pow, integral_const_mul,
      hν.integral_sq_noise hN (Nat.succ_pos j) hjN]
    field_simp
  have h30 :
      ∫ ω, scaledJitteredNoise N ν (j + 1) ω ^ 3 * scaledJitteredNoise N ν j ω ^ 0 ∂P = 0 := by
    simp only [pow_zero, mul_one, scaledJitteredNoise_apply, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, mul_pow, integral_const_mul,
      hν.integral_pow_three_noise_eq_zero hN (Nat.succ_pos j) hjN, mul_zero]
  have h11 :
      ∫ ω, scaledJitteredNoise N ν (j + 1) ω ^ 1 * scaledJitteredNoise N ν j ω ^ 1 ∂P = 0 := by
    by_cases hj0 : j = 0
    · subst hj0; simp
    · have hind := indepFun_scaledJitteredNoise_succ hν hN (Nat.pos_of_ne_zero hj0) hjN
      simp only [pow_one]
      rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
          (aemeasurable_scaledJitteredNoise hν hN hjN).aestronglyMeasurable
          (aemeasurable_scaledJitteredNoise hν hN (Nat.le_of_succ_le hjN)).aestronglyMeasurable,
        integral_scaledJitteredNoise_eq_zero hν hN hjN, zero_mul]
  have h21 :
      ∫ ω, scaledJitteredNoise N ν (j + 1) ω ^ 2 * scaledJitteredNoise N ν j ω ^ 1 ∂P = 0 := by
    by_cases hj0 : j = 0
    · subst hj0; simp
    · have hind : IndepFun (fun ω ↦ scaledJitteredNoise N ν (j + 1) ω ^ 2)
          (scaledJitteredNoise N ν j) P :=
        (indepFun_scaledJitteredNoise_succ hν hN (Nat.pos_of_ne_zero hj0) hjN).comp
          (measurable_id.pow_const 2) measurable_id
      simp only [pow_one]
      rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
          ((aemeasurable_scaledJitteredNoise hν hN hjN).pow_const 2).aestronglyMeasurable
          (aemeasurable_scaledJitteredNoise hν hN (Nat.le_of_succ_le hjN)).aestronglyMeasurable,
        integral_scaledJitteredNoise_eq_zero hν hN (Nat.le_of_succ_le hjN), mul_zero]
  rw [hexp]
  have hi01 := (integrable_const (((j : ℝ) + 1) ^ 2) (μ := P)).add
    ((hi 1 0).const_mul (((j : ℝ) + 1) ^ 2 + 2 * ((j : ℝ) + 1)))
  have hi02 := hi01.sub ((hi 0 1).const_mul (((j : ℝ) + 1) ^ 2))
  have hi03 := hi02.add ((hi 2 0).const_mul (2 * ((j : ℝ) + 1) + 1))
  have hi04 := hi03.sub ((hi 1 1).const_mul (2 * ((j : ℝ) + 1)))
  rw [integral_sub _ (hi 2 1), integral_add _ (hi 3 0),
    integral_sub _ ((hi 1 1).const_mul (2 * ((j : ℝ) + 1))),
    integral_add _ ((hi 2 0).const_mul (2 * ((j : ℝ) + 1) + 1)),
    integral_sub _ ((hi 0 1).const_mul (((j : ℝ) + 1) ^ 2)),
    integral_add (integrable_const _ (μ := P))
      ((hi 1 0).const_mul (((j : ℝ) + 1) ^ 2 + 2 * ((j : ℝ) + 1))),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, h10, h01, h20, h11, h30, h21] <;>
    [ring; exact hi01; exact hi02; exact hi03; exact hi04; exact hi04.add (hi 3 0)]

private lemma linear_telescoping_sum (m : ℕ) (x : ℕ → ℝ) (hx0 : x 0 = 0) :
    ∑ j ∈ Finset.range m,
      (((j : ℝ) + 1) ^ 2 * (x (j + 1) - x j) + 2 * ((j : ℝ) + 1) * x (j + 1)) =
      ((m : ℝ) ^ 2 + 2 * (m : ℝ)) * x m - ∑ k ∈ Finset.range (m - 1), x (k + 1) := by
  induction m with
  | zero => simp [hx0]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases n with _ | k
    · simp [hx0]; ring
    · rw [show k + 1 + 1 - 1 = k + 1 from rfl, show k + 1 - 1 = k from rfl,
        Finset.sum_range_succ]
      push_cast; ring

private lemma abs_bracket_rem_term_le {N j : ℕ} (hjN : j + 1 ≤ N) {x1 x0 : ℝ}
    (hx1 : |x1| ≤ 1 / 2) (hx0 : |x0| ≤ 1 / 2) :
    |2 * ((j : ℝ) + 1) * x1 * (x1 - x0) + x1 ^ 2 * (1 + x1 - x0)| ≤ 2 * (N : ℝ) := by
  have hdiff : |x1 - x0| ≤ 1 := (abs_sub x1 x0).trans (by linarith)
  have h1diff : |1 + x1 - x0| ≤ 2 := by
    rw [add_sub_assoc]
    have htri := abs_add_le (1 : ℝ) (x1 - x0)
    rw [abs_one] at htri; linarith
  have h1 : |2 * ((j : ℝ) + 1) * x1 * (x1 - x0)| ≤ (N : ℝ) := by
    have hjr : 2 * ((j : ℝ) + 1) ≤ 2 * (N : ℝ) := by gcongr; exact_mod_cast hjN
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    calc 2 * ((j : ℝ) + 1) * |x1| * |x1 - x0|
        ≤ (2 * (N : ℝ)) * (1 / 2) * 1 :=
          mul_le_mul (mul_le_mul hjr hx1 (abs_nonneg _) (by positivity)) hdiff
            (abs_nonneg _) (by positivity)
      _ = (N : ℝ) := by ring
  have h2 : |x1 ^ 2 * (1 + x1 - x0)| ≤ 1 / 2 := by
    rw [abs_mul, abs_pow]
    calc |x1| ^ 2 * |1 + x1 - x0| ≤ (1 / 2 : ℝ) ^ 2 * 2 :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx1 2) h1diff (abs_nonneg _) (by positivity)
      _ = 1 / 2 := by norm_num
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_pos j).trans_le hjN
  linarith [abs_add_le (2 * ((j : ℝ) + 1) * x1 * (x1 - x0)) (x1 ^ 2 * (1 + x1 - x0))]

/-- Almost-everywhere bound `|bracketStat m - (∑_{i < m} (i + 1)²) / N³| ≤ 4 / N` for
`1 ≤ N` and `m ≤ N`. -/
theorem ae_abs_bracketStat_sub_det_le (hν : IsJitteredNoise P ν c₁) {N m : ℕ} (hN : 1 ≤ N)
    (hm : m ≤ N) :
    ∀ᵐ ω ∂P,
      |bracketStat m (jitteredTime N · ν) ω -
        (∑ i ∈ Finset.range m, ((i : ℝ) + 1) ^ 2) / (N : ℝ) ^ 3| ≤ 4 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hX_ae : ∀ᵐ ω ∂P, ∀ j ≤ N, |scaledJitteredNoise N ν j ω| ≤ 1 / 2 := by
    have hall := (Filter.eventually_all_finset (Finset.Iic N)).2 fun j hj ↦
      ae_abs_scaledJitteredNoise_le hν hN (Finset.mem_Iic.mp hj)
    filter_upwards [hall] with ω hω j hj using hω j (Finset.mem_Iic.mpr hj)
  filter_upwards [ae_bracketStat_eq_scaled hν hN hm, hX_ae] with ω hbr hX
  rw [hbr, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (pow_pos hNpos 3)]
  have hsplit : ∀ j ∈ Finset.range m,
      ((j : ℝ) + 1 + scaledJitteredNoise N ν (j + 1) ω) ^ 2 *
          (1 + scaledJitteredNoise N ν (j + 1) ω - scaledJitteredNoise N ν j ω) -
        ((j : ℝ) + 1) ^ 2 =
      (((j : ℝ) + 1) ^ 2 * (scaledJitteredNoise N ν (j + 1) ω - scaledJitteredNoise N ν j ω) +
          2 * ((j : ℝ) + 1) * scaledJitteredNoise N ν (j + 1) ω) +
        (2 * ((j : ℝ) + 1) * scaledJitteredNoise N ν (j + 1) ω *
            (scaledJitteredNoise N ν (j + 1) ω - scaledJitteredNoise N ν j ω) +
          scaledJitteredNoise N ν (j + 1) ω ^ 2 *
            (1 + scaledJitteredNoise N ν (j + 1) ω - scaledJitteredNoise N ν j ω)) := by
    intro _ _; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
    linear_telescoping_sum m (fun j ↦ scaledJitteredNoise N ν j ω) (by simp)]
  have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlin1 : |((m : ℝ) ^ 2 + 2 * (m : ℝ)) * scaledJitteredNoise N ν m ω| ≤
      3 / 2 * (N : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc ((m : ℝ) ^ 2 + 2 * (m : ℝ)) * |scaledJitteredNoise N ν m ω|
        ≤ (3 * (N : ℝ) ^ 2) * (1 / 2) :=
          mul_le_mul (by nlinarith) (hX m hm) (abs_nonneg _) (by positivity)
      _ = 3 / 2 * (N : ℝ) ^ 2 := by ring
  have hlin2 : |∑ k ∈ Finset.range (m - 1), scaledJitteredNoise N ν (k + 1) ω| ≤
      1 / 2 * (N : ℝ) ^ 2 := by
    calc _ ≤ ∑ k ∈ Finset.range (m - 1), |scaledJitteredNoise N ν (k + 1) ω| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range (m - 1), (1 / 2 : ℝ) := Finset.sum_le_sum fun k hk ↦
          hX (k + 1) (by have := Finset.mem_range.mp hk; omega)
      _ = ((m - 1 : ℕ) : ℝ) * (1 / 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ 2 * (1 / 2) := by
          have hm1 : ((m - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (Nat.sub_le m 1).trans hm
          nlinarith
      _ = 1 / 2 * (N : ℝ) ^ 2 := by ring
  have hrem : |∑ j ∈ Finset.range m,
      (2 * ((j : ℝ) + 1) * scaledJitteredNoise N ν (j + 1) ω *
          (scaledJitteredNoise N ν (j + 1) ω - scaledJitteredNoise N ν j ω) +
        scaledJitteredNoise N ν (j + 1) ω ^ 2 *
          (1 + scaledJitteredNoise N ν (j + 1) ω - scaledJitteredNoise N ν j ω))| ≤
      2 * (N : ℝ) ^ 2 := by
    calc _ ≤ ∑ j ∈ Finset.range m,
          |2 * ((j : ℝ) + 1) * scaledJitteredNoise N ν (j + 1) ω *
              (scaledJitteredNoise N ν (j + 1) ω - scaledJitteredNoise N ν j ω) +
            scaledJitteredNoise N ν (j + 1) ω ^ 2 *
              (1 + scaledJitteredNoise N ν (j + 1) ω - scaledJitteredNoise N ν j ω)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range m, (2 * (N : ℝ)) := Finset.sum_le_sum fun j hj ↦ by
          have hjN : j + 1 ≤ N := (Finset.mem_range.mp hj).trans_le hm
          exact abs_bracket_rem_term_le hjN (hX (j + 1) hjN) (hX j (Nat.le_of_succ_le hjN))
      _ = (m : ℝ) * (2 * (N : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 2 * (N : ℝ) ^ 2 := by nlinarith
  have hnum_le : |((m : ℝ) ^ 2 + 2 * (m : ℝ)) * scaledJitteredNoise N ν m ω -
        ∑ k ∈ Finset.range (m - 1), scaledJitteredNoise N ν (k + 1) ω +
      ∑ j ∈ Finset.range m,
        (2 * ((j : ℝ) + 1) * scaledJitteredNoise N ν (j + 1) ω *
            (scaledJitteredNoise N ν (j + 1) ω - scaledJitteredNoise N ν j ω) +
          scaledJitteredNoise N ν (j + 1) ω ^ 2 *
            (1 + scaledJitteredNoise N ν (j + 1) ω - scaledJitteredNoise N ν j ω))| ≤
      4 * (N : ℝ) ^ 2 := by
    have htri := abs_add_le (((m : ℝ) ^ 2 + 2 * (m : ℝ)) * scaledJitteredNoise N ν m ω -
        ∑ k ∈ Finset.range (m - 1), scaledJitteredNoise N ν (k + 1) ω)
      (∑ j ∈ Finset.range m,
        (2 * ((j : ℝ) + 1) * scaledJitteredNoise N ν (j + 1) ω *
            (scaledJitteredNoise N ν (j + 1) ω - scaledJitteredNoise N ν j ω) +
          scaledJitteredNoise N ν (j + 1) ω ^ 2 *
            (1 + scaledJitteredNoise N ν (j + 1) ω - scaledJitteredNoise N ν j ω)))
    have hsub := abs_sub (((m : ℝ) ^ 2 + 2 * (m : ℝ)) * scaledJitteredNoise N ν m ω)
      (∑ k ∈ Finset.range (m - 1), scaledJitteredNoise N ν (k + 1) ω)
    linarith
  calc _ ≤ (4 * (N : ℝ) ^ 2) / (N : ℝ) ^ 3 := div_le_div_of_nonneg_right hnum_le (by positivity)
    _ = 4 / (N : ℝ) := by field_simp

/-- Almost-everywhere boundedness `0 ≤ bracketStat m (jitteredTime N · ν) ω ≤ 5` for
`1 ≤ N` and `m ≤ N`. -/
theorem ae_bracketStat_nonneg_le (hν : IsJitteredNoise P ν c₁) {N m : ℕ} (hN : 1 ≤ N)
    (hm : m ≤ N) :
    ∀ᵐ ω ∂P, 0 ≤ bracketStat m (jitteredTime N · ν) ω ∧
      bracketStat m (jitteredTime N · ν) ω ≤ 5 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdet_le : (∑ i ∈ Finset.range m, ((i : ℝ) + 1) ^ 2) / (N : ℝ) ^ 3 ≤ 1 := by
    rw [div_le_one (pow_pos hNpos 3)]
    calc ∑ i ∈ Finset.range m, ((i : ℝ) + 1) ^ 2
        ≤ ∑ _ ∈ Finset.range m, (N : ℝ) ^ 2 := Finset.sum_le_sum fun i hi ↦ by
          have hiN : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).trans_le hm
          nlinarith
      _ = (m : ℝ) * (N : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ 3 :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (sq_nonneg _)).trans_eq (by ring)
  filter_upwards [ae_monotone_jitteredGrid hν hm, ae_abs_bracketStat_sub_det_le hν hN hm]
    with ω hmono hdiff
  exact ⟨by rw [← stoppedIncBracket_jitteredGrid]; exact stoppedIncBracket_nonneg hmono,
    by have h4 : 4 / (N : ℝ) ≤ 4 := div_le_self (by norm_num) (by exact_mod_cast hN)
       linarith [(abs_le.mp hdiff).2]⟩

/-- Almost-everywhere measurability of `bracketStat m (jitteredTime N · ν)` for `m ≤ N`. -/
theorem aemeasurable_bracketStat_jittered (hν : IsJitteredNoise P ν c₁) {N m : ℕ}
    (hm : m ≤ N) :
    AEMeasurable (fun ω ↦ bracketStat m (jitteredTime N · ν) ω) P := by
  simp_rw [← stoppedIncBracket_jitteredGrid]
  exact aemeasurable_stoppedIncBracket
    (aemeasurable_jitteredGrid hν hm) (measurable_jitteredCoeff m)

/-- Integrability of `bracketStat m (jitteredTime N · ν)` for `1 ≤ N` and `m ≤ N`. -/
theorem integrable_bracketStat_jittered (hν : IsJitteredNoise P ν c₁) {N m : ℕ}
    (hN : 1 ≤ N) (hm : m ≤ N) :
    Integrable (fun ω ↦ bracketStat m (jitteredTime N · ν) ω) P := by
  have _ : IsProbabilityMeasure P := hν.isProbabilityMeasure
  refine Integrable.of_bound (aemeasurable_bracketStat_jittered hν hm).aestronglyMeasurable 5 ?_
  filter_upwards [ae_bracketStat_nonneg_le hν hN hm] with ω hω
  rw [Real.norm_of_nonneg hω.1]; exact hω.2

/-- Integrability of `bracketStat m (jitteredTime N · ν) ^ 2` for `1 ≤ N` and `m ≤ N`. -/
theorem integrable_sq_bracketStat_jittered (hν : IsJitteredNoise P ν c₁) {N m : ℕ}
    (hN : 1 ≤ N) (hm : m ≤ N) :
    Integrable (fun ω ↦ bracketStat m (jitteredTime N · ν) ω ^ 2) P := by
  have _ : IsProbabilityMeasure P := hν.isProbabilityMeasure
  refine Integrable.of_bound
    ((aemeasurable_bracketStat_jittered hν hm).pow_const 2).aestronglyMeasurable 25 ?_
  filter_upwards [ae_bracketStat_nonneg_le hν hN hm] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [hω.1, hω.2]

/-- Almost-everywhere bound `|bracketStat (m N) (jitteredTime N · ν) ω - 1 / 3| ≤ 5 / N` when
`m N = N - 1` or `m N = N`. -/
theorem ae_abs_bracketStat_sub_one_third_le (hν : IsJitteredNoise P ν c₁)
    {m : ℕ → ℕ} (hm : ∀ N, m N = N - 1 ∨ m N = N) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ ω ∂P, |bracketStat (m N) (jitteredTime N · ν) ω - 1 / 3| ≤ 5 / (N : ℝ) := by
  have hm_le : m N ≤ N := by rcases hm N with h | h <;> omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdet_sub :
      |(∑ i ∈ Finset.range (m N), ((i : ℝ) + 1) ^ 2) / (N : ℝ) ^ 3 - 1 / 3| ≤ 1 / (N : ℝ) := by
    have h6 := six_mul_sum_sq (m N)
    have hsum : (∑ i ∈ Finset.range (m N), ((i : ℝ) + 1) ^ 2) / (N : ℝ) ^ 3 - 1 / 3 =
        ((m N : ℝ) * ((m N : ℝ) + 1) * (2 * (m N : ℝ) + 1) - 2 * (N : ℝ) ^ 3) /
          (6 * (N : ℝ) ^ 3) := by
      have hNr : (N : ℝ) ≠ 0 := hNpos.ne'; field_simp; linarith
    rw [hsum, abs_div, abs_of_pos (by positivity : 0 < 6 * (N : ℝ) ^ 3)]
    have hnum_le :
        |(m N : ℝ) * ((m N : ℝ) + 1) * (2 * (m N : ℝ) + 1) - 2 * (N : ℝ) ^ 3| ≤
          6 * (N : ℝ) ^ 2 := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      rcases hm N with h_eq | h_eq
      · rw [h_eq, Nat.cast_sub hN, Nat.cast_one,
          show ((N : ℝ) - 1) * ((N : ℝ) - 1 + 1) * (2 * ((N : ℝ) - 1) + 1) - 2 * (N : ℝ) ^ 3 =
            -(3 * (N : ℝ) ^ 2 - (N : ℝ)) by ring,
          abs_neg, abs_of_nonneg (by nlinarith)]
        nlinarith
      · rw [h_eq, show (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) - 2 * (N : ℝ) ^ 3 =
            3 * (N : ℝ) ^ 2 + (N : ℝ) by ring, abs_of_nonneg (by positivity)]
        nlinarith
    calc _ ≤ (6 * (N : ℝ) ^ 2) / (6 * (N : ℝ) ^ 3) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = 1 / (N : ℝ) := by field_simp
  filter_upwards [ae_abs_bracketStat_sub_det_le hν hN hm_le] with ω hω
  calc |bracketStat (m N) (jitteredTime N · ν) ω - 1 / 3|
      ≤ |bracketStat (m N) (jitteredTime N · ν) ω -
          (∑ i ∈ Finset.range (m N), ((i : ℝ) + 1) ^ 2) / (N : ℝ) ^ 3| +
          |(∑ i ∈ Finset.range (m N), ((i : ℝ) + 1) ^ 2) / (N : ℝ) ^ 3 - 1 / 3| :=
        abs_sub_le _ _ _
    _ ≤ 4 / (N : ℝ) + 1 / (N : ℝ) := add_le_add hω hdet_sub
    _ = 5 / (N : ℝ) := by ring

/-- Almost-everywhere measurability of the least squares estimator `lse m` under jittered sampling
for `m ≤ N`. -/
theorem aemeasurable_lse_jittered
    (hW : IsBrownianReal W P) (hν : IsJitteredNoise P ν c₁) {N m : ℕ} (hm : m ≤ N) (a : ℝ) :
    AEMeasurable (fun ω ↦ lse m (jitteredTime N · ν) (regObs a W (jitteredTime N · ν)) ω) P := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hm0 : m = 0 := Nat.le_zero.mp hm; subst hm0
    have h0 : (fun ω ↦ lse 0 (jitteredTime 0 · ν) (regObs a W (jitteredTime 0 · ν)) ω) =
        fun _ ↦ 0 := by ext ω; simp [lse_def]
    rw [h0]; exact aemeasurable_const
  · obtain ⟨γW, hγ_meas, -, hγ_ae, -⟩ := exists_clean_brownian_continuousMap.{_, 0} hW
    have heval_aem (i : ℕ) (hiN : i ≤ N) :
        AEMeasurable (fun ω ↦ W (jitteredTime N i ν ω) ω) P := by
      refine (continuous_eval.measurable.comp_aemeasurable
        (hγ_meas.aemeasurable.prodMk (hν.aemeasurable_jitteredTime hN hiN))).congr ?_
      filter_upwards [hγ_ae] with ω hω; simp [hω]
    have hY_aem (i : ℕ) (hi : i ∈ Finset.range m) :
        AEMeasurable (regObs a W (jitteredTime N · ν) i) P := by
      have hiN : i + 1 ≤ N := (Finset.mem_range.mp hi).trans_le hm
      have hreg : regObs a W (jitteredTime N · ν) i = fun ω ↦
          a * (jitteredTime N (i + 1) ν ω : ℝ) +
            (W (jitteredTime N (i + 1) ν ω) ω - W (jitteredTime N i ν ω) ω) :=
        funext fun ω ↦ regObs_def a W (jitteredTime N · ν) i ω
      rw [hreg]
      exact ((NNReal.continuous_coe.measurable.comp_aemeasurable
        (hν.aemeasurable_jitteredTime hN hiN)).const_mul a).add
        ((heval_aem (i + 1) hiN).sub (heval_aem i (Nat.le_of_succ_le hiN)))
    simp_rw [lse_def]
    refine AEMeasurable.div (Finset.aemeasurable_fun_sum _ fun i hi ↦ ?_)
      (Finset.aemeasurable_fun_sum _ fun i hi ↦ ?_)
    · have hiN : i + 1 ≤ N := (Finset.mem_range.mp hi).trans_le hm
      exact (NNReal.continuous_coe.measurable.comp_aemeasurable
        (hν.aemeasurable_jitteredTime hN hiN)).mul (hY_aem i hi)
    · have hiN : i + 1 ≤ N := (Finset.mem_range.mp hi).trans_le hm
      exact (NNReal.continuous_coe.measurable.comp_aemeasurable
        (hν.aemeasurable_jitteredTime hN hiN)).pow_const 2

/-! ### 3. Step-integrand measurability and pointwise `L²([0, 1])` bound -/

private lemma exists_mem_Ioc_of_strictMonoOn {m : ℕ} {τ : ℕ → ℝ≥0}
    (hτ0 : τ 0 = 0) (hmono : StrictMonoOn τ (Set.Iic m)) {s : ℝ}
    (hs0 : 0 < s) (hsm : s ≤ (τ m : ℝ)) :
    ∃ i ∈ Finset.range m, (τ i : ℝ) < s ∧ s ≤ (τ (i + 1) : ℝ) := by
  induction m with
  | zero => simp [hτ0] at hsm; linarith
  | succ k ih =>
    by_cases hsk : s ≤ (τ k : ℝ)
    · obtain ⟨i, hi, his⟩ := ih (hmono.mono (Set.Iic_subset_Iic.mpr (Nat.le_succ k))) hsk
      exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)), his⟩
    · refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), not_le.mp hsk, hsm⟩

omit [MeasurableSpace Ω] in
private lemma stepIntegrand_eq_of_mem_Ioc {m : ℕ} {τ : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hmono : MonotoneOn (fun i ↦ τ i ω) (Set.Iic m)) {i₀ : ℕ} (hi₀ : i₀ ∈ Finset.range m)
    {s : ℝ} (hsi₀ : (τ i₀ ω : ℝ) < s ∧ s ≤ (τ (i₀ + 1) ω : ℝ)) :
    stepIntegrand m τ s ω = (τ (i₀ + 1) ω : ℝ) := by
  rw [stepIntegrand_def, Finset.sum_eq_single i₀ _ (fun h ↦ (h hi₀).elim), ite_eq_left hsi₀]
  intro j hj hne
  refine ite_eq_right fun hsj ↦ ?_
  rcases hne.lt_or_gt with hlt | hlt
  · have hle : (τ (j + 1) ω : ℝ) ≤ (τ i₀ ω : ℝ) := NNReal.coe_le_coe.mpr
      (hmono (Set.mem_Iic.mpr (Nat.succ_le_of_lt hlt |>.trans (Finset.mem_range.mp hi₀).le))
        (Set.mem_Iic.mpr (Finset.mem_range.mp hi₀).le) (Nat.succ_le_of_lt hlt))
    linarith [hsi₀.1, hsj.2]
  · have hle : (τ (i₀ + 1) ω : ℝ) ≤ (τ j ω : ℝ) := NNReal.coe_le_coe.mpr
      (hmono (Set.mem_Iic.mpr (Nat.succ_le_of_lt hlt |>.trans (Finset.mem_range.mp hj).le))
        (Set.mem_Iic.mpr (Finset.mem_range.mp hj).le) (Nat.succ_le_of_lt hlt))
    linarith [hsi₀.2, hsj.1]

/-- Almost-everywhere measurability of `ω ↦ ∫ s in Set.Icc 0 1, (stepIntegrand m ... s ω - s)²`
for `1 ≤ N` and `m ≤ N`. -/
theorem aemeasurable_integral_stepIntegrand_sub_sq
    (hν : IsJitteredNoise P ν c₁) {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) :
    AEStronglyMeasurable
      (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) 1, (stepIntegrand m (jitteredTime N · ν) s ω - s) ^ 2) P := by
  let τ' (i : ℕ) : Ω → ℝ≥0 :=
    if hi : i ≤ N then (hν.aemeasurable_jitteredTime hN hi).mk (jitteredTime N i ν) else 0
  have hτ'_meas (i : ℕ) : Measurable (τ' i) := by
    by_cases hi : i ≤ N
    · simp only [τ', hi, ↓reduceDIte]; exact (hν.aemeasurable_jitteredTime hN hi).measurable_mk
    · simp only [τ', hi, ↓reduceDIte]; exact measurable_const
  have hall : ∀ᵐ ω ∂P, ∀ i ∈ Finset.Iic N, jitteredTime N i ν ω = τ' i ω :=
    (Filter.eventually_all_finset (Finset.Iic N)).2 fun i hi ↦ by
      have hiN : i ≤ N := Finset.mem_Iic.mp hi
      filter_upwards [(hν.aemeasurable_jitteredTime hN hiN).ae_eq_mk] with ω hω
      simp [τ', hiN, hω]
  have hτ'_ae : ∀ᵐ ω ∂P, ∀ i ≤ N, jitteredTime N i ν ω = τ' i ω :=
    hall.mono fun ω hω i hi ↦ hω i (Finset.mem_Iic.mpr hi)
  let F : Ω × ℝ → ℝ := fun p ↦ (stepIntegrand m τ' p.2 p.1 - p.2) ^ 2
  have hF_meas : Measurable F := by
    refine ((Finset.measurable_sum _ fun i _ ↦ ?_).sub measurable_snd).pow_const 2
    have hset : MeasurableSet
        {p : Ω × ℝ | (τ' i p.1 : ℝ) < p.2 ∧ p.2 ≤ (τ' (i + 1) p.1 : ℝ)} :=
      (measurableSet_lt (NNReal.continuous_coe.measurable.comp ((hτ'_meas i).comp measurable_fst))
          measurable_snd).inter
        (measurableSet_le measurable_snd
          (NNReal.continuous_coe.measurable.comp ((hτ'_meas (i + 1)).comp measurable_fst)))
    exact Measurable.ite hset
      (NNReal.continuous_coe.measurable.comp ((hτ'_meas (i + 1)).comp measurable_fst))
      measurable_const
  have h_sm : StronglyMeasurable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) 1, F (ω, s)) :=
    hF_meas.stronglyMeasurable.integral_prod_right'
  refine h_sm.aestronglyMeasurable.congr ?_
  filter_upwards [hτ'_ae] with ω hω
  refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
  have hstep : stepIntegrand m τ' s ω = stepIntegrand m (jitteredTime N · ν) s ω := by
    simp only [stepIntegrand_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiN : i + 1 ≤ N := (Finset.mem_range.mp hi).trans_le hm
    rw [hω i (Nat.le_of_succ_le hiN), hω (i + 1) hiN]
  simp [F, hstep]

/-- Almost-everywhere `L²([0, 1])` bound `≤ 4 / N² + 2 / N` for `stepIntegrand (m N) - id` when
`2 ≤ N` and `m N = N - 1` or `m N = N`. -/
theorem ae_integral_stepIntegrand_sub_sq_le
    (hν : IsJitteredNoise P ν c₁) {m : ℕ → ℕ} (hm : ∀ N, m N = N - 1 ∨ m N = N)
    {N : ℕ} (hN2 : 2 ≤ N) :
    ∀ᵐ ω ∂P,
      ∫ s in Set.Icc (0 : ℝ) 1, (stepIntegrand (m N) (jitteredTime N · ν) s ω - s) ^ 2 ≤
        4 / (N : ℝ) ^ 2 + 2 / (N : ℝ) := by
  have hN : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm1 : 1 ≤ m N := by rcases hm N with h | h <;> omega
  have hmN : m N ≤ N := by rcases hm N with h | h <;> omega
  have hIcc_all : ∀ᵐ ω ∂P, ∀ i, 1 ≤ i → i ≤ N →
      ν N i ω ∈ Set.Icc (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ))) := by
    have hall := (Filter.eventually_all_finset (Finset.Icc 1 N)).2 fun i hi ↦
      hν.ae_mem_Icc hN (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
    filter_upwards [hall] with ω hω i hi1 hiN using hω i (Finset.mem_Icc.mpr ⟨hi1, hiN⟩)
  filter_upwards [hν.ae_strictMono_jitteredTime hN, hν.ae_forall_jitteredTime_coe hN, hIcc_all]
    with ω hstrict hcoe hIcc
  have hcoe' : ∀ i : ℕ, 1 ≤ i → i ≤ N →
      (jitteredTime N i ν ω : ℝ) = (i : ℝ) / N + ν N i ω := by
    intro i hi1 hiN; exact hcoe i hi1 hiN
  let τ : ℕ → ℝ≥0 := fun i ↦ jitteredTime N i ν ω
  have hmono : MonotoneOn τ (Set.Iic (m N)) :=
    (hstrict.mono (Set.Iic_subset_Iic.mpr hmN)).monotoneOn
  let a : ℝ := min 1 (τ (m N) : ℝ)
  let g : ℝ → ℝ := fun s ↦ 4 / (N : ℝ) ^ 2 + (Set.Ioc a 1).indicator (fun _ ↦ (1 : ℝ)) s
  have hstep_meas :
      Measurable (fun s ↦ (stepIntegrand (m N) (jitteredTime N · ν) s ω - s) ^ 2) := by
    refine ((Finset.measurable_sum _ fun i _ ↦ ?_).sub measurable_id).pow_const 2
    exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)) measurable_const measurable_const
  have hint_f : IntegrableOn
      (fun s ↦ (stepIntegrand (m N) (jitteredTime N · ν) s ω - s) ^ 2) (Set.Icc (0 : ℝ) 1) := by
    refine IntegrableOn.of_bound measure_Icc_lt_top hstep_meas.aestronglyMeasurable (25 / 4)
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
    have hbd_step : |stepIntegrand (m N) (jitteredTime N · ν) s ω| ≤ 3 / 2 := by
      by_cases hex : ∃ i ∈ Finset.range (m N), (τ i : ℝ) < s ∧ s ≤ (τ (i + 1) : ℝ)
      · obtain ⟨i₀, hi₀, hsi₀⟩ := hex
        rw [stepIntegrand_eq_of_mem_Ioc hmono hi₀ hsi₀]
        have hiN : i₀ + 1 ≤ N := (Finset.mem_range.mp hi₀).trans_le hmN
        rw [abs_of_nonneg (NNReal.coe_nonneg _),
          show (τ (i₀ + 1) : ℝ) = ((i₀ : ℝ) + 1) / N + ν N (i₀ + 1) ω by
            simpa [τ] using hcoe' (i₀ + 1) (Nat.succ_pos i₀) hiN]
        have h1 : ((i₀ : ℝ) + 1) / N ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hiN)
        have h2 : ν N (i₀ + 1) ω ≤ 1 / (2 * (N : ℝ)) := (hIcc (i₀ + 1) (Nat.succ_pos i₀) hiN).2
        have h3 : 1 / (2 * (N : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num)
          (by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN])
        linarith
      · push Not at hex
        rw [stepIntegrand_def, Finset.sum_eq_zero fun i hi ↦ ite_eq_right fun h ↦
          (hex i hi h.1).not_ge h.2, abs_zero]; norm_num
    have hsub : |stepIntegrand (m N) (jitteredTime N · ν) s ω - s| ≤ 5 / 2 :=
      (abs_sub _ _).trans (add_le_add hbd_step (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩) |>.trans_eq
        (by norm_num))
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    calc |stepIntegrand (m N) (jitteredTime N · ν) s ω - s| ^ 2 ≤ (5 / 2 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hsub 2
      _ = 25 / 4 := by norm_num
  have hind_int : IntegrableOn ((Set.Ioc a 1).indicator (fun _ ↦ (1 : ℝ))) (Set.Icc (0 : ℝ) 1) :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))).integrableOn
  have hint_g : IntegrableOn g (Set.Icc (0 : ℝ) 1) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add hind_int
  have hmono_pt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (stepIntegrand (m N) (jitteredTime N · ν) s ω - s) ^ 2 ≤ g s := by
    intro s hs
    by_cases hsa : s ≤ a
    · have hsτ : s ≤ (τ (m N) : ℝ) := hsa.trans (min_le_right _ _)
      have hs_not : s ∉ Set.Ioc a 1 := fun h ↦ not_lt.mpr hsa h.1
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · have hzero : stepIntegrand (m N) (jitteredTime N · ν) 0 ω = 0 := by
          rw [stepIntegrand_def]
          exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦
            absurd h.1 (not_lt.mpr (NNReal.coe_nonneg _))
        rw [hzero, sub_self, zero_pow two_ne_zero]
        dsimp only [g]; rw [Set.indicator_of_notMem hs_not, add_zero]; positivity
      · obtain ⟨i₀, hi₀, hsi₀⟩ := exists_mem_Ioc_of_strictMonoOn (jitteredTime_zero N ν ω)
          (hstrict.mono (Set.Iic_subset_Iic.mpr hmN)) hs0 hsτ
        rw [stepIntegrand_eq_of_mem_Ioc hmono hi₀ hsi₀]
        have hiN : i₀ + 1 ≤ N := (Finset.mem_range.mp hi₀).trans_le hmN
        have hstep_gap : (τ (i₀ + 1) : ℝ) - (τ i₀ : ℝ) ≤ 2 / (N : ℝ) := by
          rw [show (τ (i₀ + 1) : ℝ) = ((i₀ : ℝ) + 1) / N + ν N (i₀ + 1) ω by
            simpa [τ] using hcoe' (i₀ + 1) (Nat.succ_pos i₀) hiN]
          have h1 : ν N (i₀ + 1) ω ≤ 1 / (2 * (N : ℝ)) :=
            (hIcc (i₀ + 1) (Nat.succ_pos i₀) hiN).2
          by_cases hi0 : i₀ = 0
          · subst hi0; rw [show (τ 0 : ℝ) = 0 by simp [τ]]
            have := div_nonneg one_pos.le (mul_nonneg two_pos.le hNpos.le)
            linarith [show 2 / (N : ℝ) - (1 / (N : ℝ) + 1 / (2 * (N : ℝ))) =
              1 / (2 * (N : ℝ)) by ring]
          · have hi_pos : 1 ≤ i₀ := Nat.pos_of_ne_zero hi0
            rw [show (τ i₀ : ℝ) = (i₀ : ℝ) / N + ν N i₀ ω from
              hcoe' i₀ hi_pos (Nat.le_of_succ_le hiN)]
            have h2 : -(1 / (2 * (N : ℝ))) ≤ ν N i₀ ω :=
              (hIcc i₀ hi_pos (Nat.le_of_succ_le hiN)).1
            have halg : (((i₀ : ℝ) + 1) / N + 1 / (2 * (N : ℝ))) -
                ((i₀ : ℝ) / N - 1 / (2 * (N : ℝ))) = 2 / (N : ℝ) := by field_simp; ring
            linarith
        have hsq_le : ((τ (i₀ + 1) : ℝ) - s) ^ 2 ≤ 4 / (N : ℝ) ^ 2 := by
          calc ((τ (i₀ + 1) : ℝ) - s) ^ 2 ≤ (2 / (N : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (sub_nonneg.mpr hsi₀.2) (by linarith [hsi₀.1]) 2
            _ = 4 / (N : ℝ) ^ 2 := by ring
        dsimp only [g]; rw [Set.indicator_of_notMem hs_not, add_zero]; exact hsq_le
    · have hsa_lt : a < s := not_le.mp hsa
      have hτm_lt : (τ (m N) : ℝ) < s := by
        have : a = (τ (m N) : ℝ) := by
          by_cases hle : (τ (m N) : ℝ) ≤ 1
          · exact min_eq_right hle
          · exfalso; linarith [min_eq_left (not_le.mp hle).le, hs.2]
        rwa [← this]
      have hzero : stepIntegrand (m N) (jitteredTime N · ν) s ω = 0 := by
        rw [stepIntegrand_def]
        refine Finset.sum_eq_zero fun i hi ↦ ite_eq_right fun ⟨_, h2⟩ ↦ ?_
        have hle : (τ (i + 1) : ℝ) ≤ (τ (m N) : ℝ) := NNReal.coe_le_coe.mpr
          (hmono (Set.mem_Iic.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
            (Set.mem_Iic.mpr le_rfl) (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
        linarith
      have hs_mem : s ∈ Set.Ioc a 1 := ⟨hsa_lt, hs.2⟩
      rw [hzero, zero_sub, neg_sq]; dsimp only [g]; rw [Set.indicator_of_mem hs_mem]
      nlinarith [hs.1, hs.2, show 0 ≤ 4 / (N : ℝ) ^ 2 by positivity]
  have hind_vol : Integrable ((Set.Ioc a 1).indicator (fun _ ↦ (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne) (hC := by simp))
  have hτm_lo : 1 - 2 / (N : ℝ) ≤ a := by
    have hm_coe : (τ (m N) : ℝ) = (m N : ℝ) / N + ν N (m N) ω := by
      simpa [τ] using hcoe' (m N) hm1 hmN
    have hm_lb : (N : ℝ) - 1 ≤ (m N : ℝ) := by
      rcases hm N with h | h
      · rw [h, Nat.cast_sub hN, Nat.cast_one]
      · rw [h]; linarith
    have hν_lb : -(1 / (2 * (N : ℝ))) ≤ ν N (m N) ω := (hIcc (m N) hm1 hmN).1
    have hdiv : 1 - 1 / (N : ℝ) ≤ (m N : ℝ) / N := by
      rw [show (1 : ℝ) - 1 / (N : ℝ) = ((N : ℝ) - 1) / N by field_simp]
      exact div_le_div_of_nonneg_right hm_lb hNpos.le
    have hhalf : 1 / (2 * (N : ℝ)) ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hNpos (by linarith)
    have h2div : 2 / (N : ℝ) = 1 / (N : ℝ) + 1 / (N : ℝ) := by ring
    exact le_min (by linarith [show 0 < 2 / (N : ℝ) by positivity]) (by linarith)
  calc ∫ s in Set.Icc (0 : ℝ) 1, (stepIntegrand (m N) (jitteredTime N · ν) s ω - s) ^ 2
      ≤ ∫ s in Set.Icc (0 : ℝ) 1, g s :=
        setIntegral_mono_on hint_f hint_g measurableSet_Icc hmono_pt
    _ = (∫ _ in Set.Icc (0 : ℝ) 1, (4 / (N : ℝ) ^ 2)) +
          ∫ s in Set.Icc (0 : ℝ) 1, (Set.Ioc a 1).indicator (fun _ ↦ (1 : ℝ)) s :=
        integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne)) hind_int
    _ ≤ 4 / (N : ℝ) ^ 2 + ∫ s : ℝ, (Set.Ioc a 1).indicator (fun _ ↦ (1 : ℝ)) s :=
        add_le_add (by simp) (integral_mono_measure Measure.restrict_le_self
          (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hind_vol)
    _ ≤ 4 / (N : ℝ) ^ 2 + 2 / (N : ℝ) := by
        rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Ioc_of_le (min_le_left _ _)]
        linarith

end Papers.arxiv_2012_08966

end
