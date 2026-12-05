module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jalal Arabneydi and Amir G. Aghdam,
   "A Certainty Equivalence Result in Team-Optimal Control of Mean-Field Coupled Markov Chains",
   arXiv:2012.01020 (v1), https://arxiv.org/abs/2012.01020v1. Original paper copyright (c) 2020
   Jalal Arabneydi and Amir G. Aghdam, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2012_01020.Model

import Mathlib.Probability.Moments.Variance

/-!
# Concentration Bounds, Mean-Field Representation, and One-Step Lipschitz Error

Formalization of Section III (Lemmas 2–5) of Jalal Arabneydi and Amir G. Aghdam,
*"A Certainty Equivalence Result in Team-Optimal Control of Mean-Field Coupled Markov Chains"*
(`arXiv:2012.01020v1`), together with the repaired mean-field transition representation and
explicit counterexamples for Lemma 3.

## Main declarations

- **Lemma 2 & finite product-law concentration**:
  `integral_abs_le_sqrt_div_two_mul_sq_add`,
  `integral_sq_empiricalDist_sub_le`,
  `integral_sq_empiricalDist_sub_le_one_div`,
  `integral_abs_empiricalDist_sub_le`,
  `integral_abs_empiricalDist_sub_le_one_div_sqrt`,
  `isBigO_integral_abs_empiricalDist_sub`,
  `sum_prod_abs_empiricalDist_sub_le`,
  `sum_prod_norm_empiricalDist_sub_le`,
  `MeanFieldModel.IsPopulationRealization.integral_norm_initMeanField_sub_le`.
- **Lemma 3 (`barF`), counterexamples, and repaired representations**:
  `MeanFieldModel.barF`, `xorCounterexampleModel`,
  `isMeanFieldLipschitz_xorCounterexampleModel`,
  `not_ae_eq_barF_xorCounterexample`,
  `not_identDistrib_barF_xorCounterexample`,
  `not_exists_ae_eq_fn_meanField_noise_xorCounterexample`,
  `MeanFieldModel.mfsMeanFieldPath_succ_eq_jointSum`,
  `MeanFieldModel.tildeF`,
  `MeanFieldModel.tildeF_mem_empiricalSimplex`,
  `MeanFieldModel.IsPopulationRealization.integral_mfsMeanFieldPath_succ_eq_tildeF`.
- **Lemma 4 (literal for `barF` and repaired for true next mean-field)**:
  `MeanFieldModel.IsPopulationRealization.integral_norm_barF_sub_hatF_le`,
  `MeanFieldModel.IsPopulationRealization.integral_norm_barF_sub_hatF_le_div_sqrt`,
  `MeanFieldModel.isBigO_integral_norm_barF_sub_hatF`,
  `MeanFieldModel.sum_transProb_norm_empiricalDist_sub_hatF_le`,
  `MeanFieldModel.IsPopulationRealization.integral_norm_mfsMeanFieldPath_succ_sub_hatF_le`.
- **Lemma 5 (one-step Lipschitz deviation bound)**:
  `MeanFieldModel.sum_transProb_norm_empiricalDist_sub_hatF_z_le`,
  `MeanFieldModel.IsPopulationRealization.integral_norm_decentralizedMeanFieldPath_succ_sub_le`,
  `MeanFieldModel.isBigO_sub_lipschitz_nextMeanField`.

## Source correspondence

- `\eqref{eq:inequality-useful}`: `integral_abs_le_sqrt_div_two_mul_sq_add`.
- `\eqref{eq:square-1-n}`: `integral_sq_empiricalDist_sub_le`,
  `integral_sq_empiricalDist_sub_le_one_div`.
- : `integral_abs_empiricalDist_sub_le`,
  `integral_abs_empiricalDist_sub_le_one_div_sqrt`, `isBigO_integral_abs_empiricalDist_sub`.
- `\eqref{eq:def-bar-f}` and : `MeanFieldModel.barF`,
  `MeanFieldModel.mfsMeanFieldPath_succ_eq_jointSum`, `MeanFieldModel.tildeF`,
  `MeanFieldModel.IsPopulationRealization.integral_mfsMeanFieldPath_succ_eq_tildeF`.
- :
  `MeanFieldModel.IsPopulationRealization.integral_norm_barF_sub_hatF_le`,
  `MeanFieldModel.isBigO_integral_norm_barF_sub_hatF`,
  `MeanFieldModel.sum_transProb_norm_empiricalDist_sub_hatF_le`,
  `MeanFieldModel.IsPopulationRealization.integral_norm_mfsMeanFieldPath_succ_sub_hatF_le`.
- :
  `MeanFieldModel.sum_transProb_norm_empiricalDist_sub_hatF_z_le`,
  `MeanFieldModel.IsPopulationRealization.integral_norm_decentralizedMeanFieldPath_succ_sub_le`,
  `MeanFieldModel.isBigO_sub_lipschitz_nextMeanField`.

## Formalization Notes

In `arXiv:2012.01020v1`, Lemma 3 defines
`\bar{f}_t(m_t, \gamma_t, \mathbf{w}_t)` via the product `m_t(x) * empiricalDist w_t w` and
asserts `m_{t+1} = \bar{f}_t(m_t, \gamma_t, \mathbf{w}_t)` almost surely. That equality fails
because `m_{t+1}` depends on the joint empirical distribution of `(x^i_t, w^i_t)` rather than
the product of marginals. On the 2-agent XOR model `xorCounterexampleModel` (which satisfies all
standing hypotheses and `IsMeanFieldLipschitz`), `m_1` and `\bar{f}_0(m_0, \gamma_0, \mathbf{w}_0)`
disagree almost surely (`not_ae_eq_barF_xorCounterexample`), have different second moments
(`not_identDistrib_barF_xorCounterexample`), and no function of `(m_0, \gamma_0, \mathbf{w}_0)`
can recover `m_1` almost surely (`not_exists_ae_eq_fn_meanField_noise_xorCounterexample`). The
repaired representations replace `\bar{f}_t` by the joint state-noise empirical sum
(`mfsMeanFieldPath_succ_eq_jointSum`) and the canonical permutation-invariant representative
`tildeF` (`integral_mfsMeanFieldPath_succ_eq_tildeF`).
-/

@[expose] public section

open MeasureTheory PaperLib
open scoped Asymptotics ENNReal ProbabilityTheory

namespace Papers.arxiv_2012_01020

/-! ### Auxiliary Scalar Inequality and Finite-Type Integration Helpers -/

private lemma abs_le_sqrt_div_two_mul_sq_add {c : ℝ} (hc : 0 < c) (a : ℝ) :
    |a| ≤ Real.sqrt c / 2 * a ^ 2 + 1 / (2 * Real.sqrt c) := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have h0 : 0 ≤ (Real.sqrt c * |a| - 1) ^ 2 := sq_nonneg _
  have h1 : 2 * Real.sqrt c * |a| ≤ c * a ^ 2 + 1 := by
    nlinarith [Real.sq_sqrt hc.le, sq_abs a]
  have h2 : 2 * Real.sqrt c * |a| ≤
      2 * Real.sqrt c * (Real.sqrt c / 2 * a ^ 2 + 1 / (2 * Real.sqrt c)) := by
    calc 2 * Real.sqrt c * |a|
        ≤ c * a ^ 2 + 1 := h1
      _ = 2 * Real.sqrt c * (Real.sqrt c / 2 * a ^ 2 + 1 / (2 * Real.sqrt c)) := by
          have hne : Real.sqrt c ≠ 0 := hsc.ne'
          field_simp
          rw [Real.sq_sqrt hc.le]
          ring
  exact le_of_mul_le_mul_left h2 (by positivity)

private lemma integrable_comp_fintype {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Finite α] (f : Ω → α)
    (hf : ∀ a : α, MeasurableSet {ω | f ω = a}) (φ : α → ℝ) :
    Integrable (fun ω ↦ φ (f ω)) P := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hEq : (fun ω ↦ φ (f ω)) =
      fun ω ↦ ∑ a : α, ({ω' | f ω' = a}).indicator (fun _ ↦ φ a) ω := by
    ext ω; simp [Set.indicator_apply]
  rw [hEq]
  exact integrable_finsetSum _ fun a _ ↦ (integrable_const (μ := P) (φ a)).indicator (hf a)

private lemma integral_comp_fintype {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype α] (f : Ω → α)
    (hf : ∀ a : α, MeasurableSet {ω | f ω = a}) (φ : α → ℝ) :
    ∫ ω, φ (f ω) ∂P = ∑ a : α, P.real {ω | f ω = a} * φ a := by
  classical
  have hEq : (fun ω ↦ φ (f ω)) =
      fun ω ↦ ∑ a : α, ({ω' | f ω' = a}).indicator (fun _ ↦ φ a) ω := by
    ext ω; simp [Set.indicator_apply]
  rw [hEq, integral_finsetSum _ fun a _ ↦ (integrable_const (φ a)).indicator (hf a)]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [integral_indicator_const (φ a) (hf a), smul_eq_mul]

private lemma indicator_singleton_one_apply {X : Type*} [DecidableEq X] (x y : X) :
    ({x} : Set X).indicator (1 : X → ℝ) y = if y = x then 1 else 0 := by
  by_cases h : y = x <;> simp [h]

/-! ### Lemma 2: $L^1$ and $L^2$ Empirical Frequency Concentration for i.i.d. Samples -/

/-- Fundamental AM-GM expectation inequality `\eqref{eq:inequality-useful}`:
$\mathbb{E}[|b|] \le \frac{\sqrt{c}}{2} \mathbb{E}[b^2] + \frac{1}{2\sqrt{c}}$ for any
square-integrable real random variable `b` and `0 < c`. -/
theorem integral_abs_le_sqrt_div_two_mul_sq_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {b : Ω → ℝ} (hb : MemLp b 2 P)
    {c : ℝ} (hc : 0 < c) :
    ∫ ω, |b ω| ∂P ≤ Real.sqrt c / 2 * (∫ ω, (b ω) ^ 2 ∂P) + 1 / (2 * Real.sqrt c) := by
  have hint1 : Integrable (fun ω ↦ |b ω|) P := by
    simpa only [Real.norm_eq_abs] using (hb.integrable one_le_two).norm
  have hint2 : Integrable (fun ω ↦ Real.sqrt c / 2 * (b ω) ^ 2 + 1 / (2 * Real.sqrt c)) P :=
    ((hb.integrable_sq).const_mul (Real.sqrt c / 2)).add (integrable_const _)
  calc ∫ ω, |b ω| ∂P
      ≤ ∫ ω, (Real.sqrt c / 2 * (b ω) ^ 2 + 1 / (2 * Real.sqrt c)) ∂P :=
        integral_mono hint1 hint2 fun ω ↦ abs_le_sqrt_div_two_mul_sq_add hc (b ω)
    _ = Real.sqrt c / 2 * (∫ ω, (b ω) ^ 2 ∂P) + 1 / (2 * Real.sqrt c) := by
        rw [integral_add ((hb.integrable_sq).const_mul _) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Sharp `1 / (4 * n)` mean-square empirical frequency concentration bound for `n > 0`
independent identically distributed samples `W_rv` with common law `p` (`\eqref{eq:square-1-n}`). -/
theorem integral_sq_empiricalDist_sub_le {Ω W : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace W] [MeasurableSingletonClass W]
    {n : ℕ} (hn : 0 < n) (W_rv : Fin n → Ω → W) (hMeas : ∀ i, Measurable (W_rv i))
    (hIndep : ProbabilityTheory.iIndepFun W_rv P) {p : W → ℝ}
    (hp : ∀ i w, P.real {ω | W_rv i ω = w} = p w) (w : W) :
    ∫ ω, (empiricalDist (fun i ↦ W_rv i ω) w - p w) ^ 2 ∂P ≤ 1 / (4 * (n : ℝ)) := by
  let ind : W → ℝ := ({w} : Set W).indicator (1 : W → ℝ)
  have hind_meas : Measurable ind := measurable_const.indicator (measurableSet_singleton w)
  let X : Fin n → Ω → ℝ := fun i ω ↦ ind (W_rv i ω)
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ hind_meas.comp (hMeas i)
  have hX_memLp : ∀ i, MemLp (X i) 2 P := fun i ↦
    MemLp.of_bound (hX_meas i).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp only [X, ind]
      by_cases hω : W_rv i ω ∈ ({w} : Set W) <;> simp [hω])
  have hX_int : ∀ i, ∫ ω, X i ω ∂P = p w := fun i ↦ by
    have hEq : X i = (W_rv i ⁻¹' {w}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases hω : W_rv i ω = w <;> simp [X, ind, hω]
    rw [hEq, integral_indicator_const 1 ((hMeas i) (measurableSet_singleton w)), smul_eq_mul,
      mul_one]
    exact hp i w
  have hX_indep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (X i) (X j) P :=
    fun _ _ hij ↦ (hIndep.indepFun hij).comp hind_meas hind_meas
  let S : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω
  have hS_meas : Measurable S :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hX_meas i)
  have hS_int : ∫ ω, S ω ∂P = p w := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only [S]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hX_memLp i).integrable one_le_two]
    simp_rw [hX_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  have hEmp : (fun ω ↦ (empiricalDist (fun i ↦ W_rv i ω) w - p w) ^ 2) =
      fun ω ↦ (S ω - ∫ ω', S ω' ∂P) ^ 2 := by
    ext ω; rw [hS_int, empiricalDist_apply]
  have hS_sum : S = fun ω ↦ (n : ℝ)⁻¹ * (∑ i : Fin n, X i) ω := by
    ext ω; simp [S, Finset.sum_apply]
  rw [hEmp, ← ProbabilityTheory.variance_eq_integral hS_meas.aemeasurable, hS_sum,
    ProbabilityTheory.variance_const_mul, ProbabilityTheory.IndepFun.variance_sum
      (fun i _ ↦ hX_memLp i) (fun _ _ _ _ hij ↦ hX_indep hij)]
  have hvar_le : ∀ i, ProbabilityTheory.variance (X i) P ≤ 1 / 4 := fun i ↦ by
    have hbd : ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_of_all P fun ω ↦ by
      dsimp only [X, ind]
      by_cases hω : W_rv i ω ∈ ({w} : Set W) <;> simp [hω]
    have hpop := ProbabilityTheory.variance_le_sq_of_bounded hbd (hX_meas i).aemeasurable
    norm_num at hpop; exact hpop
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ProbabilityTheory.variance (X i) P
      ≤ (n : ℝ)⁻¹ ^ 2 * ∑ _i : Fin n, (1 / 4 : ℝ) := by
        gcongr with i; exact hvar_le i
    _ = 1 / (4 * (n : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- Corollary of `integral_sq_empiricalDist_sub_le` matching the `1 / n` bound in
`\eqref{eq:square-1-n}`. -/
theorem integral_sq_empiricalDist_sub_le_one_div {Ω W : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace W] [MeasurableSingletonClass W]
    {n : ℕ} (hn : 0 < n) (W_rv : Fin n → Ω → W) (hMeas : ∀ i, Measurable (W_rv i))
    (hIndep : ProbabilityTheory.iIndepFun W_rv P) {p : W → ℝ}
    (hp : ∀ i w, P.real {ω | W_rv i ω = w} = p w) (w : W) :
    ∫ ω, (empiricalDist (fun i ↦ W_rv i ω) w - p w) ^ 2 ∂P ≤ 1 / (n : ℝ) :=
  (integral_sq_empiricalDist_sub_le hn W_rv hMeas hIndep hp w).trans <| by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [one_div_le_one_div (by positivity) hn0]
    linarith

/-- Sharp `1 / (2 * √n)` `L¹` empirical frequency concentration bound for `n > 0` i.i.d.
samples. -/
theorem integral_abs_empiricalDist_sub_le {Ω W : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace W] [MeasurableSingletonClass W]
    {n : ℕ} (hn : 0 < n) (W_rv : Fin n → Ω → W) (hMeas : ∀ i, Measurable (W_rv i))
    (hIndep : ProbabilityTheory.iIndepFun W_rv P) {p : W → ℝ}
    (hp : ∀ i w, P.real {ω | W_rv i ω = w} = p w) (w : W) :
    ∫ ω, |empiricalDist (fun i ↦ W_rv i ω) w - p w| ∂P ≤ 1 / (2 * Real.sqrt n) := by
  let b : Ω → ℝ := fun ω ↦ empiricalDist (fun i ↦ W_rv i ω) w - p w
  have hb_meas : Measurable b := by
    have hE : Measurable fun ω ↦ empiricalDist (fun i ↦ W_rv i ω) w := by
      simp_rw [empiricalDist_apply]
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_const.indicator (measurableSet_singleton w)).comp (hMeas i))
    exact hE.sub measurable_const
  have hp_mem : p w ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hp ⟨0, hn⟩ w]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hb_memLp : MemLp b 2 P :=
    MemLp.of_bound hb_meas.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have h0 := empiricalDist_nonneg (fun i ↦ W_rv i ω) w
      have h1 := empiricalDist_le_one (fun i ↦ W_rv i ω) w
      exact ⟨by linarith [hp_mem.2], by linarith [hp_mem.1]⟩)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := integral_abs_le_sqrt_div_two_mul_sq_add hb_memLp (c := 4 * (n : ℝ)) (by positivity)
  have h2 := integral_sq_empiricalDist_sub_le hn W_rv hMeas hIndep hp w
  have hsqrt4 : Real.sqrt (4 * (n : ℝ)) = 2 * Real.sqrt n := by
    rw [show (4 : ℝ) * n = 2 ^ 2 * n by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
  have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  calc ∫ ω, |b ω| ∂P
      ≤ Real.sqrt (4 * (n : ℝ)) / 2 * ∫ ω, b ω ^ 2 ∂P + 1 / (2 * Real.sqrt (4 * (n : ℝ))) := h1
    _ ≤ Real.sqrt (4 * (n : ℝ)) / 2 * (1 / (4 * (n : ℝ))) + 1 / (2 * Real.sqrt (4 * (n : ℝ))) := by
        gcongr
    _ = 1 / (2 * Real.sqrt n) := by
        rw [hsqrt4]
        field_simp
        rw [Real.sq_sqrt hn0.le]
        ring

/-- Corollary of `integral_abs_empiricalDist_sub_le` with bound `1 / √n`. -/
theorem integral_abs_empiricalDist_sub_le_one_div_sqrt {Ω W : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace W] [MeasurableSingletonClass W]
    {n : ℕ} (hn : 0 < n) (W_rv : Fin n → Ω → W) (hMeas : ∀ i, Measurable (W_rv i))
    (hIndep : ProbabilityTheory.iIndepFun W_rv P) {p : W → ℝ}
    (hp : ∀ i w, P.real {ω | W_rv i ω = w} = p w) (w : W) :
    ∫ ω, |empiricalDist (fun i ↦ W_rv i ω) w - p w| ∂P ≤ 1 / Real.sqrt n :=
  (integral_abs_empiricalDist_sub_le hn W_rv hMeas hIndep hp w).trans <| by
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    exact one_div_le_one_div_of_le hsn (by linarith)

/-- Asymptotic `O(1 / √n)` formulation of  along any sequence of
probability spaces and i.i.d. families with common PMF `p`. -/
theorem isBigO_integral_abs_empiricalDist_sub {W : Type*} [MeasurableSpace W]
    [MeasurableSingletonClass W] {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    (W_rv : ∀ k, Fin k → Ω k → W) (hMeas : ∀ k i, Measurable (W_rv k i))
    (hIndep : ∀ k, ProbabilityTheory.iIndepFun (W_rv k) (P k)) {p : W → ℝ}
    (hp : ∀ k i w, (P k).real {ω | W_rv k i ω = w} = p w) (w : W) :
    (fun n : ℕ ↦ ∫ ω, |empiricalDist (fun i ↦ W_rv n i ω) w - p w| ∂(P n))
      =O[Filter.atTop] (fun n : ℕ ↦ 1 / Real.sqrt n) := by
  refine Asymptotics.IsBigO.of_bound (1 / 2 : ℝ) ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  have hnonneg : 0 ≤ ∫ ω, |empiricalDist (fun i ↦ W_rv n i ω) w - p w| ∂(P n) :=
    integral_nonneg fun _ ↦ abs_nonneg _
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  have hbd := integral_abs_empiricalDist_sub_le hn (W_rv n) (hMeas n) (hIndep n) (hp n) w
  calc ∫ ω, |empiricalDist (fun i ↦ W_rv n i ω) w - p w| ∂(P n)
      ≤ 1 / (2 * Real.sqrt n) := hbd
    _ = (1 / 2 : ℝ) * (1 / Real.sqrt n) := by ring

/-- Pure finite-product-distribution `L¹` empirical frequency concentration: for independent
non-identically distributed finite-state draws with laws `q i`, the expected absolute deviation of
`empiricalDist ys y` from `qAvg y = n⁻¹ ∑ i, q i y` is at most `1 / (2 * √n)`. -/
theorem sum_prod_abs_empiricalDist_sub_le {X : Type*} [Fintype X] {n : ℕ} (hn : 0 < n)
    {q : Fin n → X → ℝ} (hq_nonneg : ∀ i y, 0 ≤ q i y) (hq_sum : ∀ i, ∑ y : X, q i y = 1)
    (y : X) :
    ∑ ys : Fin n → X, (∏ i : Fin n, q i (ys i)) *
        |empiricalDist ys y - (n : ℝ)⁻¹ * ∑ i : Fin n, q i y| ≤
      1 / (2 * Real.sqrt n) := by
  classical
  let ind : X → ℝ := ({y} : Set X).indicator (1 : X → ℝ)
  let d : Fin n → X → ℝ := fun i x ↦ ind x - q i y
  have hind_mul : ∀ i : Fin n, ∑ x : X, q i x * ind x = q i y := fun i ↦ by
    rw [Finset.sum_eq_single y]
    · simp [ind]
    · intro x _ hxy; simp [ind, hxy]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have hd_mean : ∀ i : Fin n, ∑ x : X, q i x * d i x = 0 := fun i ↦ by
    simp only [d, mul_sub, Finset.sum_sub_distrib, hind_mul i, ← Finset.sum_mul, hq_sum i,
      one_mul, sub_self]
  have hd_sq : ∀ i : Fin n, ∑ x : X, q i x * d i x ^ 2 ≤ 1 / 4 := fun i ↦ by
    have hterm : ∀ x : X, q i x * d i x ^ 2 =
        q i x * ind x - 2 * q i y * (q i x * ind x) + q i y ^ 2 * q i x := fun x ↦ by
      have hind_sq : ind x ^ 2 = ind x := by
        by_cases hx : x = y <;> simp [ind, hx]
      dsimp only [d]
      calc q i x * (ind x - q i y) ^ 2
          = q i x * (ind x ^ 2 - 2 * q i y * ind x + q i y ^ 2) := by ring
        _ = q i x * ind x - 2 * q i y * (q i x * ind x) + q i y ^ 2 * q i x := by
            rw [hind_sq]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hind_mul i, hq_sum i]
    linarith [sq_nonneg (q i y - 1 / 2)]
  have hcross : ∀ i j : Fin n, i ≠ j →
      ∑ ys : Fin n → X, (∏ k : Fin n, q k (ys k)) * (d i (ys i) * d j (ys j)) = 0 := by
    intro i j hij
    let w : Fin n → X → ℝ := fun k x ↦
      if k = i then q k x * d i x else if k = j then q k x * d j x else q k x
    have hprod_eq : ∀ ys : Fin n → X,
        (∏ k : Fin n, q k (ys k)) * (d i (ys i) * d j (ys j)) = ∏ k : Fin n, w k (ys k) := by
      intro ys
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ q k (ys k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ q k (ys k))
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ w k (ys k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ w k (ys k))
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hi_w : w i (ys i) = q i (ys i) * d i (ys i) := by simp [w]
      have hj_w : w j (ys j) = q j (ys j) * d j (ys j) := by simp [w, hij.symm]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, q k (ys k) =
          ∏ k ∈ (Finset.univ.erase i).erase j, w k (ys k) :=
        Finset.prod_congr rfl fun k hk ↦ by
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [w, hki, hkj]
      rw [hi_w, hj_w, ← hrest]; ring
    simp_rw [hprod_eq, ← Fintype.prod_sum w]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [w, hd_mean i])
  have hdiag : ∀ i : Fin n,
      ∑ ys : Fin n → X, (∏ k : Fin n, q k (ys k)) * (d i (ys i) * d i (ys i)) ≤ 1 / 4 := by
    intro i
    let w : Fin n → X → ℝ := fun k x ↦ if k = i then q k x * d i x ^ 2 else q k x
    have hprod_eq : ∀ ys : Fin n → X,
        (∏ k : Fin n, q k (ys k)) * (d i (ys i) * d i (ys i)) = ∏ k : Fin n, w k (ys k) := by
      intro ys
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ q k (ys k)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ w k (ys k)) (Finset.mem_univ i)]
      have hi_w : w i (ys i) = q i (ys i) * d i (ys i) ^ 2 := by simp [w]
      have hrest : ∏ k ∈ Finset.univ.erase i, q k (ys k) =
          ∏ k ∈ Finset.univ.erase i, w k (ys k) :=
        Finset.prod_congr rfl fun k hk ↦ by simp [w, (Finset.mem_erase.mp hk).1]
      rw [hi_w, ← hrest]; ring
    simp_rw [hprod_eq, ← Fintype.prod_sum w]
    rw [Finset.prod_eq_single i]
    · simpa [w] using hd_sq i
    · intro k _ hki; simp [w, hki, hq_sum k]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsq_exp : ∀ ys : Fin n → X,
      (empiricalDist ys y - (n : ℝ)⁻¹ * ∑ i : Fin n, q i y) ^ 2 =
        (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, d i (ys i) * d j (ys j) := fun ys ↦ by
    have hsub : empiricalDist ys y - (n : ℝ)⁻¹ * ∑ i : Fin n, q i y =
        (n : ℝ)⁻¹ * ∑ i : Fin n, d i (ys i) := by
      rw [empiricalDist_apply, ← mul_sub, ← Finset.sum_sub_distrib]
    rw [hsub, mul_pow, sq (∑ i : Fin n, d i (ys i)), Finset.sum_mul_sum]
  have hsq_bound : ∑ ys : Fin n → X, (∏ i : Fin n, q i (ys i)) *
      (empiricalDist ys y - (n : ℝ)⁻¹ * ∑ i : Fin n, q i y) ^ 2 ≤ 1 / (4 * (n : ℝ)) := by
    have hsum_swap :
        ∑ ys : Fin n → X, (∏ k : Fin n, q k (ys k)) *
            ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, d i (ys i) * d j (ys j)) =
          (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ∑ ys : Fin n → X,
            (∏ k : Fin n, q k (ys k)) * (d i (ys i) * d j (ys j)) := by
      simp_rw [mul_left_comm _ ((n : ℝ)⁻¹ ^ 2)]
      rw [← Finset.mul_sum]
      congr 1
      calc ∑ ys : Fin n → X, (∏ k : Fin n, q k (ys k)) *
              ∑ i : Fin n, ∑ j : Fin n, d i (ys i) * d j (ys j)
          = ∑ ys : Fin n → X, ∑ i : Fin n, ∑ j : Fin n,
              (∏ k : Fin n, q k (ys k)) * (d i (ys i) * d j (ys j)) := by
            refine Finset.sum_congr rfl fun ys _ ↦ ?_
            simp_rw [Finset.mul_sum]
        _ = ∑ i : Fin n, ∑ ys : Fin n → X, ∑ j : Fin n,
              (∏ k : Fin n, q k (ys k)) * (d i (ys i) * d j (ys j)) := Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ ys : Fin n → X,
              (∏ k : Fin n, q k (ys k)) * (d i (ys i) * d j (ys j)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    simp_rw [hsq_exp, hsum_swap]
    have hdouble : ∑ i : Fin n, ∑ j : Fin n,
        ∑ ys : Fin n → X, (∏ k : Fin n, q k (ys k)) * (d i (ys i) * d j (ys j)) ≤
          (n : ℝ) * (1 / 4) := by
      calc ∑ i : Fin n, ∑ j : Fin n,
            ∑ ys : Fin n → X, (∏ k : Fin n, q k (ys k)) * (d i (ys i) * d j (ys j))
          = ∑ i : Fin n, ∑ ys : Fin n → X,
              (∏ k : Fin n, q k (ys k)) * (d i (ys i) * d i (ys i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact Finset.sum_eq_single i (fun j _ hji ↦ hcross i j hji.symm)
              (fun hi ↦ absurd (Finset.mem_univ i) hi)
        _ ≤ ∑ _i : Fin n, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ hdiag i
        _ = (n : ℝ) * (1 / 4) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          ∑ ys : Fin n → X, (∏ k : Fin n, q k (ys k)) * (d i (ys i) * d j (ys j))
        ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * (1 / 4)) := by gcongr
      _ = 1 / (4 * (n : ℝ)) := by field_simp
  have hsum_prob : ∑ ys : Fin n → X, ∏ i : Fin n, q i (ys i) = 1 := by
    rw [← Fintype.prod_sum q]; simp [hq_sum]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt4 : Real.sqrt (4 * (n : ℝ)) = 2 * Real.sqrt n := by
    rw [show (4 : ℝ) * n = 2 ^ 2 * n by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
  calc ∑ ys : Fin n → X, (∏ i : Fin n, q i (ys i)) *
          |empiricalDist ys y - (n : ℝ)⁻¹ * ∑ i : Fin n, q i y|
      ≤ ∑ ys : Fin n → X, (∏ i : Fin n, q i (ys i)) *
          (Real.sqrt (4 * (n : ℝ)) / 2 *
            (empiricalDist ys y - (n : ℝ)⁻¹ * ∑ i : Fin n, q i y) ^ 2 +
            1 / (2 * Real.sqrt (4 * (n : ℝ)))) := by
        refine Finset.sum_le_sum fun ys _ ↦ mul_le_mul_of_nonneg_left
          (abs_le_sqrt_div_two_mul_sq_add (c := 4 * (n : ℝ)) (by positivity) _)
          (Finset.prod_nonneg fun i _ ↦ hq_nonneg i (ys i))
    _ = Real.sqrt (4 * (n : ℝ)) / 2 * (∑ ys : Fin n → X, (∏ i : Fin n, q i (ys i)) *
          (empiricalDist ys y - (n : ℝ)⁻¹ * ∑ i : Fin n, q i y) ^ 2) +
          1 / (2 * Real.sqrt (4 * (n : ℝ))) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc,
          mul_comm (∏ i : Fin n, q i _) (Real.sqrt (4 * (n : ℝ)) / 2), mul_assoc,
          ← Finset.mul_sum, ← Finset.sum_mul, hsum_prob, one_mul]
    _ ≤ Real.sqrt (4 * (n : ℝ)) / 2 * (1 / (4 * (n : ℝ))) + 1 / (2 * Real.sqrt (4 * (n : ℝ))) := by
        gcongr
    _ = 1 / (2 * Real.sqrt n) := by
        rw [hsqrt4]
        have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
        field_simp
        rw [Real.sq_sqrt hn0.le]
        ring

/-- Sup-norm finite-product-distribution empirical concentration: under independent laws `q i`,
the expected sup-norm error of `empiricalDist ys` around `qAvg = fun y ↦ n⁻¹ ∑ i, q i y` is at
most `|X| / (2 * √n)`. -/
theorem sum_prod_norm_empiricalDist_sub_le {X : Type*} [Fintype X] {n : ℕ} (hn : 0 < n)
    {q : Fin n → X → ℝ} (hq_nonneg : ∀ i y, 0 ≤ q i y) (hq_sum : ∀ i, ∑ y : X, q i y = 1) :
    ∑ ys : Fin n → X, (∏ i : Fin n, q i (ys i)) *
        ‖empiricalDist ys - fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, q i y‖ ≤
      (Fintype.card X : ℝ) / (2 * Real.sqrt n) := by
  let qAvg : X → ℝ := fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, q i y
  have hnorm_le : ∀ ys : Fin n → X,
      ‖empiricalDist ys - qAvg‖ ≤ ∑ y : X, |empiricalDist ys y - qAvg y| := fun ys ↦ by
    rw [pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun y' _ ↦ abs_nonneg (empiricalDist ys y' - qAvg y'))]
    intro y
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact Finset.single_le_sum (fun y' _ ↦ abs_nonneg (empiricalDist ys y' - qAvg y'))
      (Finset.mem_univ y)
  calc ∑ ys : Fin n → X, (∏ i : Fin n, q i (ys i)) * ‖empiricalDist ys - qAvg‖
      ≤ ∑ ys : Fin n → X, (∏ i : Fin n, q i (ys i)) * ∑ y : X, |empiricalDist ys y - qAvg y| :=
        Finset.sum_le_sum fun ys _ ↦
          mul_le_mul_of_nonneg_left (hnorm_le ys) (Finset.prod_nonneg fun i _ ↦ hq_nonneg i (ys i))
    _ = ∑ y : X, ∑ ys : Fin n → X, (∏ i : Fin n, q i (ys i)) * |empiricalDist ys y - qAvg y| := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ _y : X, 1 / (2 * Real.sqrt n) :=
        Finset.sum_le_sum fun y _ ↦ sum_prod_abs_empiricalDist_sub_le hn hq_nonneg hq_sum y
    _ = (Fintype.card X : ℝ) / (2 * Real.sqrt n) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Initial empirical mean-field concentration for any population realization of `M` (`n > 0`):
$\mathbb{E}[\|m_1 - \mathbb{P}(x_1)\|_\infty] \le |\mathcal{X}| / (2\sqrt{n})$. -/
theorem MeanFieldModel.IsPopulationRealization.integral_norm_initMeanField_sub_le
    {X U W : Type*} [Fintype X] [Fintype U] [MeasurableSpace W] {T : ℕ}
    {M : MeanFieldModel X U W T} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (hn : 0 < n) :
    ∫ ω, ‖empiricalDist (xInit ω) - M.initLaw‖ ∂P ≤
      (Fintype.card X : ℝ) / (2 * Real.sqrt n) := by
  have hP : IsProbabilityMeasure P := hReal.isProbabilityMeasure
  rw [integral_comp_fintype xInit hReal.measurableSet_xInit_eq
    (fun xs ↦ ‖empiricalDist xs - M.initLaw‖)]
  simp_rw [hReal.measureReal_xInit_eq]
  have hAvg : (fun y : X ↦ (n : ℝ)⁻¹ * ∑ _i : Fin n, M.initLaw y) = M.initLaw := by
    ext y
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn0]
  have hbd := sum_prod_norm_empiricalDist_sub_le hn (q := fun _ ↦ M.initLaw)
    (fun _ ↦ M.initLaw_nonneg) (fun _ ↦ M.sum_initLaw)
  rwa [hAvg] at hbd

/-! ### Lemma 3: `barF`, Genuine 2-Agent Counterexamples, and Repaired Representations -/

section Lemma3

variable {X U W : Type*} [Fintype X] [Fintype U] [MeasurableSpace W] {T : ℕ}

/-- Candidate empirical-noise transition operator $\bar{f}_t(m, \gamma, \mathbf{w})$ from
`\eqref{eq:def-bar-f}`:
$$\bar{f}_t(m, \gamma, \mathbf{w})(y) =
  \sum_{x \in \mathcal{X}} \sum_{w \in \mathcal{W}}
    \mathbf{1}(f_t(x, \gamma(x), m, w) = y) \, m(x) \,
    \frac{1}{n} \sum_{i=1}^n \mathbf{1}(w^i = w).$$ -/
noncomputable def MeanFieldModel.barF [Fintype W] (M : MeanFieldModel X U W T) {n : ℕ}
    (t : Fin T) (m : X → ℝ) (γ : X → U) (ws : Fin n → W) (y : X) : ℝ :=
  ∑ x : X, ∑ w : W, ({y} : Set X).indicator 1 (M.step t x (γ x) w m) * m x * empiricalDist ws w

lemma MeanFieldModel.barF_def [Fintype W] (M : MeanFieldModel X U W T) {n : ℕ}
    (t : Fin T) (m : X → ℝ) (γ : X → U) (ws : Fin n → W) :
    M.barF t m γ ws = fun y ↦
      ∑ x : X, ∑ w : W,
        ({y} : Set X).indicator 1 (M.step t x (γ x) w m) * m x * empiricalDist ws w := rfl

@[simp]
lemma MeanFieldModel.barF_apply [Fintype W] (M : MeanFieldModel X U W T) {n : ℕ}
    (t : Fin T) (m : X → ℝ) (γ : X → U) (ws : Fin n → W) (y : X) :
    M.barF t m γ ws y =
      ∑ x : X, ∑ w : W,
        ({y} : Set X).indicator 1 (M.step t x (γ x) w m) * m x * empiricalDist ws w := rfl

end Lemma3

/-- 2-agent XOR model on `X = Fin 2`, `U = Unit`, `W = Fin 2`, `T = 1`, with uniform initial state
and uniform noise, `step _ x _ w _ = x + w`, and zero cost. Satisfies every standing assumption
and `IsMeanFieldLipschitz`, yet refutes Lemma 3. -/
noncomputable def xorCounterexampleModel : MeanFieldModel (Fin 2) Unit (Fin 2) 1 where
  step := fun _ x _ w _ ↦ x + w
  cost := fun _ _ _ _ ↦ 0
  initLaw := fun _ ↦ 1 / 2
  noiseLaw := fun _ ↦ TauCeti.Probability.empiricalMeasureOfFintype (id : Fin 2 → Fin 2)
  measurableSet_step_eq := fun _ _ _ _ _ ↦ by trivial
  cost_nonneg := fun _ _ _ _ ↦ le_rfl
  initLaw_nonneg := fun _ ↦ by norm_num
  sum_initLaw := by norm_num [Fin.sum_univ_two]

private lemma xorCounterexampleModel_noise_singleton (w : Fin 2) :
    (xorCounterexampleModel.noiseLaw 0 : Measure (Fin 2)) {w} = (2 : ℝ≥0∞)⁻¹ := by
  change (TauCeti.Probability.empiricalMeasureOfFintype (id : Fin 2 → Fin 2) :
    Measure (Fin 2)) {w} = _
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton w),
    Fintype.card_fin, Fin.sum_univ_two]
  fin_cases w <;> simp

/-- `xorCounterexampleModel` satisfies `IsMeanFieldLipschitz`. -/
theorem isMeanFieldLipschitz_xorCounterexampleModel :
    xorCounterexampleModel.IsMeanFieldLipschitz := by
  rw [MeanFieldModel.isMeanFieldLipschitz_def]
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, ?_, ?_⟩
  · intro t y x u z₁ _ z₂ _
    have htr : xorCounterexampleModel.transProb t y x u z₁ =
        xorCounterexampleModel.transProb t y x u z₂ := by
      simp only [MeanFieldModel.transProb_def]; rfl
    rw [htr, sub_self, abs_zero]
    exact mul_nonneg zero_le_one (norm_nonneg _)
  · intro t x u z₁ _ z₂ _
    have hc : ∀ z, xorCounterexampleModel.cost t x u z = 0 := fun _ ↦ rfl
    rw [hc z₁, hc z₂, sub_self, abs_zero]
    exact mul_nonneg zero_le_one (norm_nonneg _)

private lemma xorCounterexample_atom_measure (xs ws : Fin 2 → Fin 2) :
    xorCounterexampleModel.canonicalMeasure 2
        ({ω | canonicalInit ω = xs} ∩
          ⋂ t : Fin 1, ⋂ i : Fin 2, {ω | canonicalNoise t ω i ∈ ({ws i} : Set (Fin 2))}) =
      ENNReal.ofReal (1 / 16 : ℝ) := by
  have hCan := xorCounterexampleModel.isPopulationRealization_canonical 2
  rw [hCan.measure_cylinder xs (fun _ _ ↦ measurableSet_singleton _)]
  have hinit : ENNReal.ofReal (∏ i : Fin 2, xorCounterexampleModel.initLaw (xs i)) =
      ENNReal.ofReal (1 / 4 : ℝ) := by
    have h : (∏ i : Fin 2, xorCounterexampleModel.initLaw (xs i)) = 1 / 4 := by
      rw [Fin.prod_univ_two]
      change (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4; norm_num
    rw [h]
  have hnoise : (∏ t : Fin 1, ∏ i : Fin 2,
      (xorCounterexampleModel.noiseLaw t : Measure (Fin 2)) {ws i}) =
      ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [Fin.prod_univ_one, Fin.prod_univ_two, xorCounterexampleModel_noise_singleton (ws 0),
      xorCounterexampleModel_noise_singleton (ws 1),
      show (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((1 / 2 : ℝ) * (1 / 2 : ℝ)) by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos zero_lt_two]; simp]
    norm_num
  rw [hinit, hnoise, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma xorCounterexample_singleton_ne_zero (xs ws : Fin 2 → Fin 2) :
    xorCounterexampleModel.canonicalMeasure 2
        {(⟨xs, fun _ ↦ ws⟩ : CanonicalSampleSpace (Fin 2) (Fin 2) 2 1)} ≠ 0 := by
  have hset : {(⟨xs, fun _ ↦ ws⟩ : CanonicalSampleSpace (Fin 2) (Fin 2) 2 1)} =
      {ω | canonicalInit ω = xs} ∩
        ⋂ t : Fin 1, ⋂ i : Fin 2, {ω | canonicalNoise t ω i ∈ ({ws i} : Set (Fin 2))} := by
    ext ω
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
      canonicalInit_apply, canonicalNoise_apply, CanonicalSampleSpace.ext_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun t i ↦ by rw [h2]⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, funext fun t ↦ ?_⟩⟩
    fin_cases t; exact funext fun i ↦ h2 0 i
  rw [hset, xorCounterexample_atom_measure]
  simp

private lemma xorCounterexample_empirical_half :
    empiricalDist ![ (0 : Fin 2), 1 ] = fun _ ↦ (1 / 2 : ℝ) := by
  classical
  ext x; rw [empiricalDist_apply, Fin.sum_univ_two]
  fin_cases x <;> simp

private lemma xorCounterexample_empirical_half_swap :
    empiricalDist ![ (1 : Fin 2), 0 ] = fun _ ↦ (1 / 2 : ℝ) := by
  classical
  ext x; rw [empiricalDist_apply, Fin.sum_univ_two]
  fin_cases x <;> simp

/-- Counterexample 1 to Lemma 3: on the 2-agent canonical
space of `xorCounterexampleModel`, `m_1` and `\bar{f}_0(m_0, \gamma_0, \mathbf{w}_0)` are not
almost surely equal. -/
theorem not_ae_eq_barF_xorCounterexample :
    let P := xorCounterexampleModel.canonicalMeasure 2
    let mPath := fun ω ↦ xorCounterexampleModel.decentralizedMeanFieldPath
      (fun _ _ ↦ ()) (canonicalInit ω) (fun t ↦ canonicalNoise t ω)
    ¬ ((fun ω ↦ mPath ω 1) =ᵐ[P]
        (fun ω ↦ xorCounterexampleModel.barF 0 (mPath ω 0) (fun _ ↦ ()) (canonicalNoise 0 ω))) := by
  classical
  intro P mPath hae
  let ωA : CanonicalSampleSpace (Fin 2) (Fin 2) 2 1 := ⟨![0, 1], fun _ ↦ ![0, 1]⟩
  have hωA_mem : ωA ∈ {ω | mPath ω 1 ≠
      xorCounterexampleModel.barF 0 (mPath ω 0) (fun _ ↦ ()) (canonicalNoise 0 ω)} := by
    intro heq
    have hm0 : mPath ωA 0 = fun _ ↦ (1 / 2 : ℝ) := by
      simp only [mPath, MeanFieldModel.decentralizedMeanFieldPath_apply,
        MeanFieldModel.decentralizedStatePath_def]
      change empiricalDist (xorCounterexampleModel.mfsStatePath _ _ _ (0 : Fin 1).castSucc) = _
      simp [ωA, xorCounterexample_empirical_half]
    have hm1 : mPath ωA 1 0 = 1 := by
      simp only [mPath, MeanFieldModel.decentralizedMeanFieldPath_apply,
        MeanFieldModel.decentralizedStatePath_def]
      change empiricalDist (xorCounterexampleModel.mfsStatePath _ _ _ (0 : Fin 1).succ) 0 = 1
      rw [MeanFieldModel.mfsStatePath_succ, empiricalDist_apply, Fin.sum_univ_two]
      simp [ωA, xorCounterexampleModel]; norm_num
    have hbar : xorCounterexampleModel.barF 0 (mPath ωA 0) (fun _ ↦ ())
        (canonicalNoise 0 ωA) 0 = 1 / 2 := by
      rw [hm0, MeanFieldModel.barF_apply]
      simp [ωA, canonicalNoise_apply, xorCounterexample_empirical_half, Fin.sum_univ_two,
        xorCounterexampleModel]
      norm_num
    have h0 := congr_fun heq 0
    linarith
  have hnull : P {ω | mPath ω 1 ≠
      xorCounterexampleModel.barF 0 (mPath ω 0) (fun _ ↦ ()) (canonicalNoise 0 ω)} = 0 :=
    ae_iff.mp hae
  have hzero : P {ωA} = 0 :=
    le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hωA_mem)).trans hnull.le) zero_le
  exact xorCounterexample_singleton_ne_zero ![0, 1] ![0, 1] hzero

/-- Counterexample 2 to Lemma 3: `m_1` and
`\bar{f}_0(m_0, \gamma_0, \mathbf{w}_0)` do not even have the same distribution on
`xorCounterexampleModel` (their second moments at coordinate `0` differ: `3 / 8 ≠ 5 / 16`). -/
theorem not_identDistrib_barF_xorCounterexample :
    let P := xorCounterexampleModel.canonicalMeasure 2
    let mPath := fun ω ↦ xorCounterexampleModel.decentralizedMeanFieldPath
      (fun _ _ ↦ ()) (canonicalInit ω) (fun t ↦ canonicalNoise t ω)
    ∫ ω, (mPath ω 1 0) ^ 2 ∂P ≠
      ∫ ω, (xorCounterexampleModel.barF 0 (mPath ω 0) (fun _ ↦ ())
        (canonicalNoise 0 ω) 0) ^ 2 ∂P := by
  classical
  intro P mPath
  have hCan := xorCounterexampleModel.isPopulationRealization_canonical 2
  have hP : IsProbabilityMeasure P := hCan.isProbabilityMeasure
  let proj : CanonicalSampleSpace (Fin 2) (Fin 2) 2 1 → (Fin 2 → Fin 2) × (Fin 2 → Fin 2) :=
    fun ω ↦ (canonicalInit ω, canonicalNoise 0 ω)
  have hproj_meas : ∀ p : (Fin 2 → Fin 2) × (Fin 2 → Fin 2), MeasurableSet {ω | proj ω = p} :=
    fun ⟨xs, ws⟩ ↦ by
      have hset : {ω | proj ω = (xs, ws)} = {ω | canonicalInit ω = xs} ∩
          ⋂ t : Fin 1, ⋂ i : Fin 2, {ω | canonicalNoise t ω i ∈ ({ws i} : Set (Fin 2))} := by
        ext ω
        simp only [proj, Set.mem_ofPred_eq, Prod.ext_iff, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_singleton_iff]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun t i ↦ by fin_cases t; exact congr_fun h2 i⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, funext fun i ↦ h2 0 i⟩⟩
      rw [hset]
      exact (hCan.measurableSet_xInit_eq xs).inter (MeasurableSet.iInter fun t ↦
        MeasurableSet.iInter fun i ↦ hCan.measurable_noise t i (measurableSet_singleton _))
  have hproj_prob : ∀ p : (Fin 2 → Fin 2) × (Fin 2 → Fin 2),
      P.real {ω | proj ω = p} = (1 / 16 : ℝ) := fun ⟨xs, ws⟩ ↦ by
    have hset : {ω | proj ω = (xs, ws)} = {ω | canonicalInit ω = xs} ∩
        ⋂ t : Fin 1, ⋂ i : Fin 2, {ω | canonicalNoise t ω i ∈ ({ws i} : Set (Fin 2))} := by
      ext ω
      simp only [proj, Set.mem_ofPred_eq, Prod.ext_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun t i ↦ by fin_cases t; exact congr_fun h2 i⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, funext fun i ↦ h2 0 i⟩⟩
    rw [Measure.real, hset, xorCounterexample_atom_measure, ENNReal.toReal_ofReal (by norm_num)]
  let φ₁ : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) → ℝ := fun ⟨xs, ws⟩ ↦
    (empiricalDist (fun i : Fin 2 ↦ xs i + ws i) 0) ^ 2
  let φ₂ : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) → ℝ := fun ⟨xs, ws⟩ ↦
    (xorCounterexampleModel.barF 0 (empiricalDist xs) (fun _ ↦ ()) ws 0) ^ 2
  have hLHS : (fun ω ↦ (mPath ω 1 0) ^ 2) = fun ω ↦ φ₁ (proj ω) := by
    ext ω
    simp only [mPath, MeanFieldModel.decentralizedMeanFieldPath_apply,
      MeanFieldModel.decentralizedStatePath_def, φ₁, proj]
    change (empiricalDist (xorCounterexampleModel.mfsStatePath _ _ _ (0 : Fin 1).succ) 0) ^ 2 = _
    rw [MeanFieldModel.mfsStatePath_succ]
    simp [xorCounterexampleModel]
  have hRHS : (fun ω ↦ (xorCounterexampleModel.barF 0 (mPath ω 0) (fun _ ↦ ())
      (canonicalNoise 0 ω) 0) ^ 2) = fun ω ↦ φ₂ (proj ω) := by
    ext ω
    simp only [mPath, MeanFieldModel.decentralizedMeanFieldPath_apply,
      MeanFieldModel.decentralizedStatePath_def, φ₂, proj]
    change (xorCounterexampleModel.barF 0
      (empiricalDist (xorCounterexampleModel.mfsStatePath _ _ _ (0 : Fin 1).castSucc)) _ _ 0) ^ 2 =
      _
    simp
  rw [hLHS, hRHS, integral_comp_fintype proj hproj_meas φ₁,
    integral_comp_fintype proj hproj_meas φ₂]
  simp_rw [hproj_prob]
  let e2 : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun xs ↦ (xs 0, xs 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun xs ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsum_eq : ∀ f : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) → ℝ,
      ∑ p : (Fin 2 → Fin 2) × (Fin 2 → Fin 2), (1 / 16 : ℝ) * f p =
        (1 / 16 : ℝ) * ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
          f (![a, b], ![c, d]) := fun f ↦ by
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    congr 1
    rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
    rfl
  rw [hsum_eq φ₁, hsum_eq φ₂]
  simp only [φ₁, φ₂, MeanFieldModel.barF_apply, empiricalDist_apply, xorCounterexampleModel,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    indicator_singleton_one_apply]
  norm_num

/-- Counterexample 3 (impossibility) to Lemma 3: there exists no
function `F(m_0, \gamma_0, \mathbf{w}_0)` at all that equals `m_1` almost surely on
`xorCounterexampleModel`. -/
theorem not_exists_ae_eq_fn_meanField_noise_xorCounterexample :
    let P := xorCounterexampleModel.canonicalMeasure 2
    let mPath := fun ω ↦ xorCounterexampleModel.decentralizedMeanFieldPath
      (fun _ _ ↦ ()) (canonicalInit ω) (fun t ↦ canonicalNoise t ω)
    ¬ ∃ F : (Fin 2 → ℝ) → (Fin 2 → Unit) → (Fin 2 → Fin 2) → (Fin 2 → ℝ),
      (fun ω ↦ mPath ω 1) =ᵐ[P] (fun ω ↦ F (mPath ω 0) (fun _ ↦ ()) (canonicalNoise 0 ω)) := by
  classical
  intro P mPath ⟨F, hF⟩
  let ωA : CanonicalSampleSpace (Fin 2) (Fin 2) 2 1 := ⟨![0, 1], fun _ ↦ ![0, 1]⟩
  let ωB : CanonicalSampleSpace (Fin 2) (Fin 2) 2 1 := ⟨![1, 0], fun _ ↦ ![0, 1]⟩
  let N : Set (CanonicalSampleSpace (Fin 2) (Fin 2) 2 1) :=
    {ω | mPath ω 1 ≠ F (mPath ω 0) (fun _ ↦ ()) (canonicalNoise 0 ω)}
  have hN : P N = 0 := ae_iff.mp hF
  have hωA : ωA ∉ N := fun hmem ↦ xorCounterexample_singleton_ne_zero ![0, 1] ![0, 1]
    (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hmem)).trans hN.le) zero_le)
  have hωB : ωB ∉ N := fun hmem ↦ xorCounterexample_singleton_ne_zero ![1, 0] ![0, 1]
    (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hmem)).trans hN.le) zero_le)
  have hAeq : mPath ωA 1 = F (mPath ωA 0) (fun _ ↦ ()) (canonicalNoise 0 ωA) := not_not.mp hωA
  have hBeq : mPath ωB 1 = F (mPath ωB 0) (fun _ ↦ ()) (canonicalNoise 0 ωB) := not_not.mp hωB
  have hm0_eq : mPath ωA 0 = mPath ωB 0 := by
    simp only [mPath, MeanFieldModel.decentralizedMeanFieldPath_apply,
      MeanFieldModel.decentralizedStatePath_def]
    change empiricalDist (xorCounterexampleModel.mfsStatePath _ _ _ (0 : Fin 1).castSucc) =
      empiricalDist (xorCounterexampleModel.mfsStatePath _ _ _ (0 : Fin 1).castSucc)
    simp [ωA, ωB, xorCounterexample_empirical_half, xorCounterexample_empirical_half_swap]
  have hw0_eq : canonicalNoise 0 ωA = canonicalNoise 0 ωB := rfl
  have hm1_eq : mPath ωA 1 = mPath ωB 1 := by rw [hAeq, hBeq, hm0_eq, hw0_eq]
  have hmA1 : mPath ωA 1 0 = 1 := by
    simp only [mPath, MeanFieldModel.decentralizedMeanFieldPath_apply,
      MeanFieldModel.decentralizedStatePath_def]
    change empiricalDist (xorCounterexampleModel.mfsStatePath _ _ _ (0 : Fin 1).succ) 0 = 1
    rw [MeanFieldModel.mfsStatePath_succ, empiricalDist_apply, Fin.sum_univ_two]
    simp [ωA, xorCounterexampleModel]; norm_num
  have hmB1 : mPath ωB 1 0 = 0 := by
    simp only [mPath, MeanFieldModel.decentralizedMeanFieldPath_apply,
      MeanFieldModel.decentralizedStatePath_def]
    change empiricalDist (xorCounterexampleModel.mfsStatePath _ _ _ (0 : Fin 1).succ) 0 = 0
    rw [MeanFieldModel.mfsStatePath_succ, empiricalDist_apply, Fin.sum_univ_two]
    simp [ωB, xorCounterexampleModel]
  have h01 := congr_fun hm1_eq 0
  linarith

section RepairedLemma3

variable {X U W : Type*} [Fintype X] [Fintype U] [MeasurableSpace W] {T : ℕ}

/-- Pathwise repaired Lemma 3: on finite noise spaces, the
next mean-field `m_{t+1}` equals the sum over `(x, w)` of `1(f_t(x, g_t(x, m_t), w, m_t) = y)`
weighted by the **joint** state-noise empirical distribution
`n⁻¹ ∑ i, 1((x^i_t, w^i_t) = (x, w))`. -/
theorem MeanFieldModel.mfsMeanFieldPath_succ_eq_jointSum [Fintype W]
    (M : MeanFieldModel X U W T) {n : ℕ} (g : MFSStrategy X U T)
    (xInit : Fin n → X) (wSeq : Fin T → Fin n → W) (t : Fin T) (y : X) :
    let xs := M.mfsStatePath g xInit wSeq t.castSucc
    let m := empiricalDist xs
    M.mfsMeanFieldPath g xInit wSeq t.succ y =
      ∑ x : X, ∑ w : W, ({y} : Set X).indicator 1 (M.step t x (g t x m) w m) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ({(x, w)} : Set (X × W)).indicator 1 (xs i, wSeq t i)) := by
  classical
  dsimp only
  rw [MeanFieldModel.mfsMeanFieldPath_apply, MeanFieldModel.mfsStatePath_succ, empiricalDist_apply]
  have hinner : ∀ i : Fin n,
      ∑ x : X, ∑ w : W,
        ({y} : Set X).indicator (1 : X → ℝ)
          (M.step t x (g t x (empiricalDist (M.mfsStatePath g xInit wSeq t.castSucc))) w
            (empiricalDist (M.mfsStatePath g xInit wSeq t.castSucc))) *
          ({(x, w)} : Set (X × W)).indicator (1 : X × W → ℝ)
            (M.mfsStatePath g xInit wSeq t.castSucc i, wSeq t i) =
        ({y} : Set X).indicator (1 : X → ℝ)
          (M.step t (M.mfsStatePath g xInit wSeq t.castSucc i)
            (g t (M.mfsStatePath g xInit wSeq t.castSucc i)
              (empiricalDist (M.mfsStatePath g xInit wSeq t.castSucc)))
            (wSeq t i) (empiricalDist (M.mfsStatePath g xInit wSeq t.castSucc))) := fun i ↦ by
    rw [Finset.sum_eq_single (M.mfsStatePath g xInit wSeq t.castSucc i)]
    · rw [Finset.sum_eq_single (wSeq t i)]
      · simp
      · intro w _ hne; simp [hne.symm]
      · intro hw; exact absurd (Finset.mem_univ (wSeq t i)) hw
    · intro x _ hne
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      simp [hne.symm]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  let xs := M.mfsStatePath g xInit wSeq t.castSucc
  let m := empiricalDist xs
  have hrhs :
      ∑ x : X, ∑ w : W, ({y} : Set X).indicator (1 : X → ℝ) (M.step t x (g t x m) w m) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ({(x, w)} : Set (X × W)).indicator 1 (xs i, wSeq t i)) =
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∑ x : X, ∑ w : W, ({y} : Set X).indicator (1 : X → ℝ) (M.step t x (g t x m) w m) *
            ({(x, w)} : Set (X × W)).indicator 1 (xs i, wSeq t i) := by
    simp_rw [mul_left_comm _ (n : ℝ)⁻¹, ← Finset.mul_sum]
    congr 1
    calc ∑ x : X, ∑ w : W,
            ({y} : Set X).indicator (1 : X → ℝ) (M.step t x (g t x m) w m) *
              ∑ i : Fin n, ({(x, w)} : Set (X × W)).indicator 1 (xs i, wSeq t i)
        = ∑ x : X, ∑ w : W, ∑ i : Fin n,
            ({y} : Set X).indicator (1 : X → ℝ) (M.step t x (g t x m) w m) *
              ({(x, w)} : Set (X × W)).indicator 1 (xs i, wSeq t i) := by
          simp_rw [Finset.mul_sum]
      _ = ∑ x : X, ∑ i : Fin n, ∑ w : W,
            ({y} : Set X).indicator (1 : X → ℝ) (M.step t x (g t x m) w m) *
              ({(x, w)} : Set (X × W)).indicator 1 (xs i, wSeq t i) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin n, ∑ x : X, ∑ w : W,
            ({y} : Set X).indicator (1 : X → ℝ) (M.step t x (g t x m) w m) *
              ({(x, w)} : Set (X × W)).indicator 1 (xs i, wSeq t i) := Finset.sum_comm
  rw [hrhs]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (hinner i).symm

/-- Canonical Markov representative transition operator $\tilde{f}_t(m, \gamma, \mathbf{w})$
defined by pushing `canonStateVec hn hm` one step forward through `M.step`. -/
noncomputable def MeanFieldModel.tildeF (M : MeanFieldModel X U W T) {n : ℕ} (hn : 0 < n)
    (t : Fin T) (m : X → ℝ) (hm : m ∈ empiricalSimplex X n) (γ : X → U)
    (ws : Fin n → W) : X → ℝ :=
  empiricalDist fun i ↦ M.step t (canonStateVec hn hm i) (γ (canonStateVec hn hm i)) (ws i) m

lemma MeanFieldModel.tildeF_def (M : MeanFieldModel X U W T) {n : ℕ} (hn : 0 < n)
    (t : Fin T) (m : X → ℝ) (hm : m ∈ empiricalSimplex X n) (γ : X → U) (ws : Fin n → W) :
    M.tildeF hn t m hm γ ws =
      empiricalDist fun i ↦
        M.step t (canonStateVec hn hm i) (γ (canonStateVec hn hm i)) (ws i) m := rfl

@[simp]
lemma MeanFieldModel.tildeF_apply (M : MeanFieldModel X U W T) {n : ℕ} (hn : 0 < n)
    (t : Fin T) (m : X → ℝ) (hm : m ∈ empiricalSimplex X n) (γ : X → U) (ws : Fin n → W)
    (y : X) :
    M.tildeF hn t m hm γ ws y =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ({y} : Set X).indicator 1
          (M.step t (canonStateVec hn hm i) (γ (canonStateVec hn hm i)) (ws i) m) := rfl

/-- `M.tildeF` takes values in `empiricalSimplex X n`. -/
theorem MeanFieldModel.tildeF_mem_empiricalSimplex (M : MeanFieldModel X U W T) {n : ℕ}
    (hn : 0 < n) (t : Fin T) (m : X → ℝ) (hm : m ∈ empiricalSimplex X n) (γ : X → U)
    (ws : Fin n → W) :
    M.tildeF hn t m hm γ ws ∈ empiricalSimplex X n := by
  rw [MeanFieldModel.tildeF_def]
  exact empiricalDist_mem_empiricalSimplex hn _

/-- Conditional-law equivalence (repaired Lemma 3): under any population realization `hReal`, for
every `t : Fin T` and observable `φ`, the joint expectation of `φ m_t m_{t+1}` equals the
conditional expectation of `φ m_t (\tilde{f}_t(m_t, g_t(·, m_t), \mathbf{w}_t))`. -/
theorem MeanFieldModel.IsPopulationRealization.integral_mfsMeanFieldPath_succ_eq_tildeF
    {M : MeanFieldModel X U W T} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (hn : 0 < n)
    (g : MFSStrategy X U T) (t : Fin T) (φ : (X → ℝ) → (X → ℝ) → ℝ) :
    ∫ ω, φ (M.mfsMeanFieldPath g (xInit ω) (fun s ↦ noise s ω) t.castSucc)
        (M.mfsMeanFieldPath g (xInit ω) (fun s ↦ noise s ω) t.succ) ∂P =
      ∑ xs : Fin n → X,
        P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} *
          ∫ ω, φ (empiricalDist xs)
            (M.tildeF hn t (empiricalDist xs) (empiricalDist_mem_empiricalSimplex hn xs)
              (fun x ↦ g t x (empiricalDist xs)) (noise t ω)) ∂P := by
  have hP : IsProbabilityMeasure P := hReal.isProbabilityMeasure
  simp_rw [MeanFieldModel.mfsMeanFieldPath_apply]
  rw [hReal.integral_comp_mfsStatePath_pair_eq g t
    (fun xs ys ↦ φ (empiricalDist xs) (empiricalDist ys))]
  refine Finset.sum_congr rfl fun xs _ ↦ ?_
  congr 1
  let hm := empiricalDist_mem_empiricalSimplex hn xs
  let cs := canonStateVec hn hm
  let γ : X → U := fun x ↦ g t x (empiricalDist xs)
  let Ψ : Ω → Fin n → X := fun ω i ↦
    M.step t (cs i) (γ (cs i)) (noise t ω i) (empiricalDist xs)
  have hΨ_meas : ∀ ys : Fin n → X, MeasurableSet {ω | Ψ ω = ys} := fun ys ↦ by
    have hset : {ω | Ψ ω = ys} = ⋂ i : Fin n, {ω | noise t ω i ∈
        {w : W | M.step t (cs i) (γ (cs i)) w (empiricalDist xs) = ys i}} := by
      ext ω; simp [Ψ, funext_iff]
    rw [hset]
    exact MeasurableSet.iInter fun i ↦ hReal.measurable_noise t i
      (M.measurableSet_step_eq t (cs i) (γ (cs i)) (empiricalDist xs) (ys i))
  have hΨ_prob : ∀ ys : Fin n → X, P.real {ω | Ψ ω = ys} =
      ∏ i : Fin n, M.transProb t (ys i) (cs i) (γ (cs i)) (empiricalDist xs) := fun ys ↦ by
    let B : Fin n → Set W := fun i ↦
      {w : W | M.step t (cs i) (γ (cs i)) w (empiricalDist xs) = ys i}
    have hB : ∀ i, MeasurableSet (B i) := fun i ↦
      M.measurableSet_step_eq t (cs i) (γ (cs i)) (empiricalDist xs) (ys i)
    have hset : {ω | Ψ ω = ys} = ⋂ i : Fin n, {ω | noise t ω i ∈ B i} := by
      ext ω; simp [Ψ, B, funext_iff]
    rw [Measure.real, hset, hReal.measure_noise_step t B hB, ENNReal.toReal_prod]
    rfl
  have htilde_eq :
      (fun ω ↦ φ (empiricalDist xs) (M.tildeF hn t (empiricalDist xs) hm γ (noise t ω))) =
        fun ω ↦ φ (empiricalDist xs) (empiricalDist (Ψ ω)) := by
    ext ω; rw [MeanFieldModel.tildeF_def]
  rw [htilde_eq, integral_comp_fintype Ψ hΨ_meas (fun ys ↦ φ (empiricalDist xs) (empiricalDist ys))]
  simp_rw [hΨ_prob]
  obtain ⟨σ, hσ⟩ := exists_perm_of_empiricalDist_eq hn (empiricalDist_canonStateVec hn hm)
  let e : (Fin n → X) ≃ (Fin n → X) :=
    { toFun := fun ys ↦ ys ∘ σ
      invFun := fun ys ↦ ys ∘ σ.symm
      left_inv := fun ys ↦ by ext i; simp
      right_inv := fun ys ↦ by ext i; simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ys _ ↦ ?_
  simp only [e, Equiv.coe_fn_mk, Function.comp_apply, empiricalDist_comp_equiv]
  congr 1
  have hprod : ∏ i : Fin n, M.transProb t (ys (σ i)) (xs i) (g t (xs i) (empiricalDist xs))
        (empiricalDist xs) =
      ∏ j : Fin n, M.transProb t (ys j) (cs j) (γ (cs j)) (empiricalDist xs) := by
    have hrew : ∀ i : Fin n,
        M.transProb t (ys (σ i)) (xs i) (g t (xs i) (empiricalDist xs)) (empiricalDist xs) =
          M.transProb t (ys (σ i)) (cs (σ i)) (γ (cs (σ i))) (empiricalDist xs) := fun i ↦ by
      have hi : cs (σ i) = xs i := congr_fun hσ i
      rw [hi]
    simp_rw [hrew]
    exact Equiv.prod_comp σ fun j ↦
      M.transProb t (ys j) (cs j) (γ (cs j)) (empiricalDist xs)
  exact hprod

end RepairedLemma3

/-! ### Lemma 4: Concentration of `barF` and True Next Mean-Field Around `hatF` -/

section Lemma4

variable {X U W : Type*} [Fintype X] [Fintype U] [MeasurableSpace W] {T : ℕ}

/-- Literal Lemma 4: for finite noise spaces with measurable
singletons, `m ∈ ProbabilityTheory.discreteSimplex X`, and `γ : X → U`,
$\mathbb{E}[\|\bar{f}_t(m, \gamma, \mathbf{w}_t) - \hat{f}_t(m, \gamma)\|_\infty] \le
|\mathcal{W}| / (2\sqrt{n})$. -/
theorem MeanFieldModel.IsPopulationRealization.integral_norm_barF_sub_hatF_le
    [Fintype W] [MeasurableSingletonClass W]
    {M : MeanFieldModel X U W T} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (hn : 0 < n)
    (t : Fin T) {m : X → ℝ} (hm : m ∈ ProbabilityTheory.discreteSimplex X) (γ : X → U) :
    ∫ ω, ‖M.barF t m γ (noise t ω) - M.hatF t m γ‖ ∂P ≤
      (Fintype.card W : ℝ) / (2 * Real.sqrt n) := by
  have hP : IsProbabilityMeasure P := hReal.isProbabilityMeasure
  rw [ProbabilityTheory.mem_discreteSimplex_iff] at hm
  have hpt : ∀ ws : Fin n → W, ‖M.barF t m γ ws - M.hatF t m γ‖ ≤
      ∑ w : W, |empiricalDist ws w - (M.noiseLaw t : Measure W).real {w}| := fun ws ↦ by
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    intro y
    rw [Pi.sub_apply, Real.norm_eq_abs, MeanFieldModel.barF_apply, MeanFieldModel.hatF_apply]
    simp_rw [M.transProb_eq_sum_fintype, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    have hdiff : ∑ w : W, ∑ x : X,
          (({y} : Set X).indicator 1 (M.step t x (γ x) w m) * m x * empiricalDist ws w -
            m x * (({y} : Set X).indicator 1 (M.step t x (γ x) w m) *
              (M.noiseLaw t : Measure W).real {w})) =
        ∑ w : W, (∑ x : X, ({y} : Set X).indicator 1 (M.step t x (γ x) w m) * m x) *
          (empiricalDist ws w - (M.noiseLaw t : Measure W).real {w}) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
    have ha_nonneg : 0 ≤ ∑ x : X, ({y} : Set X).indicator 1 (M.step t x (γ x) w m) * m x :=
      Finset.sum_nonneg fun x _ ↦
        mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (hm.1 x)
    have ha_le : ∑ x : X, ({y} : Set X).indicator 1 (M.step t x (γ x) w m) * m x ≤ 1 := by
      calc ∑ x : X, ({y} : Set X).indicator (1 : X → ℝ) (M.step t x (γ x) w m) * m x
          ≤ ∑ x : X, 1 * m x := Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
            (by by_cases hy : M.step t x (γ x) w m ∈ ({y} : Set X) <;> simp [hy]) (hm.1 x)
        _ = 1 := by simp [hm.2]
    rw [abs_mul, abs_of_nonneg ha_nonneg]
    exact mul_le_of_le_one_left (abs_nonneg _) ha_le
  have hnoise_meas : ∀ ws : Fin n → W, MeasurableSet {ω | noise t ω = ws} := fun ws ↦ by
    have hset : {ω | noise t ω = ws} = ⋂ i : Fin n, {ω | noise t ω i ∈ ({ws i} : Set W)} := by
      ext ω; simp [funext_iff]
    rw [hset]
    exact MeasurableSet.iInter fun i ↦ hReal.measurable_noise t i (measurableSet_singleton _)
  have hint_L : Integrable (fun ω ↦ ‖M.barF t m γ (noise t ω) - M.hatF t m γ‖) P :=
    integrable_comp_fintype (fun ω ↦ noise t ω) hnoise_meas
      (fun ws ↦ ‖M.barF t m γ ws - M.hatF t m γ‖)
  have hint_w : ∀ w : W,
      Integrable (fun ω ↦ |empiricalDist (fun i ↦ noise t ω i) w -
        (M.noiseLaw t : Measure W).real {w}|) P := fun w ↦
    integrable_comp_fintype (fun ω ↦ noise t ω) hnoise_meas
      (fun ws ↦ |empiricalDist ws w - (M.noiseLaw t : Measure W).real {w}|)
  have hp_law : ∀ i w, P.real {ω | noise t ω i = w} = (M.noiseLaw t : Measure W).real {w} :=
    fun i w ↦ by
      rw [Measure.real, Measure.real, ← hReal.map_noise_coord t i,
        Measure.map_apply (hReal.measurable_noise t i) (measurableSet_singleton w)]
      rfl
  calc ∫ ω, ‖M.barF t m γ (noise t ω) - M.hatF t m γ‖ ∂P
      ≤ ∫ ω, ∑ w : W, |empiricalDist (fun i ↦ noise t ω i) w -
          (M.noiseLaw t : Measure W).real {w}| ∂P :=
        integral_mono hint_L (integrable_finsetSum _ fun w _ ↦ hint_w w) fun ω ↦ hpt (noise t ω)
    _ = ∑ w : W, ∫ ω, |empiricalDist (fun i ↦ noise t ω i) w -
          (M.noiseLaw t : Measure W).real {w}| ∂P :=
        integral_finsetSum _ fun w _ ↦ hint_w w
    _ ≤ ∑ _w : W, 1 / (2 * Real.sqrt n) :=
        Finset.sum_le_sum fun w _ ↦ integral_abs_empiricalDist_sub_le hn
          (fun i ω ↦ noise t ω i) (hReal.measurable_noise t) (hReal.iIndepFun_noise t) hp_law w
    _ = (Fintype.card W : ℝ) / (2 * Real.sqrt n) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Corollary of `integral_norm_barF_sub_hatF_le` with bound `|W| / √n`. -/
theorem MeanFieldModel.IsPopulationRealization.integral_norm_barF_sub_hatF_le_div_sqrt
    [Fintype W] [MeasurableSingletonClass W]
    {M : MeanFieldModel X U W T} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (hn : 0 < n)
    (t : Fin T) {m : X → ℝ} (hm : m ∈ ProbabilityTheory.discreteSimplex X) (γ : X → U) :
    ∫ ω, ‖M.barF t m γ (noise t ω) - M.hatF t m γ‖ ∂P ≤
      (Fintype.card W : ℝ) / Real.sqrt n :=
  (hReal.integral_norm_barF_sub_hatF_le hn t hm γ).trans <| by
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    gcongr
    linarith

/-- Asymptotic `O(1 / √n)` form of literal Lemma 4. -/
theorem MeanFieldModel.isBigO_integral_norm_barF_sub_hatF
    [Fintype W] [MeasurableSingletonClass W] (M : MeanFieldModel X U W T)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    (xInit : ∀ k, Ω k → Fin k → X) (noise : ∀ k, Fin T → Ω k → Fin k → W)
    (hReal : ∀ k, M.IsPopulationRealization k (P k) (xInit k) (noise k))
    (t : Fin T) (m : ℕ → X → ℝ) (hm : ∀ k, m k ∈ ProbabilityTheory.discreteSimplex X)
    (γ : ℕ → X → U) :
    (fun n : ℕ ↦ ∫ ω, ‖M.barF t (m n) (γ n) (noise n t ω) - M.hatF t (m n) (γ n)‖ ∂(P n))
      =O[Filter.atTop] (fun n : ℕ ↦ 1 / Real.sqrt n) := by
  refine Asymptotics.IsBigO.of_bound ((Fintype.card W : ℝ) / 2) ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  have hnonneg :
      0 ≤ ∫ ω, ‖M.barF t (m n) (γ n) (noise n t ω) - M.hatF t (m n) (γ n)‖ ∂(P n) :=
    integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  have hbd := (hReal n).integral_norm_barF_sub_hatF_le hn t (hm n) (γ n)
  calc ∫ ω, ‖M.barF t (m n) (γ n) (noise n t ω) - M.hatF t (m n) (γ n)‖ ∂(P n)
      ≤ (Fintype.card W : ℝ) / (2 * Real.sqrt n) := hbd
    _ = ((Fintype.card W : ℝ) / 2) * (1 / Real.sqrt n) := by ring

/-- Repaired Lemma 4 (Markov kernel one-step concentration): for any current state vector
`xs : Fin n → X` (`n > 0`) with empirical distribution `m = empiricalDist xs` and local policy
`γ : X → U`, the expected sup-norm distance between the true next empirical distribution
`empiricalDist ys` and `\hat{f}_t(m, γ)` under the product transition kernel is at most
`|\mathcal{X}| / (2\sqrt{n})`. -/
theorem MeanFieldModel.sum_transProb_norm_empiricalDist_sub_hatF_le
    (M : MeanFieldModel X U W T) {n : ℕ} (hn : 0 < n) (t : Fin T)
    (xs : Fin n → X) (γ : X → U) :
    let m := empiricalDist xs
    ∑ ys : Fin n → X, (∏ i : Fin n, M.transProb t (ys i) (xs i) (γ (xs i)) m) *
        ‖empiricalDist ys - M.hatF t m γ‖ ≤
      (Fintype.card X : ℝ) / (2 * Real.sqrt n) := by
  dsimp only
  let m := empiricalDist xs
  let q : Fin n → X → ℝ := fun i y ↦ M.transProb t y (xs i) (γ (xs i)) m
  have hq_nonneg : ∀ i y, 0 ≤ q i y := fun i y ↦ M.transProb_nonneg t y (xs i) (γ (xs i)) m
  have hq_sum : ∀ i, ∑ y : X, q i y = 1 := fun i ↦ M.sum_transProb t (xs i) (γ (xs i)) m
  have hAvg : (fun y : X ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, q i y) = M.hatF t m γ := by
    ext y
    dsimp only [q]
    rw [← sum_empiricalDist_mul hn xs (fun x ↦ M.transProb t y x (γ x) m),
      ← MeanFieldModel.hatF_apply]
  have hbd := sum_prod_norm_empiricalDist_sub_le hn hq_nonneg hq_sum
  rwa [hAvg] at hbd

/-- Repaired Lemma 4 (trajectory expectation): under any population realization `hReal` (`n > 0`),
$\mathbb{E}[\|m_{t+1} - \hat{f}_t(m_t, g_t(\cdot, m_t))\|_\infty] \le
|\mathcal{X}| / (2\sqrt{n})$. -/
theorem MeanFieldModel.IsPopulationRealization.integral_norm_mfsMeanFieldPath_succ_sub_hatF_le
    {M : MeanFieldModel X U W T} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (hn : 0 < n)
    (g : MFSStrategy X U T) (t : Fin T) :
    ∫ ω, ‖M.mfsMeanFieldPath g (xInit ω) (fun s ↦ noise s ω) t.succ -
        M.hatF t (M.mfsMeanFieldPath g (xInit ω) (fun s ↦ noise s ω) t.castSucc)
          (fun x ↦ g t x (M.mfsMeanFieldPath g (xInit ω) (fun s ↦ noise s ω) t.castSucc))‖ ∂P ≤
      (Fintype.card X : ℝ) / (2 * Real.sqrt n) := by
  have hP : IsProbabilityMeasure P := hReal.isProbabilityMeasure
  simp_rw [MeanFieldModel.mfsMeanFieldPath_apply]
  rw [hReal.integral_comp_mfsStatePath_pair_eq g t (fun xs ys ↦
    ‖empiricalDist ys - M.hatF t (empiricalDist xs) (fun x ↦ g t x (empiricalDist xs))‖)]
  have hsum : ∑ xs : Fin n → X,
      P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} = 1 := by
    have h1 := (hReal.integral_comp_mfsStatePath_eq g t.castSucc (fun _ ↦ (1 : ℝ))).symm
    simpa only [mul_one, integral_const, probReal_univ, smul_eq_mul] using h1
  calc ∑ xs : Fin n → X,
          P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} *
            ∑ ys : Fin n → X,
              (∏ i : Fin n, M.transProb t (ys i) (xs i) (g t (xs i) (empiricalDist xs))
                (empiricalDist xs)) *
                ‖empiricalDist ys -
                  M.hatF t (empiricalDist xs) (fun x ↦ g t x (empiricalDist xs))‖
      ≤ ∑ xs : Fin n → X,
          P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} *
            ((Fintype.card X : ℝ) / (2 * Real.sqrt n)) := by
        refine Finset.sum_le_sum fun xs _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        simpa only using M.sum_transProb_norm_empiricalDist_sub_hatF_le hn t xs
          (fun x ↦ g t x (empiricalDist xs))
    _ = (Fintype.card X : ℝ) / (2 * Real.sqrt n) := by
        rw [← Finset.sum_mul, hsum, one_mul]

end Lemma4

/-! ### Lemma 5: One-Step Mean-Field Deviation Under Lipschitz Continuity -/

section Lemma5

variable {X U W : Type*} [Fintype X] [Fintype U] [MeasurableSpace W] {T : ℕ}

/-- Conditional one-step Lipschitz deviation bound: for `xs : Fin n → X` (`n > 0`) with
`m = empiricalDist xs`, `z ∈ unitCube X`, and `γ : X → U`,
$$\mathbb{E}[\|m_{t+1} - \hat{f}_t(z, \gamma)\|_\infty \mid \mathbf{x}_t = \mathbf{x}] \le
  K^3_t \|m - z\|_\infty + \frac{|\mathcal{X}|}{2\sqrt{n}}.$$ -/
theorem MeanFieldModel.sum_transProb_norm_empiricalDist_sub_hatF_z_le
    (M : MeanFieldModel X U W T) (hLip : M.IsMeanFieldLipschitz)
    {n : ℕ} (hn : 0 < n) (t : Fin T) (xs : Fin n → X) {z : X → ℝ} (hz : z ∈ unitCube X)
    (γ : X → U) :
    let m := empiricalDist xs
    ∑ ys : Fin n → X, (∏ i : Fin n, M.transProb t (ys i) (xs i) (γ (xs i)) m) *
        ‖empiricalDist ys - M.hatF t z γ‖ ≤
      M.hatFLipConst hLip t * ‖m - z‖ + (Fintype.card X : ℝ) / (2 * Real.sqrt n) := by
  dsimp only
  let m := empiricalDist xs
  have htri : ∀ ys : Fin n → X,
      ‖empiricalDist ys - M.hatF t z γ‖ ≤
        ‖empiricalDist ys - M.hatF t m γ‖ + M.hatFLipConst hLip t * ‖m - z‖ := fun ys ↦
    calc ‖empiricalDist ys - M.hatF t z γ‖
        ≤ ‖empiricalDist ys - M.hatF t m γ‖ + ‖M.hatF t m γ - M.hatF t z γ‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ (M.hatF t m γ) _
      _ ≤ ‖empiricalDist ys - M.hatF t m γ‖ + M.hatFLipConst hLip t * ‖m - z‖ := by
          gcongr
          exact M.norm_hatF_sub_le hLip t γ (empiricalDist_mem_unitCube xs) hz
  have hprod_nonneg : ∀ ys : Fin n → X,
      0 ≤ ∏ i : Fin n, M.transProb t (ys i) (xs i) (γ (xs i)) m := fun ys ↦
    Finset.prod_nonneg fun i _ ↦ M.transProb_nonneg t (ys i) (xs i) (γ (xs i)) m
  have hsum_prob : ∑ ys : Fin n → X, ∏ i : Fin n, M.transProb t (ys i) (xs i) (γ (xs i)) m = 1 := by
    rw [← Fintype.prod_sum (fun i y ↦ M.transProb t y (xs i) (γ (xs i)) m)]
    simp [M.sum_transProb]
  calc ∑ ys : Fin n → X, (∏ i : Fin n, M.transProb t (ys i) (xs i) (γ (xs i)) m) *
          ‖empiricalDist ys - M.hatF t z γ‖
      ≤ ∑ ys : Fin n → X, (∏ i : Fin n, M.transProb t (ys i) (xs i) (γ (xs i)) m) *
          (‖empiricalDist ys - M.hatF t m γ‖ + M.hatFLipConst hLip t * ‖m - z‖) :=
        Finset.sum_le_sum fun ys _ ↦ mul_le_mul_of_nonneg_left (htri ys) (hprod_nonneg ys)
    _ = (∑ ys : Fin n → X, (∏ i : Fin n, M.transProb t (ys i) (xs i) (γ (xs i)) m) *
            ‖empiricalDist ys - M.hatF t m γ‖) + M.hatFLipConst hLip t * ‖m - z‖ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_prob, one_mul]
    _ ≤ (Fintype.card X : ℝ) / (2 * Real.sqrt n) + M.hatFLipConst hLip t * ‖m - z‖ := by
        gcongr
        exact M.sum_transProb_norm_empiricalDist_sub_hatF_le hn t xs γ
    _ = M.hatFLipConst hLip t * ‖m - z‖ + (Fintype.card X : ℝ) / (2 * Real.sqrt n) := add_comm _ _

/-- Trajectory expectation bound for Lemma 5: under a decentralized strategy `γ` and any
population realization `hReal` (`n > 0`), for `z ∈ unitCube X`,
$$\mathbb{E}[\|m_{t+1} - \hat{f}_t(z, \gamma_t)\|_\infty] \le
  K^3_t \mathbb{E}[\|m_t - z\|_\infty] + \frac{|\mathcal{X}|}{2\sqrt{n}}.$$ -/
theorem MeanFieldModel.IsPopulationRealization.integral_norm_decentralizedMeanFieldPath_succ_sub_le
    {M : MeanFieldModel X U W T} (hLip : M.IsMeanFieldLipschitz)
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (hn : 0 < n)
    (t : Fin T) {z : X → ℝ} (hz : z ∈ unitCube X) (γ : DecentralizedStrategy X U T) :
    ∫ ω, ‖M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) t.succ -
        M.hatF t z (γ t)‖ ∂P ≤
      M.hatFLipConst hLip t *
        (∫ ω, ‖M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) t.castSucc - z‖ ∂P) +
        (Fintype.card X : ℝ) / (2 * Real.sqrt n) := by
  have hP : IsProbabilityMeasure P := hReal.isProbabilityMeasure
  let g := DecentralizedStrategy.toMFSStrategy γ
  simp_rw [MeanFieldModel.decentralizedMeanFieldPath_apply,
    MeanFieldModel.decentralizedStatePath_def]
  rw [hReal.integral_comp_mfsStatePath_pair_eq g t
      (fun _ ys ↦ ‖empiricalDist ys - M.hatF t z (γ t)‖),
    hReal.integral_comp_mfsStatePath_eq g t.castSucc (fun xs ↦ ‖empiricalDist xs - z‖)]
  have hsum : ∑ xs : Fin n → X,
      P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} = 1 := by
    have h1 := (hReal.integral_comp_mfsStatePath_eq g t.castSucc (fun _ ↦ (1 : ℝ))).symm
    simpa only [mul_one, integral_const, probReal_univ, smul_eq_mul] using h1
  have hstep : ∀ xs : Fin n → X,
      ∑ ys : Fin n → X,
          (∏ i : Fin n, M.transProb t (ys i) (xs i) (g t (xs i) (empiricalDist xs))
            (empiricalDist xs)) * ‖empiricalDist ys - M.hatF t z (γ t)‖ ≤
        M.hatFLipConst hLip t * ‖empiricalDist xs - z‖ +
          (Fintype.card X : ℝ) / (2 * Real.sqrt n) := fun xs ↦ by
    simpa only [g, DecentralizedStrategy.toMFSStrategy_apply] using
      M.sum_transProb_norm_empiricalDist_sub_hatF_z_le hLip hn t xs hz (γ t)
  calc ∑ xs : Fin n → X,
          P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} *
            ∑ ys : Fin n → X,
              (∏ i : Fin n, M.transProb t (ys i) (xs i) (g t (xs i) (empiricalDist xs))
                (empiricalDist xs)) * ‖empiricalDist ys - M.hatF t z (γ t)‖
      ≤ ∑ xs : Fin n → X,
          P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} *
            (M.hatFLipConst hLip t * ‖empiricalDist xs - z‖ +
              (Fintype.card X : ℝ) / (2 * Real.sqrt n)) :=
        Finset.sum_le_sum fun xs _ ↦ mul_le_mul_of_nonneg_left (hstep xs) measureReal_nonneg
    _ = M.hatFLipConst hLip t * ∑ xs : Fin n → X,
            P.real {ω | M.mfsStatePath g (xInit ω) (fun s ↦ noise s ω) t.castSucc = xs} *
              ‖empiricalDist xs - z‖ +
          (Fintype.card X : ℝ) / (2 * Real.sqrt n) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul,
          ← mul_assoc, mul_comm (P.real _) (M.hatFLipConst hLip t), mul_assoc, ← Finset.mul_sum]

/-- Asymptotic `O(1 / √n)` excess-error form of Lemma 5. -/
theorem MeanFieldModel.isBigO_sub_lipschitz_nextMeanField
    {M : MeanFieldModel X U W T} (hLip : M.IsMeanFieldLipschitz)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    (xInit : ∀ k, Ω k → Fin k → X) (noise : ∀ k, Fin T → Ω k → Fin k → W)
    (hReal : ∀ k, M.IsPopulationRealization k (P k) (xInit k) (noise k))
    (t : Fin T) (z : ℕ → X → ℝ) (hz : ∀ k, z k ∈ unitCube X)
    (γ : ℕ → DecentralizedStrategy X U T) :
    (fun n : ℕ ↦ max (0 : ℝ)
      (∫ ω, ‖M.decentralizedMeanFieldPath (γ n) (xInit n ω) (fun s ↦ noise n s ω) t.succ -
          M.hatF t (z n) (γ n t)‖ ∂(P n) -
        M.hatFLipConst hLip t *
          ∫ ω, ‖M.decentralizedMeanFieldPath (γ n) (xInit n ω) (fun s ↦ noise n s ω) t.castSucc -
            z n‖ ∂(P n)))
      =O[Filter.atTop] (fun n : ℕ ↦ 1 / Real.sqrt n) := by
  refine Asymptotics.IsBigO.of_bound ((Fintype.card X : ℝ) / 2) ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (le_max_left _ _), Real.norm_of_nonneg (by positivity)]
  have hbd := (hReal n).integral_norm_decentralizedMeanFieldPath_succ_sub_le hLip hn t (hz n) (γ n)
  refine max_le (by positivity) ?_
  calc ∫ ω, ‖M.decentralizedMeanFieldPath (γ n) (xInit n ω) (fun s ↦ noise n s ω) t.succ -
          M.hatF t (z n) (γ n t)‖ ∂(P n) -
        M.hatFLipConst hLip t *
          ∫ ω, ‖M.decentralizedMeanFieldPath (γ n) (xInit n ω) (fun s ↦ noise n s ω) t.castSucc -
            z n‖ ∂(P n)
      ≤ (Fintype.card X : ℝ) / (2 * Real.sqrt n) := by linarith
    _ = ((Fintype.card X : ℝ) / 2) * (1 / Real.sqrt n) := by ring

end Lemma5

end Papers.arxiv_2012_01020
