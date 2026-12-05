module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutong Zhang, Boya Di, Hongliang Zhang,
   Jinlong Lin, Yonghui Li, Lingyang Song, "Beyond Cell-free MIMO: Energy Efficient
   Reconfigurable Intelligent Surface Aided Cell-free MIMO Communications", arXiv:2011.08473
   (v1), https://arxiv.org/abs/2011.08473. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08473.SystemModel
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# RIS-Size Energy Efficiency Analysis

This module formalizes the analysis of energy efficiency as a function of the number of elements
$L$ per reconfigurable intelligent surface (RIS) in RIS-aided cell-free MIMO systems under standard
Lean axioms (`arXiv:2011.08473v1`). It covers the high-SNR and exact asymptotic vanishing as
$L \to \infty$ (including a direct vanishing theorem on
`Papers.arxiv_2011_08473.energyEfficiency`), the small-size unimodal model, the exact multi-user
model prior to the erroneous step dropping $M L$, and a concrete counterexample refuting the literal
threshold condition together with the sharp necessary and sufficient unimodality criterion.

## Main declarations

* `Papers.arxiv_2011_08473.highSnrEERISSize`,
  `Papers.arxiv_2011_08473.tendsto_highSnrEERISSize_atTop`: high-SNR RIS-size energy efficiency
  and its limit $0$ as $L \to \infty$.
* `Papers.arxiv_2011_08473.exactZFEERISSize`,
  `Papers.arxiv_2011_08473.tendsto_exactZFEERISSize_atTop`,
  `Papers.arxiv_2011_08473.tendsto_exactZFEERISSize_nat_atTop`: exact non-approximate RIS-size
  energy efficiency vanishing as $L \to \infty$ over $\mathbb{R}$ and $\mathbb{N}$.
* `Papers.arxiv_2011_08473.tendsto_energyEfficiency_risSize_atTop`: direct vanishing of
  `Papers.arxiv_2011_08473.energyEfficiency` as $L \to \infty$ under feasible digital precoders,
  feasible $b$-bit RIS phase shifts, uniformly bounded per-element channel entries, and positive
  aggregate RIS static power.
* `Papers.arxiv_2011_08473.smallSizeEERISSize`, `Papers.arxiv_2011_08473.sizeDerivNum`,
  `Papers.arxiv_2011_08473.sizeDerivDen`,
  `Papers.arxiv_2011_08473.hasDerivAt_smallSizeEERISSize`,
  `Papers.arxiv_2011_08473.existsUnique_optimalRISSize`,
  `Papers.arxiv_2011_08473.smallSizeEERISSize_unimodal_and_tendsto_zero`,
  `Papers.arxiv_2011_08473.smallSizeEERISSize_unimodal_of_corrected_prop3_threshold`: small-size
  RIS model, derivative formula, unique stationary size $L^* > 1$, unimodal increase-then-decay,
  and repaired domain unimodality theorem under the corrected threshold restoring $M$ (and
  $\omega$) inside the logarithm.
* `Papers.arxiv_2011_08473.droppedML_strictAntiOn_Ici`: refutation of the intermediate
  approximation in Equation (47) (line 945) that omits $M L$ from the numerator logarithm.
* `Papers.arxiv_2011_08473.exactMultiUserEERISSize`,
  `Papers.arxiv_2011_08473.exactSizeDerivNum`,
  `Papers.arxiv_2011_08473.hasDerivAt_exactMultiUserEERISSize`,
  `Papers.arxiv_2011_08473.exactMultiUserEERISSize_unimodal_of_derivNum_one_pos`,
  `Papers.arxiv_2011_08473.exactMultiUserEERISSize_strictAntiOn_of_derivNum_one_nonpos`,
  `Papers.arxiv_2011_08473.exists_counterexample_prop3_threshold`: exact multi-user model, sharp
  necessary and sufficient unimodality dichotomy at $L = 1$, and a single positive counterexample
  simultaneously refuting both literal threshold conditions (with and without $K$).

## Source correspondence

* `arXiv:2011.08473v1`, Section V-B-3, Lemma 2, Equation (35), lines 636–651:
  `highSnrEERISSize`, `tendsto_highSnrEERISSize_atTop`,
  `exactZFEERISSize`, `tendsto_exactZFEERISSize_atTop`, `tendsto_exactZFEERISSize_nat_atTop`,
  `tendsto_energyEfficiency_risSize_atTop`.
* `arXiv:2011.08473v1`, Section V-B-3, Proposition 3, and Appendix D,
  Equations (46)–(49), lines 652–655, 926–964:
  `smallSizeEERISSize`, `sizeDerivNum`, `sizeDerivDen`, `sizeDerivDen_eq_mul_sq`,
  `hasDerivAt_smallSizeEERISSize`, `sizeDerivNum_one_pos_iff`,
  `sizeDerivNum_one_pos_of_static_ratio`, `existsUnique_optimalRISSize`,
  `smallSizeEERISSize_unimodal_and_tendsto_zero`,
  `smallSizeEERISSize_unimodal_of_corrected_prop3_threshold`, `droppedML_strictAntiOn_Ici`,
  `exactMultiUserEERISSize`, `exactSizeDerivNum`, `hasDerivAt_exactMultiUserEERISSize`,
  `strictAntiOn_exactSizeDerivNum_Ici`, `tendsto_exactMultiUserEERISSize_atTop`,
  `exactMultiUserEERISSize_unimodal_of_derivNum_one_pos`,
  `exactMultiUserEERISSize_strictAntiOn_of_derivNum_one_nonpos`,
  `exists_counterexample_prop3_threshold`.

## Formalization notes

* In Appendix D, Equation (47) (line 945) drops the factor $M L$ inside the logarithm, yielding a
  function whose numerator is constant in $L$ and hence strictly decreasing on $[0, \infty)$
  (`droppedML_strictAntiOn_Ici`).
* In Proposition 3 (line 653) and Appendix D (lines 958–959), both the stated threshold
  $\mathcal{P}_s / (M P_R) > \ln(N P_T / (K \sigma^2))$ (lines 653, 959) and the stronger variant
  without $K$, $\mathcal{P}_s / (M P_R) > \ln(N P_T / \sigma^2)$ (line 958), omit the factor $M$
  from the SNR upper bound inside the logarithm when bounding $\frac{M}{K} \sum_{k=1}^K a_k$;
  consequently neither implies initial increase of `smallSizeEERISSize` or
  `exactMultiUserEERISSize` on $[1, \infty)$ (`exists_counterexample_prop3_threshold`). Restoring
  the missing factor $M$ (and $\omega$) yields the repaired domain unimodality theorem
  `smallSizeEERISSize_unimodal_of_corrected_prop3_threshold`; the sharp necessary and sufficient
  conditions are `0 < exactSizeDerivNum M a P₀ P_R 1` and `0 < sizeDerivNum B P₀ M P_R A₀ 1`.
-/

public section

namespace Papers.arxiv_2011_08473

open Filter Topology Matrix Set
open scoped BigOperators ComplexOrder Matrix

/-! ## Section V-B-3: Asymptotic Vanishing as RIS Size $L \to \infty$ -/

private theorem tendsto_log_div_id_atTop_risSize :
    Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

private theorem tendsto_log_add_div_quad_atTop_risSize (a b c d e : ℝ) (hc : c ≠ 0) :
    Tendsto (fun x : ℝ => (a * Real.log x + b) / (c * x ^ 2 + d * x + e)) atTop (𝓝 0) := by
  have hnum : Tendsto (fun x : ℝ => a * (Real.log x / x) * x⁻¹ + b * x⁻¹ * x⁻¹)
      atTop (𝓝 (a * 0 * 0 + b * 0 * 0)) :=
    ((tendsto_log_div_id_atTop_risSize.const_mul a).mul tendsto_inv_atTop_zero).add
      ((tendsto_inv_atTop_zero.const_mul b).mul tendsto_inv_atTop_zero)
  have hden : Tendsto (fun x : ℝ => c + d * x⁻¹ + e * x⁻¹ * x⁻¹)
      atTop (𝓝 (c + d * 0 + e * 0 * 0)) :=
    (tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul d)).add
      ((tendsto_inv_atTop_zero.const_mul e).mul tendsto_inv_atTop_zero)
  rw [show c + d * 0 + e * 0 * 0 = c by ring] at hden
  have hdiv := hnum.div hden hc
  rw [show (a * 0 * 0 + b * 0 * 0) / c = 0 by ring] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hxne : x ≠ 0 := hx.ne'
  have h1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hxne
  have hnum_eq : a * (Real.log x / x) * x⁻¹ + b * x⁻¹ * x⁻¹ =
      (a * Real.log x + b) * (x⁻¹ * x⁻¹) := by rw [div_eq_mul_inv]; ring
  have hden_eq : c + d * x⁻¹ + e * x⁻¹ * x⁻¹ = (c * x ^ 2 + d * x + e) * (x⁻¹ * x⁻¹) := by
    linear_combination (-c * x * x⁻¹ - c - d * x⁻¹) * h1
  change (a * (Real.log x / x) * x⁻¹ + b * x⁻¹ * x⁻¹) / (c + d * x⁻¹ + e * x⁻¹ * x⁻¹) =
    (a * Real.log x + b) / (c * x ^ 2 + d * x + e)
  rw [hnum_eq, hden_eq,
    mul_div_mul_right _ _ (mul_ne_zero (inv_ne_zero hxne) (inv_ne_zero hxne))]

private theorem hasDerivAt_sub_mul_log_risSize {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => t - t * Real.log t) (-Real.log x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    h1.mul (Real.hasDerivAt_log hx)
  refine (h1.sub h2).congr_deriv ?_
  rw [mul_inv_cancel₀ hx]; ring

/-- High-SNR energy efficiency as a function of the RIS size (number of elements per RIS) $L$:
$\eta(L) = (2 B K \log_2 L + B S_{\log}) / (\omega L^2 S_{\mathrm{norm}} + L M P_R + N P_B + K P_U)$
where $S_{\log} = \sum_{k=1}^K \log_2(M^2 \mathbf{V}_{D,k}^H \mathbf{V}_{D,k} \sigma^{-2})$ and
$S_{\mathrm{norm}} = \sum_{k=1}^K M^2 \mathbf{V}_{D,k}^H \mathbf{V}_{D,k}$. -/
noncomputable def highSnrEERISSize
    (B : ℝ) (K : ℕ) (sumLogGain sumNormGain ω M P_R N P_B P_U L : ℝ) : ℝ :=
  (2 * B * (K : ℝ) * Real.logb 2 L + B * sumLogGain) /
    (ω * L ^ 2 * sumNormGain + L * (M * P_R) + N * P_B + (K : ℝ) * P_U)

theorem highSnrEERISSize_def
    (B : ℝ) (K : ℕ) (sumLogGain sumNormGain ω M P_R N P_B P_U L : ℝ) :
    highSnrEERISSize B K sumLogGain sumNormGain ω M P_R N P_B P_U L =
      (2 * B * (K : ℝ) * Real.logb 2 L + B * sumLogGain) /
        (ω * L ^ 2 * sumNormGain + L * (M * P_R) + N * P_B + (K : ℝ) * P_U) := by rfl

/-- As the size of each RIS $L \to \infty$, the high-SNR energy efficiency `highSnrEERISSize`
tends to $0$ whenever $\omega > 0$ and the total beamforming norm gain is positive. -/
theorem tendsto_highSnrEERISSize_atTop
    (B : ℝ) (K : ℕ) (sumLogGain sumNormGain ω M P_R N P_B P_U : ℝ)
    (hω : 0 < ω) (hgain : 0 < sumNormGain) :
    Tendsto (highSnrEERISSize B K sumLogGain sumNormGain ω M P_R N P_B P_U) atTop (𝓝 0) := by
  have hc : ω * sumNormGain ≠ 0 := (mul_pos hω hgain).ne'
  have h := tendsto_log_add_div_quad_atTop_risSize
    (2 * B * (K : ℝ) / Real.log 2) (B * sumLogGain)
    (ω * sumNormGain) (M * P_R) (N * P_B + (K : ℝ) * P_U) hc
  refine h.congr fun L => ?_
  unfold highSnrEERISSize Real.logb
  congr 1 <;> ring

/-- Exact non-approximate RIS-size energy efficiency without the high-SNR logarithm approximation:
$\eta_{\mathrm{exact}}(L) = B \sum_{k=1}^K \log_2(1 + M^2 L^2 g_k / \sigma^2) /
(\omega L^2 \sum_{k=1}^K M^2 g_k + L M P_R + N P_B + K P_U)$. -/
noncomputable def exactZFEERISSize
    (B σ : ℝ) {K : ℕ} (g : Fin K → ℝ) (ω M P_R N P_B P_U L : ℝ) : ℝ :=
  B * (∑ k : Fin K, Real.logb 2 (1 + M ^ 2 * L ^ 2 * g k / σ ^ 2)) /
    (ω * L ^ 2 * (∑ k : Fin K, M ^ 2 * g k) + L * (M * P_R) + N * P_B + (K : ℝ) * P_U)

theorem exactZFEERISSize_def
    (B σ : ℝ) {K : ℕ} (g : Fin K → ℝ) (ω M P_R N P_B P_U L : ℝ) :
    exactZFEERISSize B σ g ω M P_R N P_B P_U L =
      B * (∑ k : Fin K, Real.logb 2 (1 + M ^ 2 * L ^ 2 * g k / σ ^ 2)) /
        (ω * L ^ 2 * (∑ k : Fin K, M ^ 2 * g k) + L * (M * P_R) + N * P_B + (K : ℝ) * P_U) := by rfl

private theorem tendsto_finset_sum_zero_risSize {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

private theorem tendsto_sq_atTop_risSize : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
  tendsto_pow_atTop two_ne_zero

private theorem tendsto_log_one_add_sq_div_sq_risSize (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun x : ℝ ↦ Real.log (1 + a * x ^ 2) / x ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (Real.log (1 + a * x ^ 2)) / (1 + a * x ^ 2) *
      (1 / x ^ 2 + a)) atTop (𝓝 (0 * (0 + a))) := by
    have hinv2 : Tendsto (fun x : ℝ ↦ 1 / x ^ 2) atTop (𝓝 0) := by
      have hi : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      simpa [one_div, pow_two] using hi.mul hi
    have hlog : Tendsto (fun x : ℝ ↦ Real.log (1 + a * x ^ 2) / (1 + a * x ^ 2))
        atTop (𝓝 0) := by
      rcases eq_or_lt_of_le ha with rfl | hapos
      · simp
      · have harg : Tendsto (fun x : ℝ ↦ 1 + a * x ^ 2) atTop atTop :=
          tendsto_atTop_add_const_left atTop 1 (tendsto_sq_atTop_risSize.const_mul_atTop hapos)
        exact tendsto_log_div_id_atTop_risSize.comp harg
    exact hlog.mul (hinv2.add tendsto_const_nhds)
  rw [zero_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx2 : x ^ 2 ≠ 0 := (sq_pos_of_pos hx).ne'
  have hpos : 1 + a * x ^ 2 ≠ 0 := by positivity
  field_simp [hx2, hpos]

/-- As the RIS size $L \to \infty$ over $\mathbb{R}$, the exact non-approximate energy efficiency
`exactZFEERISSize` tends to $0$ whenever $\omega > 0$, $\sigma \ne 0$, $g_k \ge 0$, and at least
one $M^2 g_k > 0$. -/
theorem tendsto_exactZFEERISSize_atTop
    (B σ : ℝ) {K : ℕ} (g : Fin K → ℝ) (ω M P_R N P_B P_U : ℝ)
    (hω : 0 < ω) (hσ : σ ≠ 0) (hg : ∀ k, 0 ≤ g k) (hpos : ∃ k, 0 < M ^ 2 * g k) :
    Tendsto (exactZFEERISSize B σ g ω M P_R N P_B P_U) atTop (𝓝 0) := by
  obtain ⟨k₀, hk₀⟩ := hpos
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hsum_pos : 0 < ∑ k : Fin K, M ^ 2 * g k :=
    Finset.sum_pos' (fun k _ ↦ mul_nonneg (sq_nonneg M) (hg k)) ⟨k₀, Finset.mem_univ k₀, hk₀⟩
  have hc_pos : 0 < ω * ∑ k : Fin K, M ^ 2 * g k := mul_pos hω hsum_pos
  have hnum : Tendsto (fun L : ℝ ↦
      (B / Real.log 2) * ∑ k : Fin K, Real.log (1 + (M ^ 2 * g k / σ ^ 2) * L ^ 2) / L ^ 2)
      atTop (𝓝 ((B / Real.log 2) * 0)) := by
    refine (tendsto_finset_sum_zero_risSize Finset.univ (fun k _ ↦ ?_)).const_mul _
    exact tendsto_log_one_add_sq_div_sq_risSize (M ^ 2 * g k / σ ^ 2) (by
      have := hg k; positivity)
  rw [mul_zero] at hnum
  have hden : Tendsto (fun L : ℝ ↦
      ω * (∑ k : Fin K, M ^ 2 * g k) + (M * P_R) * L⁻¹ +
        (N * P_B + (K : ℝ) * P_U) * L⁻¹ * L⁻¹)
      atTop (𝓝 (ω * (∑ k : Fin K, M ^ 2 * g k) + (M * P_R) * 0 +
        (N * P_B + (K : ℝ) * P_U) * 0 * 0)) :=
    (tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul _)).add
      ((tendsto_inv_atTop_zero.const_mul _).mul tendsto_inv_atTop_zero)
  rw [show ω * (∑ k : Fin K, M ^ 2 * g k) + (M * P_R) * 0 +
      (N * P_B + (K : ℝ) * P_U) * 0 * 0 = ω * (∑ k : Fin K, M ^ 2 * g k) by ring] at hden
  have hdiv := hnum.div hden hc_pos.ne'
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hL2 : L ^ 2 ≠ 0 := (sq_pos_of_pos hL).ne'
  unfold exactZFEERISSize Real.logb
  have hnum_eq : (B / Real.log 2) *
      (∑ k : Fin K, Real.log (1 + (M ^ 2 * g k / σ ^ 2) * L ^ 2) / L ^ 2) =
      (B * ∑ k : Fin K, Real.log (1 + M ^ 2 * L ^ 2 * g k / σ ^ 2) / Real.log 2) * (L ^ 2)⁻¹ := by
    rw [← Finset.sum_div, ← Finset.sum_div]
    have heq : ∀ k : Fin K,
        1 + (M ^ 2 * g k / σ ^ 2) * L ^ 2 = 1 + M ^ 2 * L ^ 2 * g k / σ ^ 2 := fun k ↦ by ring
    simp_rw [heq]
    ring
  have hden_eq : ω * (∑ k : Fin K, M ^ 2 * g k) + (M * P_R) * L⁻¹ +
      (N * P_B + (K : ℝ) * P_U) * L⁻¹ * L⁻¹ =
      (ω * L ^ 2 * (∑ k : Fin K, M ^ 2 * g k) + L * (M * P_R) + N * P_B + (K : ℝ) * P_U) *
        (L ^ 2)⁻¹ := by
    field_simp [hL.ne']
    ring
  change ((B / Real.log 2) *
      ∑ k : Fin K, Real.log (1 + (M ^ 2 * g k / σ ^ 2) * L ^ 2) / L ^ 2) /
      (ω * (∑ k : Fin K, M ^ 2 * g k) + (M * P_R) * L⁻¹ +
        (N * P_B + (K : ℝ) * P_U) * L⁻¹ * L⁻¹) =
    (B * ∑ k : Fin K, Real.log (1 + M ^ 2 * L ^ 2 * g k / σ ^ 2) / Real.log 2) /
      (ω * L ^ 2 * (∑ k : Fin K, M ^ 2 * g k) + L * (M * P_R) + N * P_B + (K : ℝ) * P_U)
  rw [hnum_eq, hden_eq, mul_div_mul_right _ _ (inv_ne_zero hL2)]

/-- Discrete version of `tendsto_exactZFEERISSize_atTop` as the integer RIS element count
$L : \mathbb{N} \to \infty$. -/
theorem tendsto_exactZFEERISSize_nat_atTop
    (B σ : ℝ) {K : ℕ} (g : Fin K → ℝ) (ω M P_R N P_B P_U : ℝ)
    (hω : 0 < ω) (hσ : σ ≠ 0) (hg : ∀ k, 0 ≤ g k) (hpos : ∃ k, 0 < M ^ 2 * g k) :
    Tendsto (fun L : ℕ ↦ exactZFEERISSize B σ g ω M P_R N P_B P_U (L : ℝ)) atTop (𝓝 0) :=
  (tendsto_exactZFEERISSize_atTop B σ g ω M P_R N P_B P_U hω hσ hg hpos).comp
    tendsto_natCast_atTop_atTop

/-- Direct vanishing theorem on `SystemModel.energyEfficiency`: as the number of elements $L$ per
RIS tends to $\infty$, for any sequence of channels with uniformly bounded per-element gains,
feasible $b$-bit RIS phase shifts `IsFeasibleRIS b (Q L)`, and feasible digital precoders
`IsFeasibleDigital P_T (V_D L)`, if $B \ge 0$, $\sigma \ne 0$, $\omega_n \ge 0$, and the aggregate
per-element RIS static power $\sum_{m=1}^M P_R^{(m)}$ is strictly positive, then the exact system
energy efficiency tends to $0$. -/
theorem tendsto_energyEfficiency_risSize_atTop
    {K M N Na : ℕ} (b : ℕ) {B σ C_RU C_BR : ℝ}
    (hB : 0 ≤ B) (hσ : σ ≠ 0) (hCRU : 0 ≤ C_RU) (hCBR : 0 ≤ C_BR)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (H_RU : ∀ L : ℕ, Matrix (Fin M × Fin L) (Fin K) ℂ)
    (H_BR : ∀ L : ℕ, Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    (Q : ∀ L : ℕ, Matrix (Fin M × Fin L) (Fin M × Fin L) ℂ)
    (V_D : ℕ → Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (P_T : Fin N → ℝ) (ω P_B : Fin N → ℝ) (P_R : Fin M → ℝ) (P_U : Fin K → ℝ)
    (hω : ∀ n, 0 ≤ ω n) (hPR : 0 < ∑ m : Fin M, P_R m)
    (hQ : ∀ L, IsFeasibleRIS b (Q L))
    (hV : ∀ L, IsFeasibleDigital P_T (V_D L))
    (hHRU_bd : ∀ L ml k, ‖H_RU L ml k‖ ≤ C_RU)
    (hHBR_bd : ∀ L ml na, ‖H_BR L ml na‖ ≤ C_BR) :
    Tendsto (fun L : ℕ ↦
        energyEfficiency B (equivChannel H_D (H_RU L) (Q L) (H_BR L))
          (V_D L) σ ω P_B P_R L P_U)
      atTop (𝓝 0) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let P_tot : ℝ := max 0 (∑ n : Fin N, P_T n)
  have hPtot_nn : 0 ≤ P_tot := le_max_left _ _
  let C_D : ℝ := ∑ k : Fin K, ∑ na : Fin N × Fin Na, ‖H_D k na‖
  have hCD_nn : 0 ≤ C_D :=
    Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _))
  let C_V : ℝ := Real.sqrt P_tot
  have hCV_nn : 0 ≤ C_V := Real.sqrt_nonneg _
  let A_lin : ℝ := ((N : ℝ) * (Na : ℝ) * (M : ℝ) * C_RU * C_BR + C_D) * C_V
  have hAlin_nn : 0 ≤ A_lin := by positivity
  let C_snr : ℝ := A_lin ^ 2 / σ ^ 2
  have hCsnr_nn : 0 ≤ C_snr := by positivity
  let P_const : ℝ := (∑ n : Fin N, P_B n) + (∑ k : Fin K, P_U k)
  let S_R : ℝ := ∑ m : Fin M, P_R m
  have hSR_pos : 0 < S_R := hPR
  have h_ub_tendsto : Tendsto (fun L : ℕ ↦
      B * ((K : ℝ) * Real.logb 2 (1 + C_snr * ((L : ℝ) + 1) ^ 2)) /
        (P_const + (L : ℝ) * S_R)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun x : ℝ ↦
        B * ((K : ℝ) * Real.logb 2 (1 + C_snr * (x + 1) ^ 2)) / (P_const + x * S_R))
        atTop (𝓝 0) := by
      have hlog_div : Tendsto (fun x : ℝ ↦ Real.log (1 + C_snr * (x + 1) ^ 2) / (x + 1))
          atTop (𝓝 0) := by
        have hcomp : Tendsto (fun y : ℝ ↦ Real.log (1 + C_snr * y ^ 2) / y) atTop (𝓝 0) := by
          have htop : Tendsto (fun y : ℝ ↦
              (Real.log (1 + C_snr) + 2 * Real.log y) / y) atTop (𝓝 0) := by
            have hsplit : Tendsto (fun y : ℝ ↦
                Real.log (1 + C_snr) * y⁻¹ + 2 * (Real.log y / y))
                atTop (𝓝 (Real.log (1 + C_snr) * 0 + 2 * 0)) :=
              (tendsto_inv_atTop_zero.const_mul _).add
                (tendsto_log_div_id_atTop_risSize.const_mul 2)
            rw [mul_zero, mul_zero, add_zero] at hsplit
            refine hsplit.congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _
            ring
          refine squeeze_zero' ?_ ?_ htop
          · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
            have hypos : 0 < y := zero_lt_one.trans_le hy
            have hlog_nn : 0 ≤ Real.log (1 + C_snr * y ^ 2) :=
              Real.log_nonneg (by nlinarith [mul_nonneg hCsnr_nn (sq_nonneg y)])
            exact div_nonneg hlog_nn hypos.le
          · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
            have hypos : 0 < y := zero_lt_one.trans_le hy
            have h1pos : 0 < 1 + C_snr * y ^ 2 := by positivity
            have hle_arg : 1 + C_snr * y ^ 2 ≤ (1 + C_snr) * y ^ 2 := by
              have hy2 : 1 ≤ y ^ 2 := by nlinarith
              nlinarith
            have hlog_le : Real.log (1 + C_snr * y ^ 2) ≤
                Real.log (1 + C_snr) + 2 * Real.log y := by
              calc Real.log (1 + C_snr * y ^ 2)
                  ≤ Real.log ((1 + C_snr) * y ^ 2) := Real.log_le_log h1pos hle_arg
                _ = Real.log (1 + C_snr) + Real.log (y ^ 2) :=
                    Real.log_mul (by positivity) (sq_pos_of_pos hypos).ne'
                _ = Real.log (1 + C_snr) + 2 * Real.log y := by
                    rw [Real.log_pow]; norm_num
            exact div_le_div_of_nonneg_right hlog_le hypos.le
        exact hcomp.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
      have hnum : Tendsto (fun x : ℝ ↦
          (B * (K : ℝ) / Real.log 2) *
            (Real.log (1 + C_snr * (x + 1) ^ 2) / (x + 1)) * (1 + x⁻¹))
          atTop (𝓝 ((B * (K : ℝ) / Real.log 2) * 0 * (1 + 0))) :=
        ((hlog_div.const_mul _).mul (tendsto_const_nhds.add tendsto_inv_atTop_zero))
      rw [mul_zero, zero_mul] at hnum
      have hden : Tendsto (fun x : ℝ ↦ P_const * x⁻¹ + S_R) atTop (𝓝 (P_const * 0 + S_R)) :=
        (tendsto_inv_atTop_zero.const_mul P_const).add tendsto_const_nhds
      rw [mul_zero, zero_add] at hden
      have hdiv := hnum.div hden hSR_pos.ne'
      rw [zero_div] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx1 : x + 1 ≠ 0 := by linarith
      unfold Real.logb
      have hnum_eq : (B * (K : ℝ) / Real.log 2) *
          (Real.log (1 + C_snr * (x + 1) ^ 2) / (x + 1)) * (1 + x⁻¹) =
          (B * ((K : ℝ) * (Real.log (1 + C_snr * (x + 1) ^ 2) / Real.log 2))) * x⁻¹ := by
        field_simp [hx.ne', hx1, hlog2.ne']
      have hden_eq : P_const * x⁻¹ + S_R = (P_const + x * S_R) * x⁻¹ := by
        field_simp [hx.ne']
      change ((B * (K : ℝ) / Real.log 2) *
          (Real.log (1 + C_snr * (x + 1) ^ 2) / (x + 1)) * (1 + x⁻¹)) /
          (P_const * x⁻¹ + S_R) =
        B * ((K : ℝ) * (Real.log (1 + C_snr * (x + 1) ^ 2) / Real.log 2)) / (P_const + x * S_R)
      rw [hnum_eq, hden_eq, mul_div_mul_right _ _ (inv_ne_zero hx.ne')]
    exact hreal.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ h_ub_tendsto
  · filter_upwards [eventually_gt_atTop (Nat.ceil (max 0 (-P_const / S_R)) + 1)] with L hL
    have hL_real : -P_const / S_R < (L : ℝ) := by
      have h1 : max 0 (-P_const / S_R) ≤ (Nat.ceil (max 0 (-P_const / S_R)) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (max 0 (-P_const / S_R)) : ℝ) < (L : ℝ) := by
        exact_mod_cast (Nat.lt_of_succ_le hL.le)
      exact (le_max_right _ _).trans_lt (h1.trans_lt h2)
    have hstat_pos : 0 < staticPower P_B P_R L P_U := by
      rw [staticPower_def]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      have hmul : -P_const < (L : ℝ) * S_R := (div_lt_iff₀ hSR_pos).mp hL_real
      dsimp only [P_const, S_R] at hmul
      linarith
    exact energyEfficiency_nonneg hB _ _ _ (totalPower_pos _ hω hstat_pos).le
  · filter_upwards [eventually_gt_atTop (Nat.ceil (max 0 (-P_const / S_R)) + 1)] with L hL
    have hL_real : -P_const / S_R < (L : ℝ) := by
      have h1 : max 0 (-P_const / S_R) ≤ (Nat.ceil (max 0 (-P_const / S_R)) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (max 0 (-P_const / S_R)) : ℝ) < (L : ℝ) := by
        exact_mod_cast (Nat.lt_of_succ_le hL.le)
      exact (le_max_right _ _).trans_lt (h1.trans_lt h2)
    have hstat_eq : staticPower P_B P_R L P_U = P_const + (L : ℝ) * S_R := by
      rw [staticPower_def]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      dsimp only [P_const, S_R]; ring
    have hstat_pos : 0 < P_const + (L : ℝ) * S_R := by
      have hmul : -P_const < (L : ℝ) * S_R := (div_lt_iff₀ hSR_pos).mp hL_real
      linarith
    have htot_ge : P_const + (L : ℝ) * S_R ≤ totalPower ω P_B P_R L P_U (V_D L) := by
      rw [totalPower_eq_weighted_transmit_add_staticPower, hstat_eq]
      have htx : 0 ≤ ∑ n : Fin N, ω n * bsTransmitPower (V_D L) n :=
        Finset.sum_nonneg (fun n _ ↦ mul_nonneg (hω n) (bsTransmitPower_nonneg (V_D L) n))
      linarith
    have hV_entry : ∀ na : Fin N × Fin Na, ∀ k : Fin K, ‖V_D L na k‖ ≤ C_V := by
      intro ⟨n, a⟩ k
      have hsq_le : ‖V_D L (n, a) k‖ ^ 2 ≤ P_tot := by
        have h1 : ‖V_D L (n, a) k‖ ^ 2 ≤ ∑ k' : Fin K, ‖V_D L (n, a) k'‖ ^ 2 :=
          Finset.single_le_sum (f := fun k' : Fin K ↦ ‖V_D L (n, a) k'‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
        have h2 : ∑ k' : Fin K, ‖V_D L (n, a) k'‖ ^ 2 ≤ bsTransmitPower (V_D L) n := by
          rw [bsTransmitPower_eq_sum_norm_sq]
          exact Finset.single_le_sum (f := fun a' : Fin Na ↦ ∑ k' : Fin K, ‖V_D L (n, a') k'‖ ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (Finset.mem_univ a)
        have h3 : bsTransmitPower (V_D L) n ≤ ∑ n' : Fin N, bsTransmitPower (V_D L) n' :=
          Finset.single_le_sum (fun n' _ ↦ bsTransmitPower_nonneg (V_D L) n') (Finset.mem_univ n)
        have h4 : ∑ n' : Fin N, bsTransmitPower (V_D L) n' ≤ ∑ n' : Fin N, P_T n' :=
          Finset.sum_le_sum (fun n' _ ↦ hV L n')
        exact h1.trans (h2.trans (h3.trans (h4.trans (le_max_right 0 _))))
      calc ‖V_D L (n, a) k‖
          = Real.sqrt (‖V_D L (n, a) k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt P_tot := Real.sqrt_le_sqrt hsq_le
    obtain ⟨idx, hQ_eq⟩ := hQ L
    have hgain_bd : ∀ k : Fin K,
        ‖userChannelGain (equivChannel H_D (H_RU L) (Q L) (H_BR L)) (V_D L) k k‖ ≤
          A_lin * ((L : ℝ) + 1) := by
      intro k
      rw [userChannelGain_def, Matrix.mul_apply, hQ_eq]
      calc ‖∑ na : Fin N × Fin Na,
              equivChannel H_D (H_RU L)
                (phaseShiftMatrix (fun ml ↦ discretePhaseShift b (idx ml).val))
                (H_BR L) k na * V_D L na k‖
          ≤ ∑ na : Fin N × Fin Na,
              ‖equivChannel H_D (H_RU L)
                (phaseShiftMatrix (fun ml ↦ discretePhaseShift b (idx ml).val))
                (H_BR L) k na * V_D L na k‖ := norm_sum_le _ _
        _ ≤ ∑ na : Fin N × Fin Na,
              (‖H_D k na‖ + (M : ℝ) * (L : ℝ) * (C_RU * C_BR)) * C_V := by
            refine Finset.sum_le_sum (fun na _ ↦ ?_)
            rw [norm_mul, equivChannel_phaseShiftMatrix_apply]
            have href : ‖∑ ml : Fin M × Fin L,
                star (H_RU L ml k) *
                  risElementResponse (discretePhaseShift b (idx ml).val) * H_BR L ml na‖ ≤
                (M : ℝ) * (L : ℝ) * (C_RU * C_BR) := by
              calc ‖∑ ml : Fin M × Fin L,
                      star (H_RU L ml k) *
                        risElementResponse (discretePhaseShift b (idx ml).val) * H_BR L ml na‖
                  ≤ ∑ ml : Fin M × Fin L,
                      ‖star (H_RU L ml k) *
                        risElementResponse (discretePhaseShift b (idx ml).val) * H_BR L ml na‖ :=
                    norm_sum_le _ _
                _ ≤ ∑ _ml : Fin M × Fin L, (C_RU * C_BR) := by
                    refine Finset.sum_le_sum (fun ml _ ↦ ?_)
                    rw [norm_mul, norm_mul, norm_star, norm_risElementResponse, mul_one]
                    exact mul_le_mul (hHRU_bd L ml k) (hHBR_bd L ml na) (norm_nonneg _) hCRU
                _ = (M : ℝ) * (L : ℝ) * (C_RU * C_BR) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
            have hentry : ‖H_D k na + ∑ ml : Fin M × Fin L,
                star (H_RU L ml k) *
                  risElementResponse (discretePhaseShift b (idx ml).val) * H_BR L ml na‖ ≤
                ‖H_D k na‖ + (M : ℝ) * (L : ℝ) * (C_RU * C_BR) :=
              (norm_add_le _ _).trans (add_le_add le_rfl href)
            exact mul_le_mul hentry (hV_entry na k) (norm_nonneg _) (by positivity)
        _ ≤ A_lin * ((L : ℝ) + 1) := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
            have hD_le : ∑ na : Fin N × Fin Na, ‖H_D k na‖ ≤ C_D :=
              Finset.single_le_sum
                (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)) (Finset.mem_univ k)
            have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
            dsimp only [A_lin]
            have hinner : (∑ na : Fin N × Fin Na, ‖H_D k na‖) +
                (N : ℝ) * (Na : ℝ) * ((M : ℝ) * (L : ℝ) * (C_RU * C_BR)) ≤
                ((N : ℝ) * (Na : ℝ) * (M : ℝ) * C_RU * C_BR + C_D) * ((L : ℝ) + 1) := by
              have hterm : (0 : ℝ) ≤ (N : ℝ) * (Na : ℝ) * (M : ℝ) * C_RU * C_BR := by positivity
              have hCDL : 0 ≤ C_D * (L : ℝ) := mul_nonneg hCD_nn hL_nn
              nlinarith
            have hmul := mul_le_mul_of_nonneg_right hinner hCV_nn
            have hcomm :
                ((N : ℝ) * (Na : ℝ) * (M : ℝ) * C_RU * C_BR + C_D) * ((L : ℝ) + 1) * C_V =
                ((N : ℝ) * (Na : ℝ) * (M : ℝ) * C_RU * C_BR + C_D) * C_V * ((L : ℝ) + 1) := by
              ring
            linarith
    -- Bound sumRate
    have hrate_bd : sumRate (equivChannel H_D (H_RU L) (Q L) (H_BR L)) (V_D L) σ ≤
        (K : ℝ) * Real.logb 2 (1 + C_snr * ((L : ℝ) + 1) ^ 2) := by
      rw [sumRate_def]
      calc ∑ k : Fin K, userRate (equivChannel H_D (H_RU L) (Q L) (H_BR L)) (V_D L) σ k
          ≤ ∑ _k : Fin K, Real.logb 2 (1 + C_snr * ((L : ℝ) + 1) ^ 2) := by
            refine Finset.sum_le_sum (fun k _ ↦ ?_)
            rw [userRate_def]
            refine Real.logb_le_logb_of_le one_lt_two
              (by linarith [userSINR_nonneg (equivChannel H_D (H_RU L) (Q L) (H_BR L)) (V_D L) σ k])
              ?_
            rw [userSINR_def]
            have hint_nn : 0 ≤ interferencePower
                (equivChannel H_D (H_RU L) (Q L) (H_BR L)) (V_D L) k :=
              interferencePower_nonneg _ _ k
            have hsinr_le : ‖userChannelGain (equivChannel H_D (H_RU L) (Q L) (H_BR L))
                (V_D L) k k‖ ^ 2 /
                (interferencePower (equivChannel H_D (H_RU L) (Q L) (H_BR L)) (V_D L) k + σ ^ 2) ≤
                C_snr * ((L : ℝ) + 1) ^ 2 := by
              have hnum_sq : ‖userChannelGain (equivChannel H_D (H_RU L) (Q L) (H_BR L))
                  (V_D L) k k‖ ^ 2 ≤ (A_lin * ((L : ℝ) + 1)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hgain_bd k) 2
              calc ‖userChannelGain (equivChannel H_D (H_RU L) (Q L) (H_BR L)) (V_D L) k k‖ ^ 2 /
                    (interferencePower (equivChannel H_D (H_RU L) (Q L) (H_BR L)) (V_D L) k +
                      σ ^ 2)
                  ≤ ‖userChannelGain (equivChannel H_D (H_RU L) (Q L) (H_BR L)) (V_D L) k k‖ ^ 2 /
                    σ ^ 2 :=
                    div_le_div_of_nonneg_left (sq_nonneg _) hσ2 (by linarith)
                _ ≤ (A_lin * ((L : ℝ) + 1)) ^ 2 / σ ^ 2 :=
                    div_le_div_of_nonneg_right hnum_sq hσ2.le
                _ = C_snr * ((L : ℝ) + 1) ^ 2 := by dsimp only [C_snr]; ring
            linarith
        _ = (K : ℝ) * Real.logb 2 (1 + C_snr * ((L : ℝ) + 1) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [energyEfficiency_def]
    have hnum_nn : 0 ≤ B * sumRate (equivChannel H_D (H_RU L) (Q L) (H_BR L)) (V_D L) σ :=
      mul_nonneg hB (sumRate_nonneg _ _ _)
    calc B * sumRate (equivChannel H_D (H_RU L) (Q L) (H_BR L)) (V_D L) σ /
            totalPower ω P_B P_R L P_U (V_D L)
        ≤ B * sumRate (equivChannel H_D (H_RU L) (Q L) (H_BR L)) (V_D L) σ /
            (P_const + (L : ℝ) * S_R) :=
          div_le_div_of_nonneg_left hnum_nn hstat_pos htot_ge
      _ ≤ B * ((K : ℝ) * Real.logb 2 (1 + C_snr * ((L : ℝ) + 1) ^ 2)) /
            (P_const + (L : ℝ) * S_R) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrate_bd hB) hstat_pos.le

/-! ## Section V-B-3 & Appendix D: Small-Size Unimodal Model -/

/-- Energy efficiency as a function of RIS size $L$ in the small/moderate-$L$ regime:
$\eta(L) = B \log_2(A_0 L) / (P_0 + M P_R L)$, where $P_0 = \omega \sum_{k=1}^K p_k + K P_U + N P_B$
and $A_0 = \frac{M}{K} \omega \sum_{k=1}^K a_k$. -/
noncomputable def smallSizeEERISSize (B P₀ M P_R A₀ L : ℝ) : ℝ :=
  B * Real.logb 2 (A₀ * L) / (P₀ + M * P_R * L)

theorem smallSizeEERISSize_def (B P₀ M P_R A₀ L : ℝ) :
    smallSizeEERISSize B P₀ M P_R A₀ L =
      B * Real.logb 2 (A₀ * L) / (P₀ + M * P_R * L) := by rfl

/-- Numerator $g(L)$ of the derivative of `smallSizeEERISSize B P₀ M P_R A₀` with respect to $L$:
$g(L) = \frac{B}{\ln 2} P_0 + [(L - L \ln L)\frac{B}{\ln 2} - L B \log_2 A_0] M P_R$. -/
noncomputable def sizeDerivNum (B P₀ M P_R A₀ L : ℝ) : ℝ :=
  (B / Real.log 2) * P₀ +
    ((L - L * Real.log L) * (B / Real.log 2) - L * B * Real.logb 2 A₀) * (M * P_R)

theorem sizeDerivNum_def (B P₀ M P_R A₀ L : ℝ) :
    sizeDerivNum B P₀ M P_R A₀ L =
      (B / Real.log 2) * P₀ +
        ((L - L * Real.log L) * (B / Real.log 2) - L * B * Real.logb 2 A₀) * (M * P_R) := by rfl

/-- Denominator of the derivative of `smallSizeEERISSize B P₀ M P_R A₀` with respect to $L$:
$L P_0^2 + 2 L^2 M P_R P_0 + L^3 M^2 P_R^2$. -/
def sizeDerivDen (P₀ M P_R L : ℝ) : ℝ :=
  L * P₀ ^ 2 + 2 * L ^ 2 * (M * P_R) * P₀ + L ^ 3 * (M * P_R) ^ 2

theorem sizeDerivDen_def (P₀ M P_R L : ℝ) :
    sizeDerivDen P₀ M P_R L =
      L * P₀ ^ 2 + 2 * L ^ 2 * (M * P_R) * P₀ + L ^ 3 * (M * P_R) ^ 2 := by rfl

/-- The denominator `sizeDerivDen P₀ M P_R L` factors as $L (P_0 + M P_R L)^2$. -/
@[simp, grind =]
theorem sizeDerivDen_eq_mul_sq (P₀ M P_R L : ℝ) :
    sizeDerivDen P₀ M P_R L = L * (P₀ + M * P_R * L) ^ 2 := by
  unfold sizeDerivDen; ring

/-- The denominator `sizeDerivDen P₀ M P_R L` is strictly positive whenever $L > 0$ and
$P_0 + M P_R L \ne 0$. -/
theorem sizeDerivDen_pos {P₀ M P_R L : ℝ}
    (hL : 0 < L) (hden : P₀ + M * P_R * L ≠ 0) :
    0 < sizeDerivDen P₀ M P_R L := by
  rw [sizeDerivDen_eq_mul_sq]; exact mul_pos hL (sq_pos_of_ne_zero hden)

/-- Derivative of `smallSizeEERISSize B P₀ M P_R A₀` with respect to $L$ at any $L > 0$ with
$A_0 > 0$ and $P_0 + M P_R L \ne 0$. -/
theorem hasDerivAt_smallSizeEERISSize (B P₀ M P_R A₀ L : ℝ)
    (hL : 0 < L) (hA₀ : 0 < A₀) (hden : P₀ + M * P_R * L ≠ 0) :
    HasDerivAt (smallSizeEERISSize B P₀ M P_R A₀)
      (sizeDerivNum B P₀ M P_R A₀ L / sizeDerivDen P₀ M P_R L) L := by
  have hlog : HasDerivAt (fun x : ℝ => Real.log (A₀ * x)) ((A₀ * 1) / (A₀ * L)) L :=
    ((hasDerivAt_id L).const_mul A₀).log (mul_pos hA₀ hL).ne'
  have hnum : HasDerivAt (fun x : ℝ => B * Real.logb 2 (A₀ * x))
      (B * (((A₀ * 1) / (A₀ * L)) / Real.log 2)) L := by
    unfold Real.logb
    exact (hlog.div_const (Real.log 2)).const_mul B
  have hlin : HasDerivAt (fun x : ℝ => P₀ + M * P_R * x) (M * P_R) L := by
    simpa using ((hasDerivAt_id L).const_mul (M * P_R)).const_add P₀
  refine (hnum.div hlin hden).congr_deriv ?_
  rw [sizeDerivDen_eq_mul_sq, sizeDerivNum, Real.logb_mul hA₀.ne' hL.ne']
  unfold Real.logb
  have hLne : L ≠ 0 := hL.ne'
  have hA₀ne : A₀ ≠ 0 := hA₀.ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hLne, hA₀ne, hden, hlog2]; ring

/-- Value of `deriv (smallSizeEERISSize B P₀ M P_R A₀)` at $L > 0$ when $A_0 > 0$ and
$P_0 + M P_R L \ne 0$. -/
theorem deriv_smallSizeEERISSize (B P₀ M P_R A₀ L : ℝ)
    (hL : 0 < L) (hA₀ : 0 < A₀) (hden : P₀ + M * P_R * L ≠ 0) :
    deriv (smallSizeEERISSize B P₀ M P_R A₀) L =
      sizeDerivNum B P₀ M P_R A₀ L / sizeDerivDen P₀ M P_R L :=
  (hasDerivAt_smallSizeEERISSize B P₀ M P_R A₀ L hL hA₀ hden).deriv

/-- Algebraic rewriting of `sizeDerivNum` for $A_0 > 0$ and $L > 0$:
$g(L) = \frac{B}{\ln 2}(P_0 + M P_R L (1 - \ln(A_0 L)))$. -/
theorem sizeDerivNum_eq_one_sub_log_mul (B P₀ M P_R A₀ L : ℝ)
    (hA₀ : 0 < A₀) (hL : 0 < L) :
    sizeDerivNum B P₀ M P_R A₀ L =
      (B / Real.log 2) * (P₀ + M * P_R * L * (1 - Real.log (A₀ * L))) := by
  unfold sizeDerivNum Real.logb
  rw [Real.log_mul hA₀.ne' hL.ne']; ring

/-- At $L = 1$, for $B > 0$, $g(1) = \mathrm{sizeDerivNum}\ B\ P_0\ M\ P_R\ A_0\ 1 > 0$ is
equivalent to $\ln(A_0) M P_R < P_0 + M P_R$. -/
theorem sizeDerivNum_one_pos_iff {B P₀ M P_R A₀ : ℝ} (hB : 0 < B) :
    0 < sizeDerivNum B P₀ M P_R A₀ 1 ↔ Real.log A₀ * (M * P_R) < P₀ + M * P_R := by
  unfold sizeDerivNum Real.logb
  rw [Real.log_one]
  have hBdiv : 0 < B / Real.log 2 := div_pos hB (Real.log_pos one_lt_two)
  have hid : (B / Real.log 2) * P₀ +
      ((1 - 1 * 0) * (B / Real.log 2) - 1 * B * (Real.log A₀ / Real.log 2)) * (M * P_R) =
      (B / Real.log 2) * ((P₀ + M * P_R) - Real.log A₀ * (M * P_R)) := by ring
  rw [hid, mul_pos_iff_of_pos_left hBdiv, sub_pos]

/-- Under the sufficient static-power ratio condition
$\mathcal{P}_s / (M P_R) > \ln(\mathrm{snrUpper})$, where $P_0 + M P_R =
P_{\mathrm{tx}} + \mathcal{P}_s$ with $P_{\mathrm{tx}} \ge 0$, $M P_R > 0$, and
$0 < A_0 \le \mathrm{snrUpper}$, the derivative numerator at $L = 1$ is strictly positive. -/
theorem sizeDerivNum_one_pos_of_static_ratio
    {B P_tx P_s M P_R A₀ snrUpper : ℝ}
    (hB : 0 < B) (hPtx : 0 ≤ P_tx) (hMPR : 0 < M * P_R)
    (hA₀ : 0 < A₀) (hA₀_le : A₀ ≤ snrUpper)
    (hratio : Real.log snrUpper < P_s / (M * P_R)) :
    0 < sizeDerivNum B (P_tx + P_s - M * P_R) M P_R A₀ 1 := by
  rw [sizeDerivNum_one_pos_iff hB]
  have h1 : Real.log A₀ * (M * P_R) ≤ Real.log snrUpper * (M * P_R) :=
    mul_le_mul_of_nonneg_right (Real.log_le_log hA₀ hA₀_le) hMPR.le
  have h2 : Real.log snrUpper * (M * P_R) < P_s := (lt_div_iff₀ hMPR).mp hratio
  linarith

/-- Derivative of `sizeDerivNum B P₀ M P_R A₀` at $L > 0$ for $A_0 > 0$:
$g'(L) = - B M P_R \log_2(A_0 L)$. -/
theorem hasDerivAt_sizeDerivNum (B P₀ M P_R A₀ L : ℝ)
    (hL : 0 < L) (hA₀ : 0 < A₀) :
    HasDerivAt (sizeDerivNum B P₀ M P_R A₀)
      (-B * (M * P_R) * Real.logb 2 (A₀ * L)) L := by
  unfold sizeDerivNum
  have h1 : HasDerivAt (fun x : ℝ => (x - x * Real.log x) * (B / Real.log 2))
      ((-Real.log L) * (B / Real.log 2)) L :=
    (hasDerivAt_sub_mul_log_risSize hL.ne').mul_const (B / Real.log 2)
  have h2 : HasDerivAt (fun x : ℝ => x * B * Real.logb 2 A₀)
      (1 * B * Real.logb 2 A₀) L := by
    simpa [mul_assoc] using (hasDerivAt_id L).mul_const (B * Real.logb 2 A₀)
  refine (((h1.sub h2).mul_const (M * P_R)).const_add ((B / Real.log 2) * P₀)).congr_deriv ?_
  rw [Real.logb_mul hA₀.ne' hL.ne']
  unfold Real.logb; ring

/-- On $[\max(1, A_0^{-1}), \infty)$, `sizeDerivNum B P₀ M P_R A₀` is strictly decreasing when
$B > 0$, $M > 0$, $P_R > 0$, and $A_0 > 0$. -/
theorem strictAntiOn_sizeDerivNum_Ici {B P₀ M P_R A₀ : ℝ}
    (hB : 0 < B) (hM : 0 < M) (hPR : 0 < P_R) (hA₀ : 0 < A₀) :
    StrictAntiOn (sizeDerivNum B P₀ M P_R A₀) (Ici (max 1 A₀⁻¹)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (max 1 A₀⁻¹)) ?_ ?_
  · intro x hx
    have hxpos : 0 < x := zero_lt_one.trans_le ((le_max_left 1 A₀⁻¹).trans hx)
    exact (hasDerivAt_sizeDerivNum B P₀ M P_R A₀ x hxpos hA₀).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hxpos : 0 < x := zero_lt_one.trans_le ((le_max_left 1 A₀⁻¹).trans hx.le)
    rw [(hasDerivAt_sizeDerivNum B P₀ M P_R A₀ x hxpos hA₀).deriv]
    have hx_gt : A₀⁻¹ < x := (le_max_right 1 A₀⁻¹).trans_lt hx
    have hAx : 1 < A₀ * x := by
      rw [← mul_inv_cancel₀ hA₀.ne']
      exact mul_lt_mul_of_pos_left hx_gt hA₀
    have hlogb : 0 < Real.logb 2 (A₀ * x) := Real.logb_pos one_lt_two hAx
    have hBMPR : 0 < B * (M * P_R) := by positivity
    nlinarith

/-- On $(0, A_0^{-1}]$, `sizeDerivNum B P₀ M P_R A₀` is strictly positive whenever $B > 0$,
$P_0 > 0$, $M > 0$, $P_R > 0$, and $A_0 > 0$. -/
theorem sizeDerivNum_pos_of_le_inv {B P₀ M P_R A₀ L : ℝ}
    (hB : 0 < B) (hP₀ : 0 < P₀) (hM : 0 < M) (hPR : 0 < P_R) (hA₀ : 0 < A₀)
    (hLpos : 0 < L) (hLle : L ≤ A₀⁻¹) :
    0 < sizeDerivNum B P₀ M P_R A₀ L := by
  rw [sizeDerivNum_eq_one_sub_log_mul B P₀ M P_R A₀ L hA₀ hLpos]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hAL_le : A₀ * L ≤ 1 :=
    (mul_le_mul_of_nonneg_left hLle hA₀.le).trans_eq (mul_inv_cancel₀ hA₀.ne')
  have hlog_nonpos : Real.log (A₀ * L) ≤ 0 := Real.log_nonpos (mul_pos hA₀ hLpos).le hAL_le
  have h1 : 0 < 1 - Real.log (A₀ * L) := by linarith
  positivity

/-- Existence and uniqueness of the optimal RIS size $L^* > 1$ solving
$\mathrm{sizeDerivNum}\ B\ P_0\ M\ P_R\ A_0\ L^* = 0$ whenever $B > 0$, $P_0 > 0$, $M > 0$,
$P_R > 0$, $A_0 > 0$, and $g(1) = \mathrm{sizeDerivNum}\ B\ P_0\ M\ P_R\ A_0\ 1 > 0$. -/
theorem existsUnique_optimalRISSize {B P₀ M P_R A₀ : ℝ}
    (hB : 0 < B) (hP₀ : 0 < P₀) (hM : 0 < M) (hPR : 0 < P_R) (hA₀ : 0 < A₀)
    (h1_pos : 0 < sizeDerivNum B P₀ M P_R A₀ 1) :
    ∃! L : ℝ, 1 ≤ L ∧ sizeDerivNum B P₀ M P_R A₀ L = 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let L₀ := max 1 A₀⁻¹
  have hL₀_ge_one : 1 ≤ L₀ := le_max_left 1 A₀⁻¹
  have hL₀_pos : 0 < L₀ := zero_lt_one.trans_le hL₀_ge_one
  have h_lo_pos : 0 < sizeDerivNum B P₀ M P_R A₀ L₀ := by
    rcases le_total A₀⁻¹ 1 with hle | hge
    · rwa [show L₀ = 1 from max_eq_left hle]
    · rw [show L₀ = A₀⁻¹ from max_eq_right hge]
      exact sizeDerivNum_pos_of_le_inv hB hP₀ hM hPR hA₀ (inv_pos.mpr hA₀) le_rfl
  let Lhi := L₀ * Real.exp (2 + |Real.log (A₀ * L₀)| + P₀ / (M * P_R * L₀))
  have hexp_gt : 1 < Real.exp (2 + |Real.log (A₀ * L₀)| + P₀ / (M * P_R * L₀)) := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)
  have hLhi_gt : L₀ < Lhi := lt_mul_of_one_lt_right hL₀_pos hexp_gt
  have hLhi_pos : 0 < Lhi := hL₀_pos.trans hLhi_gt
  have h_hi_neg : sizeDerivNum B P₀ M P_R A₀ Lhi < 0 := by
    rw [sizeDerivNum_eq_one_sub_log_mul B P₀ M P_R A₀ Lhi hA₀ hLhi_pos]
    have hAL : A₀ * Lhi =
        (A₀ * L₀) * Real.exp (2 + |Real.log (A₀ * L₀)| + P₀ / (M * P_R * L₀)) := by ring
    rw [hAL, Real.log_mul (mul_pos hA₀ hL₀_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
    have h1_sub : 1 - (Real.log (A₀ * L₀) +
        (2 + |Real.log (A₀ * L₀)| + P₀ / (M * P_R * L₀))) ≤ -1 - P₀ / (M * P_R * L₀) := by
      linarith [neg_abs_le (Real.log (A₀ * L₀))]
    have hneg_rhs : -1 - P₀ / (M * P_R * L₀) < 0 := by
      have : 0 < P₀ / (M * P_R * L₀) := by positivity
      linarith
    have hmul1 : Lhi * (1 - (Real.log (A₀ * L₀) +
        (2 + |Real.log (A₀ * L₀)| + P₀ / (M * P_R * L₀)))) ≤ L₀ * (-1 - P₀ / (M * P_R * L₀)) :=
      (mul_le_mul_of_nonneg_left h1_sub hLhi_pos.le).trans
        (mul_le_mul_of_nonpos_right hLhi_gt.le hneg_rhs.le)
    have hmul2 : P₀ + M * P_R * Lhi * (1 - (Real.log (A₀ * L₀) +
        (2 + |Real.log (A₀ * L₀)| + P₀ / (M * P_R * L₀)))) ≤
        P₀ + M * P_R * (L₀ * (-1 - P₀ / (M * P_R * L₀))) := by
      linarith [mul_le_mul_of_nonneg_left hmul1 (show 0 ≤ M * P_R by positivity)]
    have hid : P₀ + M * P_R * (L₀ * (-1 - P₀ / (M * P_R * L₀))) = -M * P_R * L₀ := by
      field_simp [hM.ne', hPR.ne', hL₀_pos.ne']; ring
    rw [hid] at hmul2
    have hneg_inner : P₀ + M * P_R * Lhi * (1 - (Real.log (A₀ * L₀) +
        (2 + |Real.log (A₀ * L₀)| + P₀ / (M * P_R * L₀)))) < 0 := by
      have : 0 < M * P_R * L₀ := by positivity
      linarith
    exact mul_neg_of_pos_of_neg (div_pos hB hlog2) hneg_inner
  have hcont : ContinuousOn (sizeDerivNum B P₀ M P_R A₀) (Icc L₀ Lhi) := fun x hx =>
    (hasDerivAt_sizeDerivNum B P₀ M P_R A₀ x
      (hL₀_pos.trans_le hx.1) hA₀).continuousAt.continuousWithinAt
  obtain ⟨L_star, hL_mem, hL_eq⟩ :=
    intermediate_value_Icc' hLhi_gt.le hcont ⟨h_hi_neg.le, h_lo_pos.le⟩
  refine ⟨L_star, ⟨hL₀_ge_one.trans hL_mem.1, hL_eq⟩, ?_⟩
  rintro L ⟨hL1, hL_zero⟩
  have hL_ge : L₀ ≤ L := by
    by_contra hlt; push Not at hlt
    have hL_lt_inv : L < A₀⁻¹ := by
      rcases le_total 1 A₀⁻¹ with h | h
      · simpa [L₀, max_eq_right h] using hlt
      · have : L₀ = 1 := max_eq_left h; linarith
    linarith [sizeDerivNum_pos_of_le_inv hB hP₀ hM hPR hA₀
      (zero_lt_one.trans_le hL1) hL_lt_inv.le]
  exact (strictAntiOn_sizeDerivNum_Ici hB hM hPR hA₀).injOn hL_ge hL_mem.1
    (hL_zero.trans hL_eq.symm)

/-- Any root $L^* \ge 1$ of `sizeDerivNum B P₀ M P_R A₀` satisfies $L^* > \max(1, A_0^{-1})$
when $g(1) > 0$. -/
theorem optimalRISSize_gt_max {B P₀ M P_R A₀ L_star : ℝ}
    (hB : 0 < B) (hP₀ : 0 < P₀) (hM : 0 < M) (hPR : 0 < P_R) (hA₀ : 0 < A₀)
    (h1_pos : 0 < sizeDerivNum B P₀ M P_R A₀ 1)
    (hL_star : 1 ≤ L_star) (hroot : sizeDerivNum B P₀ M P_R A₀ L_star = 0) :
    max 1 A₀⁻¹ < L_star := by
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hL_star with rfl | hgt1
  · linarith
  · have h_le_inv : L_star ≤ A₀⁻¹ := by
      rcases le_total 1 A₀⁻¹ with h | h
      · simpa [max_eq_right h] using hle
      · rw [max_eq_left h] at hle; linarith
    linarith [sizeDerivNum_pos_of_le_inv hB hP₀ hM hPR hA₀ (zero_lt_one.trans hgt1) h_le_inv]

/-- For $1 \le L < L^*$, `sizeDerivNum B P₀ M P_R A₀ L` is strictly positive. -/
theorem sizeDerivNum_pos_of_lt {B P₀ M P_R A₀ L_star L : ℝ}
    (hB : 0 < B) (hP₀ : 0 < P₀) (hM : 0 < M) (hPR : 0 < P_R) (hA₀ : 0 < A₀)
    (h1_pos : 0 < sizeDerivNum B P₀ M P_R A₀ 1)
    (hL_star : 1 ≤ L_star) (hroot : sizeDerivNum B P₀ M P_R A₀ L_star = 0)
    (hL1 : 1 ≤ L) (hLlt : L < L_star) :
    0 < sizeDerivNum B P₀ M P_R A₀ L := by
  rcases eq_or_lt_of_le hL1 with rfl | hL_gt1
  · exact h1_pos
  · rcases le_or_gt L (max 1 A₀⁻¹) with hle | hgt
    · have hle_inv : L ≤ A₀⁻¹ := by
        rcases le_total 1 A₀⁻¹ with h | h
        · simpa [max_eq_right h] using hle
        · rw [max_eq_left h] at hle; linarith
      exact sizeDerivNum_pos_of_le_inv hB hP₀ hM hPR hA₀ (zero_lt_one.trans hL_gt1) hle_inv
    · have hstar_gt := optimalRISSize_gt_max hB hP₀ hM hPR hA₀ h1_pos hL_star hroot
      have hanti := strictAntiOn_sizeDerivNum_Ici (P₀ := P₀) hB hM hPR hA₀
        (mem_Ici.mpr hgt.le) (mem_Ici.mpr hstar_gt.le) hLlt
      linarith

/-- For $L > L^*$, `sizeDerivNum B P₀ M P_R A₀ L` is strictly negative. -/
theorem sizeDerivNum_neg_of_gt {B P₀ M P_R A₀ L_star L : ℝ}
    (hB : 0 < B) (hP₀ : 0 < P₀) (hM : 0 < M) (hPR : 0 < P_R) (hA₀ : 0 < A₀)
    (h1_pos : 0 < sizeDerivNum B P₀ M P_R A₀ 1)
    (hL_star : 1 ≤ L_star) (hroot : sizeDerivNum B P₀ M P_R A₀ L_star = 0)
    (hLgt : L_star < L) :
    sizeDerivNum B P₀ M P_R A₀ L < 0 := by
  have hstar_gt := optimalRISSize_gt_max hB hP₀ hM hPR hA₀ h1_pos hL_star hroot
  have hanti := strictAntiOn_sizeDerivNum_Ici (P₀ := P₀) hB hM hPR hA₀
    (mem_Ici.mpr hstar_gt.le) (mem_Ici.mpr (hstar_gt.trans hLgt).le) hLgt
  linarith

/-- For $1 \le L < L^*$, the derivative of `smallSizeEERISSize` at $L$ is strictly positive. -/
theorem smallSizeEERISSize_deriv_pos_of_lt {B P₀ M P_R A₀ L_star L : ℝ}
    (hB : 0 < B) (hP₀ : 0 < P₀) (hM : 0 < M) (hPR : 0 < P_R) (hA₀ : 0 < A₀)
    (h1_pos : 0 < sizeDerivNum B P₀ M P_R A₀ 1)
    (hL_star : 1 ≤ L_star) (hroot : sizeDerivNum B P₀ M P_R A₀ L_star = 0)
    (hL1 : 1 ≤ L) (hLlt : L < L_star) :
    0 < deriv (smallSizeEERISSize B P₀ M P_R A₀) L := by
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hden : P₀ + M * P_R * L ≠ 0 := by positivity
  rw [deriv_smallSizeEERISSize B P₀ M P_R A₀ L hLpos hA₀ hden]
  exact div_pos (sizeDerivNum_pos_of_lt hB hP₀ hM hPR hA₀ h1_pos hL_star hroot hL1 hLlt)
    (sizeDerivDen_pos hLpos hden)

/-- For $L > L^*$, the derivative of `smallSizeEERISSize` at $L$ is strictly negative. -/
theorem smallSizeEERISSize_deriv_neg_of_gt {B P₀ M P_R A₀ L_star L : ℝ}
    (hB : 0 < B) (hP₀ : 0 < P₀) (hM : 0 < M) (hPR : 0 < P_R) (hA₀ : 0 < A₀)
    (h1_pos : 0 < sizeDerivNum B P₀ M P_R A₀ 1)
    (hL_star : 1 ≤ L_star) (hroot : sizeDerivNum B P₀ M P_R A₀ L_star = 0)
    (hLgt : L_star < L) :
    deriv (smallSizeEERISSize B P₀ M P_R A₀) L < 0 := by
  have hLpos : 0 < L := (zero_lt_one.trans_le hL_star).trans hLgt
  have hden : P₀ + M * P_R * L ≠ 0 := by positivity
  rw [deriv_smallSizeEERISSize B P₀ M P_R A₀ L hLpos hA₀ hden]
  exact div_neg_of_neg_of_pos (sizeDerivNum_neg_of_gt hB hP₀ hM hPR hA₀ h1_pos hL_star hroot hLgt)
    (sizeDerivDen_pos hLpos hden)

/-- `smallSizeEERISSize B P₀ M P_R A₀` is strictly increasing on $[1, L^*]$. -/
theorem smallSizeEERISSize_strictMonoOn_Icc {B P₀ M P_R A₀ L_star : ℝ}
    (hB : 0 < B) (hP₀ : 0 < P₀) (hM : 0 < M) (hPR : 0 < P_R) (hA₀ : 0 < A₀)
    (h1_pos : 0 < sizeDerivNum B P₀ M P_R A₀ 1)
    (hL_star : 1 ≤ L_star) (hroot : sizeDerivNum B P₀ M P_R A₀ L_star = 0) :
    StrictMonoOn (smallSizeEERISSize B P₀ M P_R A₀) (Icc 1 L_star) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 1 L_star) ?_ ?_
  · intro x hx
    have hxpos : 0 < x := zero_lt_one.trans_le hx.1
    have hden : P₀ + M * P_R * x ≠ 0 := by positivity
    exact (hasDerivAt_smallSizeEERISSize B P₀ M P_R A₀ x
      hxpos hA₀ hden).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact smallSizeEERISSize_deriv_pos_of_lt hB hP₀ hM hPR hA₀ h1_pos hL_star hroot hx.1.le hx.2

/-- `smallSizeEERISSize B P₀ M P_R A₀` is strictly decreasing on $[L^*, \infty)$. -/
theorem smallSizeEERISSize_strictAntiOn_Ici {B P₀ M P_R A₀ L_star : ℝ}
    (hB : 0 < B) (hP₀ : 0 < P₀) (hM : 0 < M) (hPR : 0 < P_R) (hA₀ : 0 < A₀)
    (h1_pos : 0 < sizeDerivNum B P₀ M P_R A₀ 1)
    (hL_star : 1 ≤ L_star) (hroot : sizeDerivNum B P₀ M P_R A₀ L_star = 0) :
    StrictAntiOn (smallSizeEERISSize B P₀ M P_R A₀) (Ici L_star) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici L_star) ?_ ?_
  · intro x hx
    have hxpos : 0 < x := (zero_lt_one.trans_le hL_star).trans_le hx
    have hden : P₀ + M * P_R * x ≠ 0 := by positivity
    exact (hasDerivAt_smallSizeEERISSize B P₀ M P_R A₀ x
      hxpos hA₀ hden).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact smallSizeEERISSize_deriv_neg_of_gt hB hP₀ hM hPR hA₀ h1_pos hL_star hroot hx

/-- As $L \to \infty$, `smallSizeEERISSize B P₀ M P_R A₀ L` tends to $0$ whenever $M P_R \ne 0$
and $A_0 > 0$. -/
theorem tendsto_smallSizeEERISSize_atTop (B P₀ M P_R A₀ : ℝ)
    (hMPR : M * P_R ≠ 0) (hA₀ : 0 < A₀) :
    Tendsto (smallSizeEERISSize B P₀ M P_R A₀) atTop (𝓝 0) := by
  have hnum : Tendsto (fun L : ℝ =>
      (B / Real.log 2) * (Real.log L / L) + (B * Real.log A₀ / Real.log 2) * L⁻¹)
      atTop (𝓝 ((B / Real.log 2) * 0 + (B * Real.log A₀ / Real.log 2) * 0)) :=
    (tendsto_log_div_id_atTop_risSize.const_mul _).add (tendsto_inv_atTop_zero.const_mul _)
  have hden : Tendsto (fun L : ℝ => M * P_R + P₀ * L⁻¹) atTop (𝓝 (M * P_R + P₀ * 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul P₀)
  rw [show M * P_R + P₀ * 0 = M * P_R by ring] at hden
  have hdiv := hnum.div hden hMPR
  rw [show ((B / Real.log 2) * 0 + (B * Real.log A₀ / Real.log 2) * 0) / (M * P_R) = 0 by ring]
    at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  unfold smallSizeEERISSize Real.logb
  rw [Real.log_mul hA₀.ne' hL.ne']
  have hLne : L ≠ 0 := hL.ne'
  have h1 : L * L⁻¹ = 1 := mul_inv_cancel₀ hLne
  have hnum_eq : (B / Real.log 2) * (Real.log L / L) + (B * Real.log A₀ / Real.log 2) * L⁻¹ =
      (B * ((Real.log A₀ + Real.log L) / Real.log 2)) * L⁻¹ := by
    rw [div_eq_mul_inv (Real.log L) L]; ring
  have hden_eq : M * P_R + P₀ * L⁻¹ = (P₀ + M * P_R * L) * L⁻¹ := by
    linear_combination (-M * P_R) * h1
  change ((B / Real.log 2) * (Real.log L / L) + (B * Real.log A₀ / Real.log 2) * L⁻¹) /
      (M * P_R + P₀ * L⁻¹) =
    B * ((Real.log A₀ + Real.log L) / Real.log 2) / (P₀ + M * P_R * L)
  rw [hnum_eq, hden_eq, mul_div_mul_right _ _ (inv_ne_zero hLne)]

/-- Combined unimodal behavior of the RIS-size energy efficiency `smallSizeEERISSize`: under the
threshold condition $g(1) > 0$, there exists a unique optimal size $L^* > 1$ such that the energy
efficiency is strictly increasing on $[1, L^*]$, strictly decreasing on $[L^*, \infty)$, and tends
to $0$ as $L \to \infty$. -/
theorem smallSizeEERISSize_unimodal_and_tendsto_zero {B P₀ M P_R A₀ : ℝ}
    (hB : 0 < B) (hP₀ : 0 < P₀) (hM : 0 < M) (hPR : 0 < P_R) (hA₀ : 0 < A₀)
    (h1_pos : 0 < sizeDerivNum B P₀ M P_R A₀ 1) :
    ∃ L_star : ℝ, 1 < L_star ∧
      sizeDerivNum B P₀ M P_R A₀ L_star = 0 ∧
      StrictMonoOn (smallSizeEERISSize B P₀ M P_R A₀) (Icc 1 L_star) ∧
      StrictAntiOn (smallSizeEERISSize B P₀ M P_R A₀) (Ici L_star) ∧
      Tendsto (smallSizeEERISSize B P₀ M P_R A₀) atTop (𝓝 0) := by
  obtain ⟨L_star, ⟨hL1, hroot⟩, _⟩ := existsUnique_optimalRISSize hB hP₀ hM hPR hA₀ h1_pos
  have hgt1 : 1 < L_star :=
    (le_max_left 1 A₀⁻¹).trans_lt (optimalRISSize_gt_max hB hP₀ hM hPR hA₀ h1_pos hL1 hroot)
  refine ⟨L_star, hgt1, hroot,
    smallSizeEERISSize_strictMonoOn_Icc hB hP₀ hM hPR hA₀ h1_pos hL1 hroot,
    smallSizeEERISSize_strictAntiOn_Ici hB hP₀ hM hPR hA₀ h1_pos hL1 hroot,
    tendsto_smallSizeEERISSize_atTop B P₀ M P_R A₀ (mul_pos hM hPR).ne' hA₀⟩

/-! ## Appendix D: Omitted-$ML$ Refutation, Exact Multi-User Model & Counterexample -/

/-- Refutation of the intermediate approximation dropping $M L$ from the numerator logarithm:
$L \mapsto B \log_2(1 + (\sum_{k=1}^K a_k) / K) / (P_0 + M P_R L)$ has a constant positive numerator
and strictly increasing denominator, so it is strictly decreasing on $[0, \infty)$ whenever
$B > 0$, $P_0 > 0$, $M P_R > 0$, $K > 0$, and $\sum_{k=1}^K a_k > 0$. -/
theorem droppedML_strictAntiOn_Ici {B P₀ M P_R : ℝ} {K : ℕ} {a : Fin K → ℝ}
    (hB : 0 < B) (hP₀ : 0 < P₀) (hMPR : 0 < M * P_R) (hK : 0 < K)
    (ha_sum : 0 < ∑ k : Fin K, a k) :
    StrictAntiOn
      (fun L : ℝ ↦ B * Real.logb 2 (1 + (∑ k : Fin K, a k) / (K : ℝ)) / (P₀ + M * P_R * L))
      (Ici 0) := by
  intro x hx y hy hxy
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hnum : 0 < B * Real.logb 2 (1 + (∑ k : Fin K, a k) / (K : ℝ)) :=
    mul_pos hB (Real.logb_pos one_lt_two (by linarith [div_pos ha_sum hKpos]))
  have hdx : 0 < P₀ + M * P_R * x := by
    have : 0 ≤ M * P_R * x := mul_nonneg hMPR.le hx
    linarith
  have hdlt : P₀ + M * P_R * x < P₀ + M * P_R * y := by nlinarith
  exact div_lt_div_of_pos_left hnum hdx hdlt

/-- Exact multi-user RIS-size energy efficiency prior to dropping $M L$:
$\eta_{\mathrm{multi}}(L) = B \sum_{k=1}^K \log_2(1 + M L a_k) / (P_0 + M P_R L)$. -/
noncomputable def exactMultiUserEERISSize
    (B : ℝ) {K : ℕ} (M : ℝ) (a : Fin K → ℝ) (P₀ P_R L : ℝ) : ℝ :=
  B * (∑ k : Fin K, Real.logb 2 (1 + M * L * a k)) / (P₀ + M * P_R * L)

theorem exactMultiUserEERISSize_def
    (B : ℝ) {K : ℕ} (M : ℝ) (a : Fin K → ℝ) (P₀ P_R L : ℝ) :
    exactMultiUserEERISSize B M a P₀ P_R L =
      B * (∑ k : Fin K, Real.logb 2 (1 + M * L * a k)) / (P₀ + M * P_R * L) := by rfl

/-- Exact derivative numerator of `exactMultiUserEERISSize B M a P₀ P_R` (up to the positive factor
$B / \ln 2$):
$g_{\mathrm{exact}}(L) = (P_0 + M P_R L) \sum_{k=1}^K \frac{M a_k}{1 + M L a_k}
- M P_R \sum_{k=1}^K \ln(1 + M L a_k)$. -/
noncomputable def exactSizeDerivNum
    {K : ℕ} (M : ℝ) (a : Fin K → ℝ) (P₀ P_R L : ℝ) : ℝ :=
  (P₀ + M * P_R * L) * (∑ k : Fin K, (M * a k) / (1 + M * L * a k)) -
    M * P_R * (∑ k : Fin K, Real.log (1 + M * L * a k))

theorem exactSizeDerivNum_def {K : ℕ} (M : ℝ) (a : Fin K → ℝ) (P₀ P_R L : ℝ) :
    exactSizeDerivNum M a P₀ P_R L =
      (P₀ + M * P_R * L) * (∑ k : Fin K, (M * a k) / (1 + M * L * a k)) -
        M * P_R * (∑ k : Fin K, Real.log (1 + M * L * a k)) := by rfl

/-- Exact derivative of `exactMultiUserEERISSize B M a P₀ P_R` at any $L \ge 0$ when $M > 0$,
$P_0 > 0$, $P_R > 0$, and $a_k > 0$ for all $k$. -/
theorem hasDerivAt_exactMultiUserEERISSize {B M P₀ P_R L : ℝ} {K : ℕ} {a : Fin K → ℝ}
    (hM : 0 < M) (hP₀ : 0 < P₀) (hPR : 0 < P_R) (ha : ∀ k, 0 < a k) (hL : 0 ≤ L) :
    HasDerivAt (exactMultiUserEERISSize B M a P₀ P_R)
      ((B / Real.log 2) * exactSizeDerivNum M a P₀ P_R L / (P₀ + M * P_R * L) ^ 2) L := by
  have hden : 0 < P₀ + M * P_R * L := by positivity
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasDerivAt (fun x : ℝ ↦ Real.logb 2 (1 + M * x * a k))
        (((M * a k) / (1 + M * L * a k)) / Real.log 2) L := by
    intro k _
    have hpos : 0 < 1 + M * L * a k := by have := ha k; positivity
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + M * x * a k) (M * a k) L := by
      have h1 : HasDerivAt (fun x : ℝ ↦ M * x * a k) (M * 1 * a k) L :=
        ((hasDerivAt_id L).const_mul M).mul_const (a k)
      simpa using h1.const_add (1 : ℝ)
    unfold Real.logb
    exact (hlin.log hpos.ne').div_const (Real.log 2)
  have hnum := (HasDerivAt.fun_sum hterm).const_mul B
  have hlin : HasDerivAt (fun x : ℝ ↦ P₀ + M * P_R * x) (M * P_R) L := by
    simpa using ((hasDerivAt_id L).const_mul (M * P_R)).const_add P₀
  unfold exactMultiUserEERISSize
  refine (hnum.div hlin hden.ne').congr_deriv ?_
  rw [exactSizeDerivNum]
  unfold Real.logb
  simp_rw [← Finset.sum_div]
  ring

/-- Derivative of `exactSizeDerivNum M a P₀ P_R` at any $L \ge 0$:
$g_{\mathrm{exact}}'(L) = -(P_0 + M P_R L) \sum_{k=1}^K \left(\frac{M a_k}{1 + M L a_k}\right)^2$.
-/
theorem hasDerivAt_exactSizeDerivNum {M P₀ P_R L : ℝ} {K : ℕ} {a : Fin K → ℝ}
    (hM : 0 < M) (ha : ∀ k, 0 < a k) (hL : 0 ≤ L) :
    HasDerivAt (exactSizeDerivNum M a P₀ P_R)
      (-(P₀ + M * P_R * L) * ∑ k : Fin K, ((M * a k) / (1 + M * L * a k)) ^ 2) L := by
  have hpos : ∀ k : Fin K, 0 < 1 + M * L * a k := fun k ↦ by have := ha k; positivity
  have hfrac : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasDerivAt (fun x : ℝ ↦ (M * a k) / (1 + M * x * a k))
        (-((M * a k) / (1 + M * L * a k)) ^ 2) L := by
    intro k _
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + M * x * a k) (M * a k) L := by
      have h1 : HasDerivAt (fun x : ℝ ↦ M * x * a k) (M * 1 * a k) L :=
        ((hasDerivAt_id L).const_mul M).mul_const (a k)
      simpa using h1.const_add (1 : ℝ)
    refine ((hasDerivAt_const L (M * a k)).div hlin (hpos k).ne').congr_deriv ?_
    field_simp [(hpos k).ne']
    ring
  have hlog : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasDerivAt (fun x : ℝ ↦ Real.log (1 + M * x * a k))
        ((M * a k) / (1 + M * L * a k)) L := by
    intro k _
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + M * x * a k) (M * a k) L := by
      have h1 : HasDerivAt (fun x : ℝ ↦ M * x * a k) (M * 1 * a k) L :=
        ((hasDerivAt_id L).const_mul M).mul_const (a k)
      simpa using h1.const_add (1 : ℝ)
    exact hlin.log (hpos k).ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ P₀ + M * P_R * x) (M * P_R) L := by
    simpa using ((hasDerivAt_id L).const_mul (M * P_R)).const_add P₀
  have h2 := HasDerivAt.fun_sum hfrac
  have h3 := (HasDerivAt.fun_sum hlog).const_mul (M * P_R)
  refine ((h1.mul h2).sub h3).congr_deriv ?_
  simp only [Finset.sum_neg_distrib]
  ring

/-- On $[0, \infty)$, `exactSizeDerivNum M a P₀ P_R` is strictly decreasing whenever $M > 0$,
$P_0 > 0$, $P_R > 0$, $K > 0$, and $a_k > 0$ for all $k$. -/
theorem strictAntiOn_exactSizeDerivNum_Ici {M P₀ P_R : ℝ} {K : ℕ} {a : Fin K → ℝ}
    (hM : 0 < M) (hP₀ : 0 < P₀) (hPR : 0 < P_R) (hK : 0 < K) (ha : ∀ k, 0 < a k) :
    StrictAntiOn (exactSizeDerivNum M a P₀ P_R) (Ici 0) := by
  let k₀ : Fin K := ⟨0, hK⟩
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ ?_
  · intro x hx
    exact (hasDerivAt_exactSizeDerivNum hM ha hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hxpos : 0 < x := hx
    rw [(hasDerivAt_exactSizeDerivNum hM ha hxpos.le).deriv]
    have hden : 0 < P₀ + M * P_R * x := by positivity
    have hterm_pos : 0 < ((M * a k₀) / (1 + M * x * a k₀)) ^ 2 := by
      have hak₀ : 0 < a k₀ := ha k₀
      have h1 : 0 < 1 + M * x * a k₀ := by positivity
      positivity
    have hsum_pos : 0 < ∑ k : Fin K, ((M * a k) / (1 + M * x * a k)) ^ 2 :=
      Finset.sum_pos' (fun k _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, hterm_pos⟩
    nlinarith

/-- As $L \to \infty$, `exactMultiUserEERISSize B M a P₀ P_R L` tends to $0$ whenever $M > 0$,
$P_R > 0$, and $a_k > 0$ for all $k$. -/
theorem tendsto_exactMultiUserEERISSize_atTop {B M P₀ P_R : ℝ} {K : ℕ} {a : Fin K → ℝ}
    (hM : 0 < M) (hPR : 0 < P_R) (ha : ∀ k, 0 < a k) :
    Tendsto (exactMultiUserEERISSize B M a P₀ P_R) atTop (𝓝 0) := by
  have hMPR : M * P_R ≠ 0 := (mul_pos hM hPR).ne'
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      Tendsto (fun L : ℝ ↦ Real.log (1 + M * L * a k) / L) atTop (𝓝 0) := by
    intro k _
    have hcoeff : 0 < M * a k := mul_pos hM (ha k)
    have harg : Tendsto (fun L : ℝ ↦ 1 + M * L * a k) atTop atTop := by
      have hmul : Tendsto (fun L : ℝ ↦ (M * a k) * L) atTop atTop :=
        tendsto_id.const_mul_atTop hcoeff
      exact (tendsto_atTop_add_const_left atTop 1 hmul).congr (fun L ↦ by ring)
    have h1 : Tendsto (fun L : ℝ ↦
        (Real.log (1 + M * L * a k) / (1 + M * L * a k)) * (L⁻¹ + M * a k))
        atTop (𝓝 (0 * (0 + M * a k))) :=
      (tendsto_log_div_id_atTop_risSize.comp harg).mul
        (tendsto_inv_atTop_zero.add tendsto_const_nhds)
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hpos : 0 < 1 + M * L * a k := by have := ha k; positivity
    field_simp [hL.ne', hpos.ne']
  have hnum : Tendsto (fun L : ℝ ↦
      (B / Real.log 2) * ∑ k : Fin K, Real.log (1 + M * L * a k) / L)
      atTop (𝓝 ((B / Real.log 2) * 0)) :=
    (tendsto_finset_sum_zero_risSize Finset.univ hterm).const_mul _
  rw [mul_zero] at hnum
  have hden : Tendsto (fun L : ℝ ↦ P₀ * L⁻¹ + M * P_R) atTop (𝓝 (P₀ * 0 + M * P_R)) :=
    (tendsto_inv_atTop_zero.const_mul P₀).add tendsto_const_nhds
  rw [mul_zero, zero_add] at hden
  have hdiv := hnum.div hden hMPR
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  unfold exactMultiUserEERISSize Real.logb
  have hnum_eq : (B / Real.log 2) * (∑ k : Fin K, Real.log (1 + M * L * a k) / L) =
      (B * ∑ k : Fin K, Real.log (1 + M * L * a k) / Real.log 2) * L⁻¹ := by
    rw [← Finset.sum_div, ← Finset.sum_div]; ring
  have hden_eq : P₀ * L⁻¹ + M * P_R = (P₀ + M * P_R * L) * L⁻¹ := by
    field_simp [hL.ne']
  change ((B / Real.log 2) * ∑ k : Fin K, Real.log (1 + M * L * a k) / L) /
      (P₀ * L⁻¹ + M * P_R) =
    (B * ∑ k : Fin K, Real.log (1 + M * L * a k) / Real.log 2) / (P₀ + M * P_R * L)
  rw [hnum_eq, hden_eq, mul_div_mul_right _ _ (inv_ne_zero hL.ne')]

/-- Sharp sufficient condition for unimodality of `exactMultiUserEERISSize` on $[1, \infty)$:
whenever `0 < exactSizeDerivNum M a P₀ P_R 1`, there exists a unique stationary size $L^* > 1$
such that `exactMultiUserEERISSize` is strictly increasing on $[1, L^*]$, strictly decreasing on
$[L^*, \infty)$, and tends to $0$ as $L \to \infty$. -/
theorem exactMultiUserEERISSize_unimodal_of_derivNum_one_pos
    {B M P₀ P_R : ℝ} {K : ℕ} {a : Fin K → ℝ}
    (hB : 0 < B) (hM : 0 < M) (hP₀ : 0 < P₀) (hPR : 0 < P_R) (hK : 0 < K)
    (ha : ∀ k, 0 < a k) (h1_pos : 0 < exactSizeDerivNum M a P₀ P_R 1) :
    ∃! L_star : ℝ, 1 < L_star ∧ exactSizeDerivNum M a P₀ P_R L_star = 0 ∧
      StrictMonoOn (exactMultiUserEERISSize B M a P₀ P_R) (Icc 1 L_star) ∧
      StrictAntiOn (exactMultiUserEERISSize B M a P₀ P_R) (Ici L_star) ∧
      Tendsto (exactMultiUserEERISSize B M a P₀ P_R) atTop (𝓝 0) := by
  let k₀ : Fin K := ⟨0, hK⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hMPR : 0 < M * P_R := mul_pos hM hPR
  let C : ℝ := (K : ℝ) * (M * P_R) + P₀ * ∑ k : Fin K, M * a k
  have hC_nn : 0 ≤ C := by
    have : 0 ≤ ∑ k : Fin K, M * a k := Finset.sum_nonneg (fun k _ ↦ (mul_pos hM (ha k)).le)
    positivity
  let L_hi : ℝ := max 2 ((1 / (M * a k₀)) * Real.exp (C / (M * P_R) + 1))
  have hLhi_gt1 : 1 < L_hi := by
    linarith [le_max_left 2 ((1 / (M * a k₀)) * Real.exp (C / (M * P_R) + 1))]
  have hLhi_pos : 0 < L_hi := zero_lt_one.trans hLhi_gt1
  have hLhi_neg : exactSizeDerivNum M a P₀ P_R L_hi < 0 := by
    unfold exactSizeDerivNum
    have hterm_le : ∀ k : Fin K,
        (P₀ + M * P_R * L_hi) * ((M * a k) / (1 + M * L_hi * a k)) ≤
          M * P_R + P₀ * (M * a k) := by
      intro k
      have hak : 0 < M * a k := mul_pos hM (ha k)
      have h1 : 1 ≤ 1 + M * L_hi * a k := by nlinarith
      have hpos1 : 0 < 1 + M * L_hi * a k := zero_lt_one.trans_le h1
      have ha_bd : M * P_R * L_hi * ((M * a k) / (1 + M * L_hi * a k)) ≤ M * P_R := by
        rw [show M * P_R * L_hi * ((M * a k) / (1 + M * L_hi * a k)) =
            (M * P_R) * ((M * L_hi * a k) / (1 + M * L_hi * a k)) by ring]
        have hle1 : (M * L_hi * a k) / (1 + M * L_hi * a k) ≤ 1 :=
          (div_le_one hpos1).mpr (by linarith)
        nlinarith
      have hb_bd : P₀ * ((M * a k) / (1 + M * L_hi * a k)) ≤ P₀ * (M * a k) :=
        mul_le_mul_of_nonneg_left (div_le_self hak.le h1) hP₀.le
      linarith
    have hfirst_le : (P₀ + M * P_R * L_hi) *
        (∑ k : Fin K, (M * a k) / (1 + M * L_hi * a k)) ≤ C := by
      rw [Finset.mul_sum]
      calc ∑ k : Fin K, (P₀ + M * P_R * L_hi) * ((M * a k) / (1 + M * L_hi * a k))
          ≤ ∑ k : Fin K, (M * P_R + P₀ * (M * a k)) :=
            Finset.sum_le_sum (fun k _ ↦ hterm_le k)
        _ = C := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
    have hlog_ge : C / (M * P_R) + 1 < ∑ k : Fin K, Real.log (1 + M * L_hi * a k) := by
      have hk0_le : Real.log (1 + M * L_hi * a k₀) ≤
          ∑ k : Fin K, Real.log (1 + M * L_hi * a k) :=
        Finset.single_le_sum (f := fun k : Fin K ↦ Real.log (1 + M * L_hi * a k))
          (fun k _ ↦ Real.log_nonneg (by
            have : 0 ≤ M * L_hi * a k := mul_nonneg (mul_nonneg hM.le hLhi_pos.le) (ha k).le
            linarith))
          (Finset.mem_univ k₀)
      have harg_gt : Real.exp (C / (M * P_R) + 1) < 1 + M * L_hi * a k₀ := by
        have hge := le_max_right 2 ((1 / (M * a k₀)) * Real.exp (C / (M * P_R) + 1))
        have hmak : 0 < M * a k₀ := mul_pos hM (ha k₀)
        have hmul : Real.exp (C / (M * P_R) + 1) ≤ M * L_hi * a k₀ := by
          have h1 := mul_le_mul_of_nonneg_left hge hmak.le
          have hid : (M * a k₀) * ((1 / (M * a k₀)) * Real.exp (C / (M * P_R) + 1)) =
              Real.exp (C / (M * P_R) + 1) := by field_simp [hM.ne', (ha k₀).ne']
          linarith [show (M * a k₀) * L_hi = M * L_hi * a k₀ by ring]
        linarith
      have hlt : C / (M * P_R) + 1 < Real.log (1 + M * L_hi * a k₀) := by
        rw [← Real.log_exp (C / (M * P_R) + 1)]
        exact Real.log_lt_log (Real.exp_pos _) harg_gt
      exact hlt.trans_le hk0_le
    have hsecond_gt : C + M * P_R < M * P_R * ∑ k : Fin K, Real.log (1 + M * L_hi * a k) := by
      have hmul := mul_lt_mul_of_pos_left hlog_ge hMPR
      have hid : M * P_R * (C / (M * P_R) + 1) = C + M * P_R := by field_simp [hMPR.ne']
      linarith
    linarith
  have hcont : ContinuousOn (exactSizeDerivNum M a P₀ P_R) (Icc 1 L_hi) := fun x hx ↦
    (hasDerivAt_exactSizeDerivNum hM ha (zero_le_one.trans hx.1)).continuousAt.continuousWithinAt
  obtain ⟨L_star, hL_mem, hL_eq⟩ :=
    intermediate_value_Icc' hLhi_gt1.le hcont ⟨hLhi_neg.le, h1_pos.le⟩
  have hL_gt1 : 1 < L_star := by
    rcases eq_or_lt_of_le hL_mem.1 with h1 | hgt
    · exfalso; rw [← h1] at hL_eq; linarith
    · exact hgt
  have hanti_num := strictAntiOn_exactSizeDerivNum_Ici hM hP₀ hPR hK ha
  have hmono : StrictMonoOn (exactMultiUserEERISSize B M a P₀ P_R) (Icc 1 L_star) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 1 L_star) ?_ ?_
    · intro x hx
      exact (hasDerivAt_exactMultiUserEERISSize (B := B) hM hP₀ hPR ha
        (zero_le_one.trans hx.1)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 ≤ x := (zero_lt_one.trans hx.1).le
      rw [(hasDerivAt_exactMultiUserEERISSize (B := B) hM hP₀ hPR ha hx0).deriv]
      have hnum_pos : 0 < exactSizeDerivNum M a P₀ P_R x := by
        have := hanti_num (mem_Ici.mpr hx0) (mem_Ici.mpr (zero_lt_one.trans hL_gt1).le) hx.2
        linarith
      have hden_pos : 0 < (P₀ + M * P_R * x) ^ 2 := by positivity
      exact div_pos (mul_pos (div_pos hB hlog2) hnum_pos) hden_pos
  have hanti : StrictAntiOn (exactMultiUserEERISSize B M a P₀ P_R) (Ici L_star) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici L_star) ?_ ?_
    · intro x hx
      exact (hasDerivAt_exactMultiUserEERISSize (B := B) hM hP₀ hPR ha
        ((zero_lt_one.trans hL_gt1).le.trans hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 ≤ x := (zero_lt_one.trans (hL_gt1.trans hx)).le
      rw [(hasDerivAt_exactMultiUserEERISSize (B := B) hM hP₀ hPR ha hx0).deriv]
      have hnum_neg : exactSizeDerivNum M a P₀ P_R x < 0 := by
        have := hanti_num (mem_Ici.mpr (zero_lt_one.trans hL_gt1).le) (mem_Ici.mpr hx0) hx
        linarith
      have hden_pos : 0 < (P₀ + M * P_R * x) ^ 2 := by positivity
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (div_pos hB hlog2) hnum_neg) hden_pos
  refine ⟨L_star, ⟨hL_gt1, hL_eq, hmono, hanti,
    tendsto_exactMultiUserEERISSize_atTop hM hPR ha⟩, ?_⟩
  rintro L ⟨hL1, hL0, _, _, _⟩
  exact hanti_num.injOn (zero_lt_one.trans hL1).le (zero_lt_one.trans hL_gt1).le
    (hL0.trans hL_eq.symm)

/-- Sharp necessity of `0 < exactSizeDerivNum M a P₀ P_R 1`: whenever
`exactSizeDerivNum M a P₀ P_R 1 ≤ 0`, `exactMultiUserEERISSize B M a P₀ P_R` is strictly decreasing
on the entire ray $[1, \infty)$ and never increases as $L$ grows above $1$. -/
theorem exactMultiUserEERISSize_strictAntiOn_of_derivNum_one_nonpos
    {B M P₀ P_R : ℝ} {K : ℕ} {a : Fin K → ℝ}
    (hB : 0 < B) (hM : 0 < M) (hP₀ : 0 < P₀) (hPR : 0 < P_R) (hK : 0 < K)
    (ha : ∀ k, 0 < a k) (h1_nonpos : exactSizeDerivNum M a P₀ P_R 1 ≤ 0) :
    StrictAntiOn (exactMultiUserEERISSize B M a P₀ P_R) (Ici 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hanti_num := strictAntiOn_exactSizeDerivNum_Ici hM hP₀ hPR hK ha
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) ?_ ?_
  · intro x hx
    exact (hasDerivAt_exactMultiUserEERISSize (B := B) hM hP₀ hPR ha
      (zero_le_one.trans hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 ≤ x := (zero_lt_one.trans hx).le
    rw [(hasDerivAt_exactMultiUserEERISSize (B := B) hM hP₀ hPR ha hx0).deriv]
    have hnum_neg : exactSizeDerivNum M a P₀ P_R x < 0 := by
      have := hanti_num (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hx0) hx
      linarith
    have hden_pos : 0 < (P₀ + M * P_R * x) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (div_pos hB hlog2) hnum_neg) hden_pos

/-- Concrete counterexample refuting both literal threshold conditions
$\mathcal{P}_s / (M P_R) > \ln(N P_T / (K \sigma^2))$ and the stronger variant without $K$,
$\mathcal{P}_s / (M P_R) > \ln(N P_T / \sigma^2)$: with positive parameters $B = 1$, $K = 2$,
$N = 2$, $M = 8$, $P_T = 2$, $\sigma = 1$, $\omega = 1$, $P_B = 2$, $P_U = 1/2$, $P_R = 1$,
$P_{\mathrm{tx}} = 1/2$, and $a_k = 3/2$ (so $a_k \le N P_T / (K \sigma^2)$ and
$\sum_k a_k \le N P_T / \sigma^2$), both literal ratio inequalities hold at $L = 1$, yet BOTH the
small-size model `smallSizeEERISSize` and the exact multi-user model `exactMultiUserEERISSize`
have negative derivative at $L = 1$ and strictly decrease on all of $[1, \infty)$. -/
theorem exists_counterexample_prop3_threshold :
    ∃ (B P_T σ ω P_B P_U P_R P_tx : ℝ) (a : Fin 2 → ℝ),
      0 < B ∧ 0 < P_T ∧ 0 < σ ∧ 0 < ω ∧ 0 < P_B ∧ 0 < P_U ∧ 0 < P_R ∧ 0 < P_tx ∧
      P_tx ≤ ((2 : ℕ) : ℝ) * ω * P_T ∧
      (∀ k, 0 < a k) ∧
      (∀ k, a k ≤ ((2 : ℕ) : ℝ) * P_T / (((2 : ℕ) : ℝ) * σ ^ 2)) ∧
      (∑ k : Fin 2, a k ≤ ((2 : ℕ) : ℝ) * P_T / σ ^ 2) ∧
      Real.log (((2 : ℕ) : ℝ) * P_T / (((2 : ℕ) : ℝ) * σ ^ 2)) <
        staticPower (fun _ : Fin 2 ↦ P_B) (fun _ : Fin 8 ↦ P_R) 1 (fun _ : Fin 2 ↦ P_U) /
          (((8 : ℕ) : ℝ) * P_R) ∧
      Real.log (((2 : ℕ) : ℝ) * P_T / σ ^ 2) <
        staticPower (fun _ : Fin 2 ↦ P_B) (fun _ : Fin 8 ↦ P_R) 1 (fun _ : Fin 2 ↦ P_U) /
          (((8 : ℕ) : ℝ) * P_R) ∧
      let P₀ := P_tx + ((2 : ℕ) : ℝ) * P_U + ((2 : ℕ) : ℝ) * P_B
      let A₀ := (((8 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * ω * ∑ k : Fin 2, a k
      sizeDerivNum B P₀ (8 : ℝ) P_R A₀ 1 < 0 ∧
      StrictAntiOn (smallSizeEERISSize B P₀ (8 : ℝ) P_R A₀) (Ici 1) ∧
      exactSizeDerivNum (8 : ℝ) a P₀ P_R 1 < 0 ∧
      StrictAntiOn (exactMultiUserEERISSize B (8 : ℝ) a P₀ P_R) (Ici 1) := by
  have hstatic_eq :
      staticPower (fun _ : Fin 2 ↦ (2 : ℝ)) (fun _ : Fin 8 ↦ (1 : ℝ)) 1
          (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) / (((8 : ℕ) : ℝ) * 1) = 13 / 8 := by
    rw [staticPower_const]; norm_num
  have hlog4_lt : Real.log 4 < 13 / 8 := by
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  refine ⟨1, 2, 1, 1, 2, 1 / 2, 1, 1 / 2, fun _ ↦ 3 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_, ?_, ?_, ?_⟩
  · simp; norm_num
  · rw [hstatic_eq, show (((2 : ℕ) : ℝ) * 2 / (((2 : ℕ) : ℝ) * (1 : ℝ) ^ 2)) = 2 by norm_num]
    linarith [Real.log_two_lt_d9]
  · rw [hstatic_eq, show (((2 : ℕ) : ℝ) * 2 / (1 : ℝ) ^ 2) = 4 by norm_num]
    exact hlog4_lt
  · dsimp only
    have hP₀ : (1 / 2 : ℝ) + ((2 : ℕ) : ℝ) * (1 / 2) + ((2 : ℕ) : ℝ) * 2 = 11 / 2 := by
      norm_num
    have hA₀ : (((8 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * 1 * ∑ _k : Fin 2, (3 / 2 : ℝ) = 12 := by
      simp; norm_num
    have hexp2_lt9 : Real.exp 2 < 9 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have hlog12_gt2 : 2 < Real.log 12 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith
    have hlog13_gt2 : 2 < Real.log 13 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith
    have hsmall_neg : sizeDerivNum 1 (11 / 2) 8 1 12 1 < 0 := by
      rw [sizeDerivNum_eq_one_sub_log_mul 1 (11 / 2) 8 1 12 1 (by norm_num) (by norm_num)]
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hinner : (11 / 2 : ℝ) + 8 * 1 * 1 * (1 - Real.log (12 * 1)) < 0 := by
        rw [mul_one]; linarith
      exact mul_neg_of_pos_of_neg (div_pos one_pos hlog2) hinner
    have hsmall_anti : StrictAntiOn (smallSizeEERISSize 1 (11 / 2) 8 1 12) (Ici 1) := by
      have hanti_g := strictAntiOn_sizeDerivNum_Ici (B := 1) (P₀ := 11 / 2) (M := 8) (P_R := 1)
        (A₀ := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hmax : max (1 : ℝ) (12 : ℝ)⁻¹ = 1 := max_eq_left (by norm_num)
      rw [hmax] at hanti_g
      refine strictAntiOn_of_deriv_neg (convex_Ici 1) ?_ ?_
      · intro x hx
        have hxpos : 0 < x := zero_lt_one.trans_le hx
        have hden : (11 / 2 : ℝ) + 8 * 1 * x ≠ 0 := by positivity
        exact (hasDerivAt_smallSizeEERISSize 1 (11 / 2) 8 1 12 x
          hxpos (by norm_num) hden).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hxpos : 0 < x := zero_lt_one.trans hx
        have hden : (11 / 2 : ℝ) + 8 * 1 * x ≠ 0 := by positivity
        rw [deriv_smallSizeEERISSize 1 (11 / 2) 8 1 12 x hxpos (by norm_num) hden]
        have hg_lt : sizeDerivNum 1 (11 / 2) 8 1 12 x < 0 :=
          (hanti_g (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx).trans hsmall_neg
        exact div_neg_of_neg_of_pos hg_lt (sizeDerivDen_pos hxpos hden)
    have hexact_neg : exactSizeDerivNum 8 (fun _ : Fin 2 ↦ (3 / 2 : ℝ)) (11 / 2) 1 1 < 0 := by
      unfold exactSizeDerivNum
      simp only [Fin.sum_univ_two]
      norm_num
      linarith
    have hexact_anti :
        StrictAntiOn (exactMultiUserEERISSize 1 8 (fun _ : Fin 2 ↦ (3 / 2 : ℝ)) (11 / 2) 1)
          (Ici 1) :=
      exactMultiUserEERISSize_strictAntiOn_of_derivNum_one_nonpos (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num) hexact_neg.le
    rw [hP₀, hA₀]
    exact ⟨hsmall_neg, hsmall_anti, hexact_neg, hexact_anti⟩

/-- Repaired domain unimodality theorem under the corrected static-power threshold with the
missing factor $M$ (and $\omega$) restored inside the logarithm: when
$\ln(\omega M N P_T / (K \sigma^2)) < \mathcal{P}_s / (M P_R)$, the small-size RIS energy
efficiency `smallSizeEERISSize` admits an optimal RIS size $L^* > 1$ such that it is strictly
increasing on $[1, L^*]$, strictly decreasing on $[L^*, \infty)$, and tends to $0$ as
$L \to \infty$. -/
theorem smallSizeEERISSize_unimodal_of_corrected_prop3_threshold
    {K N M : ℕ} {B P_T σ ω P_B P_U P_R P_tx : ℝ} {a : Fin K → ℝ}
    (hK : 0 < K) (hM : 0 < M)
    (hB : 0 < B) (hω : 0 < ω) (hPR : 0 < P_R) (hPtx : 0 ≤ P_tx)
    (hP₀ : 0 < P_tx + (K : ℝ) * P_U + (N : ℝ) * P_B)
    (ha_sum_pos : 0 < ∑ k : Fin K, a k)
    (ha_sum_le : ∑ k : Fin K, a k ≤ (N : ℝ) * P_T / σ ^ 2)
    (hratio : Real.log (ω * (M : ℝ) * ((N : ℝ) * P_T / ((K : ℝ) * σ ^ 2))) <
      staticPower (fun _ : Fin N ↦ P_B) (fun _ : Fin M ↦ P_R) 1 (fun _ : Fin K ↦ P_U) /
        ((M : ℝ) * P_R)) :
    let P₀ := P_tx + (K : ℝ) * P_U + (N : ℝ) * P_B
    let A₀ := ((M : ℝ) / (K : ℝ)) * ω * ∑ k : Fin K, a k
    ∃ L_star : ℝ, 1 < L_star ∧
      sizeDerivNum B P₀ (M : ℝ) P_R A₀ L_star = 0 ∧
      StrictMonoOn (smallSizeEERISSize B P₀ (M : ℝ) P_R A₀) (Icc 1 L_star) ∧
      StrictAntiOn (smallSizeEERISSize B P₀ (M : ℝ) P_R A₀) (Ici L_star) ∧
      Tendsto (smallSizeEERISSize B P₀ (M : ℝ) P_R A₀) atTop (𝓝 0) := by
  dsimp only
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMPR : 0 < (M : ℝ) * P_R := mul_pos hMpos hPR
  have hA₀_pos : 0 < ((M : ℝ) / (K : ℝ)) * ω * ∑ k : Fin K, a k := by positivity
  have hA₀_le :
      ((M : ℝ) / (K : ℝ)) * ω * ∑ k : Fin K, a k ≤
        ω * (M : ℝ) * ((N : ℝ) * P_T / ((K : ℝ) * σ ^ 2)) := by
    calc ((M : ℝ) / (K : ℝ)) * ω * ∑ k : Fin K, a k
        ≤ ((M : ℝ) / (K : ℝ)) * ω * ((N : ℝ) * P_T / σ ^ 2) :=
          mul_le_mul_of_nonneg_left ha_sum_le (by positivity)
      _ = ω * (M : ℝ) * ((N : ℝ) * P_T / ((K : ℝ) * σ ^ 2)) := by ring
  have hP₀_eq :
      P_tx + staticPower (fun _ : Fin N ↦ P_B) (fun _ : Fin M ↦ P_R) 1
          (fun _ : Fin K ↦ P_U) - (M : ℝ) * P_R =
        P_tx + (K : ℝ) * P_U + (N : ℝ) * P_B := by
    rw [staticPower_const]; norm_num; ring
  have h1_pos :
      0 < sizeDerivNum B (P_tx + (K : ℝ) * P_U + (N : ℝ) * P_B) (M : ℝ) P_R
        (((M : ℝ) / (K : ℝ)) * ω * ∑ k : Fin K, a k) 1 := by
    rw [← hP₀_eq]
    exact sizeDerivNum_one_pos_of_static_ratio hB hPtx hMPR hA₀_pos hA₀_le hratio
  exact smallSizeEERISSize_unimodal_and_tendsto_zero hB hP₀ hMpos hPR hA₀_pos h1_pos

/-- Unimodality of `smallSizeEERISSize` under the corrected static-power threshold without the
power-amplifier factor $\omega$ inside $A_0 = \frac{M}{K} \sum_{k=1}^K a_k$. -/
theorem smallSizeEERISSize_unimodal_of_corrected_prop3_threshold_noOmega
    {K N M : ℕ} {B P_T σ P_B P_U P_R P_tx : ℝ} {a : Fin K → ℝ}
    (hK : 0 < K) (hM : 0 < M) (hB : 0 < B) (hPR : 0 < P_R) (hPtx : 0 ≤ P_tx)
    (hP₀ : 0 < P_tx + (K : ℝ) * P_U + (N : ℝ) * P_B)
    (ha_sum_pos : 0 < ∑ k : Fin K, a k) (ha_sum_le : ∑ k : Fin K, a k ≤ (N : ℝ) * P_T / σ ^ 2)
    (hratio : Real.log ((M : ℝ) * ((N : ℝ) * P_T / ((K : ℝ) * σ ^ 2))) <
      staticPower (fun _ : Fin N ↦ P_B) (fun _ : Fin M ↦ P_R) 1 (fun _ : Fin K ↦ P_U) /
        ((M : ℝ) * P_R)) :
    let P₀ := P_tx + (K : ℝ) * P_U + (N : ℝ) * P_B
    let A₀ := ((M : ℝ) / (K : ℝ)) * ∑ k : Fin K, a k
    ∃ L_star : ℝ, 1 < L_star ∧ sizeDerivNum B P₀ (M : ℝ) P_R A₀ L_star = 0 ∧
      StrictMonoOn (smallSizeEERISSize B P₀ (M : ℝ) P_R A₀) (Icc 1 L_star) ∧
      StrictAntiOn (smallSizeEERISSize B P₀ (M : ℝ) P_R A₀) (Ici L_star) ∧
      Tendsto (smallSizeEERISSize B P₀ (M : ℝ) P_R A₀) atTop (𝓝 0) := by
  simpa only [mul_one] using smallSizeEERISSize_unimodal_of_corrected_prop3_threshold
    hK hM hB zero_lt_one hPR hPtx hP₀ ha_sum_pos ha_sum_le (by simpa only [one_mul] using hratio)

/-- Bridge between `SystemModel.energyEfficiency` and `exactZFEERISSize` under zero-forcing
interference cancellation, aligned RIS array gain, and uniform hardware power parameters. -/
theorem energyEfficiency_risSize_eq_exactZFEERISSize_of_aligned
    {K M N Na : ℕ} (L : ℕ) (B σ ω₀ pB pR pU : ℝ)
    (H : Matrix (Fin K) (Fin N × Fin Na) ℂ) (V_D : Matrix (Fin N × Fin Na) (Fin K) ℂ)
    (g : Fin K → ℝ) (h_zf : ∀ k, interferencePower H V_D k = 0)
    (h_gain : ∀ k, ‖userChannelGain H V_D k k‖ ^ 2 = (M : ℝ) ^ 2 * (L : ℝ) ^ 2 * g k)
    (h_pow : (V_Dᴴ * V_D).trace.re = (L : ℝ) ^ 2 * ∑ k : Fin K, (M : ℝ) ^ 2 * g k) :
    energyEfficiency B H V_D σ (fun _ ↦ ω₀) (fun _ ↦ pB) (fun _ : Fin M ↦ pR) L (fun _ ↦ pU) =
      exactZFEERISSize B σ g ω₀ (M : ℝ) pR (N : ℝ) pB pU (L : ℝ) := by
  rw [energyEfficiency_def, sumRate_def, totalPower_const_omega, h_pow, staticPower_const,
    exactZFEERISSize_def]
  simp only [userRate_def, userSINR_def, h_zf, h_gain, zero_add]
  congr 1; ring

/-- Non-degenerate positive parameter witness ($B = 1$, $K = N = M = 2$, $P_T = \sigma = \omega =
P_U = P_R = P_{\mathrm{tx}} = 1$, $P_B = 2$, $a_k = 1$) for both unimodality theorems. -/
theorem exists_witness_prop3_unimodal :
    ∃ (B P_T σ ω P_B P_U P_R P_tx : ℝ) (a : Fin 2 → ℝ),
      0 < B ∧ 0 < P_T ∧ 0 < σ ∧ 0 < ω ∧ 0 < P_B ∧ 0 < P_U ∧ 0 < P_R ∧ 0 < P_tx ∧
      P_tx ≤ (2 : ℝ) * ω * P_T ∧ (∀ k, 0 < a k) ∧ (0 < ∑ k : Fin 2, a k) ∧
      (∑ k : Fin 2, a k ≤ (2 : ℝ) * P_T / σ ^ 2) ∧
      let thresh := staticPower (fun _ : Fin 2 ↦ P_B) (fun _ : Fin 2 ↦ P_R) 1
        (fun _ : Fin 2 ↦ P_U) / ((2 : ℝ) * P_R)
      let P₀ := P_tx + (2 : ℝ) * P_U + (2 : ℝ) * P_B
      let A₀ := ((2 : ℝ) / (2 : ℝ)) * ω * ∑ k : Fin 2, a k
      Real.log (ω * (2 : ℝ) * ((2 : ℝ) * P_T / ((2 : ℝ) * σ ^ 2))) < thresh ∧
      Real.log ((2 : ℝ) * ((2 : ℝ) * P_T / ((2 : ℝ) * σ ^ 2))) < thresh ∧
      (∃ L_small : ℝ, 1 < L_small ∧ sizeDerivNum B P₀ (2 : ℝ) P_R A₀ L_small = 0 ∧
        StrictMonoOn (smallSizeEERISSize B P₀ (2 : ℝ) P_R A₀) (Icc 1 L_small) ∧
        StrictAntiOn (smallSizeEERISSize B P₀ (2 : ℝ) P_R A₀) (Ici L_small) ∧
        Tendsto (smallSizeEERISSize B P₀ (2 : ℝ) P_R A₀) atTop (𝓝 0)) ∧
      (∃ L_exact : ℝ, 1 < L_exact ∧ exactSizeDerivNum (2 : ℝ) a P₀ P_R L_exact = 0 ∧
        StrictMonoOn (exactMultiUserEERISSize B (2 : ℝ) a P₀ P_R) (Icc 1 L_exact) ∧
        StrictAntiOn (exactMultiUserEERISSize B (2 : ℝ) a P₀ P_R) (Ici L_exact) ∧
        Tendsto (exactMultiUserEERISSize B (2 : ℝ) a P₀ P_R) atTop (𝓝 0)) := by
  have hthr : Real.log (1 * (2 : ℝ) * ((2 : ℝ) * 1 / ((2 : ℝ) * 1 ^ 2))) <
      staticPower (fun _ : Fin 2 ↦ (2 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) 1
        (fun _ : Fin 2 ↦ (1 : ℝ)) / ((2 : ℝ) * 1) := by
    rw [staticPower_const]; norm_num; linarith [Real.log_two_lt_d9]
  have hex_pos : 0 < exactSizeDerivNum (2 : ℝ) (fun _ : Fin 2 ↦ (1 : ℝ))
      (1 + (2 : ℝ) * 1 + (2 : ℝ) * 2) 1 1 := by
    unfold exactSizeDerivNum; simp only [Fin.sum_univ_two]; norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  refine ⟨1, 1, 1, 1, 2, 1, 1, 1, fun _ ↦ 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun _ ↦ by norm_num, by simp, by simp, hthr,
    by simpa only [one_mul] using hthr,
    smallSizeEERISSize_unimodal_of_corrected_prop3_threshold (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp)
      (by simp) hthr,
    (exactMultiUserEERISSize_unimodal_of_derivNum_one_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num) hex_pos).exists⟩

end Papers.arxiv_2011_08473

end
