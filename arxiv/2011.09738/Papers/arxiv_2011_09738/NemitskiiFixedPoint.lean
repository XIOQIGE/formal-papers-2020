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

public import Papers.arxiv_2011_09738.SobolevWaveOp

/-!
# Nemitskii Operator `N` and Composed Fixed-Point Operator `S = M^{-1} ∘ N`

This module formalizes the Nemitskii nonlinearity `(N u)_n = -W'(u_n)` (`eq:G`, `main.tex:262-265`),
its global Lipschitz bound `√(1 + K_high^2)` (`eq:Frechet`, `main.tex:270-286`), its range bound
(`eq:rangeN`, `main.tex:288-297`), preservation of half-period anti-symmetry without mean
subtraction, and the composed fixed-point operator `S = M^{-1} ∘ N : X^0 → X^0` (`eq:compose`,
`main.tex:302`) with `m^{-4}` Fourier mode decay (`eq:FcN`), Hamiltonian energy bound (`eq:NE`,
`main.tex:322-327`), and fixed-point contraction uniqueness for `S(0) = 0` from Dirk Hennig,
*Localised time-periodic solutions of discrete nonlinear Klein-Gordon systems with convex on-site
potentials* (`arXiv:2011.09738v1`).

All declarations live strictly inside `namespace Papers.arxiv_2011_09738`.
-/

namespace Papers.arxiv_2011_09738

open Real Complex Filter Topology ENNReal MeasureTheory
open scoped NNReal ComplexConjugate InnerProductSpace

noncomputable section

public section

/-! ### 1. Nemitskii Operator `N` on `ℓ^2(ℤ)` and `X^0` (`eq:G`–`eq:rangeN`) -/

/-- Spatial Nemitskii operator `x ↦ (n ↦ -W'(x_n))` on `ℓ^2(ℤ)` (`eq:G`). -/
def nemitskiiL2 (V : ℝ → ℝ) (x : L2Seq) : L2Seq :=
  let _ := Classical.propDecidable (PotentialConditionA V)
  if hA : PotentialConditionA V then
    ⟨fun n => -deriv (remainderPotential V) (x n), by
      obtain ⟨K_low, K_high, hAW⟩ := hA.exists_with
      change Memℓp (fun n : ℤ => -deriv (remainderPotential V) (x n)) 2
      have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [memℓp_gen_iff hp2]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      have hx_sum : Summable (fun n : ℤ => ‖x n‖ ^ 2) := by
        simpa using (lp.memℓp x).summable hp2
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
        (hx_sum.mul_left (1 + K_high ^ 2))
      rw [norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
      have hb := hAW.deriv_remainder_abs_bound (x n)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at hsq⟩
  else 0

lemma nemitskiiL2_apply {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) (x : L2Seq) (n : ℤ) :
    nemitskiiL2 V x n = -deriv (remainderPotential V) (x n) := by
  let _ := Classical.propDecidable (PotentialConditionA V)
  simp only [nemitskiiL2, dite_eq_left_of_eq_true (eq_true hA.toConditionA)]

lemma nemitskiiL2_zero {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) :
    nemitskiiL2 V 0 = 0 := by
  ext n
  rw [nemitskiiL2_apply hA, lp.coeFn_zero, Pi.zero_apply, hA.remainder_zero_deriv, neg_zero]

lemma nemitskiiL2_lipschitz {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) :
    LipschitzWith (Real.toNNReal (Real.sqrt (1 + K_high ^ 2))) (nemitskiiL2 V) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  have hle : ‖nemitskiiL2 V x - nemitskiiL2 V y‖ ≤
      ‖Real.sqrt (1 + K_high ^ 2) • (x - y)‖ := by
    refine lp.norm_mono (by norm_num) fun n => ?_
    rw [lp.coeFn_sub, Pi.sub_apply, nemitskiiL2_apply hA, nemitskiiL2_apply hA,
      lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, Real.norm_eq_abs, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
    have hlip := hA.deriv_remainder_lipschitz.dist_le_mul (x n) (y n)
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hlip
    have heq : |-deriv (remainderPotential V) (x n) - -deriv (remainderPotential V) (y n)| =
        |deriv (remainderPotential V) (x n) - deriv (remainderPotential V) (y n)| := by
      rw [← abs_neg]
      congr 1
      ring
    rwa [heq]
  simpa [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hle

lemma memLp_nemitskiiRaw {Ω : ℝ} {V : ℝ → ℝ}
    (hA : PotentialConditionA V) (f : PeriodicL2 Ω) :
    MemLp (fun t : AddCircle (period Ω) => nemitskiiL2 V (f t)) 2 (periodMeasure Ω) := by
  obtain ⟨K_low, K_high, hAW⟩ := hA.exists_with
  refine (Lp.memLp f).of_le_mul (c := Real.sqrt (1 + K_high ^ 2))
    ((nemitskiiL2_lipschitz hAW).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun t => ?_)
  have h := (nemitskiiL2_lipschitz hAW).dist_le_mul (f t) 0
  rw [nemitskiiL2_zero hAW, dist_zero_right, dist_zero_right,
    Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at h
  exact h

/-- Raw periodic Nemitskii operator `f ↦ (t ↦ -W'(f(t)))` on `L^2_{per}((0, T); ℓ^2)` (`eq:G`). -/
def nemitskiiRaw (Ω : ℝ) (V : ℝ → ℝ) (f : PeriodicL2 Ω) : PeriodicL2 Ω :=
  let _ := Classical.propDecidable (PotentialConditionA V)
  if hA : PotentialConditionA V then
    MemLp.toLp (fun t => nemitskiiL2 V (f t)) (memLp_nemitskiiRaw hA f)
  else 0

lemma nemitskiiRaw_eq {Ω : ℝ} {V : ℝ → ℝ} (hA : PotentialConditionA V) (f : PeriodicL2 Ω) :
    nemitskiiRaw Ω V f = MemLp.toLp (fun t => nemitskiiL2 V (f t)) (memLp_nemitskiiRaw hA f) := by
  let _ := Classical.propDecidable (PotentialConditionA V)
  rw [nemitskiiRaw, dite_eq_left_of_eq_true (eq_true hA)]

/-- Nemitskii operator `N : X^0 → X^0` (`eq:G`, `main.tex:262-265`). -/
def nemitskiiOp (Ω : ℝ) (V : ℝ → ℝ) (u : ZeroMeanPeriodicL2 Ω) : ZeroMeanPeriodicL2 Ω :=
  projZeroMean Ω (nemitskiiRaw Ω V u.1)

lemma nemitskiiOp_def (Ω : ℝ) (V : ℝ → ℝ) (u : ZeroMeanPeriodicL2 Ω) :
    nemitskiiOp Ω V u = projZeroMean Ω (nemitskiiRaw Ω V u.1) := by
  unfold nemitskiiOp; rfl

/-- Global Lipschitz bound `‖N(u) - N(v)‖_{X^0} ≤ √(1 + K_high^2) ‖u - v‖_{X^0}` (`eq:Frechet`,
`main.tex:270-286`). -/
theorem nemitskiiOp_lipschitz {Ω : ℝ} (hΩ : 0 < Ω) {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) :
    LipschitzWith (Real.toNNReal (Real.sqrt (1 + K_high ^ 2))) (nemitskiiOp Ω V) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  have hraw : ‖nemitskiiRaw Ω V u.1 - nemitskiiRaw Ω V v.1‖ ≤
      Real.sqrt (1 + K_high ^ 2) * ‖u - v‖ := by
    have hsq : ‖nemitskiiRaw Ω V u.1 - nemitskiiRaw Ω V v.1‖ ^ 2 ≤
        (Real.sqrt (1 + K_high ^ 2) * ‖u - v‖) ^ 2 := by
      have h1 : ‖nemitskiiRaw Ω V u.1 - nemitskiiRaw Ω V v.1‖ ^ 2 =
          ∫ t : AddCircle (period Ω),
            ‖(nemitskiiRaw Ω V u.1 - nemitskiiRaw Ω V v.1) t‖ ^ 2 ∂periodMeasure Ω := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae
          (Filter.Eventually.of_forall fun t => real_inner_self_eq_norm_sq _)
      have h2 : ‖u - v‖ ^ 2 =
          ∫ t : AddCircle (period Ω), ‖(u - v).1 t‖ ^ 2 ∂periodMeasure Ω := by
        rw [← normX0Sq_eq_norm_sq, normX0Sq_def]
      rw [h1, mul_pow, h2, ← integral_const_mul,
        nemitskiiRaw_eq hA.toConditionA u.1, nemitskiiRaw_eq hA.toConditionA v.1]
      refine integral_mono_ae
        ((Lp.memLp _).norm.integrable_sq)
        ((Lp.memLp (u - v).1).norm.integrable_sq.const_mul _) ?_
      filter_upwards [Lp.coeFn_sub
          (MemLp.toLp (fun t => nemitskiiL2 V (u.1 t)) (memLp_nemitskiiRaw hA.toConditionA u.1))
          (MemLp.toLp (fun t => nemitskiiL2 V (v.1 t)) (memLp_nemitskiiRaw hA.toConditionA v.1)),
        MemLp.coeFn_toLp (memLp_nemitskiiRaw hA.toConditionA u.1),
        MemLp.coeFn_toLp (memLp_nemitskiiRaw hA.toConditionA v.1),
        Lp.coeFn_sub u.1 v.1] with t hsub hu hv huv
      rw [hsub, Pi.sub_apply, hu, hv, ← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have hlip := (nemitskiiL2_lipschitz hA).dist_le_mul (u.1 t) (v.1 t)
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hlip
      rw [Submodule.coe_sub, huv, Pi.sub_apply]
      exact hlip
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  calc
    ‖nemitskiiOp Ω V u - nemitskiiOp Ω V v‖
        = ‖projZeroMean Ω (nemitskiiRaw Ω V u.1 - nemitskiiRaw Ω V v.1)‖ := by
          rw [nemitskiiOp, nemitskiiOp, ← map_sub]
    _ ≤ ‖nemitskiiRaw Ω V u.1 - nemitskiiRaw Ω V v.1‖ := norm_projZeroMean_le hΩ _
    _ ≤ Real.sqrt (1 + K_high ^ 2) * ‖u - v‖ := hraw

lemma nemitskiiOp_zero {Ω : ℝ} (_hΩ : 0 < Ω) {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) :
    nemitskiiOp Ω V 0 = 0 := by
  have hraw0 : nemitskiiRaw Ω V 0 = 0 := by
    rw [nemitskiiRaw_eq hA.toConditionA 0, Lp.ext_iff]
    filter_upwards [MemLp.coeFn_toLp (memLp_nemitskiiRaw hA.toConditionA (0 : PeriodicL2 Ω)),
      Lp.coeFn_zero L2Seq 2 (periodMeasure Ω)] with t ht1 ht2
    rw [ht1, ht2, Pi.zero_apply, nemitskiiL2_zero hA]
  rw [nemitskiiOp, Submodule.coe_zero, hraw0, map_zero]

/-- Range bound `‖N(u)‖_{X^0} ≤ √(1 + K_high^2) ‖u‖_{X^0}` (`eq:rangeN`, `main.tex:288-297`). -/
theorem nemitskiiOp_range_bound {Ω : ℝ} (hΩ : 0 < Ω) {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) (u : ZeroMeanPeriodicL2 Ω) :
    ‖nemitskiiOp Ω V u‖ ≤ Real.sqrt (1 + K_high ^ 2) * ‖u‖ ∧
    normX0Sq Ω (nemitskiiOp Ω V u) ≤ (1 + K_high ^ 2) * normX0Sq Ω u := by
  have h1 := (nemitskiiOp_lipschitz hΩ hA).dist_le_mul u 0
  rw [nemitskiiOp_zero hΩ hA, dist_zero_right, dist_zero_right,
    Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at h1
  refine ⟨h1, ?_⟩
  rw [normX0Sq_eq_norm_sq, normX0Sq_eq_norm_sq]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  exact hsq

/-- Half-period anti-symmetry `u(t + T / 2) = -u(t)` a.e. on `AddCircle T`. -/
def IsHalfPeriodAntisymm (Ω : ℝ) (u : PeriodicL2 Ω) : Prop :=
  ∀ᵐ t : AddCircle (period Ω) ∂periodMeasure Ω, u (t + ↑(period Ω / 2)) = -u t

lemma isHalfPeriodAntisymm_iff (Ω : ℝ) (u : PeriodicL2 Ω) :
    IsHalfPeriodAntisymm Ω u ↔
      ∀ᵐ t : AddCircle (period Ω) ∂periodMeasure Ω, u (t + ↑(period Ω / 2)) = -u t := by
  unfold IsHalfPeriodAntisymm; rfl

private lemma ae_eq_comp_add_right_periodMeasure {Ω : ℝ} (hΩ : 0 < Ω) {β : Type*}
    {f g : AddCircle (period Ω) → β} (h : f =ᵐ[periodMeasure Ω] g) (a : AddCircle (period Ω)) :
    (fun t => f (t + a)) =ᵐ[periodMeasure Ω] fun t => g (t + a) := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  have hμ : ae (periodMeasure Ω) = ae AddCircle.haarAddCircle :=
    congrArg ae (periodMeasure_eq_haarAddCircle hΩ)
  have h_haar : f =ᵐ[AddCircle.haarAddCircle] g := by
    simpa [Filter.EventuallyEq, hμ] using h
  have hq := (MeasureTheory.measurePreserving_add_right
    AddCircle.haarAddCircle a).quasiMeasurePreserving.ae_eq_comp h_haar
  change Filter.Eventually (fun t => f (t + a) = g (t + a)) (ae (periodMeasure Ω))
  rw [hμ]
  exact hq

private lemma integral_add_right_eq_self_periodMeasure {Ω : ℝ} (hΩ : 0 < Ω) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : AddCircle (period Ω) → E) (a : AddCircle (period Ω)) :
    ∫ t : AddCircle (period Ω), f (t + a) ∂periodMeasure Ω =
      ∫ t : AddCircle (period Ω), f t ∂periodMeasure Ω := by
  have : Fact (0 < period Ω) := ⟨period_pos hΩ⟩
  rw [periodMeasure_eq_haarAddCircle hΩ]
  exact integral_add_right_eq_self f a

/-- When `V` is even (`hA : PotentialConditionAWith V K_low K_high`), `N_{raw}` preserves
half-period anti-symmetry, automatically lies in `X^0`, and agrees with `nemitskiiOp` without
mean subtraction. -/
theorem nemitskiiOp_eq_nemitskiiRaw_of_halfPeriodAntisymm {Ω : ℝ} (hΩ : 0 < Ω)
    {V : ℝ → ℝ} {K_low K_high : ℝ} (hA : PotentialConditionAWith V K_low K_high)
    {u : ZeroMeanPeriodicL2 Ω} (hanti : IsHalfPeriodAntisymm Ω u.1) :
    IsHalfPeriodAntisymm Ω (nemitskiiRaw Ω V u.1) ∧
    (nemitskiiOp Ω V u).1 = nemitskiiRaw Ω V u.1 := by
  have hodd : ∀ x : L2Seq, nemitskiiL2 V (-x) = -nemitskiiL2 V x := by
    intro x
    ext n
    change nemitskiiL2 V (-x) n = (-nemitskiiL2 V x) n
    rw [nemitskiiL2_apply hA (-x) n, lp.coeFn_neg, Pi.neg_apply, lp.coeFn_neg, Pi.neg_apply,
      nemitskiiL2_apply hA x n, hA.deriv_remainder_eq, hA.deriv_remainder_eq, hA.deriv_odd]
    ring
  have hae_raw : (nemitskiiRaw Ω V u.1 : AddCircle (period Ω) → L2Seq) =ᵐ[periodMeasure Ω]
      fun t => nemitskiiL2 V (u.1 t) := by
    rw [nemitskiiRaw_eq hA.toConditionA u.1]
    exact MemLp.coeFn_toLp (memLp_nemitskiiRaw hA.toConditionA u.1)
  have hae_shift : (fun t : AddCircle (period Ω) =>
      (nemitskiiRaw Ω V u.1) (t + ↑(period Ω / 2))) =ᵐ[periodMeasure Ω]
      fun t => nemitskiiL2 V (u.1 (t + ↑(period Ω / 2))) :=
    ae_eq_comp_add_right_periodMeasure hΩ hae_raw (↑(period Ω / 2))
  have hanti_raw : IsHalfPeriodAntisymm Ω (nemitskiiRaw Ω V u.1) := by
    filter_upwards [hae_raw, hae_shift, hanti] with t ht1 ht2 ht3
    rw [ht2, ht1, ht3, hodd]
  have hzm : nemitskiiRaw Ω V u.1 ∈ zeroMeanSubmodule Ω := by
    rw [mem_zeroMeanSubmodule_ker_iff, meanL2_apply hΩ]
    have hshift : ∫ t : AddCircle (period Ω),
        (nemitskiiRaw Ω V u.1) (t + ↑(period Ω / 2)) ∂periodMeasure Ω =
        ∫ t : AddCircle (period Ω), (nemitskiiRaw Ω V u.1) t ∂periodMeasure Ω :=
      integral_add_right_eq_self_periodMeasure hΩ _ (↑(period Ω / 2))
    have hneg : ∫ t : AddCircle (period Ω),
        (nemitskiiRaw Ω V u.1) (t + ↑(period Ω / 2)) ∂periodMeasure Ω =
        -∫ t : AddCircle (period Ω), (nemitskiiRaw Ω V u.1) t ∂periodMeasure Ω := by
      rw [integral_congr_ae hanti_raw, integral_neg]
    have h2 :
        (2 : ℝ) • ∫ t : AddCircle (period Ω), (nemitskiiRaw Ω V u.1) t ∂periodMeasure Ω = 0 := by
      have : ∫ t, (nemitskiiRaw Ω V u.1) t ∂periodMeasure Ω +
          ∫ t, (nemitskiiRaw Ω V u.1) t ∂periodMeasure Ω = 0 := by
        calc
          _ = -∫ t, (nemitskiiRaw Ω V u.1) t ∂periodMeasure Ω +
              ∫ t, (nemitskiiRaw Ω V u.1) t ∂periodMeasure Ω := by rw [← hneg, hshift]
          _ = 0 := neg_add_cancel _
      simpa [two_smul] using this
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  exact ⟨hanti_raw, congrArg Subtype.val (projZeroMean_of_mem hΩ hzm)⟩

/-! ### 2. Composed Fixed-Point Operator `S = M^{-1} ∘ N` (`eq:compose`–`eq:NE`) -/

/-- Composed fixed-point operator `S = M^{-1} ∘ N : X^0 → X^0` (`eq:compose`, `main.tex:302`). -/
def fixedPointOp (Ω κ : ℝ) (V : ℝ → ℝ) (q : ZeroMeanPeriodicL2 Ω) : ZeroMeanPeriodicL2 Ω :=
  (linearWaveOpInv Ω κ (nemitskiiOp Ω V q)).val

lemma fixedPointOp_def (Ω κ : ℝ) (V : ℝ → ℝ) (q : ZeroMeanPeriodicL2 Ω) :
    fixedPointOp Ω κ V q = (linearWaveOpInv Ω κ (nemitskiiOp Ω V q)).val := by
  unfold fixedPointOp; rfl

/-- `H^2`-valued lift `q ↦ M^{-1}(N(q)) ∈ X^2` (`main.tex:300-303`). -/
def fixedPointOpH2 (Ω κ : ℝ) (V : ℝ → ℝ) (q : ZeroMeanPeriodicL2 Ω) : ZeroMeanPeriodicH2 Ω :=
  linearWaveOpInv Ω κ (nemitskiiOp Ω V q)

lemma fixedPointOpH2_def (Ω κ : ℝ) (V : ℝ → ℝ) (q : ZeroMeanPeriodicL2 Ω) :
    fixedPointOpH2 Ω κ V q = linearWaveOpInv Ω κ (nemitskiiOp Ω V q) := by
  unfold fixedPointOpH2; rfl

lemma fixedPointOp_zero {Ω : ℝ} (hΩ : 0 < Ω) (κ : ℝ) {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) :
    fixedPointOp Ω κ V 0 = 0 := by
  rw [fixedPointOp, nemitskiiOp_zero hΩ hA, map_zero, zero_val]

lemma linearWaveOp_fixedPointOpH2 {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) (V : ℝ → ℝ) (q : ZeroMeanPeriodicL2 Ω) :
    linearWaveOp Ω κ (fixedPointOpH2 Ω κ V q) = nemitskiiOp Ω V q :=
  linearWaveOp_inv_left hΩpos hκ hΩ (nemitskiiOp Ω V q)

/-- Global Lipschitz bound and continuity for `S = M^{-1} ∘ N` (`main.tex:345`):
`‖S(u) - S(v)‖_{X^0} ≤ (√(1 + K_high^2) / (Ω^2 - (1 + 4 * κ))) ‖u - v‖_{X^0}`. -/
theorem fixedPointOp_lipschitz {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) :
    LipschitzWith (Real.toNNReal (Real.sqrt (1 + K_high ^ 2) / (Ω ^ 2 - (1 + 4 * κ))))
      (fixedPointOp Ω κ V) := by
  have hgap : 0 < Ω ^ 2 - (1 + 4 * κ) := sub_pos.mpr hΩ
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have hM : ‖(linearWaveOpInv Ω κ (nemitskiiOp Ω V u - nemitskiiOp Ω V v)).val‖ ≤
      (1 / (Ω ^ 2 - (1 + 4 * κ))) * ‖nemitskiiOp Ω V u - nemitskiiOp Ω V v‖ := by
    have hsq := normX0Sq_linearWaveOpInv_le hΩpos hκ hΩ (nemitskiiOp Ω V u - nemitskiiOp Ω V v)
    rw [normX0Sq_eq_norm_sq, normX0Sq_eq_norm_sq] at hsq
    have hsq' : ‖(linearWaveOpInv Ω κ (nemitskiiOp Ω V u - nemitskiiOp Ω V v)).val‖ ^ 2 ≤
        ((1 / (Ω ^ 2 - (1 + 4 * κ))) * ‖nemitskiiOp Ω V u - nemitskiiOp Ω V v‖) ^ 2 := by
      rw [mul_pow]
      exact hsq
    exact (abs_le_of_sq_le_sq' hsq' (by positivity)).2
  have hN := (nemitskiiOp_lipschitz hΩpos hA).dist_le_mul u v
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hN
  have hsub : fixedPointOp Ω κ V u - fixedPointOp Ω κ V v =
      (linearWaveOpInv Ω κ (nemitskiiOp Ω V u - nemitskiiOp Ω V v)).val := by
    rw [fixedPointOp, fixedPointOp, map_sub, sub_val]
  rw [hsub]
  calc
    ‖(linearWaveOpInv Ω κ (nemitskiiOp Ω V u - nemitskiiOp Ω V v)).val‖
        ≤ (1 / (Ω ^ 2 - (1 + 4 * κ))) * ‖nemitskiiOp Ω V u - nemitskiiOp Ω V v‖ := hM
    _ ≤ (1 / (Ω ^ 2 - (1 + 4 * κ))) * (Real.sqrt (1 + K_high ^ 2) * ‖u - v‖) := by gcongr
    _ = (Real.sqrt (1 + K_high ^ 2) / (Ω ^ 2 - (1 + 4 * κ))) * ‖u - v‖ := by ring

theorem fixedPointOp_continuous {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) :
    Continuous (fixedPointOp Ω κ V) :=
  (fixedPointOp_lipschitz hΩpos hκ hΩ hA).continuous

/-- In the high-frequency contraction regime `√(1 + K_high^2) < Ω^2 - (1 + 4 * κ)`, `q = 0` is
the unique fixed point of `S = M^{-1} ∘ N` in `X^0`. -/
theorem fixedPointOp_eq_zero_of_contraction {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high)
    (hcon : Real.sqrt (1 + K_high ^ 2) < Ω ^ 2 - (1 + 4 * κ))
    {q : ZeroMeanPeriodicL2 Ω} (hq : fixedPointOp Ω κ V q = q) : q = 0 := by
  have hgap : 0 < Ω ^ 2 - (1 + 4 * κ) := sub_pos.mpr hΩ
  have hlip := (fixedPointOp_lipschitz hΩpos hκ hΩ hA).dist_le_mul q 0
  rw [hq, fixedPointOp_zero hΩpos κ hA, dist_zero_right,
    Real.coe_toNNReal _ (by positivity)] at hlip
  have hk_lt : Real.sqrt (1 + K_high ^ 2) / (Ω ^ 2 - (1 + 4 * κ)) < 1 :=
    (div_lt_one hgap).mpr hcon
  have hq0 : ‖q‖ = 0 := by nlinarith [norm_nonneg q]
  exact norm_eq_zero.mp hq0

/-- Temporal-spatial Fourier coefficient decay bound for `S(q) = M^{-1}(N(q))` (`eq:FcN`,
`main.tex:312-317`): for every `m : ℕ+`,
`‖\widehat{S(q)}_{m}‖_{ℓ^2}^2 ≤ ‖N(q)‖_{X^0}^2 / (m^4 (Ω^2 - (1 + 4 * κ))^2)`. -/
theorem fixedPointOp_fourier_decay {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) (V : ℝ → ℝ) (q : ZeroMeanPeriodicL2 Ω) (m : ℕ+) :
    ‖fourierAnalysis Ω (fixedPointOp Ω κ V q) (Sum.inl m)‖ ^ 2 +
      ‖fourierAnalysis Ω (fixedPointOp Ω κ V q) (Sum.inr m)‖ ^ 2 ≤
      normX0Sq Ω (nemitskiiOp Ω V q) / ((m : ℝ) ^ 4 * (Ω ^ 2 - (1 + 4 * κ)) ^ 2) := by
  have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (PNat.ne_zero m)
  have hgap : 0 < Ω ^ 2 - (1 + 4 * κ) := sub_pos.mpr hΩ
  have hb := (norm_spatialModeInv_le hκ hΩ hm).1
  push_cast at hb
  have hwave :=
    fourierAnalysis_linearWaveOp (κ := κ) hΩpos (linearWaveOpInv Ω κ (nemitskiiOp Ω V q))
  have hleft := linearWaveOp_inv_left hΩpos hκ hΩ (nemitskiiOp Ω V q)
  have ha1 : fourierAnalysis Ω (fixedPointOp Ω κ V q) (Sum.inl m) =
      spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω (nemitskiiOp Ω V q) (Sum.inl m)) := by
    have h1 := hwave (Sum.inl m)
    rw [hleft] at h1
    change fourierAnalysis Ω (linearWaveOpInv Ω κ (nemitskiiOp Ω V q)).val (Sum.inl m) = _
    rw [← spatialModeInv_spatialModeOp hκ hΩ hm
      (fourierAnalysis Ω (linearWaveOpInv Ω κ (nemitskiiOp Ω V q)).val (Sum.inl m)), h1]
  have ha2 : fourierAnalysis Ω (fixedPointOp Ω κ V q) (Sum.inr m) =
      spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω (nemitskiiOp Ω V q) (Sum.inr m)) := by
    have h1 := hwave (Sum.inr m)
    rw [hleft] at h1
    change fourierAnalysis Ω (linearWaveOpInv Ω κ (nemitskiiOp Ω V q)).val (Sum.inr m) = _
    rw [← spatialModeInv_spatialModeOp hκ hΩ hm
      (fourierAnalysis Ω (linearWaveOpInv Ω κ (nemitskiiOp Ω V q)).val (Sum.inr m)), h1]
  rw [ha1, ha2]
  have h1 :
      ‖spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω (nemitskiiOp Ω V q) (Sum.inl m))‖ ^ 2 ≤
      (1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ)))) ^ 2 *
        ‖fourierAnalysis Ω (nemitskiiOp Ω V q) (Sum.inl m)‖ ^ 2 := by
    calc
      ‖spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω (nemitskiiOp Ω V q) (Sum.inl m))‖ ^ 2
          ≤ (‖spatialModeInv Ω κ (m : ℤ)‖ *
              ‖fourierAnalysis Ω (nemitskiiOp Ω V q) (Sum.inl m)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((spatialModeInv Ω κ (m : ℤ)).le_opNorm _) 2
      _ ≤ ((1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ)))) *
              ‖fourierAnalysis Ω (nemitskiiOp Ω V q) (Sum.inl m)‖) ^ 2 := by gcongr
      _ = (1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ)))) ^ 2 *
            ‖fourierAnalysis Ω (nemitskiiOp Ω V q) (Sum.inl m)‖ ^ 2 := by ring
  have h2 :
      ‖spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω (nemitskiiOp Ω V q) (Sum.inr m))‖ ^ 2 ≤
      (1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ)))) ^ 2 *
        ‖fourierAnalysis Ω (nemitskiiOp Ω V q) (Sum.inr m)‖ ^ 2 := by
    calc
      ‖spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω (nemitskiiOp Ω V q) (Sum.inr m))‖ ^ 2
          ≤ (‖spatialModeInv Ω κ (m : ℤ)‖ *
              ‖fourierAnalysis Ω (nemitskiiOp Ω V q) (Sum.inr m)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((spatialModeInv Ω κ (m : ℤ)).le_opNorm _) 2
      _ ≤ ((1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ)))) *
              ‖fourierAnalysis Ω (nemitskiiOp Ω V q) (Sum.inr m)‖) ^ 2 := by gcongr
      _ = (1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ)))) ^ 2 *
            ‖fourierAnalysis Ω (nemitskiiOp Ω V q) (Sum.inr m)‖ ^ 2 := by ring
  have hterm : ‖fourierAnalysis Ω (nemitskiiOp Ω V q) (Sum.inl m)‖ ^ 2 +
      ‖fourierAnalysis Ω (nemitskiiOp Ω V q) (Sum.inr m)‖ ^ 2 ≤ normX0Sq Ω (nemitskiiOp Ω V q) := by
    rw [fourier_normX0Sq hΩpos]
    have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hsum := (lp.memℓp (fourierEquivX0 hΩpos (nemitskiiOp Ω V q))).summable hp2
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, fourierEquivX0_apply] at hsum
    exact ((hsum.comp_injective Sum.inl_injective).add
      (hsum.comp_injective Sum.inr_injective)).le_tsum m
        (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  calc
    ‖spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω (nemitskiiOp Ω V q) (Sum.inl m))‖ ^ 2 +
        ‖spatialModeInv Ω κ (m : ℤ) (fourierAnalysis Ω (nemitskiiOp Ω V q) (Sum.inr m))‖ ^ 2
        ≤ (1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ)))) ^ 2 *
            (‖fourierAnalysis Ω (nemitskiiOp Ω V q) (Sum.inl m)‖ ^ 2 +
             ‖fourierAnalysis Ω (nemitskiiOp Ω V q) (Sum.inr m)‖ ^ 2) := by linarith
    _ ≤ (1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ)))) ^ 2 *
          normX0Sq Ω (nemitskiiOp Ω V q) := by
        gcongr
    _ = normX0Sq Ω (nemitskiiOp Ω V q) / ((m : ℝ) ^ 4 * (Ω ^ 2 - (1 + 4 * κ)) ^ 2) := by
        rw [one_div, inv_pow, mul_pow, ← pow_mul]; ring

local instance instFactTwoPiPosNemitskii : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Joint temporal-spatial Fourier `L^2` decay (`eq:FcN`, `main.tex:314-317`):
`2 ∫ |\widehat{\widetilde{S(q)}}_{k, m}|^2 dk ≤ ‖N(q)‖_{X^0}^2 / (m^4 (Ω^2 - (1 + 4 * κ))^2)`. -/
theorem fixedPointOp_jointFourier_decay {Ω κ : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) (V : ℝ → ℝ) (q : ZeroMeanPeriodicL2 Ω) (m : ℕ+) :
    2 * ∫ k : AddCircle (2 * Real.pi),
        ‖jointFourierCoeff Ω (fixedPointOp Ω κ V q) m k‖ ^ 2 ∂AddCircle.haarAddCircle ≤
      normX0Sq Ω (nemitskiiOp Ω V q) / ((m : ℝ) ^ 4 * (Ω ^ 2 - (1 + 4 * κ)) ^ 2) := by
  have hdec := fixedPointOp_fourier_decay hΩpos hκ hΩ V q m
  have hpl := plancherel_normX0Sq hΩpos (fixedPointOp Ω κ V q)
  rw [fourier_normX0Sq hΩpos] at hpl
  have heq : 2 * ∫ k : AddCircle (2 * Real.pi),
        ‖jointFourierCoeff Ω (fixedPointOp Ω κ V q) m k‖ ^ 2 ∂AddCircle.haarAddCircle =
      ‖fourierAnalysis Ω (fixedPointOp Ω κ V q) (Sum.inl m)‖ ^ 2 +
        ‖fourierAnalysis Ω (fixedPointOp Ω κ V q) (Sum.inr m)‖ ^ 2 := by
    have hfa : ‖spatialFourierLp (fourierAnalysis Ω (fixedPointOp Ω κ V q) (Sum.inl m))‖ ^ 2 =
        ‖fourierAnalysis Ω (fixedPointOp Ω κ V q) (Sum.inl m)‖ ^ 2 := by
      rw [spatialFourierLp_def, LinearIsometryEquiv.norm_map, toComplexL2.norm_map]
    have hfb : ‖spatialFourierLp (fourierAnalysis Ω (fixedPointOp Ω κ V q) (Sum.inr m))‖ ^ 2 =
        ‖fourierAnalysis Ω (fixedPointOp Ω κ V q) (Sum.inr m)‖ ^ 2 := by
      rw [spatialFourierLp_def, LinearIsometryEquiv.norm_map, toComplexL2.norm_map]
    set fa := spatialFourierLp (fourierAnalysis Ω (fixedPointOp Ω κ V q) (Sum.inl m))
    set fb := spatialFourierLp (fourierAnalysis Ω (fixedPointOp Ω κ V q) (Sum.inr m))
    have him : (⟪fa, fb⟫_ℂ).im = 0 := by
      simp only [fa, fb, spatialFourierLp_def, LinearIsometryEquiv.inner_map_map,
        lp.inner_eq_tsum, ← Complex.imCLM_apply,
        Complex.imCLM.map_tsum (lp.summable_inner _ _)]
      simp [toComplexL2_apply]
    have horth_c : (⟪fa, Complex.I • fb⟫_ℂ).re = 0 := by
      rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub, him, neg_zero]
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
    have hnorm_jf : ‖jointFourierCoeff Ω (fixedPointOp Ω κ V q) m‖ ^ 2 =
        (1 / 2 : ℝ) * (‖fa‖ ^ 2 + ‖fb‖ ^ 2) := by
      rw [jointFourierCoeff_def]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        one_div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hinner_jf : ⟪jointFourierCoeff Ω (fixedPointOp Ω κ V q) m,
        jointFourierCoeff Ω (fixedPointOp Ω κ V q) m⟫_ℂ =
        ∫ k : AddCircle (2 * Real.pi),
          ⟪jointFourierCoeff Ω (fixedPointOp Ω κ V q) m k,
            jointFourierCoeff Ω (fixedPointOp Ω κ V q) m k⟫_ℂ
            ∂AddCircle.haarAddCircle := L2.inner_def _ _
    rw [inner_self_eq_norm_sq_to_K (jointFourierCoeff Ω (fixedPointOp Ω κ V q) m)] at hinner_jf
    have hcast_lhs : (RCLike.ofReal ‖jointFourierCoeff Ω (fixedPointOp Ω κ V q) m‖ ^ 2 : ℂ) =
        ((‖jointFourierCoeff Ω (fixedPointOp Ω κ V q) m‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast_lhs] at hinner_jf
    have hpt : ∀ k : AddCircle (2 * Real.pi),
        ⟪jointFourierCoeff Ω (fixedPointOp Ω κ V q) m k,
          jointFourierCoeff Ω (fixedPointOp Ω κ V q) m k⟫_ℂ =
          ((‖jointFourierCoeff Ω (fixedPointOp Ω κ V q) m k‖ ^ 2 : ℝ) : ℂ) := fun _ => by simp
    have hφ : Integrable (fun k : AddCircle (2 * Real.pi) =>
        ⟪jointFourierCoeff Ω (fixedPointOp Ω κ V q) m k,
          jointFourierCoeff Ω (fixedPointOp Ω κ V q) m k⟫_ℂ) AddCircle.haarAddCircle :=
      L2.integrable_inner (𝕜 := ℂ) _ _
    have hre := congrArg Complex.re hinner_jf
    have hre2 := integral_re hφ
    change ∫ k : AddCircle (2 * Real.pi),
        (⟪jointFourierCoeff Ω (fixedPointOp Ω κ V q) m k,
          jointFourierCoeff Ω (fixedPointOp Ω κ V q) m k⟫_ℂ).re
          ∂AddCircle.haarAddCircle =
      (∫ k : AddCircle (2 * Real.pi),
        ⟪jointFourierCoeff Ω (fixedPointOp Ω κ V q) m k,
          jointFourierCoeff Ω (fixedPointOp Ω κ V q) m k⟫_ℂ
          ∂AddCircle.haarAddCircle).re at hre2
    rw [← hre2] at hre
    simp only [hpt, Complex.ofReal_re] at hre
    rw [← hre, hnorm_jf, hfa, hfb]
    ring
  rw [heq]
  exact hdec

/-- Energy-level bound `‖N(q)‖_{X^0}^2 ≤ 2 (1 + K_high^2) E` when `‖q‖_{X^0}^2 ≤ 2 E` (`eq:NE`,
`main.tex:322-327`), together with the resulting `m^{-4}` Fourier decay (`eq:range`). -/
theorem nemitskiiOp_energy_bound {Ω κ E : ℝ} (hΩpos : 0 < Ω) (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) {q : ZeroMeanPeriodicL2 Ω}
    (hqE : normX0Sq Ω q ≤ 2 * E) :
    normX0Sq Ω (nemitskiiOp Ω V q) ≤ 2 * (1 + K_high ^ 2) * E ∧
    ∀ m : ℕ+,
      ‖fourierAnalysis Ω (fixedPointOp Ω κ V q) (Sum.inl m)‖ ^ 2 +
        ‖fourierAnalysis Ω (fixedPointOp Ω κ V q) (Sum.inr m)‖ ^ 2 ≤
        (2 * (1 + K_high ^ 2) * E) / ((m : ℝ) ^ 4 * (Ω ^ 2 - (1 + 4 * κ)) ^ 2) := by
  have hN := (nemitskiiOp_range_bound hΩpos hA q).2
  have hNE : normX0Sq Ω (nemitskiiOp Ω V q) ≤ 2 * (1 + K_high ^ 2) * E := by
    calc
      normX0Sq Ω (nemitskiiOp Ω V q) ≤ (1 + K_high ^ 2) * normX0Sq Ω q := hN
      _ ≤ (1 + K_high ^ 2) * (2 * E) := by gcongr
      _ = 2 * (1 + K_high ^ 2) * E := by ring
  refine ⟨hNE, fun m => ?_⟩
  have hdecay := fixedPointOp_fourier_decay hΩpos hκ hΩ V q m
  have hden : 0 ≤ (m : ℝ) ^ 4 * (Ω ^ 2 - (1 + 4 * κ)) ^ 2 := by positivity
  exact hdecay.trans (div_le_div_of_nonneg_right hNE hden)

end

end

end Papers.arxiv_2011_09738
