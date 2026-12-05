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

public import Papers.arxiv_2011_09738.AntiIntegrableGreen
public import Papers.arxiv_2011_09738.Counterexamples
import Papers.arxiv_2011_09738.SpatialOperators
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Repaired Weak-Coupling Breather Existence from the Anti-Integrable Limit

This module formalizes the weak-coupling breather continuation theorem
(`exists_nontrivial_breather_weak_coupling`) for `arXiv:2011.09738v1`:
1. The discrete spatial Laplacian `discreteLaplacianPath` on `SymmetricHalfPeriodPath Ω`.
2. The centered nonlinear remainder operator `nonlinearRemainderPath` around the single-site
   anti-integrable orbit `x_0`, together with its local Lipschitz bound on `closedBall 0 r`.
3. The anti-integrable continuation map `antiIntegrableMap` and contraction-mapping proof of
   existence of nonzero `C^3` time-reversible `T`-periodic breathers in `H^2([0, T]; ℓ^2)`
   for small `|κ| ≤ κ₀`.

All declarations live strictly inside `namespace Papers.arxiv_2011_09738` under standard Lean
axioms.
-/

namespace Papers.arxiv_2011_09738

open Real Filter Topology ENNReal
open scoped ContDiff BoundedContinuousFunction NNReal

noncomputable section

public section

/-! ### 1. Discrete Spatial Laplacian on `SymmetricHalfPeriodPath Ω` -/

private lemma norm_discreteLaplacianOp_apply_le (x : LatticeL2) :
    ‖discreteLaplacianOp x‖ ≤ 4 * ‖x‖ := by
  have heq : discreteLaplacianOp x = shiftLeftL2 x - (2 : ℝ) • x + shiftRightL2 x := by
    ext n
    simp only [discreteLaplacianOp_apply, discreteLaplacian_apply, lp.coeFn_add, lp.coeFn_sub,
      lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      shiftLeftL2_apply, shiftRightL2_apply]
  rw [heq]
  have h1 := (shiftLeftL2.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right norm_shiftLeftL2_le (norm_nonneg x))
  have h2 : ‖(2 : ℝ) • x‖ ≤ 2 * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h3 := (shiftRightL2.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right norm_shiftRightL2_le (norm_nonneg x))
  calc
    ‖shiftLeftL2 x - (2 : ℝ) • x + shiftRightL2 x‖
      ≤ ‖shiftLeftL2 x - (2 : ℝ) • x‖ + ‖shiftRightL2 x‖ := norm_add_le _ _
    _ ≤ ‖shiftLeftL2 x‖ + ‖(2 : ℝ) • x‖ + ‖shiftRightL2 x‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ 1 * ‖x‖ + 2 * ‖x‖ + 1 * ‖x‖ := by gcongr
    _ = 4 * ‖x‖ := by ring

/-- Discrete 1D spatial Laplacian `(Δ_disc u)_n(t) = u_{n+1}(t) - 2 u_n(t) + u_{n-1}(t)`
acting boundedly on `SymmetricHalfPeriodPath Ω`. -/
def discreteLaplacianPath {Ω : ℝ} (u : SymmetricHalfPeriodPath Ω) : SymmetricHalfPeriodPath Ω :=
  ⟨{ toFun := fun t => discreteLaplacianOp ((u : ℝ →ᵇ LatticeL2) t)
     continuous_toFun := discreteLaplacianOp.continuous.comp (u : ℝ →ᵇ LatticeL2).continuous
     map_bounded' := ⟨2 * (4 * ‖u‖), fun t₁ t₂ => by
       have hbd : ∀ t, ‖discreteLaplacianOp ((u : ℝ →ᵇ LatticeL2) t)‖ ≤ 4 * ‖u‖ := fun t =>
         (norm_discreteLaplacianOp_apply_le _).trans
           (mul_le_mul_of_nonneg_left ((u : ℝ →ᵇ LatticeL2).norm_coe_le_norm t) (by norm_num))
       linarith [dist_le_norm_add_norm (discreteLaplacianOp ((u : ℝ →ᵇ LatticeL2) t₁))
         (discreteLaplacianOp ((u : ℝ →ᵇ LatticeL2) t₂)), hbd t₁, hbd t₂]⟩ },
   mem_symmetricHalfPeriodPathSubmodule.mpr
     ⟨fun t => by simp [u.even t], fun t => by simp [u.antiperiod t, map_neg]⟩⟩

@[simp]
lemma discreteLaplacianPath_apply {Ω : ℝ} (u : SymmetricHalfPeriodPath Ω) (t : ℝ) (n : ℤ) :
    ((discreteLaplacianPath u : ℝ →ᵇ LatticeL2) t) n =
      discreteLaplacian (fun m => ((u : ℝ →ᵇ LatticeL2) t) m) n := by
  simp [discreteLaplacianPath, discreteLaplacianOp_apply]

lemma norm_discreteLaplacianPath_le {Ω : ℝ} (u : SymmetricHalfPeriodPath Ω) :
    ‖discreteLaplacianPath u‖ ≤ 4 * ‖u‖ := by
  change ‖(discreteLaplacianPath u : ℝ →ᵇ LatticeL2)‖ ≤ 4 * ‖u‖
  rw [BoundedContinuousFunction.norm_le (mul_nonneg (by norm_num) (norm_nonneg u))]
  intro t
  calc
    ‖(discreteLaplacianPath u : ℝ →ᵇ LatticeL2) t‖
      = ‖discreteLaplacianOp ((u : ℝ →ᵇ LatticeL2) t)‖ := rfl
    _ ≤ 4 * ‖(u : ℝ →ᵇ LatticeL2) t‖ := norm_discreteLaplacianOp_apply_le _
    _ ≤ 4 * ‖u‖ := by gcongr; exact (u : ℝ →ᵇ LatticeL2).norm_coe_le_norm t

lemma discreteLaplacianPath_sub {Ω : ℝ} (u v : SymmetricHalfPeriodPath Ω) :
    discreteLaplacianPath u - discreteLaplacianPath v = discreteLaplacianPath (u - v) := by
  ext t n
  change ((discreteLaplacianPath u : ℝ →ᵇ LatticeL2) t) n -
      ((discreteLaplacianPath v : ℝ →ᵇ LatticeL2) t) n =
    ((discreteLaplacianPath (u - v) : ℝ →ᵇ LatticeL2) t) n
  simp only [discreteLaplacianPath_apply, discreteLaplacian_apply]
  have hsub : ∀ m : ℤ, (((u - v : SymmetricHalfPeriodPath Ω) : ℝ →ᵇ LatticeL2) t) m =
      ((u : ℝ →ᵇ LatticeL2) t) m - ((v : ℝ →ᵇ LatticeL2) t) m := fun _ => rfl
  simp only [hsub]
  ring

/-! ### 2. Centered Nonlinear Remainder Operator on `SymmetricHalfPeriodPath Ω` -/

private lemma second_deriv_even_of_conditionA {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) (x : ℝ) :
    deriv (deriv V) (-x) = deriv (deriv V) x := by
  have hdiff := hA.differentiable_deriv_V
  have h1 := (hdiff.differentiableAt.hasDerivAt).comp x (hasDerivAt_neg x)
  have h2 : HasDerivAt (deriv V ∘ Neg.neg) (-deriv (deriv V) x) x := by
    rw [show (deriv V ∘ Neg.neg) = fun y => -deriv V y from funext hA.deriv_odd]
    exact hdiff.differentiableAt.hasDerivAt.neg
  linarith [h1.unique h2]

private lemma deriv_remainder_odd_of_conditionA {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) (x : ℝ) :
    deriv (remainderPotential V) (-x) = -deriv (remainderPotential V) x := by
  rw [hA.deriv_remainder_eq, hA.deriv_remainder_eq, hA.deriv_odd]; ring

private def offdiagRemainder {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) (x : LatticeL2) : LatticeL2 :=
  ⟨fun n => if n = 0 then 0 else deriv (remainderPotential V) (x n), by
    change Memℓp _ 2
    have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff hp2]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs]
    have hx_sum : Summable (fun n : ℤ => |x n| ^ 2) := by
      simpa [Real.norm_eq_abs] using (lp.memℓp x).summable hp2
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      (hx_sum.mul_left (1 + K_high ^ 2))
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceIte]
      rw [abs_zero, zero_pow (by norm_num)]
      positivity
    · simp only [hn, ↓reduceIte]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hA.deriv_remainder_abs_bound (x n)) 2
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at hsq⟩

private lemma offdiagRemainder_apply {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) (x : LatticeL2) (n : ℤ) :
    (offdiagRemainder hA x) n =
      if n = 0 then 0 else deriv (remainderPotential V) (x n) := rfl

private lemma norm_offdiagRemainder_sub_le {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) (x y : LatticeL2) :
    ‖offdiagRemainder hA x - offdiagRemainder hA y‖ ≤ Real.sqrt (1 + K_high ^ 2) * ‖x - y‖ := by
  have hle : ‖offdiagRemainder hA x - offdiagRemainder hA y‖ ≤
      ‖Real.sqrt (1 + K_high ^ 2) • (x - y)‖ := by
    refine lp.norm_mono (by norm_num) fun n => ?_
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply,
      Pi.sub_apply, Real.norm_eq_abs, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
    change |(offdiagRemainder hA x) n - (offdiagRemainder hA y) n| ≤
      Real.sqrt (1 + K_high ^ 2) * |x n - y n|
    by_cases hn : n = 0
    · subst hn; simp only [offdiagRemainder_apply, ↓reduceIte, sub_self, abs_zero]; positivity
    · simp only [offdiagRemainder_apply, hn, ↓reduceIte]
      have hlip := hA.deriv_remainder_lipschitz.dist_le_mul (x n) (y n)
      rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hlip
  simpa [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hle

private lemma offdiagRemainder_zero {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) : offdiagRemainder hA 0 = 0 := by
  ext n
  by_cases hn : n = 0
  · subst hn; simp [offdiagRemainder_apply]
  · simp [offdiagRemainder_apply, hn, hA.remainder_zero_deriv]

private lemma continuous_offdiagRemainder {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) : Continuous (offdiagRemainder hA) :=
  (LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact norm_offdiagRemainder_sub_le hA x y).continuous

/-- Centered nonlinear remainder path `R(u)` on `SymmetricHalfPeriodPath Ω` around `x_0`. -/
def nonlinearRemainderPath {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) (Ω : ℝ) (x_0 : ℝ → ℝ)
    (hx0_cont : Continuous x_0) (hx0_bnd : ∃ C, ∀ t₁ t₂, dist (x_0 t₁) (x_0 t₂) ≤ C)
    (hx0_even : ∀ t : ℝ, x_0 (-t) = x_0 t)
    (hx0_anti : ∀ t : ℝ, x_0 (t + Real.pi / Ω) = -x_0 t)
    (u : SymmetricHalfPeriodPath Ω) : SymmetricHalfPeriodPath Ω :=
  let r0 : ℝ → ℝ := fun t =>
    deriv V (x_0 t + ((u : ℝ →ᵇ LatticeL2) t) 0) - deriv V (x_0 t) -
      deriv (deriv V) (x_0 t) * ((u : ℝ →ᵇ LatticeL2) t) 0
  let vec : ℝ → LatticeL2 := fun t =>
    lp.single (E := fun _ : ℤ => ℝ) (2 : ℝ≥0∞) (0 : ℤ) (r0 t) +
      offdiagRemainder hA ((u : ℝ →ᵇ LatticeL2) t)
  have hV'_cont : Continuous (deriv V) := hA.differentiable_deriv_V.continuous
  have hV''_cont : Continuous (deriv (deriv V)) :=
    (ContDiff.deriv' (n := 0) (ContDiff.deriv' (n := 1) hA.contDiff)).continuous
  have hu0_cont : Continuous (fun t => ((u : ℝ →ᵇ LatticeL2) t) 0) :=
    (coord_continuous_l2 0).comp (u : ℝ →ᵇ LatticeL2).continuous
  have hr0_cont : Continuous r0 :=
    ((hV'_cont.comp (hx0_cont.add hu0_cont)).sub (hV'_cont.comp hx0_cont)).sub
      ((hV''_cont.comp hx0_cont).mul hu0_cont)
  have hvec_cont : Continuous vec := by
    have hc0 : Continuous (fun t =>
        lp.single (E := fun _ : ℤ => ℝ) (2 : ℝ≥0∞) (0 : ℤ) (r0 t)) := by
      rw [Metric.continuous_iff]
      intro t₂ ε hε
      obtain ⟨δ, hδ, hb⟩ := Metric.continuous_iff.mp hr0_cont t₂ ε hε
      refine ⟨δ, hδ, fun t₁ ht => ?_⟩
      rw [dist_eq_norm, norm_lpSingle_zero_sub]
      simpa [Real.dist_eq] using hb t₁ ht
    exact hc0.add ((continuous_offdiagRemainder hA).comp (u : ℝ →ᵇ LatticeL2).continuous)
  have hr0_bnd : ∃ M₀ : ℝ, ∀ t : ℝ, |r0 t| ≤ M₀ := by
    obtain ⟨C, hC⟩ := hx0_bnd
    let B : ℝ := |x_0 0| + C
    have hx_le : ∀ t : ℝ, |x_0 t| ≤ B := fun t => by
      have h1 : |x_0 t - x_0 0| ≤ C := by simpa [Real.dist_eq] using hC t 0
      linarith [abs_sub_abs_le_abs_sub (x_0 t) (x_0 0)]
    refine ⟨K_high * (B + ‖u‖) + K_high * B + K_high * ‖u‖, fun t => ?_⟩
    have hu0_le : |((u : ℝ →ᵇ LatticeL2) t) 0| ≤ ‖u‖ := by
      rw [← SymmetricHalfPeriodPath.site_apply]
      exact ((u.site 0).abs_le_norm t).trans (u.norm_site_le 0)
    have hK_pos : 0 < K_high := lt_trans hA.K_low_pos hA.K_low_lt_K_high
    have h1 : |deriv V (x_0 t + ((u : ℝ →ᵇ LatticeL2) t) 0)| ≤ K_high * (B + ‖u‖) :=
      (hA.deriv_abs_bounds _).2.trans (mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add (hx_le t) hu0_le)) hK_pos.le)
    have h2 : |deriv V (x_0 t)| ≤ K_high * B :=
      (hA.deriv_abs_bounds _).2.trans (mul_le_mul_of_nonneg_left (hx_le t) hK_pos.le)
    have h3 : |deriv (deriv V) (x_0 t) * ((u : ℝ →ᵇ LatticeL2) t) 0| ≤ K_high * ‖u‖ := by
      rw [abs_mul]
      have hV''_le : |deriv (deriv V) (x_0 t)| ≤ K_high := abs_le.mpr
        ⟨by linarith [hA.K_low_pos, (hA.second_deriv_bounds (x_0 t)).1],
         (hA.second_deriv_bounds (x_0 t)).2⟩
      exact mul_le_mul hV''_le hu0_le (abs_nonneg _) hK_pos.le
    dsimp only [r0]
    linarith [abs_sub (deriv V (x_0 t + ((u : ℝ →ᵇ LatticeL2) t) 0) - deriv V (x_0 t))
        (deriv (deriv V) (x_0 t) * ((u : ℝ →ᵇ LatticeL2) t) 0),
      abs_sub (deriv V (x_0 t + ((u : ℝ →ᵇ LatticeL2) t) 0)) (deriv V (x_0 t))]
  have hvec_bnd : ∃ M : ℝ, ∀ t₁ t₂ : ℝ, dist (vec t₁) (vec t₂) ≤ M := by
    obtain ⟨M₀, hM₀⟩ := hr0_bnd
    refine ⟨2 * (M₀ + Real.sqrt (1 + K_high ^ 2) * ‖u‖), fun t₁ t₂ => ?_⟩
    have hnorm : ∀ t : ℝ, ‖vec t‖ ≤ M₀ + Real.sqrt (1 + K_high ^ 2) * ‖u‖ := fun t => by
      have h0 : ‖lp.single (E := fun _ : ℤ => ℝ) (2 : ℝ≥0∞) (0 : ℤ) (r0 t)‖ ≤ M₀ := by
        rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs]; exact hM₀ t
      have h1 : ‖offdiagRemainder hA ((u : ℝ →ᵇ LatticeL2) t)‖ ≤
          Real.sqrt (1 + K_high ^ 2) * ‖u‖ := by
        have hsub := norm_offdiagRemainder_sub_le hA ((u : ℝ →ᵇ LatticeL2) t) 0
        rw [offdiagRemainder_zero hA, sub_zero, sub_zero] at hsub
        exact hsub.trans (mul_le_mul_of_nonneg_left ((u : ℝ →ᵇ LatticeL2).norm_coe_le_norm t)
          (Real.sqrt_nonneg _))
      exact (norm_add_le _ _).trans (add_le_add h0 h1)
    calc
      dist (vec t₁) (vec t₂) ≤ ‖vec t₁‖ + ‖vec t₂‖ := dist_le_norm_add_norm _ _
      _ ≤ _ := add_le_add (hnorm t₁) (hnorm t₂)
      _ = 2 * (M₀ + Real.sqrt (1 + K_high ^ 2) * ‖u‖) := by ring
  have hue : ∀ t k, ((u : ℝ →ᵇ LatticeL2) (-t)) k = ((u : ℝ →ᵇ LatticeL2) t) k := fun t k => by
    rw [u.even t]
  have hua : ∀ t k, ((u : ℝ →ᵇ LatticeL2) (t + Real.pi / Ω)) k = -((u : ℝ →ᵇ LatticeL2) t) k :=
    fun t k => by rw [u.antiperiod t, lp.coeFn_neg, Pi.neg_apply]
  ⟨{ toFun := vec, continuous_toFun := hvec_cont, map_bounded' := hvec_bnd },
   mem_symmetricHalfPeriodPathSubmodule.mpr
     ⟨fun t => by
        ext n
        simp only [BoundedContinuousFunction.coe_mk, vec, lp.coeFn_add, Pi.add_apply]
        by_cases hn : n = 0
        · subst hn
          simp only [lp.single_apply_self, offdiagRemainder_apply, ↓reduceIte, add_zero, r0,
            hx0_even t, hue t 0]
        · simp only [lp.single_apply, Pi.single_eq_of_ne hn, offdiagRemainder_apply, hn,
            ↓reduceIte, zero_add, hue t n],
      fun t => by
        ext n
        simp only [BoundedContinuousFunction.coe_mk, lp.coeFn_neg, Pi.neg_apply, vec,
          lp.coeFn_add, Pi.add_apply]
        by_cases hn : n = 0
        · subst hn
          simp only [lp.single_apply_self, offdiagRemainder_apply, ↓reduceIte, add_zero, r0,
            hx0_anti t, hua t 0]
          rw [← neg_add, hA.deriv_odd, hA.deriv_odd, second_deriv_even_of_conditionA hA]; ring
        · simp only [lp.single_apply, Pi.single_eq_of_ne hn, offdiagRemainder_apply, hn,
            ↓reduceIte, zero_add, hua t n, deriv_remainder_odd_of_conditionA hA]⟩⟩

@[simp]
lemma nonlinearRemainderPath_apply {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) (Ω : ℝ) (x_0 : ℝ → ℝ)
    (hx0_cont : Continuous x_0) (hx0_bnd : ∃ C, ∀ t₁ t₂, dist (x_0 t₁) (x_0 t₂) ≤ C)
    (hx0_even : ∀ t : ℝ, x_0 (-t) = x_0 t)
    (hx0_anti : ∀ t : ℝ, x_0 (t + Real.pi / Ω) = -x_0 t)
    (u : SymmetricHalfPeriodPath Ω) (t : ℝ) (n : ℤ) :
    ((nonlinearRemainderPath hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti u :
      ℝ →ᵇ LatticeL2) t) n =
      if n = 0 then
        deriv V (x_0 t + ((u : ℝ →ᵇ LatticeL2) t) 0) - deriv V (x_0 t) -
          deriv (deriv V) (x_0 t) * ((u : ℝ →ᵇ LatticeL2) t) 0
      else
        deriv (remainderPotential V) (((u : ℝ →ᵇ LatticeL2) t) n) := by
  simp only [nonlinearRemainderPath, BoundedContinuousFunction.coe_mk, lp.coeFn_add, Pi.add_apply]
  by_cases hn : n = 0
  · subst hn; simp [offdiagRemainder_apply]
  · simp [hn, lp.single_apply, offdiagRemainder_apply]

lemma nonlinearRemainderPath_zero {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) (Ω : ℝ) (x_0 : ℝ → ℝ)
    (hx0_cont : Continuous x_0) (hx0_bnd : ∃ C, ∀ t₁ t₂, dist (x_0 t₁) (x_0 t₂) ≤ C)
    (hx0_even : ∀ t : ℝ, x_0 (-t) = x_0 t)
    (hx0_anti : ∀ t : ℝ, x_0 (t + Real.pi / Ω) = -x_0 t) :
    nonlinearRemainderPath hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti 0 = 0 := by
  ext t n
  change ((nonlinearRemainderPath hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti 0 :
      ℝ →ᵇ LatticeL2) t) n = 0
  rw [nonlinearRemainderPath_apply]
  have h0 : ∀ m : ℤ, (((0 : SymmetricHalfPeriodPath Ω) : ℝ →ᵇ LatticeL2) t) m = 0 := fun _ => by
    simp only [Submodule.coe_zero, FunLike.coe_zero, Pi.zero_apply, lp.coeFn_zero]
  by_cases hn : n = 0
  · subst hn; simp only [↓reduceIte, h0, add_zero, sub_self, mul_zero]
  · simp only [hn, ↓reduceIte, h0, hA.remainder_zero_deriv]

lemma norm_nonlinearRemainderPath_sub_le {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) (hV3 : ContDiff ℝ 3 V)
    {Ω : ℝ} {x_0 : ℝ → ℝ}
    (hx0_cont : Continuous x_0) (hx0_bnd : ∃ C, ∀ t₁ t₂, dist (x_0 t₁) (x_0 t₂) ≤ C)
    (hx0_even : ∀ t : ℝ, x_0 (-t) = x_0 t)
    (hx0_anti : ∀ t : ℝ, x_0 (t + Real.pi / Ω) = -x_0 t)
    {r B_x0 M_3 : ℝ} (hr : 0 ≤ r) (_hB : 0 ≤ B_x0) (hM3 : 0 ≤ M_3)
    (hx0_le : ∀ t : ℝ, |x_0 t| ≤ B_x0)
    (hV3_le : ∀ z : ℝ, |z| ≤ B_x0 + r → |deriv (deriv (deriv V)) z| ≤ M_3)
    {u v : SymmetricHalfPeriodPath Ω}
    (hu : u ∈ Metric.closedBall (0 : SymmetricHalfPeriodPath Ω) r)
    (hv : v ∈ Metric.closedBall (0 : SymmetricHalfPeriodPath Ω) r) :
    ‖nonlinearRemainderPath hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti u -
        nonlinearRemainderPath hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti v‖ ≤
      M_3 * r * ‖u - v‖ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hu hv
  have hV1 : ContDiff ℝ 2 (deriv V) := ContDiff.deriv' (n := 2) hV3
  have hV'_diff : Differentiable ℝ (deriv V) := hV1.differentiable (by norm_num)
  have hV''_diff : Differentiable ℝ (deriv (deriv V)) :=
    (ContDiff.deriv' (n := 1) hV1).differentiable (by norm_num)
  have hW'_diff : Differentiable ℝ (deriv (remainderPotential V)) :=
    (ContDiff.deriv' (n := 1) hA.remainder_contDiff).differentiable (by norm_num)
  have hV''_diff_bound : ∀ a b : ℝ, |a| ≤ B_x0 + r → |b| ≤ B_x0 + r →
      |deriv (deriv V) b - deriv (deriv V) a| ≤ M_3 * |b - a| := fun a b ha hb => by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (f := deriv (deriv V)) (s := Set.Icc (-(B_x0 + r)) (B_x0 + r)) (C := M_3)
      (fun _ _ => hV''_diff.differentiableAt)
      (fun z hz => by rw [Real.norm_eq_abs]; exact hV3_le z (abs_le.mpr hz))
      (convex_Icc _ _) (abs_le.mp ha) (abs_le.mp hb)
  change ‖((nonlinearRemainderPath hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti u -
      nonlinearRemainderPath hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti v :
      SymmetricHalfPeriodPath Ω) : ℝ →ᵇ LatticeL2)‖ ≤ M_3 * r * ‖u - v‖
  rw [BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg hM3 hr) (norm_nonneg _))]
  intro t
  have hpt : ‖((nonlinearRemainderPath hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti u -
      nonlinearRemainderPath hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti v :
      SymmetricHalfPeriodPath Ω) : ℝ →ᵇ LatticeL2) t‖ ≤
      ‖(M_3 * r) • (((u - v : SymmetricHalfPeriodPath Ω) : ℝ →ᵇ LatticeL2) t)‖ := by
    refine lp.norm_mono (by norm_num) fun n => ?_
    rw [Real.norm_eq_abs, lp.coeFn_smul, Pi.smul_apply, Real.norm_eq_abs, smul_eq_mul,
      abs_mul, abs_of_nonneg (mul_nonneg hM3 hr)]
    change |((nonlinearRemainderPath hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti u :
        ℝ →ᵇ LatticeL2) t) n -
      ((nonlinearRemainderPath hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti v :
        ℝ →ᵇ LatticeL2) t) n| ≤
      M_3 * r * |((u : ℝ →ᵇ LatticeL2) t) n - ((v : ℝ →ᵇ LatticeL2) t) n|
    rw [nonlinearRemainderPath_apply, nonlinearRemainderPath_apply]
    have hu_n : |((u : ℝ →ᵇ LatticeL2) t) n| ≤ r := by
      rw [← SymmetricHalfPeriodPath.site_apply]
      exact ((u.site n).abs_le_norm t).trans ((u.norm_site_le n).trans hu)
    have hv_n : |((v : ℝ →ᵇ LatticeL2) t) n| ≤ r := by
      rw [← SymmetricHalfPeriodPath.site_apply]
      exact ((v.site n).abs_le_norm t).trans ((v.norm_site_le n).trans hv)
    by_cases hn : n = 0
    · subst hn; simp only [↓reduceIte]
      let g : ℝ → ℝ := fun y => deriv V (x_0 t + y) - deriv (deriv V) (x_0 t) * y
      have hg_eq : deriv V (x_0 t + ((u : ℝ →ᵇ LatticeL2) t) 0) - deriv V (x_0 t) -
            deriv (deriv V) (x_0 t) * ((u : ℝ →ᵇ LatticeL2) t) 0 -
          (deriv V (x_0 t + ((v : ℝ →ᵇ LatticeL2) t) 0) - deriv V (x_0 t) -
            deriv (deriv V) (x_0 t) * ((v : ℝ →ᵇ LatticeL2) t) 0) =
          g (((u : ℝ →ᵇ LatticeL2) t) 0) - g (((v : ℝ →ᵇ LatticeL2) t) 0) := by
        dsimp [g]; ring
      rw [hg_eq]
      have hg_deriv : ∀ y : ℝ,
          HasDerivAt g (deriv (deriv V) (x_0 t + y) - deriv (deriv V) (x_0 t)) y := fun y => by
        have h1 : HasDerivAt (fun w => deriv V (x_0 t + w)) (deriv (deriv V) (x_0 t + y)) y := by
          have hc := (hV'_diff.differentiableAt.hasDerivAt).comp y
            ((hasDerivAt_id y).const_add (x_0 t))
          rw [mul_one] at hc
          exact hc
        have h2 : HasDerivAt (fun w => deriv (deriv V) (x_0 t) * w)
            (deriv (deriv V) (x_0 t)) y := by
          simpa using (hasDerivAt_id y).const_mul (deriv (deriv V) (x_0 t))
        exact h1.sub h2
      simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
        (f := g) (s := Set.Icc (-r) r) (C := M_3 * r)
        (fun y _ => (hg_deriv y).differentiableAt)
        (fun y hy => by
          rw [Real.norm_eq_abs, (hg_deriv y).deriv]
          have hy_abs : |y| ≤ r := abs_le.mpr hy
          have hbd := hV''_diff_bound (x_0 t) (x_0 t + y) ((hx0_le t).trans (by linarith))
            ((abs_add_le _ _).trans (add_le_add (hx0_le t) hy_abs))
          rw [show x_0 t + y - x_0 t = y by ring] at hbd
          exact hbd.trans (mul_le_mul_of_nonneg_left hy_abs hM3))
        (convex_Icc _ _) (abs_le.mp hv_n) (abs_le.mp hu_n)
    · simp only [hn, ↓reduceIte]
      simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
        (f := deriv (remainderPotential V)) (s := Set.Icc (-r) r) (C := M_3 * r)
        (fun _ _ => hW'_diff.differentiableAt)
        (fun z hz => by
          rw [Real.norm_eq_abs, hA.second_deriv_remainder_eq z, ← hA.zero_second_deriv]
          have hz_abs : |z| ≤ r := abs_le.mpr hz
          have hbd := hV''_diff_bound 0 z (by rw [abs_zero]; linarith) (hz_abs.trans (by linarith))
          rw [sub_zero] at hbd
          exact hbd.trans (mul_le_mul_of_nonneg_left hz_abs hM3))
        (convex_Icc _ _) (abs_le.mp hv_n) (abs_le.mp hu_n)
  refine hpt.trans ?_
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hM3 hr)]
  exact mul_le_mul_of_nonneg_left
    (((u - v : SymmetricHalfPeriodPath Ω) : ℝ →ᵇ LatticeL2).norm_coe_le_norm t) (mul_nonneg hM3 hr)

/-! ### 3. Anti-Integrable Continuation Map and Weak-Coupling Breather Existence -/

/-- Anti-integrable continuation operator `Φ_κ(u) = G_lat (κ Δ_disc (u_0 + u) - R(u))`. -/
def antiIntegrableMap {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) {Ω : ℝ} (hΩ : 1 < Ω) {x_0 : ℝ → ℝ}
    (hx0_cont : Continuous x_0) (hx0_bnd : ∃ C, ∀ t₁ t₂, dist (x_0 t₁) (x_0 t₂) ≤ C)
    (hx0_even : ∀ t : ℝ, x_0 (-t) = x_0 t)
    (hx0_anti : ∀ t : ℝ, x_0 (t + Real.pi / Ω) = -x_0 t)
    {C_0 : ℝ} (hC0 : 0 < C_0)
    (G_0 : SymmetricHalfPeriodScalar Ω →ₗ[ℝ] SymmetricHalfPeriodScalar Ω)
    (hG0_bound : ∀ f : SymmetricHalfPeriodScalar Ω, ‖G_0 f‖ ≤ C_0 * ‖f‖)
    (κ : ℝ) (u : SymmetricHalfPeriodPath Ω) : SymmetricHalfPeriodPath Ω :=
  let u_0 := seedPath Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti
  latGreen hΩ hC0 G_0 hG0_bound (κ • discreteLaplacianPath (u_0 + u) -
    nonlinearRemainderPath hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti u)

lemma antiIntegrableMap_def {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) {Ω : ℝ} (hΩ : 1 < Ω) {x_0 : ℝ → ℝ}
    (hx0_cont : Continuous x_0) (hx0_bnd : ∃ C, ∀ t₁ t₂, dist (x_0 t₁) (x_0 t₂) ≤ C)
    (hx0_even : ∀ t : ℝ, x_0 (-t) = x_0 t)
    (hx0_anti : ∀ t : ℝ, x_0 (t + Real.pi / Ω) = -x_0 t)
    {C_0 : ℝ} (hC0 : 0 < C_0)
    (G_0 : SymmetricHalfPeriodScalar Ω →ₗ[ℝ] SymmetricHalfPeriodScalar Ω)
    (hG0_bound : ∀ f : SymmetricHalfPeriodScalar Ω, ‖G_0 f‖ ≤ C_0 * ‖f‖)
    (κ : ℝ) (u : SymmetricHalfPeriodPath Ω) :
    antiIntegrableMap hA hΩ hx0_cont hx0_bnd hx0_even hx0_anti hC0 G_0 hG0_bound κ u =
      latGreen hΩ hC0 G_0 hG0_bound
        (κ • discreteLaplacianPath
            (seedPath Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti + u) -
          nonlinearRemainderPath hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti u) := by
  unfold antiIntegrableMap; rfl

lemma second_deriv_add {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (t : ℝ) :
    deriv (deriv (fun s => f s + g s)) t = deriv (deriv f) t + deriv (deriv g) t := by
  have h1 : deriv (fun s => f s + g s) = fun s => deriv f s + deriv g s := funext fun s =>
    ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt.add
      (hg.differentiable (by norm_num)).differentiableAt.hasDerivAt).deriv
  rw [h1]
  exact
    (((ContDiff.deriv' (n := 1) hf).differentiable (by norm_num)).differentiableAt.hasDerivAt.add
      ((ContDiff.deriv' (n := 1) hg).differentiable
        (by norm_num)).differentiableAt.hasDerivAt).deriv

private lemma deriv_zero_of_even {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (heven : ∀ t : ℝ, f (-t) = f t) : deriv f 0 = 0 := by
  have hdiff := hf.differentiable (by norm_num)
  have h1 := (hdiff.differentiableAt.hasDerivAt).comp 0 (hasDerivAt_neg 0)
  have h2 : HasDerivAt (f ∘ Neg.neg) (deriv f 0) 0 := by
    rw [show (f ∘ Neg.neg) = f from funext heven]; exact hdiff.differentiableAt.hasDerivAt
  have h3 := h1.unique h2
  simp only [neg_zero, mul_neg_one] at h3
  linarith

private lemma periodic_deriv_of_periodic {f : ℝ → ℝ} {T : ℝ}
    (hf : ContDiff ℝ 2 f) (hper : Function.Periodic f T) : Function.Periodic (deriv f) T := by
  have hdiff := hf.differentiable (by norm_num)
  intro t
  have h1 := (hdiff.differentiableAt.hasDerivAt).comp t ((hasDerivAt_id t).add_const T)
  have h2 : HasDerivAt (f ∘ fun x => id x + T) (deriv f t) t := by
    convert hdiff.differentiableAt.hasDerivAt using 1
    funext x; exact hper x
  simpa using h1.unique h2

private lemma continuous_finset_sum_sq {q : ℤ → ℝ → ℝ}
    (hq_cont : ∀ n : ℤ, Continuous (q n)) (S : Finset ℤ) :
    Continuous (fun t => ∑ n ∈ S, (q n t) ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert k s hk ih => simp only [Finset.sum_insert hk]; exact ((hq_cont k).pow 2).add ih

private lemma intervalIntegral_finset_sum_sq {q : ℤ → ℝ → ℝ}
    (hq_cont : ∀ n : ℤ, Continuous (q n)) (T : ℝ) (S : Finset ℤ) :
    (∑ n ∈ S, ∫ t in (0 : ℝ)..T, (q n t) ^ 2) = ∫ t in (0 : ℝ)..T, ∑ n ∈ S, (q n t) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    rw [ih]
    exact (intervalIntegral.integral_add (((hq_cont k).pow 2).intervalIntegrable 0 T)
      ((continuous_finset_sum_sq hq_cont s).intervalIntegrable 0 T)).symm

private lemma second_deriv_sq_bound_pointwise {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) (κ : ℝ) (q : ℤ → ℝ → ℝ)
    (hq_sol : IsClassicalLatticeSolution V κ q) (n : ℤ) (t : ℝ) :
    (deriv (deriv (q n)) t) ^ 2 ≤ 6 * κ ^ 2 * (q (n + 1) t) ^ 2 +
      (24 * κ ^ 2 + 2 * K_high ^ 2) * (q n t) ^ 2 + 6 * κ ^ 2 * (q (n - 1) t) ^ 2 := by
  have hode := ((isClassicalLatticeSolution_iff V κ q).mp hq_sol n).2 t
  rw [discreteLaplacian_apply] at hode
  have hV_sq : (deriv V (q n t)) ^ 2 ≤ K_high ^ 2 * (q n t) ^ 2 := by
    simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (hA.deriv_abs_bounds (q n t)).2 2
  have hlap_sq : (q (n + 1) t - 2 * q n t + q (n - 1) t) ^ 2 ≤
      3 * ((q (n + 1) t) ^ 2 + 4 * (q n t) ^ 2 + (q (n - 1) t) ^ 2) := by
    nlinarith [sq_nonneg (q (n + 1) t + 2 * q n t),
      sq_nonneg (q (n + 1) t - q (n - 1) t), sq_nonneg (2 * q n t + q (n - 1) t)]
  have hsplit : (deriv (deriv (q n)) t) ^ 2 ≤
      2 * (κ * (q (n + 1) t - 2 * q n t + q (n - 1) t)) ^ 2 + 2 * (deriv V (q n t)) ^ 2 := by
    rw [hode]; nlinarith [sq_nonneg (κ * (q (n + 1) t - 2 * q n t + q (n - 1) t) + deriv V (q n t))]
  have h1 : (κ * (q (n + 1) t - 2 * q n t + q (n - 1) t)) ^ 2 ≤
      κ ^ 2 * (3 * ((q (n + 1) t) ^ 2 + 4 * (q n t) ^ 2 + (q (n - 1) t) ^ 2)) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left hlap_sq (sq_nonneg κ)
  linarith

lemma isZeroMeanPeriodicH2State_of_path {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high)
    {Ω κ : ℝ} (hΩ : 0 < Ω) (w : SymmetricHalfPeriodPath Ω)
    (hq_sol : IsClassicalLatticeSolution V κ (fun n t => ((w : ℝ →ᵇ LatticeL2) t) n)) :
    IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) (fun n t => ((w : ℝ →ᵇ LatticeL2) t) n) := by
  set T : ℝ := 2 * Real.pi / Ω
  have hT : 0 < T := by positivity
  let q : ℤ → ℝ → ℝ := fun n t => ((w : ℝ →ᵇ LatticeL2) t) n
  have hq_per : ∀ n : ℤ, Function.Periodic (q n) T := fun n t => by
    dsimp [q]; rw [← SymmetricHalfPeriodPath.site_apply, ← SymmetricHalfPeriodPath.site_apply]
    exact (w.site n).period t
  have hq_mean : ∀ n : ℤ, ∫ t in (0 : ℝ)..T, q n t = 0 := fun n => w.site_zero_mean n
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hq_pt : ∀ t : ℝ, Summable (fun n : ℤ => (q n t) ^ 2) := fun t => by
    simpa [q, Real.norm_eq_abs, sq_abs] using (lp.memℓp ((w : ℝ →ᵇ LatticeL2) t)).summable hp2
  have hq_sol' := (isClassicalLatticeSolution_iff V κ q).mp hq_sol
  have hq_c2 : ∀ n : ℤ, ContDiff ℝ 2 (q n) := fun n => (hq_sol' n).1
  have hq_cont : ∀ n : ℤ, Continuous (q n) := fun n => (hq_c2 n).continuous
  have hq_l2 : Summable (fun n : ℤ => ∫ t in (0 : ℝ)..T, (q n t) ^ 2) := by
    refine summable_of_sum_le (c := T * ‖w‖ ^ 2)
      (fun n => intervalIntegral.integral_nonneg hT.le (fun _ _ => sq_nonneg _)) fun S => ?_
    rw [intervalIntegral_finset_sum_sq hq_cont T S]
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (g := fun _ => ‖w‖ ^ 2) hT.le ((continuous_finset_sum_sq hq_cont S).intervalIntegrable 0 T)
      (continuous_const.intervalIntegrable 0 T) fun t _ => by
        have hle1 := (hq_pt t).sum_le_tsum S (fun _ _ => sq_nonneg _)
        have htsum : ∑' n : ℤ, (q n t) ^ 2 = ‖(w : ℝ →ᵇ LatticeL2) t‖ ^ 2 := by
          simpa [q, Real.norm_eq_abs, sq_abs] using
            (lp.norm_rpow_eq_tsum hp2 ((w : ℝ →ᵇ LatticeL2) t)).symm
        have h1 : ‖(w : ℝ →ᵇ LatticeL2) t‖ ≤ ‖w‖ := (w : ℝ →ᵇ LatticeL2).norm_coe_le_norm t
        have hnorm : ‖(w : ℝ →ᵇ LatticeL2) t‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          nlinarith [norm_nonneg ((w : ℝ →ᵇ LatticeL2) t)]
        linarith
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    linarith
  have hdd_bound := second_deriv_sq_bound_pointwise hA κ q hq_sol
  have hdd_pt : ∀ t : ℝ, Summable (fun n : ℤ => (deriv (deriv (q n)) t) ^ 2) := fun t =>
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => hdd_bound n t)
      ((((Equiv.addRight (1 : ℤ)).summable_iff.mpr (hq_pt t)).mul_left _).add
        ((hq_pt t).mul_left _) |>.add
        (((Equiv.subRight (1 : ℤ)).summable_iff.mpr (hq_pt t)).mul_left _))
  have hdd_l2 : Summable (fun n : ℤ => ∫ t in (0 : ℝ)..T, (deriv (deriv (q n)) t) ^ 2) := by
    have h1 := (Equiv.addRight (1 : ℤ)).summable_iff.mpr hq_l2
    have h2 := (Equiv.subRight (1 : ℤ)).summable_iff.mpr hq_l2
    refine Summable.of_nonneg_of_le
      (fun n => intervalIntegral.integral_nonneg hT.le (fun _ _ => sq_nonneg _)) (fun n => ?_)
      (((h1.mul_left (6 * κ ^ 2)).add (hq_l2.mul_left (24 * κ ^ 2 + 2 * K_high ^ 2))).add
        (h2.mul_left (6 * κ ^ 2)))
    have hdd_cont := (ContDiff.deriv' (n := 0) (ContDiff.deriv' (n := 1) (hq_c2 n))).continuous
    have hi1 : IntervalIntegrable (fun t => 6 * κ ^ 2 * (q (n + 1) t) ^ 2)
        MeasureTheory.volume 0 T :=
      (((hq_cont (n + 1)).pow 2).const_mul _).intervalIntegrable 0 T
    have hi2 : IntervalIntegrable (fun t => (24 * κ ^ 2 + 2 * K_high ^ 2) * (q n t) ^ 2)
        MeasureTheory.volume 0 T :=
      (((hq_cont n).pow 2).const_mul _).intervalIntegrable 0 T
    have hi3 : IntervalIntegrable (fun t => 6 * κ ^ 2 * (q (n - 1) t) ^ 2)
        MeasureTheory.volume 0 T :=
      (((hq_cont (n - 1)).pow 2).const_mul _).intervalIntegrable 0 T
    have hmono := intervalIntegral.integral_mono_on hT.le
      ((hdd_cont.pow 2 : Continuous (fun t => (deriv (deriv (q n)) t) ^ 2)).intervalIntegrable
        0 T) ((hi1.add hi2).add hi3) (fun t _ => hdd_bound n t)
    rwa [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
  have hd_bound : ∀ (n : ℤ) (t : ℝ),
      (deriv (q n) t) ^ 2 ≤ T * ∫ τ in (0 : ℝ)..T, (deriv (deriv (q n)) τ) ^ 2 := by
    intro n t
    obtain ⟨s, hs_mem, hshift⟩ :=
      (periodic_deriv_of_periodic (hq_c2 n) (hq_per n)).exists_mem_Ico hT t 0
    rw [zero_add] at hs_mem; rw [hshift]
    have h0 := deriv_zero_of_even (hq_c2 n) (fun x => by dsimp [q]; rw [w.even x])
    have hc1 := ContDiff.deriv' (n := 1) (hq_c2 n)
    have hdd_cont := (ContDiff.deriv' (n := 0) hc1).continuous
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ => (hc1.differentiable (by norm_num)).differentiableAt.hasDerivAt)
      (hdd_cont.intervalIntegrable 0 s)
    rw [h0, sub_zero] at hftc
    have hcs := sq_intervalIntegral_le hs_mem.1 hdd_cont
    rw [hftc, sub_zero] at hcs
    have hint_le := intervalIntegral.integral_mono_interval (μ := MeasureTheory.volume)
      le_rfl hs_mem.1 hs_mem.2.le (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((hdd_cont.pow 2 : Continuous (fun τ => (deriv (deriv (q n)) τ) ^ 2)).intervalIntegrable
        0 T)
    have hint_nn := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hs_mem.1
      (f := fun τ => (deriv (deriv (q n)) τ) ^ 2) (fun _ _ => sq_nonneg _)
    nlinarith [hs_mem.1, hs_mem.2]
  have hd_pt : ∀ t : ℝ, Summable (fun n : ℤ => (deriv (q n) t) ^ 2) := fun t =>
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => hd_bound n t) (hdd_l2.mul_left T)
  have hd_l2 : Summable (fun n : ℤ => ∫ t in (0 : ℝ)..T, (deriv (q n) t) ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun n => intervalIntegral.integral_nonneg hT.le (fun _ _ => sq_nonneg _))
      (fun n => ?_) (hdd_l2.mul_left (T * T))
    have hd_cont := (ContDiff.deriv' (n := 1) (hq_c2 n)).continuous
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hT.le
      ((hd_cont.pow 2 : Continuous (fun t => (deriv (q n) t) ^ 2)).intervalIntegrable 0 T)
      (continuous_const.intervalIntegrable 0 T) (fun t _ => hd_bound n t)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc] at hmono
    exact hmono
  exact isZeroMeanPeriodicH2State_of_classical hΩ hq_c2 hq_per hq_mean hq_pt hd_pt hdd_pt
    hq_l2 hd_l2 hdd_l2

lemma antiIntegrableMap_lip_on {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) (hV3 : ContDiff ℝ 3 V)
    {Ω : ℝ} (hΩ : 1 < Ω) {x_0 : ℝ → ℝ}
    (hx0_cont : Continuous x_0) (hx0_bnd : ∃ C, ∀ t₁ t₂, dist (x_0 t₁) (x_0 t₂) ≤ C)
    (hx0_even : ∀ t : ℝ, x_0 (-t) = x_0 t)
    (hx0_anti : ∀ t : ℝ, x_0 (t + Real.pi / Ω) = -x_0 t)
    {C_0 : ℝ} (hC0 : 0 < C_0)
    (G_0 : SymmetricHalfPeriodScalar Ω →ₗ[ℝ] SymmetricHalfPeriodScalar Ω)
    (hG0_bound : ∀ f : SymmetricHalfPeriodScalar Ω, ‖G_0 f‖ ≤ C_0 * ‖f‖)
    {r B_x0 M_3 : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B_x0) (hM3 : 0 ≤ M_3)
    (hx0_le : ∀ t : ℝ, |x_0 t| ≤ B_x0)
    (hV3_le : ∀ z : ℝ, |z| ≤ B_x0 + r → |deriv (deriv (deriv V)) z| ≤ M_3)
    (κ : ℝ) {u v : SymmetricHalfPeriodPath Ω}
    (hu : u ∈ Metric.closedBall (0 : SymmetricHalfPeriodPath Ω) r)
    (hv : v ∈ Metric.closedBall (0 : SymmetricHalfPeriodPath Ω) r) :
    dist (antiIntegrableMap hA hΩ hx0_cont hx0_bnd hx0_even hx0_anti hC0 G_0 hG0_bound κ u)
      (antiIntegrableMap hA hΩ hx0_cont hx0_bnd hx0_even hx0_anti hC0 G_0 hG0_bound κ v) ≤
      latGreenBound Ω C_0 * (4 * |κ| + M_3 * r) * dist u v := by
  rw [dist_eq_norm, dist_eq_norm, antiIntegrableMap_def, antiIntegrableMap_def, latGreen_sub]
  set u_0 := seedPath Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti
  set R := nonlinearRemainderPath hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti
  have hsub_in :
      (κ • discreteLaplacianPath (u_0 + u) - R u) -
        (κ • discreteLaplacianPath (u_0 + v) - R v) =
      κ • discreteLaplacianPath (u - v) - (R u - R v) := by
    have hdl : κ • discreteLaplacianPath (u_0 + u) - κ • discreteLaplacianPath (u_0 + v) =
        κ • discreteLaplacianPath (u - v) := by
      rw [← smul_sub, discreteLaplacianPath_sub, add_sub_add_left_eq_sub]
    rw [← hdl]; abel
  rw [hsub_in]
  have h1 : ‖κ • discreteLaplacianPath (u - v)‖ ≤ 4 * |κ| * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left (norm_discreteLaplacianPath_le (u - v)) (abs_nonneg κ)]
  have h2 := norm_nonlinearRemainderPath_sub_le hA hV3 hx0_cont hx0_bnd hx0_even hx0_anti
    hr hB hM3 hx0_le hV3_le hu hv
  have hnorm_in : ‖κ • discreteLaplacianPath (u - v) - (R u - R v)‖ ≤
      (4 * |κ| + M_3 * r) * ‖u - v‖ := by
    linarith [norm_sub_le (κ • discreteLaplacianPath (u - v)) (R u - R v)]
  exact (norm_latGreen_le hΩ hC0 G_0 hG0_bound _).trans
    ((mul_le_mul_of_nonneg_left hnorm_in (latGreenBound_pos hΩ hC0).le).trans_eq (by ring))

/-- **Repaired Weak-Coupling Breather Existence**:
Given a `C^3` potential `V` satisfying Condition **A**, an anti-integrable non-degenerate
time-reversible half-period anti-symmetric `C^2` orbit `x_0` of frequency `Ω > 1` with bounded
linearized Hill inverse `G_0`, there exists `κ₀ > 0` such that for every `|κ| ≤ κ₀`, the
infinite lattice admits a nonzero `C^3` classical `(2π / Ω)`-periodic solution in
`H^2([0, T]; ℓ^2)` with zero time average. -/
theorem exists_nontrivial_breather_weak_coupling
    {V : ℝ → ℝ} {K_low K_high : ℝ} (hA : PotentialConditionAWith V K_low K_high)
    (hV3 : ContDiff ℝ 3 V) {Ω : ℝ} (hΩ : 1 < Ω)
    {x_0 : ℝ → ℝ} (hx0_c2 : ContDiff ℝ 2 x_0)
    (hx0_even : ∀ t : ℝ, x_0 (-t) = x_0 t)
    (hx0_anti : ∀ t : ℝ, x_0 (t + Real.pi / Ω) = -x_0 t)
    (hx0_ne : ∃ t : ℝ, x_0 t ≠ 0)
    (hx0_ode : ∀ t : ℝ, deriv (deriv x_0) t + deriv V (x_0 t) = 0)
    {C_0 : ℝ} (hC0 : 0 < C_0)
    (G_0 : SymmetricHalfPeriodScalar Ω →ₗ[ℝ] SymmetricHalfPeriodScalar Ω)
    (hG0_bound : ∀ f : SymmetricHalfPeriodScalar Ω, ‖G_0 f‖ ≤ C_0 * ‖f‖)
    (hG0_ode : ∀ f : SymmetricHalfPeriodScalar Ω,
      ContDiff ℝ 2 (G_0 f : ℝ →ᵇ ℝ) ∧
        ∀ t : ℝ, deriv (deriv (G_0 f : ℝ →ᵇ ℝ)) t +
          deriv (deriv V) (x_0 t) * (G_0 f : ℝ →ᵇ ℝ) t = (f : ℝ →ᵇ ℝ) t) :
    ∃ κ₀ > 0, ∀ κ : ℝ, |κ| ≤ κ₀ →
      ∃ q : ℤ → ℝ → ℝ,
        (∃ n : ℤ, ∃ t : ℝ, q n t ≠ 0) ∧
        (∀ n : ℤ, ContDiff ℝ 3 (q n)) ∧
        IsClassicalLatticeSolution V κ q ∧
        IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q := by
  have hΩ_pos : 0 < Ω := by linarith
  have hx0_cont : Continuous x_0 := hx0_c2.continuous
  set T : ℝ := 2 * Real.pi / Ω
  have hT : 0 < T := by positivity
  have hx0_per : Function.Periodic x_0 T := fun t => by
    rw [show t + T = (t + Real.pi / Ω) + Real.pi / Ω by dsimp [T]; ring,
      hx0_anti, hx0_anti, neg_neg]
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) T) hx0_cont.continuousOn
  let B_x0 : ℝ := max B₀ 0
  have hx0_le : ∀ t : ℝ, |x_0 t| ≤ B_x0 := fun t => by
    obtain ⟨s, hs_mem, hshift⟩ := hx0_per.exists_mem_Ico hT t 0
    rw [zero_add] at hs_mem; rw [hshift]
    have hs_bd : |x_0 s| ≤ B₀ := by simpa [Real.norm_eq_abs] using hB₀ s ⟨hs_mem.1, hs_mem.2.le⟩
    exact hs_bd.trans (le_max_left _ _)
  have hx0_bnd : ∃ C, ∀ t₁ t₂, dist (x_0 t₁) (x_0 t₂) ≤ C := ⟨2 * B_x0, fun t₁ t₂ => by
    rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hx0_le t₁, hx0_le t₂])⟩
  let u_0 := seedPath Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti
  have hu0_pos : 0 < ‖u_0‖ :=
    norm_seedPath_pos Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti hx0_ne
  let L := latGreenBound Ω C_0
  have hL_pos : 0 < L := latGreenBound_pos hΩ hC0
  have hV3_cont := (ContDiff.deriv' (n := 0) (ContDiff.deriv' (n := 1)
    (ContDiff.deriv' (n := 2) hV3))).continuous
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-(B_x0 + ‖u_0‖ / 2)) (B_x0 + ‖u_0‖ / 2)) hV3_cont.continuousOn
  let M_3 : ℝ := max M₀ 0
  have hV3_le_max : ∀ z : ℝ, |z| ≤ B_x0 + ‖u_0‖ / 2 → |deriv (deriv (deriv V)) z| ≤ M_3 := by
    intro z hz
    have hz_bd : |deriv (deriv (deriv V)) z| ≤ M₀ := by
      simpa [Real.norm_eq_abs] using hM₀ z (abs_le.mp hz)
    exact hz_bd.trans (le_max_left _ _)
  let r : ℝ := min (‖u_0‖ / 2) (1 / (4 * L * (M_3 + 1)))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_le_half : r ≤ ‖u_0‖ / 2 := min_le_left _ _
  have hr_lt_u0 : r < ‖u_0‖ := hr_le_half.trans_lt (by linarith)
  have hV3_le : ∀ z : ℝ, |z| ≤ B_x0 + r → |deriv (deriv (deriv V)) z| ≤ M_3 := fun z hz =>
    hV3_le_max z (hz.trans (add_le_add le_rfl hr_le_half))
  have hM3_pos : 0 < M_3 + 1 := by have : 0 ≤ M_3 := le_max_right _ _; positivity
  have hL_M3_r : L * (M_3 * r) ≤ 1 / 4 := by
    have h1 : M_3 * r ≤ (M_3 + 1) * (1 / (4 * L * (M_3 + 1))) :=
      mul_le_mul (by linarith) (min_le_right _ _) hr_pos.le (by positivity)
    have h2 : L * ((M_3 + 1) * (1 / (4 * L * (M_3 + 1)))) = 1 / 4 := by field_simp
    exact (mul_le_mul_of_nonneg_left h1 hL_pos.le).trans_eq h2
  let κ₀ : ℝ := min (1 / (16 * L)) (r / (8 * L * ‖u_0‖))
  refine ⟨κ₀, lt_min (by positivity) (by positivity), fun κ hκ => ?_⟩
  have hκ_le1 : |κ| ≤ 1 / (16 * L) := hκ.trans (min_le_left _ _)
  have hκ_le2 : |κ| ≤ r / (8 * L * ‖u_0‖) := hκ.trans (min_le_right _ _)
  let Φ := antiIntegrableMap hA hΩ hx0_cont hx0_bnd hx0_even hx0_anti hC0 G_0 hG0_bound κ
  let S : Set (SymmetricHalfPeriodPath Ω) := Metric.closedBall 0 r
  have hΦ_lip : ∀ u ∈ S, ∀ v ∈ S, dist (Φ u) (Φ v) ≤ (1 / 2 : ℝ) * dist u v := fun u hu v hv => by
    have hraw := antiIntegrableMap_lip_on hA hV3 hΩ hx0_cont hx0_bnd hx0_even hx0_anti hC0 G_0
      hG0_bound hr_pos.le (le_max_right _ _) (le_max_right _ _) hx0_le hV3_le κ hu hv
    have hLκ : L * (4 * |κ|) ≤ 1 / 4 := by
      have h1 : L * (4 * |κ|) ≤ L * (4 * (1 / (16 * L))) := by gcongr
      exact h1.trans_eq (by field_simp; norm_num)
    have hcoef : L * (4 * |κ| + M_3 * r) ≤ 1 / 2 := by
      rw [show L * (4 * |κ| + M_3 * r) = L * (4 * |κ|) + L * (M_3 * r) by ring]; linarith
    exact hraw.trans (mul_le_mul_of_nonneg_right hcoef dist_nonneg)
  have hΦ_zero : ‖Φ 0‖ ≤ r / 2 := by
    have h0eq : Φ 0 = latGreen hΩ hC0 G_0 hG0_bound (κ • discreteLaplacianPath u_0) := by
      dsimp only [Φ]
      rw [antiIntegrableMap_def, add_zero,
        nonlinearRemainderPath_zero hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti, sub_zero]
    have h1 : ‖κ • discreteLaplacianPath u_0‖ ≤ (r / (8 * L * ‖u_0‖)) * (4 * ‖u_0‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hκ_le2 (norm_discreteLaplacianPath_le u_0) (norm_nonneg _) (by positivity)
    have h2 : L * ((r / (8 * L * ‖u_0‖)) * (4 * ‖u_0‖)) = r / 2 := by field_simp; ring
    rw [h0eq]
    exact (norm_latGreen_le hΩ hC0 G_0 hG0_bound _).trans
      ((mul_le_mul_of_nonneg_left h1 hL_pos.le).trans_eq h2)
  have h0_mem : (0 : SymmetricHalfPeriodPath Ω) ∈ S := Metric.mem_closedBall_self hr_pos.le
  have hMapsTo : Set.MapsTo Φ S S := fun u hu => by
    have hu_norm : ‖u‖ ≤ r := by rw [Metric.mem_closedBall, dist_zero_right] at hu; exact hu
    have hdiff := hΦ_lip u hu 0 h0_mem
    rw [dist_eq_norm, dist_zero_right] at hdiff
    have hnorm : ‖Φ u‖ ≤ ‖Φ u - Φ 0‖ + ‖Φ 0‖ := norm_le_norm_sub_add (Φ u) (Φ 0)
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hContr : ContractingWith (1 / 2 : ℝ≥0) (hMapsTo.restrict Φ S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (Φ u.1) (Φ v.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist u.1 v.1
    exact (hΦ_lip u.1 u.2 v.1 v.2).trans_eq (by norm_num)
  obtain ⟨u_star, hu_mem, hu_fix, _, _⟩ :=
    hContr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hMapsTo h0_mem
      (edist_ne_top 0 (Φ 0))
  have hu_norm : ‖u_star‖ ≤ r := by
    rw [Metric.mem_closedBall, dist_zero_right] at hu_mem; exact hu_mem
  let w : SymmetricHalfPeriodPath Ω := u_0 + u_star
  let q : ℤ → ℝ → ℝ := fun n t => ((w : ℝ →ᵇ LatticeL2) t) n
  have hne_zero : ∃ n : ℤ, ∃ t : ℝ, q n t ≠ 0 := by
    by_contra hzero; push Not at hzero
    have hw0 : w = 0 := by ext t n; exact hzero n t
    have hnorm_eq : ‖u_0‖ = ‖u_star‖ := by rw [eq_neg_of_add_eq_zero_left hw0, norm_neg]
    linarith
  have hq_sol : IsClassicalLatticeSolution V κ q := by
    rw [isClassicalLatticeSolution_iff]
    let rhs := κ • discreteLaplacianPath w -
      nonlinearRemainderPath hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti u_star
    have hu_lat : u_star = latGreen hΩ hC0 G_0 hG0_bound rhs := by
      have hfix : Φ u_star = u_star := hu_fix
      dsimp only [Φ] at hfix; rw [antiIntegrableMap_def] at hfix; exact hfix.symm
    have hrhs_eval : ∀ (t : ℝ) (n : ℤ), (rhs.site n : ℝ →ᵇ ℝ) t =
        κ * discreteLaplacian (fun m => q m t) n -
          ((nonlinearRemainderPath hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti u_star :
            ℝ →ᵇ LatticeL2) t) n := fun t n => by
      rw [SymmetricHalfPeriodPath.site_apply]
      have heval : ((rhs : ℝ →ᵇ LatticeL2) t) n =
          κ * ((discreteLaplacianPath w : ℝ →ᵇ LatticeL2) t) n -
            ((nonlinearRemainderPath hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti u_star :
              ℝ →ᵇ LatticeL2) t) n := rfl
      rw [heval, discreteLaplacianPath_apply]
    have hu_eval : ∀ (t : ℝ) (n : ℤ), ((u_star : ℝ →ᵇ LatticeL2) t) n =
        if n = 0 then (G_0 (rhs.site 0) : ℝ →ᵇ ℝ) t
        else freeSiteGreenFun Ω (rhs.site n : ℝ →ᵇ ℝ) t := fun t n => by
      have heq : ((u_star : ℝ →ᵇ LatticeL2) t) n =
          ((latGreen hΩ hC0 G_0 hG0_bound rhs : ℝ →ᵇ LatticeL2) t) n := by rw [← hu_lat]
      rw [heq, latGreen_apply, rawLatGreen_def]
    have hq_split : ∀ (n : ℤ) (t : ℝ),
        q n t = ((u_0 : ℝ →ᵇ LatticeL2) t) n + ((u_star : ℝ →ᵇ LatticeL2) t) n := fun _ _ => rfl
    intro n
    by_cases hn : n = 0
    · subst hn
      have hq0_fn : q 0 = fun t => x_0 t + (G_0 (rhs.site 0) : ℝ →ᵇ ℝ) t := funext fun t => by
        rw [hq_split 0 t, seedPath_apply, hu_eval t 0]; simp only [↓reduceIte]
      obtain ⟨hc2_G, hode_G⟩ := hG0_ode (rhs.site 0)
      refine ⟨hq0_fn ▸ hx0_c2.add hc2_G, fun t => ?_⟩
      rw [hq0_fn, second_deriv_add hx0_c2 hc2_G t]
      have hu0_val : ((u_star : ℝ →ᵇ LatticeL2) t) 0 = (G_0 (rhs.site 0) : ℝ →ᵇ ℝ) t := by
        rw [hu_eval t 0]; simp only [↓reduceIte]
      have hode_Gt := hode_G t
      have hrhs0 := hrhs_eval t 0
      rw [nonlinearRemainderPath_apply] at hrhs0; simp only [↓reduceIte] at hrhs0
      dsimp only
      rw [← hu0_val] at hode_Gt ⊢
      linarith [hode_Gt, hx0_ode t]
    · have hqn_fn : q n = freeSiteGreenFun Ω (rhs.site n : ℝ →ᵇ ℝ) := funext fun t => by
        rw [hq_split n t, seedPath_apply, hu_eval t n]; simp only [hn, ↓reduceIte, zero_add]
      obtain ⟨hc2_free, hode_free⟩ := freeSiteGreenFun_ode hΩ (rhs.site n)
      refine ⟨hqn_fn ▸ hc2_free, fun t => ?_⟩
      have hode_n := hode_free t; rw [← hqn_fn] at hode_n
      have hrhs_n := hrhs_eval t n
      rw [nonlinearRemainderPath_apply] at hrhs_n; simp only [hn, ↓reduceIte] at hrhs_n
      have hqn_u : ((u_star : ℝ →ᵇ LatticeL2) t) n = q n t := by
        rw [hq_split n t, seedPath_apply]; simp only [hn, ↓reduceIte, zero_add]
      rw [hqn_u, hA.deriv_remainder_eq (q n t)] at hrhs_n
      linarith
  exact ⟨q, hne_zero, smoothness_bootstrap_remark_i hA hq_sol, hq_sol,
    isZeroMeanPeriodicH2State_of_path hA hΩ_pos w hq_sol⟩

end

end

end Papers.arxiv_2011_09738
