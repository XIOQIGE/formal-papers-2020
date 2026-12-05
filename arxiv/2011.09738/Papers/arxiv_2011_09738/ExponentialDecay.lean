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

public import Papers.arxiv_2011_09738.BreatherExistence
public import Papers.arxiv_2011_09738.ConcreteBreatherSeed
import Papers.arxiv_2011_09738.SpatialOperators
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exponential Spatial Decay and Weighted Non-Compactness for Discrete Klein-Gordon Breathers

This module formalizes both parts of the exponentially weighted spatial decay analysis for
weak-coupling single-site breathers on `ℤ`:

1. **Positive exponential decay (`exists_exponentially_decaying_breather_weak_coupling`)**:
   For every decay exponent `α > 0`, the anti-integrable continuation map preserves the closed
   exponentially weighted subset `expWeightedPathSet Ω r α ⊆ closedBall 0 r` for small `|κ| ≤ κ₀`,
   producing nonzero `C^3` periodic breathers satisfying `|q_n(t)| ≤ C exp(-α |n|)`, instantiated
   concretely in `breather_exponential_decay_nonvacuous`.
2. **Negative weighted compactness (`counterexample_weighted_noncompact`)**:
   Passing to exponentially weighted `ℓ^2_α` norms (`weightedX0NormSq`, `weightedX2NormSq`) does
   not yield compact embedding `X^2_α ↪ X^0_α`: the rescaled translates `weightedShiftMode α Ω N`
   remain uniformly bounded in `X^2_α` with pairwise `X^0_α` distance squared `1` for all `α ∈ ℝ`.

All declarations live strictly inside `namespace Papers.arxiv_2011_09738` under standard Lean
axioms.
-/

namespace Papers.arxiv_2011_09738

open Real Filter Topology ENNReal MeasureTheory
open scoped ContDiff BoundedContinuousFunction NNReal

noncomputable section

public section

/-! ### 1. Exponentially Weighted Closed Ball and Weak-Coupling Spatial Decay -/

/-- Closed subset of `SymmetricHalfPeriodPath Ω` consisting of paths inside `closedBall 0 r`
whose coordinates satisfy the uniform spatial decay bound `|u_n(t)| ≤ r exp(-α |n|)`. -/
def expWeightedPathSet (Ω r α : ℝ) : Set (SymmetricHalfPeriodPath Ω) :=
  {u ∈ Metric.closedBall (0 : SymmetricHalfPeriodPath Ω) r |
    ∀ (n : ℤ) (t : ℝ), |((u : ℝ →ᵇ LatticeL2) t) n| ≤ r * Real.exp (-α * |(n : ℝ)|)}

lemma expWeightedPathSet_def (Ω r α : ℝ) :
    expWeightedPathSet Ω r α =
      {u ∈ Metric.closedBall (0 : SymmetricHalfPeriodPath Ω) r |
        ∀ (n : ℤ) (t : ℝ), |((u : ℝ →ᵇ LatticeL2) t) n| ≤ r * Real.exp (-α * |(n : ℝ)|)} := by
  unfold expWeightedPathSet; rfl

lemma mem_expWeightedPathSet {Ω r α : ℝ} {u : SymmetricHalfPeriodPath Ω} :
    u ∈ expWeightedPathSet Ω r α ↔
      u ∈ Metric.closedBall (0 : SymmetricHalfPeriodPath Ω) r ∧
        ∀ (n : ℤ) (t : ℝ), |((u : ℝ →ᵇ LatticeL2) t) n| ≤ r * Real.exp (-α * |(n : ℝ)|) := by
  unfold expWeightedPathSet; rfl

/-- The exponentially weighted path subset `expWeightedPathSet Ω r α` is closed in
`SymmetricHalfPeriodPath Ω`. -/
theorem isClosed_expWeightedPathSet (Ω r α : ℝ) :
    IsClosed (expWeightedPathSet Ω r α) := by
  have hset :
      expWeightedPathSet Ω r α =
        Metric.closedBall (0 : SymmetricHalfPeriodPath Ω) r ∩
          ⋂ (n : ℤ) (t : ℝ),
            {u : SymmetricHalfPeriodPath Ω |
              |((u : ℝ →ᵇ LatticeL2) t) n| ≤ r * Real.exp (-α * |(n : ℝ)|)} := by
    ext u
    rw [mem_expWeightedPathSet, Set.mem_inter_iff]
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hset]
  refine Metric.isClosed_closedBall.inter (isClosed_iInter fun n => isClosed_iInter fun t => ?_)
  have heval : Continuous (fun u : SymmetricHalfPeriodPath Ω => ((u : ℝ →ᵇ LatticeL2) t) n) :=
    (coord_continuous_l2 n).comp
      ((continuous_apply t).comp (BoundedContinuousFunction.continuous_coe.comp
        continuous_subtype_val))
  exact isClosed_le heval.abs continuous_const

private lemma exp_neg_abs_add_one_le {α : ℝ} (hα : 0 < α) (n : ℤ) :
    Real.exp (-α * |((n + 1 : ℤ) : ℝ)|) ≤ Real.exp α * Real.exp (-α * |(n : ℝ)|) := by
  have htri : |(n : ℝ)| ≤ |((n + 1 : ℤ) : ℝ)| + 1 := by
    rw [Int.cast_add, Int.cast_one]; simpa using abs_add_le ((n : ℝ) + 1) (-1)
  have hexp : -α * |((n + 1 : ℤ) : ℝ)| ≤ α + (-α * |(n : ℝ)|) := by nlinarith
  exact (Real.exp_le_exp.mpr hexp).trans_eq (Real.exp_add α (-α * |(n : ℝ)|))

private lemma exp_neg_abs_sub_one_le {α : ℝ} (hα : 0 < α) (n : ℤ) :
    Real.exp (-α * |((n - 1 : ℤ) : ℝ)|) ≤ Real.exp α * Real.exp (-α * |(n : ℝ)|) := by
  have htri : |(n : ℝ)| ≤ |((n - 1 : ℤ) : ℝ)| + 1 := by
    rw [Int.cast_sub, Int.cast_one]; simpa using abs_add_le ((n : ℝ) - 1) 1
  have hexp : -α * |((n - 1 : ℤ) : ℝ)| ≤ α + (-α * |(n : ℝ)|) := by nlinarith
  exact (Real.exp_le_exp.mpr hexp).trans_eq (Real.exp_add α (-α * |(n : ℝ)|))

private lemma path_sub_smul_apply {Ω : ℝ} (c : ℝ) (a b : SymmetricHalfPeriodPath Ω) (t : ℝ)
    (n : ℤ) :
    (((c • a - b : SymmetricHalfPeriodPath Ω) : ℝ →ᵇ LatticeL2) t) n =
      c * ((a : ℝ →ᵇ LatticeL2) t) n - ((b : ℝ →ᵇ LatticeL2) t) n := rfl

private lemma deriv_remainder_abs_le_of_third_deriv {V : ℝ → ℝ} {K_low K_high : ℝ}
    (hA : PotentialConditionAWith V K_low K_high) (hV3 : ContDiff ℝ 3 V)
    {r M_3 y : ℝ} (hr : 0 ≤ r) (hM3 : 0 ≤ M_3)
    (hV3_le : ∀ z : ℝ, |z| ≤ r → |deriv (deriv (deriv V)) z| ≤ M_3) (hy : |y| ≤ r) :
    |deriv (remainderPotential V) y| ≤ M_3 * r * |y| := by
  have hV1 : ContDiff ℝ 2 (deriv V) := ContDiff.deriv' (n := 2) hV3
  have hV''_diff : Differentiable ℝ (deriv (deriv V)) :=
    (ContDiff.deriv' (n := 1) hV1).differentiable (by norm_num)
  have hW'_diff : Differentiable ℝ (deriv (remainderPotential V)) :=
    (ContDiff.deriv' (n := 1) hA.remainder_contDiff).differentiable (by norm_num)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-r) r := ⟨by linarith, hr⟩
  have hW''_le : ∀ z ∈ Set.Icc (-r) r, |deriv (deriv (remainderPotential V)) z| ≤ M_3 * r := by
    intro z hz
    have hz_abs : |z| ≤ r := abs_le.mpr hz
    rw [hA.second_deriv_remainder_eq z, ← hA.zero_second_deriv]
    have hbd := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv (deriv V))
      (s := Set.Icc (-r) r) (C := M_3) (fun _ _ => hV''_diff.differentiableAt)
      (fun w hw => by rw [Real.norm_eq_abs]; exact hV3_le w (abs_le.mpr hw))
      (convex_Icc _ _) h0_mem hz
    rw [Real.norm_eq_abs, sub_zero] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left hz_abs hM3)
  have hbd := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv (remainderPotential V))
    (s := Set.Icc (-r) r) (C := M_3 * r) (fun _ _ => hW'_diff.differentiableAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact hW''_le z hz)
    (convex_Icc _ _) h0_mem (abs_le.mp hy)
  simpa [Real.norm_eq_abs, hA.remainder_zero_deriv] using hbd

private lemma abs_kappa_laplacian_seed_le {Ω : ℝ} (x_0 : ℝ → ℝ)
    (hx0_cont : Continuous x_0) (hx0_bnd : ∃ C, ∀ t₁ t₂, dist (x_0 t₁) (x_0 t₂) ≤ C)
    (hx0_even : ∀ t : ℝ, x_0 (-t) = x_0 t)
    (hx0_anti : ∀ t : ℝ, x_0 (t + Real.pi / Ω) = -x_0 t)
    {L r α κ : ℝ} (hL : 0 < L) (hr : 0 ≤ r)
    (hu0_pos : 0 < ‖seedPath Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti‖)
    (hκ : |κ| ≤ r * Real.exp (-α) /
      (8 * L * ‖seedPath Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti‖))
    {n : ℤ} (hn : n ≠ 0) (s : ℝ) :
    |κ * discreteLaplacian (fun m =>
        ((seedPath Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti : ℝ →ᵇ LatticeL2) s) m) n| ≤
      (1 / (8 * L)) * r * Real.exp (-α * |(n : ℝ)|) := by
  set u_0 := seedPath Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti
  set Nu : ℝ := ‖u_0‖
  have hu0_app : ∀ m : ℤ, ((u_0 : ℝ →ᵇ LatticeL2) s) m = if m = 0 then x_0 s else 0 :=
    fun m => seedPath_apply Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti s m
  have hx0_le : |x_0 s| ≤ Nu := by
    have heq : x_0 s = (u_0.site 0 : ℝ →ᵇ ℝ) s := by
      rw [SymmetricHalfPeriodPath.site_apply, hu0_app]; simp only [↓reduceIte]
    rw [heq]; exact ((u_0.site 0).abs_le_norm s).trans (u_0.norm_site_le 0)
  rw [discreteLaplacian_apply, hu0_app (n + 1), hu0_app n, hu0_app (n - 1)]
  simp only [hn, ↓reduceIte, mul_zero, sub_zero]
  by_cases h1 : n = 1 ∨ n = -1
  · have hlap : (if n + 1 = 0 then x_0 s else 0) + (if n - 1 = 0 then x_0 s else 0) = x_0 s := by
      rcases h1 with rfl | rfl <;> norm_num
    have habs : |(n : ℝ)| = 1 := by rcases h1 with rfl | rfl <;> norm_num
    rw [hlap, abs_mul, habs, mul_one]
    have hκ' : |κ| ≤ r * Real.exp (-α) / (8 * L * Nu) := hκ
    have hmul : |κ| * |x_0 s| ≤ (r * Real.exp (-α) / (8 * L * Nu)) * Nu :=
      mul_le_mul hκ' hx0_le (abs_nonneg _) (by positivity)
    exact hmul.trans_eq (by field_simp [hL.ne', hu0_pos.ne'])
  · push Not at h1
    simp only [show n + 1 ≠ 0 by omega, show n - 1 ≠ 0 by omega, ↓reduceIte, add_zero, mul_zero,
      abs_zero]
    positivity

private lemma isClassicalLatticeSolution_of_fixedPoint
    {V : ℝ → ℝ} {K_low K_high : ℝ} (hA : PotentialConditionAWith V K_low K_high)
    {Ω : ℝ} (hΩ : 1 < Ω) {x_0 : ℝ → ℝ} (hx0_c2 : ContDiff ℝ 2 x_0)
    (hx0_even : ∀ t : ℝ, x_0 (-t) = x_0 t)
    (hx0_anti : ∀ t : ℝ, x_0 (t + Real.pi / Ω) = -x_0 t)
    (hx0_ode : ∀ t : ℝ, deriv (deriv x_0) t + deriv V (x_0 t) = 0)
    {C_0 : ℝ} (hC0 : 0 < C_0)
    (G_0 : SymmetricHalfPeriodScalar Ω →ₗ[ℝ] SymmetricHalfPeriodScalar Ω)
    (hG0_bound : ∀ f : SymmetricHalfPeriodScalar Ω, ‖G_0 f‖ ≤ C_0 * ‖f‖)
    (hG0_ode : ∀ f : SymmetricHalfPeriodScalar Ω,
      ContDiff ℝ 2 (G_0 f : ℝ →ᵇ ℝ) ∧
        ∀ t : ℝ, deriv (deriv (G_0 f : ℝ →ᵇ ℝ)) t +
          deriv (deriv V) (x_0 t) * (G_0 f : ℝ →ᵇ ℝ) t = (f : ℝ →ᵇ ℝ) t)
    (hx0_cont : Continuous x_0) (hx0_bnd : ∃ C, ∀ t₁ t₂, dist (x_0 t₁) (x_0 t₂) ≤ C)
    (κ : ℝ) (u_star : SymmetricHalfPeriodPath Ω)
    (hu_fix : antiIntegrableMap hA hΩ hx0_cont hx0_bnd hx0_even hx0_anti hC0 G_0 hG0_bound κ
        u_star = u_star) :
    IsClassicalLatticeSolution V κ
      (fun n t => ((seedPath Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti + u_star :
        ℝ →ᵇ LatticeL2) t) n) := by
  let u_0 := seedPath Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti
  let w : SymmetricHalfPeriodPath Ω := u_0 + u_star
  let q : ℤ → ℝ → ℝ := fun n t => ((w : ℝ →ᵇ LatticeL2) t) n
  change IsClassicalLatticeSolution V κ q
  rw [isClassicalLatticeSolution_iff]
  let rhs := κ • discreteLaplacianPath w -
    nonlinearRemainderPath hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti u_star
  have hu_lat : u_star = latGreen hΩ hC0 G_0 hG0_bound rhs := by
    have hfix := hu_fix; rw [antiIntegrableMap_def] at hfix; exact hfix.symm
  have hrhs_eval : ∀ (t : ℝ) (n : ℤ), (rhs.site n : ℝ →ᵇ ℝ) t =
      κ * discreteLaplacian (fun m => q m t) n -
        ((nonlinearRemainderPath hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti u_star :
          ℝ →ᵇ LatticeL2) t) n := fun t n => by
    rw [SymmetricHalfPeriodPath.site_apply]; dsimp only [rhs]
    rw [path_sub_smul_apply, discreteLaplacianPath_apply]
  have hu_eval : ∀ (t : ℝ) (n : ℤ), ((u_star : ℝ →ᵇ LatticeL2) t) n =
      if n = 0 then (G_0 (rhs.site 0) : ℝ →ᵇ ℝ) t
      else freeSiteGreenFun Ω (rhs.site n : ℝ →ᵇ ℝ) t := fun t n => by
    rw [show ((u_star : ℝ →ᵇ LatticeL2) t) n =
        ((latGreen hΩ hC0 G_0 hG0_bound rhs : ℝ →ᵇ LatticeL2) t) n by rw [← hu_lat],
      latGreen_apply, rawLatGreen_def]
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
    dsimp only; rw [← hu0_val] at hode_Gt ⊢; linarith [hode_Gt, hx0_ode t]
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

/-- **Exponential Spatial Decay of Weak-Coupling Single-Site Breathers**:
Under the hypotheses of `exists_nontrivial_breather_weak_coupling`, for every decay exponent
`α > 0`, there exists `κ₀ > 0` such that for all `|κ| ≤ κ₀`, the infinite lattice admits a
nonzero `C^3` classical `(2π / Ω)`-periodic solution `q` in `H^2([0, T]; ℓ^2)` with zero time
average satisfying the uniform exponential spatial decay bound `|q_n(t)| ≤ C exp(-α |n|)` for
some `C > 0`. -/
theorem exists_exponentially_decaying_breather_weak_coupling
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
          deriv (deriv V) (x_0 t) * (G_0 f : ℝ →ᵇ ℝ) t = (f : ℝ →ᵇ ℝ) t)
    (α : ℝ) (hα : 0 < α) :
    ∃ κ₀ > 0, ∀ κ : ℝ, |κ| ≤ κ₀ →
      ∃ q : ℤ → ℝ → ℝ, ∃ C > 0,
        (∃ n : ℤ, ∃ t : ℝ, q n t ≠ 0) ∧
        (∀ n : ℤ, ContDiff ℝ 3 (q n)) ∧
        IsClassicalLatticeSolution V κ q ∧
        IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) q ∧
        (∀ (n : ℤ) (t : ℝ), |q n t| ≤ C * Real.exp (-α * |(n : ℝ)|)) := by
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
  have hB_nn : 0 ≤ B_x0 := le_max_right _ _
  have hx0_le : ∀ t : ℝ, |x_0 t| ≤ B_x0 := fun t => by
    obtain ⟨s, hs_mem, hshift⟩ := hx0_per.exists_mem_Ico hT t 0
    rw [zero_add] at hs_mem; rw [hshift]
    exact (by simpa [Real.norm_eq_abs] using hB₀ s ⟨hs_mem.1, hs_mem.2.le⟩ :
      |x_0 s| ≤ B₀).trans (le_max_left _ _)
  have hx0_bnd : ∃ C, ∀ t₁ t₂, dist (x_0 t₁) (x_0 t₂) ≤ C := ⟨2 * B_x0, fun t₁ t₂ => by
    rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hx0_le t₁, hx0_le t₂])⟩
  let u_0 := seedPath Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti
  have hu0_pos : 0 < ‖u_0‖ :=
    norm_seedPath_pos Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti hx0_ne
  let L_lat := latGreenBound Ω C_0
  have hL_lat_pos : 0 < L_lat := latGreenBound_pos hΩ hC0
  let L : ℝ := max L_lat (freeGreenBound Ω)
  have hL_pos : 0 < L := lt_of_lt_of_le hL_lat_pos (le_max_left _ _)
  have hL_ge_lat : L_lat ≤ L := le_max_left _ _
  have hL_ge_free : freeGreenBound Ω ≤ L := le_max_right _ _
  have hV3_cont := (ContDiff.deriv' (n := 0) (ContDiff.deriv' (n := 1)
    (ContDiff.deriv' (n := 2) hV3))).continuous
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-(B_x0 + ‖u_0‖ / 2)) (B_x0 + ‖u_0‖ / 2)) hV3_cont.continuousOn
  let M_3 : ℝ := max M₀ 0
  have hM3_nn : 0 ≤ M_3 := le_max_right _ _
  have hV3_le_max : ∀ z : ℝ, |z| ≤ B_x0 + ‖u_0‖ / 2 → |deriv (deriv (deriv V)) z| ≤ M_3 :=
    fun z hz => (by simpa [Real.norm_eq_abs] using hM₀ z (abs_le.mp hz) :
      |deriv (deriv (deriv V)) z| ≤ M₀).trans (le_max_left _ _)
  let r : ℝ := min (‖u_0‖ / 2) (1 / (4 * L * (M_3 + 1)))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_le_half : r ≤ ‖u_0‖ / 2 := min_le_left _ _
  have hr_lt_u0 : r < ‖u_0‖ := hr_le_half.trans_lt (by linarith)
  have hV3_le : ∀ z : ℝ, |z| ≤ B_x0 + r → |deriv (deriv (deriv V)) z| ≤ M_3 := fun z hz =>
    hV3_le_max z (hz.trans (add_le_add le_rfl hr_le_half))
  have hL_M3_r : L * (M_3 * r) ≤ 1 / 4 := by
    have h1 : M_3 * r ≤ (M_3 + 1) * (1 / (4 * L * (M_3 + 1))) :=
      mul_le_mul (by linarith) (min_le_right _ _) hr_pos.le (by positivity)
    exact (mul_le_mul_of_nonneg_left h1 hL_pos.le).trans_eq (by field_simp)
  let κ₀ : ℝ :=
    min (1 / (16 * L * (Real.exp α + 1))) (r * Real.exp (-α) / (8 * L * ‖u_0‖))
  refine ⟨κ₀, lt_min (by positivity) (by positivity), fun κ hκ => ?_⟩
  have hκ_exp : |κ| ≤ 1 / (16 * L * (Real.exp α + 1)) := hκ.trans (min_le_left _ _)
  have hκ_seed : |κ| ≤ r * Real.exp (-α) / (8 * L * ‖u_0‖) := hκ.trans (min_le_right _ _)
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp α + 1 := by linarith [Real.exp_pos α]
  have hκ_le1 : |κ| ≤ 1 / (16 * L) :=
    hκ_exp.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hexp_neg_le1 : Real.exp (-α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hκ_le2 : |κ| ≤ r / (8 * L * ‖u_0‖) :=
    hκ_seed.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hr_pos.le hexp_neg_le1)
      (by positivity))
  let Φ := antiIntegrableMap hA hΩ hx0_cont hx0_bnd hx0_even hx0_anti hC0 G_0 hG0_bound κ
  let S : Set (SymmetricHalfPeriodPath Ω) := expWeightedPathSet Ω r α
  have hΦ_lip : ∀ u ∈ S, ∀ v ∈ S, dist (Φ u) (Φ v) ≤ (1 / 2 : ℝ) * dist u v := fun u hu v hv => by
    have hraw := antiIntegrableMap_lip_on hA hV3 hΩ hx0_cont hx0_bnd hx0_even hx0_anti hC0 G_0
      hG0_bound hr_pos.le hB_nn hM3_nn hx0_le hV3_le κ
      (mem_expWeightedPathSet.mp hu).1 (mem_expWeightedPathSet.mp hv).1
    have hLκ : L * (4 * |κ|) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hκ_le1 (by norm_num))
        hL_pos.le).trans_eq (by field_simp; norm_num)
    have hcoef : L_lat * (4 * |κ| + M_3 * r) ≤ 1 / 2 := by
      have hL_lat_le := mul_le_mul_of_nonneg_right hL_ge_lat (by positivity : 0 ≤ 4 * |κ| + M_3 * r)
      rw [show L * (4 * |κ| + M_3 * r) = L * (4 * |κ|) + L * (M_3 * r) by ring] at hL_lat_le
      linarith
    exact hraw.trans (mul_le_mul_of_nonneg_right hcoef dist_nonneg)
  have hΦ_zero : ‖Φ 0‖ ≤ r / 2 := by
    have h0eq : Φ 0 = latGreen hΩ hC0 G_0 hG0_bound (κ • discreteLaplacianPath u_0) := by
      dsimp only [Φ]; rw [antiIntegrableMap_def, add_zero,
        nonlinearRemainderPath_zero hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti, sub_zero]
    have h1 : ‖κ • discreteLaplacianPath u_0‖ ≤ (r / (8 * L * ‖u_0‖)) * (4 * ‖u_0‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hκ_le2 (norm_discreteLaplacianPath_le u_0) (norm_nonneg _) (by positivity)
    rw [h0eq]
    refine (norm_latGreen_le hΩ hC0 G_0 hG0_bound _).trans ?_
    exact (mul_le_mul hL_ge_lat h1 (norm_nonneg _) hL_pos.le).trans_eq (by field_simp; norm_num)
  have h0_mem : (0 : SymmetricHalfPeriodPath Ω) ∈ S := by
    rw [mem_expWeightedPathSet]
    refine ⟨Metric.mem_closedBall_self hr_pos.le, fun n t => ?_⟩
    simp only [Submodule.coe_zero, FunLike.coe_zero, Pi.zero_apply, lp.coeFn_zero, abs_zero]
    positivity
  have hMapsTo : Set.MapsTo Φ S S := fun u hu => by
    rw [mem_expWeightedPathSet]
    have hu_b := (mem_expWeightedPathSet.mp hu).1
    have hu_dec := (mem_expWeightedPathSet.mp hu).2
    have hu_norm : ‖u‖ ≤ r := by rwa [Metric.mem_closedBall, dist_zero_right] at hu_b
    have hdiff := hΦ_lip u hu 0 h0_mem
    rw [dist_eq_norm, dist_zero_right] at hdiff
    have hΦu_norm : ‖Φ u‖ ≤ r := by linarith [norm_le_norm_sub_add (Φ u) (Φ 0)]
    refine ⟨by rwa [Metric.mem_closedBall, dist_zero_right], fun n t => ?_⟩
    by_cases hn : n = 0
    · subst hn
      have h0_val : |((Φ u : ℝ →ᵇ LatticeL2) t) 0| ≤ ‖Φ u‖ := by
        rw [← SymmetricHalfPeriodPath.site_apply]
        exact (((Φ u).site 0).abs_le_norm t).trans ((Φ u).norm_site_le 0)
      simpa using h0_val.trans hΦu_norm
    · let rhs := κ • discreteLaplacianPath (u_0 + u) -
        nonlinearRemainderPath hA Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti u
      have hΦ_eq : Φ u = latGreen hΩ hC0 G_0 hG0_bound rhs := by
        dsimp only [Φ]; rw [antiIntegrableMap_def]
      have hpt_eq : ((Φ u : ℝ →ᵇ LatticeL2) t) n = freeSiteGreenFun Ω (rhs.site n : ℝ →ᵇ ℝ) t := by
        rw [hΦ_eq, latGreen_apply, rawLatGreen_def]; simp only [hn, ↓reduceIte]
      have hgreen := freeSiteGreenFun_abs_le hΩ (rhs.site n) t
      rw [← hpt_eq] at hgreen
      have hrhs_bound : ∀ s : ℝ, |(rhs.site n : ℝ →ᵇ ℝ) s| ≤
          (1 / (4 * L) + M_3 * r) * (r * Real.exp (-α * |(n : ℝ)|)) := fun s => by
        rw [SymmetricHalfPeriodPath.site_apply]
        have heval : ((rhs : ℝ →ᵇ LatticeL2) s) n =
            κ * discreteLaplacian (fun m => ((u_0 : ℝ →ᵇ LatticeL2) s) m) n +
              κ * discreteLaplacian (fun m => ((u : ℝ →ᵇ LatticeL2) s) m) n -
              deriv (remainderPotential V) (((u : ℝ →ᵇ LatticeL2) s) n) := by
          dsimp only [rhs]
          rw [path_sub_smul_apply, discreteLaplacianPath_apply, nonlinearRemainderPath_apply]
          simp only [hn, ↓reduceIte]
          have hadd : (fun m => (((u_0 + u : SymmetricHalfPeriodPath Ω) : ℝ →ᵇ LatticeL2) s) m) =
              fun m => ((u_0 : ℝ →ᵇ LatticeL2) s) m + ((u : ℝ →ᵇ LatticeL2) s) m := rfl
          rw [hadd, discreteLaplacian_add]; ring
        rw [heval]
        have hseed_bd : |κ * discreteLaplacian (fun m => ((u_0 : ℝ →ᵇ LatticeL2) s) m) n| ≤
            (1 / (8 * L)) * r * Real.exp (-α * |(n : ℝ)|) :=
          abs_kappa_laplacian_seed_le x_0 hx0_cont hx0_bnd hx0_even hx0_anti
            hL_pos hr_pos.le hu0_pos hκ_seed hn s
        have hu_lap_bd : |κ * discreteLaplacian (fun m => ((u : ℝ →ᵇ LatticeL2) s) m) n| ≤
            (1 / (8 * L)) * r * Real.exp (-α * |(n : ℝ)|) := by
          rw [abs_mul, discreteLaplacian_apply]
          have htri1 := abs_add_le
            (((u : ℝ →ᵇ LatticeL2) s) (n + 1) - 2 * ((u : ℝ →ᵇ LatticeL2) s) n)
            (((u : ℝ →ᵇ LatticeL2) s) (n - 1))
          have htri2 := abs_sub (((u : ℝ →ᵇ LatticeL2) s) (n + 1))
            (2 * ((u : ℝ →ᵇ LatticeL2) s) n)
          have h2 : |2 * ((u : ℝ →ᵇ LatticeL2) s) n| = 2 * |((u : ℝ →ᵇ LatticeL2) s) n| := by
            rw [abs_mul, abs_of_pos (by norm_num)]
          have hp1 := (hu_dec (n + 1) s).trans
            (mul_le_mul_of_nonneg_left (exp_neg_abs_add_one_le hα n) hr_pos.le)
          have hm1 := (hu_dec (n - 1) s).trans
            (mul_le_mul_of_nonneg_left (exp_neg_abs_sub_one_le hα n) hr_pos.le)
          have h0 := hu_dec n s
          have hlap_le : |((u : ℝ →ᵇ LatticeL2) s) (n + 1) - 2 * ((u : ℝ →ᵇ LatticeL2) s) n +
              ((u : ℝ →ᵇ LatticeL2) s) (n - 1)| ≤
              2 * (Real.exp α + 1) * (r * Real.exp (-α * |(n : ℝ)|)) := by linarith
          have hrhs_eq : (1 / (16 * L * (Real.exp α + 1))) *
              (2 * (Real.exp α + 1) * (r * Real.exp (-α * |(n : ℝ)|))) =
              (1 / (8 * L)) * r * Real.exp (-α * |(n : ℝ)|) := by
            have hne : Real.exp α + 1 ≠ 0 := by positivity
            field_simp [hL_pos.ne', hne]; ring
          exact (mul_le_mul hκ_exp hlap_le (abs_nonneg _) (by positivity)).trans_eq hrhs_eq
        have hrem_bd : |deriv (remainderPotential V) (((u : ℝ →ᵇ LatticeL2) s) n)| ≤
            M_3 * r * (r * Real.exp (-α * |(n : ℝ)|)) := by
          have hu_sn : |((u : ℝ →ᵇ LatticeL2) s) n| ≤ r := by
            rw [← SymmetricHalfPeriodPath.site_apply]
            exact ((u.site n).abs_le_norm s).trans ((u.norm_site_le n).trans hu_norm)
          have hmv := deriv_remainder_abs_le_of_third_deriv hA hV3 hr_pos.le hM3_nn
            (fun z hz => hV3_le z (hz.trans (by linarith))) hu_sn
          exact hmv.trans (mul_le_mul_of_nonneg_left (hu_dec n s) (mul_nonneg hM3_nn hr_pos.le))
        have htri_a := abs_sub (κ * discreteLaplacian (fun m => ((u_0 : ℝ →ᵇ LatticeL2) s) m) n +
            κ * discreteLaplacian (fun m => ((u : ℝ →ᵇ LatticeL2) s) m) n)
          (deriv (remainderPotential V) (((u : ℝ →ᵇ LatticeL2) s) n))
        have htri_b := abs_add_le (κ * discreteLaplacian (fun m => ((u_0 : ℝ →ᵇ LatticeL2) s) m) n)
          (κ * discreteLaplacian (fun m => ((u : ℝ →ᵇ LatticeL2) s) m) n)
        have hsum_eq : (1 / (8 * L)) * r * Real.exp (-α * |(n : ℝ)|) +
            (1 / (8 * L)) * r * Real.exp (-α * |(n : ℝ)|) +
            M_3 * r * (r * Real.exp (-α * |(n : ℝ)|)) =
            (1 / (4 * L) + M_3 * r) * (r * Real.exp (-α * |(n : ℝ)|)) := by ring
        linarith
      have hsite_norm : ‖rhs.site n‖ ≤
          (1 / (4 * L) + M_3 * r) * (r * Real.exp (-α * |(n : ℝ)|)) := by
        change ‖(rhs.site n : ℝ →ᵇ ℝ)‖ ≤ _
        rw [BoundedContinuousFunction.norm_le (by positivity)]
        exact fun s => by rw [Real.norm_eq_abs]; exact hrhs_bound s
      have hfree_L := mul_le_mul hL_ge_free hsite_norm (norm_nonneg _) hL_pos.le
      have hcoef_le : L * (1 / (4 * L) + M_3 * r) ≤ 1 := by
        rw [show L * (1 / (4 * L) + M_3 * r) = 1 / 4 + L * (M_3 * r) by field_simp]; linarith
      have hfinal : L * ((1 / (4 * L) + M_3 * r) * (r * Real.exp (-α * |(n : ℝ)|))) ≤
          r * Real.exp (-α * |(n : ℝ)|) := by
        rw [← mul_assoc]; exact mul_le_of_le_one_left (by positivity) hcoef_le
      exact hgreen.trans (hfree_L.trans hfinal)
  have hContr : ContractingWith (1 / 2 : ℝ≥0) (hMapsTo.restrict Φ S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (Φ u.1) (Φ v.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist u.1 v.1
    exact (hΦ_lip u.1 u.2 v.1 v.2).trans_eq (by norm_num)
  obtain ⟨u_star, hu_mem, hu_fix, _, _⟩ :=
    hContr.exists_fixedPoint' (isClosed_expWeightedPathSet Ω r α).isComplete hMapsTo h0_mem
      (edist_ne_top 0 (Φ 0))
  have hu_b := (mem_expWeightedPathSet.mp hu_mem).1
  have hu_decay := (mem_expWeightedPathSet.mp hu_mem).2
  have hu_norm : ‖u_star‖ ≤ r := by rwa [Metric.mem_closedBall, dist_zero_right] at hu_b
  let w : SymmetricHalfPeriodPath Ω := u_0 + u_star
  let q : ℤ → ℝ → ℝ := fun n t => ((w : ℝ →ᵇ LatticeL2) t) n
  have hne_zero : ∃ n : ℤ, ∃ t : ℝ, q n t ≠ 0 := by
    by_contra hzero; push Not at hzero
    have hw0 : w = 0 := by ext t n; exact hzero n t
    have hnorm_eq : ‖u_0‖ = ‖u_star‖ := by rw [eq_neg_of_add_eq_zero_left hw0, norm_neg]
    linarith
  have hq_sol := isClassicalLatticeSolution_of_fixedPoint hA hΩ hx0_c2 hx0_even hx0_anti hx0_ode
    hC0 G_0 hG0_bound hG0_ode hx0_cont hx0_bnd κ u_star hu_fix
  have hq_decay : ∀ (n : ℤ) (t : ℝ), |q n t| ≤ (‖u_0‖ + r) * Real.exp (-α * |(n : ℝ)|) := by
    intro n t
    change |((u_0 : ℝ →ᵇ LatticeL2) t) n + ((u_star : ℝ →ᵇ LatticeL2) t) n| ≤ _
    by_cases hn : n = 0
    · subst hn
      have hx0_le' : |((u_0 : ℝ →ᵇ LatticeL2) t) 0| ≤ ‖u_0‖ := by
        rw [← SymmetricHalfPeriodPath.site_apply]
        exact ((u_0.site 0).abs_le_norm t).trans (u_0.norm_site_le 0)
      have hu_0 := hu_decay 0 t
      simp only [Int.cast_zero, abs_zero, mul_zero, Real.exp_zero, mul_one] at hu_0 ⊢
      exact (abs_add_le _ _).trans (add_le_add hx0_le' hu_0)
    · have hu0_0 : ((u_0 : ℝ →ᵇ LatticeL2) t) n = 0 := by simp [u_0, hn]
      rw [hu0_0, zero_add]
      exact (hu_decay n t).trans
        (mul_le_mul_of_nonneg_right (by linarith [hu0_pos.le]) (Real.exp_pos _).le)
  exact ⟨q, ‖u_0‖ + r, by linarith, hne_zero, smoothness_bootstrap_remark_i hA hq_sol, hq_sol,
    isZeroMeanPeriodicH2State_of_path hA hΩ_pos w hq_sol, hq_decay⟩

/-- **Non-vacuous exponential spatial decay**:
Instantiates `exists_exponentially_decaying_breather_weak_coupling` on the concrete `C^3`
potential `concretePotential`, frequency `concreteOmega = 32 / 13`, exact periodic seed
`concreteOrbit`, and explicit Hill Green's operator `concreteHillGreen` for every `α > 0`. -/
theorem breather_exponential_decay_nonvacuous (α : ℝ) (hα : 0 < α) :
    ∃ κ₀ > 0, ∀ κ : ℝ, |κ| ≤ κ₀ →
      ∃ q : ℤ → ℝ → ℝ, ∃ C > 0,
        (∃ n : ℤ, ∃ t : ℝ, q n t ≠ 0) ∧
        (∀ n : ℤ, ContDiff ℝ 3 (q n)) ∧
        IsClassicalLatticeSolution concretePotential κ q ∧
        IsZeroMeanPeriodicH2State (2 * Real.pi / concreteOmega) q ∧
        (∀ (n : ℤ) (t : ℝ), |q n t| ≤ C * Real.exp (-α * |(n : ℝ)|)) :=
  exists_exponentially_decaying_breather_weak_coupling
    concretePotential_condA concretePotential_contDiff3 concreteOmega_gt_one
    concreteOrbit_contDiff2 concreteOrbit_even concreteOrbit_antiperiod concreteOrbit_ne
    concreteOrbit_ode (by norm_num : (0 : ℝ) < 100) concreteHillGreen
    concreteHillGreen_bound concreteHillGreen_ode α hα

/-! ### 2. Non-Compactness in Exponentially Weighted `ℓ^2_α` Norms -/

/-- Squared exponentially weighted `X^0_α` norm
`(1 / T) * ∫_0^T ∑'_{n ∈ ℤ} exp(2 α |n|) q_n(t)^2 dt`. -/
@[expose] def weightedX0NormSq (α T : ℝ) (q : ℤ → ℝ → ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, ∑' n : ℤ, Real.exp (2 * α * |(n : ℝ)|) * (q n t) ^ 2

lemma weightedX0NormSq_def (α T : ℝ) (q : ℤ → ℝ → ℝ) :
    weightedX0NormSq α T q =
      (1 / T) * ∫ t in (0 : ℝ)..T, ∑' n : ℤ, Real.exp (2 * α * |(n : ℝ)|) * (q n t) ^ 2 := rfl

/-- Squared exponentially weighted `X^2_α` norm
`(1 / T) * ∫_0^T ∑'_{n ∈ ℤ} exp(2 α |n|) (q_n(t)^2 + q̇_n(t)^2 + q̈_n(t)^2) dt`. -/
@[expose] def weightedX2NormSq (α T : ℝ) (q : ℤ → ℝ → ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, ∑' n : ℤ,
    Real.exp (2 * α * |(n : ℝ)|) *
      ((q n t) ^ 2 + (deriv (q n) t) ^ 2 + (deriv (deriv (q n)) t) ^ 2)

lemma weightedX2NormSq_def (α T : ℝ) (q : ℤ → ℝ → ℝ) :
    weightedX2NormSq α T q =
      (1 / T) * ∫ t in (0 : ℝ)..T, ∑' n : ℤ,
        Real.exp (2 * α * |(n : ℝ)|) *
          ((q n t) ^ 2 + (deriv (q n) t) ^ 2 + (deriv (deriv (q n)) t) ^ 2) := rfl

/-- Exponentially rescaled single-site spatial translate
`q^{(N,α)}_n(t) = exp(-α |N|) δ_{n, N} sin(Ω t)`. -/
@[expose] def weightedShiftMode (α Ω : ℝ) (N n : ℤ) (t : ℝ) : ℝ :=
  Real.exp (-α * |(N : ℝ)|) * shiftMode Ω N n t

lemma weightedShiftMode_def (α Ω : ℝ) (N : ℤ) :
    weightedShiftMode α Ω N = fun n t => Real.exp (-α * |(N : ℝ)|) * shiftMode Ω N n t := rfl

lemma weightedShiftMode_apply (α Ω : ℝ) (N n : ℤ) (t : ℝ) :
    weightedShiftMode α Ω N n t = Real.exp (-α * |(N : ℝ)|) * shiftMode Ω N n t := rfl

@[simp]
lemma weightedShiftMode_self (α Ω : ℝ) (N : ℤ) (t : ℝ) :
    weightedShiftMode α Ω N N t = Real.exp (-α * |(N : ℝ)|) * Real.sin (Ω * t) := by
  simp [weightedShiftMode_apply]

@[simp]
lemma weightedShiftMode_of_ne (α Ω : ℝ) {N n : ℤ} (h : n ≠ N) (t : ℝ) :
    weightedShiftMode α Ω N n t = 0 := by
  simp [weightedShiftMode_apply, shiftMode_of_ne Ω h]

lemma deriv_weightedShiftMode_self (α Ω : ℝ) (N : ℤ) (t : ℝ) :
    deriv (weightedShiftMode α Ω N N) t =
      Real.exp (-α * |(N : ℝ)|) * (Ω * Real.cos (Ω * t)) := by
  have hdiff : DifferentiableAt ℝ (shiftMode Ω N N) t :=
    ((shiftMode_contDiff Ω N N).differentiable (by simp)).differentiableAt
  rw [show weightedShiftMode α Ω N N = fun s => Real.exp (-α * |(N : ℝ)|) * shiftMode Ω N N s
      from funext (weightedShiftMode_apply α Ω N N),
    deriv_const_mul _ hdiff, deriv_shiftMode_self]

lemma second_deriv_weightedShiftMode_self (α Ω : ℝ) (N : ℤ) (t : ℝ) :
    deriv (deriv (weightedShiftMode α Ω N N)) t =
      Real.exp (-α * |(N : ℝ)|) * (-Ω ^ 2 * Real.sin (Ω * t)) := by
  have hd : HasDerivAt (fun s : ℝ => Ω * Real.cos (Ω * s))
      (Ω * (-Real.sin (Ω * t) * (Ω * 1))) t :=
    ((Real.hasDerivAt_cos (Ω * t)).comp t ((hasDerivAt_id t).const_mul Ω)).const_mul Ω
  rw [show deriv (weightedShiftMode α Ω N N) =
      fun s => Real.exp (-α * |(N : ℝ)|) * (Ω * Real.cos (Ω * s)) from
      funext (deriv_weightedShiftMode_self α Ω N),
    deriv_const_mul _ hd.differentiableAt, hd.deriv]
  ring

lemma deriv_weightedShiftMode_of_ne (α Ω : ℝ) {N n : ℤ} (h : n ≠ N) (t : ℝ) :
    deriv (weightedShiftMode α Ω N n) t = 0 := by
  rw [show weightedShiftMode α Ω N n = fun _ : ℝ => (0 : ℝ) from
    funext (weightedShiftMode_of_ne α Ω h)]
  simp

lemma second_deriv_weightedShiftMode_of_ne (α Ω : ℝ) {N n : ℤ} (h : n ≠ N) (t : ℝ) :
    deriv (deriv (weightedShiftMode α Ω N n)) t = 0 := by
  rw [show deriv (weightedShiftMode α Ω N n) = fun _ : ℝ => (0 : ℝ) from
    funext (deriv_weightedShiftMode_of_ne α Ω h)]
  simp

lemma weightedShiftMode_isZeroMeanPeriodicH2State (α : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (N : ℤ) :
    IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) (weightedShiftMode α Ω N) := by
  rw [weightedShiftMode_def]
  exact (shiftMode_isZeroMeanPeriodicH2State hΩ N).const_mul (Real.exp (-α * |(N : ℝ)|))

private lemma exp_two_mul_sq_exp_neg (α : ℝ) (N : ℤ) :
    Real.exp (2 * α * |(N : ℝ)|) * (Real.exp (-α * |(N : ℝ)|)) ^ 2 = 1 := by
  rw [sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  rw [show 2 * α * |(N : ℝ)| + -α * |(N : ℝ)| + -α * |(N : ℝ)| = 0 by ring, Real.exp_zero]

private lemma integral_sin_sq_period {Ω : ℝ} (hΩ : 0 < Ω) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), (Real.sin (Ω * t)) ^ 2 = Real.pi / Ω := by
  have h := shiftMode_diff_x0NormSq hΩ (by norm_num : (0 : ℤ) ≠ 1)
  rw [x0NormSq_def] at h
  have htsum : ∀ t : ℝ,
      (∑' n : ℤ, (shiftMode Ω 0 n t - shiftMode Ω 1 n t) ^ 2) = 2 * (Real.sin (Ω * t)) ^ 2 := by
    intro t
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
    · rw [Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1), shiftMode_self,
        shiftMode_of_ne Ω (by norm_num : (0 : ℤ) ≠ 1),
        shiftMode_of_ne Ω (by norm_num : (1 : ℤ) ≠ 0), shiftMode_self]; ring
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [shiftMode_of_ne Ω hn.1, shiftMode_of_ne Ω hn.2]; ring
  rw [intervalIntegral.integral_congr (fun t _ => htsum t),
    intervalIntegral.integral_const_mul] at h
  calc ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), (Real.sin (Ω * t)) ^ 2
      = (Real.pi / Ω) * (1 / (2 * Real.pi / Ω) *
          (2 * ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), (Real.sin (Ω * t)) ^ 2)) := by
        field_simp [hΩ.ne', Real.pi_pos.ne']
    _ = (Real.pi / Ω) * 1 := by rw [h]
    _ = Real.pi / Ω := mul_one _

private lemma integral_cos_sq_period {Ω : ℝ} (hΩ : 0 < Ω) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / Ω), (Real.cos (Ω * t)) ^ 2 = Real.pi / Ω := by
  have hfn : (fun t : ℝ => (Real.cos (Ω * t)) ^ 2) = fun t : ℝ => 1 - (Real.sin (Ω * t)) ^ 2 := by
    ext t; linarith [Real.sin_sq_add_cos_sq (Ω * t)]
  have hint2 :
      IntervalIntegrable (fun t : ℝ => (Real.sin (Ω * t)) ^ 2) volume 0 (2 * Real.pi / Ω) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  rw [hfn, intervalIntegral.integral_sub intervalIntegrable_const hint2,
    intervalIntegral.integral_const, integral_sin_sq_period hΩ]
  simp only [sub_zero, smul_eq_mul, mul_one]; ring

/-- Uniform weighted `X^2_α` norm bound: for every `α ∈ ℝ` and `Ω > 0`, every rescaled translate
`weightedShiftMode α Ω N` has squared `X^2_α` norm `(1 + Ω ^ 2 + Ω ^ 4) / 2`. -/
theorem weightedShiftMode_weightedX2NormSq (α : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (N : ℤ) :
    weightedX2NormSq α (2 * Real.pi / Ω) (weightedShiftMode α Ω N) =
      (1 + Ω ^ 2 + Ω ^ 4) / 2 := by
  rw [weightedX2NormSq_def]
  have htsum : ∀ t : ℝ,
      (∑' n : ℤ, Real.exp (2 * α * |(n : ℝ)|) *
        ((weightedShiftMode α Ω N n t) ^ 2 + (deriv (weightedShiftMode α Ω N n) t) ^ 2 +
          (deriv (deriv (weightedShiftMode α Ω N n)) t) ^ 2)) =
        (1 + Ω ^ 4) * (Real.sin (Ω * t)) ^ 2 + Ω ^ 2 * (Real.cos (Ω * t)) ^ 2 := by
    intro t
    rw [tsum_eq_single N]
    · rw [weightedShiftMode_self, deriv_weightedShiftMode_self, second_deriv_weightedShiftMode_self,
        show Real.exp (2 * α * |(N : ℝ)|) *
            ((Real.exp (-α * |(N : ℝ)|) * Real.sin (Ω * t)) ^ 2 +
              (Real.exp (-α * |(N : ℝ)|) * (Ω * Real.cos (Ω * t))) ^ 2 +
              (Real.exp (-α * |(N : ℝ)|) * (-Ω ^ 2 * Real.sin (Ω * t))) ^ 2) =
            (Real.exp (2 * α * |(N : ℝ)|) * (Real.exp (-α * |(N : ℝ)|)) ^ 2) *
              ((1 + Ω ^ 4) * (Real.sin (Ω * t)) ^ 2 + Ω ^ 2 * (Real.cos (Ω * t)) ^ 2) by ring,
        exp_two_mul_sq_exp_neg, one_mul]
    · intro n hn
      rw [weightedShiftMode_of_ne α Ω hn, deriv_weightedShiftMode_of_ne α Ω hn,
        second_deriv_weightedShiftMode_of_ne α Ω hn]; ring
  have hint1 : IntervalIntegrable (fun t : ℝ => (1 + Ω ^ 4) * (Real.sin (Ω * t)) ^ 2) volume 0
      (2 * Real.pi / Ω) :=
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).const_mul
      _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t : ℝ => Ω ^ 2 * (Real.cos (Ω * t)) ^ 2) volume 0
      (2 * Real.pi / Ω) :=
    (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).const_mul
      _).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr (fun t _ => htsum t),
    intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_sq_period hΩ, integral_cos_sq_period hΩ]
  field_simp [hΩ.ne', Real.pi_pos.ne']; ring

/-- Uniform weighted `X^0_α` separation: for every `α ∈ ℝ`, `Ω > 0`, and distinct sites
`N ≠ N'`, the squared `X^0_α` distance between `weightedShiftMode α Ω N` and
`weightedShiftMode α Ω N'` equals `1`. -/
theorem weightedShiftMode_diff_weightedX0NormSq (α : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) {N N' : ℤ}
    (hNN' : N ≠ N') :
    weightedX0NormSq α (2 * Real.pi / Ω)
        (fun n t => weightedShiftMode α Ω N n t - weightedShiftMode α Ω N' n t) = 1 := by
  rw [weightedX0NormSq_def]
  have htsum : ∀ t : ℝ,
      (∑' n : ℤ, Real.exp (2 * α * |(n : ℝ)|) *
        (weightedShiftMode α Ω N n t - weightedShiftMode α Ω N' n t) ^ 2) =
        2 * (Real.sin (Ω * t)) ^ 2 := by
    intro t
    rw [tsum_eq_sum (s := ({N, N'} : Finset ℤ))]
    · rw [Finset.sum_pair hNN', weightedShiftMode_self, weightedShiftMode_of_ne α Ω hNN'.symm,
        weightedShiftMode_of_ne α Ω hNN', weightedShiftMode_self, sub_zero, zero_sub, neg_sq,
        show Real.exp (2 * α * |(N : ℝ)|) *
              (Real.exp (-α * |(N : ℝ)|) * Real.sin (Ω * t)) ^ 2 +
            Real.exp (2 * α * |(N' : ℝ)|) *
              (Real.exp (-α * |(N' : ℝ)|) * Real.sin (Ω * t)) ^ 2 =
            (Real.exp (2 * α * |(N : ℝ)|) * (Real.exp (-α * |(N : ℝ)|)) ^ 2) *
              (Real.sin (Ω * t)) ^ 2 +
            (Real.exp (2 * α * |(N' : ℝ)|) * (Real.exp (-α * |(N' : ℝ)|)) ^ 2) *
              (Real.sin (Ω * t)) ^ 2 by ring,
        exp_two_mul_sq_exp_neg, exp_two_mul_sq_exp_neg]; ring
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [weightedShiftMode_of_ne α Ω hn.1, weightedShiftMode_of_ne α Ω hn.2]; ring
  rw [intervalIntegral.integral_congr (fun t _ => htsum t),
    intervalIntegral.integral_const_mul, integral_sin_sq_period hΩ]
  field_simp [hΩ.ne', Real.pi_pos.ne']

/-- **Counterexample to weighted compact embedding**:
For every `α ∈ ℝ` and `Ω > 0`, the exponentially rescaled spatial translates
`weightedShiftMode α Ω N` belong to `IsZeroMeanPeriodicH2State (2π / Ω)`, have uniform squared
`X^2_α` norm `(1 + Ω ^ 2 + Ω ^ 4) / 2`, and remain pairwise separated by squared `X^0_α`
distance `1` for `N ≠ N'`, so no injective subsequence is Cauchy in `X^0_α`. -/
theorem counterexample_weighted_noncompact (α : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    (∀ N : ℤ, IsZeroMeanPeriodicH2State (2 * Real.pi / Ω) (weightedShiftMode α Ω N)) ∧
      (∀ N : ℤ,
        weightedX2NormSq α (2 * Real.pi / Ω) (weightedShiftMode α Ω N) =
          (1 + Ω ^ 2 + Ω ^ 4) / 2) ∧
      (∀ N N' : ℤ, N ≠ N' →
        weightedX0NormSq α (2 * Real.pi / Ω)
          (fun n t => weightedShiftMode α Ω N n t - weightedShiftMode α Ω N' n t) = 1) ∧
      (∀ φ : ℕ → ℤ, Function.Injective φ →
        ¬ ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ j k : ℕ, K ≤ j → K ≤ k →
          weightedX0NormSq α (2 * Real.pi / Ω)
            (fun n t => weightedShiftMode α Ω (φ j) n t - weightedShiftMode α Ω (φ k) n t) <
              ε ^ 2) := by
  refine ⟨weightedShiftMode_isZeroMeanPeriodicH2State α hΩ,
    weightedShiftMode_weightedX2NormSq α hΩ,
    fun _ _ h => weightedShiftMode_diff_weightedX0NormSq α hΩ h, ?_⟩
  intro φ hinj hcauchy
  obtain ⟨K, hK⟩ := hcauchy 1 zero_lt_one
  have hne : φ K ≠ φ (K + 1) := fun h => by have := hinj h; omega
  have hdist := weightedShiftMode_diff_weightedX0NormSq α hΩ hne
  have hlt := hK K (K + 1) le_rfl (Nat.le_succ K)
  linarith

end

end

end Papers.arxiv_2011_09738
