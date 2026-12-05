module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Gao, Lacra Pavel, "Continuous-Time
   Convergence Rates in Potential and Monotone Games", arXiv:2011.10682v3,
   https://arxiv.org/abs/2011.10682, DOI: https://doi.org/10.1137/20m1381873. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10682.ActorCriticDynamics
public import Papers.arxiv_2011_10682.RelativeConcavePotential

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Actor-Critic Counterexample to Unguarded Exponential Convergence Bounds

This module constructs a genuine one-dimensional `C^1` strongly convex mirror regularizer
`erratumACRegularizer` on `Ω = [-2, 2]` and potential `P = -erratumACRegularizer` under standard
Lean axioms, refuting the unguarded exponential rate inequalities claimed for continuous-time
Actor-Critic (AC) dynamics when the dual-to-primal Bregman comparison hypothesis is omitted.

Specifically, for `r = γ = η = ρ = 1`, `ε = 101 / 100 > η * γ / r`, unique interior Nash
equilibrium `x^⋆ = 0 ∈ (-2, 2)`, and `x(0) = C_ε(z(0)) = -3 / 2`, the true AC trajectory
`(z(t), x(t))` overshoots `0` and reaches `x(42 / 10) > 9 / 5`, violating the claimed potential,
primal Bregman, and squared-Euclidean decay bounds simultaneously.

## Main declarations

- `Papers.arxiv_2011_10682.erratumACDeriv`,
  `Papers.arxiv_2011_10682.erratumACRegularizer`: `C^1` piecewise-quadratic `1`-strongly convex
  regularizer on `ℝ` with `500`-Lipschitz derivative.
- `Papers.arxiv_2011_10682.isMirrorRegularizerOn_erratumACRegularizer`,
  `Papers.arxiv_2011_10682.isRelStronglyConcavePotentialOn_neg_erratumACRegularizer`,
  `Papers.arxiv_2011_10682.lipschitzWith_gradient_neg_erratumACRegularizer`: verification of all
  standing regularity, strong convexity, and relative strong concavity assumptions.
- `Papers.arxiv_2011_10682.erratum_thm_ac_relative_sc_counterexample`: simultaneous refutation
  of all three unguarded AC exponential decay bounds on `[-2, 2]`.

## Source correspondence

Anchored to `Continuous_Time_Rates_In_Potential_Monotone_Game.tex`:
Theorem 5.5 and Equations (5.2)–(5.4).

## Formalization notes

- **Formalization Note 3 (Theorem 5.5, lines 542–559 & 812–818)**: Along AC
  dynamics `z' = γ ∇P(x)`, `x' = r (C_ε(z) - x)`, `x(t)` does not equal `C_ε(z(t))` for `t > 0`,
  so `D_{ψ_ε^⋆}(z(t), z^⋆)` cannot be equated to `ε D_h(x^⋆, x(t))`. Theorem
  `erratum_thm_ac_relative_sc_counterexample` refutes all three inequalities under all standing
  assumptions; `Papers.arxiv_2011_10682.ActorCriticRates` proves the repaired rates.
-/

public section

namespace Papers.arxiv_2011_10682

open ContinuousLinearMap Filter Set
open scoped NNReal Topology

section ErratumCCounterexample

/-- Derivative of the `C^1` piecewise-quadratic counterexample regularizer with `M = 500`,
`δ = 1 / 10`: slope `1` on `[0, ∞)`, slope `500` on `[-1 / 10, 0)`, and slope `1` shifted by
`-499 / 10` on `(-∞, -1 / 10)`. -/
noncomputable def erratumACDeriv (x : ℝ) : ℝ :=
  if 0 ≤ x then x else if -(1 / 10 : ℝ) ≤ x then 500 * x else x - 499 / 10

/-- Definitional equality for `Papers.arxiv_2011_10682.erratumACDeriv`. -/
theorem erratumACDeriv_def (x : ℝ) : erratumACDeriv x =
    if 0 ≤ x then x else if -(1 / 10 : ℝ) ≤ x then 500 * x else x - 499 / 10 := by rfl

@[simp, grind =]
theorem erratumACDeriv_apply (x : ℝ) : erratumACDeriv x =
    if 0 ≤ x then x else if -(1 / 10 : ℝ) ≤ x then 500 * x else x - 499 / 10 := by rfl

/-- Clamped representation `erratumACDeriv x = x + 499 * max (-1 / 10) (min 0 x)`. -/
theorem erratumACDeriv_eq_add_clamp (x : ℝ) :
    erratumACDeriv x = x + 499 * max (-(1 / 10 : ℝ)) (min 0 x) := by
  dsimp only [erratumACDeriv]; split_ifs <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

/-- Monotonicity of `erratumACDeriv` on `ℝ`. -/
theorem monotone_erratumACDeriv : Monotone erratumACDeriv := fun x y hxy ↦ by
  rw [erratumACDeriv_eq_add_clamp, erratumACDeriv_eq_add_clamp]; gcongr

/-- `1`-strong monotonicity of `erratumACDeriv` on `ℝ`. -/
theorem one_mul_sq_le_erratumACDeriv_sub (x y : ℝ) :
    (x - y) ^ 2 ≤ (erratumACDeriv x - erratumACDeriv y) * (x - y) := by
  rw [erratumACDeriv_eq_add_clamp, erratumACDeriv_eq_add_clamp]
  have hclamp : 0 ≤ (max (-(1 / 10 : ℝ)) (min 0 x) - max (-(1 / 10 : ℝ)) (min 0 y)) *
      (x - y) := by
    rcases le_total x y with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by gcongr)) (sub_nonpos.mpr h)
    · exact mul_nonneg (sub_nonneg.mpr (by gcongr)) (sub_nonneg.mpr h)
  linarith [show (x + 499 * max (-(1 / 10 : ℝ)) (min 0 x) -
      (y + 499 * max (-(1 / 10 : ℝ)) (min 0 y))) * (x - y) = (x - y) ^ 2 + 499 *
      ((max (-(1 / 10 : ℝ)) (min 0 x) - max (-(1 / 10 : ℝ)) (min 0 y)) * (x - y)) by ring]

/-- Global `500`-Lipschitz continuity of `erratumACDeriv` on `ℝ`. -/
theorem lipschitzWith_erratumACDeriv : LipschitzWith 500 erratumACDeriv := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  dsimp only [erratumACDeriv]; rw [Real.dist_eq, Real.dist_eq]; simp only [NNReal.coe_ofNat]
  rcases le_total x y with hxy | hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit `C^1` piecewise-quadratic primal regularizer with `M = 500`, `δ = 1 / 10` on `ℝ`,
vanishing at `0` with derivative `erratumACDeriv`. -/
noncomputable def erratumACRegularizer (x : ℝ) : ℝ :=
  if 0 ≤ x then (1 / 2 : ℝ) * x ^ 2 else if -(1 / 10 : ℝ) ≤ x then 250 * x ^ 2
  else (1 / 2 : ℝ) * x ^ 2 - (499 / 10 : ℝ) * x - 499 / 200

/-- Definitional equality for `Papers.arxiv_2011_10682.erratumACRegularizer`. -/
theorem erratumACRegularizer_def (x : ℝ) : erratumACRegularizer x =
    if 0 ≤ x then (1 / 2 : ℝ) * x ^ 2 else if -(1 / 10 : ℝ) ≤ x then 250 * x ^ 2
    else (1 / 2 : ℝ) * x ^ 2 - (499 / 10 : ℝ) * x - 499 / 200 := by rfl

@[simp, grind =]
theorem erratumACRegularizer_apply (x : ℝ) : erratumACRegularizer x =
    if 0 ≤ x then (1 / 2 : ℝ) * x ^ 2 else if -(1 / 10 : ℝ) ≤ x then 250 * x ^ 2
    else (1 / 2 : ℝ) * x ^ 2 - (499 / 10 : ℝ) * x - 499 / 200 := by rfl

/-- Exact global derivative `HasDerivAt erratumACRegularizer (erratumACDeriv x) x`. -/
theorem hasDerivAt_erratumACRegularizer (x : ℝ) :
    HasDerivAt erratumACRegularizer (erratumACDeriv x) x := by
  let f₁ : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 2
  let f₂ : ℝ → ℝ := fun u ↦ 250 * u ^ 2
  let f₃ : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 2 - (499 / 10 : ℝ) * u - 499 / 200
  have hf₁ : ∀ u : ℝ, HasDerivAt f₁ u u := fun u ↦ by
    simpa [f₁] using ((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ))
  have hf₂ : ∀ u : ℝ, HasDerivAt f₂ (500 * u) u := fun u ↦ by
    convert (hasDerivAt_pow 2 u).const_mul (250 : ℝ) using 1; ring
  have hf₃ : ∀ u : ℝ, HasDerivAt f₃ (u - 499 / 10) u := fun u ↦
    ((((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).sub
      ((hasDerivAt_id u).const_mul (499 / 10 : ℝ))).sub_const (499 / 200 : ℝ)).congr_deriv
      (by dsimp; ring)
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · rcases lt_trichotomy x (-(1 / 10 : ℝ)) with hx_lt | hx_eq | hx_gt
    · have hev : erratumACRegularizer =ᶠ[𝓝 x] f₃ := Filter.eventuallyEq_of_mem
        (isOpen_Iio.mem_nhds hx_lt) fun u hu ↦ by
          dsimp only [erratumACRegularizer, f₃]
          split_ifs <;> [linarith [mem_Iio.mp hu]; linarith [mem_Iio.mp hu]; rfl]
      simpa only [erratumACDeriv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx_neg),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx_lt)] using
        (hf₃ x).congr_of_eventuallyEq hev
    · subst hx_eq
      have hleft_eq : Set.EqOn erratumACRegularizer f₃ (Iic (-(1 / 10 : ℝ))) := fun u hu ↦ by
        rcases eq_or_lt_of_le hu with rfl | _
        · simp [erratumACRegularizer, f₃]; norm_num
        · dsimp only [erratumACRegularizer, f₃]; split_ifs <;> [linarith; linarith; rfl]
      have hright_eq : Set.EqOn erratumACRegularizer f₂ (Ico (-(1 / 10 : ℝ)) 0) := fun u hu ↦ by
        dsimp only [erratumACRegularizer, f₂]; split_ifs <;> [linarith [hu.2]; rfl; linarith [hu.1]]
      have hL : HasDerivWithinAt erratumACRegularizer (-50) (Iic (-(1 / 10 : ℝ)))
          (-(1 / 10 : ℝ)) := by
        have h := (hf₃ (-(1 / 10 : ℝ))).hasDerivWithinAt.congr hleft_eq
          (by simp [erratumACRegularizer]; norm_num)
        norm_num at h ⊢; exact h
      have hR : HasDerivWithinAt erratumACRegularizer (-50) (Ici (-(1 / 10 : ℝ)))
          (-(1 / 10 : ℝ)) := by
        have h0 := ((hf₂ (-(1 / 10 : ℝ))).hasDerivWithinAt (s := Ico (-(1 / 10 : ℝ)) 0)).congr
          hright_eq (by simp [erratumACRegularizer]; norm_num)
        have h1 := HasDerivWithinAt.mono_of_mem_nhdsWithin h0
          (mem_nhdsWithin (s := Ici (-(1 / 10 : ℝ))).mpr
            ⟨Iio 0, isOpen_Iio, by norm_num, fun u hu ↦ ⟨hu.2, hu.1⟩⟩)
        norm_num at h1 ⊢; exact h1
      have hu := hL.union hR; rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
      convert hu using 1; simp [erratumACDeriv_apply]; norm_num
    · have hev : erratumACRegularizer =ᶠ[𝓝 x] f₂ := Filter.eventuallyEq_of_mem
        (isOpen_Ioo.mem_nhds ⟨hx_gt, hx_neg⟩) fun u hu ↦ by
          dsimp only [erratumACRegularizer, f₂]
          split_ifs <;> [linarith [hu.2]; rfl; linarith [hu.1]]
      simpa only [erratumACDeriv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx_neg),
        ite_eq_left_iff.mpr fun h ↦ absurd hx_gt.le h] using (hf₂ x).congr_of_eventuallyEq hev
  · have hleft_eq : Set.EqOn erratumACRegularizer f₂ (Ioc (-(1 / 10 : ℝ)) 0) := fun u hu ↦ by
      rcases eq_or_lt_of_le hu.2 with rfl | _
      · simp [erratumACRegularizer, f₂]
      · dsimp only [erratumACRegularizer, f₂]; split_ifs <;> [linarith; rfl; linarith [hu.1]]
    have hright_eq : Set.EqOn erratumACRegularizer f₁ (Ici 0) := fun u hu ↦ by
      dsimp only [erratumACRegularizer, f₁]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ici.mp hu) h]
    have hL : HasDerivWithinAt erratumACRegularizer 0 (Iic 0) 0 := by
      have h0 := ((hf₂ 0).hasDerivWithinAt (s := Ioc (-(1 / 10 : ℝ)) 0)).congr hleft_eq
        (by simp [erratumACRegularizer, f₂])
      simpa using HasDerivWithinAt.mono_of_mem_nhdsWithin h0 (mem_nhdsWithin (s := Iic 0).mpr
        ⟨Ioi (-(1 / 10 : ℝ)), isOpen_Ioi, by norm_num, fun u hu ↦ ⟨hu.1, hu.2⟩⟩)
    have hR : HasDerivWithinAt erratumACRegularizer 0 (Ici 0) 0 := by
      simpa using (hf₁ 0).hasDerivWithinAt.congr hright_eq (by simp [erratumACRegularizer, f₁])
    have hu := hL.union hR; rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
    simpa [erratumACDeriv_apply] using hu
  · have hev : erratumACRegularizer =ᶠ[𝓝 x] f₁ := Filter.eventuallyEq_of_mem
      (isOpen_Ioi.mem_nhds hx_pos) fun u hu ↦ by
        dsimp only [erratumACRegularizer, f₁]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hu).le h]
    simpa only [erratumACDeriv_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx_pos.le h] using
      (hf₁ x).congr_of_eventuallyEq hev

/-- Global Fréchet differentiability of `erratumACRegularizer`. -/
theorem differentiable_erratumACRegularizer : Differentiable ℝ erratumACRegularizer :=
  fun x ↦ (hasDerivAt_erratumACRegularizer x).differentiableAt

/-- Exact gradient of `erratumACRegularizer` on `ℝ`. -/
theorem gradient_erratumACRegularizer (x : ℝ) :
    gradient erratumACRegularizer x = erratumACDeriv x :=
  (hasDerivAt_erratumACRegularizer x).hasGradientAt'.gradient

/-- Global `1`-strong convexity of `erratumACRegularizer` on `ℝ`. -/
theorem strongConvexOn_erratumACRegularizer :
    StrongConvexOn (Set.univ : Set ℝ) 1 erratumACRegularizer := by
  rw [strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
    fun x _ ↦ (hasDerivAt_erratumACRegularizer x).hasFDerivAt.hasFDerivWithinAt]
  intro x _ y _
  change 1 * ‖x - y‖ ^ 2 ≤ ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (erratumACDeriv x)) -
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (erratumACDeriv y))) (x - y)
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul, Real.norm_eq_abs, sq_abs, one_mul]
  exact (one_mul_sq_le_erratumACDeriv_sub x y).trans_eq (by ring)

/-- `erratumACRegularizer` is a `1`-strongly convex mirror regularizer on `Set.Icc (-2) 2`. -/
theorem isMirrorRegularizerOn_erratumACRegularizer :
    IsMirrorRegularizerOn (Set.Icc (-2 : ℝ) 2) 1 erratumACRegularizer :=
  IsMirrorRegularizerOn.of_continuousOn ⟨0, by norm_num⟩ isCompact_Icc (convex_Icc (-2) 2) one_pos
    differentiable_erratumACRegularizer.continuous.continuousOn
    ⟨convex_Icc (-2) 2, fun x _ y _ _ _ ha hb hab ↦
      strongConvexOn_erratumACRegularizer.2 (mem_univ x) (mem_univ y) ha hb hab⟩

/-- `P := -erratumACRegularizer` is `1`-relatively strongly concave wrt `erratumACRegularizer`. -/
theorem isRelStronglyConcavePotentialOn_neg_erratumACRegularizer :
    IsRelStronglyConcavePotentialOn (Set.univ : Set ℝ) 1
      erratumACRegularizer (-erratumACRegularizer) := by
  rw [isRelStronglyConcavePotentialOn_iff_concaveOn_add convex_univ
    (fun x _ ↦ (differentiable_erratumACRegularizer x).neg)
    (fun x _ ↦ differentiable_erratumACRegularizer x)]
  refine ⟨one_pos, ?_⟩
  rw [show (fun x : ℝ ↦ (-erratumACRegularizer) x + 1 * erratumACRegularizer x) = fun _ ↦ 0 from
    funext fun _ ↦ by simp]
  exact concaveOn_const 0 convex_univ

/-- Global `500`-Lipschitz continuity of `gradient (-erratumACRegularizer)` on `ℝ`. -/
theorem lipschitzWith_gradient_neg_erratumACRegularizer :
    LipschitzWith 500 (gradient (-erratumACRegularizer)) := by
  rw [show gradient (-erratumACRegularizer) = fun x ↦ -erratumACDeriv x from
    funext fun x ↦ (hasDerivAt_erratumACRegularizer x).neg.hasGradientAt'.gradient]
  exact lipschitzWith_erratumACDeriv.neg

private lemma mirrorMap_erratumAC_nonpos {z : ℝ} (hz : z ≤ 0) :
    mirrorMap (Set.Icc (-2 : ℝ) 2) (101 / 100) erratumACRegularizer z ≤ 0 := by
  by_contra hgt; push Not at hgt
  set x := mirrorMap (Set.Icc (-2 : ℝ) 2) (101 / 100) erratumACRegularizer z
  have hkkt := (mirrorMap_eq_iff_kkt isMirrorRegularizerOn_erratumACRegularizer
    (by norm_num : (0 : ℝ) < 101 / 100)
    (mirrorMap_mem isMirrorRegularizerOn_erratumACRegularizer (by norm_num) z)
    (differentiable_erratumACRegularizer x)).mp rfl 0 (by norm_num)
  have hdx : erratumACDeriv x = x := by
    rw [erratumACDeriv_apply, ite_eq_left_iff.mpr fun h ↦ absurd hgt.le h]
  rw [gradient_erratumACRegularizer x, hdx, Real.inner_apply, smul_eq_mul, zero_sub] at hkkt
  have hkkt' : (z - (101 / 100 : ℝ) * x) * (-x) ≤ 0 := hkkt
  have : 0 ≤ (101 / 100 : ℝ) * x := mul_nonneg (by norm_num) hgt.le; nlinarith

private lemma mirrorMap_erratumAC_eq_two {z : ℝ} (hz : 202 / 100 ≤ z) :
    mirrorMap (Set.Icc (-2 : ℝ) 2) (101 / 100) erratumACRegularizer z = 2 := by
  rw [mirrorMap_eq_iff_kkt isMirrorRegularizerOn_erratumACRegularizer
    (by norm_num : (0 : ℝ) < 101 / 100) (by norm_num : (2 : ℝ) ∈ Set.Icc (-2 : ℝ) 2)
    (differentiable_erratumACRegularizer 2)]
  intro y hy
  rw [gradient_erratumACRegularizer 2, show erratumACDeriv 2 = 2 by simp [erratumACDeriv_apply],
    Real.inner_apply, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hy.2)

private lemma sub_le_of_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s) (hle : ∀ s ∈ Ioo a b, f' s ≤ 0) : f b ≤ f a :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hf s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs ↦ hle s (by rwa [interior_Icc] at hs)) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    hab

private lemma le_of_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s) (hle : ∀ s ∈ Ioo a b, 0 ≤ f' s) : f a ≤ f b := by
  have h : (-f) b ≤ (-f) a := sub_le_of_deriv_nonpos (f := -f) (f' := -f') hab
    (fun s hs ↦ (hf s hs).neg) (fun s hs ↦ by change -f' s ≤ 0; linarith [hle s hs])
  change -f b ≤ -f a at h; linarith

private lemma ac_bar_upper {x x' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hx : ∀ s ∈ Icc a b, HasDerivAt x (x' s) s) (hle : ∀ s ∈ Icc a b, x' s ≤ M - x s) :
    x b ≤ M + Real.exp (-(b - a)) * (x a - M) := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp s * (x s - M)
  have hle_φ := sub_le_of_deriv_nonpos hab (fun s hs ↦ show HasDerivAt φ
      (Real.exp s * (x s - M + x' s)) s from
    ((Real.hasDerivAt_exp s).mul ((hx s hs).sub_const M)).congr_deriv (by ring))
    fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos s).le
      (by linarith [hle s (Ioo_subset_Icc_self hs)])
  have := mul_le_mul_of_nonneg_left hle_φ (Real.exp_pos (-b)).le
  have : Real.exp (-b) * φ b = x b - M := by
    dsimp only [φ]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have : Real.exp (-b) * φ a = Real.exp (-(b - a)) * (x a - M) := by
    dsimp only [φ]; rw [← mul_assoc, ← Real.exp_add, show -b + a = -(b - a) by ring]
  linarith

private lemma ac_bar_lower {x x' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hx : ∀ s ∈ Icc a b, HasDerivAt x (x' s) s) (hle : ∀ s ∈ Icc a b, M - x s ≤ x' s) :
    M + Real.exp (-(b - a)) * (x a - M) ≤ x b := by
  have := ac_bar_upper (x := fun s ↦ -x s) (x' := fun s ↦ -x' s) (M := -M) hab
    (fun s hs ↦ (hx s hs).neg) (fun s hs ↦ by linarith [hle s hs])
  linarith

private lemma erratumAC_exp_bounds :
    (36 / 100 : ℝ) < Real.exp (-1) ∧ Real.exp (-(99 / 100)) < 38 / 100 ∧
      (31 / 100 : ℝ) < Real.exp (-(115 / 100)) ∧ Real.exp (-(7 / 10)) < 1 / 2 ∧
      Real.exp (-(305 / 100)) < 1 / 20 ∧ Real.exp (-(235 / 100)) < 1 / 10 ∧
      Real.exp (-(420 / 101)) < 1 / 54 := by
  have h1gt : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hm1_gt : (3678 / 10000 : ℝ) < Real.exp (-1) := lt_trans (by norm_num) Real.exp_neg_one_gt_d9
  have hm1_lt : Real.exp (-1) < 3679 / 10000 := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
  have hsq : (738 / 100 : ℝ) < Real.exp 1 * Real.exp 1 := by
    have := mul_lt_mul' h1gt.le h1gt (by norm_num) (Real.exp_pos 1); linarith
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hi := inv_anti₀ (by norm_num) (show (99 / 100 : ℝ) ≤ Real.exp (-(1 / 100)) by
      linarith [Real.add_one_le_exp (-(1 / 100 : ℝ))])
    rw [← Real.exp_neg, neg_neg] at hi
    rw [show -(99 / 100 : ℝ) = -1 + 1 / 100 by norm_num, Real.exp_add]
    have := mul_lt_mul_of_pos_right hm1_lt (Real.exp_pos (1 / 100))
    have := mul_le_mul_of_nonneg_left (hi.trans_eq (by norm_num : ((99 / 100 : ℝ)⁻¹ = 100 / 99)))
      (by norm_num : (0 : ℝ) ≤ 3679 / 10000); linarith
  · have : (85 / 100 : ℝ) ≤ Real.exp (-(15 / 100)) := by
      linarith [Real.add_one_le_exp (-(15 / 100 : ℝ))]
    rw [show -(115 / 100 : ℝ) = -1 + -(15 / 100) by norm_num, Real.exp_add]
    have := mul_lt_mul_of_pos_right hm1_gt (Real.exp_pos (-(15 / 100)))
    have := mul_le_mul_of_nonneg_left ‹(85 / 100 : ℝ) ≤ Real.exp (-(15 / 100))›
      (by norm_num : (0 : ℝ) ≤ 3678 / 10000); linarith
  · have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  · have h3 : (20 : ℝ) < Real.exp 3 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      have := mul_lt_mul' hsq.le h1gt (by norm_num)
        (mul_pos (Real.exp_pos 1) (Real.exp_pos 1)); linarith
    have hgt : (20 : ℝ) < Real.exp (305 / 100) := h3.trans_le (Real.exp_le_exp.mpr (by norm_num))
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num at hgt ⊢; linarith
  · have h35 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 35 / 100) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h35
    have h141 : (141 / 100 : ℝ) < Real.exp (35 / 100) := by linarith
    have h235 : (10 : ℝ) < Real.exp (235 / 100) := by
      rw [show (235 / 100 : ℝ) = 1 + 1 + 35 / 100 by norm_num, Real.exp_add, Real.exp_add]
      have := mul_lt_mul' hsq.le h141 (by norm_num)
        (mul_pos (Real.exp_pos 1) (Real.exp_pos 1)); linarith
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num at h235 ⊢; linarith
  · have h4 : (54 : ℝ) < Real.exp 4 := by
      rw [show (4 : ℝ) = 1 + 1 + (1 + 1) by norm_num, Real.exp_add, Real.exp_add]
      have := mul_lt_mul' hsq.le hsq (by norm_num)
        (mul_pos (Real.exp_pos 1) (Real.exp_pos 1)); linarith
    have hgt : (54 : ℝ) < Real.exp (420 / 101) := h4.trans (Real.exp_lt_exp.mpr (by norm_num))
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num at hgt ⊢; linarith

private lemma erratumAC_trajectory_lower_bound {z x : ℝ → ℝ}
    (hz_init : z 0 = -(25957 / 500)) (hx_init : x 0 = -(3 / 2))
    (hz_deriv : ∀ s : ℝ, HasDerivAt z (-erratumACDeriv (x s)) s)
    (hx_deriv : ∀ s : ℝ, HasDerivAt x
      (mirrorMap (Set.Icc (-2 : ℝ) 2) (101 / 100) erratumACRegularizer (z s) - x s) s)
    (hx_mem : ∀ s ≥ 0, x s ∈ Set.Icc (-2 : ℝ) 2) : (9 / 5 : ℝ) < x (42 / 10) := by
  obtain ⟨hm1_gt, hm99_lt, hm115_gt, hm07_lt, hm305_lt, hm235_lt, _⟩ := erratumAC_exp_bounds
  have hz'_le : ∀ s ≥ 0, -erratumACDeriv (x s) ≤ 519 / 10 := fun s hs ↦ by
    have := monotone_erratumACDeriv (hx_mem s hs).1
    have : erratumACDeriv (-2) = -(519 / 10) := by simp [erratumACDeriv_apply]; norm_num
    linarith
  have hstage2_z_neg : ∀ s ∈ Icc (0 : ℝ) (99 / 100), z s < 0 := fun s hs ↦ by
    have hle := sub_le_of_deriv_nonpos (f := fun u ↦ z u - (519 / 10) * u) hs.1
      (fun u _ ↦ ((hz_deriv u).sub ((hasDerivAt_id u).const_mul (519 / 10 : ℝ))).congr_deriv
        (by ring)) fun u hu ↦ sub_nonpos.mpr (hz'_le u hu.1.le)
    have : (519 / 10 : ℝ) * s ≤ (519 / 10) * (99 / 100) := by linarith [hs.2]
    rw [hz_init] at hle; linarith
  have hstage2_x : ∀ s ∈ Icc (0 : ℝ) (99 / 100), x s ≤ -(3 / 2) * Real.exp (-s) := fun s hs ↦ by
    have hle := ac_bar_upper (M := 0) hs.1 (fun u _ ↦ hx_deriv u) fun u hu ↦ by
      linarith [mirrorMap_erratumAC_nonpos (hstage2_z_neg u ⟨hu.1, hu.2.trans hs.2⟩).le]
    rw [hx_init, sub_zero, zero_add, sub_zero] at hle; linarith
  have hstage2_x_lt : ∀ s ∈ Icc (0 : ℝ) (99 / 100), x s < -(1 / 10) := fun s hs ↦ by
    have := Real.exp_le_exp.mpr (by linarith [hs.2] : (-1 : ℝ) ≤ -s)
    linarith [hstage2_x s hs]
  have hstage2_z99 :
      -(25957 / 500 : ℝ) + (499 / 10) * (99 / 100) + (3 / 2) * (1 - Real.exp (-(99 / 100))) ≤
        z (99 / 100) := by
    have hle := le_of_deriv_nonneg (f := fun u ↦ z u - (499 / 10) * u + (3 / 2) * Real.exp (-u))
      (f' := fun u ↦ -erratumACDeriv (x u) - 499 / 10 - (3 / 2) * Real.exp (-u))
      (by norm_num : (0 : ℝ) ≤ 99 / 100)
      (fun u _ ↦ (((hz_deriv u).sub ((hasDerivAt_id u).const_mul (499 / 10 : ℝ))).add
        ((hasDerivAt_id u).neg.exp.const_mul (3 / 2 : ℝ))).congr_deriv (by dsimp; ring))
      fun u hu ↦ by
        have hxu := hstage2_x u (Ioo_subset_Icc_self hu)
        have hlt := hstage2_x_lt u (Ioo_subset_Icc_self hu)
        have hd : erratumACDeriv (x u) = x u - 499 / 10 := by
          rw [erratumACDeriv_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by linarith)),
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]
        linarith
    rw [hz_init, neg_zero, Real.exp_zero, mul_zero, sub_zero, mul_one] at hle; linarith
  have hx'_le_two : ∀ s ≥ 0,
      mirrorMap (Set.Icc (-2 : ℝ) 2) (101 / 100) erratumACRegularizer (z s) - x s ≤ 2 - x s :=
    fun s _ ↦ sub_le_sub_right (mirrorMap_mem isMirrorRegularizerOn_erratumACRegularizer
      (by norm_num : (0 : ℝ) < 101 / 100) (z s)).2 _
  have hstage3_x : ∀ s ∈ Icc (99 / 100 : ℝ) (115 / 100), x s ≤ -(1 / 10) := fun s hs ↦ by
    have hle := ac_bar_upper (M := 2) hs.1 (fun u _ ↦ hx_deriv u)
      fun u hu ↦ hx'_le_two u (by linarith [hs.1, hu.1])
    have hx99 := hstage2_x (99 / 100) (by norm_num)
    have : (84 / 100 : ℝ) ≤ Real.exp (-(s - 99 / 100)) := by
      linarith [Real.add_one_le_exp (-(s - 99 / 100)), hs.2]
    have : (31 / 100 : ℝ) < Real.exp (-s) :=
      hm115_gt.trans_le (Real.exp_le_exp.mpr (by linarith [hs.2]))
    have := mul_le_mul_of_nonneg_left (show x (99 / 100) - 2 ≤ -(3 / 2) *
        Real.exp (-(99 / 100)) - 2 by linarith) (Real.exp_pos (-(s - 99 / 100))).le
    have : Real.exp (-(s - 99 / 100)) * Real.exp (-(99 / 100)) = Real.exp (-s) := by
      rw [← Real.exp_add]; ring_nf
    linarith
  have hstage3_z115 : 64 / 10 ≤ z (115 / 100) := by
    have hle := le_of_deriv_nonneg (f := fun u ↦ z u - 50 * u)
      (f' := fun u ↦ -erratumACDeriv (x u) - 50) (by norm_num : (99 / 100 : ℝ) ≤ 115 / 100)
      (fun u _ ↦ ((hz_deriv u).sub ((hasDerivAt_id u).const_mul (50 : ℝ))).congr_deriv
        (by ring)) fun u hu ↦ by
        have hm := monotone_erratumACDeriv (hstage3_x u (Ioo_subset_Icc_self hu))
        have hd : erratumACDeriv (-(1 / 10)) = -50 := by simp [erratumACDeriv_apply]; norm_num
        rw [hd] at hm; linarith
    linarith
  have hcross_pos : ∃ s ∈ Icc (115 / 100 : ℝ) (185 / 100), 0 ≤ x s := by
    by_contra hnone; push Not at hnone
    have hz_ge : ∀ s ∈ Icc (115 / 100 : ℝ) (185 / 100), 64 / 10 ≤ z s := fun s hs ↦ by
      have := le_of_deriv_nonneg hs.1 (fun u _ ↦ hz_deriv u) fun u hu ↦ by
        have hd0 : erratumACDeriv 0 = 0 := by simp [erratumACDeriv_apply]
        linarith [monotone_erratumACDeriv (hnone u ⟨hu.1.le, hu.2.le.trans hs.2⟩).le]
      linarith
    have := ac_bar_lower (M := 2) (by norm_num : (115 / 100 : ℝ) ≤ 185 / 100)
      (fun u _ ↦ hx_deriv u) fun u hu ↦ by
        linarith [mirrorMap_erratumAC_eq_two ((by norm_num : (202 / 100 : ℝ) ≤ 64 / 10).trans
          (hz_ge u hu))]
    have := (hx_mem (115 / 100) (by norm_num)).1
    have hexp_neg07 : Real.exp (-(185 / 100 - 115 / 100)) < 1 / 2 := by
      rwa [show -(185 / 100 - 115 / 100 : ℝ) = -(7 / 10) by norm_num]
    have := mul_le_mul_of_nonneg_left (by linarith : (-4 : ℝ) ≤ x (115 / 100) - 2)
      (Real.exp_pos (-(185 / 100 - 115 / 100 : ℝ))).le
    have := mul_lt_mul_of_neg_right hexp_neg07 (by norm_num : (-4 : ℝ) < 0)
    linarith [hnone (185 / 100) (by norm_num)]
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun u ↦ (hx_deriv u).continuousAt
  obtain ⟨T_cross, hT_mem, hT_least⟩ :=
    (isCompact_Icc.inter_right (isClosed_Ici.preimage hx_cont)).exists_isLeast hcross_pos
  have hT_Icc := hT_mem.1
  have hT_x0 : x T_cross = 0 := by
    refine le_antisymm ?_ hT_mem.2
    by_contra hpos; push Not at hpos
    have hT_gt : 115 / 100 < T_cross := lt_of_le_of_ne hT_Icc.1 fun heq ↦ by
      linarith [hstage3_x (115 / 100) (by norm_num), heq ▸ hpos]
    have hev : ∀ᶠ s in 𝓝[<] T_cross, 115 / 100 < s ∧ 0 < x s := nhdsWithin_le_nhds
      ((eventually_gt_nhds hT_gt).and
        ((hx_deriv T_cross).continuousAt.eventually (eventually_gt_nhds hpos)))
    obtain ⟨s, ⟨hs_115, hs_pos⟩, hs_lt⟩ := (hev.and self_mem_nhdsWithin).exists
    exact absurd (hT_least ⟨⟨hs_115.le, (le_of_lt hs_lt).trans hT_Icc.2⟩, hs_pos.le⟩)
      (not_le.mpr hs_lt)
  have hT_z : 64 / 10 ≤ z T_cross := by
    have := le_of_deriv_nonneg hT_Icc.1 (fun u _ ↦ hz_deriv u) fun u hu ↦ by
      have hxu : x u ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact absurd (hT_least ⟨⟨hu.1.le, hu.2.le.trans hT_Icc.2⟩, hgt.le⟩) (not_le.mpr hu.2)
      have hd0 : erratumACDeriv 0 = 0 := by simp [erratumACDeriv_apply]
      linarith [monotone_erratumACDeriv hxu]
    linarith
  have hstage4_z : ∀ s ∈ Icc T_cross (42 / 10 : ℝ), 202 / 100 ≤ z s := fun s hs ↦ by
    have hle := le_of_deriv_nonneg (f := fun u ↦ z u + 2 * u + 2 * Real.exp (T_cross - u))
      (f' := fun u ↦ -erratumACDeriv (x u) + 2 - 2 * Real.exp (T_cross - u)) hs.1
      (fun u _ ↦ (((hz_deriv u).add ((hasDerivAt_id u).const_mul (2 : ℝ))).add
        (((hasDerivAt_const u T_cross).sub (hasDerivAt_id u)).exp.const_mul (2 : ℝ))).congr_deriv
          (by dsimp; ring)) fun u hu ↦ by
        have hxu : x u ≤ 2 * (1 - Real.exp (-(u - T_cross))) := by
          have hle := ac_bar_upper (M := 2) hu.1.le (fun v _ ↦ hx_deriv v)
            fun v hv ↦ hx'_le_two v (by linarith [hT_Icc.1, hv.1])
          rw [hT_x0] at hle; linarith
        have hnn : 0 ≤ 2 * (1 - Real.exp (-(u - T_cross))) := by
          linarith [Real.exp_le_one_iff.mpr (by linarith [hu.1] : -(u - T_cross) ≤ 0)]
        have := monotone_erratumACDeriv hxu
        have hd : erratumACDeriv (2 * (1 - Real.exp (-(u - T_cross)))) =
            2 * (1 - Real.exp (-(u - T_cross))) := by
          rw [erratumACDeriv_apply, ite_eq_left_iff.mpr fun h ↦ absurd hnn h]
        rw [show T_cross - u = -(u - T_cross) by ring]; linarith
    have := le_of_deriv_nonneg (f := fun r : ℝ ↦ 2 * r + 2 * Real.exp (-r))
      (f' := fun r : ℝ ↦ 2 - 2 * Real.exp (-r)) (a := s - T_cross) (b := 305 / 100)
      (by linarith [hs.2, hT_Icc.1]) (fun r _ ↦ (((hasDerivAt_id r).const_mul (2 : ℝ)).add
        ((hasDerivAt_id r).neg.exp.const_mul (2 : ℝ))).congr_deriv (by dsimp; ring))
      fun r hr ↦ by linarith [Real.exp_le_one_iff.mpr (by linarith [hs.1, hr.1] : -r ≤ 0)]
    rw [sub_self, Real.exp_zero, mul_one] at hle
    rw [show T_cross - s = -(s - T_cross) by ring] at hle; linarith [hT_z]
  have := ac_bar_lower (M := 2) (by linarith [hT_Icc.2] : T_cross ≤ 42 / 10)
    (fun u _ ↦ hx_deriv u) fun u hu ↦ by linarith [mirrorMap_erratumAC_eq_two (hstage4_z u hu)]
  rw [hT_x0] at this
  have := Real.exp_le_exp.mpr (by linarith [hT_Icc.2] : -(42 / 10 - T_cross) ≤ -(235 / 100))
  linarith

/-- Simultaneous counterexample refuting the unguarded potential, primal Bregman, and squared-norm
exponential decay bounds along continuous-time Actor-Critic dynamics when the dual-to-primal
Bregman comparison hypothesis is omitted. -/
theorem erratum_thm_ac_relative_sc_counterexample :
    let Ω : Set ℝ := Set.Icc (-2 : ℝ) 2
    let h : ℝ → ℝ := erratumACRegularizer
    let P : ℝ → ℝ := -erratumACRegularizer
    let ε : ℝ := 101 / 100
    let x₀ : ℝ := -(3 / 2)
    let z₀ : ℝ := ε * erratumACDeriv x₀
    let sol := acSolution isMirrorRegularizerOn_erratumACRegularizer
      (by norm_num : (0 : ℝ) < ε) 1 1 lipschitzWith_gradient_neg_erratumACRegularizer z₀ x₀
    let z : ℝ → ℝ := fun t ↦ (sol t).1
    let x : ℝ → ℝ := fun t ↦ (sol t).2
    let t : ℝ := 42 / 10
    IsMirrorRegularizerOn Ω 1 h ∧ IsRelStronglyConcavePotentialOn Set.univ 1 h P ∧
      Differentiable ℝ P ∧ LipschitzWith 500 (gradient P) ∧
      ((0 : ℝ) ∈ interior Ω ∧ (0 : ℝ) = mirrorMap Ω ε h 0 ∧
        ∀ y ∈ Ω, (∀ w ∈ Ω, inner ℝ (gradient P y) (w - y) ≤ 0) ↔ y = 0) ∧
      ((1 : ℝ) * 1 / 1 < ε ∧ x 0 = mirrorMap Ω ε h (z 0)) ∧
      IsACSolution Ω ε 1 1 h (gradient P) z x ∧ (∀ s ≥ 0, x s ∈ Ω) ∧
      (Real.exp (-(1 * 1 * ε⁻¹ * t)) *
          (P 0 - P (x 0) + 1 * ε * (1 : ℝ)⁻¹ * bregmanDivergence h 0 (x 0)) < P 0 - P (x t) ∧
        (1 : ℝ)⁻¹ * Real.exp (-(1 * 1 * ε⁻¹ * t)) *
          (P 0 - P (x 0) + 1 * ε * (1 : ℝ)⁻¹ * bregmanDivergence h 0 (x 0)) <
            bregmanDivergence h (x t) 0 ∧
        2 * ((1 : ℝ) * 1)⁻¹ * Real.exp (-(1 * 1 * ε⁻¹ * t)) *
          (P 0 - P (x 0) + 1 * ε * (1 : ℝ)⁻¹ * bregmanDivergence h 0 (x 0)) <
            ‖(0 : ℝ) - x t‖ ^ 2) := by
  intro Ω h P ε x₀ z₀ sol z x t
  have hε : (0 : ℝ) < ε := by norm_num [ε]
  have hgradP : ∀ u : ℝ, gradient P u = -erratumACDeriv u := fun u ↦
    (hasDerivAt_erratumACRegularizer u).neg.hasGradientAt'.gradient
  have hx0_mem : x₀ ∈ Ω := by norm_num [Ω, x₀]
  have hx0_mir : x₀ = mirrorMap Ω ε h z₀ := by
    have hm := mirrorMap_smul_gradient isMirrorRegularizerOn_erratumACRegularizer hε
      hx0_mem (differentiable_erratumACRegularizer x₀)
    rw [gradient_erratumACRegularizer x₀, smul_eq_mul] at hm; exact hm.symm
  have hd0 : erratumACDeriv 0 = 0 := by simp [erratumACDeriv_apply]
  have h0_mir : (0 : ℝ) = mirrorMap Ω ε h 0 := by
    have hm := mirrorMap_smul_gradient isMirrorRegularizerOn_erratumACRegularizer hε
      (by norm_num [Ω] : (0 : ℝ) ∈ Ω) (differentiable_erratumACRegularizer 0)
    rw [gradient_erratumACRegularizer 0, hd0, smul_zero] at hm; exact hm.symm
  have huniq_VI : ∀ y ∈ Ω, (∀ w ∈ Ω, inner ℝ (gradient P y) (w - y) ≤ 0) ↔ y = 0 := fun y _ ↦
    ⟨fun hvi ↦ by
      have h0 := hvi 0 (by norm_num [Ω]); rw [hgradP y, Real.inner_apply, zero_sub] at h0
      have hsc := one_mul_sq_le_erratumACDeriv_sub y 0; rw [hd0, sub_zero, sub_zero] at hsc
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)),
    by rintro rfl w _; rw [hgradP 0, hd0, neg_zero, inner_zero_left]⟩
  have hac := isACSolution_acSolution isMirrorRegularizerOn_erratumACRegularizer hε 1 1
    lipschitzWith_gradient_neg_erratumACRegularizer z₀ x₀
  have hz_init : z 0 = z₀ := by simp [z, sol]
  have hx_init : x 0 = x₀ := by simp [x, sol]
  have hz0_val : z₀ = -(25957 / 500) := by dsimp only [z₀, ε, x₀, erratumACDeriv]; norm_num
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (-erratumACDeriv (x s)) s := fun s ↦ by
    have hz := hac.hasDerivAt_z s; rwa [one_smul, hgradP (x s)] at hz
  have hx_deriv : ∀ s : ℝ, HasDerivAt x (mirrorMap Ω ε h (z s) - x s) s := fun s ↦ by
    have hx := hac.hasDerivAt_x s; rwa [one_smul] at hx
  have hx_mem : ∀ s ≥ 0, x s ∈ Ω := fun s hs ↦
    hac.mem_of_mem_zero isMirrorRegularizerOn_erratumACRegularizer hε zero_le_one
      (show (sol 0).2 ∈ Ω by simpa [sol] using hx0_mem) hs
  have hxt_gt : (9 / 5 : ℝ) < x t :=
    erratumAC_trajectory_lower_bound (hz_init.trans hz0_val) hx_init hz_deriv hx_deriv hx_mem
  have hxt_nn : 0 ≤ x t := hxt_gt.le.trans' (by norm_num)
  have h0 : h 0 = 0 := by simp [h, erratumACRegularizer_apply]
  have hxt_h : h (x t) = (1 / 2 : ℝ) * (x t) ^ 2 := by
    dsimp only [h]; rw [erratumACRegularizer_apply, ite_eq_left_iff.mpr fun hm ↦ absurd hxt_nn hm]
  have hP0 : P 0 = 0 := by simp [P, erratumACRegularizer_apply]
  have hPxt : P (x t) = -(1 / 2 : ℝ) * (x t) ^ 2 := by change -h (x t) = _; rw [hxt_h]; ring
  have hbreg_xt : bregmanDivergence h (x t) 0 = (1 / 2 : ℝ) * (x t) ^ 2 := by
    rw [bregmanDivergence_eq_inner_gradient (differentiable_erratumACRegularizer 0) (x t),
      gradient_erratumACRegularizer 0]
    change h (x t) - h 0 - inner ℝ (erratumACDeriv 0) (x t - 0) = _
    rw [hd0, h0, hxt_h, inner_zero_left, sub_zero, sub_zero]
  have hP_x0 : P x₀ = -(1837 / 25 : ℝ) := by simp [P, x₀, erratumACRegularizer_apply]; norm_num
  have hbreg_0_x0 : bregmanDivergence h 0 x₀ = 181 / 50 := by
    rw [bregmanDivergence_eq_inner_gradient (differentiable_erratumACRegularizer x₀) 0,
      gradient_erratumACRegularizer x₀]
    have hx0_h : h x₀ = 1837 / 25 := by simp [h, x₀, erratumACRegularizer_apply]; norm_num
    have hx0_d : erratumACDeriv x₀ = -(257 / 5) := by simp [x₀, erratumACDeriv_apply]; norm_num
    change h 0 - h x₀ - inner ℝ (erratumACDeriv x₀) (0 - x₀) = _
    rw [h0, hx0_h, hx0_d, Real.inner_apply]; norm_num
  have hC0 : P 0 - P (x 0) + 1 * ε * (1 : ℝ)⁻¹ * bregmanDivergence h 0 (x 0) = 385681 / 5000 := by
    rw [hx_init, hP0, hP_x0, hbreg_0_x0]; norm_num [ε]
  have hRHS_lt : Real.exp (-(1 * 1 * ε⁻¹ * t)) *
      (P 0 - P (x 0) + 1 * ε * (1 : ℝ)⁻¹ * bregmanDivergence h 0 (x 0)) < 143 / 100 := by
    have hr : Real.exp (-(1 * 1 * ε⁻¹ * t)) < 1 / 54 := by
      rw [show -(1 * 1 * ε⁻¹ * t) = -(420 / 101 : ℝ) by norm_num [ε, t]]
      exact erratumAC_exp_bounds.2.2.2.2.2.2
    rw [hC0]; linarith [mul_lt_mul_of_pos_right hr (by norm_num : (0 : ℝ) < 385681 / 5000)]
  have := pow_lt_pow_left₀ hxt_gt (by norm_num : (0 : ℝ) ≤ 9 / 5) two_ne_zero
  have : (162 / 100 : ℝ) < P 0 - P (x t) := by rw [hP0, hPxt]; linarith
  have : (162 / 100 : ℝ) < bregmanDivergence h (x t) 0 := by rw [hbreg_xt]; linarith
  have : (324 / 100 : ℝ) < ‖(0 : ℝ) - x t‖ ^ 2 := by
    rw [zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]; linarith
  exact ⟨isMirrorRegularizerOn_erratumACRegularizer,
    isRelStronglyConcavePotentialOn_neg_erratumACRegularizer,
    differentiable_erratumACRegularizer.neg, lipschitzWith_gradient_neg_erratumACRegularizer,
    ⟨by norm_num [Ω, interior_Icc], h0_mir, huniq_VI⟩,
    ⟨by norm_num [ε], by rw [hx_init, hz_init]; exact hx0_mir⟩,
    hac, hx_mem, by linarith, by linarith, by linarith⟩

end ErratumCCounterexample

end Papers.arxiv_2011_10682

end
