/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuri Ashrafyan, Dominik L. Michels, "On Ambarzumyan-type Inverse Problems of Vibrating String
Equations", arXiv:2008.13035v1 (2020-08-29), https://arxiv.org/abs/2008.13035. Original paper
copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.SeparatedSpectrum
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2008_13035.LiouvilleTransform
public import Papers.arxiv_2008_13035.Operators
public import TauCeti.Analysis.ODE.LiouvilleTransformation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix: Liouville ODE Equivalence and Spectrum for `arXiv:2008.13035v1`

Formalizes the Appendix boundary-parameter bijections, ODE equivalence, and eigenvalue relation
`λ_n(p, α, β) = (π^2 / c^2) * μ_n(q, γ, δ)` of *On Ambarzumyan-type Inverse Problems of Vibrating
String Equations* (`arXiv:2008.13035v1`).

## Main declarations

* `Papers.arxiv_2008_13035.liouvilleAlphaOfGamma`,
  `Papers.arxiv_2008_13035.liouvilleGammaOfAlpha`,
  `Papers.arxiv_2008_13035.liouvilleBetaOfDelta`,
  `Papers.arxiv_2008_13035.liouvilleDeltaOfBeta`.
* `Papers.arxiv_2008_13035.liouvilleSol`, `Papers.arxiv_2008_13035.liouvilleSolDeriv`,
  `Papers.arxiv_2008_13035.liouville_ode_transform`,
  `Papers.arxiv_2008_13035.liouville_ode_transform_paper_norm`.
* `Papers.arxiv_2008_13035.stringEigenvalue_eq_pi_sq_div_c_sq_mul_slEigenvalue`,
  `Papers.arxiv_2008_13035.stringEigenvalue_one_eq_pi_sq_mul_slEigenvalue`.

## Source correspondence

* `On_Ambarzumyan_type_inverse.tex` (Appendix, lines 584–613). See `README.md`
  (`## Formalization Notes`) and `LiouvilleCounterexamples.lean` for the boundary-parameter
  adjustments.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2008_13035

/-! ### 1. Repaired Boundary Parameter Bijection -/

section BoundaryBijection

/-- Left Sturm–Liouville boundary angle `α ∈ (0, π]` from `γ ∈ (0, π]` (repaired Liouville
formula): `cot α = (π / c) * √p₀ * cot γ + p'₀ / (4 * p₀)` for `γ ∈ (0, π)`, and
`α = π` for `γ = π`. -/
noncomputable def liouvilleAlphaOfGamma (c p0 p0' γ : ℝ) : ℝ :=
  if γ = Real.pi then Real.pi
  else Real.pi / 2 - Real.arctan ((Real.pi / c) * Real.sqrt p0 * (Real.cos γ / Real.sin γ) +
    p0' / (4 * p0))

/-- Definitional unfolding of `liouvilleAlphaOfGamma`. -/
theorem liouvilleAlphaOfGamma_def (c p0 p0' γ : ℝ) :
    liouvilleAlphaOfGamma c p0 p0' γ =
      if γ = Real.pi then Real.pi
      else Real.pi / 2 - Real.arctan ((Real.pi / c) * Real.sqrt p0 * (Real.cos γ / Real.sin γ) +
        p0' / (4 * p0)) := by rfl

/-- Left string boundary angle `γ ∈ (0, π]` from `α ∈ (0, π]` (inverse of
`liouvilleAlphaOfGamma`): `cot γ = (c / π) * (cot α / √p₀ - p'₀ / (4 * p₀^(3/2)))` for
`α ∈ (0, π)`, and `γ = π` for `α = π`. -/
noncomputable def liouvilleGammaOfAlpha (c p0 p0' α : ℝ) : ℝ :=
  if α = Real.pi then Real.pi
  else Real.pi / 2 - Real.arctan ((c / Real.pi) *
    ((Real.cos α / Real.sin α) / Real.sqrt p0 - p0' / (4 * p0 ^ ((3 : ℝ) / 2))))

/-- Definitional unfolding of `liouvilleGammaOfAlpha`. -/
theorem liouvilleGammaOfAlpha_def (c p0 p0' α : ℝ) :
    liouvilleGammaOfAlpha c p0 p0' α =
      if α = Real.pi then Real.pi
      else Real.pi / 2 - Real.arctan ((c / Real.pi) *
        ((Real.cos α / Real.sin α) / Real.sqrt p0 - p0' / (4 * p0 ^ ((3 : ℝ) / 2)))) := by rfl

/-- Right Sturm–Liouville boundary angle `β ∈ [0, π)` from `δ ∈ [0, π)` (repaired Liouville
formula): `β = 0` for `δ = 0`, and
`cot β = (π / c) * √p₁ * cot δ + p'₁ / (4 * p₁)` for `δ ∈ (0, π)`. -/
noncomputable def liouvilleBetaOfDelta (c p1 p1' δ : ℝ) : ℝ :=
  if δ = 0 then 0
  else Real.pi / 2 - Real.arctan ((Real.pi / c) * Real.sqrt p1 * (Real.cos δ / Real.sin δ) +
    p1' / (4 * p1))

/-- Definitional unfolding of `liouvilleBetaOfDelta`. -/
theorem liouvilleBetaOfDelta_def (c p1 p1' δ : ℝ) :
    liouvilleBetaOfDelta c p1 p1' δ =
      if δ = 0 then 0
      else Real.pi / 2 - Real.arctan ((Real.pi / c) * Real.sqrt p1 * (Real.cos δ / Real.sin δ) +
        p1' / (4 * p1)) := by rfl

/-- Right string boundary angle `δ ∈ [0, π)` from `β ∈ [0, π)` (inverse of
`liouvilleBetaOfDelta`): `δ = 0` for `β = 0`, and
`cot δ = (c / π) * (cot β / √p₁ - p'₁ / (4 * p₁^(3/2)))` for `β ∈ (0, π)`. -/
noncomputable def liouvilleDeltaOfBeta (c p1 p1' β : ℝ) : ℝ :=
  if β = 0 then 0
  else Real.pi / 2 - Real.arctan ((c / Real.pi) *
    ((Real.cos β / Real.sin β) / Real.sqrt p1 - p1' / (4 * p1 ^ ((3 : ℝ) / 2))))

/-- Definitional unfolding of `liouvilleDeltaOfBeta`. -/
theorem liouvilleDeltaOfBeta_def (c p1 p1' β : ℝ) :
    liouvilleDeltaOfBeta c p1 p1' β =
      if β = 0 then 0
      else Real.pi / 2 - Real.arctan ((c / Real.pi) *
        ((Real.cos β / Real.sin β) / Real.sqrt p1 - p1' / (4 * p1 ^ ((3 : ℝ) / 2)))) := by rfl

@[simp]
theorem liouvilleAlphaOfGamma_pi (c p0 p0' : ℝ) :
    liouvilleAlphaOfGamma c p0 p0' Real.pi = Real.pi := by simp [liouvilleAlphaOfGamma_def]

@[simp]
theorem liouvilleGammaOfAlpha_pi (c p0 p0' : ℝ) :
    liouvilleGammaOfAlpha c p0 p0' Real.pi = Real.pi := by simp [liouvilleGammaOfAlpha_def]

@[simp]
theorem liouvilleBetaOfDelta_zero (c p1 p1' : ℝ) :
    liouvilleBetaOfDelta c p1 p1' 0 = 0 := by simp [liouvilleBetaOfDelta_def]

@[simp]
theorem liouvilleDeltaOfBeta_zero (c p1 p1' : ℝ) :
    liouvilleDeltaOfBeta c p1 p1' 0 = 0 := by simp [liouvilleDeltaOfBeta_def]

private lemma pi_div_two_sub_arctan_mem_Ioo (t : ℝ) :
    Real.pi / 2 - Real.arctan t ∈ Ioo 0 Real.pi :=
  ⟨by linarith [Real.arctan_lt_pi_div_two t], by linarith [Real.neg_pi_div_two_lt_arctan t]⟩

private lemma cos_div_sin_pi_div_two_sub_arctan (t : ℝ) :
    Real.cos (Real.pi / 2 - Real.arctan t) / Real.sin (Real.pi / 2 - Real.arctan t) = t := by
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, ← Real.tan_eq_sin_div_cos,
    Real.tan_arctan]

private lemma pi_div_two_sub_arctan_cos_div_sin {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    Real.pi / 2 - Real.arctan (Real.cos θ / Real.sin θ) = θ := by
  have htan : Real.cos θ / Real.sin θ = Real.tan (Real.pi / 2 - θ) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  rw [htan, Real.arctan_tan (by linarith [hθ.2]) (by linarith [hθ.1])]; ring

private lemma rpow_three_halves_eq_mul_sqrt {a : ℝ} (ha : 0 < a) :
    a ^ ((3 : ℝ) / 2) = a * Real.sqrt a := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- `liouvilleAlphaOfGamma` always lies in `Ioc 0 π`. -/
theorem liouvilleAlphaOfGamma_mem_Ioc (c p0 p0' γ : ℝ) :
    liouvilleAlphaOfGamma c p0 p0' γ ∈ Ioc 0 Real.pi := by
  rw [liouvilleAlphaOfGamma_def]; split_ifs
  exacts [⟨Real.pi_pos, le_rfl⟩, Ioo_subset_Ioc_self (pi_div_two_sub_arctan_mem_Ioo _)]

/-- `liouvilleGammaOfAlpha` always lies in `Ioc 0 π`. -/
theorem liouvilleGammaOfAlpha_mem_Ioc (c p0 p0' α : ℝ) :
    liouvilleGammaOfAlpha c p0 p0' α ∈ Ioc 0 Real.pi := by
  rw [liouvilleGammaOfAlpha_def]; split_ifs
  exacts [⟨Real.pi_pos, le_rfl⟩, Ioo_subset_Ioc_self (pi_div_two_sub_arctan_mem_Ioo _)]

/-- `liouvilleBetaOfDelta` always lies in `Ico 0 π`. -/
theorem liouvilleBetaOfDelta_mem_Ico (c p1 p1' δ : ℝ) :
    liouvilleBetaOfDelta c p1 p1' δ ∈ Ico 0 Real.pi := by
  rw [liouvilleBetaOfDelta_def]; split_ifs
  exacts [⟨le_rfl, Real.pi_pos⟩, Ioo_subset_Ico_self (pi_div_two_sub_arctan_mem_Ioo _)]

/-- `liouvilleDeltaOfBeta` always lies in `Ico 0 π`. -/
theorem liouvilleDeltaOfBeta_mem_Ico (c p1 p1' β : ℝ) :
    liouvilleDeltaOfBeta c p1 p1' β ∈ Ico 0 Real.pi := by
  rw [liouvilleDeltaOfBeta_def]; split_ifs
  exacts [⟨le_rfl, Real.pi_pos⟩, Ioo_subset_Ico_self (pi_div_two_sub_arctan_mem_Ioo _)]

private lemma roundtrip_alg {c pk pk' x : ℝ} (hc : 0 < c) (hpk : 0 < pk) :
    (Real.pi / c) * Real.sqrt pk *
        ((c / Real.pi) * (x / Real.sqrt pk - pk' / (4 * pk ^ ((3 : ℝ) / 2)))) +
      pk' / (4 * pk) = x ∧
    (c / Real.pi) * (((Real.pi / c) * Real.sqrt pk * x + pk' / (4 * pk)) / Real.sqrt pk -
      pk' / (4 * pk ^ ((3 : ℝ) / 2))) = x := by
  rw [rpow_three_halves_eq_mul_sqrt hpk]
  constructor <;>
    (field_simp [hc.ne', Real.pi_pos.ne', (Real.sqrt_pos.mpr hpk).ne', hpk.ne']; ring)

/-- Left round-trip: `liouvilleAlphaOfGamma c p0 p0' (liouvilleGammaOfAlpha c p0 p0' α) = α`
on `Ioc 0 π`. -/
@[simp]
theorem liouvilleAlphaOfGamma_liouvilleGammaOfAlpha {c p0 p0' α : ℝ}
    (hc : 0 < c) (hp0 : 0 < p0) (hα : α ∈ Ioc 0 Real.pi) :
    liouvilleAlphaOfGamma c p0 p0' (liouvilleGammaOfAlpha c p0 p0' α) = α := by
  by_cases hpi : α = Real.pi
  · subst hpi; simp
  · rw [liouvilleGammaOfAlpha_def, ite_eq_right_iff.mpr fun h ↦ absurd h hpi,
      liouvilleAlphaOfGamma_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (pi_div_two_sub_arctan_mem_Ioo _).2.ne,
      cos_div_sin_pi_div_two_sub_arctan, (roundtrip_alg hc hp0).1]
    exact pi_div_two_sub_arctan_cos_div_sin ⟨hα.1, hα.2.lt_of_ne hpi⟩

/-- Left round-trip: `liouvilleGammaOfAlpha c p0 p0' (liouvilleAlphaOfGamma c p0 p0' γ) = γ`
on `Ioc 0 π`. -/
@[simp]
theorem liouvilleGammaOfAlpha_liouvilleAlphaOfGamma {c p0 p0' γ : ℝ}
    (hc : 0 < c) (hp0 : 0 < p0) (hγ : γ ∈ Ioc 0 Real.pi) :
    liouvilleGammaOfAlpha c p0 p0' (liouvilleAlphaOfGamma c p0 p0' γ) = γ := by
  by_cases hpi : γ = Real.pi
  · subst hpi; simp
  · rw [liouvilleAlphaOfGamma_def, ite_eq_right_iff.mpr fun h ↦ absurd h hpi,
      liouvilleGammaOfAlpha_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (pi_div_two_sub_arctan_mem_Ioo _).2.ne,
      cos_div_sin_pi_div_two_sub_arctan, (roundtrip_alg hc hp0).2]
    exact pi_div_two_sub_arctan_cos_div_sin ⟨hγ.1, hγ.2.lt_of_ne hpi⟩

/-- Right round-trip: `liouvilleBetaOfDelta c p1 p1' (liouvilleDeltaOfBeta c p1 p1' β) = β`
on `Ico 0 π`. -/
@[simp]
theorem liouvilleBetaOfDelta_liouvilleDeltaOfBeta {c p1 p1' β : ℝ}
    (hc : 0 < c) (hp1 : 0 < p1) (hβ : β ∈ Ico 0 Real.pi) :
    liouvilleBetaOfDelta c p1 p1' (liouvilleDeltaOfBeta c p1 p1' β) = β := by
  by_cases h0 : β = 0
  · subst h0; simp
  · rw [liouvilleDeltaOfBeta_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
      liouvilleBetaOfDelta_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (pi_div_two_sub_arctan_mem_Ioo _).1.ne',
      cos_div_sin_pi_div_two_sub_arctan, (roundtrip_alg hc hp1).1]
    exact pi_div_two_sub_arctan_cos_div_sin ⟨hβ.1.lt_of_ne (Ne.symm h0), hβ.2⟩

/-- Right round-trip: `liouvilleDeltaOfBeta c p1 p1' (liouvilleBetaOfDelta c p1 p1' δ) = δ`
on `Ico 0 π`. -/
@[simp]
theorem liouvilleDeltaOfBeta_liouvilleBetaOfDelta {c p1 p1' δ : ℝ}
    (hc : 0 < c) (hp1 : 0 < p1) (hδ : δ ∈ Ico 0 Real.pi) :
    liouvilleDeltaOfBeta c p1 p1' (liouvilleBetaOfDelta c p1 p1' δ) = δ := by
  by_cases h0 : δ = 0
  · subst h0; simp
  · rw [liouvilleBetaOfDelta_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
      liouvilleDeltaOfBeta_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (pi_div_two_sub_arctan_mem_Ioo _).1.ne',
      cos_div_sin_pi_div_two_sub_arctan, (roundtrip_alg hc hp1).2]
    exact pi_div_two_sub_arctan_cos_div_sin ⟨hδ.1.lt_of_ne (Ne.symm h0), hδ.2⟩

end BoundaryBijection

/-! ### 2. ODE Equivalence and Eigenvalue Identity `λ_n = (π^2 / c^2) μ_n` -/

section ODEAndSpectrum

private lemma exists_pos_lower_bound_on_Icc {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1))
    (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) :
    ∃ c_p > 0, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), c_p ≤ p t := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hp_cont
  exact ⟨p x₀, hp_pos x₀ hx₀, (ae_restrict_iff' measurableSet_Icc).mpr
    (Eventually.of_forall fun t ht ↦ hmin ht)⟩

/-- Continuously extended Liouville-transformed function on `[0, π]`, agreeing with
`TauCeti.liouvilleTransform (liouvilleCoordInv p) u` on `(0, π)`:
`y(ξ) = √(π / c) * √(√(p (z ξ))) * u (z ξ)`. -/
noncomputable def liouvilleSol (p u : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  Real.sqrt (Real.pi / liouvilleNormConst p) *
    Real.sqrt (Real.sqrt (p (liouvilleCoordInv p ξ))) * u (liouvilleCoordInv p ξ)

/-- Definitional unfolding of `liouvilleSol`. -/
theorem liouvilleSol_def (p u : ℝ → ℝ) (ξ : ℝ) :
    liouvilleSol p u ξ = Real.sqrt (Real.pi / liouvilleNormConst p) *
      Real.sqrt (Real.sqrt (p (liouvilleCoordInv p ξ))) * u (liouvilleCoordInv p ξ) := by rfl

/-- Continuously extended derivative of `liouvilleSol p u` on `[0, π]`:
`y'(ξ) = √(c / π) * (u'(z ξ) / √(√(p (z ξ))) + p'(z ξ) * u(z ξ) / (4 * p(z ξ) * √(√(p (z ξ)))))`.
-/
noncomputable def liouvilleSolDeriv (p u u' : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  Real.sqrt (liouvilleNormConst p / Real.pi) *
    (u' (liouvilleCoordInv p ξ) / Real.sqrt (Real.sqrt (p (liouvilleCoordInv p ξ))) +
      derivWithin p (Icc 0 1) (liouvilleCoordInv p ξ) * u (liouvilleCoordInv p ξ) /
        (4 * p (liouvilleCoordInv p ξ) * Real.sqrt (Real.sqrt (p (liouvilleCoordInv p ξ)))))

/-- Definitional unfolding of `liouvilleSolDeriv`. -/
theorem liouvilleSolDeriv_def (p u u' : ℝ → ℝ) (ξ : ℝ) :
    liouvilleSolDeriv p u u' ξ = Real.sqrt (liouvilleNormConst p / Real.pi) *
      (u' (liouvilleCoordInv p ξ) / Real.sqrt (Real.sqrt (p (liouvilleCoordInv p ξ))) +
        derivWithin p (Icc 0 1) (liouvilleCoordInv p ξ) * u (liouvilleCoordInv p ξ) /
          (4 * p (liouvilleCoordInv p ξ) * Real.sqrt (Real.sqrt (p (liouvilleCoordInv p ξ))))) :=
  by rfl

/-- Continuity of `liouvilleSol p u` on `Icc 0 π`. -/
theorem continuousOn_liouvilleSol {p u : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc 0 1))
    (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) (hu_cont : ContinuousOn u (Icc 0 1)) :
    ContinuousOn (liouvilleSol p u) (Icc 0 Real.pi) := by
  have hz_cont := continuousOn_liouvilleCoordInv hp_cont hp_pos
  have hmap := mapsTo_liouvilleCoordInv hp_cont hp_pos
  rw [show liouvilleSol p u = fun ξ ↦ Real.sqrt (Real.pi / liouvilleNormConst p) *
      Real.sqrt (Real.sqrt (p (liouvilleCoordInv p ξ))) * u (liouvilleCoordInv p ξ) from
    funext (liouvilleSol_def p u)]
  exact (continuousOn_const.mul (hp_cont.comp hz_cont hmap).sqrt.sqrt).mul
    (hu_cont.comp hz_cont hmap)

/-- Continuity of `liouvilleSolDeriv p u u'` on `Icc 0 π`. -/
theorem continuousOn_liouvilleSolDeriv {p u u' : ℝ → ℝ}
    (hp_cont : ContDiffOn ℝ 2 p (Icc 0 1)) (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x)
    (hu_cont : ContinuousOn u (Icc 0 1)) (hu'_cont : ContinuousOn u' (Icc 0 1)) :
    ContinuousOn (liouvilleSolDeriv p u u') (Icc 0 Real.pi) := by
  have hz_cont := continuousOn_liouvilleCoordInv hp_cont.continuousOn hp_pos
  have hmap := mapsTo_liouvilleCoordInv hp_cont.continuousOn hp_pos
  have hss_cont := (hp_cont.continuousOn.comp hz_cont hmap).sqrt.sqrt
  have hss_ne : ∀ ξ ∈ Icc 0 Real.pi,
      Real.sqrt (Real.sqrt (p (liouvilleCoordInv p ξ))) ≠ 0 :=
    fun ξ hξ ↦ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hp_pos _ (hmap hξ)))).ne'
  rw [show liouvilleSolDeriv p u u' = fun ξ ↦ Real.sqrt (liouvilleNormConst p / Real.pi) *
      (u' (liouvilleCoordInv p ξ) / Real.sqrt (Real.sqrt (p (liouvilleCoordInv p ξ))) +
        derivWithin p (Icc 0 1) (liouvilleCoordInv p ξ) * u (liouvilleCoordInv p ξ) /
          (4 * p (liouvilleCoordInv p ξ) * Real.sqrt (Real.sqrt (p (liouvilleCoordInv p ξ))))) from
    funext (liouvilleSolDeriv_def p u u')]
  exact continuousOn_const.mul (((hu'_cont.comp hz_cont hmap).div hss_cont hss_ne).add
    ((((p_derivWithin_reg hp_cont).1.comp hz_cont hmap).mul (hu_cont.comp hz_cont hmap)).div
      ((continuousOn_const.mul (hp_cont.continuousOn.comp hz_cont hmap)).mul hss_cont)
      fun ξ hξ ↦ mul_ne_zero (mul_ne_zero (by norm_num) (hp_pos _ (hmap hξ)).ne') (hss_ne ξ hξ)))

/-- Agreement of `liouvilleSol p u` with `TauCeti.liouvilleTransform (liouvilleCoordInv p) u` on
`Ioo 0 π`. -/
theorem liouvilleSol_eq_liouvilleTransform_on_Ioo {p u : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Icc 0 1)) (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) :
    EqOn (liouvilleSol p u) (TauCeti.liouvilleTransform (liouvilleCoordInv p) u)
      (Ioo 0 Real.pi) := fun ξ hξ ↦ by
  have hc_pos := liouvilleNormConst_pos hp_cont hp_pos
  rw [liouvilleSol_def, TauCeti.liouvilleTransform_apply,
    (hasDerivAt_liouvilleCoordInv hp_cont hp_pos hξ).deriv,
    Real.sqrt_div (div_pos hc_pos Real.pi_pos).le, div_div_eq_mul_div,
    Real.sqrt_div hc_pos.le, Real.sqrt_div Real.pi_pos.le]
  field_simp [(Real.sqrt_pos.mpr hc_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma liouvilleSolDeriv_eq_deriv_liouvilleTransform_on_Ioo {p u u' : ℝ → ℝ}
    (hp_cont : ContDiffOn ℝ 2 p (Icc 0 1)) (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x)
    {ξ : ℝ} (hξ : ξ ∈ Ioo 0 Real.pi)
    (hu_diff : DifferentiableAt ℝ u (liouvilleCoordInv p ξ))
    (hu_deriv : deriv u (liouvilleCoordInv p ξ) = u' (liouvilleCoordInv p ξ)) :
    liouvilleSolDeriv p u u' ξ =
      deriv (TauCeti.liouvilleTransform (liouvilleCoordInv p) u) ξ := by
  have hcont0 := hp_cont.continuousOn
  have hc_pos := liouvilleNormConst_pos hcont0 hp_pos
  have hp_z := hp_pos _ (Ioo_subset_Icc_self (mapsTo_liouvilleCoordInv_Ioo hcont0 hp_pos hξ))
  have hz_c2 : ContDiffAt ℝ 2 (liouvilleCoordInv p) ξ :=
    ((contDiffOn_three_liouvilleCoordInv hp_cont hp_pos).of_le (by norm_num)).contDiffAt
      (isOpen_Ioo.mem_nhds hξ)
  rw [(TauCeti.hasDerivAt_liouvilleTransform (liouvilleCoordInv p) u hz_c2
      hu_diff (deriv_liouvilleCoordInv_pos hcont0 hp_pos hξ)).deriv, hu_deriv,
    (hasDerivAt_liouvilleCoordInv hcont0 hp_pos hξ).deriv,
    (hasDerivAt_second_liouvilleCoordInv hp_cont hp_pos hξ).deriv, liouvilleSolDeriv_def,
    Real.sqrt_div (div_pos hc_pos Real.pi_pos).le]
  have hss_pos := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp_z)
  have hrc_pos := Real.sqrt_pos.mpr (div_pos hc_pos Real.pi_pos)
  field_simp [hss_pos.ne', hrc_pos.ne', hp_z.ne', Real.pi_pos.ne', hc_pos.ne']
  rw [show Real.sqrt (Real.sqrt (p (liouvilleCoordInv p ξ))) ^ 4 = p (liouvilleCoordInv p ξ) by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt hp_z.le],
    show Real.sqrt (liouvilleNormConst p / Real.pi) ^ 4 = (liouvilleNormConst p / Real.pi) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (div_pos hc_pos Real.pi_pos).le]]
  field_simp [Real.pi_pos.ne']; ring

private lemma isWeightedSLSolOn_zero_interior {p u u' : ℝ → ℝ} {lam : ℝ}
    (hp_cont : ContinuousOn p (Icc 0 1)) (hsol : ODE.IsWeightedSLSolOn p 0 lam 0 1 u u')
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 2 u x ∧ deriv u x = u' x ∧ deriv (deriv u) x = (-lam * p x) * u x := by
  obtain ⟨hu_c2, hu_d1, hu_d2⟩ := (ODE.isCaratheodorySLSolOn_iff_contDiffOn_two zero_lt_one
    (continuousOn_const.sub (continuousOn_const.mul hp_cont))).mp hsol.to_caratheodory
  have hd1 : ∀ t ∈ Ioo (0 : ℝ) 1, deriv u t = u' t := fun t ht ↦
    ((hsol.hasDerivWithinAt_left (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).deriv
  have hs := uniqueDiffOn_Icc zero_lt_one
  have h2 := hu_c2
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_derivWithin hs] at h2
  have h1 := h2.2.2.congr fun t ht ↦ (hu_d1 t ht).symm
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_derivWithin hs] at h1
  refine ⟨(hu_c2.mono Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds hx), hd1 x hx, ?_⟩
  rw [(Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hd1).deriv_eq]
  have hdd := ((h1.1 x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)).deriv.trans (hu_d2 x (Ioo_subset_Icc_self hx))
  rw [hdd]; change ((0 - lam * p x) - 0) * u x = (-lam * p x) * u x; ring

private lemma isWeightedSLSolOn_liouvilleSol {p u u' : ℝ → ℝ} {lam : ℝ}
    (hp_cont : ContDiffOn ℝ 2 p (Icc 0 1)) (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x)
    (hsol : ODE.IsWeightedSLSolOn p 0 lam 0 1 u u') :
    ODE.IsWeightedSLSolOn 1 (liouvilleTransformedPot p)
      ((liouvilleNormConst p ^ 2 / Real.pi ^ 2) * lam) 0 Real.pi
      (liouvilleSol p u) (liouvilleSolDeriv p u u') := by
  have hcont0 := hp_cont.continuousOn
  have hy_cont := continuousOn_liouvilleSol hcont0 hp_pos hsol.continuousOn_left
  have hy'_cont := continuousOn_liouvilleSolDeriv hp_cont hp_pos
    hsol.continuousOn_left hsol.continuousOn_right
  have hev_deriv : ∀ ξ ∈ Ioo 0 Real.pi, liouvilleSolDeriv p u u' =ᶠ[𝓝 ξ]
      deriv (TauCeti.liouvilleTransform (liouvilleCoordInv p) u) := fun ξ hξ ↦
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hξ) fun t ht ↦ by
      obtain ⟨huc2, hud1, _⟩ :=
        isWeightedSLSolOn_zero_interior hcont0 hsol (mapsTo_liouvilleCoordInv_Ioo hcont0 hp_pos ht)
      exact liouvilleSolDeriv_eq_deriv_liouvilleTransform_on_Ioo hp_cont hp_pos ht
        (huc2.differentiableAt (by norm_num)) hud1
  have hy_deriv : ∀ ξ ∈ Ioo 0 Real.pi,
      HasDerivAt (liouvilleSol p u) (liouvilleSolDeriv p u u' ξ) ξ := fun ξ hξ ↦ by
    obtain ⟨huc2, _, _⟩ :=
      isWeightedSLSolOn_zero_interior hcont0 hsol (mapsTo_liouvilleCoordInv_Ioo hcont0 hp_pos hξ)
    have hd_lt := TauCeti.hasDerivAt_liouvilleTransform (liouvilleCoordInv p) u
      (((contDiffOn_three_liouvilleCoordInv hp_cont hp_pos).of_le (by norm_num)).contDiffAt
        (isOpen_Ioo.mem_nhds hξ))
      (huc2.differentiableAt (by norm_num)) (deriv_liouvilleCoordInv_pos hcont0 hp_pos hξ)
    exact (hd_lt.congr_deriv
      (hd_lt.deriv.symm.trans (hev_deriv ξ hξ).eq_of_nhds.symm)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hξ)
        fun t ht ↦ liouvilleSol_eq_liouvilleTransform_on_Ioo hcont0 hp_pos ht)
  have hy'_deriv : ∀ ξ ∈ Ioo 0 Real.pi, HasDerivAt (liouvilleSolDeriv p u u')
      ((liouvilleTransformedPotClosed p ξ -
        ((liouvilleNormConst p ^ 2 / Real.pi ^ 2) * lam) * (1 : ℝ → ℝ) ξ) *
        liouvilleSol p u ξ) ξ := fun ξ hξ ↦ by
    have hz_ioo := mapsTo_liouvilleCoordInv_Ioo hcont0 hp_pos hξ
    obtain ⟨huc2, _, hud2⟩ := isWeightedSLSolOn_zero_interior hcont0 hsol hz_ioo
    have hz_c3 := (contDiffOn_three_liouvilleCoordInv hp_cont hp_pos).contDiffAt
      (isOpen_Ioo.mem_nhds hξ)
    have hdz_pos := deriv_liouvilleCoordInv_pos hcont0 hp_pos hξ
    have hd_at := ((TauCeti.contDiffAt_liouvilleTransform (liouvilleCoordInv p) u hz_c3 huc2
      hdz_pos).derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
      (by norm_num) |>.hasDerivAt
    have hpot_eq : TauCeti.liouvillePotential (liouvilleCoordInv p) (fun t ↦ -lam * p t) ξ =
        liouvilleTransformedPotClosed p ξ -
          ((liouvilleNormConst p ^ 2 / Real.pi ^ 2) * lam) * (1 : ℝ → ℝ) ξ := by
      have hq_cl := liouvilleTransformedPot_eq_closed_on_Ioo hp_cont hp_pos hξ
      rw [liouvilleTransformedPot_def, TauCeti.liouvillePotential_apply] at hq_cl
      simp only [Pi.zero_apply, mul_zero, zero_add] at hq_cl
      have hp_z := hp_pos _ (Ioo_subset_Icc_self hz_ioo)
      rw [TauCeti.liouvillePotential_apply, hq_cl,
        (hasDerivAt_liouvilleCoordInv hcont0 hp_pos hξ).deriv, div_pow, Real.sq_sqrt hp_z.le]
      simp only [Pi.one_apply, mul_one]; field_simp [hp_z.ne', Real.pi_pos.ne']; ring
    rw [TauCeti.deriv_deriv_liouvilleTransform_of_eq (liouvilleCoordInv p) u
        (fun t ↦ -lam * p t) hz_c3 huc2 hdz_pos hud2, hpot_eq,
      (liouvilleSol_eq_liouvilleTransform_on_Ioo hcont0 hp_pos hξ).symm] at hd_at
    exact hd_at.congr_of_eventuallyEq (hev_deriv ξ hξ)
  have hae_q := liouvilleTransformedPot_ae_eq_closed hp_cont hp_pos
  refine ⟨Real.pi_pos.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
    integrableOn_liouvilleTransformedPot hp_cont hp_pos, hy_cont, hy'_cont, fun ξ hξ ↦ ?_,
    fun ξ hξ ↦ ?_⟩
  · linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ.1
      (hy_cont.mono (Icc_subset_Icc_right hξ.2))
      (fun t ht ↦ hy_deriv t ⟨ht.1, ht.2.trans_le hξ.2⟩)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hξ.1).mpr
        (hy'_cont.mono (Icc_subset_Icc_right hξ.2)).integrableOn_Icc)]
  · have hrhs_cont : ContinuousOn (fun t ↦ (liouvilleTransformedPotClosed p t -
        ((liouvilleNormConst p ^ 2 / Real.pi ^ 2) * lam) * (1 : ℝ → ℝ) t) *
        liouvilleSol p u t) (Icc 0 Real.pi) :=
      ((continuousOn_liouvilleTransformedPotClosed hp_cont hp_pos).sub
        (continuousOn_const.mul continuousOn_const)).mul hy_cont
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ.1
      (hy'_cont.mono (Icc_subset_Icc_right hξ.2))
      (fun t ht ↦ hy'_deriv t ⟨ht.1, ht.2.trans_le hξ.2⟩)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hξ.1).mpr
        (hrhs_cont.mono (Icc_subset_Icc_right hξ.2)).integrableOn_Icc)
    have hcongr : ∫ t in (0 : ℝ)..ξ, (liouvilleTransformedPot p t -
          ((liouvilleNormConst p ^ 2 / Real.pi ^ 2) * lam) * (1 : ℝ → ℝ) t) *
          liouvilleSol p u t =
        ∫ t in (0 : ℝ)..ξ, (liouvilleTransformedPotClosed p t -
          ((liouvilleNormConst p ^ 2 / Real.pi ^ 2) * lam) * (1 : ℝ → ℝ) t) *
          liouvilleSol p u t := by
      refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hξ.1]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp <| ae_mono (Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hξ.2)) le_rfl) hae_q] with t ht hm
      rw [ht hm]
    rw [hcongr, hint]; ring

private lemma liouville_bc_aux {c pk pk' θ ux u'x : ℝ} (hc : 0 < c) (hpk : 0 < pk)
    (hθ : θ ∈ Ioo 0 Real.pi) (hbc : ux * Real.cos θ + u'x * Real.sin θ = 0) :
    let φ := Real.pi / 2 - Real.arctan ((c / Real.pi) *
      ((Real.cos θ / Real.sin θ) / Real.sqrt pk - pk' / (4 * pk ^ ((3 : ℝ) / 2))))
    (Real.sqrt (Real.pi / c) * Real.sqrt (Real.sqrt pk) * ux) * Real.cos φ +
      (Real.sqrt (c / Real.pi) * (u'x / Real.sqrt (Real.sqrt pk) +
        pk' * ux / (4 * pk * Real.sqrt (Real.sqrt pk)))) * Real.sin φ = 0 := by
  intro φ
  have hsinθ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hφ_ioo := pi_div_two_sub_arctan_mem_Ioo ((c / Real.pi) *
    ((Real.cos θ / Real.sin θ) / Real.sqrt pk - pk' / (4 * pk ^ ((3 : ℝ) / 2))))
  have hsinφ := Real.sin_pos_of_pos_of_lt_pi hφ_ioo.1 hφ_ioo.2
  have hcosφ : Real.cos φ = Real.sin φ * ((c / Real.pi) *
      ((Real.cos θ / Real.sin θ) / Real.sqrt pk - pk' / (4 * pk ^ ((3 : ℝ) / 2)))) := by
    rw [← cos_div_sin_pi_div_two_sub_arctan ((c / Real.pi) *
        ((Real.cos θ / Real.sin θ) / Real.sqrt pk - pk' / (4 * pk ^ ((3 : ℝ) / 2)))),
      mul_div_cancel₀ _ hsinφ.ne']
  rw [hcosφ, rpow_three_halves_eq_mul_sqrt hpk]
  have hs_pos := Real.sqrt_pos.mpr hpk
  have hss_pos := Real.sqrt_pos.mpr hs_pos
  have hprod : Real.sqrt (Real.pi / c) * (c / Real.pi) = Real.sqrt (c / Real.pi) := by
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (div_pos Real.pi_pos hc).le,
      Real.sq_sqrt (div_pos hc Real.pi_pos).le]
    field_simp [hc.ne', Real.pi_pos.ne']
  have hlin : Real.sqrt (Real.pi / c) * Real.sqrt (Real.sqrt pk) * ux *
      (Real.sin φ * (c / Real.pi * (Real.cos θ / Real.sin θ / Real.sqrt pk -
        pk' / (4 * (pk * Real.sqrt pk))))) +
      Real.sqrt (c / Real.pi) * (u'x / Real.sqrt (Real.sqrt pk) +
        pk' * ux / (4 * pk * Real.sqrt (Real.sqrt pk))) * Real.sin φ =
      (Real.sqrt (c / Real.pi) * Real.sin φ / (Real.sin θ * Real.sqrt (Real.sqrt pk))) *
        (ux * Real.cos θ + u'x * Real.sin θ) := by
    rw [show Real.sqrt (Real.pi / c) * Real.sqrt (Real.sqrt pk) * ux *
        (Real.sin φ * (c / Real.pi * (Real.cos θ / Real.sin θ / Real.sqrt pk -
          pk' / (4 * (pk * Real.sqrt pk))))) =
        (Real.sqrt (Real.pi / c) * (c / Real.pi)) * Real.sin φ * Real.sqrt (Real.sqrt pk) * ux *
          (Real.cos θ / Real.sin θ / Real.sqrt pk - pk' / (4 * (pk * Real.sqrt pk))) by ring,
      hprod]
    field_simp [hsinθ.ne', hs_pos.ne', hss_pos.ne', hpk.ne']; rw [Real.sq_sqrt hs_pos.le]; ring
  rw [hlin, hbc, mul_zero]

private lemma liouville_left_bc {p u u' : ℝ → ℝ} {α : ℝ}
    (hp_cont : ContinuousOn p (Icc 0 1)) (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x)
    (hα : α ∈ Ioc 0 Real.pi) (hleft : u 0 * Real.cos α + u' 0 * Real.sin α = 0) :
    liouvilleSol p u 0 * Real.cos (liouvilleGammaOfAlpha (liouvilleNormConst p) (p 0)
        (derivWithin p (Icc 0 1) 0) α) +
      liouvilleSolDeriv p u u' 0 * Real.sin (liouvilleGammaOfAlpha (liouvilleNormConst p) (p 0)
        (derivWithin p (Icc 0 1) 0) α) = 0 := by
  have hc_pos := liouvilleNormConst_pos hp_cont hp_pos
  have hp0 := hp_pos 0 (left_mem_Icc.mpr zero_le_one)
  rw [liouvilleSol_def, liouvilleSolDeriv_def, liouvilleCoordInv_zero hp_cont hp_pos]
  by_cases hpi : α = Real.pi
  · subst hpi; rw [liouvilleGammaOfAlpha_pi]; simp at hleft ⊢; simp [hleft]
  · rw [liouvilleGammaOfAlpha_def, ite_eq_right_iff.mpr fun h ↦ absurd h hpi]
    exact liouville_bc_aux hc_pos hp0 ⟨hα.1, hα.2.lt_of_ne hpi⟩ hleft

private lemma liouville_right_bc {p u u' : ℝ → ℝ} {β : ℝ}
    (hp_cont : ContinuousOn p (Icc 0 1)) (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x)
    (hβ : β ∈ Ico 0 Real.pi) (hright : u 1 * Real.cos β + u' 1 * Real.sin β = 0) :
    liouvilleSol p u Real.pi * Real.cos (liouvilleDeltaOfBeta (liouvilleNormConst p) (p 1)
        (derivWithin p (Icc 0 1) 1) β) +
      liouvilleSolDeriv p u u' Real.pi * Real.sin (liouvilleDeltaOfBeta (liouvilleNormConst p) (p 1)
        (derivWithin p (Icc 0 1) 1) β) = 0 := by
  have hc_pos := liouvilleNormConst_pos hp_cont hp_pos
  have hp1 := hp_pos 1 (right_mem_Icc.mpr zero_le_one)
  rw [liouvilleSol_def, liouvilleSolDeriv_def, liouvilleCoordInv_pi hp_cont hp_pos]
  by_cases h0 : β = 0
  · subst h0; rw [liouvilleDeltaOfBeta_zero]; simp at hright ⊢; simp [hright]
  · rw [liouvilleDeltaOfBeta_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    exact liouville_bc_aux hc_pos hp1 ⟨hβ.1.lt_of_ne (Ne.symm h0), hβ.2⟩ hright

private lemma ncard_setOf_mem_Ioo_liouvilleSol_eq_zero {p u : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Icc 0 1)) (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x) :
    {ξ ∈ Ioo 0 Real.pi | liouvilleSol p u ξ = 0}.ncard =
      {x ∈ Ioo 0 1 | u x = 0}.ncard := by
  have hrc_pos := Real.sqrt_pos.mpr (div_pos Real.pi_pos (liouvilleNormConst_pos hp_cont hp_pos))
  refine Set.ncard_congr (fun ξ _ ↦ liouvilleCoordInv p ξ) ?_ ?_ ?_
  · intro ξ ⟨hξ, hsol⟩
    have hz_ioo := mapsTo_liouvilleCoordInv_Ioo hp_cont hp_pos hξ
    rw [liouvilleSol_def, mul_eq_zero] at hsol
    exact ⟨hz_ioo, hsol.resolve_left (mul_pos hrc_pos
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hp_pos _ (Ioo_subset_Icc_self hz_ioo))))).ne'⟩
  · intro ξ₁ ξ₂ h₁ h₂ heq
    have h1' := congrArg (liouvilleCoord p) heq
    rwa [liouvilleCoord_liouvilleCoordInv hp_cont hp_pos (Ioo_subset_Icc_self h₁.1),
      liouvilleCoord_liouvilleCoordInv hp_cont hp_pos (Ioo_subset_Icc_self h₂.1)] at h1'
  · intro x ⟨hx, hux⟩
    refine ⟨liouvilleCoord p x, ⟨mapsTo_liouvilleCoord_Ioo hp_cont hp_pos hx, ?_⟩,
      liouvilleCoordInv_liouvilleCoord hp_cont hp_pos (Ioo_subset_Icc_self hx)⟩
    rw [liouvilleSol_def,
      liouvilleCoordInv_liouvilleCoord hp_cont hp_pos (Ioo_subset_Icc_self hx), hux, mul_zero]

/-- **Liouville ODE equivalence**: if `(u, u')` solves `-u'' = lam * p * u` on `[0, 1]` with
separated boundary conditions `(α, β)`, then the continuously extended Liouville transform
`(y, y') = (liouvilleSol p u, liouvilleSolDeriv p u u')` agrees with
`TauCeti.liouvilleTransform (liouvilleCoordInv p) u` on `(0, π)`, solves
`-y'' + q y = ((c^2 / π^2) * lam) y` on `[0, π]`, satisfies separated boundary conditions
`(γ, δ)` with `γ = liouvilleGammaOfAlpha c (p 0) (derivWithin p (Icc 0 1) 0) α`,
`δ = liouvilleDeltaOfBeta c (p 1) (derivWithin p (Icc 0 1) 1) β`, and preserves nonvanishing and
the interior zero count. -/
theorem liouville_ode_transform {p u u' : ℝ → ℝ} {lam α β : ℝ}
    (hp_cont : ContDiffOn ℝ 2 p (Icc 0 1)) (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x)
    (hsol : ODE.IsWeightedSLSolOn p 0 lam 0 1 u u')
    (hbc : ODE.HasSeparatedBC u u' 0 1 α β)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi) :
    let c := liouvilleNormConst p
    let q := liouvilleTransformedPot p
    let γ := liouvilleGammaOfAlpha c (p 0) (derivWithin p (Icc 0 1) 0) α
    let δ := liouvilleDeltaOfBeta c (p 1) (derivWithin p (Icc 0 1) 1) β
    let y := liouvilleSol p u
    let y' := liouvilleSolDeriv p u u'
    EqOn y (TauCeti.liouvilleTransform (liouvilleCoordInv p) u) (Ioo 0 Real.pi) ∧
      ODE.IsWeightedSLSolOn 1 q ((c ^ 2 / Real.pi ^ 2) * lam) 0 Real.pi y y' ∧
      ODE.HasSeparatedBC y y' 0 Real.pi γ δ ∧
      {ξ ∈ Ioo 0 Real.pi | y ξ = 0}.ncard = {x ∈ Ioo 0 1 | u x = 0}.ncard ∧
      ((∃ ξ ∈ Icc 0 Real.pi, y ξ ≠ 0) ↔ (∃ x ∈ Icc 0 1, u x ≠ 0)) := by
  have hcont0 := hp_cont.continuousOn
  have hrc_pos := Real.sqrt_pos.mpr (div_pos Real.pi_pos (liouvilleNormConst_pos hcont0 hp_pos))
  refine ⟨liouvilleSol_eq_liouvilleTransform_on_Ioo hcont0 hp_pos,
    isWeightedSLSolOn_liouvilleSol hp_cont hp_pos hsol,
    ⟨liouville_left_bc hcont0 hp_pos hα hbc.1, liouville_right_bc hcont0 hp_pos hβ hbc.2⟩,
    ncard_setOf_mem_Ioo_liouvilleSol_eq_zero hcont0 hp_pos,
    ⟨fun ⟨ξ, hξ, hy⟩ ↦ ⟨liouvilleCoordInv p ξ, mapsTo_liouvilleCoordInv hcont0 hp_pos hξ,
        fun h0 ↦ hy (by rw [liouvilleSol_def, h0, mul_zero])⟩,
      fun ⟨x, hx, hu⟩ ↦ ⟨liouvilleCoord p x, mapsTo_liouvilleCoord hcont0 hp_pos hx, fun h0 ↦ by
        rw [liouvilleSol_def, liouvilleCoordInv_liouvilleCoord hcont0 hp_pos hx, mul_eq_zero] at h0
        exact hu (h0.resolve_left
          (mul_pos hrc_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hp_pos x hx)))).ne')⟩⟩⟩

/-- **Paper-normalized Liouville ODE equivalence**: scaling
`(liouvilleSol p u, liouvilleSolDeriv p u u')` by `(π^2 / c^2) / √(π / c)` recovers
`y(s) = (π^2 / c^2) p^{1/4}(x) u(x)` as written in the Appendix, solving the same homogeneous
Sturm–Liouville ODE and separated boundary conditions `(γ, δ)`. -/
theorem liouville_ode_transform_paper_norm {p u u' : ℝ → ℝ} {lam α β : ℝ}
    (hp_cont : ContDiffOn ℝ 2 p (Icc 0 1)) (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x)
    (hsol : ODE.IsWeightedSLSolOn p 0 lam 0 1 u u')
    (hbc : ODE.HasSeparatedBC u u' 0 1 α β)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi) :
    let c := liouvilleNormConst p
    let z := liouvilleCoordInv p
    let q := liouvilleTransformedPot p
    let γ := liouvilleGammaOfAlpha c (p 0) (derivWithin p (Icc 0 1) 0) α
    let δ := liouvilleDeltaOfBeta c (p 1) (derivWithin p (Icc 0 1) 1) β
    let scale := (Real.pi ^ 2 / c ^ 2) / Real.sqrt (Real.pi / c)
    let y := fun ξ ↦ (Real.pi ^ 2 / c ^ 2) * p (z ξ) ^ (1 / 4 : ℝ) * u (z ξ)
    let y' := fun ξ ↦ scale * liouvilleSolDeriv p u u' ξ
    ODE.IsWeightedSLSolOn 1 q ((c ^ 2 / Real.pi ^ 2) * lam) 0 Real.pi y y' ∧
      ODE.HasSeparatedBC y y' 0 Real.pi γ δ := by
  intro c z q γ δ scale y y'
  have hc_pos := liouvilleNormConst_pos hp_cont.continuousOn hp_pos
  have hrc_ne : Real.sqrt (Real.pi / c) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos Real.pi_pos hc_pos)).ne'
  have hy_eq : ∀ ξ ∈ Icc 0 Real.pi, y ξ = scale * liouvilleSol p u ξ := fun ξ hξ ↦ by
    have hpz_nn : 0 ≤ p (z ξ) :=
      (hp_pos _ (mapsTo_liouvilleCoordInv hp_cont.continuousOn hp_pos hξ)).le
    have hrpow : p (z ξ) ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt (p (z ξ))) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hpz_nn]; norm_num
    dsimp only [y, scale, c]
    rw [liouvilleSol_def, hrpow]
    dsimp only [z]
    field_simp [hrc_ne]
  have hy_eq_all : ∀ ξ, 0 ≤ p (z ξ) → y ξ = scale * liouvilleSol p u ξ := fun ξ hpz ↦ by
    have hrpow : p (z ξ) ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt (p (z ξ))) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hpz]; norm_num
    dsimp only [y, scale, c]
    rw [liouvilleSol_def, hrpow]
    dsimp only [z]
    field_simp [hrc_ne]
  have hpz_all : ∀ ξ ∈ Icc 0 Real.pi, 0 ≤ p (z ξ) := fun ξ hξ ↦
    (hp_pos _ (mapsTo_liouvilleCoordInv hp_cont.continuousOn hp_pos hξ)).le
  obtain ⟨_, hbase_sol, hbase_bc, _, _⟩ :=
    liouville_ode_transform hp_cont hp_pos hsol hbc hα hβ
  have hsol_y : ODE.IsWeightedSLSolOn 1 q ((c ^ 2 / Real.pi ^ 2) * lam) 0 Real.pi y y' := by
    refine ⟨Real.pi_pos.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
      integrableOn_liouvilleTransformedPot hp_cont hp_pos,
      (continuousOn_const.mul hbase_sol.continuousOn_left).congr fun ξ hξ ↦ hy_eq ξ hξ,
      continuousOn_const.mul hbase_sol.continuousOn_right, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
    · have hcongr : ∫ t in (0 : ℝ)..ξ, y' t = scale * ∫ t in (0 : ℝ)..ξ,
          liouvilleSolDeriv p u u' t := by
        simp only [y', intervalIntegral.integral_const_mul]
      rw [hcongr, hy_eq ξ hξ, hy_eq 0 (left_mem_Icc.mpr Real.pi_pos.le),
        hbase_sol.2.2.2.2.2.1 ξ hξ]
      ring
    · have hcongr : ∫ t in (0 : ℝ)..ξ, (q t - (c ^ 2 / Real.pi ^ 2) * lam * (1 : ℝ → ℝ) t) *
            y t =
          scale * ∫ t in (0 : ℝ)..ξ, (q t - (c ^ 2 / Real.pi ^ 2) * lam * (1 : ℝ → ℝ) t) *
            liouvilleSol p u t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hξ.1] at ht
        rw [hy_eq t ⟨ht.1, ht.2.trans hξ.2⟩]
        ring
      rw [hcongr]
      dsimp only [y']
      rw [hbase_sol.2.2.2.2.2.2 ξ hξ]
      ring
  have hbc_y : ODE.HasSeparatedBC y y' 0 Real.pi γ δ := by
    refine ⟨?_, ?_⟩
    · rw [hy_eq_all 0 (hpz_all 0 (left_mem_Icc.mpr Real.pi_pos.le))]
      dsimp only [y', γ, c]
      linear_combination scale * hbase_bc.1
    · rw [hy_eq_all Real.pi (hpz_all Real.pi (right_mem_Icc.mpr Real.pi_pos.le))]
      dsimp only [y', δ, c]
      linear_combination scale * hbase_bc.2
  exact ⟨hsol_y, hbc_y⟩

/-- **Eigenvalue relation `λ_n(p, α, β) = (π^2 / c^2) * μ_n(q, γ, δ)`** for
`p ∈ C^2[0, 1]`, `p > 0` on `[0, 1]`, `α ∈ (0, π]`, `β ∈ [0, π)`. -/
theorem stringEigenvalue_eq_pi_sq_div_c_sq_mul_slEigenvalue {p : ℝ → ℝ} {α β : ℝ} (n : ℕ)
    (hp_cont : ContDiffOn ℝ 2 p (Icc 0 1)) (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi) :
    stringEigenvalue p α β n =
      (Real.pi ^ 2 / liouvilleNormConst p ^ 2) *
        slEigenvalue (liouvilleTransformedPot p)
          (liouvilleGammaOfAlpha (liouvilleNormConst p) (p 0) (derivWithin p (Icc 0 1) 0) α)
          (liouvilleDeltaOfBeta (liouvilleNormConst p) (p 1) (derivWithin p (Icc 0 1) 1) β) n := by
  have hcont0 := hp_cont.continuousOn; have hc_pos := liouvilleNormConst_pos hcont0 hp_pos
  obtain ⟨c_p, hc_p, hp_lb⟩ := exists_pos_lower_bound_on_Icc hcont0 hp_pos
  have hp_int : IntegrableOn p (Icc 0 1) := hcont0.integrableOn_Icc
  obtain ⟨_, hy_sol, hy_bc, hy_ncard, hy_ne_iff⟩ := liouville_ode_transform hp_cont hp_pos
    (isWeightedSLSolOn_stringEigenfun (α := α) (β := β) (n := n) hp_int)
    (hasSeparatedBC_stringEigenfun (n := n) hp_int hc_p hp_lb hα hβ) hα hβ
  have hu_ne : ∃ x ∈ Icc (0 : ℝ) 1, stringEigenfun p α β n x ≠ 0 := by
    by_contra! hall
    have hnorm := setIntegral_weight_mul_stringEigenfun_sq (α := α) (β := β) (n := n)
      hp_int hc_p hp_lb
    have hzero : ∫ x in Icc (0 : ℝ) 1, p x * stringEigenfun p α β n x ^ 2 =
        ∫ _ in Icc (0 : ℝ) 1, (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by simp [hall x hx]
    rw [hzero, integral_zero] at hnorm
    linarith
  have hu_ncard : {x ∈ Ioo (0 : ℝ) 1 | stringEigenfun p α β n x = 0}.ncard = n := by
    simp only [stringEigenfun_def]
    exact ODE.ncard_setOf_mem_Ioo_slSeparatedEigenfun_eq_zero zero_lt_one hp_int integrableOn_zero
      hc_p hp_lb hα hβ
  rw [hu_ncard] at hy_ncard
  have heq_sl : (liouvilleNormConst p ^ 2 / Real.pi ^ 2) * stringEigenvalue p α β n =
      slEigenvalue (liouvilleTransformedPot p)
        (liouvilleGammaOfAlpha (liouvilleNormConst p) (p 0) (derivWithin p (Icc 0 1) 0) α)
        (liouvilleDeltaOfBeta (liouvilleNormConst p) (p 1) (derivWithin p (Icc 0 1) 1) β) n :=
    slEigenvalue_def .. ▸ (ODE.eq_slSeparatedEigenvalue_iff_exists_separated_ncard Real.pi_pos
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (integrableOn_liouvilleTransformedPot hp_cont hp_pos) zero_lt_one
      (Eventually.of_forall fun _ ↦ le_rfl)
      (liouvilleGammaOfAlpha_mem_Ioc _ _ _ α) (liouvilleDeltaOfBeta_mem_Ico _ _ _ β)).mpr
      ⟨_, _, hy_sol, hy_bc, hy_ne_iff.mpr hu_ne, hy_ncard⟩
  rw [← heq_sl]; field_simp [hc_pos.ne', Real.pi_pos.ne']

/-- Corollary of `stringEigenvalue_eq_pi_sq_div_c_sq_mul_slEigenvalue` when `p` is
differentiable at `0` and `1`, using `deriv p 0` and `deriv p 1`. -/
theorem stringEigenvalue_eq_pi_sq_div_c_sq_mul_slEigenvalue_of_differentiableAt
    {p : ℝ → ℝ} {α β : ℝ} (n : ℕ)
    (hp_cont : ContDiffOn ℝ 2 p (Icc 0 1)) (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x)
    (hp0_diff : DifferentiableAt ℝ p 0) (hp1_diff : DifferentiableAt ℝ p 1)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi) :
    stringEigenvalue p α β n =
      (Real.pi ^ 2 / liouvilleNormConst p ^ 2) *
        slEigenvalue (liouvilleTransformedPot p)
          (liouvilleGammaOfAlpha (liouvilleNormConst p) (p 0) (deriv p 0) α)
          (liouvilleDeltaOfBeta (liouvilleNormConst p) (p 1) (deriv p 1) β) n := by
  rw [← hp0_diff.hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one)),
    ← hp1_diff.hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))]
  exact stringEigenvalue_eq_pi_sq_div_c_sq_mul_slEigenvalue n hp_cont hp_pos hα hβ

/-- Corollary of `stringEigenvalue_eq_pi_sq_div_c_sq_mul_slEigenvalue` under global
`ContDiff ℝ 2 p`, using `deriv p 0` and `deriv p 1`. -/
theorem stringEigenvalue_eq_pi_sq_div_c_sq_mul_slEigenvalue_of_contDiff
    {p : ℝ → ℝ} {α β : ℝ} (n : ℕ)
    (hp_cont : ContDiff ℝ 2 p) (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x)
    (hα : α ∈ Ioc 0 Real.pi) (hβ : β ∈ Ico 0 Real.pi) :
    stringEigenvalue p α β n =
      (Real.pi ^ 2 / liouvilleNormConst p ^ 2) *
        slEigenvalue (liouvilleTransformedPot p)
          (liouvilleGammaOfAlpha (liouvilleNormConst p) (p 0) (deriv p 0) α)
          (liouvilleDeltaOfBeta (liouvilleNormConst p) (p 1) (deriv p 1) β) n :=
  stringEigenvalue_eq_pi_sq_div_c_sq_mul_slEigenvalue_of_differentiableAt n
    hp_cont.contDiffOn hp_pos
    (hp_cont.differentiable (by norm_num) 0) (hp_cont.differentiable (by norm_num) 1) hα hβ

/-- Dual eigenvalue relation indexed by `(γ, δ) ∈ Ioc 0 π × Ico 0 π`:
`stringEigenvalue p (liouvilleAlphaOfGamma c p₀ p₀' γ) (liouvilleBetaOfDelta c p₁ p₁' δ) n =`
`(π^2 / c^2) * slEigenvalue (liouvilleTransformedPot p) γ δ n`. -/
theorem stringEigenvalue_of_gamma_delta_eq_pi_sq_div_c_sq_mul_slEigenvalue
    {p : ℝ → ℝ} {γ δ : ℝ} (n : ℕ)
    (hp_cont : ContDiffOn ℝ 2 p (Icc 0 1)) (hp_pos : ∀ x ∈ Icc 0 1, 0 < p x)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    stringEigenvalue p
      (liouvilleAlphaOfGamma (liouvilleNormConst p) (p 0) (derivWithin p (Icc 0 1) 0) γ)
      (liouvilleBetaOfDelta (liouvilleNormConst p) (p 1) (derivWithin p (Icc 0 1) 1) δ) n =
      (Real.pi ^ 2 / liouvilleNormConst p ^ 2) *
        slEigenvalue (liouvilleTransformedPot p) γ δ n := by
  have hc_pos := liouvilleNormConst_pos hp_cont.continuousOn hp_pos
  have hmain := stringEigenvalue_eq_pi_sq_div_c_sq_mul_slEigenvalue n hp_cont hp_pos
    (liouvilleAlphaOfGamma_mem_Ioc (liouvilleNormConst p) (p 0) (derivWithin p (Icc 0 1) 0) γ)
    (liouvilleBetaOfDelta_mem_Ico (liouvilleNormConst p) (p 1) (derivWithin p (Icc 0 1) 1) δ)
  rwa [liouvilleGammaOfAlpha_liouvilleAlphaOfGamma hc_pos
      (hp_pos 0 (left_mem_Icc.mpr zero_le_one)) hγ,
    liouvilleDeltaOfBeta_liouvilleBetaOfDelta hc_pos
      (hp_pos 1 (right_mem_Icc.mpr zero_le_one)) hδ] at hmain

private lemma stringEigenvalue_one_aux {γ δ : ℝ} (n : ℕ)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    stringEigenvalue 1
        (liouvilleAlphaOfGamma 1 1 0 γ) (liouvilleBetaOfDelta 1 1 0 δ) n =
      Real.pi ^ 2 * slEigenvalue 0 γ δ n := by
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin (1 : ℝ → ℝ) (Icc 0 1) x = 0 := fun x hx ↦
    ((hasDerivAt_const x (1 : ℝ)).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  have hq : slEigenvalue (liouvilleTransformedPot 1) γ δ n = slEigenvalue 0 γ δ n := by
    rw [slEigenvalue_def, slEigenvalue_def]
    exact ODE.slSeparatedEigenvalue_congr_ae (w₁ := 1) (w₂ := 1)
      (q₁ := liouvilleTransformedPot 1) (q₂ := 0) (γ := γ) (δ := δ) (a := 0) (b := Real.pi)
      (n := n) EventuallyEq.rfl liouvilleTransformedPot_one_ae_eq_zero
  simpa [liouvilleNormConst_one, hd 0 (left_mem_Icc.mpr zero_le_one),
    hd 1 (right_mem_Icc.mpr zero_le_one), hq] using
    stringEigenvalue_of_gamma_delta_eq_pi_sq_div_c_sq_mul_slEigenvalue
      (p := (1 : ℝ → ℝ)) n contDiffOn_const (fun _ _ ↦ zero_lt_one) hγ hδ

/-- Specialization at `p ≡ 1` (`c = 1`, `q =ᵐ 0`):
`stringEigenvalue 1 (π/2 - arctan (π cos γ / sin γ)) (π/2 - arctan (π cos δ / sin δ)) n =`
`π^2 * slEigenvalue 0 γ δ n` for `γ, δ ∈ (0, π)`. -/
theorem stringEigenvalue_one_eq_pi_sq_mul_slEigenvalue {γ δ : ℝ} (n : ℕ)
    (hγ : γ ∈ Ioo 0 Real.pi) (hδ : δ ∈ Ioo 0 Real.pi) :
    stringEigenvalue 1 (Real.pi / 2 - Real.arctan (Real.pi * Real.cos γ / Real.sin γ))
        (Real.pi / 2 - Real.arctan (Real.pi * Real.cos δ / Real.sin δ)) n =
      Real.pi ^ 2 * slEigenvalue 0 γ δ n := by
  simpa [liouvilleAlphaOfGamma_def, liouvilleBetaOfDelta_def,
    ite_eq_right_iff.mpr fun hm ↦ absurd hm hγ.2.ne,
    ite_eq_right_iff.mpr fun hm ↦ absurd hm hδ.1.ne', mul_div_assoc] using
    stringEigenvalue_one_aux n (Ioo_subset_Ioc_self hγ) (Ioo_subset_Ico_self hδ)

/-- Specialization at `p ≡ 1` with left Dirichlet BC (`γ = π`, `δ ∈ (0, π)`):
`stringEigenvalue 1 π (π/2 - arctan (π cos δ / sin δ)) n = π^2 * slEigenvalue 0 π δ n`. -/
theorem stringEigenvalue_one_pi_eq_pi_sq_mul_slEigenvalue {δ : ℝ} (n : ℕ)
    (hδ : δ ∈ Ioo 0 Real.pi) :
    stringEigenvalue 1 Real.pi
        (Real.pi / 2 - Real.arctan (Real.pi * Real.cos δ / Real.sin δ)) n =
      Real.pi ^ 2 * slEigenvalue 0 Real.pi δ n := by
  simpa [liouvilleAlphaOfGamma_pi, liouvilleBetaOfDelta_def,
    ite_eq_right_iff.mpr fun hm ↦ absurd hm hδ.1.ne', mul_div_assoc] using
    stringEigenvalue_one_aux n ⟨Real.pi_pos, le_rfl⟩ (Ioo_subset_Ico_self hδ)

/-- Specialization at `p ≡ 1` with right Dirichlet BC (`γ ∈ (0, π)`, `δ = 0`):
`stringEigenvalue 1 (π/2 - arctan (π cos γ / sin γ)) 0 n = π^2 * slEigenvalue 0 γ 0 n`. -/
theorem stringEigenvalue_one_zero_eq_pi_sq_mul_slEigenvalue {γ : ℝ} (n : ℕ)
    (hγ : γ ∈ Ioo 0 Real.pi) :
    stringEigenvalue 1 (Real.pi / 2 - Real.arctan (Real.pi * Real.cos γ / Real.sin γ)) 0 n =
      Real.pi ^ 2 * slEigenvalue 0 γ 0 n := by
  simpa [liouvilleAlphaOfGamma_def, ite_eq_right_iff.mpr fun hm ↦ absurd hm hγ.2.ne,
    liouvilleBetaOfDelta_zero, mul_div_assoc] using
    stringEigenvalue_one_aux n (Ioo_subset_Ioc_self hγ) ⟨le_rfl, Real.pi_pos⟩

/-- Specialization at `p ≡ 1` with Dirichlet BCs (`γ = π`, `δ = 0`):
`stringEigenvalue 1 π 0 n = π^2 * slEigenvalue 0 π 0 n`. -/
theorem stringEigenvalue_one_dirichlet_eq_pi_sq_mul_slEigenvalue (n : ℕ) :
    stringEigenvalue 1 Real.pi 0 n = Real.pi ^ 2 * slEigenvalue 0 Real.pi 0 n := by
  simpa [liouvilleAlphaOfGamma_pi, liouvilleBetaOfDelta_zero] using
    stringEigenvalue_one_aux n ⟨Real.pi_pos, le_rfl⟩ ⟨le_rfl, Real.pi_pos⟩

end ODEAndSpectrum

end Papers.arxiv_2008_13035
