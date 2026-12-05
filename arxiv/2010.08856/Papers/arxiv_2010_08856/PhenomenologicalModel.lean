/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swapnil Yadav, Kazi Alam, K. A. Muttalib,
   Dong Wang, "Nonmonotonic confining potential and eigenvalue density transition for
   generalized random matrix model", arXiv:2010.08856 (v1), https://arxiv.org/abs/2010.08856v1,
   DOI: https://doi.org/10.1103/PhysRevE.103.042137. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_08856.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Model Potentials, Phenomenological 3D Disordered Conductor Model, and Conductance Bounds

Formalization of Sections 3--5 of Yadav--Alam--Muttalib--Wang (`arXiv:2010.08856v1`).

## Main declarations

* `linearPotential`, `quadraticPotential`, `claeysRomanoPotential`: confining potentials from
  Sections 3 and 4 (`V(x) = c x`, `V(x) = \alpha x^2`, `V(x) = x^2 - \rho x`), with exact
  nonmonotonicity and unique global minimum `-\rho^2 / 4` at `x = \rho / 2` for `0 < \rho`.
* `gammaCritical`, `phenomGamma`: phenomenological coupling `\Gamma(a, \gamma)` and critical
  threshold `e / (1 + e) \in (0, 1)`, including strict monotonicity on `(0, \gamma_c)` and
  limiting behavior at `0^+` and `\gamma_c^-`.
* `phenom3DJPD`, `phenomPotential`, `phenomModelPotential`, `phenomPotentialIntro`: 3D disordered
  conductor joint probability density (Eq. (5.1)) and single-particle potential (Eq. (5.2)),
  plus strict separation from the introductory formula on line 89.
* `hasDerivAt_phenomPotential`, `existsUnique_phenomPotential_globalMin`: exact derivative,
  asymptotic blowup at `0^+` and `+\infty`, and unique global minimum on `(0, \infty)` for any
  `\Gamma > 0`.
* `channelConductance_le_of_support_Ici`, `tendsto_conductanceKernel_atTop`,
  `channelConductance_ge_of_mass_Ioo`: insulating gap upper bounds and metallic near-origin peak
  lower bounds for `channelConductance` (Eq. (1.2)).

## Source correspondence (`betaensembles_version3.tex`, `arXiv:2010.08856v1`)

*  (lines 279, 352): `linearPotential`, `quadraticPotential`.
*  (lines 310, 370): `claeysRomanoPotential`,
  `claeysRomanoPotential_not_monotoneOn_Ici_zero`, `claeysRomanoPotential_not_antitoneOn_Ici_zero`.
*  (Eq. (5.1), lines 391--397): `phenom3DJPD`.
*  (Eq. (5.2), lines 404--417): `gammaCritical`, `phenomGamma`,
  `phenomPotential`, `phenomModelPotential`, `strictMonoOn_phenomGamma`,
  `tendsto_phenomGamma_critical`, `existsUnique_phenomPotential_globalMin`.
*  (Eq. (1.2), lines 76--79, 417--426): `channelConductance_le_of_support_Ici`,
  `tendsto_conductanceKernel_atTop`, `channelConductance_ge_of_mass_Ioo`.

## Formalization Notes

* Line 89 in Section 1 writes the potential as `\Gamma x - (1/2) \ln \sinh^2 \sqrt{x}`, whereas
  Eq. (5.2) (, line 405) writes `\Gamma x - (1/2) \ln(\sinh 2\sqrt{x})`. Theorem
  `phenomPotential_ne_intro` proves they disagree for every `\Gamma` and `x > 0`, differing by
  `(1/2) \ln(2 \coth \sqrt{x}) > 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2010_08856

/-! ### 1. Section 3 and Section 4 Model Potentials -/

/-- Linear single-particle confining potential `V(x) = c * x` (Section 3 takes `c = 2`). -/
def linearPotential (c x : ℝ) : ℝ := c * x

/-- Definitional expansion of `linearPotential`. -/
theorem linearPotential_def (c x : ℝ) : linearPotential c x = c * x := by rfl

/-- When `0 < c`, `linearPotential c` is strictly increasing on `ℝ`. -/
theorem strictMono_linearPotential {c : ℝ} (hc : 0 < c) : StrictMono (linearPotential c) := by
  intro _ _ hxy; simp only [linearPotential_def]; exact mul_lt_mul_of_pos_left hxy hc

/-- Quadratic confining potential `V(x) = α * x ^ 2` (Section 3 takes `α = 0.2`). -/
def quadraticPotential (α x : ℝ) : ℝ := α * x ^ 2

/-- Definitional expansion of `quadraticPotential`. -/
theorem quadraticPotential_def (α x : ℝ) : quadraticPotential α x = α * x ^ 2 := by rfl

/-- When `0 < α`, `quadraticPotential α` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_quadraticPotential {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (quadraticPotential α) (Set.Ici 0) := by
  intro x hx y _ hxy; simp only [quadraticPotential_def]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx (by norm_num)) hα

/-- Claeys--Romano nonmonotonic potential `V(x) = x ^ 2 - ρ * x` (Section 4 fixes `ρ = 2.35`). -/
def claeysRomanoPotential (ρ x : ℝ) : ℝ := x ^ 2 - ρ * x

/-- Definitional expansion of `claeysRomanoPotential`. -/
theorem claeysRomanoPotential_def (ρ x : ℝ) : claeysRomanoPotential ρ x = x ^ 2 - ρ * x := by rfl

/-- Completed-square representation of `claeysRomanoPotential`. -/
theorem claeysRomanoPotential_sq (ρ x : ℝ) :
    claeysRomanoPotential ρ x = (x - ρ / 2) ^ 2 - ρ ^ 2 / 4 := by
  rw [claeysRomanoPotential_def]; ring

/-- `claeysRomanoPotential ρ` is strictly decreasing on `(-∞, ρ / 2]`. -/
theorem strictAntiOn_claeysRomanoPotential (ρ : ℝ) :
    StrictAntiOn (claeysRomanoPotential ρ) (Set.Iic (ρ / 2)) := by
  intro x _ y hy hxy; rw [claeysRomanoPotential_sq, claeysRomanoPotential_sq]
  have hsq : (ρ / 2 - y) ^ 2 < (ρ / 2 - x) ^ 2 :=
    pow_lt_pow_left₀ (sub_lt_sub_left hxy (ρ / 2)) (sub_nonneg.mpr hy) (by norm_num)
  have h1 : (x - ρ / 2) ^ 2 = (ρ / 2 - x) ^ 2 := by ring
  have h2 : (y - ρ / 2) ^ 2 = (ρ / 2 - y) ^ 2 := by ring
  linarith

/-- `claeysRomanoPotential ρ` is strictly increasing on `[ρ / 2, ∞)`. -/
theorem strictMonoOn_claeysRomanoPotential (ρ : ℝ) :
    StrictMonoOn (claeysRomanoPotential ρ) (Set.Ici (ρ / 2)) := by
  intro x hx y _ hxy; rw [claeysRomanoPotential_sq, claeysRomanoPotential_sq]
  have hsq : (x - ρ / 2) ^ 2 < (y - ρ / 2) ^ 2 :=
    pow_lt_pow_left₀ (sub_lt_sub_right hxy (ρ / 2)) (sub_nonneg.mpr hx) (by norm_num)
  linarith

/-- Value of `claeysRomanoPotential ρ` at its vertex `ρ / 2`. -/
theorem claeysRomanoPotential_at_half (ρ : ℝ) :
    claeysRomanoPotential ρ (ρ / 2) = -ρ ^ 2 / 4 := by rw [claeysRomanoPotential_sq]; ring

/-- Global lower bound `-ρ ^ 2 / 4` for `claeysRomanoPotential ρ`. -/
theorem claeysRomanoPotential_min_le (ρ x : ℝ) : -ρ ^ 2 / 4 ≤ claeysRomanoPotential ρ x := by
  rw [claeysRomanoPotential_sq]; linarith [sq_nonneg (x - ρ / 2)]

/-- Strictness of the global minimum of `claeysRomanoPotential ρ` away from `ρ / 2`. -/
theorem claeysRomanoPotential_lt_of_ne (ρ : ℝ) {x : ℝ} (hx : x ≠ ρ / 2) :
    -ρ ^ 2 / 4 < claeysRomanoPotential ρ x := by
  rw [claeysRomanoPotential_sq]
  have hpos : 0 < (x - ρ / 2) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hx)
  linarith

/-- For `0 < ρ`, `claeysRomanoPotential ρ` is not monotone on `[0, ∞)`. -/
theorem claeysRomanoPotential_not_monotoneOn_Ici_zero {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ MonotoneOn (claeysRomanoPotential ρ) (Set.Ici 0) := by
  intro hmono
  have hle := hmono (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ ρ / 2)) (by linarith)
  rw [claeysRomanoPotential_at_half, claeysRomanoPotential_def] at hle; nlinarith

/-- For `0 < ρ`, `claeysRomanoPotential ρ` is not antitone on `[0, ∞)`. -/
theorem claeysRomanoPotential_not_antitoneOn_Ici_zero {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ AntitoneOn (claeysRomanoPotential ρ) (Set.Ici 0) := by
  intro hanti
  have hle := hanti (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ ρ / 2)) hρ.le (by linarith)
  rw [claeysRomanoPotential_at_half, claeysRomanoPotential_def] at hle; nlinarith

/-- Specialization to `ρ = 2.35`: the Section 4 potential is nonmonotonic on `[0, ∞)`. -/
theorem claeysRomanoPotential_sec4_nonmonotonic :
    ¬ MonotoneOn (claeysRomanoPotential (2.35 : ℝ)) (Set.Ici 0) ∧
      ¬ AntitoneOn (claeysRomanoPotential (2.35 : ℝ)) (Set.Ici 0) :=
  ⟨claeysRomanoPotential_not_monotoneOn_Ici_zero (by norm_num),
    claeysRomanoPotential_not_antitoneOn_Ici_zero (by norm_num)⟩

/-! ### 2. Section 5 Phenomenological Coupling `Γ(γ)` and Threshold `e / (1 + e)` -/

/-- Critical interaction parameter `γ_c = e / (1 + e)` where `phenomGamma a γ` blows up. -/
def gammaCritical : ℝ := Real.exp 1 / (1 + Real.exp 1)

/-- Definitional expansion of `gammaCritical`. -/
theorem gammaCritical_def : gammaCritical = Real.exp 1 / (1 + Real.exp 1) := by rfl

/-- `gammaCritical` is strictly positive. -/
theorem gammaCritical_pos : 0 < gammaCritical := by rw [gammaCritical_def]; positivity

/-- `gammaCritical` is strictly less than `1`. -/
theorem gammaCritical_lt_one : gammaCritical < 1 := by
  rw [gammaCritical_def, div_lt_one (by positivity)]; linarith

/-- Explicit numerical localization `0.73105 < gammaCritical < 0.73106` (Section 5, line 420). -/
theorem gammaCritical_bounds :
    (73105 : ℝ) / 100000 < gammaCritical ∧ gammaCritical < (73106 : ℝ) / 100000 := by
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  rw [gammaCritical_def]
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- Phenomenological coupling `Γ(a, γ) = a * γ / (1 + ln ((1 - γ) / γ))`. -/
def phenomGamma (a γ : ℝ) : ℝ := a * γ / (1 + Real.log ((1 - γ) / γ))

/-- Definitional expansion of `phenomGamma`. -/
theorem phenomGamma_def (a γ : ℝ) :
    phenomGamma a γ = a * γ / (1 + Real.log ((1 - γ) / γ)) := by rfl

/-- For `γ ∈ (0, 1)`, `1 + ln ((1 - γ) / γ) = 0` iff `γ = gammaCritical`. -/
theorem one_add_log_eq_zero_iff {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    1 + Real.log ((1 - γ) / γ) = 0 ↔ γ = gammaCritical := by
  have hpos : 0 < (1 - γ) / γ := div_pos (sub_pos.mpr hγ.2) hγ.1
  have h1 : 1 + Real.log ((1 - γ) / γ) = 0 ↔ Real.log ((1 - γ) / γ) = -1 := by
    constructor <;> intro h <;> linarith
  have h2 : Real.log ((1 - γ) / γ) = -1 ↔ (1 - γ) / γ = Real.exp (-1) :=
    ⟨fun h ↦ by rw [← h, Real.exp_log hpos], fun h ↦ by rw [h, Real.log_exp]⟩
  rw [h1, h2, Real.exp_neg, gammaCritical_def]
  have hγ0 : γ ≠ 0 := hγ.1.ne'
  have hexp0 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hden : 1 + Real.exp 1 ≠ 0 := by positivity
  constructor
  · intro h
    have hmul : (1 - γ) * Real.exp 1 = γ := by
      calc (1 - γ) * Real.exp 1 = ((1 - γ) / γ) * Real.exp 1 * γ := by field_simp
      _ = (Real.exp 1)⁻¹ * Real.exp 1 * γ := by rw [h]
      _ = γ := by field_simp
    exact (eq_div_iff hden).mpr (by linarith)
  · intro h
    have hmul : γ * (1 + Real.exp 1) = Real.exp 1 := (eq_div_iff hden).mp h
    field_simp; linarith

/-- For `γ ∈ (0, 1)`, `1 + ln ((1 - γ) / γ) > 0` iff `γ < gammaCritical`. -/
theorem one_add_log_pos_iff {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    0 < 1 + Real.log ((1 - γ) / γ) ↔ γ < gammaCritical := by
  have hpos : 0 < (1 - γ) / γ := div_pos (sub_pos.mpr hγ.2) hγ.1
  have h1 : 0 < 1 + Real.log ((1 - γ) / γ) ↔ -1 < Real.log ((1 - γ) / γ) := by
    constructor <;> intro h <;> linarith
  have h2 : -1 < Real.log ((1 - γ) / γ) ↔ Real.exp (-1) < (1 - γ) / γ := by
    rw [← Real.log_exp (-1), Real.log_lt_log_iff (Real.exp_pos _) hpos, Real.log_exp]
  rw [h1, h2, Real.exp_neg, gammaCritical_def, inv_eq_one_div,
    div_lt_div_iff₀ (Real.exp_pos 1) hγ.1, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- When `0 < a` and `γ ∈ (0, gammaCritical)`, `phenomGamma a γ` is strictly positive. -/
theorem phenomGamma_pos {a γ : ℝ} (ha : 0 < a) (hγ : γ ∈ Set.Ioo 0 gammaCritical) :
    0 < phenomGamma a γ := by
  have hden := (one_add_log_pos_iff ⟨hγ.1, hγ.2.trans gammaCritical_lt_one⟩).mpr hγ.2
  rw [phenomGamma_def]; exact div_pos (mul_pos ha hγ.1) hden

/-- Derivative of `phenomGamma a` on `(0, gammaCritical)`. -/
theorem hasDerivAt_phenomGamma (a : ℝ) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 gammaCritical) :
    HasDerivAt (phenomGamma a)
      (a * (1 + Real.log ((1 - γ) / γ) + 1 / (1 - γ)) / (1 + Real.log ((1 - γ) / γ)) ^ 2) γ := by
  have hγ01 : γ ∈ Set.Ioo 0 1 := ⟨hγ.1, hγ.2.trans gammaCritical_lt_one⟩
  have hden := (one_add_log_pos_iff hγ01).mpr hγ.2
  have hsub : 0 < 1 - γ := sub_pos.mpr hγ01.2
  have hnum : HasDerivAt (fun t : ℝ ↦ a * t) a γ := by simpa using (hasDerivAt_id γ).const_mul a
  have hq : HasDerivAt (fun t : ℝ ↦ (1 - t) / t) ((-1 * γ - (1 - γ) * 1) / γ ^ 2) γ :=
    ((hasDerivAt_id γ).const_sub 1).div (hasDerivAt_id γ) hγ.1.ne'
  have hlog := (hq.log (div_pos hsub hγ.1).ne').const_add 1
  have heq : phenomGamma a = fun t ↦ a * t / (1 + Real.log ((1 - t) / t)) :=
    funext (phenomGamma_def a)
  rw [heq]; convert hnum.div hlog hden.ne' using 1
  have hγ0 : γ ≠ 0 := hγ.1.ne'
  have hsub0 : 1 - γ ≠ 0 := hsub.ne'
  have hden0 : 1 + Real.log ((1 - γ) / γ) ≠ 0 := hden.ne'
  field_simp; ring

/-- When `0 < a`, `phenomGamma a` is strictly increasing on `(0, gammaCritical)`. -/
theorem strictMonoOn_phenomGamma {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (phenomGamma a) (Set.Ioo 0 gammaCritical) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 gammaCritical)
    (fun γ hγ ↦ (hasDerivAt_phenomGamma a hγ).continuousAt.continuousWithinAt) fun γ hγ ↦ ?_
  rw [interior_Ioo] at hγ; rw [(hasDerivAt_phenomGamma a hγ).deriv]
  have hγ01 : γ ∈ Set.Ioo 0 1 := ⟨hγ.1, hγ.2.trans gammaCritical_lt_one⟩
  have hden := (one_add_log_pos_iff hγ01).mpr hγ.2
  have hsub : 0 < 1 - γ := sub_pos.mpr hγ01.2
  positivity

/-- As `γ → 0⁺`, `phenomGamma a γ → 0`. -/
theorem tendsto_phenomGamma_zero (a : ℝ) : Tendsto (phenomGamma a) (𝓝[>] 0) (𝓝 0) := by
  have heq : phenomGamma a = fun γ ↦ (a * γ) * (1 + Real.log ((1 - γ) / γ))⁻¹ := by
    ext γ; rw [phenomGamma_def, div_eq_mul_inv]
  rw [heq]
  have hmul : Tendsto (fun γ : ℝ ↦ a * γ) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun γ : ℝ ↦ a * γ) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun γ : ℝ ↦ 1 - γ) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun γ : ℝ ↦ 1 - γ) 0 :=
      (continuous_const.sub continuous_id).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun γ : ℝ ↦ (1 - γ) / γ) (𝓝[>] 0) Filter.atTop := by
    simpa [div_eq_mul_inv] using h1.pos_mul_atTop zero_lt_one tendsto_inv_nhdsGT_zero
  have hinv := tendsto_inv_atTop_zero.comp
    (Filter.tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp hq))
  simpa using hmul.mul hinv

/-- When `0 < a`, `phenomGamma a γ → +∞` as `γ → gammaCritical⁻`. -/
theorem tendsto_phenomGamma_critical {a : ℝ} (ha : 0 < a) :
    Tendsto (phenomGamma a) (𝓝[<] gammaCritical) Filter.atTop := by
  have heq : phenomGamma a = fun γ ↦ (a * γ) * (1 + Real.log ((1 - γ) / γ))⁻¹ := by
    ext γ; rw [phenomGamma_def, div_eq_mul_inv]
  rw [heq]
  have hmul : Tendsto (fun γ : ℝ ↦ a * γ) (𝓝[<] gammaCritical) (𝓝 (a * gammaCritical)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hden_nhds : Tendsto (fun γ : ℝ ↦ 1 + Real.log ((1 - γ) / γ))
      (𝓝[<] gammaCritical) (𝓝 0) := by
    have hq0 : (1 - gammaCritical) / gammaCritical ≠ 0 :=
      (div_pos (sub_pos.mpr gammaCritical_lt_one) gammaCritical_pos).ne'
    have hc : ContinuousAt (fun γ : ℝ ↦ 1 + Real.log ((1 - γ) / γ)) gammaCritical :=
      continuousAt_const.add (((continuousAt_const.sub continuousAt_id).div
        continuousAt_id gammaCritical_pos.ne').log hq0)
    have hval := (one_add_log_eq_zero_iff ⟨gammaCritical_pos, gammaCritical_lt_one⟩).mpr rfl
    simpa [hval] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hden_pos : ∀ᶠ γ in 𝓝[<] gammaCritical, 0 < 1 + Real.log ((1 - γ) / γ) := by
    filter_upwards [Ioo_mem_nhdsLT gammaCritical_pos] with γ hγ
    exact (one_add_log_pos_iff ⟨hγ.1, hγ.2.trans gammaCritical_lt_one⟩).mpr hγ.2
  exact hmul.pos_mul_atTop (mul_pos ha gammaCritical_pos) (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_nhds hden_pos))

/-! ### 3. Section 5 Phenomenological Model Potential and Introduction Discrepancy -/

/-- Unnormalized joint probability density of the 3D disordered-conductor phenomenological model
with interaction `s(x) = sinh ^ 2 (√x)`. -/
def phenom3DJPD (N : ℕ) (V : ℝ → ℝ → ℝ) (γ : ℝ) (x : Fin N → ℝ) : ℝ :=
  (∏ i : Fin N, gammaEnsembleWeight N (fun t ↦ V t γ) (x i)) *
    ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
      |x i - x j| * |(Real.sinh (Real.sqrt (x i))) ^ 2 - (Real.sinh (Real.sqrt (x j))) ^ 2| ^ γ

/-- Definitional expansion of `phenom3DJPD`. -/
theorem phenom3DJPD_def (N : ℕ) (V : ℝ → ℝ → ℝ) (γ : ℝ) (x : Fin N → ℝ) :
    phenom3DJPD N V γ x =
      (∏ i : Fin N, gammaEnsembleWeight N (fun t ↦ V t γ) (x i)) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
          |x i - x j| *
            |(Real.sinh (Real.sqrt (x i))) ^ 2 - (Real.sinh (Real.sqrt (x j))) ^ 2| ^ γ := by rfl

/-- Phenomenological single-particle potential `V(x, Γ) = Γ * x - (1 / 2) * ln (sinh (2 * √x))`. -/
def phenomPotential (Γ x : ℝ) : ℝ := Γ * x - (1 / 2) * Real.log (Real.sinh (2 * Real.sqrt x))

/-- Definitional expansion of `phenomPotential`. -/
theorem phenomPotential_def (Γ x : ℝ) :
    phenomPotential Γ x = Γ * x - (1 / 2) * Real.log (Real.sinh (2 * Real.sqrt x)) := by rfl

/-- Phenomenological single-particle potential evaluated at coupling `phenomGamma a γ`. -/
def phenomModelPotential (a γ x : ℝ) : ℝ := phenomPotential (phenomGamma a γ) x

/-- Definitional expansion of `phenomModelPotential`. -/
theorem phenomModelPotential_def (a γ x : ℝ) :
    phenomModelPotential a γ x = phenomPotential (phenomGamma a γ) x := by rfl

/-- Variant phenomenological potential `Γ * x - (1 / 2) * ln ((sinh √x) ^ 2)` appearing in the
introduction of the source. -/
def phenomPotentialIntro (Γ x : ℝ) : ℝ :=
  Γ * x - (1 / 2) * Real.log ((Real.sinh (Real.sqrt x)) ^ 2)

/-- Definitional expansion of `phenomPotentialIntro`. -/
theorem phenomPotentialIntro_def (Γ x : ℝ) :
    phenomPotentialIntro Γ x = Γ * x - (1 / 2) * Real.log ((Real.sinh (Real.sqrt x)) ^ 2) := by
  rfl

/-- Exact discrepancy between `phenomPotentialIntro` and `phenomPotential` for `0 < x`. -/
theorem phenomPotentialIntro_sub_phenomPotential (Γ : ℝ) {x : ℝ} (hx : 0 < x) :
    phenomPotentialIntro Γ x - phenomPotential Γ x =
      (1 / 2) * Real.log (2 * Real.cosh (Real.sqrt x) / Real.sinh (Real.sqrt x)) := by
  have hs : 0 < Real.sinh (Real.sqrt x) := Real.sinh_pos_iff.mpr (Real.sqrt_pos.mpr hx)
  have hc : 0 < Real.cosh (Real.sqrt x) := Real.cosh_pos _
  have hrat : Real.sinh (2 * Real.sqrt x) =
      (Real.sinh (Real.sqrt x)) ^ 2 * (2 * Real.cosh (Real.sqrt x) / Real.sinh (Real.sqrt x)) := by
    rw [Real.sinh_two_mul]; field_simp [hs.ne']
  rw [phenomPotentialIntro_def, phenomPotential_def, hrat,
    Real.log_mul (pow_pos hs 2).ne' (by positivity)]
  ring

/-- For any `Γ` and `0 < x`, `phenomPotential Γ x < phenomPotentialIntro Γ x`. -/
theorem phenomPotential_lt_intro (Γ : ℝ) {x : ℝ} (hx : 0 < x) :
    phenomPotential Γ x < phenomPotentialIntro Γ x := by
  have hs : 0 < Real.sinh (Real.sqrt x) := Real.sinh_pos_iff.mpr (Real.sqrt_pos.mpr hx)
  have hsc : Real.sinh (Real.sqrt x) < Real.cosh (Real.sqrt x) := by
    linarith [Real.cosh_sub_sinh (Real.sqrt x), Real.exp_pos (-Real.sqrt x)]
  have hgt : 1 < 2 * Real.cosh (Real.sqrt x) / Real.sinh (Real.sqrt x) := by
    rw [one_lt_div hs]; linarith
  linarith [phenomPotentialIntro_sub_phenomPotential Γ hx, Real.log_pos hgt]

/-- For any `Γ` and `0 < x`, `phenomPotential Γ x ≠ phenomPotentialIntro Γ x`. -/
theorem phenomPotential_ne_intro (Γ : ℝ) {x : ℝ} (hx : 0 < x) :
    phenomPotential Γ x ≠ phenomPotentialIntro Γ x :=
  (phenomPotential_lt_intro Γ hx).ne

/-! ### 4. Calculus, Asymptotics, and Nonmonotonicity of `phenomPotential` -/

/-- Exact derivative of `phenomPotential Γ` at `x > 0`. -/
theorem hasDerivAt_phenomPotential (Γ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (phenomPotential Γ)
      (Γ - Real.cosh (2 * Real.sqrt x) / (2 * Real.sqrt x * Real.sinh (2 * Real.sqrt x))) x := by
  have hsq : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have h2sq : 0 < 2 * Real.sqrt x := by positivity
  have hsh : Real.sinh (2 * Real.sqrt x) ≠ 0 := (Real.sinh_pos_iff.mpr h2sq).ne'
  have hlog := (((Real.hasDerivAt_sqrt hx.ne').const_mul 2).sinh).log hsh
  have hlin : HasDerivAt (fun t : ℝ ↦ Γ * t) Γ x := by simpa using (hasDerivAt_id x).const_mul Γ
  have heq : phenomPotential Γ = fun t ↦ Γ * t - (1 / 2) * Real.log (Real.sinh (2 * Real.sqrt t)) :=
    funext (phenomPotential_def Γ)
  rw [heq]; convert hlin.sub (hlog.const_mul (1 / 2)) using 1; field_simp

/-- As `x → 0⁺`, `phenomPotential Γ x → +∞` due to the logarithmic singularity at the origin. -/
theorem tendsto_phenomPotential_nhdsGT_zero (Γ : ℝ) :
    Tendsto (phenomPotential Γ) (𝓝[>] 0) Filter.atTop := by
  have heq : phenomPotential Γ =
      fun x ↦ Γ * x + (1 / 2) * (-Real.log (Real.sinh (2 * Real.sqrt x))) := by
    ext x; rw [phenomPotential_def]; ring
  rw [heq]
  have hlin : Tendsto (fun x : ℝ ↦ Γ * x) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ Γ * x) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsinh : Tendsto Real.sinh (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (Real.continuous_sinh.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu; exact Real.sinh_pos_iff.mpr hu
  have h2sq : Tendsto (fun x : ℝ ↦ 2 * Real.sqrt x) (𝓝[>] 0) (𝓝[>] 0) :=
    Real.tendsto_mul_sqrt_nhdsGT_zero (c := 2) (by norm_num)
  have hlog := Filter.tendsto_neg_atBot_atTop.comp
    ((Real.tendsto_log_nhdsGT_zero.comp hsinh).comp h2sq)
  exact Filter.Tendsto.add_atTop hlin (Filter.Tendsto.const_mul_atTop (by norm_num) hlog)

/-- When `0 < Γ`, `phenomPotential Γ x → +∞` as `x → +∞`. -/
theorem tendsto_phenomPotential_atTop {Γ : ℝ} (hΓ : 0 < Γ) :
    Tendsto (phenomPotential Γ) Filter.atTop Filter.atTop := by
  have hlow : ∀ᶠ x in Filter.atTop, Γ * x - Real.sqrt x ≤ phenomPotential Γ x := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    have hsh_pos : 0 < Real.sinh (2 * Real.sqrt x) := Real.sinh_pos_iff.mpr (by positivity)
    have hsh_lt : Real.sinh (2 * Real.sqrt x) < Real.exp (2 * Real.sqrt x) := by
      linarith [Real.exp_sub_sinh (2 * Real.sqrt x), Real.cosh_pos (2 * Real.sqrt x)]
    have hlog_lt : Real.log (Real.sinh (2 * Real.sqrt x)) < 2 * Real.sqrt x := by
      simpa [Real.log_exp] using Real.log_lt_log hsh_pos hsh_lt
    rw [phenomPotential_def]; linarith
  have hsqrt := Real.tendsto_sqrt_atTop
  have hfac : Tendsto (fun x : ℝ ↦ Γ * Real.sqrt x - 1) Filter.atTop Filter.atTop := by
    simpa [sub_eq_add_neg] using
      (Filter.Tendsto.const_mul_atTop hΓ hsqrt).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  have hlim : Tendsto (fun x : ℝ ↦ Γ * x - Real.sqrt x) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (hsqrt.atTop_mul_atTop₀ hfac)
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx; nlinarith [Real.mul_self_sqrt hx]
  exact Filter.tendsto_atTop_mono' Filter.atTop hlow hlim

/-- Derivative of `u ↦ cosh u / (u * sinh u)` on `(0, ∞)`. -/
private theorem hasDerivAt_cosh_div_mul_sinh {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t : ℝ ↦ Real.cosh t / (t * Real.sinh t))
      (-(u + Real.cosh u * Real.sinh u) / (u * Real.sinh u) ^ 2) u := by
  have hmul_ne : u * Real.sinh u ≠ 0 := mul_ne_zero hu.ne' (Real.sinh_pos_iff.mpr hu).ne'
  have hden : HasDerivAt (fun t : ℝ ↦ t * Real.sinh t) (1 * Real.sinh u + u * Real.cosh u) u :=
    (hasDerivAt_id u).mul (Real.hasDerivAt_sinh u)
  convert (Real.hasDerivAt_cosh u).div hden hmul_ne using 1
  congr 1
  have hsq : Real.sinh u ^ 2 - Real.cosh u ^ 2 = -1 := by linarith [Real.cosh_sq_sub_sinh_sq u]
  linear_combination -u * hsq

/-- `u ↦ cosh u / (u * sinh u)` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_cosh_div_mul_sinh :
    StrictAntiOn (fun u : ℝ ↦ Real.cosh u / (u * Real.sinh u)) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun u hu ↦ (hasDerivAt_cosh_div_mul_sinh hu).continuousAt.continuousWithinAt) fun u hu ↦ ?_
  rw [interior_Ioi] at hu; rw [(hasDerivAt_cosh_div_mul_sinh hu).deriv]
  have hu' : 0 < u := hu
  have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu'
  have hch : 0 < Real.cosh u := Real.cosh_pos u
  exact div_neg_of_neg_of_pos (by linarith [mul_pos hch hsh]) (sq_pos_of_pos (mul_pos hu' hsh))

/-- As `u → 0⁺`, `cosh u / (u * sinh u) → +∞`. -/
theorem tendsto_cosh_div_mul_sinh_zero :
    Tendsto (fun u : ℝ ↦ Real.cosh u / (u * Real.sinh u)) (𝓝[>] 0) Filter.atTop := by
  have heq : (fun u : ℝ ↦ Real.cosh u / (u * Real.sinh u)) =
      fun u ↦ Real.cosh u * (u * Real.sinh u)⁻¹ := by ext u; rw [div_eq_mul_inv]
  rw [heq]
  have hnum : Tendsto Real.cosh (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_cosh.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hden_nhds : Tendsto (fun u : ℝ ↦ u * Real.sinh u) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ ↦ u * Real.sinh u) 0 :=
      continuousAt_id.mul Real.continuous_sinh.continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hden_pos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u * Real.sinh u := by
    filter_upwards [self_mem_nhdsWithin] with u hu; exact mul_pos hu (Real.sinh_pos_iff.mpr hu)
  exact hnum.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_nhds hden_pos))

/-- As `u → +∞`, `cosh u / (u * sinh u) → 0`. -/
theorem tendsto_cosh_div_mul_sinh_atTop :
    Tendsto (fun u : ℝ ↦ Real.cosh u / (u * Real.sinh u)) Filter.atTop (𝓝 0) := by
  have hnonneg : ∀ᶠ u in Filter.atTop, 0 ≤ Real.cosh u / (u * Real.sinh u) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
    exact div_nonneg (Real.cosh_pos u).le (mul_pos hu (Real.sinh_pos_iff.mpr hu)).le
  have hupper : ∀ᶠ u in Filter.atTop,
      Real.cosh u / (u * Real.sinh u) ≤ (1 + (Real.sinh 1)⁻¹) * u⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_pos : 0 < u := by linarith
    have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
    have hsu_pos : 0 < Real.sinh u := lt_of_lt_of_le hs1 (Real.sinh_le_sinh.mpr hu)
    have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hch : Real.cosh u = Real.sinh u + Real.exp (-u) := by linarith [Real.cosh_sub_sinh u]
    calc Real.cosh u / (u * Real.sinh u)
        = 1 * u⁻¹ + Real.exp (-u) / Real.sinh u * u⁻¹ := by
          rw [hch]; field_simp [hu_pos.ne', hsu_pos.ne']
      _ ≤ 1 * u⁻¹ + 1 / Real.sinh 1 * u⁻¹ := by gcongr; exact Real.sinh_le_sinh.mpr hu
      _ = (1 + (Real.sinh 1)⁻¹) * u⁻¹ := by ring
  have hlim : Tendsto (fun u : ℝ ↦ (1 + (Real.sinh 1)⁻¹) * u⁻¹) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 1 + (Real.sinh 1)⁻¹)).mul
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hnonneg hupper

/-- The derivative correction `x ↦ cosh(2√x) / (2√x * sinh(2√x))` is strictly decreasing on
`(0, ∞)`. -/
private theorem strictAntiOn_phenomRatio :
    StrictAntiOn
      (fun x : ℝ ↦ Real.cosh (2 * Real.sqrt x) / (2 * Real.sqrt x * Real.sinh (2 * Real.sqrt x)))
      (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hsq : 2 * Real.sqrt x < 2 * Real.sqrt y := by linarith [Real.sqrt_lt_sqrt (le_of_lt hx) hxy]
  exact strictAntiOn_cosh_div_mul_sinh
    (mul_pos zero_lt_two (Real.sqrt_pos.mpr hx))
    (mul_pos zero_lt_two (Real.sqrt_pos.mpr hy)) hsq

/-- For any `Γ > 0`, there exists a unique critical point `x₀ > 0` of `phenomPotential Γ`. -/
theorem existsUnique_phenomPotential_crit {Γ : ℝ} (hΓ : 0 < Γ) :
    ∃! x₀ ∈ Set.Ioi (0 : ℝ),
      Real.cosh (2 * Real.sqrt x₀) / (2 * Real.sqrt x₀ * Real.sinh (2 * Real.sqrt x₀)) = Γ := by
  let ψ : ℝ → ℝ :=
    fun x ↦ Real.cosh (2 * Real.sqrt x) / (2 * Real.sqrt x * Real.sinh (2 * Real.sqrt x))
  have hψ_zero : Tendsto ψ (𝓝[>] 0) Filter.atTop :=
    tendsto_cosh_div_mul_sinh_zero.comp (Real.tendsto_mul_sqrt_nhdsGT_zero (c := 2) (by norm_num))
  have hψ_top : Tendsto ψ Filter.atTop (𝓝 0) :=
    tendsto_cosh_div_mul_sinh_atTop.comp
      (Filter.Tendsto.const_mul_atTop (by norm_num) Real.tendsto_sqrt_atTop)
  obtain ⟨a, ha_gt, ha_pos⟩ :=
    ((hψ_zero.eventually (Filter.eventually_gt_atTop Γ)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb_lt, hab⟩ :=
    ((hψ_top.eventually (Iio_mem_nhds hΓ)).and (Filter.eventually_ge_atTop a)).exists
  have hcont : ContinuousOn ψ (Set.Icc a b) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have h2x_pos : 0 < 2 * Real.sqrt x := by positivity
    have hdiv_ne : 2 * Real.sqrt x * Real.sinh (2 * Real.sqrt x) ≠ 0 :=
      mul_ne_zero h2x_pos.ne' (Real.sinh_pos_iff.mpr h2x_pos).ne'
    have h2s : ContinuousAt (fun t : ℝ ↦ 2 * Real.sqrt t) x :=
      continuousAt_const.mul Real.continuous_sqrt.continuousAt
    exact ((Real.continuous_cosh.continuousAt.comp h2s).div
      (h2s.mul (Real.continuous_sinh.continuousAt.comp h2s)) hdiv_ne).continuousWithinAt
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' hab hcont ⟨hb_lt.le, ha_gt.le⟩
  refine ⟨x₀, ⟨lt_of_lt_of_le ha_pos hx₀_mem.1, hx₀_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
  exact strictAntiOn_phenomRatio.injOn hy_pos (lt_of_lt_of_le ha_pos hx₀_mem.1)
    (hy_eq.trans hx₀_eq.symm)

/-- At a positive critical point `x₀`, `phenomPotential Γ` is strictly decreasing on `(0, x₀]`. -/
theorem phenomPotential_strictAntiOn_of_crit {Γ x₀ : ℝ} (hx₀ : 0 < x₀)
    (hcrit :
      Real.cosh (2 * Real.sqrt x₀) / (2 * Real.sqrt x₀ * Real.sinh (2 * Real.sqrt x₀)) = Γ) :
    StrictAntiOn (phenomPotential Γ) (Set.Ioc 0 x₀) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 x₀)
    (fun x hx ↦ (hasDerivAt_phenomPotential Γ hx.1).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioc] at hx; rw [(hasDerivAt_phenomPotential Γ hx.1).deriv, ← hcrit]
  linarith [strictAntiOn_phenomRatio hx.1 hx₀ hx.2]

/-- At a positive critical point `x₀`, `phenomPotential Γ` is strictly increasing on `[x₀, ∞)`. -/
theorem phenomPotential_strictMonoOn_of_crit {Γ x₀ : ℝ} (hx₀ : 0 < x₀)
    (hcrit :
      Real.cosh (2 * Real.sqrt x₀) / (2 * Real.sqrt x₀ * Real.sinh (2 * Real.sqrt x₀)) = Γ) :
    StrictMonoOn (phenomPotential Γ) (Set.Ici x₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici x₀)
    (fun x hx ↦ (hasDerivAt_phenomPotential Γ
      (lt_of_lt_of_le hx₀ hx)).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ici] at hx; rw [(hasDerivAt_phenomPotential Γ (hx₀.trans hx)).deriv, ← hcrit]
  linarith [strictAntiOn_phenomRatio hx₀ (hx₀.trans hx) hx]

/-- For any `Γ > 0`, `phenomPotential Γ` attains a unique global minimum on `(0, ∞)` where it
transitions from strictly decreasing on `(0, x₀]` to strictly increasing on `[x₀, ∞)`. -/
theorem existsUnique_phenomPotential_globalMin {Γ : ℝ} (hΓ : 0 < Γ) :
    ∃! x₀ ∈ Set.Ioi (0 : ℝ),
      (StrictAntiOn (phenomPotential Γ) (Set.Ioc 0 x₀) ∧
        StrictMonoOn (phenomPotential Γ) (Set.Ici x₀)) ∧
      ∀ x ∈ Set.Ioi (0 : ℝ), x ≠ x₀ → phenomPotential Γ x₀ < phenomPotential Γ x := by
  obtain ⟨x₀, ⟨hx₀, hcrit⟩, _⟩ := existsUnique_phenomPotential_crit hΓ
  have hanti := phenomPotential_strictAntiOn_of_crit hx₀ hcrit
  have hmono := phenomPotential_strictMonoOn_of_crit hx₀ hcrit
  refine ⟨x₀, ⟨hx₀, ⟨hanti, hmono⟩, fun x hx hne ↦ ?_⟩, fun y ⟨hy, _, hymin⟩ ↦ ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hanti ⟨hx, hlt.le⟩ ⟨hx₀, le_rfl⟩ hlt
    · exact hmono le_rfl hgt.le hgt
  · by_contra hne
    have h1 := hymin x₀ hx₀ (Ne.symm hne)
    have h2 : phenomPotential Γ x₀ < phenomPotential Γ y := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hanti ⟨hy, hlt.le⟩ ⟨hx₀, le_rfl⟩ hlt
      · exact hmono le_rfl hgt.le hgt
    linarith

/-- For any `Γ > 0`, `phenomPotential Γ` is not monotone on `(0, ∞)`. -/
theorem phenomPotential_not_monotoneOn_Ioi {Γ : ℝ} (hΓ : 0 < Γ) :
    ¬ MonotoneOn (phenomPotential Γ) (Set.Ioi 0) := by
  intro hmono
  obtain ⟨x₀, ⟨hx₀, _, hmin⟩, _⟩ := existsUnique_phenomPotential_globalMin hΓ
  have hx₀' : 0 < x₀ := hx₀
  have hhalf : x₀ / 2 ∈ Set.Ioi (0 : ℝ) := half_pos hx₀'
  linarith [hmono hhalf hx₀ (half_lt_self hx₀').le, hmin (x₀ / 2) hhalf (half_lt_self hx₀').ne]

/-- For any `Γ > 0`, `phenomPotential Γ` is not antitone on `(0, ∞)`. -/
theorem phenomPotential_not_antitoneOn_Ioi {Γ : ℝ} (hΓ : 0 < Γ) :
    ¬ AntitoneOn (phenomPotential Γ) (Set.Ioi 0) := by
  intro hanti
  obtain ⟨x₀, ⟨hx₀, _, hmin⟩, _⟩ := existsUnique_phenomPotential_globalMin hΓ
  have hx₀' : 0 < x₀ := hx₀
  have hsucc : x₀ + 1 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  linarith [hanti hx₀ hsucc (lt_add_one x₀).le, hmin (x₀ + 1) hsucc (lt_add_one x₀).ne']

/-- For `0 < a` and `γ ∈ (0, gammaCritical)`, `phenomModelPotential a γ` attains a unique global
minimum on `(0, ∞)`. -/
theorem existsUnique_phenomModelPotential_globalMin {a γ : ℝ} (ha : 0 < a)
    (hγ : γ ∈ Set.Ioo 0 gammaCritical) :
    ∃! x₀ ∈ Set.Ioi (0 : ℝ),
      (StrictAntiOn (phenomModelPotential a γ) (Set.Ioc 0 x₀) ∧
        StrictMonoOn (phenomModelPotential a γ) (Set.Ici x₀)) ∧
      ∀ x ∈ Set.Ioi (0 : ℝ), x ≠ x₀ →
        phenomModelPotential a γ x₀ < phenomModelPotential a γ x := by
  have heq : phenomModelPotential a γ = phenomPotential (phenomGamma a γ) :=
    funext (phenomModelPotential_def a γ)
  rw [heq]
  exact existsUnique_phenomPotential_globalMin (phenomGamma_pos ha hγ)

/-- For `0 < a` and `γ ∈ (0, gammaCritical)`, `phenomModelPotential a γ` is nonmonotonic on
`(0, ∞)`. -/
theorem phenomModelPotential_nonmonotonic {a γ : ℝ} (ha : 0 < a)
    (hγ : γ ∈ Set.Ioo 0 gammaCritical) :
    ¬ MonotoneOn (phenomModelPotential a γ) (Set.Ioi 0) ∧
      ¬ AntitoneOn (phenomModelPotential a γ) (Set.Ioi 0) := by
  have heq : phenomModelPotential a γ = phenomPotential (phenomGamma a γ) :=
    funext (phenomModelPotential_def a γ)
  rw [heq]; have hΓ := phenomGamma_pos ha hγ
  exact ⟨phenomPotential_not_monotoneOn_Ioi hΓ, phenomPotential_not_antitoneOn_Ioi hΓ⟩

/-! ### 5. Channel Conductance Gap and Peak Theorems -/

/-- Integrability of `conductanceKernel` on any subset with respect to a finite measure. -/
private theorem integrableOn_conductanceKernel (μ : Measure ℝ) [IsFiniteMeasure μ] (s : Set ℝ) :
    IntegrableOn conductanceKernel s μ := by
  refine Integrable.of_bound ?_ 1 ?_
  · refine Continuous.aestronglyMeasurable ?_
    have heq : conductanceKernel = fun x : ℝ ↦ (Real.cosh (Real.sqrt x))⁻¹ ^ 2 :=
      funext conductanceKernel_def
    rw [heq]
    exact ((Real.continuous_cosh.comp Real.continuous_sqrt).inv₀
      fun x ↦ (Real.cosh_pos _).ne').pow 2
  · filter_upwards with x
    rw [Real.norm_of_nonneg (conductanceKernel_nonneg x)]; exact conductanceKernel_le_one x

/-- For `0 < a`, the conductance kernel `(cosh √a)⁻¹ ^ 2` is strictly less than `1`. -/
theorem conductanceKernel_lt_one {a : ℝ} (ha : 0 < a) : conductanceKernel a < 1 := by
  rw [conductanceKernel_def]
  have h1 : 1 < Real.cosh (Real.sqrt a) := Real.one_lt_cosh.mpr (Real.sqrt_pos.mpr ha).ne'
  have hinv_pos : 0 < (Real.cosh (Real.sqrt a))⁻¹ := inv_pos.mpr (zero_lt_one.trans h1)
  have hinv_lt : (Real.cosh (Real.sqrt a))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  nlinarith

/-- Insulating gap upper bound: a probability measure supported on `[a, ∞)` (`a ≥ 0`) has
`channelConductance μ ≤ (cosh √a)⁻¹ ^ 2`. -/
theorem channelConductance_le_of_support_Ici (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 ≤ a) (hsupp : μ (Set.Ici a)ᶜ = 0) :
    channelConductance μ ≤ (Real.cosh (Real.sqrt a))⁻¹ ^ 2 := by
  rw [channelConductance_def, ← conductanceKernel_def a]
  have hle_ae : ∀ᵐ x ∂(μ.restrict (Set.Ioi 0)), conductanceKernel x ≤ conductanceKernel a := by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_iff.mpr hsupp] with x hx
    exact conductanceKernel_antitoneOn ha (ha.trans hx) hx
  calc ∫ x in Set.Ioi (0 : ℝ), conductanceKernel x ∂μ
      ≤ ∫ _ in Set.Ioi (0 : ℝ), conductanceKernel a ∂μ :=
        integral_mono_ae (integrableOn_conductanceKernel μ (Set.Ioi 0))
          (integrable_const _) hle_ae
    _ = (μ.restrict (Set.Ioi 0)).real Set.univ * conductanceKernel a := by simp [smul_eq_mul]
    _ ≤ μ.real Set.univ * conductanceKernel a := by
        refine mul_le_mul_of_nonneg_right ?_ (conductanceKernel_nonneg a)
        simp only [measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top μ _) (Measure.restrict_le_self _)
    _ = conductanceKernel a := by simp

/-- When `0 < a`, any probability measure supported on `[a, ∞)` has `channelConductance μ < 1`. -/
theorem channelConductance_lt_one_of_support_Ici (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) (hsupp : μ (Set.Ici a)ᶜ = 0) :
    channelConductance μ < 1 := by
  refine lt_of_le_of_lt (channelConductance_le_of_support_Ici μ ha.le hsupp) ?_
  rw [← conductanceKernel_def a]; exact conductanceKernel_lt_one ha

/-- Insulating asymptotic limit: `conductanceKernel x → 0` as `x → +∞`. -/
theorem tendsto_conductanceKernel_atTop :
    Tendsto conductanceKernel Filter.atTop (𝓝 0) := by
  have heq : conductanceKernel = fun x : ℝ ↦ (Real.cosh (Real.sqrt x))⁻¹ ^ 2 :=
    funext conductanceKernel_def
  rw [heq]
  have hcosh : Tendsto (fun x : ℝ ↦ Real.cosh (Real.sqrt x)) Filter.atTop Filter.atTop :=
    Real.tendsto_cosh_atTop.comp Real.tendsto_sqrt_atTop
  simpa using (tendsto_inv_atTop_zero.comp hcosh).pow 2

/-- Metallic peak asymptotic limit: `conductanceKernel x → 1` as `x → 0⁺`. -/
theorem tendsto_conductanceKernel_nhdsGT_zero :
    Tendsto conductanceKernel (𝓝[>] 0) (𝓝 1) := by
  have heq : conductanceKernel = fun x : ℝ ↦ (Real.cosh (Real.sqrt x))⁻¹ ^ 2 :=
    funext conductanceKernel_def
  rw [heq]
  have hc : ContinuousAt (fun x : ℝ ↦ (Real.cosh (Real.sqrt x))⁻¹ ^ 2) 0 :=
    (((Real.continuous_cosh.comp Real.continuous_sqrt).inv₀
      fun x ↦ (Real.cosh_pos _).ne').pow 2).continuousAt
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Arbitrarily small conductance occurs whenever the spectral gap `a` is sufficiently large. -/
theorem exists_gap_channelConductance_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ a > 0, ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      μ (Set.Ici a)ᶜ = 0 → channelConductance μ < ε := by
  obtain ⟨a, ha_lt, ha_pos⟩ :=
    ((tendsto_conductanceKernel_atTop.eventually (Iio_mem_nhds hε)).and
      (Filter.eventually_gt_atTop (0 : ℝ))).exists
  refine ⟨a, ha_pos, fun μ _ hsupp ↦ ?_⟩
  have hle := channelConductance_le_of_support_Ici μ ha_pos.le hsupp
  rw [← conductanceKernel_def a] at hle; exact lt_of_le_of_lt hle ha_lt

/-- Metallic peak lower bound: a probability measure with mass `(μ (Set.Ioo 0 δ)).toReal` near the
origin (`0 < δ`) satisfies `(μ (Set.Ioo 0 δ)).toReal * (cosh √δ)⁻¹ ^ 2 ≤ channelConductance μ`. -/
theorem channelConductance_ge_of_mass_Ioo (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) :
    (μ (Set.Ioo 0 δ)).toReal * (Real.cosh (Real.sqrt δ))⁻¹ ^ 2 ≤ channelConductance μ := by
  rw [channelConductance_def, ← conductanceKernel_def δ]
  have hconst_eq : (μ (Set.Ioo 0 δ)).toReal * conductanceKernel δ =
      ∫ _ in Set.Ioo 0 δ, conductanceKernel δ ∂μ := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
  have hmono_on : ∫ _ in Set.Ioo 0 δ, conductanceKernel δ ∂μ ≤
      ∫ x in Set.Ioo 0 δ, conductanceKernel x ∂μ :=
    setIntegral_mono_on (integrableOn_const (by simp))
      (integrableOn_conductanceKernel μ (Set.Ioo 0 δ)) measurableSet_Ioo
      fun x hx ↦ conductanceKernel_antitoneOn hx.1.le hδ.le hx.2.le
  have hmono_set : ∫ x in Set.Ioo 0 δ, conductanceKernel x ∂μ ≤
      ∫ x in Set.Ioi 0, conductanceKernel x ∂μ :=
    setIntegral_mono_set (integrableOn_conductanceKernel μ (Set.Ioi 0))
      (ae_of_all _ conductanceKernel_nonneg) Set.Ioo_subset_Ioi_self.eventuallySubset
  exact hconst_eq.le.trans (hmono_on.trans hmono_set)

end Papers.arxiv_2010_08856
