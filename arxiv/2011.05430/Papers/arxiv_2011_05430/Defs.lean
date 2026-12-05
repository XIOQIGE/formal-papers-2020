module

/- Source paper attribution (adapted work):
   Adapted from: Alberto Bressan and Wen Shen,
   "Entropy Admissibility of the Limit Solution for a Nonlocal Model of Traffic Flow",
   arXiv:2011.05430 (v1), https://arxiv.org/abs/2011.05430.
   Copyright (c) 2020 Alberto Bressan and Wen Shen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0, Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonlocal Traffic Flow Model: Velocity Extensions, Averaging Kernel, Solutions, and Entropies

Defines the core analytical objects in `Papers.«arxiv-2011.05430»` for the one-dimensional nonlocal
traffic flow conservation law
$$\partial_t \rho + \partial_x\bigl(\rho \, v(q_\varepsilon)\bigr) = 0, \qquad
  q_\varepsilon(t, x) = \int_x^{+\infty} \varepsilon^{-1} e^{(x - y)/\varepsilon} \rho(t, y) \, dy$$
and its singular local limit $\partial_t \rho + \partial_x\bigl(\rho \, v(\rho)\bigr) = 0$:

1. Admissible $C^2$ decreasing traffic velocities `IsAdmissibleTrafficVelocity` on
   $[0, \rho_{\mathrm{jam}}]$, their global $C^1$ Lipschitz Taylor extension `extTrafficVelocity`,
   and affine/quadratic/non-admissible benchmark profiles.
2. The local traffic flux `trafficFlux` ($\rho \mapsto \rho \, v(\rho)$).
3. The exponential look-ahead kernel `expLookaheadKernel` and nonlocal weighted average
   `nonlocalTrafficAvg`, with unit mass, shift/rescaling identities, $L^\infty$ integrability, and
   $[a, b]$ range preservation.
4. Distributional Cauchy-problem solution predicates `IsNonlocalTrafficSolution`,
   `IsWeakCauchySolution1D`, and `IsEntropyAdmissibleWeakSolution1D`, including constant/distinct-
   constant witnesses, classical-to-weak soundness, and compatibility with
   `TauCeti.PDE.SatisfiesKruzkovEntropy1DOn`.
5. Quadratic and general $C^2$ convex traffic entropy--flux pairs and auxiliary potentials
   (`quadraticTrafficEntropy`, `quadraticTrafficEntropyFlux`, `auxPotentialW`,
   `convexLegendreDefect`, `convexTrafficEntropyFlux`, `convexAuxPotentialW`) and the scalar
   algebraic decomposition $\psi_\eta(\rho) = v(\rho)\eta(\rho) - v(0)\eta(0) + W_\eta(\rho)$.

## Main declarations

* `IsAdmissibleTrafficVelocity`, `extTrafficVelocity`, `contDiff_extTrafficVelocity`,
  `deriv_extTrafficVelocity_le`, `exists_lipschitzWith_extTrafficVelocity`.
* `greenshieldsVelocity`, `quadTrafficVelocity`, `isAdmissibleTrafficVelocity_greenshields`,
  `isAdmissibleTrafficVelocity_quadTrafficVelocity`, `not_isAdmissibleTrafficVelocity_id`.
* `trafficFlux`, `expLookaheadKernel`, `nonlocalTrafficAvg`,
  `nonlocalTrafficAvg_eq_integral_Ioi_zero`, `nonlocalTrafficAvg_eq_integral_exp`,
  `nonlocalTrafficAvg_mem_Icc`.
* `IsNonlocalTrafficSolution`, `isNonlocalTrafficSolution_const`,
  `not_isNonlocalTrafficSolution_const_of_ne`, `isNonlocalTrafficSolution_of_classical`,
  `IsWeakCauchySolution1D`, `isWeakCauchySolution1D_of_classical`,
  `IsEntropyAdmissibleWeakSolution1D`,
  `IsEntropyAdmissibleWeakSolution1D.satisfiesKruzkovEntropy1DOn`,
  `IsEntropyAdmissibleWeakSolution1D.isKruzkovEntropySolution1D`.
* `quadraticTrafficEntropy`, `quadraticTrafficEntropyFlux`, `auxPotentialW`,
  `isSmoothConvexEntropyPair_quadraticTraffic`, `quadraticTrafficEntropyFlux_eq`,
  `convexLegendreDefect`, `monotoneOn_convexLegendreDefect_Ici`, `convexTrafficEntropyFlux`,
  `convexAuxPotentialW`, `convexTrafficEntropyFlux_eq`.

## Source correspondence

* Source paper: `main.tex` (arXiv:2011.05430v1).
* `\label{a1}`: `IsAdmissibleTrafficVelocity`, `extTrafficVelocity`, `greenshieldsVelocity`,
  `quadTrafficVelocity`.
* `\label{2}`: `expLookaheadKernel`, `nonlocalTrafficAvg`.
* `\label{1}`, `\label{id}`: `IsNonlocalTrafficSolution`, `isNonlocalTrafficSolution_of_classical`.
* `\label{Claw}`: `trafficFlux`, `IsWeakCauchySolution1D`, `IsEntropyAdmissibleWeakSolution1D`.
* `\label{eep}`, `\label{VW}`: `quadraticTrafficEntropy`, `quadraticTrafficEntropyFlux`,
  `auxPotentialW`, `convexLegendreDefect`, `convexTrafficEntropyFlux`, `convexAuxPotentialW`,
  `convexTrafficEntropyFlux_eq`.

## Formalization notes

* In `\label{2}`, the dummy variable of integration is printed as `ds` rather than `dy`;
  `nonlocalTrafficAvg` integrates with respect to `y` over `(x, +∞)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2011_05430

open TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

/-! ### Section 1: Admissible Traffic Velocities and Global $C^1$ Lipschitz Extension -/

section TrafficVelocity

/-- Admissible traffic velocity profile on `[0, ρJam]` with jam density `ρJam > 0` and uniform
negative slope bound `-δStar < 0`: `v` is $C^2$ on `[0, ρJam]`, non-negative on `[0, ρJam]`,
vanishes at `ρJam`, and satisfies `derivWithin v (Icc 0 ρJam) ρ ≤ -δStar` on `[0, ρJam]`. -/
def IsAdmissibleTrafficVelocity (ρJam δStar : ℝ) (v : ℝ → ℝ) : Prop :=
  0 < ρJam ∧ 0 < δStar ∧ ContDiffOn ℝ 2 v (Set.Icc 0 ρJam) ∧
    (∀ ρ ∈ Set.Icc 0 ρJam, 0 ≤ v ρ) ∧ v ρJam = 0 ∧
    ∀ ρ ∈ Set.Icc 0 ρJam, derivWithin v (Set.Icc 0 ρJam) ρ ≤ -δStar

@[simp, grind =]
theorem isAdmissibleTrafficVelocity_iff {ρJam δStar : ℝ} {v : ℝ → ℝ} :
    IsAdmissibleTrafficVelocity ρJam δStar v ↔
      0 < ρJam ∧ 0 < δStar ∧ ContDiffOn ℝ 2 v (Set.Icc 0 ρJam) ∧
        (∀ ρ ∈ Set.Icc 0 ρJam, 0 ≤ v ρ) ∧ v ρJam = 0 ∧
        ∀ ρ ∈ Set.Icc 0 ρJam, derivWithin v (Set.Icc 0 ρJam) ρ ≤ -δStar := Iff.rfl

section AdmissibleAPI

variable {ρJam δStar : ℝ} {v : ℝ → ℝ} (hv : IsAdmissibleTrafficVelocity ρJam δStar v)
include hv

/-- Positivity of the jam density `ρJam`. -/
theorem IsAdmissibleTrafficVelocity.ρJam_pos : 0 < ρJam := hv.1
/-- Positivity of the uniform negative-slope margin `δStar`. -/
theorem IsAdmissibleTrafficVelocity.δStar_pos : 0 < δStar := hv.2.1
/-- Smoothness $C^2$ of an admissible velocity on `[0, ρJam]`. -/
theorem IsAdmissibleTrafficVelocity.contDiffOn : ContDiffOn ℝ 2 v (Set.Icc 0 ρJam) := hv.2.2.1
/-- Non-negativity of an admissible velocity on `[0, ρJam]`. -/
theorem IsAdmissibleTrafficVelocity.nonneg {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 ρJam) : 0 ≤ v ρ :=
  hv.2.2.2.1 ρ hρ
/-- An admissible velocity vanishes at the jam density `ρJam`. -/
theorem IsAdmissibleTrafficVelocity.apply_ρJam : v ρJam = 0 := hv.2.2.2.2.1
/-- Uniform negative derivative bound `derivWithin v (Icc 0 ρJam) ρ ≤ -δStar` on `[0, ρJam]`. -/
theorem IsAdmissibleTrafficVelocity.derivWithin_le {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 ρJam) :
    derivWithin v (Set.Icc 0 ρJam) ρ ≤ -δStar := hv.2.2.2.2.2 ρ hρ
/-- Unique differentiability on `[0, ρJam]` for an admissible traffic velocity. -/
theorem IsAdmissibleTrafficVelocity.uniqueDiffOn : UniqueDiffOn ℝ (Set.Icc 0 ρJam) :=
  uniqueDiffOn_Icc hv.ρJam_pos
/-- Differentiability of an admissible velocity on `[0, ρJam]`. -/
theorem IsAdmissibleTrafficVelocity.differentiableOn : DifferentiableOn ℝ v (Set.Icc 0 ρJam) :=
  (hv.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn one_ne_zero

/-- Agreement `derivWithin v (Icc 0 ρJam) ρ = deriv v ρ` at any `ρ ∈ [0, ρJam]` where `v` is
differentiable on `ℝ`. -/
theorem IsAdmissibleTrafficVelocity.derivWithin_eq_deriv {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 ρJam)
    (hd : DifferentiableAt ℝ v ρ) : derivWithin v (Set.Icc 0 ρJam) ρ = deriv v ρ :=
  HasDerivWithinAt.derivWithin hd.hasDerivAt.hasDerivWithinAt (hv.uniqueDiffOn ρ hρ)

/-- Interior differentiability of an admissible velocity at every `ρ ∈ (0, ρJam)`. -/
theorem IsAdmissibleTrafficVelocity.differentiableAt_of_mem_Ioo {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 ρJam) :
    DifferentiableAt ℝ v ρ :=
  (hv.differentiableOn ρ ⟨hρ.1.le, hρ.2.le⟩).differentiableAt (Icc_mem_nhds hρ.1 hρ.2)

/-- Agreement `derivWithin v (Icc 0 ρJam) ρ = deriv v ρ` on the open interval `(0, ρJam)`. -/
theorem IsAdmissibleTrafficVelocity.derivWithin_eq_deriv_of_mem_Ioo {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 ρJam) : derivWithin v (Set.Icc 0 ρJam) ρ = deriv v ρ :=
  hv.derivWithin_eq_deriv ⟨hρ.1.le, hρ.2.le⟩ (hv.differentiableAt_of_mem_Ioo hρ)

/-- Quantitative downward slope estimate `δStar * (b - a) ≤ v a - v b` for `0 ≤ a ≤ b ≤ ρJam`. -/
theorem IsAdmissibleTrafficVelocity.mul_sub_le_sub {a b : ℝ} (ha : a ∈ Set.Icc 0 ρJam)
    (hb : b ∈ Set.Icc 0 ρJam) (hab : a ≤ b) : δStar * (b - a) ≤ v a - v b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn v (Icc a b) :=
      hv.contDiffOn.continuousOn.mono (Icc_subset_Icc ha.1 hb.2)
    have hdiff : DifferentiableOn ℝ v (Ioo a b) := fun c hc ↦
      (hv.differentiableAt_of_mem_Ioo
        ⟨ha.1.trans_lt hc.1, hc.2.trans_le hb.2⟩).differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope v hlt hcont hdiff
    have hc_Ioo : c ∈ Ioo 0 ρJam := ⟨ha.1.trans_lt hc.1, hc.2.trans_le hb.2⟩
    have hdc : deriv v c ≤ -δStar := by
      rw [← hv.derivWithin_eq_deriv_of_mem_Ioo hc_Ioo]
      exact hv.derivWithin_le ⟨hc_Ioo.1.le, hc_Ioo.2.le⟩
    have hmul := (div_le_iff₀ (sub_pos.mpr hlt)).mp (hslope ▸ hdc)
    linarith

/-- Strict antitonicity of an admissible traffic velocity on `[0, ρJam]`. -/
theorem IsAdmissibleTrafficVelocity.strictAntiOn : StrictAntiOn v (Set.Icc 0 ρJam) := fun a ha b hb
    hab ↦ by linarith [hv.mul_sub_le_sub ha hb hab.le, mul_pos hv.δStar_pos (sub_pos.mpr hab)]

/-- Lower bound `δStar * ρJam ≤ v 0` on the free-flow velocity at zero density. -/
theorem IsAdmissibleTrafficVelocity.le_apply_zero : δStar * ρJam ≤ v 0 := by
  have hle := hv.mul_sub_le_sub ⟨le_rfl, hv.ρJam_pos.le⟩ ⟨hv.ρJam_pos.le, le_rfl⟩ hv.ρJam_pos.le
  simpa [hv.apply_ρJam] using hle

/-- Strict positivity `0 < v 0` of the free-flow velocity at zero density. -/
theorem IsAdmissibleTrafficVelocity.apply_zero_pos : 0 < v 0 :=
  (mul_pos hv.δStar_pos hv.ρJam_pos).trans_le hv.le_apply_zero

end AdmissibleAPI

/-- Global linear Taylor extension of a velocity profile `v` outside `[0, ρJam]`, extending
affinely with slope `derivWithin v (Icc 0 ρJam) 0` on `(-∞, 0)` and slope
`derivWithin v (Icc 0 ρJam) ρJam` on `(ρJam, +∞)`. -/
noncomputable def extTrafficVelocity (ρJam : ℝ) (v : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  if ρ < 0 then v 0 + derivWithin v (Set.Icc 0 ρJam) 0 * ρ
  else if ρ ≤ ρJam then v ρ
  else v ρJam + derivWithin v (Set.Icc 0 ρJam) ρJam * (ρ - ρJam)

/-- Function-level definitional unfolding of `extTrafficVelocity`. -/
theorem extTrafficVelocity_def (ρJam : ℝ) (v : ℝ → ℝ) :
    extTrafficVelocity ρJam v = fun ρ ↦
      if ρ < 0 then v 0 + derivWithin v (Set.Icc 0 ρJam) 0 * ρ
      else if ρ ≤ ρJam then v ρ
      else v ρJam + derivWithin v (Set.Icc 0 ρJam) ρJam * (ρ - ρJam) := rfl

/-- Evaluation of `extTrafficVelocity` on `(-∞, 0)`. -/
theorem extTrafficVelocity_of_lt_zero {ρJam : ℝ} {v : ℝ → ℝ} {ρ : ℝ} (hρ : ρ < 0) :
    extTrafficVelocity ρJam v ρ = v 0 + derivWithin v (Set.Icc 0 ρJam) 0 * ρ := by
  simp [extTrafficVelocity, hρ]

/-- Agreement `extTrafficVelocity ρJam v ρ = v ρ` on `[0, ρJam]`. -/
theorem extTrafficVelocity_eq_on_Icc {ρJam : ℝ} {v : ℝ → ℝ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 ρJam) :
    extTrafficVelocity ρJam v ρ = v ρ := by
  simp [extTrafficVelocity, not_lt.mpr hρ.1, hρ.2]

/-- Evaluation of `extTrafficVelocity` on `(ρJam, +∞)` when `0 ≤ ρJam`. -/
theorem extTrafficVelocity_of_gt {ρJam : ℝ} {v : ℝ → ℝ} {ρ : ℝ} (h0 : 0 ≤ ρJam) (hρ : ρJam < ρ) :
    extTrafficVelocity ρJam v ρ =
      v ρJam + derivWithin v (Set.Icc 0 ρJam) ρJam * (ρ - ρJam) := by
  simp [extTrafficVelocity, not_lt.mpr (h0.trans hρ.le), not_le.mpr hρ]

private lemma hasDerivAt_affine_ext (c m x₀ ρ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c + m * (s - x₀)) m ρ := by
  have hd := (hasDerivAt_const ρ c).fun_add (((hasDerivAt_id ρ).sub_const x₀).const_mul m)
  exact hd.congr_deriv (by ring)

private lemma hasDerivAt_extTrafficVelocity_clamped {ρJam δStar : ℝ} {v : ℝ → ℝ}
    (hv : IsAdmissibleTrafficVelocity ρJam δStar v) (ρ : ℝ) :
    HasDerivAt (extTrafficVelocity ρJam v)
      (derivWithin v (Set.Icc 0 ρJam) (max 0 (min ρ ρJam))) ρ := by
  have hpos := hv.ρJam_pos
  set d := derivWithin v (Set.Icc 0 ρJam)
  rcases lt_trichotomy ρ 0 with hlt0 | rfl | hgt0
  · rw [min_eq_left (hlt0.trans hpos).le, max_eq_left hlt0.le]
    have hd : HasDerivAt (fun s : ℝ ↦ v 0 + d 0 * s) (d 0) ρ := by
      simpa [sub_zero] using hasDerivAt_affine_ext (v 0) (d 0) 0 ρ
    exact hd.congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hlt0) fun s hs ↦ extTrafficVelocity_of_lt_zero hs)
  · rw [min_eq_left hpos.le, max_self]
    have hleft : HasDerivWithinAt (extTrafficVelocity ρJam v) (d 0) (Iic 0) 0 := by
      have hd : HasDerivWithinAt (fun s : ℝ ↦ v 0 + d 0 * s) (d 0) (Iic 0) 0 := by
        simpa [sub_zero] using (hasDerivAt_affine_ext (v 0) (d 0) 0 0).hasDerivWithinAt
      refine hd.congr (fun s hs ↦ ?_) (by simp [extTrafficVelocity_eq_on_Icc ⟨le_rfl, hpos.le⟩])
      rcases eq_or_lt_of_le hs with rfl | hslt
      · simp [extTrafficVelocity_eq_on_Icc ⟨le_rfl, hpos.le⟩]
      · exact extTrafficVelocity_of_lt_zero hslt
    have hright : HasDerivWithinAt (extTrafficVelocity ρJam v) (d 0) (Ici 0) 0 := by
      have hv0 : HasDerivWithinAt v (d 0) (Icc 0 ρJam) 0 :=
        (hv.differentiableOn 0 ⟨le_rfl, hpos.le⟩).hasDerivWithinAt
      have hext0 := hv0.congr (fun s hs ↦ extTrafficVelocity_eq_on_Icc hs)
        (extTrafficVelocity_eq_on_Icc ⟨le_rfl, hpos.le⟩)
      exact hext0.mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio ρJam, Iio_mem_nhds hpos, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩)
    exact hasDerivWithinAt_univ.mp (by simpa [Iic_union_Ici] using hleft.union hright)
  · rcases lt_trichotomy ρ ρJam with hltJ | hEq | hgtJ
    · rw [min_eq_left hltJ.le, max_eq_right hgt0.le]
      have hvρ : HasDerivAt v (d ρ) ρ := by
        dsimp only [d]
        rw [hv.derivWithin_eq_deriv_of_mem_Ioo ⟨hgt0, hltJ⟩]
        exact (hv.differentiableAt_of_mem_Ioo ⟨hgt0, hltJ⟩).hasDerivAt
      exact hvρ.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hgt0 hltJ) fun s hs ↦
        extTrafficVelocity_eq_on_Icc ⟨hs.1.le, hs.2.le⟩)
    · subst ρ
      rw [min_self, max_eq_right hpos.le]
      have hleft : HasDerivWithinAt (extTrafficVelocity ρJam v) (d ρJam) (Iic ρJam) ρJam := by
        have hvJ : HasDerivWithinAt v (d ρJam) (Icc 0 ρJam) ρJam :=
          (hv.differentiableOn ρJam ⟨hpos.le, le_rfl⟩).hasDerivWithinAt
        have hextJ := hvJ.congr (fun s hs ↦ extTrafficVelocity_eq_on_Icc hs)
          (extTrafficVelocity_eq_on_Icc ⟨hpos.le, le_rfl⟩)
        exact hextJ.mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Ioi 0, Ioi_mem_nhds hpos, fun s hs ↦ ⟨hs.1.le, hs.2⟩⟩)
      have hright : HasDerivWithinAt (extTrafficVelocity ρJam v) (d ρJam) (Ici ρJam) ρJam := by
        have hd :=
          (hasDerivAt_affine_ext (v ρJam) (d ρJam) ρJam ρJam).hasDerivWithinAt (s := Ici ρJam)
        refine hd.congr (fun s hs ↦ ?_)
          (by rw [extTrafficVelocity_eq_on_Icc ⟨hpos.le, le_rfl⟩]; ring)
        rcases eq_or_lt_of_le hs with rfl | hslt
        · rw [extTrafficVelocity_eq_on_Icc ⟨hpos.le, le_rfl⟩]; ring
        · exact extTrafficVelocity_of_gt hpos.le hslt
      exact hasDerivWithinAt_univ.mp (by simpa [Iic_union_Ici] using hleft.union hright)
    · rw [min_eq_right hgtJ.le, max_eq_right hpos.le]
      exact (hasDerivAt_affine_ext (v ρJam) (d ρJam) ρJam ρ).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hgtJ) fun s hs ↦ extTrafficVelocity_of_gt hpos.le hs)

/-- Global $C^1(\mathbb{R})$ regularity of `extTrafficVelocity ρJam v` for any admissible traffic
velocity `v`. -/
theorem contDiff_extTrafficVelocity {ρJam δStar : ℝ} {v : ℝ → ℝ}
    (hv : IsAdmissibleTrafficVelocity ρJam δStar v) :
    ContDiff ℝ 1 (extTrafficVelocity ρJam v) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun ρ ↦ (hasDerivAt_extTrafficVelocity_clamped hv ρ).differentiableAt, ?_⟩
  rw [show deriv (extTrafficVelocity ρJam v) =
      fun ρ ↦ derivWithin v (Set.Icc 0 ρJam) (max 0 (min ρ ρJam)) from
    funext fun ρ ↦ (hasDerivAt_extTrafficVelocity_clamped hv ρ).deriv]
  exact (hv.contDiffOn.continuousOn_derivWithin hv.uniqueDiffOn (by norm_num)).comp_continuous
    (continuous_const.max (continuous_id.min continuous_const)) fun ρ ↦
      ⟨le_max_left 0 _, max_le hv.ρJam_pos.le (min_le_right ρ ρJam)⟩

/-- On `[0, ρJam]`, `deriv (extTrafficVelocity ρJam v)` equals `derivWithin v (Icc 0 ρJam)`. -/
theorem deriv_extTrafficVelocity_eq_derivWithin {ρJam δStar : ℝ} {v : ℝ → ℝ}
    (hv : IsAdmissibleTrafficVelocity ρJam δStar v) {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 ρJam) :
    deriv (extTrafficVelocity ρJam v) ρ = derivWithin v (Set.Icc 0 ρJam) ρ := by
  rw [(hasDerivAt_extTrafficVelocity_clamped hv ρ).deriv, min_eq_left hρ.2, max_eq_right hρ.1]

/-- Global uniform negative derivative bound `deriv (extTrafficVelocity ρJam v) ρ ≤ -δStar`. -/
theorem deriv_extTrafficVelocity_le {ρJam δStar : ℝ} {v : ℝ → ℝ}
    (hv : IsAdmissibleTrafficVelocity ρJam δStar v) (ρ : ℝ) :
    deriv (extTrafficVelocity ρJam v) ρ ≤ -δStar := by
  rw [(hasDerivAt_extTrafficVelocity_clamped hv ρ).deriv]
  exact hv.derivWithin_le ⟨le_max_left 0 _, max_le hv.ρJam_pos.le (min_le_right ρ ρJam)⟩

/-- Global non-positivity `deriv (extTrafficVelocity ρJam v) ρ ≤ 0` for all `ρ ∈ ℝ`. -/
theorem deriv_extTrafficVelocity_nonpos {ρJam δStar : ℝ} {v : ℝ → ℝ}
    (hv : IsAdmissibleTrafficVelocity ρJam δStar v) (ρ : ℝ) :
    deriv (extTrafficVelocity ρJam v) ρ ≤ 0 :=
  (deriv_extTrafficVelocity_le hv ρ).trans (neg_nonpos.mpr hv.δStar_pos.le)

/-- Global Lipschitz continuity of `extTrafficVelocity ρJam v` on `ℝ` for any admissible traffic
velocity `v`. -/
theorem exists_lipschitzWith_extTrafficVelocity {ρJam δStar : ℝ} {v : ℝ → ℝ}
    (hv : IsAdmissibleTrafficVelocity ρJam δStar v) :
    ∃ L : NNReal, LipschitzWith L (extTrafficVelocity ρJam v) := by
  have hcd := contDiff_extTrafficVelocity hv
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hv.contDiffOn.continuousOn_derivWithin hv.uniqueDiffOn (by norm_num))
  let L : NNReal := ⟨max M 0, le_max_right M 0⟩
  refine ⟨L, lipschitzWith_of_nnNorm_deriv_le (hcd.differentiable one_ne_zero) fun ρ ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, (hasDerivAt_extTrafficVelocity_clamped hv ρ).deriv]
  exact (hM _ ⟨le_max_left 0 _, max_le hv.ρJam_pos.le (min_le_right ρ ρJam)⟩).trans
    (le_max_left M 0)

/-- Affine Greenshields traffic velocity `v(ρ) = vMax * (1 - ρ / ρJam)`. -/
noncomputable def greenshieldsVelocity (vMax ρJam ρ : ℝ) : ℝ := vMax * (1 - ρ / ρJam)

/-- Function-level definitional unfolding of `greenshieldsVelocity`. -/
theorem greenshieldsVelocity_def (vMax ρJam : ℝ) :
    greenshieldsVelocity vMax ρJam = fun ρ ↦ vMax * (1 - ρ / ρJam) := rfl

@[simp, grind =]
theorem greenshieldsVelocity_apply (vMax ρJam ρ : ℝ) :
    greenshieldsVelocity vMax ρJam ρ = vMax * (1 - ρ / ρJam) := rfl

/-- Positive affine benchmark: `greenshieldsVelocity vMax ρJam` satisfies
`IsAdmissibleTrafficVelocity ρJam (vMax / ρJam)` whenever `0 < vMax` and `0 < ρJam`. -/
theorem isAdmissibleTrafficVelocity_greenshields {vMax ρJam : ℝ} (hvMax : 0 < vMax)
    (hρJam : 0 < ρJam) :
    IsAdmissibleTrafficVelocity ρJam (vMax / ρJam) (greenshieldsVelocity vMax ρJam) := by
  refine ⟨hρJam, div_pos hvMax hρJam, ?_, ?_, ?_, ?_⟩
  · rw [greenshieldsVelocity_def]
    exact (contDiff_const.mul (contDiff_const.sub (contDiff_id.div_const ρJam))).contDiffOn
  · intro ρ hρ
    exact mul_nonneg hvMax.le (sub_nonneg.mpr ((div_le_one hρJam).mpr hρ.2))
  · rw [greenshieldsVelocity_apply, div_self hρJam.ne', sub_self, mul_zero]
  · intro ρ hρ
    have hd : HasDerivAt (greenshieldsVelocity vMax ρJam) (-(vMax / ρJam)) ρ := by
      rw [greenshieldsVelocity_def]
      exact (((hasDerivAt_const ρ (1 : ℝ)).fun_sub
        ((hasDerivAt_id ρ).div_const ρJam)).const_mul vMax).congr_deriv (by ring)
    rw [HasDerivWithinAt.derivWithin hd.hasDerivWithinAt (uniqueDiffOn_Icc hρJam ρ hρ)]

/-- Non-affine quadratic traffic velocity `v(ρ) = (1 - ρ) * (2 - ρ)` on `[0, 1]`. -/
def quadTrafficVelocity (ρ : ℝ) : ℝ := (1 - ρ) * (2 - ρ)

/-- Function-level definitional unfolding of `quadTrafficVelocity`. -/
theorem quadTrafficVelocity_def : quadTrafficVelocity = fun ρ ↦ (1 - ρ) * (2 - ρ) := rfl

@[simp, grind =]
theorem quadTrafficVelocity_apply (ρ : ℝ) : quadTrafficVelocity ρ = (1 - ρ) * (2 - ρ) := rfl

private lemma hasDerivAt_quadTrafficVelocity (ρ : ℝ) :
    HasDerivAt quadTrafficVelocity (2 * ρ - 3) ρ := by
  rw [quadTrafficVelocity_def]
  exact (((hasDerivAt_const ρ (1 : ℝ)).fun_sub (hasDerivAt_id ρ)).fun_mul
    ((hasDerivAt_const ρ (2 : ℝ)).fun_sub (hasDerivAt_id ρ))).congr_deriv (by dsimp; ring)

/-- Positive non-affine benchmark: `quadTrafficVelocity` satisfies
`IsAdmissibleTrafficVelocity 1 1`. -/
theorem isAdmissibleTrafficVelocity_quadTrafficVelocity :
    IsAdmissibleTrafficVelocity 1 1 quadTrafficVelocity := by
  refine ⟨zero_lt_one, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · rw [quadTrafficVelocity_def]
    exact ((contDiff_const.sub contDiff_id).mul (contDiff_const.sub contDiff_id)).contDiffOn
  · intro ρ hρ
    exact mul_nonneg (by linarith [hρ.2]) (by linarith [hρ.2])
  · norm_num [quadTrafficVelocity_apply]
  · intro ρ hρ
    rw [HasDerivWithinAt.derivWithin (hasDerivAt_quadTrafficVelocity ρ).hasDerivWithinAt
      (uniqueDiffOn_Icc zero_lt_one ρ hρ)]
    linarith [hρ.2]

/-- Strict non-affinity of `quadTrafficVelocity`: its second derivative at `0` equals `2`. -/
theorem deriv_deriv_quadTrafficVelocity_zero : deriv (deriv quadTrafficVelocity) 0 = 2 := by
  rw [show deriv quadTrafficVelocity = fun ρ ↦ 2 * ρ - 3 from
    funext fun ρ ↦ (hasDerivAt_quadTrafficVelocity ρ).deriv]
  exact ((((hasDerivAt_id (0 : ℝ)).const_mul 2).sub_const 3).congr_deriv (by ring)).deriv

/-- Strict non-affinity witness: `deriv (deriv quadTrafficVelocity) 0 ≠ 0`. -/
theorem deriv_deriv_quadTrafficVelocity_zero_ne_zero :
    deriv (deriv quadTrafficVelocity) 0 ≠ 0 := by
  rw [deriv_deriv_quadTrafficVelocity_zero]; exact two_ne_zero

/-- Negative benchmark: the increasing identity map `ρ ↦ ρ` is not an admissible traffic velocity
on `[0, 1]`. -/
theorem not_isAdmissibleTrafficVelocity_id : ¬ IsAdmissibleTrafficVelocity 1 1 (fun ρ ↦ ρ) :=
  fun h ↦ one_ne_zero h.apply_ρJam

end TrafficVelocity

/-! ### Section 2: Local Traffic Flux -/

section TrafficFlux

/-- Local scalar traffic flux `f(ρ) = ρ * v(ρ)` associated with a velocity profile `v`. -/
def trafficFlux (v : ℝ → ℝ) (ρ : ℝ) : ℝ := ρ * v ρ

/-- Function-level definitional unfolding of `trafficFlux`. -/
theorem trafficFlux_def (v : ℝ → ℝ) : trafficFlux v = fun ρ ↦ ρ * v ρ := rfl

@[simp, grind =]
theorem trafficFlux_apply (v : ℝ → ℝ) (ρ : ℝ) : trafficFlux v ρ = ρ * v ρ := rfl

/-- The local traffic flux vanishes at zero density `ρ = 0`. -/
theorem trafficFlux_zero (v : ℝ → ℝ) : trafficFlux v 0 = 0 := by simp [trafficFlux]

/-- The local traffic flux vanishes at any density `ρ` where `v ρ = 0` (such as jam density). -/
theorem trafficFlux_eq_zero_of_apply_eq_zero {v : ℝ → ℝ} {ρ : ℝ} (h : v ρ = 0) :
    trafficFlux v ρ = 0 := by simp [trafficFlux, h]

/-- Smoothness transfer: if `v` is $C^n$, then `trafficFlux v` is $C^n$ (in particular for
`n = 1`). -/
theorem contDiff_trafficFlux_of_contDiff {n : WithTop ℕ∞} {v : ℝ → ℝ} (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (trafficFlux v) := by
  rw [trafficFlux_def]; exact contDiff_id.mul hv

/-- Product-rule `HasDerivAt` formula for `trafficFlux v` at any differentiability point of `v`. -/
theorem hasDerivAt_trafficFlux {v : ℝ → ℝ} {ρ : ℝ} (hv : DifferentiableAt ℝ v ρ) :
    HasDerivAt (trafficFlux v) (v ρ + ρ * deriv v ρ) ρ := by
  rw [trafficFlux_def]
  exact ((hasDerivAt_id ρ).fun_mul hv.hasDerivAt).congr_deriv (by dsimp; ring)

/-- Derivative formula `deriv (trafficFlux v) ρ = v ρ + ρ * deriv v ρ` when `v` is differentiable
at `ρ`. -/
theorem deriv_trafficFlux {v : ℝ → ℝ} {ρ : ℝ} (hv : DifferentiableAt ℝ v ρ) :
    deriv (trafficFlux v) ρ = v ρ + ρ * deriv v ρ :=
  (hasDerivAt_trafficFlux hv).deriv

end TrafficFlux

/-! ### Section 3: Exponential Look-Ahead Kernel and Nonlocal Weighted Average -/

section NonlocalAverage

/-- Exponential look-ahead averaging kernel `w_ε(s) = ε⁻¹ * exp (-s / ε)`. -/
noncomputable def expLookaheadKernel (ε s : ℝ) : ℝ := ε⁻¹ * Real.exp (-s / ε)

/-- Function-level definitional unfolding of `expLookaheadKernel`. -/
theorem expLookaheadKernel_def (ε : ℝ) :
    expLookaheadKernel ε = fun s ↦ ε⁻¹ * Real.exp (-s / ε) := rfl

@[simp, grind =]
theorem expLookaheadKernel_apply (ε s : ℝ) :
    expLookaheadKernel ε s = ε⁻¹ * Real.exp (-s / ε) := rfl

/-- Non-negativity of `expLookaheadKernel ε s` for `ε > 0`. -/
theorem expLookaheadKernel_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    0 ≤ expLookaheadKernel ε s := by rw [expLookaheadKernel_apply]; positivity

/-- Strict positivity of `expLookaheadKernel ε s` for `ε > 0`. -/
theorem expLookaheadKernel_pos {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    0 < expLookaheadKernel ε s := by rw [expLookaheadKernel_apply]; positivity

private lemma hasDerivAt_neg_exp_div (ε x y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ -Real.exp ((x - z) / ε)) (ε⁻¹ * Real.exp ((x - y) / ε)) y := by
  have hlin : HasDerivAt (fun z : ℝ ↦ (x - z) / ε) (-ε⁻¹) y :=
    (((hasDerivAt_const y x).fun_sub (hasDerivAt_id y)).div_const ε).congr_deriv (by ring)
  have hexp := (Real.hasDerivAt_exp ((x - y) / ε)).comp y hlin
  exact hexp.neg.congr_deriv (by ring)

private lemma tendsto_neg_exp_div_atTop {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Tendsto (fun z : ℝ ↦ -Real.exp ((x - z) / ε)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun z : ℝ ↦ (x - z) / ε) atTop atBot := by
    have h1 : Tendsto (fun z : ℝ ↦ x + (-1) * z) atTop atBot :=
      tendsto_const_nhds.add_atBot (tendsto_id.const_mul_atTop_of_neg neg_one_lt_zero)
    exact (h1.atBot_div_const hε).congr fun z ↦ by ring
  simpa using (Real.tendsto_exp_atBot.comp hlin).neg

/-- Integrability of `expLookaheadKernel ε` on `(0, +∞)` for `ε > 0`. -/
theorem integrableOn_expLookaheadKernel_Ioi_zero {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (expLookaheadKernel ε) (Set.Ioi (0 : ℝ)) volume := by
  have hd : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun z : ℝ ↦ -Real.exp ((0 - z) / ε)) (expLookaheadKernel ε s) s := fun s _ ↦ by
    simpa [expLookaheadKernel_apply] using hasDerivAt_neg_exp_div ε 0 s
  exact integrableOn_Ioi_deriv_of_nonneg' hd (fun s _ ↦ expLookaheadKernel_nonneg hε s)
    (tendsto_neg_exp_div_atTop hε 0)

/-- Unit mass of `expLookaheadKernel ε` on `(0, +∞)` for `ε > 0`. -/
theorem integral_expLookaheadKernel_Ioi_zero {ε : ℝ} (hε : 0 < ε) :
    ∫ s in Set.Ioi (0 : ℝ), expLookaheadKernel ε s = 1 := by
  have hd : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun z : ℝ ↦ -Real.exp ((0 - z) / ε)) (expLookaheadKernel ε s) s := fun s _ ↦ by
    simpa [expLookaheadKernel_apply] using hasDerivAt_neg_exp_div ε 0 s
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun s _ ↦ expLookaheadKernel_nonneg hε s)
    (tendsto_neg_exp_div_atTop hε 0)]
  simp

/-- Integrability of the shifted exponential kernel `y ↦ ε⁻¹ * exp ((x - y) / ε)` on `(x, +∞)` for
`ε > 0`. -/
theorem integrableOn_expLookahead_Ioi {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ ε⁻¹ * Real.exp ((x - y) / ε)) (Set.Ioi x) volume :=
  integrableOn_Ioi_deriv_of_nonneg' (fun y _ ↦ hasDerivAt_neg_exp_div ε x y)
    (fun _ _ ↦ by positivity) (tendsto_neg_exp_div_atTop hε x)

/-- Unit integral `∫_{y > x} ε⁻¹ * exp ((x - y) / ε) dy = 1` for `ε > 0`. -/
theorem integral_expLookahead_Ioi {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ∫ y in Set.Ioi x, ε⁻¹ * Real.exp ((x - y) / ε) = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun y _ ↦ hasDerivAt_neg_exp_div ε x y)
    (fun _ _ ↦ by positivity) (tendsto_neg_exp_div_atTop hε x)]
  simp

/-- Nonlocal weighted average `q_ε(x) = ∫_{y > x} ε⁻¹ * exp ((x - y) / ε) * ρ(y) dy` of the
traffic density ahead of `x`. -/
noncomputable def nonlocalTrafficAvg (ε : ℝ) (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Ioi x, ε⁻¹ * Real.exp ((x - y) / ε) * ρ y

/-- Function-level definitional unfolding of `nonlocalTrafficAvg`. -/
theorem nonlocalTrafficAvg_def (ε : ℝ) (ρ : ℝ → ℝ) :
    nonlocalTrafficAvg ε ρ = fun x ↦ ∫ y in Set.Ioi x, ε⁻¹ * Real.exp ((x - y) / ε) * ρ y := rfl

@[grind =]
theorem nonlocalTrafficAvg_apply (ε : ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    nonlocalTrafficAvg ε ρ x = ∫ y in Set.Ioi x, ε⁻¹ * Real.exp ((x - y) / ε) * ρ y := rfl

/-- Translation representation `q_ε(x) = ∫_{s > 0} w_ε(s) * ρ(x + s) ds`. -/
theorem nonlocalTrafficAvg_eq_integral_Ioi_zero (ε : ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    nonlocalTrafficAvg ε ρ x = ∫ s in Set.Ioi (0 : ℝ), expLookaheadKernel ε s * ρ (x + s) := by
  rw [nonlocalTrafficAvg_apply]
  have hmp := measurePreserving_add_left (volume : Measure ℝ) x
  have hpre : (fun s : ℝ ↦ x + s) ⁻¹' Set.Ioi x = Set.Ioi (0 : ℝ) := by ext s; simp
  have hemb := hmp.setIntegral_preimage_emb (Homeomorph.addLeft x).measurableEmbedding
    (fun y ↦ ε⁻¹ * Real.exp ((x - y) / ε) * ρ y) (Set.Ioi x)
  rw [← hemb, hpre]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [expLookaheadKernel_apply]
  congr 3; ring

/-- Dimensionless look-ahead rescaling `q_ε(x) = ∫_{u > 0} exp(-u) * ρ(x + ε * u) du` for `ε > 0`.
-/
theorem nonlocalTrafficAvg_eq_integral_exp {ε : ℝ} (hε : 0 < ε) (ρ : ℝ → ℝ) (x : ℝ) :
    nonlocalTrafficAvg ε ρ x = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * ρ (x + ε * u) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s / ε) * ρ (x + s)
  have hcomp := integral_comp_mul_left_Ioi g 0 hε
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hcomp
  have hlhs : (∫ s in Set.Ioi (0 : ℝ), expLookaheadKernel ε s * ρ (x + s)) =
      ∫ s in Set.Ioi (0 : ℝ), ε⁻¹ * g s :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      dsimp only [g, expLookaheadKernel_apply]; ring
  have hrhs : (∫ u in Set.Ioi (0 : ℝ), g (ε * u)) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * ρ (x + ε * u) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      dsimp only [g]; rw [neg_mul_eq_mul_neg, mul_div_cancel_left₀ (-u) hε.ne']
  rw [nonlocalTrafficAvg_eq_integral_Ioi_zero, hlhs, ← hcomp, hrhs]

/-- Integrability of the nonlocal traffic average integrand on `(x, +∞)` for any a.e. bounded
measurable profile `ρ` and `ε > 0`. -/
theorem integrableOn_nonlocalTrafficAvg_integrand_of_ae_abs_le {ε B : ℝ} (hε : 0 < ε)
    {ρ : ℝ → ℝ} (hρ_meas : AEStronglyMeasurable ρ volume) (hρ_bd : ∀ᵐ y ∂volume, |ρ y| ≤ B)
    (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ ε⁻¹ * Real.exp ((x - y) / ε) * ρ y) (Set.Ioi x) volume := by
  refine ((integrableOn_expLookahead_Ioi hε x).mul_const (max B 0)).mono' ?_ ?_
  · exact ((continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.sub continuous_id).div_const ε))).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self).mul (hρ_meas.mono_measure Measure.restrict_le_self)
  · filter_upwards [ae_restrict_of_ae hρ_bd] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hy.trans (le_max_left B 0)) (by positivity)

/-- Integrability of the nonlocal traffic average integrand on `(x, +∞)` for `ρ ∈ L^∞(ℝ)` and
`ε > 0`. -/
theorem integrableOn_nonlocalTrafficAvg_integrand {ε : ℝ} (hε : 0 < ε) {ρ : ℝ → ℝ}
    (hρ : MemLp ρ ∞ volume) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ ε⁻¹ * Real.exp ((x - y) / ε) * ρ y) (Set.Ioi x) volume := by
  refine integrableOn_nonlocalTrafficAvg_integrand_of_ae_abs_le hε hρ.aestronglyMeasurable
    (B := (eLpNorm ρ ∞ volume).toReal) ?_ x
  filter_upwards [ae_le_eLpNormEssSup (f := ρ) (μ := volume)] with y hy
  have h2 : ‖ρ y‖ₑ ≤ eLpNorm ρ ∞ volume := by
    rw [eLpNorm_exponent_top]
    · exact hy
    · exact hρ.aestronglyMeasurable
  simpa [Real.norm_eq_abs] using ENNReal.toReal_mono hρ.eLpNorm_lt_top.ne h2

/-- The nonlocal traffic average of a constant density `c` equals `c` whenever `ε > 0`. -/
@[simp]
theorem nonlocalTrafficAvg_const {ε : ℝ} (hε : 0 < ε) (c x : ℝ) :
    nonlocalTrafficAvg ε (fun _ ↦ c) x = c := by
  rw [nonlocalTrafficAvg_apply, integral_mul_const, integral_expLookahead_Ioi hε x, one_mul]

/-- Range preservation: if `ρ(y) ∈ [a, b]` almost everywhere on `ℝ` and `ε > 0`, then
`nonlocalTrafficAvg ε ρ x ∈ [a, b]` for every `x ∈ ℝ`. -/
theorem nonlocalTrafficAvg_mem_Icc {ε a b : ℝ} (hε : 0 < ε) {ρ : ℝ → ℝ}
    (hρ_meas : AEStronglyMeasurable ρ volume) (hρ_mem : ∀ᵐ y ∂volume, ρ y ∈ Set.Icc a b)
    (x : ℝ) :
    nonlocalTrafficAvg ε ρ x ∈ Set.Icc a b := by
  have hbd : ∀ᵐ y ∂volume, |ρ y| ≤ max |a| |b| :=
    hρ_mem.mono fun y hy ↦ abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hy.1],
       by linarith [le_abs_self b, le_max_right |a| |b|, hy.2]⟩
  have hint_ρ := integrableOn_nonlocalTrafficAvg_integrand_of_ae_abs_le hε hρ_meas hbd x
  have hint_c : ∀ c : ℝ,
      IntegrableOn (fun y : ℝ ↦ ε⁻¹ * Real.exp ((x - y) / ε) * c) (Set.Ioi x) volume :=
    fun c ↦ (integrableOn_expLookahead_Ioi hε x).mul_const c
  rw [nonlocalTrafficAvg_apply]
  refine ⟨?_, ?_⟩
  · have hle := integral_mono_ae (hint_c a) hint_ρ ((ae_restrict_of_ae hρ_mem).mono fun _ hy ↦
      mul_le_mul_of_nonneg_left hy.1 (by positivity))
    rwa [integral_mul_const, integral_expLookahead_Ioi hε x, one_mul] at hle
  · have hle := integral_mono_ae hint_ρ (hint_c b) ((ae_restrict_of_ae hρ_mem).mono fun _ hy ↦
      mul_le_mul_of_nonneg_left hy.2 (by positivity))
    rwa [integral_mul_const, integral_expLookahead_Ioi hε x, one_mul] at hle

end NonlocalAverage

/-! ### Section 4: Nonlocal and Local Cauchy Problem Solution Predicates -/

section CauchySolutions

/-- Distributional weak solution of the nonlocal traffic Cauchy problem
`∂ₜ ρ + ∂ₓ(ρ * v(q_ε)) = 0` on `[0, +∞) × ℝ` with parameter `ε > 0` and initial datum `ρ₀`. -/
def IsNonlocalTrafficSolution (ε : ℝ) (v : ℝ → ℝ) (ρ₀ : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  0 < ε ∧
    LocallyIntegrableOn (Function.uncurry ρ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume ∧
    (∀ t ≥ 0, LocallyIntegrable (ρ t) volume) ∧
    ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ x : ℝ, ρ₀ x * φ (0, x)) +
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
          (ρ p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
            ρ p.1 p.2 * v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
              deriv (fun y ↦ φ (p.1, y)) p.2) = 0

@[simp, grind =]
theorem isNonlocalTrafficSolution_iff {ε : ℝ} {v : ℝ → ℝ} {ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ} :
    IsNonlocalTrafficSolution ε v ρ₀ ρ ↔
      0 < ε ∧
        LocallyIntegrableOn (Function.uncurry ρ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume ∧
        (∀ t ≥ 0, LocallyIntegrable (ρ t) volume) ∧
        ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          (∫ x : ℝ, ρ₀ x * φ (0, x)) +
            ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
              (ρ p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
                ρ p.1 p.2 * v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
                  deriv (fun y ↦ φ (p.1, y)) p.2) = 0 := Iff.rfl

/-- Positivity `0 < ε` extracted from `IsNonlocalTrafficSolution`. -/
theorem IsNonlocalTrafficSolution.ε_pos {ε : ℝ} {v : ℝ → ℝ} {ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (h : IsNonlocalTrafficSolution ε v ρ₀ ρ) : 0 < ε := h.1
/-- Space-time local integrability on `(0, +∞) × ℝ` extracted from `IsNonlocalTrafficSolution`. -/
theorem IsNonlocalTrafficSolution.locallyIntegrableOn {ε : ℝ} {v : ℝ → ℝ} {ρ₀ : ℝ → ℝ}
    {ρ : ℝ → ℝ → ℝ} (h : IsNonlocalTrafficSolution ε v ρ₀ ρ) :
    LocallyIntegrableOn (Function.uncurry ρ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := h.2.1
/-- Spatial slice local integrability for `t ≥ 0` extracted from `IsNonlocalTrafficSolution`. -/
theorem IsNonlocalTrafficSolution.locallyIntegrable {ε : ℝ} {v : ℝ → ℝ} {ρ₀ : ℝ → ℝ}
    {ρ : ℝ → ℝ → ℝ} (h : IsNonlocalTrafficSolution ε v ρ₀ ρ) {t : ℝ} (ht : 0 ≤ t) :
    LocallyIntegrable (ρ t) volume := h.2.2.1 t ht
/-- Distributional Cauchy identity extracted from `IsNonlocalTrafficSolution`. -/
theorem IsNonlocalTrafficSolution.weak_eq {ε : ℝ} {v : ℝ → ℝ} {ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (h : IsNonlocalTrafficSolution ε v ρ₀ ρ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) :
    (∫ x : ℝ, ρ₀ x * φ (0, x)) +
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (ρ p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
          ρ p.1 p.2 * v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
            deriv (fun y ↦ φ (p.1, y)) p.2) = 0 := h.2.2.2 φ hφ hsupp

private lemma integrableOn_mul_of_continuousOn_compactSupport {G ψ : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (Set.Ici (0 : ℝ) ×ˢ Set.univ)) (hψ : Continuous ψ)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hsupp : ∀ p ∉ K, ψ p = 0) :
    IntegrableOn (fun p ↦ G p * ψ p) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := by
  let K₀ : Set (ℝ × ℝ) := K ∩ (Set.Ici (0 : ℝ) ×ˢ Set.univ)
  have hK₀ : IsCompact K₀ := hK.inter_right (isClosed_Ici.prod isClosed_univ)
  obtain ⟨M, hM⟩ := hK₀.exists_bound_of_continuousOn ((hG.mono inter_subset_right).mul
    hψ.continuousOn)
  refine Integrable.mono'
    (((integrableOn_const (C := max M 0) hK₀.measure_lt_top.ne).integrable_indicator
      hK₀.measurableSet).integrableOn) ?_ ?_
  · exact ((hG.mono (prod_mono Ioi_subset_Ici_self Subset.rfl)).aestronglyMeasurable
      (isOpen_Ioi.prod isOpen_univ).measurableSet).mul
      (hψ.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
  · filter_upwards [ae_restrict_mem (isOpen_Ioi.prod isOpen_univ).measurableSet] with p hp
    by_cases hpK : p ∈ K
    · have hpK₀ : p ∈ K₀ := ⟨hpK, hp.1.le, trivial⟩
      rw [indicator_of_mem hpK₀]
      exact (hM p hpK₀).trans (le_max_left M 0)
    · rw [indicator_of_notMem (fun hm : p ∈ K₀ ↦ hpK hm.1), hsupp p hpK, mul_zero, norm_zero]

private lemma integrable_prod_of_integrableOn_Ioi_univ {H : ℝ × ℝ → ℝ}
    (hH : IntegrableOn H (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume) :
    Integrable H ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  change Integrable H (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) at hH
  rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hH

private lemma temporal_ibp_Ioi_prod {U U_t φ : ℝ × ℝ → ℝ}
    (hU_cont : ContinuousOn U (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (hUt_cont : ContinuousOn U_t (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (hdU : ∀ t > 0, ∀ x : ℝ, HasDerivAt (fun s ↦ U (s, x)) (U_t (t, x)) t)
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hdt_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1))
    (hdt_out : ∀ p ∉ tsupport φ, deriv (fun s ↦ φ (s, p.2)) p.1 = 0)
    (hi_Udt : IntegrableOn (fun p ↦ U p * deriv (fun s ↦ φ (s, p.2)) p.1)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume)
    (hi_Utφ : IntegrableOn (fun p ↦ U_t p * φ p) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, U p * deriv (fun s ↦ φ (s, p.2)) p.1 =
      -(∫ x : ℝ, U (0, x) * φ (0, x)) -
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, U_t p * φ p := by
  let K := tsupport φ
  have hK : IsCompact K := hsupp.isCompact
  have hφ_out : ∀ p ∉ K, φ p = 0 := fun p hp ↦ eq_zero_of_notMem_tsupport hp
  have hslice_t : ∀ x : ℝ,
      ∫ t in Set.Ioi (0 : ℝ), (U (t, x) * deriv (fun s ↦ φ (s, x)) t + U_t (t, x) * φ (t, x)) =
        -(U (0, x) * φ (0, x)) := fun x ↦ by
    let g : ℝ → ℝ := fun s ↦ U (s, x) * φ (s, x)
    have hg_cont : ContinuousWithinAt g (Ici 0) 0 :=
      ((hU_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, trivial⟩).mul
        (hφ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn) 0 self_mem_Ici
    have hg_d : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g
        (U (t, x) * deriv (fun s ↦ φ (s, x)) t + U_t (t, x) * φ (t, x)) t := fun t ht ↦ by
      have hdφ : HasDerivAt (fun s ↦ φ (s, x)) (deriv (fun s ↦ φ (s, x)) t) t :=
        ((hφ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).congr_deriv
          (deriv_fst_eq_fderiv hφ (t, x)).symm
      exact ((hdU t ht x).fun_mul hdφ).congr_deriv (by ring)
    have hg_int : IntegrableOn (fun t ↦ U (t, x) * deriv (fun s ↦ φ (s, x)) t +
        U_t (t, x) * φ (t, x)) (Ioi 0) volume := by
      let h_ext : ℝ → ℝ := fun t ↦ U (max t 0, x) * deriv (fun s ↦ φ (s, x)) t +
        U_t (max t 0, x) * φ (t, x)
      have hc : Continuous h_ext :=
        ((hU_cont.comp_continuous ((continuous_id.max continuous_const).prodMk continuous_const)
          fun t ↦ ⟨le_max_right t 0, trivial⟩).mul
          (hdt_c.comp (continuous_id.prodMk continuous_const))).add
        ((hUt_cont.comp_continuous ((continuous_id.max continuous_const).prodMk continuous_const)
          fun t ↦ ⟨le_max_right t 0, trivial⟩).mul
          (hφ.continuous.comp (continuous_id.prodMk continuous_const)))
      have hcs : HasCompactSupport h_ext :=
        HasCompactSupport.of_support_subset_isCompact (hK.image continuous_fst) fun t ht ↦
          ⟨(t, x), Classical.byContradiction fun hnotK ↦
            ht (by simp [h_ext, hdt_out (t, x) hnotK, hφ_out (t, x) hnotK]), rfl⟩
      exact (hc.integrable_of_hasCompactSupport hcs).integrableOn.congr_fun
        (fun t ht ↦ by simp [h_ext, max_eq_left ht.out.le]) measurableSet_Ioi
    have hg_top : Tendsto g atTop (𝓝 0) := by
      have hcs : HasCompactSupport (fun s ↦ U (max s 0, x) * φ (s, x)) :=
        HasCompactSupport.of_support_subset_isCompact (hK.image continuous_fst) fun s hs ↦
          ⟨(s, x), subset_tsupport φ fun h0 ↦ hs (by simp [h0]), rfl⟩
      rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hcs
      exact (hcs.filter_mono atTop_le_cocompact).tendsto.congr'
        (eventually_of_mem (Ici_mem_atTop 0) fun s hs ↦ by simp [g, max_eq_left hs])
    simpa [g] using integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_d hg_int hg_top
  have hsum : (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, U p * deriv (fun s ↦ φ (s, p.2)) p.1) +
      (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, U_t p * φ p) = -(∫ x : ℝ, U (0, x) * φ (0, x)) := by
    rw [← integral_add hi_Udt hi_Utφ]
    have hprod : Integrable (fun p ↦ U p * deriv (fun s ↦ φ (s, p.2)) p.1 + U_t p * φ p)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
      integrable_prod_of_integrableOn_Ioi_univ (hi_Udt.add hi_Utφ)
    change ∫ p, (U p * deriv (fun s ↦ φ (s, p.2)) p.1 + U_t p * φ p)
        ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      integral_prod_symm _ hprod]
    simp_rw [hslice_t, integral_neg]
  linarith

private lemma spatial_ibp_Ioi_prod {F F_x φ : ℝ × ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (hFx_cont : ContinuousOn F_x (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (hdF : ∀ t > 0, ∀ x : ℝ, HasDerivAt (fun y ↦ F (t, y)) (F_x (t, x)) x)
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hdx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2))
    (hdx_out : ∀ p ∉ tsupport φ, deriv (fun y ↦ φ (p.1, y)) p.2 = 0)
    (hi_Fdx : IntegrableOn (fun p ↦ F p * deriv (fun y ↦ φ (p.1, y)) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume)
    (hi_Fxφ : IntegrableOn (fun p ↦ F_x p * φ p) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, F p * deriv (fun y ↦ φ (p.1, y)) p.2 =
      -∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, F_x p * φ p := by
  let K := tsupport φ
  have hK : IsCompact K := hsupp.isCompact
  have hφ_out : ∀ p ∉ K, φ p = 0 := fun p hp ↦ eq_zero_of_notMem_tsupport hp
  have hslice_x : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∫ x : ℝ, (F (t, x) * deriv (fun y ↦ φ (t, y)) x + F_x (t, x) * φ (t, x)) = 0 :=
    fun t ht ↦ by
      let g : ℝ → ℝ := fun y ↦ F (t, y) * φ (t, y)
      have hg_d : ∀ x : ℝ, HasDerivAt g
          (F (t, x) * deriv (fun y ↦ φ (t, y)) x + F_x (t, x) * φ (t, x)) x := fun x ↦ by
        have hdφ : HasDerivAt (fun y ↦ φ (t, y)) (deriv (fun y ↦ φ (t, y)) x) x :=
          ((hφ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt x
            ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).congr_deriv
            (deriv_snd_eq_fderiv hφ (t, x)).symm
        exact ((hdF t ht x).fun_mul hdφ).congr_deriv (by ring)
      have hg_cs : HasCompactSupport g :=
        HasCompactSupport.of_support_subset_isCompact (hK.image continuous_snd) fun x hx ↦
          ⟨(t, x), subset_tsupport φ fun h0 ↦ hx (by simp [g, h0]), rfl⟩
      have hg'_cs : HasCompactSupport
          (fun x ↦ F (t, x) * deriv (fun y ↦ φ (t, y)) x + F_x (t, x) * φ (t, x)) :=
        HasCompactSupport.of_support_subset_isCompact (hK.image continuous_snd) fun x hx ↦
          ⟨(t, x), Classical.byContradiction fun hnotK ↦
            hx (by simp [hdx_out (t, x) hnotK, hφ_out (t, x) hnotK]), rfl⟩
      have hg'_cont : Continuous
          (fun x ↦ F (t, x) * deriv (fun y ↦ φ (t, y)) x + F_x (t, x) * φ (t, x)) :=
        ((hF_cont.comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨ht.out.le, trivial⟩).mul
          (hdx_c.comp (continuous_const.prodMk continuous_id))).add
        ((hFx_cont.comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨ht.out.le, trivial⟩).mul
          (hφ.continuous.comp (continuous_const.prodMk continuous_id)))
      have hg_bot : Tendsto g atBot (𝓝 0) := by
        rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hg_cs
        exact (hg_cs.filter_mono atBot_le_cocompact).tendsto
      have hg_top : Tendsto g atTop (𝓝 0) := by
        rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hg_cs
        exact (hg_cs.filter_mono atTop_le_cocompact).tendsto
      simpa using integral_of_hasDerivAt_of_tendsto hg_d
        (hg'_cont.integrable_of_hasCompactSupport hg'_cs) hg_bot hg_top
  have hsum : (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, F p * deriv (fun y ↦ φ (p.1, y)) p.2) +
      (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, F_x p * φ p) = 0 := by
    rw [← integral_add hi_Fdx hi_Fxφ]
    have hprod : Integrable (fun p ↦ F p * deriv (fun y ↦ φ (p.1, y)) p.2 + F_x p * φ p)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
      integrable_prod_of_integrableOn_Ioi_univ (hi_Fdx.add hi_Fxφ)
    change ∫ p, (F p * deriv (fun y ↦ φ (p.1, y)) p.2 + F_x p * φ p)
        ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = 0
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      integral_prod _ hprod]
    exact setIntegral_eq_zero_of_forall_eq_zero hslice_x
  linarith

private lemma spaceTime_ibp_cauchy {U U_t F F_x φ : ℝ × ℝ → ℝ}
    (hU_cont : ContinuousOn U (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (hUt_cont : ContinuousOn U_t (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (hF_cont : ContinuousOn F (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (hFx_cont : ContinuousOn F_x (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    (hdU : ∀ t > 0, ∀ x : ℝ, HasDerivAt (fun s ↦ U (s, x)) (U_t (t, x)) t)
    (hdF : ∀ t > 0, ∀ x : ℝ, HasDerivAt (fun y ↦ F (t, y)) (F_x (t, x)) x)
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    (∫ x : ℝ, U (0, x) * φ (0, x)) +
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (U p * deriv (fun s ↦ φ (s, p.2)) p.1 + F p * deriv (fun y ↦ φ (p.1, y)) p.2) =
      -∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, (U_t p + F_x p) * φ p := by
  let K := tsupport φ
  have hK : IsCompact K := hsupp.isCompact
  have hφ_out : ∀ p ∉ K, φ p = 0 := fun p hp ↦ eq_zero_of_notMem_tsupport hp
  have hdt_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) = fun p ↦ fderiv ℝ φ p (1, 0) from
      funext (deriv_fst_eq_fderiv hφ)]; fun_prop
  have hdx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) = fun p ↦ fderiv ℝ φ p (0, 1) from
      funext (deriv_snd_eq_fderiv hφ)]; fun_prop
  have hdt_out : ∀ p ∉ K, deriv (fun s ↦ φ (s, p.2)) p.1 = 0 := fun p hp ↦ by
    rw [deriv_fst_eq_fderiv hφ p, fderiv_eq_zero_of_notMem_tsupport hp]; simp
  have hdx_out : ∀ p ∉ K, deriv (fun y ↦ φ (p.1, y)) p.2 = 0 := fun p hp ↦ by
    rw [deriv_snd_eq_fderiv hφ p, fderiv_eq_zero_of_notMem_tsupport hp]; simp
  have hi_Udt := integrableOn_mul_of_continuousOn_compactSupport hU_cont hdt_c hK hdt_out
  have hi_Utφ := integrableOn_mul_of_continuousOn_compactSupport hUt_cont hφ.continuous hK hφ_out
  have hi_Fdx := integrableOn_mul_of_continuousOn_compactSupport hF_cont hdx_c hK hdx_out
  have hi_Fxφ := integrableOn_mul_of_continuousOn_compactSupport hFx_cont hφ.continuous hK hφ_out
  rw [integral_add hi_Udt hi_Fdx,
    temporal_ibp_Ioi_prod hU_cont hUt_cont hdU hφ hsupp hdt_c hdt_out hi_Udt hi_Utφ,
    spatial_ibp_Ioi_prod hF_cont hFx_cont hdF hφ hsupp hdx_c hdx_out hi_Fdx hi_Fxφ]
  have hadd : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, (U_t p + F_x p) * φ p =
      (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, U_t p * φ p) +
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, F_x p * φ p := by
    simp_rw [add_mul]; exact integral_add hi_Utφ hi_Fxφ
  linarith

/-- Positive constant-state witness: for any `ε > 0`, velocity profile `v`, and constant `c ∈ ℝ`,
the constant density `(t, x) ↦ c` solves the nonlocal Cauchy problem with initial datum `x ↦ c`. -/
theorem isNonlocalTrafficSolution_const {ε : ℝ} (hε : 0 < ε) (v : ℝ → ℝ) (c : ℝ) :
    IsNonlocalTrafficSolution ε v (fun _ ↦ c) (fun _ _ ↦ c) := by
  refine ⟨hε, locallyIntegrableOn_const c, fun _ _ ↦ locallyIntegrable_const c, fun φ hφ hsupp ↦ ?_⟩
  simp_rw [nonlocalTrafficAvg_const hε c]
  simpa using spaceTime_ibp_cauchy (U := fun _ ↦ c) (U_t := fun _ ↦ 0)
    (F := fun _ ↦ c * v c) (F_x := fun _ ↦ 0)
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    (fun t _ _ ↦ hasDerivAt_const t c) (fun _ _ x ↦ hasDerivAt_const x (c * v c)) hφ hsupp

/-- Non-solution witness: distinct initial and interior constants `c₁ ≠ c₂` never form a weak
solution of the nonlocal traffic Cauchy problem. -/
theorem not_isNonlocalTrafficSolution_const_of_ne {ε : ℝ} {v : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hne : c₁ ≠ c₂) :
    ¬ IsNonlocalTrafficSolution ε v (fun _ ↦ c₁) (fun _ _ ↦ c₂) := by
  intro hsol
  have hconst := isNonlocalTrafficSolution_const hsol.ε_pos v c₂
  let b : ContDiffBump ((0 : ℝ), (0 : ℝ)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb_cd : ContDiff ℝ ∞ (b : ℝ × ℝ → ℝ) := b.contDiff
  have hb1 : ContDiff ℝ 1 (b : ℝ × ℝ → ℝ) := hb_cd.of_le (by simp)
  have hb_cs : HasCompactSupport (b : ℝ × ℝ → ℝ) := b.hasCompactSupport
  have hc : Continuous (fun x : ℝ ↦ b (0, x)) :=
    hb_cd.continuous.comp (continuous_const.prodMk continuous_id)
  have hcs : HasCompactSupport (fun x : ℝ ↦ b (0, x)) :=
    HasCompactSupport.of_support_subset_isCompact (hb_cs.isCompact.image continuous_snd)
      fun x hx ↦ ⟨(0, x), subset_tsupport _ hx, rfl⟩
  have heq1 := hsol.weak_eq hb1 hb_cs
  have heq2 := hconst.weak_eq hb1 hb_cs
  have hdiff : ∫ x : ℝ, (c₁ - c₂) * b (0, x) = 0 := by
    have h0 : (∫ x : ℝ, c₁ * b (0, x)) - (∫ x : ℝ, c₂ * b (0, x)) = 0 := by linarith
    rw [← integral_sub ((hc.integrable_of_hasCompactSupport hcs).const_mul c₁)
      ((hc.integrable_of_hasCompactSupport hcs).const_mul c₂)] at h0
    simpa [sub_mul] using h0
  rw [integral_const_mul] at hdiff
  have hval : b ((0 : ℝ), (0 : ℝ)) = 1 :=
    b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have hb0_pos : 0 < ∫ x : ℝ, b (0, x) :=
    integral_pos_of_integrable_nonneg_ne_zero hc (hc.integrable_of_hasCompactSupport hcs)
      (fun _ ↦ b.nonneg) (show b ((0 : ℝ), (0 : ℝ)) ≠ 0 by linarith)
  exact (mul_ne_zero (sub_ne_zero.mpr hne) hb0_pos.ne') hdiff

private lemma hasDerivAt_nonlocalTrafficAvg_of_continuous_bdd {ε B : ℝ} (hε : 0 < ε)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_bd : ∀ y : ℝ, |g y| ≤ B) (x : ℝ) :
    HasDerivAt (nonlocalTrafficAvg ε g) ((nonlocalTrafficAvg ε g x - g x) / ε) x := by
  let a : ℝ := x - 1
  have hax : a < x := sub_lt_self x zero_lt_one
  let h : ℝ → ℝ := fun y ↦ ε⁻¹ * Real.exp (-y / ε) * g y
  have hh_cont : Continuous h := by dsimp only [h]; fun_prop
  have hh_int : IntegrableOn h (Ioi a) volume := by
    have heq : EqOn (fun y ↦ Real.exp (-a / ε) * (ε⁻¹ * Real.exp ((a - y) / ε) * g y)) h
        (Ioi a) := fun y _ ↦ by
      dsimp only [h]; rw [show (a - y) / ε = -y / ε - (-a / ε) by ring, Real.exp_sub]; field_simp
    have hi0 : IntegrableOn (fun y ↦ Real.exp (-a / ε) * (ε⁻¹ * Real.exp ((a - y) / ε) * g y))
        (Ioi a) volume :=
      (integrableOn_nonlocalTrafficAvg_integrand_of_ae_abs_le hε hg_cont.aestronglyMeasurable
        (Eventually.of_forall hg_bd) a).const_mul (Real.exp (-a / ε))
    exact hi0.congr_fun heq measurableSet_Ioi
  let G : ℝ → ℝ := fun z ↦ ∫ y in Ioi z, h y
  have hG_eq : ∀ z ∈ Ioi a, G z = (∫ y in Ioi a, h y) - ∫ y in a..z, h y := fun z hz ↦ by
    have hsplit : (∫ y in Ioc a z, h y) + (∫ y in Ioi z, h y) = ∫ y in Ioi a, h y := by
      rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hh_int.mono_set Ioc_subset_Ioi_self) (hh_int.mono_set (Ioi_subset_Ioi hz.out.le)),
        Ioc_union_Ioi_eq_Ioi hz.out.le]
    rw [intervalIntegral.integral_of_le hz.out.le]; dsimp only [G]; linarith
  have hdG : HasDerivAt G (-h x) x := by
    have hd_sub := ((hasDerivAt_const x (∫ y in Ioi a, h y)).fun_sub
      (hh_cont.integral_hasStrictDerivAt a x).hasDerivAt).congr_deriv (zero_sub (h x))
    exact hd_sub.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hax) hG_eq)
  have hq_eq : nonlocalTrafficAvg ε g = fun z ↦ Real.exp (z / ε) * G z := by
    ext z; rw [nonlocalTrafficAvg_apply]; dsimp only [G, h]; rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [show (z - y) / ε = z / ε + (-y / ε) by ring, Real.exp_add]; ring
  have hqx : nonlocalTrafficAvg ε g x = Real.exp (x / ε) * G x := congrFun hq_eq x
  rw [hqx, hq_eq]
  have hd_in : HasDerivAt (fun z : ℝ ↦ z / ε) (1 / ε) x := (hasDerivAt_id x).div_const ε
  have hd_exp : HasDerivAt (fun z : ℝ ↦ Real.exp (z / ε)) (ε⁻¹ * Real.exp (x / ε)) x := by
    have hc := (Real.hasDerivAt_exp (x / ε)).comp x hd_in
    exact hc.congr_deriv (by ring)
  refine (hd_exp.fun_mul hdG).congr_deriv ?_
  have hexp0 : Real.exp (x / ε) * Real.exp (-x / ε) = 1 := by
    rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
  dsimp only [h]
  calc ε⁻¹ * Real.exp (x / ε) * G x + Real.exp (x / ε) * -(ε⁻¹ * Real.exp (-x / ε) * g x)
      = ε⁻¹ * Real.exp (x / ε) * G x - ε⁻¹ * (Real.exp (x / ε) * Real.exp (-x / ε)) * g x := by ring
    _ = (Real.exp (x / ε) * G x - g x) / ε := by rw [hexp0]; field_simp [hε.ne']

private lemma continuousOn_nonlocalTrafficAvg_uncurry {ε B : ℝ} (hε : 0 < ε) {ρ : ℝ → ℝ → ℝ}
    (hρ_cont : Continuous (Function.uncurry ρ)) (hbdd : ∀ t ≥ 0, ∀ x : ℝ, |ρ t x| ≤ B) :
    ContinuousOn (fun p : ℝ × ℝ ↦ nonlocalTrafficAvg ε (ρ p.1) p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let S := Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set ℝ)
  have heq : (S.domRestrict fun p : ℝ × ℝ ↦ nonlocalTrafficAvg ε (ρ p.1) p.2) =
      fun q : S ↦ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * ρ q.1.1 (q.1.2 + ε * u) :=
    funext fun q ↦ nonlocalTrafficAvg_eq_integral_exp hε (ρ q.1.1) q.1.2
  rw [heq]
  have hdom : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * max B 0) (Set.Ioi (0 : ℝ)) volume := by
    have h1 := integrableOn_expLookaheadKernel_Ioi_zero zero_lt_one
    rw [show expLookaheadKernel 1 = fun u ↦ Real.exp (-u) from
      funext fun u ↦ by simp [expLookaheadKernel_apply]] at h1
    exact h1.mul_const (max B 0)
  refine continuous_iff_continuousAt.mpr fun q₀ ↦
    tendsto_integral_filter_of_dominated_convergence (fun u : ℝ ↦ Real.exp (-u) * max B 0) ?_ ?_
      hdom ?_
  · exact Eventually.of_forall fun q ↦
      ((Real.continuous_exp.comp continuous_neg).mul
        (hρ_cont.comp (continuous_const.prodMk
          (continuous_const.add (continuous_const.mul continuous_id))))).aestronglyMeasurable
  · refine Eventually.of_forall fun q ↦ Eventually.of_forall fun u ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((hbdd q.1.1 q.2.1 _).trans (le_max_left B 0))
      (Real.exp_pos _).le
  · refine Eventually.of_forall fun u ↦ ?_
    have hc : Continuous (fun q : S ↦ Real.exp (-u) * ρ q.1.1 (q.1.2 + ε * u)) :=
      continuous_const.mul (hρ_cont.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).add continuous_const)))
    exact hc.continuousAt

/-- Classical-to-weak soundness for the nonlocal traffic Cauchy problem: any globally $C^1$
profile `ρ` with uniformly bounded spatial slices on `[0, +∞)` satisfying `ρ 0 = ρ₀` and
`∂ₜ ρ + ∂ₓ(ρ * v(q_ε)) = 0` on `[0, +∞) × ℝ` satisfies `IsNonlocalTrafficSolution ε v ρ₀ ρ`. -/
theorem isNonlocalTrafficSolution_of_classical {ε B : ℝ} (hε : 0 < ε) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) {ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ))
    (hbdd : ∀ t ≥ 0, ∀ x : ℝ, |ρ t x| ≤ B) (h0 : ρ 0 = ρ₀)
    (hpde : ∀ t ≥ 0, ∀ x : ℝ,
      deriv (fun s ↦ ρ s x) t +
        deriv (fun y ↦ ρ t y * v (nonlocalTrafficAvg ε (ρ t) y)) x = 0) :
    IsNonlocalTrafficSolution ε v ρ₀ ρ := by
  refine ⟨hε, hρ.continuous.locallyIntegrable.locallyIntegrableOn _, fun t _ ↦
    (hρ.continuous.comp (continuous_const.prodMk continuous_id)).locallyIntegrable,
    fun φ hφ hsupp ↦ ?_⟩
  let q : ℝ × ℝ → ℝ := fun p ↦ nonlocalTrafficAvg ε (ρ p.1) p.2
  let U : ℝ × ℝ → ℝ := Function.uncurry ρ
  let U_t : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ U p (1, 0)
  let U_x : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ U p (0, 1)
  let F : ℝ × ℝ → ℝ := fun p ↦ U p * v (q p)
  let F_x : ℝ × ℝ → ℝ := fun p ↦
    U_x p * v (q p) + U p * (deriv v (q p) * ((q p - U p) / ε))
  have hq_cont : ContinuousOn q (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
    continuousOn_nonlocalTrafficAvg_uncurry hε hρ.continuous hbdd
  have hU_cont : ContinuousOn U (Set.Ici (0 : ℝ) ×ˢ Set.univ) := hρ.continuous.continuousOn
  have hUt_cont : ContinuousOn U_t (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
    (show Continuous U_t by dsimp only [U_t]; fun_prop).continuousOn
  have hUx_cont : ContinuousOn U_x (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
    (show Continuous U_x by dsimp only [U_x]; fun_prop).continuousOn
  have hF_cont : ContinuousOn F (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
    hU_cont.mul (hv.continuous.comp_continuousOn hq_cont)
  have hFx_cont : ContinuousOn F_x (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
    (hUx_cont.mul (hv.continuous.comp_continuousOn hq_cont)).add
      (hU_cont.mul (((hv.continuous_deriv le_rfl).comp_continuousOn hq_cont).mul
        ((hq_cont.sub hU_cont).div_const ε)))
  have hdU : ∀ t > 0, ∀ x : ℝ, HasDerivAt (fun s ↦ U (s, x)) (U_t (t, x)) t := fun t _ x ↦ by
    exact (hρ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hdF : ∀ t > 0, ∀ x : ℝ, HasDerivAt (fun y ↦ F (t, y)) (F_x (t, x)) x := fun t ht x ↦ by
    have hdUx : HasDerivAt (fun y ↦ ρ t y) (U_x (t, x)) x := by
      exact (hρ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
    have hdq : HasDerivAt (nonlocalTrafficAvg ε (ρ t)) ((q (t, x) - U (t, x)) / ε) x :=
      hasDerivAt_nonlocalTrafficAvg_of_continuous_bdd hε
        (hρ.continuous.comp (continuous_const.prodMk continuous_id)) (hbdd t ht.le) x
    have hdvq : HasDerivAt (fun y ↦ v (nonlocalTrafficAvg ε (ρ t) y))
        (deriv v (q (t, x)) * ((q (t, x) - U (t, x)) / ε)) x := by
      exact (hv.differentiable one_ne_zero (q (t, x))).hasDerivAt.comp x hdq
    exact hdUx.fun_mul hdvq
  have hibp := spaceTime_ibp_cauchy hU_cont hUt_cont hF_cont hFx_cont hdU hdF hφ hsupp
  have h0_eq : (∫ x : ℝ, ρ₀ x * φ (0, x)) = ∫ x : ℝ, U (0, x) * φ (0, x) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [U, Function.uncurry]; rw [congrFun h0 x])
  rw [h0_eq]
  change (∫ x : ℝ, U (0, x) * φ (0, x)) +
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (U p * deriv (fun s ↦ φ (s, p.2)) p.1 + F p * deriv (fun y ↦ φ (p.1, y)) p.2) = 0
  rw [hibp, neg_eq_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
  have hp1 : 0 < p.1 := hp.1
  rw [(hdU p.1 hp1 p.2).deriv.symm, (hdF p.1 hp1 p.2).deriv.symm]
  dsimp only [U, F, q, Function.uncurry]
  rw [hpde p.1 hp1.le p.2, zero_mul]

/-- Distributional weak solution of the local scalar Cauchy problem `∂ₜ ρ + ∂ₓ(f(ρ)) = 0` on
`[0, +∞) × ℝ` with initial datum `ρ₀`. -/
def IsWeakCauchySolution1D (f : ℝ → ℝ) (ρ₀ : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  LocallyIntegrableOn (Function.uncurry ρ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume ∧
    LocallyIntegrableOn (f ∘ Function.uncurry ρ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume ∧
    ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ x : ℝ, ρ₀ x * φ (0, x)) +
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
          (ρ p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
            f (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) = 0

@[simp, grind =]
theorem isWeakCauchySolution1D_iff {f : ℝ → ℝ} {ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ} :
    IsWeakCauchySolution1D f ρ₀ ρ ↔
      LocallyIntegrableOn (Function.uncurry ρ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume ∧
        LocallyIntegrableOn (f ∘ Function.uncurry ρ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume ∧
        ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          (∫ x : ℝ, ρ₀ x * φ (0, x)) +
            ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
              (ρ p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
                f (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) = 0 := Iff.rfl

/-- Space-time local integrability of `ρ` extracted from `IsWeakCauchySolution1D`. -/
theorem IsWeakCauchySolution1D.locallyIntegrableOn {f : ℝ → ℝ} {ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (h : IsWeakCauchySolution1D f ρ₀ ρ) :
    LocallyIntegrableOn (Function.uncurry ρ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := h.1
/-- Space-time local integrability of `f ∘ ρ` extracted from `IsWeakCauchySolution1D`. -/
theorem IsWeakCauchySolution1D.locallyIntegrableOn_flux {f : ℝ → ℝ} {ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (h : IsWeakCauchySolution1D f ρ₀ ρ) :
    LocallyIntegrableOn (f ∘ Function.uncurry ρ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := h.2.1
/-- Distributional Cauchy identity extracted from `IsWeakCauchySolution1D`. -/
theorem IsWeakCauchySolution1D.weak_eq {f : ℝ → ℝ} {ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (h : IsWeakCauchySolution1D f ρ₀ ρ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) :
    (∫ x : ℝ, ρ₀ x * φ (0, x)) +
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (ρ p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
          f (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) = 0 := h.2.2 φ hφ hsupp

/-- Boundary-inclusive Kružkov entropy-admissible weak solution of the 1D scalar Cauchy problem
`∂ₜ ρ + ∂ₓ(f(ρ)) = 0` on `[0, +∞) × ℝ` with initial datum `ρ₀`. -/
def IsEntropyAdmissibleWeakSolution1D (f : ℝ → ℝ) (ρ₀ : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  MemLp (Function.uncurry ρ) ∞ (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) ∧
    LocallyIntegrableOn (f ∘ Function.uncurry ρ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume ∧
    ∀ (k : ℝ) (φ : ℝ × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ p, 0 ≤ φ p) →
      0 ≤ (∫ x : ℝ, |ρ₀ x - k| * φ (0, x)) +
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
          (|ρ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
            kruzkovFlux f k (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)

@[simp, grind =]
theorem isEntropyAdmissibleWeakSolution1D_iff {f : ℝ → ℝ} {ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ} :
    IsEntropyAdmissibleWeakSolution1D f ρ₀ ρ ↔
      MemLp (Function.uncurry ρ) ∞ (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) ∧
        LocallyIntegrableOn (f ∘ Function.uncurry ρ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume ∧
        ∀ (k : ℝ) (φ : ℝ × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ p, 0 ≤ φ p) →
          0 ≤ (∫ x : ℝ, |ρ₀ x - k| * φ (0, x)) +
            ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
              (|ρ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
                kruzkovFlux f k (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) := Iff.rfl

/-- Essential boundedness on `(0, +∞) × ℝ` extracted from `IsEntropyAdmissibleWeakSolution1D`. -/
theorem IsEntropyAdmissibleWeakSolution1D.memLp_top {f : ℝ → ℝ} {ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (h : IsEntropyAdmissibleWeakSolution1D f ρ₀ ρ) :
    MemLp (Function.uncurry ρ) ∞ (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) := h.1
/-- Space-time local integrability of `f ∘ ρ` extracted from `IsEntropyAdmissibleWeakSolution1D`.
-/
theorem IsEntropyAdmissibleWeakSolution1D.locallyIntegrableOn_flux {f : ℝ → ℝ} {ρ₀ : ℝ → ℝ}
    {ρ : ℝ → ℝ → ℝ} (h : IsEntropyAdmissibleWeakSolution1D f ρ₀ ρ) :
    LocallyIntegrableOn (f ∘ Function.uncurry ρ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := h.2.1
/-- Boundary-inclusive Kružkov entropy inequality extracted from
`IsEntropyAdmissibleWeakSolution1D`. -/
theorem IsEntropyAdmissibleWeakSolution1D.entropy_ineq {f : ℝ → ℝ} {ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (h : IsEntropyAdmissibleWeakSolution1D f ρ₀ ρ) (k : ℝ) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) (hnn : ∀ p, 0 ≤ φ p) :
    0 ≤ (∫ x : ℝ, |ρ₀ x - k| * φ (0, x)) +
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (|ρ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          kruzkovFlux f k (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) := h.2.2 k φ hφ hsupp hnn

/-- Space-time local integrability of `ρ` on `(0, +∞) × ℝ` for any
`IsEntropyAdmissibleWeakSolution1D`. -/
theorem IsEntropyAdmissibleWeakSolution1D.locallyIntegrableOn {f : ℝ → ℝ} {ρ₀ : ℝ → ℝ}
    {ρ : ℝ → ℝ → ℝ} (h : IsEntropyAdmissibleWeakSolution1D f ρ₀ ρ) :
    LocallyIntegrableOn (Function.uncurry ρ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := by
  intro p hp
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.prod isOpen_univ) p hp
  let K : Set (ℝ × ℝ) := Metric.closedBall p (r / 2)
  have hK_sub : K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  have hK_comp : IsCompact K := isCompact_closedBall p (r / 2)
  have hres : (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)).restrict K = volume.restrict K :=
    Measure.restrict_restrict_of_subset hK_sub
  have hmemK : MemLp (Function.uncurry ρ) ∞ (volume.restrict K) := hres ▸ h.memLp_top.restrict K
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK_comp.measure_lt_top⟩
  exact ⟨K, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p (half_pos hr_pos)),
    hmemK.integrable le_top⟩

/-- Classical-to-weak soundness for the local scalar Cauchy problem: any $C^1$ classical
conservation solution `ρ` on `(0, +∞) × ℝ` with `ρ 0 = ρ₀` satisfies `IsWeakCauchySolution1D`. -/
theorem isWeakCauchySolution1D_of_classical {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {ρ₀ : ℝ → ℝ}
    {ρ : ℝ → ℝ → ℝ} (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (h0 : ρ 0 = ρ₀)
    (hcl : IsClassicalConservationSolution f (Set.Ioi 0) Set.univ (Function.uncurry ρ)) :
    IsWeakCauchySolution1D f ρ₀ ρ := by
  rw [isClassicalConservationSolution_iff] at hcl
  refine ⟨hρ.continuous.locallyIntegrable.locallyIntegrableOn _,
    (hf.continuous.comp hρ.continuous).locallyIntegrable.locallyIntegrableOn _,
    fun φ hφ hsupp ↦ ?_⟩
  let U : ℝ × ℝ → ℝ := Function.uncurry ρ
  let U_t : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ U p (1, 0)
  let F : ℝ × ℝ → ℝ := fun p ↦ f (U p)
  let F_x : ℝ × ℝ → ℝ := fun p ↦ deriv f (U p) * fderiv ℝ U p (0, 1)
  have hdU : ∀ t > 0, ∀ x : ℝ, HasDerivAt (fun s ↦ U (s, x)) (U_t (t, x)) t := fun t _ x ↦ by
    exact (hρ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hdF : ∀ t > 0, ∀ x : ℝ, HasDerivAt (fun y ↦ F (t, y)) (F_x (t, x)) x := fun t _ x ↦ by
    have hdUx : HasDerivAt (fun y ↦ U (t, y)) (fderiv ℝ U (t, x) (0, 1)) x := by
      exact (hρ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
    exact (hf.differentiable one_ne_zero (U (t, x))).hasDerivAt.comp x hdUx
  have hF_c : Continuous F := hf.continuous.comp hρ.continuous
  have hFx_c : Continuous F_x := ((hf.continuous_deriv le_rfl).comp hρ.continuous).mul
    (by dsimp only [U]; fun_prop)
  have hibp := spaceTime_ibp_cauchy (U := U) (U_t := U_t) (F := F) (F_x := F_x)
    hρ.continuous.continuousOn (show Continuous U_t by dsimp only [U_t]; fun_prop).continuousOn
    hF_c.continuousOn hFx_c.continuousOn hdU hdF hφ hsupp
  have h0_eq : (∫ x : ℝ, ρ₀ x * φ (0, x)) = ∫ x : ℝ, U (0, x) * φ (0, x) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [U, Function.uncurry]; rw [congrFun h0 x])
  rw [h0_eq]
  change (∫ x : ℝ, U (0, x) * φ (0, x)) +
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (U p * deriv (fun s ↦ φ (s, p.2)) p.1 + F p * deriv (fun y ↦ φ (p.1, y)) p.2) = 0
  rw [hibp, neg_eq_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
  rw [(hdU p.1 hp.1 p.2).deriv.symm, (hdF p.1 hp.1 p.2).deriv.symm]
  dsimp only [U, F]
  rw [(hcl p.1 hp.1 p.2 trivial).2.2, zero_mul]

/-- Restricting `IsEntropyAdmissibleWeakSolution1D` to non-negative test functions compactly
supported in `(0, +∞) × ℝ` (where `φ(0, x) = 0`) yields `SatisfiesKruzkovEntropy1DOn`. -/
theorem IsEntropyAdmissibleWeakSolution1D.satisfiesKruzkovEntropy1DOn {f : ℝ → ℝ} {ρ₀ : ℝ → ℝ}
    {ρ : ℝ → ℝ → ℝ} (h : IsEntropyAdmissibleWeakSolution1D f ρ₀ ρ) :
    SatisfiesKruzkovEntropy1DOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) f (Function.uncurry ρ) := by
  rw [satisfiesKruzkovEntropy1DOn_iff]
  refine ⟨h.locallyIntegrableOn, h.locallyIntegrableOn_flux, fun k φ hφ ↦ ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)
  have hφ0 : ∫ x : ℝ, |ρ₀ x - k| * φ (0, x) = 0 := by
    have h0 : ∀ x : ℝ, φ (0, x) = 0 := fun x ↦
      eq_zero_of_notMem_tsupport fun hm ↦
        lt_irrefl (0 : ℝ) (hφ.isSmoothCompactTestOn.tsupport_subset hm).1
    simp [h0]
  have hineq := h.entropy_ineq k hφ1 hφ.isSmoothCompactTestOn.hasCompactSupport hφ.nonneg
  rw [hφ0, zero_add] at hineq
  exact hineq

/-- Combining `IsEntropyAdmissibleWeakSolution1D` with slice local integrability, initial trace
`ρ 0 =ᵐ ρ₀`, and $C([0, +∞); L^1_{\mathrm{loc}}(\mathbb{R}))$ trace continuity yields
`IsKruzkovEntropySolution1D`. -/
theorem IsEntropyAdmissibleWeakSolution1D.isKruzkovEntropySolution1D {f : ℝ → ℝ} {ρ₀ : ℝ → ℝ}
    {ρ : ℝ → ℝ → ℝ} (h : IsEntropyAdmissibleWeakSolution1D f ρ₀ ρ)
    (hslice : ∀ t ≥ 0, LocallyIntegrable (ρ t) volume) (h0 : ρ 0 =ᵐ[volume] ρ₀)
    (hl1 : ∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ 0,
      Tendsto (fun t ↦ eLpNorm (fun x ↦ ρ t x - ρ t₀ x) 1 (volume.restrict K))
        (𝓝[Ici 0] t₀) (𝓝 0)) :
    IsKruzkovEntropySolution1D f ρ₀ ρ :=
  isKruzkovEntropySolution1D_iff.mpr
    ⟨h.memLp_top, hslice, h0, hl1, h.satisfiesKruzkovEntropy1DOn⟩

end CauchySolutions

/-! ### Section 5: Quadratic and General Convex Traffic Entropies and Auxiliary Potentials -/

section TrafficEntropies

/-- Quadratic traffic entropy `η(ρ) = ρ ^ 2 / 2`. -/
noncomputable def quadraticTrafficEntropy (ρ : ℝ) : ℝ := ρ ^ 2 / 2

/-- Function-level definitional unfolding of `quadraticTrafficEntropy`. -/
theorem quadraticTrafficEntropy_def : quadraticTrafficEntropy = fun ρ ↦ ρ ^ 2 / 2 := rfl

@[simp, grind =]
theorem quadraticTrafficEntropy_apply (ρ : ℝ) : quadraticTrafficEntropy ρ = ρ ^ 2 / 2 := rfl

/-- Derivative `HasDerivAt quadraticTrafficEntropy ρ ρ` at every `ρ ∈ ℝ`. -/
theorem hasDerivAt_quadraticTrafficEntropy (ρ : ℝ) :
    HasDerivAt quadraticTrafficEntropy ρ ρ := by
  rw [quadraticTrafficEntropy_def]
  exact ((hasDerivAt_pow 2 ρ).div_const 2).congr_deriv (by ring)

/-- Smoothness $C^2$ of `quadraticTrafficEntropy` on `ℝ`. -/
theorem contDiff_quadraticTrafficEntropy : ContDiff ℝ 2 quadraticTrafficEntropy := by
  rw [quadraticTrafficEntropy_def]; exact (contDiff_id.pow 2).div_const 2

/-- Strict convexity of `quadraticTrafficEntropy` on `ℝ`. -/
theorem strictConvexOn_quadraticTrafficEntropy :
    StrictConvexOn ℝ Set.univ quadraticTrafficEntropy := by
  refine StrictMono.strictConvexOn_univ_of_deriv contDiff_quadraticTrafficEntropy.continuous ?_
  intro a b hab
  simpa [(hasDerivAt_quadraticTrafficEntropy a).deriv,
    (hasDerivAt_quadraticTrafficEntropy b).deriv] using hab

/-- Quadratic traffic entropy flux `ψ(ρ) = ∫ s in 0..ρ, (s * v s + s ^ 2 * deriv v s)`. -/
noncomputable def quadraticTrafficEntropyFlux (v : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..ρ, (s * v s + s ^ 2 * deriv v s)
/-- Function-level definitional unfolding of `quadraticTrafficEntropyFlux`. -/
theorem quadraticTrafficEntropyFlux_def (v : ℝ → ℝ) :
    quadraticTrafficEntropyFlux v = fun ρ ↦ ∫ s in (0 : ℝ)..ρ, (s * v s + s ^ 2 * deriv v s) :=
  rfl
@[simp, grind =]
theorem quadraticTrafficEntropyFlux_apply (v : ℝ → ℝ) (ρ : ℝ) :
    quadraticTrafficEntropyFlux v ρ = ∫ s in (0 : ℝ)..ρ, (s * v s + s ^ 2 * deriv v s) := rfl

/-- Auxiliary nonlocal-dissipation potential `W(ρ) = ∫ s in 0..ρ, s ^ 2 * deriv v s`. -/
noncomputable def auxPotentialW (v : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..ρ, s ^ 2 * deriv v s
/-- Function-level definitional unfolding of `auxPotentialW`. -/
theorem auxPotentialW_def (v : ℝ → ℝ) :
    auxPotentialW v = fun ρ ↦ ∫ s in (0 : ℝ)..ρ, s ^ 2 * deriv v s := rfl
@[simp, grind =]
theorem auxPotentialW_apply (v : ℝ → ℝ) (ρ : ℝ) :
    auxPotentialW v ρ = ∫ s in (0 : ℝ)..ρ, s ^ 2 * deriv v s := rfl

/-- Fundamental-theorem-of-calculus derivative of `quadraticTrafficEntropyFlux v` when `v` is
$C^1$. -/
theorem hasDerivAt_quadraticTrafficEntropyFlux {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (ρ : ℝ) :
    HasDerivAt (quadraticTrafficEntropyFlux v) (ρ * v ρ + ρ ^ 2 * deriv v ρ) ρ := by
  have hc : Continuous (fun s : ℝ ↦ s * v s + s ^ 2 * deriv v s) :=
    (continuous_id.mul hv.continuous).add ((continuous_id.pow 2).mul (hv.continuous_deriv le_rfl))
  rw [quadraticTrafficEntropyFlux_def]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 ρ)
    (hc.stronglyMeasurableAtFilter volume (𝓝 ρ)) hc.continuousAt

/-- Fundamental-theorem-of-calculus derivative of `auxPotentialW v` when `v` is $C^1$. -/
theorem hasDerivAt_auxPotentialW {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (ρ : ℝ) :
    HasDerivAt (auxPotentialW v) (ρ ^ 2 * deriv v ρ) ρ := by
  have hc : Continuous (fun s : ℝ ↦ s ^ 2 * deriv v s) :=
    (continuous_id.pow 2).mul (hv.continuous_deriv le_rfl)
  rw [auxPotentialW_def]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 ρ)
    (hc.stronglyMeasurableAtFilter volume (𝓝 ρ)) hc.continuousAt

/-- For any $C^1$ velocity `v`, `(quadraticTrafficEntropy, quadraticTrafficEntropyFlux v)` is a
smooth convex entropy--flux pair for `trafficFlux v`. -/
theorem isSmoothConvexEntropyPair_quadraticTraffic {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) :
    IsSmoothConvexEntropyPair (trafficFlux v) quadraticTrafficEntropy
      (quadraticTrafficEntropyFlux v) := by
  rw [isSmoothConvexEntropyPair_iff]
  refine ⟨strictConvexOn_quadraticTrafficEntropy.convexOn,
    fun ρ ↦ (hasDerivAt_quadraticTrafficEntropy ρ).differentiableAt,
    (contDiff_trafficFlux_of_contDiff hv).differentiable one_ne_zero,
    fun ρ ↦ (hasDerivAt_quadraticTrafficEntropyFlux hv ρ).differentiableAt, fun ρ ↦ ?_⟩
  rw [(hasDerivAt_quadraticTrafficEntropyFlux hv ρ).deriv,
    (hasDerivAt_quadraticTrafficEntropy ρ).deriv,
    deriv_trafficFlux (hv.differentiable one_ne_zero ρ)]
  ring

/-- Scalar Legendre defect `s * deriv η s - η s` associated with an entropy function `η`. -/
noncomputable def convexLegendreDefect (η : ℝ → ℝ) (s : ℝ) : ℝ := s * deriv η s - η s
/-- Function-level definitional unfolding of `convexLegendreDefect`. -/
theorem convexLegendreDefect_def (η : ℝ → ℝ) :
    convexLegendreDefect η = fun s ↦ s * deriv η s - η s := rfl
@[simp, grind =]
theorem convexLegendreDefect_apply (η : ℝ → ℝ) (s : ℝ) :
    convexLegendreDefect η s = s * deriv η s - η s := rfl

/-- General convex traffic entropy flux
`ψ_η(ρ) = ∫ s in 0..ρ, deriv η s * (v s + s * deriv v s)`. -/
noncomputable def convexTrafficEntropyFlux (v η : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..ρ, deriv η s * (v s + s * deriv v s)
/-- Function-level definitional unfolding of `convexTrafficEntropyFlux`. -/
theorem convexTrafficEntropyFlux_def (v η : ℝ → ℝ) :
    convexTrafficEntropyFlux v η = fun ρ ↦ ∫ s in (0 : ℝ)..ρ, deriv η s * (v s + s * deriv v s) :=
  rfl
@[simp, grind =]
theorem convexTrafficEntropyFlux_apply (v η : ℝ → ℝ) (ρ : ℝ) :
    convexTrafficEntropyFlux v η ρ = ∫ s in (0 : ℝ)..ρ, deriv η s * (v s + s * deriv v s) := rfl

/-- General auxiliary potential `W_η(ρ) = ∫ s in 0..ρ, convexLegendreDefect η s * deriv v s`. -/
noncomputable def convexAuxPotentialW (v η : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..ρ, convexLegendreDefect η s * deriv v s
/-- Function-level definitional unfolding of `convexAuxPotentialW`. -/
theorem convexAuxPotentialW_def (v η : ℝ → ℝ) :
    convexAuxPotentialW v η = fun ρ ↦ ∫ s in (0 : ℝ)..ρ, convexLegendreDefect η s * deriv v s :=
  rfl
@[simp, grind =]
theorem convexAuxPotentialW_apply (v η : ℝ → ℝ) (ρ : ℝ) :
    convexAuxPotentialW v η ρ = ∫ s in (0 : ℝ)..ρ, convexLegendreDefect η s * deriv v s := rfl

/-- Derivative formula `(convexLegendreDefect η)'(s) = s * η''(s)` for any $C^2$ entropy `η`. -/
theorem hasDerivAt_convexLegendreDefect {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (s : ℝ) :
    HasDerivAt (convexLegendreDefect η) (s * deriv (deriv η) s) s := by
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hη'1 : ContDiff ℝ 1 (deriv η) := by
    have h := (contDiff_succ_iff_deriv (n := 1)).mp
      (by simpa [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num] using hη)
    simpa using h.2.2
  rw [convexLegendreDefect_def]
  exact (((hasDerivAt_id s).fun_mul (hη'1.differentiable one_ne_zero s).hasDerivAt).fun_sub
    (hη1.differentiable one_ne_zero s).hasDerivAt).congr_deriv (by dsimp; ring)

/-- Monotonicity of `convexLegendreDefect η` on `[0, +∞)` whenever `η` is $C^2$ with `η'' ≥ 0` on
`[0, +∞)`. -/
theorem monotoneOn_convexLegendreDefect_Ici {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η)
    (hη'' : ∀ s ≥ 0, 0 ≤ deriv (deriv η) s) :
    MonotoneOn (convexLegendreDefect η) (Set.Ici 0) := by
  have hd : Differentiable ℝ (convexLegendreDefect η) :=
    fun s ↦ (hasDerivAt_convexLegendreDefect hη s).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hd.continuous.continuousOn
    hd.differentiableOn fun s hs ↦ ?_
  have hs0 : 0 ≤ s := (interior_subset hs).out
  rw [(hasDerivAt_convexLegendreDefect hη s).deriv]
  exact mul_nonneg hs0 (hη'' s hs0)

/-- Scalar algebraic decomposition of the traffic entropy flux for any $C^1$ velocity `v` and
$C^2$ entropy `η`:
`convexTrafficEntropyFlux v η ρ = v ρ * η ρ - v 0 * η 0 + convexAuxPotentialW v η ρ`. -/
theorem convexTrafficEntropyFlux_eq {v η : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hη : ContDiff ℝ 2 η)
    (ρ : ℝ) :
    convexTrafficEntropyFlux v η ρ =
      v ρ * η ρ - v 0 * η 0 + convexAuxPotentialW v η ρ := by
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hc1 : Continuous (fun s : ℝ ↦ deriv v s * η s + v s * deriv η s) :=
    ((hv.continuous_deriv le_rfl).mul hη1.continuous).add
      (hv.continuous.mul (hη1.continuous_deriv le_rfl))
  have hc2 : Continuous (fun s : ℝ ↦ convexLegendreDefect η s * deriv v s) :=
    ((continuous_id.mul (hη1.continuous_deriv le_rfl)).sub hη1.continuous).mul
      (hv.continuous_deriv le_rfl)
  have hid : (fun s : ℝ ↦ deriv η s * (v s + s * deriv v s)) =
      fun s ↦ (deriv v s * η s + v s * deriv η s) + convexLegendreDefect η s * deriv v s := by
    ext s; rw [convexLegendreDefect_apply]; ring
  rw [convexTrafficEntropyFlux_apply, convexAuxPotentialW_apply, hid,
    intervalIntegral.integral_add (hc1.intervalIntegrable 0 ρ) (hc2.intervalIntegrable 0 ρ)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ (hv.differentiable one_ne_zero s).hasDerivAt.fun_mul
      (hη1.differentiable one_ne_zero s).hasDerivAt) (hc1.intervalIntegrable 0 ρ)]

/-- Specialization of `convexTrafficEntropyFlux` to `quadraticTrafficEntropy`. -/
theorem convexTrafficEntropyFlux_quadraticTrafficEntropy (v : ℝ → ℝ) (ρ : ℝ) :
    convexTrafficEntropyFlux v quadraticTrafficEntropy ρ = quadraticTrafficEntropyFlux v ρ := by
  rw [convexTrafficEntropyFlux_apply, quadraticTrafficEntropyFlux_apply]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [(hasDerivAt_quadraticTrafficEntropy s).deriv]; ring

/-- Specialization of `convexAuxPotentialW` to `quadraticTrafficEntropy`. -/
theorem convexAuxPotentialW_quadraticTrafficEntropy (v : ℝ → ℝ) (ρ : ℝ) :
    convexAuxPotentialW v quadraticTrafficEntropy ρ = (1 / 2) * auxPotentialW v ρ := by
  rw [convexAuxPotentialW_apply, auxPotentialW_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [convexLegendreDefect_apply, quadraticTrafficEntropy_apply,
    (hasDerivAt_quadraticTrafficEntropy s).deriv]; ring

/-- Agreement on `[0, ρJam]` between `convexTrafficEntropyFlux (extTrafficVelocity ρJam v) η` and
`convexTrafficEntropyFlux v η` for any admissible velocity `v` and entropy `η`. -/
theorem convexTrafficEntropyFlux_extTrafficVelocity_eq_on_Icc {ρJam δStar : ℝ} {v : ℝ → ℝ}
    (hv : IsAdmissibleTrafficVelocity ρJam δStar v) (η : ℝ → ℝ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc 0 ρJam) :
    convexTrafficEntropyFlux (extTrafficVelocity ρJam v) η ρ =
      convexTrafficEntropyFlux v η ρ := by
  rw [convexTrafficEntropyFlux_apply, convexTrafficEntropyFlux_apply]
  have hae : ∀ᵐ s ∂volume, s ≠ ρ := by rw [ae_iff]; simp
  refine intervalIntegral.integral_congr_ae (hae.mono fun s hs hmem ↦ ?_)
  rw [uIoc_of_le hρ.1] at hmem
  have hs_Ioo : s ∈ Set.Ioo 0 ρJam := ⟨hmem.1, (lt_of_le_of_ne hmem.2 hs).trans_le hρ.2⟩
  rw [extTrafficVelocity_eq_on_Icc ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩,
    deriv_extTrafficVelocity_eq_derivWithin hv ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩,
    hv.derivWithin_eq_deriv_of_mem_Ioo hs_Ioo]

/-- Agreement on `[0, ρJam]` between `convexAuxPotentialW (extTrafficVelocity ρJam v) η` and
`convexAuxPotentialW v η` for any admissible velocity `v` and entropy `η`. -/
theorem convexAuxPotentialW_extTrafficVelocity_eq_on_Icc {ρJam δStar : ℝ} {v : ℝ → ℝ}
    (hv : IsAdmissibleTrafficVelocity ρJam δStar v) (η : ℝ → ℝ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc 0 ρJam) :
    convexAuxPotentialW (extTrafficVelocity ρJam v) η ρ =
      convexAuxPotentialW v η ρ := by
  rw [convexAuxPotentialW_apply, convexAuxPotentialW_apply]
  have hae : ∀ᵐ s ∂volume, s ≠ ρ := by rw [ae_iff]; simp
  refine intervalIntegral.integral_congr_ae (hae.mono fun s hs hmem ↦ ?_)
  rw [uIoc_of_le hρ.1] at hmem
  have hs_Ioo : s ∈ Set.Ioo 0 ρJam := ⟨hmem.1, (lt_of_le_of_ne hmem.2 hs).trans_le hρ.2⟩
  rw [deriv_extTrafficVelocity_eq_derivWithin hv ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩,
    hv.derivWithin_eq_deriv_of_mem_Ioo hs_Ioo]

/-- Agreement on `[0, ρJam]` between `quadraticTrafficEntropyFlux (extTrafficVelocity ρJam v)` and
`quadraticTrafficEntropyFlux v` for any admissible velocity `v`. -/
theorem quadraticTrafficEntropyFlux_extTrafficVelocity_eq_on_Icc {ρJam δStar : ℝ} {v : ℝ → ℝ}
    (hv : IsAdmissibleTrafficVelocity ρJam δStar v) {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 ρJam) :
    quadraticTrafficEntropyFlux (extTrafficVelocity ρJam v) ρ =
      quadraticTrafficEntropyFlux v ρ := by
  rw [← convexTrafficEntropyFlux_quadraticTrafficEntropy,
    ← convexTrafficEntropyFlux_quadraticTrafficEntropy v,
    convexTrafficEntropyFlux_extTrafficVelocity_eq_on_Icc hv quadraticTrafficEntropy hρ]

/-- Agreement on `[0, ρJam]` between `auxPotentialW (extTrafficVelocity ρJam v)` and
`auxPotentialW v` for any admissible velocity `v`. -/
theorem auxPotentialW_extTrafficVelocity_eq_on_Icc {ρJam δStar : ℝ} {v : ℝ → ℝ}
    (hv : IsAdmissibleTrafficVelocity ρJam δStar v) {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 ρJam) :
    auxPotentialW (extTrafficVelocity ρJam v) ρ = auxPotentialW v ρ := by
  have h := convexAuxPotentialW_extTrafficVelocity_eq_on_Icc hv quadraticTrafficEntropy hρ
  rw [convexAuxPotentialW_quadraticTrafficEntropy,
    convexAuxPotentialW_quadraticTrafficEntropy] at h
  linarith

/-- Scalar algebraic decomposition for the quadratic traffic entropy flux when `v` is $C^1$:
`quadraticTrafficEntropyFlux v ρ = v ρ * quadraticTrafficEntropy ρ + (1 / 2) * auxPotentialW v ρ`.
-/
theorem quadraticTrafficEntropyFlux_eq {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (ρ : ℝ) :
    quadraticTrafficEntropyFlux v ρ =
      v ρ * quadraticTrafficEntropy ρ + (1 / 2) * auxPotentialW v ρ := by
  rw [← convexTrafficEntropyFlux_quadraticTrafficEntropy,
    convexTrafficEntropyFlux_eq hv contDiff_quadraticTrafficEntropy ρ,
    convexAuxPotentialW_quadraticTrafficEntropy, quadraticTrafficEntropy_apply 0]
  ring

end TrafficEntropies

end Papers.arxiv_2011_05430
