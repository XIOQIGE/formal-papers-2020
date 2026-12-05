/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vinesha Peiris, Nadezda Sukhorukova, "The extension of linear inequality method for generalised
rational Chebyshev approximation to approximation by general quasilinear functions",
arXiv:2011.07731 (v1), https://arxiv.org/abs/2011.07731. Original paper copyright (c) 2020
Vinesha Peiris and Nadezda Sukhorukova, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.FreeKnotSpline
public import Papers.arxiv_2011_07731.QuasiconvexProblem
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic

/-!
# Free-Knot Linear Splines, Piecewise Polynomial Ratios, and Intended-Domain Witnesses (Section 5)

Formalization of the analytical claims, models, and intended-domain instantiations in Section 5 of
Vinesha Peiris and Nadezda Sukhorukova, *The extension of linear inequality method for generalised
rational Chebyshev approximation to approximation by general quasilinear functions*
(`Paper_August.tex`, `arXiv:2011.07731v1`):

1. **Free-knot linear spline example (Section 5.1)**:
   * `freeKnotLinearSpline`: `S(a₀, a₁, a₂, θ, t) = a₀ + a₁ t + a₂ max{0, t - θ}` (bridged to
     `FreeKnotSpline.relu` in `PaperLib.NumericalAnalysis.Approximation.FreeKnotSpline`).
   * `antitone_reluSubKnot`: `θ ↦ max{0, t - θ}` is antitone in `θ`.
   * `quasilinearOn_reluSubKnot` and `quasilinearOn_freeKnotLinearSpline`: quasilinearity of
     `θ ↦ max{0, t - θ}` and `θ ↦ S(a₀, a₁, a₂, θ, t)` on `[c, d]`.
   * `freeKnotObj_quasiconvexOn`: quasiconvexity of the free-knot deviation
     `Φ(θ) = max_{t ∈ [c, d]} |f(t) - S(a₀, a₁, a₂, θ, t)|` (Equation `(23)`) on `[c, d]`.
   * `freeKnotFeas_iff_band`: exact equivalence of the `Δ`-sublevel problem (Equation `(24)`) and
     the normalized band-fitting condition (Equation `(25)`):
     `g(t) - z ≤ max{0, t - θ} ≤ g(t) + z` for `g(t) = (f(t) - a₀ - a₁ t) / a₂`, `z = Δ / |a₂|`
     whenever `a₂ ≠ 0`.
   * `freeKnotLinearSpline_at_right_endpoint`: at `θ = d` (`t ∈ [c, d]`), `S(a₀, a₁, a₂, d, t)`
     reduces to the single linear piece `a₀ + a₁ t`.
2. **Ratio of piecewise polynomials via truncated power basis (Section 5.2)**:
   * `truncatedPower`: `(max{0, t - θ}) ^ k`.
   * `piecewisePolyBasis`: truncated-power piecewise polynomial basis of degree `m` with knot `θ`,
     and `piecewisePolyEval`:
     `S(A, t, θ) = a₀ + ∑_{j=1}^m a_j t^j + ∑_{k=1}^m a_{k+m} (max{0, t - θ})^k`.
   * First set (Section 5.2.1): degree-`(2, 2)` piecewise-polynomial ratio
     `piecewisePolyDeg2Ratio`, positive-denominator domain `piecewisePolyDeg2PosDom`,
     quasilinearity `piecewisePolyDeg2Ratio_quasilinearOn`, and minimax-objective quasiconvexity
     `piecewisePolyDeg2Obj_quasiconvexOn`.
   * Second set (Section 5.2.2): 6-knot degree-`(1, 1)` piecewise-polynomial ratio
     `piecewisePolyDeg1MultiKnotRatio`, positive-denominator domain
     `piecewisePolyDeg1MultiKnotPosDom`, quasilinearity
     `piecewisePolyDeg1MultiKnotRatio_quasilinearOn`, and minimax-objective quasiconvexity
     `piecewisePolyDeg1MultiKnotObj_quasiconvexOn`.
   * `section5Target`: `f(t) = sqrt |t - 1/4|` on `[-1, 1]`, proved continuous on `[-1, 1]` and
     non-Lipschitz at `t = 1/4`, with explicit concrete intended-domain inhabitation witnesses for
     Section 5.2.

## Main declarations

* `Papers.arxiv_2011_07731.freeKnotLinearSpline`,
  `Papers.arxiv_2011_07731.quasilinearOn_reluSubKnot`,
  `Papers.arxiv_2011_07731.quasilinearOn_freeKnotLinearSpline`,
  `Papers.arxiv_2011_07731.freeKnotObj_quasiconvexOn`,
  `Papers.arxiv_2011_07731.freeKnotFeas_iff_band`,
  `Papers.arxiv_2011_07731.freeKnotLinearSpline_at_right_endpoint`,
  `Papers.arxiv_2011_07731.freeKnotLinearSpline_zero_eq_right_endpoint`,
  `Papers.arxiv_2011_07731.freeKnotBandFeas_Icc_of_endpoints`,
  `Papers.arxiv_2011_07731.errata_sec5_pointwise_vs_sup_hinge`.
* `Papers.arxiv_2011_07731.truncatedPower`, `Papers.arxiv_2011_07731.piecewisePolyBasis`,
  `Papers.arxiv_2011_07731.piecewisePolyEval`, `Papers.arxiv_2011_07731.unitConstantVec`,
  `Papers.arxiv_2011_07731.piecewisePolyDeg2Ratio`,
  `Papers.arxiv_2011_07731.piecewisePolyDeg2PosDom`,
  `Papers.arxiv_2011_07731.piecewisePolyDeg2Ratio_quasilinearOn`,
  `Papers.arxiv_2011_07731.piecewisePolyDeg2Obj_quasiconvexOn`,
  `Papers.arxiv_2011_07731.multiKnotLinearEval`,
  `Papers.arxiv_2011_07731.piecewisePolyDeg1MultiKnotRatio`,
  `Papers.arxiv_2011_07731.piecewisePolyDeg1MultiKnotPosDom`,
  `Papers.arxiv_2011_07731.convex_piecewisePolyDeg1MultiKnotPosDom`,
  `Papers.arxiv_2011_07731.piecewisePolyDeg1MultiKnotRatio_quasilinearOn`,
  `Papers.arxiv_2011_07731.piecewisePolyDeg1MultiKnotObj_quasiconvexOn`.
* `Papers.arxiv_2011_07731.section5Target`,
  `Papers.arxiv_2011_07731.continuousOn_section5Target`,
  `Papers.arxiv_2011_07731.not_lipschitzWith_section5Target`,
  `Papers.arxiv_2011_07731.intendedDomain_section5_witness`.

## Source correspondence

`Paper_August.tex` (`arXiv:2011.07731v1`), Section 5:
* Section 5.1 (Equations `(23)`–`(25)` and Figure 1):
  `freeKnotLinearSpline`, `quasilinearOn_reluSubKnot`, `quasilinearOn_freeKnotLinearSpline`,
  `freeKnotObj_quasiconvexOn`, `freeKnotFeas_iff_band`,
  `freeKnotLinearSpline_at_right_endpoint`, `freeKnotLinearSpline_zero_eq_right_endpoint`,
  `freeKnotBandFeas_Icc_of_endpoints`.
* Section 5.2 (truncated-power basis and first/second experiment sets):
  `truncatedPower`, `piecewisePolyBasis`, `piecewisePolyEval`,
  `piecewisePolyDeg2Ratio`, `piecewisePolyDeg2PosDom`,
  `piecewisePolyDeg2Ratio_quasilinearOn`, `piecewisePolyDeg2Obj_quasiconvexOn`,
  `piecewisePolyDeg1MultiKnotRatio`, `piecewisePolyDeg1MultiKnotPosDom`,
  `piecewisePolyDeg1MultiKnotRatio_quasilinearOn`,
  `piecewisePolyDeg1MultiKnotObj_quasiconvexOn`,
  `section5Target`, `continuousOn_section5Target`,
  `not_lipschitzWith_section5Target`, `intendedDomain_section5_witness`.

## Formalization notes

See `README.md` (`## Formalization Notes`, Item 3) for two display-equation typos in Section 5.1
(compiled equations `(24)`–`(25)` at lines 386 and 390 of `Paper_August.tex`, where a trailing line
break in Section 4 generates empty equation `(22)` and Section 5.1's free-knot optimization problem
compiles as equation `(23)`), which write `max_{t ∈ [c, d]} {0, t - θ}` instead of
`max {0, t - θ}`, witnessed by `errata_sec5_pointwise_vs_sup_hinge`.
-/

public section

open Set PaperLib

namespace Papers.arxiv_2011_07731

/-! ### 1. Free-Knot Linear Approximation -/

section FreeKnot

/-- The free-knot piecewise linear spline `S(a₀, a₁, a₂, θ, t) = a₀ + a₁ t + a₂ max{0, t - θ}`. -/
noncomputable def freeKnotLinearSpline (a₀ a₁ a₂ θ t : ℝ) : ℝ :=
  a₀ + a₁ * t + a₂ * max 0 (t - θ)

/-- Unfolding identity for `freeKnotLinearSpline`. -/
theorem freeKnotLinearSpline_def (a₀ a₁ a₂ θ t : ℝ) :
    freeKnotLinearSpline a₀ a₁ a₂ θ t = a₀ + a₁ * t + a₂ * max 0 (t - θ) := by
  unfold freeKnotLinearSpline; rfl

/-- Bridge to `FreeKnotSpline.relu` from
`PaperLib.NumericalAnalysis.Approximation.FreeKnotSpline`. -/
theorem freeKnotLinearSpline_eq_relu (a₀ a₁ a₂ θ t : ℝ) :
    freeKnotLinearSpline a₀ a₁ a₂ θ t = a₀ + a₁ * t + a₂ * FreeKnotSpline.relu (t - θ) := by
  rw [freeKnotLinearSpline_def, FreeKnotSpline.relu_def]

/-- When `θ = d` and `t ∈ [c, d]`, the hinge term vanishes and `S(a₀, a₁, a₂, d, t)` reduces to the
single linear piece `a₀ + a₁ t`. -/
theorem freeKnotLinearSpline_at_right_endpoint {a₀ a₁ a₂ c d t : ℝ} (ht : t ∈ Icc c d) :
    freeKnotLinearSpline a₀ a₁ a₂ d t = a₀ + a₁ * t := by
  rw [freeKnotLinearSpline_def, max_eq_left (sub_nonpos.mpr ht.2), mul_zero, add_zero]

/-- When `a₂ = 0`, `S(a₀, a₁, 0, θ, t)` equals `S(a₀, a₁, a₂, d, t)` on `[c, d]` (a single linear
piece). -/
theorem freeKnotLinearSpline_zero_eq_right_endpoint {a₀ a₁ a₂ c d θ t : ℝ} (ht : t ∈ Icc c d) :
    freeKnotLinearSpline a₀ a₁ 0 θ t = freeKnotLinearSpline a₀ a₁ a₂ d t := by
  rw [freeKnotLinearSpline_def, zero_mul, add_zero, freeKnotLinearSpline_at_right_endpoint ht]

/-- For fixed `t`, the map `θ ↦ max{0, t - θ}` is antitone on `ℝ`. -/
theorem antitone_reluSubKnot (t : ℝ) : Antitone (fun θ : ℝ ↦ max 0 (t - θ)) := by
  intro θ₁ θ₂ hθ
  exact max_le_max_left 0 (sub_le_sub_left hθ t)

/-- For fixed `t` and convex set `D ⊆ ℝ`, `θ ↦ max{0, t - θ}` is quasilinear on `D`. -/
theorem quasilinearOn_reluSubKnot {D : Set ℝ} (hD : Convex ℝ D) (t : ℝ) :
    QuasilinearOn ℝ D (fun θ ↦ max 0 (t - θ)) :=
  ((antitone_reluSubKnot t).antitoneOn D).quasilinearOn hD

/-- For fixed `a₀, a₁, a₂, t` and convex `D ⊆ ℝ`, `θ ↦ S(a₀, a₁, a₂, θ, t)` is quasilinear on
`D`. -/
theorem quasilinearOn_freeKnotLinearSpline {D : Set ℝ} (hD : Convex ℝ D) (a₀ a₁ a₂ t : ℝ) :
    QuasilinearOn ℝ D (fun θ ↦ freeKnotLinearSpline a₀ a₁ a₂ θ t) := by
  have hfun : (fun θ ↦ freeKnotLinearSpline a₀ a₁ a₂ θ t) =
      fun θ ↦ a₂ * max 0 (t - θ) - (-(a₀ + a₁ * t)) := by
    ext θ
    simp only [freeKnotLinearSpline_def]
    ring
  rw [hfun]
  rcases eq_or_ne a₂ 0 with rfl | ha₂
  · have hconst : QuasilinearOn ℝ D (fun _ : ℝ ↦ 0 * max 0 (t - 0) - (-(a₀ + a₁ * t))) :=
      (monotoneOn_const.quasilinearOn hD)
    simpa only [zero_mul] using hconst
  · exact Optimization.quasilinearOn_sub_const
      (Optimization.quasilinearOn_const_mul_of_ne_zero ha₂ (quasilinearOn_reluSubKnot hD t)) _

/-- Continuity of `t ↦ freeKnotLinearSpline a₀ a₁ a₂ θ t` on `ℝ`. -/
theorem continuous_freeKnotLinearSpline_t (a₀ a₁ a₂ θ : ℝ) :
    Continuous (fun t ↦ freeKnotLinearSpline a₀ a₁ a₂ θ t) := by
  have hfun : (fun t ↦ freeKnotLinearSpline a₀ a₁ a₂ θ t) =
      fun t ↦ a₀ + a₁ * t + a₂ * max 0 (t - θ) := funext (freeKnotLinearSpline_def a₀ a₁ a₂ θ)
  rw [hfun]
  fun_prop

/-- Quasiconvexity of the free-knot linear spline Chebyshev objective
`Φ(θ) = sup_{t ∈ [c, d]} |f(t) - (a₀ + a₁ t + a₂ max{0, t - θ})|` on `[c, d]`. -/
theorem freeKnotObj_quasiconvexOn {f : ℝ → ℝ} {a₀ a₁ a₂ c d : ℝ} (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc c d)) :
    QuasiconvexOn ℝ (Icc c d)
      (Optimization.chebyshevDeviation (fun θ t ↦ freeKnotLinearSpline a₀ a₁ a₂ θ t) f (Icc c d)) :=
  chebyshev_quasilinear_quasiconvexOn hcd hf
    (fun θ _ ↦ (continuous_freeKnotLinearSpline_t a₀ a₁ a₂ θ).continuousOn)
    (fun _ _ ↦ quasilinearOn_freeKnotLinearSpline (convex_Icc c d) a₀ a₁ a₂ _)

/-- Equivalence between the pointwise `Δ`-band condition for `a₂ max{0, t - θ}` and the normalized
band-fitting inequality `g(t) - z ≤ max{0, t - θ} ≤ g(t) + z` with `g(t) = (f(t) - a₀ - a₁ t) / a₂`
and `z = Δ / |a₂|`, for any `a₂ ≠ 0`. -/
theorem freeKnotFeas_iff_band {f : ℝ → ℝ} {a₀ a₁ a₂ c d Δ θ : ℝ} (ha₂ : a₂ ≠ 0) :
    (∀ t ∈ Icc c d,
      f t - a₀ - a₁ * t - Δ ≤ a₂ * max 0 (t - θ) ∧
      a₂ * max 0 (t - θ) ≤ f t - a₀ - a₁ * t + Δ) ↔
    (∀ t ∈ Icc c d,
      (f t - a₀ - a₁ * t) / a₂ - Δ / |a₂| ≤ max 0 (t - θ) ∧
      max 0 (t - θ) ≤ (f t - a₀ - a₁ * t) / a₂ + Δ / |a₂|) := by
  have habs_pos : 0 < |a₂| := abs_pos.mpr ha₂
  refine forall₂_congr fun t _ ↦ ?_
  have h1 : f t - a₀ - a₁ * t - Δ ≤ a₂ * max 0 (t - θ) ∧
      a₂ * max 0 (t - θ) ≤ f t - a₀ - a₁ * t + Δ ↔
      |a₂ * max 0 (t - θ) - (f t - a₀ - a₁ * t)| ≤ Δ := by
    rw [abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  have h2 : (f t - a₀ - a₁ * t) / a₂ - Δ / |a₂| ≤ max 0 (t - θ) ∧
      max 0 (t - θ) ≤ (f t - a₀ - a₁ * t) / a₂ + Δ / |a₂| ↔
      |max 0 (t - θ) - (f t - a₀ - a₁ * t) / a₂| ≤ Δ / |a₂| := by
    rw [abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  rw [h1, h2, le_div_iff₀ habs_pos]
  have hid : |max 0 (t - θ) - (f t - a₀ - a₁ * t) / a₂| * |a₂| =
      |a₂ * max 0 (t - θ) - (f t - a₀ - a₁ * t)| := by
    rw [← abs_mul]
    congr 1
    field_simp [ha₂]
  rw [hid]

/-- If two knot locations `t₁` and `t₂` both fit the normalized band
`g(t) - z ≤ max{0, t - θ} ≤ g(t) + z` on `[c, d]`, then every intermediate knot `θ ∈ [t₁, t₂]`
is also a feasible solution. -/
theorem freeKnotBandFeas_Icc_of_endpoints {g : ℝ → ℝ} {c d z t₁ t₂ θ : ℝ}
    (ht₁ : ∀ t ∈ Icc c d, g t - z ≤ max 0 (t - t₁) ∧ max 0 (t - t₁) ≤ g t + z)
    (ht₂ : ∀ t ∈ Icc c d, g t - z ≤ max 0 (t - t₂) ∧ max 0 (t - t₂) ≤ g t + z)
    (hθ₁ : t₁ ≤ θ) (hθ₂ : θ ≤ t₂) :
    ∀ t ∈ Icc c d, g t - z ≤ max 0 (t - θ) ∧ max 0 (t - θ) ≤ g t + z := by
  intro t ht
  exact ⟨le_trans (ht₂ t ht).1 (antitone_reluSubKnot t hθ₂),
    le_trans (antitone_reluSubKnot t hθ₁) (ht₁ t ht).2⟩

/-- Concrete witness separating the pointwise hinge `max 0 (t - θ)` from its interval supremum
`sup_{s ∈ [c, d]} max 0 (s - θ)`: on `[0, 2]` with continuous target `f(t) = max 0 (t - 1)` and
knot `θ = 1`, the pointwise band inequality holds with `Δ = 0` at every `t ∈ [0, 2]`, whereas
replacing `max 0 (t - θ)` by its supremum `1` violates the upper bound at `t = 0`. -/
theorem errata_sec5_pointwise_vs_sup_hinge :
    let c : ℝ := 0
    let d : ℝ := 2
    let θ : ℝ := 1
    let f : ℝ → ℝ := fun t ↦ max 0 (t - 1)
    ContinuousOn f (Icc c d) ∧
      (∀ t ∈ Icc c d, f t - 0 ≤ max 0 (t - θ) ∧ max 0 (t - θ) ≤ f t + 0) ∧
      ¬ (∀ t ∈ Icc c d, sSup ((fun s ↦ max 0 (s - θ)) '' Icc c d) ≤ f t + 0) := by
  intro c d θ f
  have hf : ContinuousOn f (Icc c d) := by
    have : Continuous f := by fun_prop
    exact this.continuousOn
  refine ⟨hf, fun t _ ↦ by simp [f, θ], ?_⟩
  intro hbad
  have h0 : (0 : ℝ) ∈ Icc c d := by norm_num [c, d]
  have h2 : (2 : ℝ) ∈ Icc c d := by norm_num [c, d]
  have hcont : ContinuousOn (fun s : ℝ ↦ max 0 (s - θ)) (Icc c d) := by
    have : Continuous (fun s : ℝ ↦ max 0 (s - θ)) := by fun_prop
    exact this.continuousOn
  have hbdd : BddAbove ((fun s ↦ max 0 (s - θ)) '' Icc c d) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hle0 := hbad 0 h0
  have hge1 : (1 : ℝ) ≤ sSup ((fun s ↦ max 0 (s - θ)) '' Icc c d) := by
    calc (1 : ℝ) = max 0 (2 - θ) := by norm_num [θ]
      _ ≤ sSup ((fun s ↦ max 0 (s - θ)) '' Icc c d) := le_csSup hbdd ⟨2, h2, rfl⟩
  have hf0 : f 0 + 0 = 0 := by norm_num [f]
  linarith

end FreeKnot

/-! ### 2. Truncated Power Piecewise Polynomials and Ratios -/

section PiecewiseRatio

/-- Truncated power basis function `(max{0, t - θ}) ^ k`. -/
noncomputable def truncatedPower (θ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (max 0 (t - θ)) ^ k

@[simp, grind =]
theorem truncatedPower_apply (θ : ℝ) (k : ℕ) (t : ℝ) :
    truncatedPower θ k t = (max 0 (t - θ)) ^ k := by
  unfold truncatedPower; rfl

/-- Continuity of `t ↦ truncatedPower θ k t` on `ℝ`. -/
theorem continuous_truncatedPower (θ : ℝ) (k : ℕ) : Continuous (truncatedPower θ k) := by
  have hfun : truncatedPower θ k = fun t ↦ (max 0 (t - θ)) ^ k := funext (truncatedPower_apply θ k)
  rw [hfun]
  fun_prop

/-- Basis functions for a degree-`m` piecewise polynomial with one knot `θ`:
`i = 0 ↦ 1`, `1 ≤ i ≤ m ↦ t ^ i`, `m < i ≤ 2m ↦ (max{0, t - θ}) ^ (i - m)`. -/
noncomputable def piecewisePolyBasis (m : ℕ) (θ : ℝ) (i : Fin (2 * m + 1)) (t : ℝ) : ℝ :=
  if (i : ℕ) ≤ m then t ^ (i : ℕ) else truncatedPower θ ((i : ℕ) - m) t

/-- Continuity of each basis function in `piecewisePolyBasis`. -/
theorem continuousOn_piecewisePolyBasis (m : ℕ) (θ : ℝ) (c d : ℝ)
    (i : Fin (2 * m + 1)) : ContinuousOn (piecewisePolyBasis m θ i) (Icc c d) := by
  by_cases hi : (i : ℕ) ≤ m
  · have hfun : piecewisePolyBasis m θ i = fun t ↦ t ^ (i : ℕ) := by
      ext t; simp [piecewisePolyBasis, hi]
    rw [hfun]
    fun_prop
  · have hfun : piecewisePolyBasis m θ i = fun t ↦ truncatedPower θ ((i : ℕ) - m) t := by
      ext t; simp [piecewisePolyBasis, hi]
    rw [hfun]
    exact (continuous_truncatedPower θ ((i : ℕ) - m)).continuousOn

/-- Piecewise polynomial `S(A, t, θ) = a₀ + ∑_{j=1}^m a_j t^j + ∑_{k=1}^m a_{k+m} (max{0, t - θ})^k`
evaluated in the truncated-power basis. -/
noncomputable def piecewisePolyEval (m : ℕ) (A : EuclideanSpace ℝ (Fin (2 * m + 1)))
    (t θ : ℝ) : ℝ :=
  linearFormEval A (piecewisePolyBasis m θ) t

/-- Unfolding identity for `piecewisePolyEval`. -/
theorem piecewisePolyEval_def (m : ℕ) (A : EuclideanSpace ℝ (Fin (2 * m + 1))) (t θ : ℝ) :
    piecewisePolyEval m A t θ = linearFormEval A (piecewisePolyBasis m θ) t := by
  unfold piecewisePolyEval; rfl

/-- Explicit expansion of `piecewisePolyEval` into polynomial and truncated-power sums:
`S(A, t, θ) = A 0 + ∑ j : Fin m, A (j+1) t^(j+1) + ∑ k : Fin m, A (k+m+1) (max{0, t - θ})^(k+1)`. -/
theorem piecewisePolyEval_eq_sum (m : ℕ) (A : EuclideanSpace ℝ (Fin (2 * m + 1))) (t θ : ℝ) :
    piecewisePolyEval m A t θ =
      A 0 + (∑ j : Fin m, A ⟨j.1 + 1, by omega⟩ * t ^ (j.1 + 1)) +
        ∑ k : Fin m, A ⟨k.1 + 1 + m, by omega⟩ * (max 0 (t - θ)) ^ (k.1 + 1) := by
  rw [piecewisePolyEval_def, linearFormEval_def]
  have hsplit : ∑ i : Fin (2 * m + 1), A i * piecewisePolyBasis m θ i t =
      (∑ i : Fin (m + 1), A ⟨i.1, by omega⟩ * piecewisePolyBasis m θ ⟨i.1, by omega⟩ t) +
      ∑ k : Fin m,
        A ⟨k.1 + 1 + m, by omega⟩ * piecewisePolyBasis m θ ⟨k.1 + 1 + m, by omega⟩ t := by
    have hfin := Fin.sum_univ_add (a := m + 1) (b := m)
      (fun i : Fin ((m + 1) + m) ↦
        A ⟨i.1, by omega⟩ * piecewisePolyBasis m θ ⟨i.1, by omega⟩ t)
    have hcast : ∑ i : Fin (2 * m + 1), A i * piecewisePolyBasis m θ i t =
        ∑ i : Fin ((m + 1) + m),
          A ⟨i.1, by omega⟩ * piecewisePolyBasis m θ ⟨i.1, by omega⟩ t := by
      refine Finset.sum_equiv (Fin.castOrderIso (by omega)).toEquiv (by simp) fun i _ ↦ ?_
      rfl
    rw [hcast, hfin]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Fin.natAdd, Nat.add_comm, Nat.add_left_comm]
  rw [hsplit, Fin.sum_univ_succ]
  have hzero : A ⟨(0 : Fin (m + 1)).1, by omega⟩ *
      piecewisePolyBasis m θ ⟨(0 : Fin (m + 1)).1, by omega⟩ t = A 0 := by
    simp [piecewisePolyBasis]
  have hfirst :
      ∑ j : Fin m, A ⟨j.succ.1, by omega⟩ * piecewisePolyBasis m θ ⟨j.succ.1, by omega⟩ t =
        ∑ j : Fin m, A ⟨j.1 + 1, by omega⟩ * t ^ (j.1 + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.1 + 1 ≤ m := j.isLt
    simp [piecewisePolyBasis, hj]
  have hsecond : ∑ k : Fin m, A ⟨k.1 + 1 + m, by omega⟩ *
        piecewisePolyBasis m θ ⟨k.1 + 1 + m, by omega⟩ t =
      ∑ k : Fin m, A ⟨k.1 + 1 + m, by omega⟩ * (max 0 (t - θ)) ^ (k.1 + 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : ¬ (k.1 + 1 + m ≤ m) := by omega
    simp [piecewisePolyBasis, hk, truncatedPower]
  rw [hzero, hfirst, hsecond]

/-- Normalized denominator vector `(1, b₀, ..., b_{k-1}) ∈ ℝ^{k+1}` fixing the constant term of a
piecewise-polynomial denominator at `1`. -/
noncomputable def unitConstantVec {k : ℕ} (B : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm fun i ↦
    Fin.cases 1 (fun j ↦ B j) i

@[simp, grind =]
theorem unitConstantVec_zero {k : ℕ} (B : EuclideanSpace ℝ (Fin k)) :
    unitConstantVec B 0 = 1 := by
  unfold unitConstantVec; rfl

@[simp, grind =]
theorem unitConstantVec_succ {k : ℕ} (B : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    unitConstantVec B j.succ = B j := by
  simp [unitConstantVec]

/-- Ratio of two degree-2 piecewise polynomials with fixed knots `θ₁, θ₂` and denominator constant
term `1`:
`(a₀ + a₁ t + a₂ t² + a₃ max{0, t - θ₁} + a₄ max{0, t - θ₁}²) /
 (1 + b₁ t + b₂ t² + b₃ max{0, t - θ₂} + b₄ max{0, t - θ₂}²)`. -/
noncomputable def piecewisePolyDeg2Ratio (θ₁ θ₂ : ℝ)
    (AB : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 4)) (t : ℝ) : ℝ :=
  piecewisePolyEval 2 AB.1 t θ₁ / piecewisePolyEval 2 (unitConstantVec AB.2) t θ₂

/-- Unfolding identity for `piecewisePolyDeg2Ratio`. -/
theorem piecewisePolyDeg2Ratio_def (θ₁ θ₂ : ℝ)
    (AB : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    piecewisePolyDeg2Ratio θ₁ θ₂ AB t =
      piecewisePolyEval 2 AB.1 t θ₁ / piecewisePolyEval 2 (unitConstantVec AB.2) t θ₂ := by
  unfold piecewisePolyDeg2Ratio; rfl

/-- Strict positivity domain for the degree-2 piecewise-polynomial denominator on `[c, d]`. -/
def piecewisePolyDeg2PosDom (θ₂ c d : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {B | ∀ t ∈ Icc c d, 0 < piecewisePolyEval 2 (unitConstantVec B) t θ₂}

/-- Unfolding identity for `piecewisePolyDeg2PosDom`. -/
theorem piecewisePolyDeg2PosDom_def (θ₂ c d : ℝ) :
    piecewisePolyDeg2PosDom θ₂ c d =
      {B | ∀ t ∈ Icc c d, 0 < piecewisePolyEval 2 (unitConstantVec B) t θ₂} := by
  unfold piecewisePolyDeg2PosDom; rfl

/-- The denominator positivity domain `piecewisePolyDeg2PosDom θ₂ c d` is convex. -/
theorem convex_piecewisePolyDeg2PosDom (θ₂ c d : ℝ) :
    Convex ℝ (piecewisePolyDeg2PosDom θ₂ c d) := by
  intro B₁ hB₁ B₂ hB₂ a b ha hb hab t ht
  have hlin : unitConstantVec (a • B₁ + b • B₂) =
      a • unitConstantVec B₁ + b • unitConstantVec B₂ := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [hab]
  rw [piecewisePolyEval_def, hlin, linearFormEval_add, linearFormEval_smul, linearFormEval_smul]
  have h1 := hB₁ t ht
  have h2 := hB₂ t ht
  rw [piecewisePolyEval_def] at h1 h2
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, zero_add, one_mul]
    exact h2
  · have hm1 : 0 < a * linearFormEval (unitConstantVec B₁) (piecewisePolyBasis 2 θ₂) t :=
      mul_pos ha' h1
    have hm2 : 0 ≤ b * linearFormEval (unitConstantVec B₂) (piecewisePolyBasis 2 θ₂) t :=
      mul_nonneg hb (le_of_lt h2)
    linarith

private noncomputable def deg2NumAffine (θ₁ t : ℝ) :
    (EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 4)) →ᵃ[ℝ] ℝ :=
  ({ toFun := fun AB ↦ piecewisePolyEval 2 AB.1 t θ₁
     map_add' := fun x y ↦ by simp [piecewisePolyEval_def]
     map_smul' := fun r x ↦ by
       simp only [Prod.smul_fst, piecewisePolyEval_def, linearFormEval_smul, RingHom.id_apply,
         smul_eq_mul] } :
    (EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ] ℝ).toAffineMap

private noncomputable def deg2DenLinear (θ₂ t : ℝ) :
    (EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ] ℝ where
  toFun AB := ∑ j : Fin 4, AB.2 j * piecewisePolyBasis 2 θ₂ j.succ t
  map_add' x y := by
    simp only [Prod.snd_add, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      RingHom.id_apply]

private noncomputable def deg2DenAffine (θ₂ t : ℝ) :
    (EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 4)) →ᵃ[ℝ] ℝ :=
  (deg2DenLinear θ₂ t).toAffineMap +
    AffineMap.const ℝ (EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 4))
      (1 * piecewisePolyBasis 2 θ₂ 0 t)

private lemma deg2DenAffine_apply (θ₂ t : ℝ)
    (AB : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 4)) :
    deg2DenAffine θ₂ t AB = piecewisePolyEval 2 (unitConstantVec AB.2) t θ₂ := by
  rw [piecewisePolyEval_def, linearFormEval_def, Fin.sum_univ_succ, unitConstantVec_zero]
  simp only [unitConstantVec_succ]
  change deg2DenLinear θ₂ t AB + 1 * piecewisePolyBasis 2 θ₂ 0 t = _
  simp only [deg2DenLinear, LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- Quasilinearity of `piecewisePolyDeg2Ratio θ₁ θ₂` in `(A, B)` on
`Set.univ ×ˢ piecewisePolyDeg2PosDom θ₂ c d`. -/
theorem piecewisePolyDeg2Ratio_quasilinearOn (θ₁ θ₂ c d t : ℝ) (ht : t ∈ Icc c d) :
    QuasilinearOn ℝ ((univ : Set (EuclideanSpace ℝ (Fin 5))) ×ˢ piecewisePolyDeg2PosDom θ₂ c d)
      (fun AB ↦ piecewisePolyDeg2Ratio θ₁ θ₂ AB t) := by
  have hD : Convex ℝ
      ((univ : Set (EuclideanSpace ℝ (Fin 5))) ×ˢ piecewisePolyDeg2PosDom θ₂ c d) :=
    convex_univ.prod (convex_piecewisePolyDeg2PosDom θ₂ c d)
  have hpos : ∀ AB ∈ ((univ : Set (EuclideanSpace ℝ (Fin 5))) ×ˢ piecewisePolyDeg2PosDom θ₂ c d),
      0 < deg2DenAffine θ₂ t AB := fun AB hAB ↦ by
    rw [deg2DenAffine_apply]
    exact hAB.2 t ht
  have hfun : (fun AB ↦ piecewisePolyDeg2Ratio θ₁ θ₂ AB t) =
      fun AB ↦ deg2NumAffine θ₁ t AB / deg2DenAffine θ₂ t AB := by
    ext AB
    rw [piecewisePolyDeg2Ratio_def, deg2DenAffine_apply]
    rfl
  rw [hfun]
  exact Optimization.quasilinearOn_affineMap_div (deg2NumAffine θ₁ t) (deg2DenAffine θ₂ t) hD hpos

/-- Quasiconvexity of the Chebyshev approximation objective for `piecewisePolyDeg2Ratio θ₁ θ₂` on
`[c, d]`. -/
theorem piecewisePolyDeg2Obj_quasiconvexOn {f : ℝ → ℝ} (θ₁ θ₂ c d : ℝ) (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc c d)) :
    QuasiconvexOn ℝ ((univ : Set (EuclideanSpace ℝ (Fin 5))) ×ˢ piecewisePolyDeg2PosDom θ₂ c d)
      (Optimization.chebyshevDeviation (piecewisePolyDeg2Ratio θ₁ θ₂) f (Icc c d)) := by
  refine chebyshev_quasilinear_quasiconvexOn hcd hf (fun AB hAB ↦ ?_)
    (fun t ht ↦ piecewisePolyDeg2Ratio_quasilinearOn θ₁ θ₂ c d t ht)
  have hfun : piecewisePolyDeg2Ratio θ₁ θ₂ AB =
      fun t ↦ linearFormEval AB.1 (piecewisePolyBasis 2 θ₁) t /
        linearFormEval (unitConstantVec AB.2) (piecewisePolyBasis 2 θ₂) t :=
    funext (piecewisePolyDeg2Ratio_def θ₁ θ₂ AB)
  rw [hfun]
  exact (continuousOn_linearFormEval AB.1 (continuousOn_piecewisePolyBasis 2 θ₁ c d)).div
    (continuousOn_linearFormEval (unitConstantVec AB.2) (continuousOn_piecewisePolyBasis 2 θ₂ c d))
    fun t ht ↦ ne_of_gt (hAB.2 t ht)

/-- Multi-knot degree-1 piecewise polynomial with `k` fixed knots `θ : Fin k → ℝ`:
`a₀ + a₁ t + ∑_{j=0}^{k-1} c_j max{0, t - θ_j}`. -/
noncomputable def multiKnotLinearEval {k : ℕ} (a₀ a₁ : ℝ) (c : Fin k → ℝ)
    (θ : Fin k → ℝ) (t : ℝ) : ℝ :=
  a₀ + a₁ * t + ∑ j : Fin k, c j * max 0 (t - θ j)

/-- Unfolding identity for `multiKnotLinearEval`. -/
theorem multiKnotLinearEval_def {k : ℕ} (a₀ a₁ : ℝ) (c : Fin k → ℝ)
    (θ : Fin k → ℝ) (t : ℝ) :
    multiKnotLinearEval a₀ a₁ c θ t = a₀ + a₁ * t + ∑ j : Fin k, c j * max 0 (t - θ j) := by
  unfold multiKnotLinearEval; rfl

/-- Continuity of `t ↦ multiKnotLinearEval a₀ a₁ c θ t` on `ℝ`. -/
theorem continuous_multiKnotLinearEval {k : ℕ} (a₀ a₁ : ℝ) (c : Fin k → ℝ) (θ : Fin k → ℝ) :
    Continuous (multiKnotLinearEval a₀ a₁ c θ) := by
  have hfun : multiKnotLinearEval a₀ a₁ c θ =
      fun t ↦ a₀ + a₁ * t + ∑ j : Fin k, c j * max 0 (t - θ j) :=
    funext (multiKnotLinearEval_def a₀ a₁ c θ)
  rw [hfun]
  fun_prop

/-- Ratio of two degree-1 piecewise polynomials with 3 fixed numerator knots `θnum` and 3 fixed
denominator knots `θden`, with denominator constant term fixed at `1`. -/
noncomputable def piecewisePolyDeg1MultiKnotRatio (θnum θden : Fin 3 → ℝ)
    (AB : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 4)) (t : ℝ) : ℝ :=
  multiKnotLinearEval (AB.1 0) (AB.1 1) (fun j : Fin 3 ↦ AB.1 ⟨j.1 + 2, by omega⟩) θnum t /
  multiKnotLinearEval 1 (AB.2 0) (fun j : Fin 3 ↦ AB.2 j.succ) θden t

/-- Unfolding identity for `piecewisePolyDeg1MultiKnotRatio`. -/
theorem piecewisePolyDeg1MultiKnotRatio_def (θnum θden : Fin 3 → ℝ)
    (AB : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    piecewisePolyDeg1MultiKnotRatio θnum θden AB t =
      multiKnotLinearEval (AB.1 0) (AB.1 1) (fun j : Fin 3 ↦ AB.1 ⟨j.1 + 2, by omega⟩) θnum t /
      multiKnotLinearEval 1 (AB.2 0) (fun j : Fin 3 ↦ AB.2 j.succ) θden t := by
  unfold piecewisePolyDeg1MultiKnotRatio; rfl

/-- Strict positivity domain on `[c, d]` for the 3-knot degree-1 denominator with constant term
fixed at `1`. -/
def piecewisePolyDeg1MultiKnotPosDom (θden : Fin 3 → ℝ) (c d : ℝ) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  {B | ∀ t ∈ Icc c d, 0 < multiKnotLinearEval 1 (B 0) (fun j : Fin 3 ↦ B j.succ) θden t}

/-- Unfolding identity for `piecewisePolyDeg1MultiKnotPosDom`. -/
theorem piecewisePolyDeg1MultiKnotPosDom_def (θden : Fin 3 → ℝ) (c d : ℝ) :
    piecewisePolyDeg1MultiKnotPosDom θden c d =
      {B | ∀ t ∈ Icc c d, 0 < multiKnotLinearEval 1 (B 0) (fun j : Fin 3 ↦ B j.succ) θden t} := by
  unfold piecewisePolyDeg1MultiKnotPosDom; rfl

/-- The denominator positivity domain `piecewisePolyDeg1MultiKnotPosDom θden c d` is convex. -/
theorem convex_piecewisePolyDeg1MultiKnotPosDom (θden : Fin 3 → ℝ) (c d : ℝ) :
    Convex ℝ (piecewisePolyDeg1MultiKnotPosDom θden c d) := by
  intro B₁ hB₁ B₂ hB₂ a b ha hb hab t ht
  have h1 := hB₁ t ht
  have h2 := hB₂ t ht
  rw [multiKnotLinearEval_def] at h1 h2 ⊢
  have hcomb :
      1 + (a • B₁ + b • B₂) 0 * t +
          ∑ j : Fin 3, (a • B₁ + b • B₂) j.succ * max 0 (t - θden j) =
        a * (1 + B₁ 0 * t + ∑ j : Fin 3, B₁ j.succ * max 0 (t - θden j)) +
        b * (1 + B₂ 0 * t + ∑ j : Fin 3, B₂ j.succ * max 0 (t - θden j)) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    have h1ab : (1 : ℝ) = a + b := hab.symm
    linarith
  rw [hcomb]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, zero_add, one_mul]
    exact h2
  · have hm1 : 0 < a * (1 + B₁ 0 * t + ∑ j : Fin 3, B₁ j.succ * max 0 (t - θden j)) :=
      mul_pos ha' h1
    have hm2 : 0 ≤ b * (1 + B₂ 0 * t + ∑ j : Fin 3, B₂ j.succ * max 0 (t - θden j)) :=
      mul_nonneg hb (le_of_lt h2)
    linarith

private noncomputable def deg1NumAffine (θnum : Fin 3 → ℝ) (t : ℝ) :
    (EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 4)) →ᵃ[ℝ] ℝ :=
  ({ toFun := fun AB ↦
       multiKnotLinearEval (AB.1 0) (AB.1 1) (fun j : Fin 3 ↦ AB.1 ⟨j.1 + 2, by omega⟩) θnum t
     map_add' := fun x y ↦ by
       simp only [multiKnotLinearEval_def, Prod.fst_add, PiLp.add_apply, add_mul,
         Finset.sum_add_distrib]
       ring
     map_smul' := fun r x ↦ by
       simp only [multiKnotLinearEval_def, Prod.smul_fst, PiLp.smul_apply, smul_eq_mul,
         RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
       ring } :
    (EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ] ℝ).toAffineMap

private noncomputable def deg1DenLinear (θden : Fin 3 → ℝ) (t : ℝ) :
    (EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ] ℝ where
  toFun AB := AB.2 0 * t + ∑ j : Fin 3, AB.2 j.succ * max 0 (t - θden j)
  map_add' x y := by
    simp only [Prod.snd_add, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      ← Finset.mul_sum]
    ring

private noncomputable def deg1DenAffine (θden : Fin 3 → ℝ) (t : ℝ) :
    (EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 4)) →ᵃ[ℝ] ℝ :=
  (deg1DenLinear θden t).toAffineMap +
    AffineMap.const ℝ (EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 4)) 1

private lemma deg1DenAffine_apply (θden : Fin 3 → ℝ) (t : ℝ)
    (AB : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 4)) :
    deg1DenAffine θden t AB =
      multiKnotLinearEval 1 (AB.2 0) (fun j : Fin 3 ↦ AB.2 j.succ) θden t := by
  rw [multiKnotLinearEval_def]
  change deg1DenLinear θden t AB + 1 = _
  simp only [deg1DenLinear, LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- Quasilinearity of `piecewisePolyDeg1MultiKnotRatio θnum θden` in `(A, B)` on
`Set.univ ×ˢ piecewisePolyDeg1MultiKnotPosDom θden c d`. -/
theorem piecewisePolyDeg1MultiKnotRatio_quasilinearOn (θnum θden : Fin 3 → ℝ) (c d t : ℝ)
    (ht : t ∈ Icc c d) :
    QuasilinearOn ℝ
      ((univ : Set (EuclideanSpace ℝ (Fin 5))) ×ˢ piecewisePolyDeg1MultiKnotPosDom θden c d)
      (fun AB ↦ piecewisePolyDeg1MultiKnotRatio θnum θden AB t) := by
  have hD : Convex ℝ
      ((univ : Set (EuclideanSpace ℝ (Fin 5))) ×ˢ piecewisePolyDeg1MultiKnotPosDom θden c d) :=
    convex_univ.prod (convex_piecewisePolyDeg1MultiKnotPosDom θden c d)
  have hpos : ∀ AB ∈
      ((univ : Set (EuclideanSpace ℝ (Fin 5))) ×ˢ piecewisePolyDeg1MultiKnotPosDom θden c d),
      0 < deg1DenAffine θden t AB := fun AB hAB ↦ by
    rw [deg1DenAffine_apply]
    exact hAB.2 t ht
  have hfun : (fun AB ↦ piecewisePolyDeg1MultiKnotRatio θnum θden AB t) =
      fun AB ↦ deg1NumAffine θnum t AB / deg1DenAffine θden t AB := by
    ext AB
    rw [piecewisePolyDeg1MultiKnotRatio_def, deg1DenAffine_apply]
    rfl
  rw [hfun]
  exact Optimization.quasilinearOn_affineMap_div (deg1NumAffine θnum t) (deg1DenAffine θden t)
    hD hpos

/-- Quasiconvexity of the Chebyshev approximation objective for
`piecewisePolyDeg1MultiKnotRatio θnum θden` on `[c, d]`. -/
theorem piecewisePolyDeg1MultiKnotObj_quasiconvexOn {f : ℝ → ℝ} (θnum θden : Fin 3 → ℝ)
    (c d : ℝ) (hcd : c ≤ d) (hf : ContinuousOn f (Icc c d)) :
    QuasiconvexOn ℝ
      ((univ : Set (EuclideanSpace ℝ (Fin 5))) ×ˢ piecewisePolyDeg1MultiKnotPosDom θden c d)
      (Optimization.chebyshevDeviation
        (piecewisePolyDeg1MultiKnotRatio θnum θden) f (Icc c d)) := by
  refine chebyshev_quasilinear_quasiconvexOn hcd hf (fun AB hAB ↦ ?_)
    (fun t ht ↦ piecewisePolyDeg1MultiKnotRatio_quasilinearOn θnum θden c d t ht)
  have hfun : piecewisePolyDeg1MultiKnotRatio θnum θden AB =
      fun t ↦
        multiKnotLinearEval (AB.1 0) (AB.1 1) (fun j : Fin 3 ↦ AB.1 ⟨j.1 + 2, by omega⟩) θnum t /
        multiKnotLinearEval 1 (AB.2 0) (fun j : Fin 3 ↦ AB.2 j.succ) θden t :=
    funext (piecewisePolyDeg1MultiKnotRatio_def θnum θden AB)
  rw [hfun]
  exact (continuous_multiKnotLinearEval _ _ _ _).continuousOn.div
    (continuous_multiKnotLinearEval _ _ _ _).continuousOn
    fun t ht ↦ ne_of_gt (hAB.2 t ht)

/-- The non-Lipschitz continuous target function `f(t) = sqrt |t - 1/4|` on `[-1, 1]`. -/
noncomputable def section5Target (t : ℝ) : ℝ :=
  Real.sqrt |t - (1 : ℝ) / 4|

/-- Unfolding identity for `section5Target`. -/
theorem section5Target_def (t : ℝ) :
    section5Target t = Real.sqrt |t - (1 : ℝ) / 4| := by
  unfold section5Target; rfl

/-- Continuity of `section5Target` on `[-1, 1]`. -/
theorem continuousOn_section5Target : ContinuousOn section5Target (Icc (-1) 1) := by
  have hfun : section5Target = fun t ↦ Real.sqrt |t - (1 : ℝ) / 4| := funext section5Target_def
  rw [hfun]
  fun_prop

/-- `section5Target` is non-Lipschitz on `[-1, 1]` around `t = 1/4`: no `L ≥ 0` bounds
`|f(t) - f(1/4)| ≤ L |t - 1/4|` on `[-1, 1]`. -/
theorem not_lipschitzWith_section5Target :
    ¬ ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
      |section5Target t - section5Target (1 / 4)| ≤ L * |t - 1 / 4| := by
  rintro ⟨L, _, hbound⟩
  set ε : ℝ := min (1 / 4) (1 / (4 * (L + 1) ^ 2))
  have hε_pos : 0 < ε := by positivity
  have hε_mem : (1 / 4 + ε) ∈ Icc (-1 : ℝ) 1 := by
    have : ε ≤ 1 / 4 := min_le_left _ _
    constructor <;> linarith
  have h := hbound (1 / 4 + ε) hε_mem
  have htarget_quarter : section5Target (1 / 4) = 0 := by
    simp [section5Target_def]
  have hdiff : section5Target (1 / 4 + ε) = Real.sqrt ε := by
    simp only [section5Target_def, add_sub_cancel_left, abs_of_pos hε_pos]
  rw [htarget_quarter, sub_zero, hdiff, abs_of_nonneg (Real.sqrt_nonneg _), add_sub_cancel_left,
    abs_of_pos hε_pos] at h
  have hsq : ε ≤ L ^ 2 * ε ^ 2 := by
    calc ε = Real.sqrt ε ^ 2 := (Real.sq_sqrt hε_pos.le).symm
      _ ≤ (L * ε) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg ε]) h
      _ = L ^ 2 * ε ^ 2 := by ring
  have hdiv : 1 ≤ L ^ 2 * ε := by
    nlinarith
  have hε_le : ε ≤ 1 / (4 * (L + 1) ^ 2) := min_le_right _ _
  have hlt : L ^ 2 * ε < 1 := by
    calc L ^ 2 * ε ≤ L ^ 2 * (1 / (4 * (L + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hε_le (sq_nonneg _)
      _ < (L + 1) ^ 2 * (1 / (4 * (L + 1) ^ 2)) := by
        have hsq_lt : L ^ 2 < (L + 1) ^ 2 := by nlinarith
        exact mul_lt_mul_of_pos_right hsq_lt (by positivity)
      _ = 1 / 4 := by
        have hLp : (L + 1) ^ 2 ≠ 0 := by positivity
        field_simp [hLp]
      _ < 1 := by norm_num
  linarith

/-- Non-vacuity witness on the intended domain of piecewise-polynomial ratio approximation on
`[-1, 1]`: the zero denominator parameter `B = 0` lies in `piecewisePolyDeg2PosDom θ₂ (-1) 1`
(since the normalized denominator evaluates identically to `1 > 0`), and `(A = 0, B = 0)` achieves
exact Chebyshev deviation `sqrt(5/4)` from `section5Target` on `[-1, 1]`. -/
theorem intendedDomain_section5_witness (θ₁ θ₂ : ℝ) :
    let AB₀ : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 4) := (0, 0)
    AB₀.2 ∈ piecewisePolyDeg2PosDom θ₂ (-1) 1 ∧
      Optimization.chebyshevDeviation (piecewisePolyDeg2Ratio θ₁ θ₂) section5Target
        (Icc (-1) 1) AB₀ = Real.sqrt (5 / 4) := by
  intro AB₀
  have hdenom :
      ∀ t, piecewisePolyEval 2 (unitConstantVec (0 : EuclideanSpace ℝ (Fin 4))) t θ₂ = 1 := by
    intro t
    rw [piecewisePolyEval_def, linearFormEval_def, Fin.sum_univ_succ]
    simp [unitConstantVec_zero, unitConstantVec_succ, piecewisePolyBasis]
  have hB₀ : AB₀.2 ∈ piecewisePolyDeg2PosDom θ₂ (-1) 1 := by
    intro t _
    rw [hdenom t]
    norm_num
  have hnum : ∀ t, piecewisePolyEval 2 (0 : EuclideanSpace ℝ (Fin 5)) t θ₁ = 0 := by
    intro t
    rw [piecewisePolyEval_def, linearFormEval_def]
    simp
  have hratio : ∀ t, piecewisePolyDeg2Ratio θ₁ θ₂ AB₀ t = 0 := fun t ↦ by
    rw [piecewisePolyDeg2Ratio_def, hnum t, hdenom t, zero_div]
  refine ⟨hB₀, ?_⟩
  rw [Optimization.chebyshevDeviation_def]
  have hIcc : (Icc (-1 : ℝ) 1).Nonempty := nonempty_Icc.mpr (by norm_num)
  refine le_antisymm ?_ ?_
  · refine csSup_le (hIcc.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [hratio t, zero_sub, abs_neg, section5Target_def, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · have hcont : ContinuousOn (fun t ↦ |piecewisePolyDeg2Ratio θ₁ θ₂ AB₀ t - section5Target t|)
        (Icc (-1 : ℝ) 1) := by
      have hfun : (fun t ↦ |piecewisePolyDeg2Ratio θ₁ θ₂ AB₀ t - section5Target t|) =
          fun t ↦ |0 - section5Target t| := funext fun t ↦ by rw [hratio t]
      rw [hfun]
      exact (continuousOn_const.sub continuousOn_section5Target).abs
    have hbdd : BddAbove ((fun t ↦ |piecewisePolyDeg2Ratio θ₁ θ₂ AB₀ t - section5Target t|) ''
        Icc (-1 : ℝ) 1) := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    have hmem : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    calc Real.sqrt (5 / 4) = |piecewisePolyDeg2Ratio θ₁ θ₂ AB₀ (-1) - section5Target (-1)| := by
          rw [hratio (-1), zero_sub, abs_neg, section5Target_def,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          congr 1
          norm_num
      _ ≤ sSup ((fun t ↦ |piecewisePolyDeg2Ratio θ₁ θ₂ AB₀ t - section5Target t|) ''
            Icc (-1 : ℝ) 1) :=
          le_csSup hbdd ⟨-1, hmem, rfl⟩

end PiecewiseRatio

end Papers.arxiv_2011_07731
