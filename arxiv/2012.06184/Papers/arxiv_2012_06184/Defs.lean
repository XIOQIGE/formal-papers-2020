/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Analysis.Fourier.TakenakaMalmquist

import Mathlib.Analysis.Complex.AbsMax

/-!
# Foundations for Best Rational and Blaschke Approximation in `H²(𝔻)`

Core definitions and foundational API for Yan-Bo Wang and Tao Qian, *Pseudo-hyperbolic distance and
$n$-best rational approximation in $\mathbb{H}^2$ space* (`arXiv:2012.06184v1`,
`main.tex`), built directly on `TauCeti.HardySpace` and
`TauCeti.takenakaMalmquist`.

## Main declarations

* `Papers.arxiv_2012_06184.circleOfDiffContOnCl`,
  `Papers.arxiv_2012_06184.multiplierOfDiffContOnCl`,
  `Papers.arxiv_2012_06184.hardyOfDiffContOnCl`: canonical lifting of functions holomorphic on
  `Metric.ball 0 1` and continuous on `Metric.closedBall 0 1`
  (`DiffContOnCl ℂ F (Metric.ball 0 1)`) into `hardyMultiplierAlgebra` and `TauCeti.HardySpace`,
  with boundary `L²` trace, `diskFunction` identification, algebraic linearity, norm identity, and
  explicit `DiffContOnCl` realizations of normalized Szegő kernels and Takenaka–Malmquist vectors.
* `Papers.arxiv_2012_06184.starProjection_takenakaMalmquistSpan_eq_sum`,
  `Papers.arxiv_2012_06184.starProjection_orthogonal_takenakaMalmquistSpan_eq_sub`,
  `Papers.arxiv_2012_06184.norm_sq_starProjection_takenakaMalmquistSpan`,
  `Papers.arxiv_2012_06184.norm_sq_sub_starProjection_takenakaMalmquistSpan`,
  `Papers.arxiv_2012_06184.continuous_starProjection_takenakaMalmquistSpan`: orthogonal projection,
  Pythagorean norm, step-up `Fin.snoc`, permutation invariance, and pole-continuity formulas for
  `takenakaMalmquistSpan`.
* `Papers.arxiv_2012_06184.IsBlaschkeForm`, `Papers.arxiv_2012_06184.IsNondegenBlaschkeForm`,
  `Papers.arxiv_2012_06184.IsBestBlaschkeApprox`: $n$-Blaschke forms, non-degenerate $n$-Blaschke
  forms, and $n$-best Blaschke form approximations in `TauCeti.HardySpace`.
* `Papers.arxiv_2012_06184.polyHardy`, `Papers.arxiv_2012_06184.IsAdmissibleRationalPair`,
  `Papers.arxiv_2012_06184.rationalHardy`, `Papers.arxiv_2012_06184.IsBestRationalApprox`:
  polynomial Hardy elements (with `L²`-density
  `Papers.arxiv_2012_06184.exists_polyHardy_norm_sub_lt`), $n$-admissible coprime rational pairs
  with denominator zeros in `{z : ℂ | 1 < ‖z‖}`, rational Hardy embeddings, and $n$-best rational
  approximation.
* Positive, negative, and joint non-vacuity witnesses
  (`Papers.arxiv_2012_06184.isAdmissibleRationalPair_one_one`,
  `Papers.arxiv_2012_06184.not_isAdmissibleRationalPair_boundary_root`,
  `Papers.arxiv_2012_06184.not_isAdmissibleRationalPair_common_root`,
  `Papers.arxiv_2012_06184.not_isBlaschkeForm_hardyBasis_one_one`,
  `Papers.arxiv_2012_06184.isBestBlaschkeApprox_zero_zero_hardyBasis_one`,
  `Papers.arxiv_2012_06184.isBestRationalApprox_hardyBasis_one`).

## Source correspondence

* `main.tex` (Section 1):
  - Section 1 (lines 152–155): `TauCeti.HardySpace` and inner product on `AddCircle.haarAddCircle`.
  - $n$-admissible pair & Eq. (1): `Papers.arxiv_2012_06184.IsAdmissibleRationalPair`,
    `Papers.arxiv_2012_06184.rationalHardy`, `Papers.arxiv_2012_06184.IsBestRationalApprox`.
  - Eqs. (2)–(3) (lines 161–177): `TauCeti.takenakaMalmquist`,
    `Papers.arxiv_2012_06184.IsBlaschkeForm`,
    `Papers.arxiv_2012_06184.IsNondegenBlaschkeForm`.
  - Eq. (4) & Eq. (8) (lines 178–188, 215–227):
    `Papers.arxiv_2012_06184.starProjection_takenakaMalmquistSpan_eq_sum`,
    `Papers.arxiv_2012_06184.norm_sq_sub_starProjection_takenakaMalmquistSpan`,
    `Papers.arxiv_2012_06184.IsBestBlaschkeApprox`.

## Formalization notes

* Line 152 of `main.tex` writes $\sum_{k=1}^{\infty} c_k z^k$ for $\mathbb{H}^2(\mathbb{D})$,
  whereas line 191 refers to the $0$-th Fourier coefficient $c_0$; `TauCeti.HardySpace` includes
  all modes $k \ge 0$.
* Line 155 of `main.tex` uses the standard mathematics convention $\langle f, g \rangle =
  (2\pi)^{-1} \int_0^{2\pi} f(e^{it}) \overline{g(e^{it})}\,dt$ (linear in the first argument,
  conjugate-linear in the second), whereas Mathlib/TauCeti `⟪f, g⟫_ℂ` is conjugate-linear in the
  first argument and linear in the second; coefficients in orthogonal expansions are accordingly
  written `⟪E_k, f⟫_ℂ • E_k`.
* Line 156 of `main.tex` states "zeros of $q$ are in the exterior of $\mathbb{D}$"; for $p/q$ to
  lie in $\mathbb{H}^2(\mathbb{D})$ (and to match Blaschke poles $1/\overline{a_k}$), this means
  `1 < ‖z‖` (the topological exterior of $\mathbb{D}$), since boundary roots on `‖z‖ = 1` fail
  $L^2(\mathbb{T})$ integrability.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Submodule Topology TauCeti
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2012_06184

/-! ### Private circle and radial sequence helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT
private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma cont_toC : Continuous toC :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [radialSeq]
  linarith

private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 :=
  sub_lt_self 1 (by positivity)

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma toeplitz_one_eq_id :
    toeplitz (1 : LinfT) = ContinuousLinearMap.id ℂ HardySpace := by
  rw [show (1 : LinfT) = algebraMap ℂ LinfT 1 from (map_one (algebraMap ℂ LinfT)).symm,
    toeplitz_algebraMap, one_smul]

private lemma coe_toeplitz_toLp_hardyBasis_zero {c : C(UnitAddCircle, ℂ)}
    (hc : ContinuousMap.toLp (E := ℂ) ∞ μT ℂ c ∈ hardyMultiplierAlgebra) :
    ((toeplitz (ContinuousMap.toLp (E := ℂ) ∞ μT ℂ c) (hardyBasis 0) : HardySpace) : L2T) =
      ContinuousMap.toLp (E := ℂ) 2 μT ℂ c := by
  apply Lp.ext
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hc]
  filter_upwards [Lp.multiplicationOperator_ae (ContinuousMap.toLp (E := ℂ) ∞ μT ℂ c)
      ((hardyBasis 0 : HardySpace) : L2T),
    ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ) μT c,
    ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μT c,
    coeFn_fourierLp (T := 1) 2 0] with t hm hinf h2 h0
  rw [hm, hinf, h2, coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, h0, fourier_zero,
    smul_eq_mul, mul_one]

/-! ### Lifting `DiffContOnCl` functions into `HardySpace` -/

section DiffContOnClLift

/-- The continuous boundary restriction `t ↦ F (AddCircle.toCircle t)` of a function `F : ℂ → ℂ`
that is continuous on `Metric.closedBall 0 1` and holomorphic on `Metric.ball 0 1`. -/
def circleOfDiffContOnCl {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) :
    C(UnitAddCircle, ℂ) where
  toFun t := F (AddCircle.toCircle t : ℂ)
  continuous_toFun :=
    hF.continuousOn_ball.comp_continuous cont_toC
      fun _ ↦ mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le

/-- Defining formula for `TauCeti.circleOfDiffContOnCl`. -/
theorem circleOfDiffContOnCl_def {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) :
    (circleOfDiffContOnCl hF : UnitAddCircle → ℂ) =
      fun t ↦ F (AddCircle.toCircle t : ℂ) := by
  rfl

/-- Pointwise evaluation of `TauCeti.circleOfDiffContOnCl`. -/
@[simp, grind =]
theorem circleOfDiffContOnCl_apply {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1))
    (t : UnitAddCircle) :
    circleOfDiffContOnCl hF t = F (AddCircle.toCircle t : ℂ) := by
  rfl

/-- The boundary trace of `F` (`DiffContOnCl ℂ F (Metric.ball 0 1)`) as an `L∞` circle
symbol. -/
def multiplierOfDiffContOnCl {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  ContinuousMap.toLp (E := ℂ) ∞ AddCircle.haarAddCircle ℂ (circleOfDiffContOnCl hF)

/-- Defining formula for `TauCeti.multiplierOfDiffContOnCl`. -/
theorem multiplierOfDiffContOnCl_def {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) :
    multiplierOfDiffContOnCl hF =
      ContinuousMap.toLp (E := ℂ) ∞ AddCircle.haarAddCircle ℂ (circleOfDiffContOnCl hF) := by
  rfl

/-- Almost-everywhere evaluation of `TauCeti.multiplierOfDiffContOnCl`. -/
theorem coeFn_multiplierOfDiffContOnCl {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) :
    (multiplierOfDiffContOnCl hF : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      circleOfDiffContOnCl hF := by
  rw [multiplierOfDiffContOnCl_def]
  exact ContinuousMap.coeFn_toLp AddCircle.haarAddCircle (circleOfDiffContOnCl hF)

private lemma multiplierOfDiffContOnCl_spec {F : ℂ → ℂ}
    (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) :
    multiplierOfDiffContOnCl hF ∈ hardyMultiplierAlgebra ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        (toeplitz (multiplierOfDiffContOnCl hF) (hardyBasis 0)).diskFunction w = F w := by
  obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hF.continuousOn_ball.norm
  have hM : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖F w‖ ≤ ‖F w₀‖ := fun w hw ↦
    hmax (Metric.ball_subset_closedBall hw)
  refine mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae hF.differentiableOn hM
    radialSeq_pos radialSeq_lt_one tendsto_radialSeq ?_
  filter_upwards [coeFn_multiplierOfDiffContOnCl hF] with t ht
  have hct : ContinuousWithinAt F (Metric.closedBall 0 1) (toC t) :=
    hF.continuousOn_ball (toC t) (mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le)
  have hlim : Tendsto (fun n ↦ (radialSeq n : ℂ) * toC t) atTop (𝓝 (toC t)) := by
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_radialSeq).mul
      (tendsto_const_nhds (x := toC t))
    simpa only [Function.comp_apply, Complex.ofReal_one, one_mul] using h
  have hmem : ∀ n, (radialSeq n : ℂ) * toC t ∈ Metric.closedBall (0 : ℂ) 1 := fun n ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_of_nonneg (radialSeq_pos n).le]
    exact (radialSeq_lt_one n).le
  have hlim' := hct.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    hlim (Eventually.of_forall hmem))
  rw [ht, circleOfDiffContOnCl_apply]
  exact hlim'

/-- The boundary symbol `multiplierOfDiffContOnCl hF` lies in `hardyMultiplierAlgebra`. -/
theorem multiplierOfDiffContOnCl_mem_hardyMultiplierAlgebra {F : ℂ → ℂ}
    (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) :
    multiplierOfDiffContOnCl hF ∈ hardyMultiplierAlgebra :=
  (multiplierOfDiffContOnCl_spec hF).1

/-- Canonical lift of a function `F : ℂ → ℂ` holomorphic on `Metric.ball 0 1` and continuous on
`Metric.closedBall 0 1` (`DiffContOnCl ℂ F (Metric.ball 0 1)`) into `TauCeti.HardySpace`. -/
def hardyOfDiffContOnCl {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) : HardySpace :=
  toeplitz (multiplierOfDiffContOnCl hF) (hardyBasis 0)

/-- Defining formula for `TauCeti.hardyOfDiffContOnCl`. -/
theorem hardyOfDiffContOnCl_def {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) :
    hardyOfDiffContOnCl hF = toeplitz (multiplierOfDiffContOnCl hF) (hardyBasis 0) := by
  rfl

/-- On the open unit disc, the disc function of `hardyOfDiffContOnCl hF` agrees with `F`. -/
@[simp, grind =]
theorem diskFunction_hardyOfDiffContOnCl {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1))
    {w : ℂ} (hw : ‖w‖ < 1) :
    (hardyOfDiffContOnCl hF).diskFunction w = F w := by
  rw [hardyOfDiffContOnCl_def]
  exact (multiplierOfDiffContOnCl_spec hF).2 w (mem_ball_zero_iff.mpr hw)

/-- In `L²(UnitAddCircle)`, `hardyOfDiffContOnCl hF` equals the `L²` class of the continuous
boundary restriction `circleOfDiffContOnCl hF`. -/
theorem coe_hardyOfDiffContOnCl_eq_toLp {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) :
    ((hardyOfDiffContOnCl hF : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ (circleOfDiffContOnCl hF) := by
  rw [hardyOfDiffContOnCl_def, multiplierOfDiffContOnCl_def]
  exact coe_toeplitz_toLp_hardyBasis_zero
    (multiplierOfDiffContOnCl_def hF ▸ multiplierOfDiffContOnCl_mem_hardyMultiplierAlgebra hF)

/-- Almost everywhere on `UnitAddCircle`, `hardyOfDiffContOnCl hF` agrees with
`t ↦ F (AddCircle.toCircle t)`. -/
theorem coe_hardyOfDiffContOnCl_ae {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) :
    ((hardyOfDiffContOnCl hF : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[
      AddCircle.haarAddCircle (T := 1)]
      fun t ↦ F (AddCircle.toCircle t : ℂ) := by
  rw [coe_hardyOfDiffContOnCl_eq_toLp hF]
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μT
    (circleOfDiffContOnCl hF)] with t ht
  rw [ht, circleOfDiffContOnCl_apply]

/-- A Hardy function equals `hardyOfDiffContOnCl hF` if and only if its disc function agrees with
`F` on `Metric.ball 0 1`. -/
theorem hardyOfDiffContOnCl_eq_iff {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1))
    (g : HardySpace) :
    hardyOfDiffContOnCl hF = g ↔ ∀ w ∈ Metric.ball (0 : ℂ) 1, g.diskFunction w = F w := by
  constructor
  · rintro rfl w hw
    exact diskFunction_hardyOfDiffContOnCl hF (mem_ball_zero_iff.mp hw)
  · intro hg
    rw [← sub_eq_zero, ← HardySpace.eqOn_diskFunction_zero_iff]
    intro w hw
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    rw [sub_eq_add_neg, HardySpace.diskFunction_add _ _ hw', ← neg_one_smul ℂ g,
      HardySpace.diskFunction_smul, diskFunction_hardyOfDiffContOnCl hF hw', hg w hw,
      Pi.zero_apply]
    ring

/-- Congruence for `hardyOfDiffContOnCl` from agreement on `Metric.ball 0 1`. -/
theorem hardyOfDiffContOnCl_congr {F₁ F₂ : ℂ → ℂ}
    (hF₁ : DiffContOnCl ℂ F₁ (Metric.ball 0 1)) (hF₂ : DiffContOnCl ℂ F₂ (Metric.ball 0 1))
    (h : Set.EqOn F₁ F₂ (Metric.ball 0 1)) :
    hardyOfDiffContOnCl hF₁ = hardyOfDiffContOnCl hF₂ := by
  rw [hardyOfDiffContOnCl_eq_iff]
  intro w hw
  rw [diskFunction_hardyOfDiffContOnCl hF₂ (mem_ball_zero_iff.mp hw), h hw]

/-- Congruence for `hardyOfDiffContOnCl` from agreement on the unit circle `Metric.sphere 0 1`. -/
theorem hardyOfDiffContOnCl_congr_sphere {F₁ F₂ : ℂ → ℂ}
    (hF₁ : DiffContOnCl ℂ F₁ (Metric.ball 0 1)) (hF₂ : DiffContOnCl ℂ F₂ (Metric.ball 0 1))
    (h : Set.EqOn F₁ F₂ (Metric.sphere 0 1)) :
    hardyOfDiffContOnCl hF₁ = hardyOfDiffContOnCl hF₂ := by
  refine hardyOfDiffContOnCl_congr hF₁ hF₂ (eqOn_of_eqOn_frontier isBounded_ball hF₁ hF₂ ?_)
  rwa [frontier_ball (0 : ℂ) one_ne_zero]

@[simp]
theorem hardyOfDiffContOnCl_zero :
    hardyOfDiffContOnCl (diffContOnCl_const (𝕜 := ℂ) (c := (0 : ℂ)) (s := Metric.ball 0 1)) =
      0 := by
  rw [hardyOfDiffContOnCl_eq_iff]
  intro w _
  simp

theorem hardyOfDiffContOnCl_const (c : ℂ) :
    hardyOfDiffContOnCl (diffContOnCl_const (𝕜 := ℂ) (c := c) (s := Metric.ball 0 1)) =
      c • hardyBasis 0 := by
  rw [hardyOfDiffContOnCl_eq_iff]
  intro w _
  simp [HardySpace.diskFunction_smul]

theorem hardyOfDiffContOnCl_add {F₁ F₂ : ℂ → ℂ}
    (hF₁ : DiffContOnCl ℂ F₁ (Metric.ball 0 1)) (hF₂ : DiffContOnCl ℂ F₂ (Metric.ball 0 1)) :
    hardyOfDiffContOnCl (hF₁.add hF₂) = hardyOfDiffContOnCl hF₁ + hardyOfDiffContOnCl hF₂ := by
  rw [hardyOfDiffContOnCl_eq_iff]
  intro w hw
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  rw [HardySpace.diskFunction_add _ _ hw', diskFunction_hardyOfDiffContOnCl hF₁ hw',
    diskFunction_hardyOfDiffContOnCl hF₂ hw', Pi.add_apply]

theorem hardyOfDiffContOnCl_neg {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) :
    hardyOfDiffContOnCl hF.neg = -hardyOfDiffContOnCl hF := by
  rw [hardyOfDiffContOnCl_eq_iff]
  intro w hw
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  rw [← neg_one_smul ℂ (hardyOfDiffContOnCl hF), HardySpace.diskFunction_smul,
    diskFunction_hardyOfDiffContOnCl hF hw', Pi.neg_apply]
  ring

theorem hardyOfDiffContOnCl_sub {F₁ F₂ : ℂ → ℂ}
    (hF₁ : DiffContOnCl ℂ F₁ (Metric.ball 0 1)) (hF₂ : DiffContOnCl ℂ F₂ (Metric.ball 0 1)) :
    hardyOfDiffContOnCl (hF₁.sub hF₂) = hardyOfDiffContOnCl hF₁ - hardyOfDiffContOnCl hF₂ := by
  rw [hardyOfDiffContOnCl_eq_iff]
  intro w hw
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  rw [sub_eq_add_neg, HardySpace.diskFunction_add _ _ hw', ← neg_one_smul ℂ,
    HardySpace.diskFunction_smul, diskFunction_hardyOfDiffContOnCl hF₁ hw',
    diskFunction_hardyOfDiffContOnCl hF₂ hw', Pi.sub_apply]
  ring

theorem hardyOfDiffContOnCl_smul {F : ℂ → ℂ} (c : ℂ)
    (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) :
    hardyOfDiffContOnCl (hF.const_smul c) = c • hardyOfDiffContOnCl hF := by
  rw [hardyOfDiffContOnCl_eq_iff]
  intro w hw
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  rw [HardySpace.diskFunction_smul, diskFunction_hardyOfDiffContOnCl hF hw', Pi.smul_apply,
    smul_eq_mul]

/-- Multiplying a `DiffContOnCl` Hardy function by another `DiffContOnCl` symbol corresponds to
applying `toeplitz (multiplierOfDiffContOnCl hF₁)`. -/
theorem hardyOfDiffContOnCl_mul {F₁ F₂ : ℂ → ℂ}
    (hF₁ : DiffContOnCl ℂ F₁ (Metric.ball 0 1)) (hF₂ : DiffContOnCl ℂ F₂ (Metric.ball 0 1)) :
    hardyOfDiffContOnCl (hF₁.smul hF₂) =
      toeplitz (multiplierOfDiffContOnCl hF₁) (hardyOfDiffContOnCl hF₂) := by
  rw [hardyOfDiffContOnCl_eq_iff]
  intro w hw
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  rw [diskFunction_toeplitz_apply (multiplierOfDiffContOnCl_mem_hardyMultiplierAlgebra hF₁) _ hw',
    ← hardyOfDiffContOnCl_def, diskFunction_hardyOfDiffContOnCl hF₁ hw',
    diskFunction_hardyOfDiffContOnCl hF₂ hw', smul_eq_mul]

/-- Applying the forward shift `hardyShift` to `hardyOfDiffContOnCl hF` multiplies `F` by `z`. -/
theorem hardyShift_hardyOfDiffContOnCl {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) :
    hardyShift (hardyOfDiffContOnCl hF) =
      hardyOfDiffContOnCl ((differentiable_id.diffContOnCl).smul hF) := by
  symm
  rw [hardyOfDiffContOnCl_eq_iff]
  intro w hw
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  rw [diskFunction_hardyShift _ hw', diskFunction_hardyOfDiffContOnCl hF hw', id_eq, smul_eq_mul]

/-- Multiplying `hardyOfDiffContOnCl hF` by `toeplitz (finiteBlaschkeLp a)` multiplies `F` by
`finiteBlaschkeDisk a`. -/
theorem toeplitz_finiteBlaschkeLp_hardyOfDiffContOnCl {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) {F : ℂ → ℂ}
    (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) :
    toeplitz (finiteBlaschkeLp a) (hardyOfDiffContOnCl hF) =
      hardyOfDiffContOnCl
        (((analyticOnNhd_finiteBlaschkeDisk_closedBall a).differentiableOn.diffContOnCl_ball
          subset_rfl).smul hF) := by
  symm
  rw [hardyOfDiffContOnCl_eq_iff]
  intro w hw
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  rw [diskFunction_toeplitz_finiteBlaschkeLp a _ hw', diskFunction_hardyOfDiffContOnCl hF hw',
    smul_eq_mul]

/-- Squared `H²` norm of `hardyOfDiffContOnCl hF` as a Haar integral on `UnitAddCircle`. -/
theorem norm_sq_hardyOfDiffContOnCl {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) :
    ‖hardyOfDiffContOnCl hF‖ ^ 2 =
      ∫ t : UnitAddCircle, ‖F (AddCircle.toCircle t : ℂ)‖ ^ 2 ∂AddCircle.haarAddCircle := by
  rw [← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae ((coe_hardyOfDiffContOnCl_ae hF).fun_comp (fun z : ℂ ↦ ‖z‖ ^ 2))

/-- Squared `H²` norm of `hardyOfDiffContOnCl hF` as the unit circle average of `‖F z‖ ^ 2`. -/
theorem norm_sq_hardyOfDiffContOnCl_eq_circleAverage {F : ℂ → ℂ}
    (hF : DiffContOnCl ℂ F (Metric.ball 0 1)) :
    ‖hardyOfDiffContOnCl hF‖ ^ 2 = Real.circleAverage (fun z ↦ ‖F z‖ ^ 2) 0 1 := by
  rw [norm_sq_hardyOfDiffContOnCl]
  simpa only [Complex.ofReal_one, one_mul, add_zero] using
    AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (fun z ↦ ‖F z‖ ^ 2) 0 1

/-- If `‖F z‖ ≤ M` on the unit circle `Metric.sphere 0 1` with `0 ≤ M`, then
`‖hardyOfDiffContOnCl hF‖ ≤ M`. -/
theorem norm_hardyOfDiffContOnCl_le {F : ℂ → ℂ} (hF : DiffContOnCl ℂ F (Metric.ball 0 1))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖F z‖ ≤ M) :
    ‖hardyOfDiffContOnCl hF‖ ≤ M := by
  have hc : Continuous (fun t : UnitAddCircle ↦ ‖F (toC t)‖ ^ 2) :=
    (hF.continuousOn_ball.comp_continuous cont_toC fun _ ↦
      mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le).norm.pow 2
  have hint : Integrable (fun t : UnitAddCircle ↦ ‖F (toC t)‖ ^ 2) μT :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : ‖hardyOfDiffContOnCl hF‖ ^ 2 ≤ M ^ 2 := by
    rw [norm_sq_hardyOfDiffContOnCl]
    calc
      ∫ t : UnitAddCircle, ‖F (toC t)‖ ^ 2 ∂μT
          ≤ ∫ _ : UnitAddCircle, M ^ 2 ∂μT := by
            refine integral_mono hint (integrable_const (M ^ 2)) fun t ↦ ?_
            have hmem : toC t ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr
              (Circle.norm_coe _)
            have hFt := hM (toC t) hmem
            nlinarith [norm_nonneg (F (toC t)), hFt]
      _ = M ^ 2 := by simp [μT]
  exact (sq_le_sq₀ (norm_nonneg _) hM0).mp hle

/-- The normalized Szegő kernel disc function is holomorphic on `Metric.ball 0 1` and continuous on
`Metric.closedBall 0 1`. -/
theorem diffContOnCl_normalizeReproducingKernel (b : Metric.ball (0 : ℂ) 1) :
    DiffContOnCl ℂ
      (fun w : ℂ ↦ (√(1 - ‖(b : ℂ)‖ ^ 2) : ℂ) * (1 - starRingEnd ℂ (b : ℂ) * w)⁻¹)
      (Metric.ball 0 1) := by
  have hden : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, 1 - starRingEnd ℂ (b : ℂ) * w ≠ 0 :=
    fun w hw ↦ one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.mp hw) (mem_ball_zero_iff.mp b.2)
  have hd : DifferentiableOn ℂ
      (fun w : ℂ ↦ (√(1 - ‖(b : ℂ)‖ ^ 2) : ℂ) * (1 - starRingEnd ℂ (b : ℂ) * w)⁻¹)
      (Metric.closedBall 0 1) := fun w hw ↦
    ((differentiableAt_const _).mul
      (((differentiableAt_const (1 : ℂ)).sub
        ((differentiableAt_const _).mul differentiableAt_id)).inv
        (hden w hw))).differentiableWithinAt
  exact hd.diffContOnCl_ball subset_rfl

/-- Realization of a normalized Szegő kernel via `hardyOfDiffContOnCl`. -/
theorem normalize_reproducingKernel_eq_hardyOfDiffContOnCl (b : Metric.ball (0 : ℂ) 1) :
    NormedSpace.normalize (HardySpace.reproducingKernel b) =
      hardyOfDiffContOnCl (diffContOnCl_normalizeReproducingKernel b) := by
  symm
  rw [hardyOfDiffContOnCl_eq_iff]
  intro w hw
  exact HardySpace.diskFunction_normalize_reproducingKernel b (mem_ball_zero_iff.mp hw)

/-- The Takenaka–Malmquist disc function is holomorphic on `Metric.ball 0 1` and continuous on
`Metric.closedBall 0 1`. -/
theorem diffContOnCl_takenakaMalmquist {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (k : Fin n) :
    DiffContOnCl ℂ
      (fun w : ℂ ↦
        finiteBlaschkeDisk (fun j : Fin k.1 ↦ a (Fin.castLE k.isLt.le j)) w *
          ((√(1 - ‖(a k : ℂ)‖ ^ 2) : ℂ) * (1 - starRingEnd ℂ (a k : ℂ) * w)⁻¹))
      (Metric.ball 0 1) :=
  ((analyticOnNhd_finiteBlaschkeDisk_closedBall
    (fun j : Fin k.1 ↦ a (Fin.castLE k.isLt.le j))).differentiableOn.diffContOnCl_ball
      subset_rfl).smul
    (diffContOnCl_normalizeReproducingKernel (a k))

/-- Realization of a Takenaka–Malmquist basis vector via `hardyOfDiffContOnCl`. -/
theorem takenakaMalmquist_eq_hardyOfDiffContOnCl {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (k : Fin n) :
    takenakaMalmquist a k = hardyOfDiffContOnCl (diffContOnCl_takenakaMalmquist a k) := by
  symm
  rw [hardyOfDiffContOnCl_eq_iff]
  intro w hw
  exact diskFunction_takenakaMalmquist a k (mem_ball_zero_iff.mp hw)

end DiffContOnClLift

/-! ### Takenaka–Malmquist orthogonal projection and continuity API -/

section TakenakaMalmquistProjection

/-- Orthogonal projection onto `takenakaMalmquistSpan a` expanded in the orthonormal
Takenaka–Malmquist basis. -/
theorem starProjection_takenakaMalmquistSpan_eq_sum {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (f : HardySpace) :
    (takenakaMalmquistSpan a).starProjection f =
      ∑ k : Fin n, ⟪takenakaMalmquist a k, f⟫_ℂ • takenakaMalmquist a k := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := takenakaMalmquistSpan a) ?_ ?_
  · rw [takenakaMalmquistSpan_def]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro w hw
    rw [takenakaMalmquistSpan_def] at hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨j, rfl⟩
      rw [inner_sub_left, (orthonormal_takenakaMalmquist a).inner_left_fintype, inner_conj_symm,
        sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- Pythagorean norm formula for the orthogonal projection onto `takenakaMalmquistSpan a`. -/
theorem norm_sq_starProjection_takenakaMalmquistSpan {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (f : HardySpace) :
    ‖(takenakaMalmquistSpan a).starProjection f‖ ^ 2 =
      ∑ k : Fin n, ‖⟪takenakaMalmquist a k, f⟫_ℂ‖ ^ 2 := by
  rw [starProjection_takenakaMalmquistSpan_eq_sum,
    @InnerProductSpace.norm_sq_eq_re_inner ℂ HardySpace,
    (orthonormal_takenakaMalmquist a).inner_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm, mul_conj, Complex.normSq_eq_norm_sq, RCLike.re_eq_complex_re,
    Complex.ofReal_re]

/-- The orthogonal remainder projection onto `(takenakaMalmquistSpan a)ᗮ` equals
`f - (takenakaMalmquistSpan a).starProjection f`. -/
theorem starProjection_orthogonal_takenakaMalmquistSpan_eq_sub {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (f : HardySpace) :
    (takenakaMalmquistSpan a)ᗮ.starProjection f =
      f - (takenakaMalmquistSpan a).starProjection f :=
  Submodule.starProjection_orthogonal_val (K := takenakaMalmquistSpan a) f

private lemma norm_sub_starProjection_takenakaMalmquistSpan_eq {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (f : HardySpace) :
    ‖f - (takenakaMalmquistSpan a).starProjection f‖ =
      ‖(takenakaMalmquistSpan a)ᗮ.starProjection f‖ := by
  rw [starProjection_orthogonal_takenakaMalmquistSpan_eq_sub]

/-- Residual squared norm identity `‖f - P_a f‖^2 = ‖f‖^2 - ∑ k, ‖⟪E_k, f⟫‖^2`. -/
theorem norm_sq_sub_starProjection_takenakaMalmquistSpan {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (f : HardySpace) :
    ‖f - (takenakaMalmquistSpan a).starProjection f‖ ^ 2 =
      ‖f‖ ^ 2 - ∑ k : Fin n, ‖⟪takenakaMalmquist a k, f⟫_ℂ‖ ^ 2 := by
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection f (takenakaMalmquistSpan a)
  rw [starProjection_orthogonal_takenakaMalmquistSpan_eq_sub,
    norm_sq_starProjection_takenakaMalmquistSpan] at hpyth
  linarith

/-- Hilbert-space best-approximation property of `(takenakaMalmquistSpan a).starProjection f`
inside `takenakaMalmquistSpan a`. -/
theorem norm_sub_starProjection_takenakaMalmquistSpan_le {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (f : HardySpace)
    {g : HardySpace} (hg : g ∈ takenakaMalmquistSpan a) :
    ‖f - (takenakaMalmquistSpan a).starProjection f‖ ≤ ‖f - g‖ := by
  have hsub_mem : (takenakaMalmquistSpan a).starProjection f - g ∈ takenakaMalmquistSpan a :=
    Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ f) hg
  have hortho : ⟪f - (takenakaMalmquistSpan a).starProjection f,
      (takenakaMalmquistSpan a).starProjection f - g⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero f _ hsub_mem
  have hsq : ‖f - g‖ ^ 2 =
      ‖f - (takenakaMalmquistSpan a).starProjection f‖ ^ 2 +
        ‖(takenakaMalmquistSpan a).starProjection f - g‖ ^ 2 := by
    have hsplit : f - g = (f - (takenakaMalmquistSpan a).starProjection f) +
        ((takenakaMalmquistSpan a).starProjection f - g) := by abel
    rw [hsplit, sq, sq, sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hortho
  have hle : ‖f - (takenakaMalmquistSpan a).starProjection f‖ ^ 2 ≤ ‖f - g‖ ^ 2 := by
    linarith [sq_nonneg ‖(takenakaMalmquistSpan a).starProjection f - g‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

/-- Step-up decomposition of `P_{a, b} f` under appending a pole `b`. -/
theorem starProjection_takenakaMalmquistSpan_snoc {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (b : Metric.ball (0 : ℂ) 1) (f : HardySpace) :
    (takenakaMalmquistSpan (Fin.snoc a b)).starProjection f =
      (takenakaMalmquistSpan a).starProjection f +
        ⟪takenakaMalmquist (Fin.snoc a b) (Fin.last n), f⟫_ℂ •
          takenakaMalmquist (Fin.snoc a b) (Fin.last n) := by
  rw [starProjection_takenakaMalmquistSpan_eq_sum, Fin.sum_univ_castSucc,
    starProjection_takenakaMalmquistSpan_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [takenakaMalmquist_castSucc]

/-- Step-up decomposition of the remainder `Q_{a, b} f` under appending a pole `b`. -/
theorem starProjection_orthogonal_takenakaMalmquistSpan_snoc {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (b : Metric.ball (0 : ℂ) 1) (f : HardySpace) :
    (takenakaMalmquistSpan (Fin.snoc a b))ᗮ.starProjection f =
      (takenakaMalmquistSpan a)ᗮ.starProjection f -
        ⟪takenakaMalmquist (Fin.snoc a b) (Fin.last n), f⟫_ℂ •
          takenakaMalmquist (Fin.snoc a b) (Fin.last n) := by
  rw [starProjection_orthogonal_takenakaMalmquistSpan_eq_sub,
    starProjection_orthogonal_takenakaMalmquistSpan_eq_sub,
    starProjection_takenakaMalmquistSpan_snoc, sub_add_eq_sub_sub]

/-- Step-up norm-squared identity `‖P_{a, b} f‖^2 = ‖P_a f‖^2 + ‖⟪E_{a, b}, f⟫‖^2`. -/
theorem norm_sq_starProjection_takenakaMalmquistSpan_snoc {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (b : Metric.ball (0 : ℂ) 1) (f : HardySpace) :
    ‖(takenakaMalmquistSpan (Fin.snoc a b)).starProjection f‖ ^ 2 =
      ‖(takenakaMalmquistSpan a).starProjection f‖ ^ 2 +
        ‖⟪takenakaMalmquist (Fin.snoc a b) (Fin.last n), f⟫_ℂ‖ ^ 2 := by
  rw [norm_sq_starProjection_takenakaMalmquistSpan, Fin.sum_univ_castSucc,
    norm_sq_starProjection_takenakaMalmquistSpan]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [takenakaMalmquist_castSucc]

/-- Permuting the poles leaves `(takenakaMalmquistSpan a).starProjection f` unchanged. -/
theorem starProjection_takenakaMalmquistSpan_comp_equiv {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (σ : Equiv.Perm (Fin n)) (f : HardySpace) :
    (takenakaMalmquistSpan (a ∘ σ)).starProjection f =
      (takenakaMalmquistSpan a).starProjection f := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [takenakaMalmquistSpan_comp_equiv]
    exact Submodule.starProjection_apply_mem _ f
  · rw [takenakaMalmquistSpan_comp_equiv] at hw
    exact Submodule.starProjection_inner_eq_zero f w hw

/-- Continuity of `a ↦ (takenakaMalmquistSpan a).starProjection f` in the pole tuple. -/
theorem continuous_starProjection_takenakaMalmquistSpan (n : ℕ) (f : HardySpace) :
    Continuous (fun a : Fin n → Metric.ball (0 : ℂ) 1 ↦
      (takenakaMalmquistSpan a).starProjection f) := by
  simp_rw [starProjection_takenakaMalmquistSpan_eq_sum]
  refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
  have hk := continuous_takenakaMalmquist n k
  exact (Continuous.inner (𝕜 := ℂ) hk continuous_const).smul hk

/-- Continuity of `a ↦ (takenakaMalmquistSpan a)ᗮ.starProjection f` in the pole tuple. -/
theorem continuous_starProjection_orthogonal_takenakaMalmquistSpan (n : ℕ) (f : HardySpace) :
    Continuous (fun a : Fin n → Metric.ball (0 : ℂ) 1 ↦
      (takenakaMalmquistSpan a)ᗮ.starProjection f) := by
  simp_rw [starProjection_orthogonal_takenakaMalmquistSpan_eq_sub]
  exact continuous_const.sub (continuous_starProjection_takenakaMalmquistSpan n f)

/-- Continuity of `a ↦ ‖(takenakaMalmquistSpan a).starProjection f‖` in the pole tuple. -/
theorem continuous_norm_starProjection_takenakaMalmquistSpan (n : ℕ) (f : HardySpace) :
    Continuous (fun a : Fin n → Metric.ball (0 : ℂ) 1 ↦
      ‖(takenakaMalmquistSpan a).starProjection f‖) :=
  (continuous_starProjection_takenakaMalmquistSpan n f).norm

/-- Taking the inner product of `takenakaMalmquist a k` with the orthogonal projection
`(takenakaMalmquistSpan a).starProjection f` recovers `⟪takenakaMalmquist a k, f⟫_ℂ`. -/
theorem inner_takenakaMalmquist_starProjection {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (k : Fin n) (f : HardySpace) :
    ⟪takenakaMalmquist a k, (takenakaMalmquistSpan a).starProjection f⟫_ℂ =
      ⟪takenakaMalmquist a k, f⟫_ℂ := by
  rw [← sub_eq_zero, ← inner_sub_right, ← neg_sub f, inner_neg_right, neg_eq_zero]
  exact inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero f _
    (by rw [takenakaMalmquistSpan_def]; exact Submodule.subset_span ⟨k, rfl⟩))

end TakenakaMalmquistProjection

/-! ### Blaschke forms, non-degeneracy, and best Blaschke approximation -/

section BlaschkeForms

/-- An element `g : HardySpace` is an `n`-Blaschke form if it lies in the Takenaka–Malmquist
model space `takenakaMalmquistSpan a` for some `n`-tuple of poles `a : Fin n → Metric.ball 0 1`.
-/
def IsBlaschkeForm (n : ℕ) (g : HardySpace) : Prop :=
  ∃ a : Fin n → Metric.ball (0 : ℂ) 1, g ∈ takenakaMalmquistSpan a

/-- Explicit propositional formula for `TauCeti.IsBlaschkeForm`. -/
theorem isBlaschkeForm_def (n : ℕ) (g : HardySpace) :
    IsBlaschkeForm n g = ∃ a : Fin n → Metric.ball (0 : ℂ) 1, g ∈ takenakaMalmquistSpan a := by
  rw [IsBlaschkeForm]

/-- Definitional characterization of `TauCeti.IsBlaschkeForm`. -/
@[simp, grind =]
theorem isBlaschkeForm_iff {n : ℕ} {g : HardySpace} :
    IsBlaschkeForm n g ↔ ∃ a : Fin n → Metric.ball (0 : ℂ) 1, g ∈ takenakaMalmquistSpan a :=
  Iff.rfl

/-- Characterization of an `n`-Blaschke form as an explicit linear combination of a
Takenaka–Malmquist basis. -/
theorem isBlaschkeForm_iff_exists_sum {n : ℕ} {g : HardySpace} :
    IsBlaschkeForm n g ↔
      ∃ (a : Fin n → Metric.ball (0 : ℂ) 1) (c : Fin n → ℂ),
        g = ∑ k : Fin n, c k • takenakaMalmquist a k := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun k ↦ ⟪takenakaMalmquist a k, g⟫_ℂ, ?_⟩
    rw [← starProjection_takenakaMalmquistSpan_eq_sum, Submodule.starProjection_eq_self_iff.mpr ha]
  · rintro ⟨a, c, rfl⟩
    refine ⟨a, ?_⟩
    rw [takenakaMalmquistSpan_def]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- A `0`-Blaschke form is necessarily `0`. -/
theorem isBlaschkeForm_zero_iff {g : HardySpace} : IsBlaschkeForm 0 g ↔ g = 0 := by
  constructor
  · rintro ⟨a, ha⟩
    have hg := Submodule.starProjection_eq_self_iff.mpr ha
    rw [starProjection_takenakaMalmquistSpan_eq_sum, Fin.sum_univ_zero] at hg
    exact hg.symm
  · rintro rfl
    exact ⟨Fin.elim0, Submodule.zero_mem _⟩

/-- The zero Hardy function is an `n`-Blaschke form for every `n`. -/
theorem IsBlaschkeForm.zero (n : ℕ) : IsBlaschkeForm n 0 :=
  ⟨fun _ ↦ 0, Submodule.zero_mem _⟩

/-- Scaling an `n`-Blaschke form preserves `IsBlaschkeForm n`. -/
theorem IsBlaschkeForm.smul {n : ℕ} {g : HardySpace} (c : ℂ) (hg : IsBlaschkeForm n g) :
    IsBlaschkeForm n (c • g) := by
  rcases hg with ⟨a, ha⟩
  exact ⟨a, Submodule.smul_mem _ c ha⟩

/-- Monotonicity of `IsBlaschkeForm` in the order `n`. -/
theorem IsBlaschkeForm.mono {m n : ℕ} (hmn : m ≤ n) {g : HardySpace} (hg : IsBlaschkeForm m g) :
    IsBlaschkeForm n g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih (Nat.le_add_right m k)
    exact ⟨Fin.snoc a 0, takenakaMalmquistSpan_snoc_ge a 0 ha⟩

/-- Every Takenaka–Malmquist projection `(takenakaMalmquistSpan a).starProjection f` is an
`n`-Blaschke form. -/
theorem starProjection_takenakaMalmquistSpan_isBlaschkeForm {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) (f : HardySpace) :
    IsBlaschkeForm n ((takenakaMalmquistSpan a).starProjection f) :=
  ⟨a, Submodule.starProjection_apply_mem _ f⟩

/-- A Hardy function `g` is a non-degenerate `n`-Blaschke form with respect to the pole tuple
`a : Fin n → Metric.ball 0 1` if `0 < n`, `g ∈ takenakaMalmquistSpan a`, and its `n`-th
Takenaka–Malmquist coefficient `⟪takenakaMalmquist a ⟨n - 1, _⟩, g⟫_ℂ` is nonzero. -/
def IsNondegenBlaschkeForm {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (g : HardySpace) :
    Prop :=
  ∃ hn : 0 < n, g ∈ takenakaMalmquistSpan a ∧
    ⟪takenakaMalmquist a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, g⟫_ℂ ≠ 0

/-- Explicit propositional formula for `TauCeti.IsNondegenBlaschkeForm`. -/
theorem isNondegenBlaschkeForm_def {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1)
    (g : HardySpace) :
    IsNondegenBlaschkeForm a g =
      (∃ hn : 0 < n, g ∈ takenakaMalmquistSpan a ∧
        ⟪takenakaMalmquist a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, g⟫_ℂ ≠ 0) := by
  rw [IsNondegenBlaschkeForm]

/-- Definitional characterization of `TauCeti.IsNondegenBlaschkeForm`. -/
@[simp, grind =]
theorem isNondegenBlaschkeForm_iff {n : ℕ} {a : Fin n → Metric.ball (0 : ℂ) 1}
    {g : HardySpace} :
    IsNondegenBlaschkeForm a g ↔
      ∃ hn : 0 < n, g ∈ takenakaMalmquistSpan a ∧
        ⟪takenakaMalmquist a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, g⟫_ℂ ≠ 0 :=
  Iff.rfl

/-- For `n + 1` poles, `IsNondegenBlaschkeForm a g` reduces to membership in
`takenakaMalmquistSpan a` together with non-vanishing of the `Fin.last n` coefficient. -/
theorem isNondegenBlaschkeForm_succ_iff {n : ℕ} {a : Fin (n + 1) → Metric.ball (0 : ℂ) 1}
    {g : HardySpace} :
    IsNondegenBlaschkeForm a g ↔
      g ∈ takenakaMalmquistSpan a ∧ ⟪takenakaMalmquist a (Fin.last n), g⟫_ℂ ≠ 0 := by
  constructor
  · rintro ⟨_, hmem, hne⟩
    exact ⟨hmem, hne⟩
  · rintro ⟨hmem, hne⟩
    exact ⟨Nat.succ_pos n, hmem, hne⟩

/-- An `(n + 1)`-pole Takenaka–Malmquist projection of `f` is non-degenerate if and only if its
last Takenaka–Malmquist coefficient `⟪takenakaMalmquist a (Fin.last n), f⟫_ℂ` is nonzero. -/
theorem isNondegenBlaschkeForm_starProjection_succ_iff {n : ℕ}
    (a : Fin (n + 1) → Metric.ball (0 : ℂ) 1) (f : HardySpace) :
    IsNondegenBlaschkeForm a ((takenakaMalmquistSpan a).starProjection f) ↔
      ⟪takenakaMalmquist a (Fin.last n), f⟫_ℂ ≠ 0 := by
  rw [isNondegenBlaschkeForm_succ_iff,
    inner_takenakaMalmquist_starProjection a (Fin.last n) f]
  exact and_iff_right (Submodule.starProjection_apply_mem _ f)

/-- There are no non-degenerate `0`-Blaschke forms. -/
theorem isNondegenBlaschkeForm_zero_iff {a : Fin 0 → Metric.ball (0 : ℂ) 1} {g : HardySpace} :
    IsNondegenBlaschkeForm a g ↔ False := by
  simp

theorem IsNondegenBlaschkeForm.pos {n : ℕ} {a : Fin n → Metric.ball (0 : ℂ) 1}
    {g : HardySpace} (h : IsNondegenBlaschkeForm a g) : 0 < n :=
  h.1

theorem IsNondegenBlaschkeForm.mem_span {n : ℕ} {a : Fin n → Metric.ball (0 : ℂ) 1}
    {g : HardySpace} (h : IsNondegenBlaschkeForm a g) : g ∈ takenakaMalmquistSpan a :=
  h.2.1

theorem IsNondegenBlaschkeForm.isBlaschkeForm {n : ℕ} {a : Fin n → Metric.ball (0 : ℂ) 1}
    {g : HardySpace} (h : IsNondegenBlaschkeForm a g) : IsBlaschkeForm n g :=
  ⟨a, h.mem_span⟩

theorem IsNondegenBlaschkeForm.ne_zero {n : ℕ} {a : Fin n → Metric.ball (0 : ℂ) 1}
    {g : HardySpace} (h : IsNondegenBlaschkeForm a g) : g ≠ 0 := by
  rintro rfl
  rcases h with ⟨hn, -, hne⟩
  simp at hne

/-- A pole tuple `a : Fin n → Metric.ball 0 1` defines an `n`-best Blaschke form approximation to
`f : HardySpace` if its orthogonal projection `(takenakaMalmquistSpan a).starProjection f` achieves
the minimal approximation error among all pole tuples `b : Fin n → Metric.ball 0 1`. -/
def IsBestBlaschkeApprox (f : HardySpace) {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) : Prop :=
  ∀ b : Fin n → Metric.ball (0 : ℂ) 1,
    ‖f - (takenakaMalmquistSpan a).starProjection f‖ ≤
      ‖f - (takenakaMalmquistSpan b).starProjection f‖

/-- Explicit propositional formula for `TauCeti.IsBestBlaschkeApprox`. -/
theorem isBestBlaschkeApprox_def (f : HardySpace) {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) :
    IsBestBlaschkeApprox f a =
      (∀ b : Fin n → Metric.ball (0 : ℂ) 1,
        ‖f - (takenakaMalmquistSpan a).starProjection f‖ ≤
          ‖f - (takenakaMalmquistSpan b).starProjection f‖) := by
  rw [IsBestBlaschkeApprox]

/-- Definitional characterization of `TauCeti.IsBestBlaschkeApprox`. -/
@[simp, grind =]
theorem isBestBlaschkeApprox_iff {f : HardySpace} {n : ℕ}
    {a : Fin n → Metric.ball (0 : ℂ) 1} :
    IsBestBlaschkeApprox f a ↔
      ∀ b : Fin n → Metric.ball (0 : ℂ) 1,
        ‖f - (takenakaMalmquistSpan a).starProjection f‖ ≤
          ‖f - (takenakaMalmquistSpan b).starProjection f‖ :=
  Iff.rfl

/-- Equivalence between `IsBestBlaschkeApprox` and minimizing `‖f - g‖` over all `n`-Blaschke
forms `g`. -/
theorem isBestBlaschkeApprox_iff_forall_isBlaschkeForm {f : HardySpace} {n : ℕ}
    {a : Fin n → Metric.ball (0 : ℂ) 1} :
    IsBestBlaschkeApprox f a ↔
      ∀ g : HardySpace, IsBlaschkeForm n g →
        ‖f - (takenakaMalmquistSpan a).starProjection f‖ ≤ ‖f - g‖ := by
  constructor
  · intro ha g ⟨b, hb⟩
    exact (ha b).trans (norm_sub_starProjection_takenakaMalmquistSpan_le b f hb)
  · intro ha b
    exact ha _ (starProjection_takenakaMalmquistSpan_isBlaschkeForm b f)

/-- Minimizing the error `‖f - P_a f‖` is equivalent to maximizing the projection norm
`‖P_a f‖`. -/
theorem isBestBlaschkeApprox_iff_norm_starProjection {f : HardySpace} {n : ℕ}
    {a : Fin n → Metric.ball (0 : ℂ) 1} :
    IsBestBlaschkeApprox f a ↔
      ∀ b : Fin n → Metric.ball (0 : ℂ) 1,
        ‖(takenakaMalmquistSpan b).starProjection f‖ ≤
          ‖(takenakaMalmquistSpan a).starProjection f‖ := by
  refine forall_congr' fun b ↦ ?_
  have h1 := Submodule.norm_sq_eq_add_norm_sq_starProjection f (takenakaMalmquistSpan a)
  have h2 := Submodule.norm_sq_eq_add_norm_sq_starProjection f (takenakaMalmquistSpan b)
  rw [starProjection_orthogonal_takenakaMalmquistSpan_eq_sub] at h1 h2
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  constructor <;> intro h <;> linarith

/-- Minimizing the error `‖f - P_a f‖` is equivalent to maximizing the sum of squared
Takenaka–Malmquist coefficients `∑ k, ‖⟪E_k, f⟫‖^2`. -/
theorem isBestBlaschkeApprox_iff_sum_norm_sq {f : HardySpace} {n : ℕ}
    {a : Fin n → Metric.ball (0 : ℂ) 1} :
    IsBestBlaschkeApprox f a ↔
      ∀ b : Fin n → Metric.ball (0 : ℂ) 1,
        ∑ k : Fin n, ‖⟪takenakaMalmquist b k, f⟫_ℂ‖ ^ 2 ≤
          ∑ k : Fin n, ‖⟪takenakaMalmquist a k, f⟫_ℂ‖ ^ 2 := by
  rw [isBestBlaschkeApprox_iff_norm_starProjection]
  refine forall_congr' fun b ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_starProjection_takenakaMalmquistSpan, norm_sq_starProjection_takenakaMalmquistSpan]

/-- Permuting the poles preserves `IsBestBlaschkeApprox`. -/
theorem IsBestBlaschkeApprox.comp_equiv {f : HardySpace} {n : ℕ}
    {a : Fin n → Metric.ball (0 : ℂ) 1} (ha : IsBestBlaschkeApprox f a)
    (σ : Equiv.Perm (Fin n)) :
    IsBestBlaschkeApprox f (a ∘ σ) := fun b ↦ by
  rw [starProjection_takenakaMalmquistSpan_comp_equiv]
  exact ha b

end BlaschkeForms

/-! ### Polynomials, admissible rational pairs, and best rational approximation -/

section RationalApproximation

/-- Canonical embedding of a complex polynomial `p : Polynomial ℂ` into `TauCeti.HardySpace`. -/
def polyHardy (p : Polynomial ℂ) : HardySpace :=
  hardyOfDiffContOnCl p.differentiable.diffContOnCl

/-- Defining formula for `TauCeti.polyHardy`. -/
theorem polyHardy_def (p : Polynomial ℂ) :
    polyHardy p = hardyOfDiffContOnCl p.differentiable.diffContOnCl := by
  rfl

/-- On the open unit disc, the disc function of `polyHardy p` is `p.eval`. -/
@[simp, grind =]
theorem diskFunction_polyHardy (p : Polynomial ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    (polyHardy p).diskFunction w = p.eval w := by
  rw [polyHardy_def, diskFunction_hardyOfDiffContOnCl _ hw]

/-- Almost everywhere on `UnitAddCircle`, `polyHardy p` equals `t ↦ p.eval (AddCircle.toCircle t)`.
-/
theorem coe_polyHardy_ae (p : Polynomial ℂ) :
    ((polyHardy p : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[
      AddCircle.haarAddCircle (T := 1)]
      fun t ↦ p.eval (AddCircle.toCircle t : ℂ) := by
  rw [polyHardy_def]
  exact coe_hardyOfDiffContOnCl_ae _

@[simp]
theorem polyHardy_zero : polyHardy 0 = 0 := by
  rw [polyHardy_def, ← sub_eq_zero, ← HardySpace.eqOn_diskFunction_zero_iff]
  intro w hw
  rw [sub_zero, diskFunction_hardyOfDiffContOnCl _ (mem_ball_zero_iff.mp hw),
    Polynomial.eval_zero, Pi.zero_apply]

@[simp]
theorem polyHardy_one : polyHardy 1 = hardyBasis 0 := by
  rw [polyHardy_def, hardyOfDiffContOnCl_eq_iff]
  intro w _
  simp

@[simp]
theorem polyHardy_C (c : ℂ) : polyHardy (Polynomial.C c) = c • hardyBasis 0 := by
  rw [polyHardy_def, hardyOfDiffContOnCl_eq_iff]
  intro w _
  simp [HardySpace.diskFunction_smul]

@[simp]
theorem polyHardy_X : polyHardy Polynomial.X = hardyBasis 1 := by
  rw [polyHardy_def, hardyOfDiffContOnCl_eq_iff]
  intro w _
  simp

@[simp]
theorem polyHardy_add (p q : Polynomial ℂ) :
    polyHardy (p + q) = polyHardy p + polyHardy q := by
  rw [polyHardy_def, hardyOfDiffContOnCl_eq_iff]
  intro w hw
  rw [HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp hw),
    diskFunction_polyHardy p (mem_ball_zero_iff.mp hw),
    diskFunction_polyHardy q (mem_ball_zero_iff.mp hw), Polynomial.eval_add]

@[simp]
theorem polyHardy_neg (p : Polynomial ℂ) : polyHardy (-p) = -polyHardy p := by
  rw [polyHardy_def, hardyOfDiffContOnCl_eq_iff]
  intro w hw
  rw [← neg_one_smul ℂ (polyHardy p), HardySpace.diskFunction_smul,
    diskFunction_polyHardy p (mem_ball_zero_iff.mp hw), Polynomial.eval_neg]
  ring

@[simp]
theorem polyHardy_sub (p q : Polynomial ℂ) :
    polyHardy (p - q) = polyHardy p - polyHardy q := by
  rw [sub_eq_add_neg, polyHardy_add, polyHardy_neg, sub_eq_add_neg]

@[simp]
theorem polyHardy_smul (c : ℂ) (p : Polynomial ℂ) :
    polyHardy (c • p) = c • polyHardy p := by
  rw [polyHardy_def, hardyOfDiffContOnCl_eq_iff]
  intro w hw
  rw [HardySpace.diskFunction_smul, diskFunction_polyHardy p (mem_ball_zero_iff.mp hw),
    Polynomial.eval_smul, smul_eq_mul]

/-- Multiplying a polynomial by `Polynomial.X` applies `hardyShift` to `polyHardy p`. -/
theorem polyHardy_X_mul (p : Polynomial ℂ) :
    polyHardy (Polynomial.X * p) = hardyShift (polyHardy p) := by
  rw [polyHardy_def, hardyOfDiffContOnCl_eq_iff]
  intro w hw
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  rw [diskFunction_hardyShift _ hw', diskFunction_polyHardy p hw', Polynomial.eval_mul,
    Polynomial.eval_X]

/-- For every `k : ℕ`, `polyHardy (Polynomial.X ^ k) = hardyBasis k`. -/
theorem polyHardy_X_pow (k : ℕ) : polyHardy (Polynomial.X ^ k) = hardyBasis k := by
  rw [polyHardy_def, hardyOfDiffContOnCl_eq_iff]
  intro w _
  simp

/-- Expansion of `polyHardy p` in the Hardy Hilbert basis. -/
theorem polyHardy_eq_sum (p : Polynomial ℂ) :
    polyHardy p = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • hardyBasis k := by
  conv_lhs => rw [p.as_sum_range]
  induction Finset.range (p.natDegree + 1) using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.sum_insert hks, polyHardy_add, Finset.sum_insert hks, ih,
      ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, polyHardy_smul,
      polyHardy_X_pow]

/-- **Polynomial density in `TauCeti.HardySpace`.** Every `f : HardySpace` can be approximated
arbitrarily closely in `H²` norm by a polynomial `polyHardy p`. -/
theorem exists_polyHardy_norm_sub_lt (f : HardySpace) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℂ, ‖f - polyHardy p‖ < ε := by
  have hf_mem : f ∈ closure (Submodule.span ℂ (Set.range hardyBasis) : Set HardySpace) := by
    rw [← Submodule.topologicalClosure_coe, hardyBasis.dense_span]
    trivial
  obtain ⟨g, hg_mem, hdist⟩ := Metric.mem_closure_iff.mp hf_mem ε hε
  have hpoly : ∀ u ∈ Submodule.span ℂ (Set.range hardyBasis),
      ∃ p : Polynomial ℂ, polyHardy p = u := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨k, rfl⟩
      exact ⟨Polynomial.X ^ k, polyHardy_X_pow k⟩
    | zero => exact ⟨0, polyHardy_zero⟩
    | add x y _ _ hx hy =>
      obtain ⟨px, rfl⟩ := hx
      obtain ⟨py, rfl⟩ := hy
      exact ⟨px + py, polyHardy_add px py⟩
    | smul c x _ hx =>
      obtain ⟨px, rfl⟩ := hx
      exact ⟨c • px, polyHardy_smul c px⟩
  obtain ⟨p, rfl⟩ := hpoly g hg_mem
  exact ⟨p, by rwa [← dist_eq_norm]⟩

/-- An ordered pair `(p, q)` of complex polynomials is `n`-admissible if `p` and `q` are coprime,
`q ≠ 0`, every root of `q` lies in `{z : ℂ | 1 < ‖z‖}` (the exterior of the closed unit disc), and
both `p` and `q` have degree at most `n` (i.e. `< n + 1`). -/
def IsAdmissibleRationalPair (n : ℕ) (p q : Polynomial ℂ) : Prop :=
  IsCoprime p q ∧ q ≠ 0 ∧ (∀ z : ℂ, q.IsRoot z → 1 < ‖z‖) ∧
    p.natDegree ≤ n ∧ q.natDegree ≤ n

/-- Explicit propositional formula for `TauCeti.IsAdmissibleRationalPair`. -/
theorem isAdmissibleRationalPair_def (n : ℕ) (p q : Polynomial ℂ) :
    IsAdmissibleRationalPair n p q =
      (IsCoprime p q ∧ q ≠ 0 ∧ (∀ z : ℂ, q.IsRoot z → 1 < ‖z‖) ∧
        p.natDegree ≤ n ∧ q.natDegree ≤ n) := by
  rw [IsAdmissibleRationalPair]

/-- Definitional characterization of `TauCeti.IsAdmissibleRationalPair`. -/
@[simp, grind =]
theorem isAdmissibleRationalPair_iff {n : ℕ} {p q : Polynomial ℂ} :
    IsAdmissibleRationalPair n p q ↔
      IsCoprime p q ∧ q ≠ 0 ∧ (∀ z : ℂ, q.IsRoot z → 1 < ‖z‖) ∧
        p.natDegree ≤ n ∧ q.natDegree ≤ n :=
  Iff.rfl

/-- Characterization of `IsAdmissibleRationalPair` in terms of having no common complex root. -/
theorem isAdmissibleRationalPair_iff_no_common_root {n : ℕ} {p q : Polynomial ℂ} :
    IsAdmissibleRationalPair n p q ↔
      (∀ z : ℂ, ¬(p.IsRoot z ∧ q.IsRoot z)) ∧ q ≠ 0 ∧
        (∀ z : ℂ, q.IsRoot z → 1 < ‖z‖) ∧ p.natDegree ≤ n ∧ q.natDegree ≤ n := by
  have hcop : IsCoprime p q ↔ ∀ z : ℂ, ¬(p.IsRoot z ∧ q.IsRoot z) := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ p q]
    refine forall_congr' fun z ↦ ?_
    simp [Polynomial.IsRoot, imp_iff_not_or]
  rw [isAdmissibleRationalPair_iff, hcop]

theorem IsAdmissibleRationalPair.isCoprime {n : ℕ} {p q : Polynomial ℂ}
    (h : IsAdmissibleRationalPair n p q) : IsCoprime p q := h.1

theorem IsAdmissibleRationalPair.ne_zero {n : ℕ} {p q : Polynomial ℂ}
    (h : IsAdmissibleRationalPair n p q) : q ≠ 0 := h.2.1

theorem IsAdmissibleRationalPair.root_norm_gt_one {n : ℕ} {p q : Polynomial ℂ}
    (h : IsAdmissibleRationalPair n p q) {z : ℂ} (hz : q.IsRoot z) : 1 < ‖z‖ :=
  h.2.2.1 z hz

theorem IsAdmissibleRationalPair.eval_ne_zero {n : ℕ} {p q : Polynomial ℂ}
    (h : IsAdmissibleRationalPair n p q) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    q.eval z ≠ 0 := fun hroot ↦ by
  have hlt : 1 < ‖z‖ := h.root_norm_gt_one hroot
  have hle : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  linarith

theorem IsAdmissibleRationalPair.natDegree_fst_le {n : ℕ} {p q : Polynomial ℂ}
    (h : IsAdmissibleRationalPair n p q) : p.natDegree ≤ n := h.2.2.2.1

theorem IsAdmissibleRationalPair.natDegree_snd_le {n : ℕ} {p q : Polynomial ℂ}
    (h : IsAdmissibleRationalPair n p q) : q.natDegree ≤ n := h.2.2.2.2

theorem IsAdmissibleRationalPair.mono {m n : ℕ} (hmn : m ≤ n) {p q : Polynomial ℂ}
    (h : IsAdmissibleRationalPair m p q) : IsAdmissibleRationalPair n p q :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans hmn, h.2.2.2.2.trans hmn⟩

/-- If all roots of `q : Polynomial ℂ` lie in `{z : ℂ | 1 < ‖z‖}`, then `z ↦ p.eval z / q.eval z`
is holomorphic on `Metric.ball 0 1` and continuous on `Metric.closedBall 0 1`. -/
theorem diffContOnCl_eval_div (p q : Polynomial ℂ) (hq : ∀ z : ℂ, q.IsRoot z → 1 < ‖z‖) :
    DiffContOnCl ℂ (fun z : ℂ ↦ p.eval z / q.eval z) (Metric.ball 0 1) := by
  have hden : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, q.eval z ≠ 0 := fun z hz hroot ↦
    not_lt_of_ge (mem_closedBall_zero_iff.mp hz) (hq z hroot)
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ p.eval z / q.eval z) (Metric.closedBall 0 1) :=
    fun z hz ↦ (p.differentiableAt.div q.differentiableAt (hden z hz)).differentiableWithinAt
  exact hd.diffContOnCl_ball subset_rfl

/-- Canonical embedding into `TauCeti.HardySpace` of a rational function `p / q` whose denominator
`q` has all roots in `{z : ℂ | 1 < ‖z‖}`. -/
def rationalHardy (p q : Polynomial ℂ) (hq : ∀ z : ℂ, q.IsRoot z → 1 < ‖z‖) : HardySpace :=
  hardyOfDiffContOnCl (diffContOnCl_eval_div p q hq)

/-- Defining formula for `TauCeti.rationalHardy`. -/
theorem rationalHardy_def (p q : Polynomial ℂ) (hq : ∀ z : ℂ, q.IsRoot z → 1 < ‖z‖) :
    rationalHardy p q hq = hardyOfDiffContOnCl (diffContOnCl_eval_div p q hq) := by
  rfl

/-- On the open unit disc, the disc function of `rationalHardy p q hq` is `p.eval w / q.eval w`. -/
@[simp, grind =]
theorem diskFunction_rationalHardy (p q : Polynomial ℂ)
    (hq : ∀ z : ℂ, q.IsRoot z → 1 < ‖z‖) {w : ℂ} (hw : ‖w‖ < 1) :
    (rationalHardy p q hq).diskFunction w = p.eval w / q.eval w := by
  rw [rationalHardy_def, diskFunction_hardyOfDiffContOnCl _ hw]

/-- Almost everywhere on `UnitAddCircle`, `rationalHardy p q hq` equals
`t ↦ p.eval (AddCircle.toCircle t) / q.eval (AddCircle.toCircle t)`. -/
theorem coe_rationalHardy_ae (p q : Polynomial ℂ) (hq : ∀ z : ℂ, q.IsRoot z → 1 < ‖z‖) :
    ((rationalHardy p q hq : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[
      AddCircle.haarAddCircle (T := 1)]
      fun t ↦ p.eval (AddCircle.toCircle t : ℂ) / q.eval (AddCircle.toCircle t : ℂ) := by
  rw [rationalHardy_def]
  exact coe_hardyOfDiffContOnCl_ae _

/-- Two rational pairs defining the same function on `Metric.ball 0 1` yield the same element of
`TauCeti.HardySpace`. -/
theorem rationalHardy_congr {p₁ q₁ p₂ q₂ : Polynomial ℂ}
    {hq₁ : ∀ z : ℂ, q₁.IsRoot z → 1 < ‖z‖} {hq₂ : ∀ z : ℂ, q₂.IsRoot z → 1 < ‖z‖}
    (h : p₁ * q₂ = p₂ * q₁) :
    rationalHardy p₁ q₁ hq₁ = rationalHardy p₂ q₂ hq₂ := by
  rw [rationalHardy_def, rationalHardy_def]
  refine hardyOfDiffContOnCl_congr _ _ fun w hw ↦ ?_
  have h1 : q₁.eval w ≠ 0 := fun hroot ↦
    not_lt_of_ge (mem_ball_zero_iff.mp hw).le (hq₁ w hroot)
  have h2 : q₂.eval w ≠ 0 := fun hroot ↦
    not_lt_of_ge (mem_ball_zero_iff.mp hw).le (hq₂ w hroot)
  have hev := congrArg (fun r : Polynomial ℂ ↦ r.eval w) h
  rw [Polynomial.eval_mul, Polynomial.eval_mul] at hev
  exact (div_eq_div_iff h1 h2).mpr hev

@[simp]
theorem rationalHardy_poly_one (p : Polynomial ℂ)
    (h1 : ∀ z : ℂ, (1 : Polynomial ℂ).IsRoot z → 1 < ‖z‖) :
    rationalHardy p 1 h1 = polyHardy p := by
  rw [rationalHardy_def, polyHardy_def]
  refine hardyOfDiffContOnCl_congr _ _ fun w _ ↦ ?_
  simp

@[simp]
theorem rationalHardy_zero (q : Polynomial ℂ) (hq : ∀ z : ℂ, q.IsRoot z → 1 < ‖z‖) :
    rationalHardy 0 q hq = 0 := by
  rw [rationalHardy_def, hardyOfDiffContOnCl_eq_iff]
  intro w _
  simp

theorem rationalHardy_smul (c : ℂ) (p q : Polynomial ℂ)
    (hq : ∀ z : ℂ, q.IsRoot z → 1 < ‖z‖) :
    rationalHardy (c • p) q hq = c • rationalHardy p q hq := by
  rw [rationalHardy_def, hardyOfDiffContOnCl_eq_iff]
  intro w hw
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  rw [HardySpace.diskFunction_smul, diskFunction_rationalHardy p q hq hw',
    Polynomial.eval_smul, smul_eq_mul, mul_div_assoc]

/-- An `n`-admissible pair `(p₀, q₀)` is an `n`-best rational approximation to `f : HardySpace` if
`rationalHardy p₀ q₀` minimizes `‖f - rationalHardy p q‖` over all `n`-admissible pairs `(p, q)`.
-/
def IsBestRationalApprox (f : HardySpace) (n : ℕ) (p₀ q₀ : Polynomial ℂ) : Prop :=
  ∃ h₀ : IsAdmissibleRationalPair n p₀ q₀,
    ∀ (p q : Polynomial ℂ) (h : IsAdmissibleRationalPair n p q),
      ‖f - rationalHardy p₀ q₀ (fun z ↦ h₀.root_norm_gt_one (z := z))‖ ≤
        ‖f - rationalHardy p q (fun z ↦ h.root_norm_gt_one (z := z))‖

/-- Explicit propositional formula for `TauCeti.IsBestRationalApprox`. -/
theorem isBestRationalApprox_def (f : HardySpace) (n : ℕ) (p₀ q₀ : Polynomial ℂ) :
    IsBestRationalApprox f n p₀ q₀ =
      (∃ h₀ : IsAdmissibleRationalPair n p₀ q₀,
        ∀ (p q : Polynomial ℂ) (h : IsAdmissibleRationalPair n p q),
          ‖f - rationalHardy p₀ q₀ (fun z ↦ h₀.root_norm_gt_one (z := z))‖ ≤
            ‖f - rationalHardy p q (fun z ↦ h.root_norm_gt_one (z := z))‖) := by
  rw [IsBestRationalApprox]

/-- Definitional characterization of `TauCeti.IsBestRationalApprox`. -/
@[simp, grind =]
theorem isBestRationalApprox_iff {f : HardySpace} {n : ℕ} {p₀ q₀ : Polynomial ℂ} :
    IsBestRationalApprox f n p₀ q₀ ↔
      ∃ h₀ : IsAdmissibleRationalPair n p₀ q₀,
        ∀ (p q : Polynomial ℂ) (h : IsAdmissibleRationalPair n p q),
          ‖f - rationalHardy p₀ q₀ (fun z ↦ h₀.root_norm_gt_one (z := z))‖ ≤
            ‖f - rationalHardy p q (fun z ↦ h.root_norm_gt_one (z := z))‖ :=
  Iff.rfl

theorem IsBestRationalApprox.isAdmissible {f : HardySpace} {n : ℕ} {p₀ q₀ : Polynomial ℂ}
    (h : IsBestRationalApprox f n p₀ q₀) : IsAdmissibleRationalPair n p₀ q₀ := by
  rw [isBestRationalApprox_iff] at h
  exact h.1

theorem IsBestRationalApprox.norm_sub_le {f : HardySpace} {n : ℕ} {p₀ q₀ : Polynomial ℂ}
    (h : IsBestRationalApprox f n p₀ q₀) (hq₀ : ∀ z : ℂ, q₀.IsRoot z → 1 < ‖z‖)
    {p q : Polynomial ℂ} (hpq : IsAdmissibleRationalPair n p q)
    (hq : ∀ z : ℂ, q.IsRoot z → 1 < ‖z‖) :
    ‖f - rationalHardy p₀ q₀ hq₀‖ ≤ ‖f - rationalHardy p q hq‖ := by
  rw [isBestRationalApprox_iff] at h
  exact h.2 p q hpq

end RationalApproximation

/-! ### Positive, negative, and non-vacuity witnesses -/

section Witnesses

/-- Positive witness: `(1, 1)` is a `0`-admissible rational pair. -/
theorem isAdmissibleRationalPair_one_one : IsAdmissibleRationalPair 0 1 1 :=
  ⟨isCoprime_one_left, one_ne_zero, fun z hz ↦ by simp at hz,
    by simp, by simp⟩

/-- Positive witness: `(X, 1 - (1/2) X)` is a `1`-admissible rational pair. -/
theorem isAdmissibleRationalPair_X_one_sub_half_X :
    IsAdmissibleRationalPair 1 Polynomial.X (1 - Polynomial.C (1 / 2 : ℂ) * Polynomial.X) := by
  rw [isAdmissibleRationalPair_iff_no_common_root]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨hzX, hzq⟩
    simp only [Polynomial.IsRoot, Polynomial.eval_X] at hzX
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, hzX, mul_zero, sub_zero, one_ne_zero] at hzq
  · intro hq0
    have := congrArg (fun r : Polynomial ℂ ↦ r.eval 0) hq0
    simp at this
  · intro z hz
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] at hz
    have hz_eq : z = 2 := by
      have : (1 / 2 : ℂ) * z = 1 := sub_eq_zero.mp hz |>.symm
      calc
        z = 2 * ((1 / 2 : ℂ) * z) := by ring
        _ = 2 := by rw [this, mul_one]
    rw [hz_eq]
    norm_num
  · simp
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_mul_le).trans (by simp)

/-- Negative witness: `(X, 1 - (1/2) X)` fails `0`-admissibility because `natDegree X = 1 > 0`. -/
theorem not_isAdmissibleRationalPair_zero_X_one_sub_half_X :
    ¬ IsAdmissibleRationalPair 0 Polynomial.X (1 - Polynomial.C (1 / 2 : ℂ) * Polynomial.X) := by
  intro h
  have hdeg := h.natDegree_fst_le
  simp at hdeg

/-- Negative witness: a boundary root `‖z‖ = 1` violates `IsAdmissibleRationalPair`. -/
theorem not_isAdmissibleRationalPair_boundary_root (n : ℕ) :
    ¬ IsAdmissibleRationalPair n Polynomial.X (Polynomial.X - 1) := by
  intro h
  have hlt := h.root_norm_gt_one (z := 1) (by simp)
  norm_num at hlt

/-- Negative witness: a non-coprime pair `(X - 2, X - 2)` fails `IsAdmissibleRationalPair` even
when its denominator root lies outside the closed unit disc. -/
theorem not_isAdmissibleRationalPair_common_root (n : ℕ) :
    ¬ IsAdmissibleRationalPair n (Polynomial.X - 2) (Polynomial.X - 2) := by
  intro h
  rw [isAdmissibleRationalPair_iff_no_common_root] at h
  exact h.1 2 ⟨by simp, by simp⟩

/-- Positive witness: `hardyBasis 1` is a `2`-Blaschke form. -/
theorem isBlaschkeForm_hardyBasis_one_two : IsBlaschkeForm 2 (hardyBasis 1) := by
  refine ⟨![0, 0], ?_⟩
  rw [← takenakaMalmquist_zero_zero_one_eq_hardyBasis_one, takenakaMalmquistSpan_def]
  exact Submodule.subset_span ⟨1, rfl⟩

/-- Negative witness: `hardyBasis 1` is not a `1`-Blaschke form. -/
theorem not_isBlaschkeForm_hardyBasis_one_one : ¬ IsBlaschkeForm 1 (hardyBasis 1) := by
  rw [isBlaschkeForm_iff_exists_sum]
  rintro ⟨a, c, hc⟩
  rw [Fin.sum_univ_one] at hc
  have heval := congrArg (fun x : HardySpace ↦ x.diskFunction 0) hc
  rw [HardySpace.diskFunction_hardyBasis, zero_pow (by norm_num : 1 ≠ 0),
    HardySpace.diskFunction_smul, takenakaMalmquist_zero_index,
    HardySpace.diskFunction_normalize_reproducingKernel (a 0) (by simp)] at heval
  simp only [mul_zero, sub_zero, inv_one, mul_one] at heval
  have hsq : (√(1 - ‖(a 0 : ℂ)‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (a 0).2))).ne'
  rcases eq_or_ne (c 0) 0 with hc0 | hc0
  · rw [hc0, zero_smul] at hc
    have hnorm := congrArg norm hc
    simp only [norm_zero] at hnorm
    have h1 := hardyBasis.orthonormal.1 1
    linarith
  · exact hc0 ((mul_eq_zero.mp heval.symm).resolve_right hsq)

/-- Positive witness: `hardyBasis 1` is a non-degenerate `2`-Blaschke form at `![0, 0]`. -/
theorem isNondegenBlaschkeForm_zero_zero_hardyBasis_one :
    IsNondegenBlaschkeForm (![0, 0] : Fin 2 → Metric.ball (0 : ℂ) 1) (hardyBasis 1) := by
  rw [isNondegenBlaschkeForm_succ_iff]
  refine ⟨?_, ?_⟩
  · rw [← takenakaMalmquist_zero_zero_one_eq_hardyBasis_one, takenakaMalmquistSpan_def]
    exact Submodule.subset_span ⟨1, rfl⟩
  · have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    rw [hlast, takenakaMalmquist_zero_zero_one_eq_hardyBasis_one,
      inner_self_eq_one_of_norm_eq_one (hardyBasis.orthonormal.1 1)]
    exact one_ne_zero

/-- Non-vacuity witness: `![0, 0]` is a `2`-best Blaschke form approximation to `hardyBasis 1`. -/
theorem isBestBlaschkeApprox_zero_zero_hardyBasis_one :
    IsBestBlaschkeApprox (hardyBasis 1) (![0, 0] : Fin 2 → Metric.ball (0 : ℂ) 1) := by
  intro b
  have hmem : hardyBasis 1 ∈ takenakaMalmquistSpan (![0, 0] : Fin 2 → Metric.ball (0 : ℂ) 1) := by
    rw [← takenakaMalmquist_zero_zero_one_eq_hardyBasis_one, takenakaMalmquistSpan_def]
    exact Submodule.subset_span ⟨1, rfl⟩
  rw [Submodule.starProjection_eq_self_iff.mpr hmem, sub_self, norm_zero]
  exact norm_nonneg _

/-- Non-vacuity witness: `(X, 1)` is a `1`-best rational approximation to `hardyBasis 1`. -/
theorem isBestRationalApprox_hardyBasis_one :
    IsBestRationalApprox (hardyBasis 1) 1 Polynomial.X 1 := by
  have hadm : IsAdmissibleRationalPair 1 Polynomial.X 1 :=
    ⟨isCoprime_one_right, one_ne_zero, fun z hz ↦ by simp at hz, by simp, by simp⟩
  refine ⟨hadm, fun p q h ↦ ?_⟩
  rw [rationalHardy_poly_one, polyHardy_X, sub_self, norm_zero]
  exact norm_nonneg _

end Witnesses

end Papers.arxiv_2012_06184
