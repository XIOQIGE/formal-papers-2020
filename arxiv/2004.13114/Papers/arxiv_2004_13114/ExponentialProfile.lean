module

public import Papers.arxiv_2004_13114.SpatialProfile
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Topology.Algebra.Order.Field

/-!
# Exponential Spatial Tolerance Profile, Non-Vacuity Witnesses, and Formalization Notes

Formalizes Section IV of Kaushlendra Pandey and Abhishek Gupta, *"Coverage Improvement of Wireless
Sensor Networks via Spatial Profile Information"* (`arXiv:2004.13114v1`,
`CovImpCorrelationv12.2.tex`, lines 486–553), together with intended-domain non-vacuity witnesses
and formal counterexamples documenting three statement discrepancies in
`CovImpCorrelationv12.2.tex`, proved under standard Lean axioms:

- **Exponential tolerance function and radial inverse (Eqs. (13)–(14))**: `expToleranceFn`,
  `expToleranceRadius`, `isToleranceRadius_expProfile`, monotonicity in tolerance `τ`
  (`expToleranceRadius_mono_tol`), antitonicity and `w → ∞` limit in spatial variation rate `w`
  (`expToleranceRadius_anti_rate`, `tendsto_expToleranceRadius_atTop`), and monotonicity of the
  $\tau$-SAF and coverage improvement factor (`expSafFormula_ge_zeroTol`, `expCifFormula_ge_one`).
- **Intended-domain non-vacuity witness**: an explicit non-constant 2D environmental field
  `sampleField` satisfying `isSpatialProfileBounded_sampleField`, bundled with Section IV simulation
  parameters (`A = 1`, `w = 1/100`, `R_S = 80`, `τ = 10`, `λ = 1/1000`, `r = 50`, `m = 2`) in
  `intendedDomainWitness`.
- **Compiling formalization-note counterexamples**: `erratum_lemma1_counterexample`,
  `erratum_lemma3_counterexample`, and `erratum_remark4_counterexample`.

## Main declarations

- `Papers.arxiv_2004_13114.expToleranceFn`,
  `Papers.arxiv_2004_13114.expToleranceRadius`,
  `Papers.arxiv_2004_13114.isToleranceRadius_expProfile`.
- `Papers.arxiv_2004_13114.expToleranceRadius_mono_tol`,
  `Papers.arxiv_2004_13114.expToleranceRadius_anti_rate`,
  `Papers.arxiv_2004_13114.tendsto_expToleranceRadius_atTop`.
- `Papers.arxiv_2004_13114.expSafFormula_ge_zeroTol`,
  `Papers.arxiv_2004_13114.expCifFormula_ge_one`.
- `Papers.arxiv_2004_13114.sampleField`,
  `Papers.arxiv_2004_13114.isSpatialProfileBounded_sampleField`,
  `Papers.arxiv_2004_13114.intendedDomainWitness`.
- `Papers.arxiv_2004_13114.erratum_lemma1_counterexample`,
  `Papers.arxiv_2004_13114.erratum_lemma3_counterexample`,
  `Papers.arxiv_2004_13114.erratum_remark4_counterexample`.

## Source correspondence

- `CovImpCorrelationv12.2.tex` (`arXiv:2004.13114v1`):
  - Section IV, Eq. (13) (lines 488–493): `expToleranceFn`.
  - Section IV, Eq. (14) (lines 495–502): `expToleranceRadius`, `isToleranceRadius_expProfile`.
  - Section IV, qualitative & asymptotic behavior (lines 503–553):
    `expToleranceRadius_mono_tol`, `expToleranceRadius_anti_rate`,
    `tendsto_expToleranceRadius_atTop`, `expSafFormula_ge_zeroTol`, `expCifFormula_ge_one`.
  - Section IV, Fig. 1 (line 512): `sampleField`,
    `isSpatialProfileBounded_sampleField`, `intendedDomainWitness`.

## Formalization notes

- **Lemma 1 (`CovImpCorrelationv12.2.tex:185`) and Lemma 2 (lines 202–208)**: write
  `{y : |Θ(y) - Θ(x)| < τ} = B(x, R(τ, w))` for any field satisfying
  `|Θ(x) - Θ(y)| ≤ f(‖x - y‖, w)`. Counterexample for `Θ ≡ 0`, `A = 1`, `w = 1`, `τ = 2` is
  proved in `erratum_lemma1_counterexample`.
- **Lemma 3 (`CovImpCorrelationv12.2.tex:252`)**: prints
  `exp(-λ π R_S(τ)^2) (-λ π R_S(τ)^2)^k / k!` with a stray minus sign in the numerator, yielding
  a negative value for odd `k`. Counterexample for `λ = 1`, `R_eff = 1`, `k = 1` is proved in
  `erratum_lemma3_counterexample`.
- **Remark 2, Eq. (8) (`CovImpCorrelationv12.2.tex:377`)**: prints the maximum
  `m`-intersection probability as `m e^{-m} / m!` instead of `m^m e^{-m} / m!`. Counterexample for
  `m = 2` is proved in `erratum_remark4_counterexample`.
- See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2004_13114

/-! ### 1. Exponential Spatial Tolerance Model (Section IV, Eqs. (13)–(14)) -/

section ExponentialModel

/-- Exponential spatial tolerance function (Eq. (13)):
`f(d, w) = 0` when `d = 0` (`x = y`), and `f(d, w) = A * exp(w * d)` when `d ≠ 0` (`x ≠ y`). -/
@[expose] def expToleranceFn (A d w : ℝ) : ℝ :=
  if d = 0 then 0 else A * Real.exp (w * d)

theorem expToleranceFn_def (A d w : ℝ) :
    expToleranceFn A d w = if d = 0 then 0 else A * Real.exp (w * d) :=
  rfl

@[simp]
theorem expToleranceFn_zero (A w : ℝ) : expToleranceFn A 0 w = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem expToleranceFn_of_ne_zero {A d w : ℝ} (hd : d ≠ 0) :
    expToleranceFn A d w = A * Real.exp (w * d) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hd

theorem expToleranceFn_nonneg {A d w : ℝ} (hA : 0 ≤ A) : 0 ≤ expToleranceFn A d w := by
  rw [expToleranceFn_def]
  split_ifs
  · exact le_refl 0
  · positivity

/-- Radial inverse `R(τ, w)` of the exponential tolerance function (Eq. (14)):
`log(τ / A) / w` when `A < τ`, and `0` when `τ ≤ A`. -/
@[expose] def expToleranceRadius (A τ w : ℝ) : ℝ :=
  if A < τ then Real.log (τ / A) / w else 0

theorem expToleranceRadius_def (A τ w : ℝ) :
    expToleranceRadius A τ w = if A < τ then Real.log (τ / A) / w else 0 :=
  rfl

@[simp]
theorem expToleranceRadius_of_lt {A τ w : ℝ} (h : A < τ) :
    expToleranceRadius A τ w = Real.log (τ / A) / w :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

@[simp]
theorem expToleranceRadius_of_le {A τ w : ℝ} (h : τ ≤ A) :
    expToleranceRadius A τ w = 0 :=
  ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt_of_ge h)

theorem expToleranceRadius_nonneg {A τ w : ℝ} (hA : 0 < A) (hw : 0 < w) :
    0 ≤ expToleranceRadius A τ w := by
  rw [expToleranceRadius_def]
  split_ifs with hlt
  · have hdiv : 1 < τ / A := (one_lt_div hA).mpr hlt
    exact div_nonneg (Real.log_pos hdiv).le hw.le
  · exact le_refl 0

/-- **Eqs. (13)–(14) radial inverse compatibility.** For `0 < A` and `0 < w`, `expToleranceRadius A`
is the exact radial inverse of `expToleranceFn A` in the sense of `IsToleranceRadius`. -/
theorem isToleranceRadius_expProfile {A w : ℝ} (hA : 0 < A) (hw : 0 < w) :
    IsToleranceRadius (expToleranceFn A) (expToleranceRadius A) w := by
  rw [isToleranceRadius_def]
  refine ⟨fun τ _ ↦ expToleranceRadius_nonneg hA hw, fun d τ hd hτ ↦ ?_⟩
  rcases eq_or_lt_of_le hd with rfl | hdpos
  · simp [hτ, expToleranceRadius_nonneg hA hw]
  · rw [expToleranceFn_of_ne_zero hdpos.ne', expToleranceRadius_def]
    split_ifs with hlt
    · have hτpos : 0 < τ := hA.trans hlt
      rw [le_div_iff₀ hw, mul_comm d w, Real.le_log_iff_exp_le (div_pos hτpos hA),
        le_div_iff₀ hA, mul_comm]
    · push Not at hlt
      have hexp : 1 < Real.exp (w * d) := Real.one_lt_exp_iff.mpr (mul_pos hw hdpos)
      have hgt : τ < A * Real.exp (w * d) := by
        calc
          τ ≤ A := hlt
          _ = A * 1 := (mul_one A).symm
          _ < A * Real.exp (w * d) := mul_lt_mul_of_pos_left hexp hA
      exact ⟨fun h ↦ False.elim (not_le_of_gt hgt h), fun h ↦ False.elim (not_le_of_gt hdpos h)⟩

/-- Monotonicity of `expToleranceRadius A τ w` with respect to tolerance `τ ≥ 0`. -/
theorem expToleranceRadius_mono_tol {A w τ₁ τ₂ : ℝ} (hA : 0 < A) (hw : 0 < w)
    (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) :
    expToleranceRadius A τ₁ w ≤ expToleranceRadius A τ₂ w := by
  have hR := (isToleranceRadius_def _ _ _).mp (isToleranceRadius_expProfile hA hw)
  have hR₁ : 0 ≤ expToleranceRadius A τ₁ w := hR.1 τ₁ hτ₁
  have h1 : expToleranceFn A (expToleranceRadius A τ₁ w) w ≤ τ₁ :=
    (hR.2 (expToleranceRadius A τ₁ w) τ₁ hR₁ hτ₁).mpr le_rfl
  exact (hR.2 (expToleranceRadius A τ₁ w) τ₂ hR₁ (hτ₁.trans hτ)).mp (h1.trans hτ)

/-- Antitonicity of `expToleranceRadius A τ w` with respect to spatial variation rate `w > 0`. -/
theorem expToleranceRadius_anti_rate {A τ w₁ w₂ : ℝ} (hA : 0 < A) (hw₁ : 0 < w₁) (hw : w₁ ≤ w₂)
    (_hτ : 0 ≤ τ) :
    expToleranceRadius A τ w₂ ≤ expToleranceRadius A τ w₁ := by
  rw [expToleranceRadius_def, expToleranceRadius_def]
  split_ifs with hlt
  · have hlog : 0 ≤ Real.log (τ / A) := (Real.log_pos ((one_lt_div hA).mpr hlt)).le
    exact div_le_div_of_nonneg_left hlog hw₁ hw
  · exact le_refl 0

/-- As `w → ∞`, the additional sensing radius `expToleranceRadius A τ w` converges to `0`,
recovering the zero-tolerance sensing radius `R_S` (Section IV, line 503). -/
theorem tendsto_expToleranceRadius_atTop (A τ : ℝ) :
    Tendsto (fun w ↦ expToleranceRadius A τ w) atTop (𝓝 0) := by
  simp only [expToleranceRadius_def]
  split_ifs
  · exact tendsto_const_nhds.div_atTop tendsto_id
  · exact tendsto_const_nhds

/-- Allowing nonnegative tolerance radius `0 ≤ R_tol` never decreases the $\tau$-tolerance sensed
area fraction `1 - exp(-λ π R_eff^2)` relative to the zero-tolerance SAF `1 - exp(-λ π R_S^2)`. -/
theorem expSafFormula_ge_zeroTol {lam R_S R_tol : ℝ}
    (hlam : 0 ≤ lam) (hS : 0 ≤ R_S) (hT : 0 ≤ R_tol) :
    1 - Real.exp (-lam * Real.pi * R_S ^ 2) ≤
      1 - Real.exp (-lam * Real.pi * (R_S + R_tol) ^ 2) := by
  have hsq : R_S ^ 2 ≤ (R_S + R_tol) ^ 2 := by nlinarith
  have hpi : 0 ≤ lam * Real.pi := mul_nonneg hlam Real.pi_pos.le
  have hexp : -lam * Real.pi * (R_S + R_tol) ^ 2 ≤ -lam * Real.pi * R_S ^ 2 := by
    nlinarith
  linarith [Real.exp_le_exp.mpr hexp]

/-- For `0 < λ`, `0 < R_S`, and `0 ≤ R_tol`, the coverage improvement factor
`(1 - exp(-λ π (R_S + R_tol)^2)) / (1 - exp(-λ π R_S^2))` is at least `1`. -/
theorem expCifFormula_ge_one {lam R_S R_tol : ℝ}
    (hlam : 0 < lam) (hS : 0 < R_S) (hT : 0 ≤ R_tol) :
    1 ≤ (1 - Real.exp (-lam * Real.pi * (R_S + R_tol) ^ 2)) /
      (1 - Real.exp (-lam * Real.pi * R_S ^ 2)) := by
  have harg : -lam * Real.pi * R_S ^ 2 < 0 := by
    have hpos : 0 < lam * Real.pi * R_S ^ 2 := mul_pos (mul_pos hlam Real.pi_pos) (sq_pos_of_pos hS)
    linarith
  have hden : 0 < 1 - Real.exp (-lam * Real.pi * R_S ^ 2) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr harg)
  exact (one_le_div hden).mpr (expSafFormula_ge_zeroTol hlam.le hS.le hT)

end ExponentialModel

/-! ### 2. Intended-Domain Non-Vacuity Witness -/

section NonVacuity

private theorem abs_min_sub_min_le (a u v : ℝ) : |min a u - min a v| ≤ |u - v| := by
  rcases le_total a u with hau | hua <;> rcases le_total a v with hav | hva
  · rw [min_eq_left hau, min_eq_left hav, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [min_eq_left hau, min_eq_right hva]
    rw [abs_of_nonneg (sub_nonneg.mpr hva), abs_of_nonneg (sub_nonneg.mpr (hva.trans hau))]
    linarith
  · rw [min_eq_right hua, min_eq_left hav]
    rw [abs_of_nonpos (sub_nonpos.mpr hua), abs_of_nonpos (sub_nonpos.mpr (hua.trans hav))]
    linarith
  · rw [min_eq_right hua, min_eq_right hva]

/-- Explicit non-constant 2D environmental field `Θ(x) = min(A, A * w * ‖x‖)` on `Plane`. -/
@[expose] def sampleField (A w : ℝ) (x : Plane) : ℝ :=
  min A (A * w * ‖x‖)

theorem sampleField_def (A w : ℝ) (x : Plane) :
    sampleField A w x = min A (A * w * ‖x‖) :=
  rfl

theorem sampleField_zero {A w : ℝ} (hA : 0 ≤ A) : sampleField A w 0 = 0 := by
  simp [sampleField_def, hA]

theorem sampleField_eq_of_le_norm {A w : ℝ} {x : Plane} (hA : 0 ≤ A) (hw : 0 < w)
    (hx : 1 / w ≤ ‖x‖) :
    sampleField A w x = A := by
  rw [sampleField_def, min_eq_left]
  have h1 : 1 ≤ w * ‖x‖ := by
    rw [mul_comm]
    exact (div_le_iff₀ hw).mp hx
  nlinarith

/-- The non-constant field `sampleField A w` satisfies the exponential spatial profile bound
`IsSpatialProfileBounded (sampleField A w) (expToleranceFn A) w` for all `0 < A` and `0 < w`. -/
theorem isSpatialProfileBounded_sampleField {A w : ℝ} (hA : 0 < A) (hw : 0 < w) :
    IsSpatialProfileBounded (sampleField A w) (expToleranceFn A) w := by
  rw [isSpatialProfileBounded_def]
  intro x y
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hd : dist x y ≠ 0 := dist_ne_zero.mpr hxy
    rw [expToleranceFn_of_ne_zero hd, sampleField_def, sampleField_def]
    have h1 : |min A (A * w * ‖x‖) - min A (A * w * ‖y‖)| ≤ |A * w * ‖x‖ - A * w * ‖y‖| :=
      abs_min_sub_min_le A (A * w * ‖x‖) (A * w * ‖y‖)
    have hAw : 0 ≤ A * w := mul_nonneg hA.le hw.le
    have h2 : |A * w * ‖x‖ - A * w * ‖y‖| = A * w * |‖x‖ - ‖y‖| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hAw]
    have h3 : |‖x‖ - ‖y‖| ≤ dist x y := by
      rw [dist_eq_norm]
      exact abs_norm_sub_norm_le x y
    have h4 : w * dist x y ≤ Real.exp (w * dist x y) := by
      linarith [Real.add_one_le_exp (w * dist x y)]
    calc
      |min A (A * w * ‖x‖) - min A (A * w * ‖y‖)| ≤ A * w * |‖x‖ - ‖y‖| := h1.trans_eq h2
      _ ≤ A * w * dist x y := mul_le_mul_of_nonneg_left h3 hAw
      _ = A * (w * dist x y) := by ring
      _ ≤ A * Real.exp (w * dist x y) := mul_le_mul_of_nonneg_left h4 hA.le

/-- **Intended-domain non-vacuity witness.** On the Section IV baseline parameters (`A = 1`,
`w = 1/100`, `R_S = 80`, `τ = 10`, `λ = 1/1000`, `r = 50`, `m = 2`), the non-constant field
`sampleField A w` satisfies the exponential spatial profile bound, `expToleranceRadius A` is its
positive radial inverse, and `r < R_S(τ)` holds jointly. -/
theorem intendedDomainWitness :
    let A : ℝ := 1
    let w : ℝ := 1 / 100
    let R_S : ℝ := 80
    let τ : ℝ := 10
    let lam : ℝ := 1 / 1000
    let r : ℝ := 50
    let m : ℕ := 2
    IsSpatialProfileBounded (sampleField A w) (expToleranceFn A) w ∧
      (∃ x : Plane, sampleField A w x ≠ sampleField A w 0) ∧
      IsToleranceRadius (expToleranceFn A) (expToleranceRadius A) w ∧
      0 < expToleranceRadius A τ w ∧
      0 < R_S ∧
      0 < lam ∧
      0 < m ∧
      r < effectiveRadius R_S (expToleranceRadius A τ w) := by
  dsimp only
  have hA : (0 : ℝ) < 1 := by norm_num
  have hw : (0 : ℝ) < 1 / 100 := by norm_num
  have hRpos : 0 < expToleranceRadius 1 10 (1 / 100) := by
    rw [expToleranceRadius_of_lt (by norm_num)]
    exact div_pos (Real.log_pos (by norm_num)) hw
  refine ⟨isSpatialProfileBounded_sampleField hA hw, ?_, isToleranceRadius_expProfile hA hw,
    hRpos, by norm_num, by norm_num, by norm_num, ?_⟩
  · refine ⟨EuclideanSpace.single 0 100, ?_⟩
    have hx : sampleField 1 (1 / 100) (EuclideanSpace.single 0 100) = 1 := by
      refine sampleField_eq_of_le_norm hA.le hw ?_
      simp
    rw [hx, sampleField_zero hA.le]
    norm_num
  · rw [effectiveRadius_def]
    linarith

end NonVacuity

/-! ### 3. Compiling Counterexamples for Formalization Notes (`README.md`) -/

section Errata

/-- **Formalization note counterexample (Lemma 1, `CovImpCorrelationv12.2.tex:185`; also relevant to
Lemma 2, lines 202–208).** The constant zero field `Θ ≡ 0` satisfies
`IsSpatialProfileBounded Θ (expToleranceFn 1) 1`, yet for `τ = 2` the open tolerance set
`{y : Plane | |Θ y - Θ 0| < 2}` is `Set.univ`, which is strictly larger than
`Metric.closedBall (0 : Plane) (expToleranceRadius 1 2 1)`. -/
theorem erratum_lemma1_counterexample :
    let Θ : Plane → ℝ := fun _ ↦ 0
    let A : ℝ := 1
    let w : ℝ := 1
    let τ : ℝ := 2
    IsSpatialProfileBounded Θ (expToleranceFn A) w ∧
      IsToleranceRadius (expToleranceFn A) (expToleranceRadius A) w ∧
      0 < τ ∧
      {y : Plane | |Θ y - Θ 0| < τ} = Set.univ ∧
      {y : Plane | |Θ y - Θ 0| < τ} ≠
        Metric.closedBall (0 : Plane) (expToleranceRadius A τ w) := by
  dsimp only
  have hA : (0 : ℝ) < 1 := zero_lt_one
  have hw : (0 : ℝ) < 1 := zero_lt_one
  have huniv : {y : Plane | |(0 : ℝ) - 0| < 2} = Set.univ := by
    ext y
    simp
  refine ⟨?_, isToleranceRadius_expProfile hA hw, by norm_num, huniv, ?_⟩
  · rw [isSpatialProfileBounded_def]
    intro x y
    simpa using expToleranceFn_nonneg (d := dist x y) (w := 1) hA.le
  · rw [huniv]
    intro heq
    set R : ℝ := expToleranceRadius 1 2 1
    let y : Plane := EuclideanSpace.single 0 (max R 0 + 1)
    have hy_in : y ∈ Metric.closedBall (0 : Plane) R := by
      rw [← heq]
      exact mem_univ y
    rw [Metric.mem_closedBall, dist_zero_right] at hy_in
    have hnorm : ‖y‖ = max R 0 + 1 := by
      have hpos : 0 ≤ max R 0 + 1 := by linarith [le_max_right R 0]
      simp [y, abs_of_nonneg hpos]
    linarith [le_max_left R 0]

/-- **Formalization note counterexample (Lemma 3, `CovImpCorrelationv12.2.tex:252`).**
For `λ = 1`, `R_eff = 1`, and `k = 1`, the printed formula
`exp(-λ π R_eff^2) * (-λ π R_eff^2)^k / k!` is strictly negative (impossible for a probability),
whereas the corrected formula `exp(-λ π R_eff^2) * (λ π R_eff^2)^k / k!` is strictly positive. -/
theorem erratum_lemma3_counterexample :
    let lam : ℝ := 1
    let R_eff : ℝ := 1
    let k : ℕ := 1
    Real.exp (-(lam * Real.pi * R_eff ^ 2)) *
        (-(lam * Real.pi * R_eff ^ 2)) ^ k / (Nat.factorial k : ℝ) < 0 ∧
      0 < Real.exp (-(lam * Real.pi * R_eff ^ 2)) *
        (lam * Real.pi * R_eff ^ 2) ^ k / (Nat.factorial k : ℝ) := by
  dsimp only
  norm_num [Nat.factorial]
  exact mul_pos (Real.exp_pos _) Real.pi_pos

/-- **Formalization note counterexample (Remark 2, Eq. (8), `CovImpCorrelationv12.2.tex:377`).**
For `m = 2`, the printed maximum `m e^{-m} / m!` is strictly less than the true maximum
`m^m e^{-m} / m!` achieved at `λ^{opt} = m / (π (R_S(τ) + r)^2)`. -/
theorem erratum_remark4_counterexample :
    let m : ℕ := 2
    (m : ℝ) * Real.exp (-(m : ℝ)) / (Nat.factorial m : ℝ) <
      (m : ℝ) ^ m * Real.exp (-(m : ℝ)) / (Nat.factorial m : ℝ) := by
  dsimp only
  norm_num [Nat.factorial]
  linarith [Real.exp_pos (-2 : ℝ)]

end Errata

end Papers.arxiv_2004_13114
