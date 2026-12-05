module

/- Source paper attribution (adapted work):
   Adapted from: Jin Zhang and Yanhui Lv, "Finite element method for singularly perturbed
   problems with two parameters on a Bakhvalov-type mesh in 2D", arXiv:2011.12718 (v1),
   https://arxiv.org/abs/2011.12718. Copyright (c) 2020 Jin Zhang and Yanhui Lv, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2011_12718.ConvectionBase
public import Papers.arxiv_2011_12718.ExampleProblem

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Right-Layer Bump Profile and Mesh Helpers for Erratum 3 (`arXiv:2011.12718v1`, §5)

Provides the compactly supported $C^2$ bubble sum `xBump`, nodal vanishing properties of `piMod`
at $Q_1$ mesh nodes, piecewise-linear $Q_1$ cell representation `segAffine`, harmonic dyadic sum
estimates, and right-layer Bakhvalov-mesh denominator estimates used by
`Papers.«arxiv-2011.12718».ConvectionErratum` to refute the printed $N^{-(k+1)}$ rate in Lemma 10.

## Main declarations
- `bumpQ0`, `contDiff_bumpQ0`, `bumpQ0_bounds`, `integral_bumpQ0`
- `bumpCoeff`, `xBump`, `contDiff_xBump`, `xBump_eq_zero_of_not_in_cell`,
  `xBump_eq_zero_at_node`, `xBump_eq_zero_near_ends`, `iteratedDeriv_xBump_le`
- `exampleY_deriv_bounds`, `piMod_eq_zero_of_eq_zero_nodes`
- `scaledBasis_one_one`, `scaledBasis_one_zero`, `segAffine`, `segAffine_deriv`, `segAffine_bounds`
- `harmonic_dyadic_bounds`, `sum_Ico_sub_succ`, `log_div_le_of_rpow_ge_erratum3`,
  `rightDenom`, `rightDenom_shift`, `rightDenom_bounds`

## Source correspondence
- `V6-11-20.tex`: §5, Lemma 10 (`\label{eq:convection item-IV}`,
  line 1812) counterexample building blocks.

## Formalization notes
- Supports Note 3 (`ConvectionErratum.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2011_12718

open FiniteElement.AnisotropicLagrange MeasureTheory Set

/-! ### 1. Compactly Supported $C^2$ Unit-Interval Bubble `bumpQ0` -/

section BumpProfile

private def bumpPoly0 (t : ℝ) : ℝ := t ^ 3 * (1 - t) ^ 3
private def bumpPoly1 (t : ℝ) : ℝ := 3 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t)
private def bumpPoly2 (t : ℝ) : ℝ := 6 * t * (1 - t) * (1 - 5 * t * (1 - t))

/-- $C^2(\mathbb{R})$ bubble supported on $(0, 1)$, defined by `t^3 (1 - t)^3` on `(0, 1)`. -/
@[expose] def bumpQ0 (t : ℝ) : ℝ := if 0 < t ∧ t < 1 then t ^ 3 * (1 - t) ^ 3 else 0
private def bumpQ1 (t : ℝ) : ℝ := if 0 < t ∧ t < 1 then bumpPoly1 t else 0
private def bumpQ2 (t : ℝ) : ℝ := if 0 < t ∧ t < 1 then bumpPoly2 t else 0

/-- Evaluation of `bumpQ0` at any real point `t`. -/
theorem bumpQ0_def (t : ℝ) :
    bumpQ0 t = if 0 < t ∧ t < 1 then t ^ 3 * (1 - t) ^ 3 else 0 := rfl

private lemma bumpPoly0_hasDerivAt (t : ℝ) : HasDerivAt bumpPoly0 (bumpPoly1 t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 3) (3 * (1 - t) ^ 2 * (-1)) t := by
    simpa using hsub.fun_pow 3
  exact (h1.fun_mul h2).congr_deriv (by dsimp [bumpPoly1]; ring)

private lemma bumpPoly1_hasDerivAt (t : ℝ) : HasDerivAt bumpPoly1 (bumpPoly2 t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (6 * t) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact (hp.const_mul 3).congr_deriv (by ring)
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - t) * (-1)) t := by
    simpa using hsub.fun_pow 2
  have h3 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul 2)
  exact ((h1.fun_mul h2).fun_mul h3).congr_deriv (by dsimp [bumpPoly2]; ring)

private lemma continuous_bump_if {P : ℝ → ℝ} (hPc : Continuous P) (hP0 : P 0 = 0)
    (hP1 : P 1 = 0) : Continuous (fun t ↦ if 0 < t ∧ t < 1 then P t else 0) := by
  refine Continuous.if (fun a ha ↦ ?_) hPc continuous_const
  have hfr : {x : ℝ | 0 < x ∧ x < 1} = Set.Ioo (0 : ℝ) 1 := rfl
  rw [hfr, frontier_Ioo zero_lt_one] at ha
  rcases ha with rfl | rfl <;> simp [hP0, hP1]

private lemma bump_hasDerivAt {P Q : ℝ → ℝ} (hP : ∀ t, HasDerivAt P (Q t) t)
    (hP0 : P 0 = 0) (hP1 : P 1 = 0) (hQ0 : Q 0 = 0) (hQ1 : Q 1 = 0) (t : ℝ) :
    HasDerivAt (fun x ↦ if 0 < x ∧ x < 1 then P x else 0)
      (if 0 < t ∧ t < 1 then Q t else 0) t := by
  set F : ℝ → ℝ := fun x ↦ if 0 < x ∧ x < 1 then P x else 0
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hev : F =ᶠ[nhds t] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (Iio_mem_nhds ht0) fun x (hx : x < 0) ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_lt.mpr hx.le)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_lt.mpr ht0.le)]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [ite_eq_right_iff.mpr fun h ↦ (lt_irrefl (0 : ℝ) h.1).elim]
    have hL : HasDerivWithinAt F 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) 0).congr
        (fun x (hx : x ≤ 0) ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_lt.mpr hx))
        (ite_eq_right_iff.mpr fun h ↦ (lt_irrefl (0 : ℝ) h.1).elim)
    have hR : HasDerivWithinAt F 0 (Set.Ico 0 1) 0 := by
      have h0 : HasDerivWithinAt P 0 (Set.Ico 0 1) 0 := by
        simpa [hQ0] using (hP 0).hasDerivWithinAt
      exact h0.congr (fun x (hx : 0 ≤ x ∧ x < 1) ↦ by
        rcases eq_or_lt_of_le hx.1 with rfl | hx0
        · simp [F, hP0]
        · exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hx0, hx.2⟩).elim) (by simp [F, hP0])
    have hun : Set.Iic (0 : ℝ) ∪ Set.Ico (0 : ℝ) 1 = Set.Iio 1 := by
      ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ico, Set.mem_Iio]
      constructor
      · rintro (hx | hx) <;> linarith
      · intro hx; by_cases hx0 : x ≤ 0
        · exact Or.inl hx0
        · exact Or.inr ⟨(lt_of_not_ge hx0).le, hx⟩
    exact (hL.union hR).hasDerivAt (hun ▸ Iio_mem_nhds zero_lt_one)
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hev : F =ᶠ[nhds t] P :=
        Filter.mem_of_superset (Ioo_mem_nhds ht0 ht1) fun x hx ↦
          ite_eq_left_iff.mpr fun h ↦ (h hx).elim
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨ht0, ht1⟩).elim]
      exact (hP t).congr_of_eventuallyEq hev
    · rw [ite_eq_right_iff.mpr fun h ↦ (lt_irrefl (1 : ℝ) h.2).elim]
      have hL : HasDerivWithinAt F 0 (Set.Ioc 0 1) 1 := by
        have h1 : HasDerivWithinAt P 0 (Set.Ioc 0 1) 1 := by
          simpa [hQ1] using (hP 1).hasDerivWithinAt
        exact h1.congr (fun x (hx : 0 < x ∧ x ≤ 1) ↦ by
          rcases eq_or_lt_of_le hx.2 with rfl | hx1
          · simp [F, hP1]
          · exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hx.1, hx1⟩).elim) (by simp [F, hP1])
      have hR : HasDerivWithinAt F 0 (Set.Ici 1) 1 :=
        (hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) (0 : ℝ)).congr
          (fun x (hx : 1 ≤ x) ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt.mpr hx))
          (ite_eq_right_iff.mpr fun h ↦ (lt_irrefl (1 : ℝ) h.2).elim)
      have hun : Set.Ioc (0 : ℝ) 1 ∪ Set.Ici (1 : ℝ) = Set.Ioi 0 := by
        ext x; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ici, Set.mem_Ioi]
        constructor
        · rintro (hx | hx) <;> linarith
        · intro hx; by_cases hx1 : x ≤ 1
          · exact Or.inl ⟨hx, hx1⟩
          · exact Or.inr (lt_of_not_ge hx1).le
      exact (hL.union hR).hasDerivAt (hun ▸ Ioi_mem_nhds zero_lt_one)
    · have hev : F =ᶠ[nhds t] fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset (Ioi_mem_nhds ht1) fun x (hx : 1 < x) ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt.mpr hx.le)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt.mpr ht1.le)]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma bumpQ0_hasDerivAt (t : ℝ) : HasDerivAt bumpQ0 (bumpQ1 t) t :=
  bump_hasDerivAt bumpPoly0_hasDerivAt (by simp [bumpPoly0]) (by simp [bumpPoly0])
    (by simp [bumpPoly1]) (by simp [bumpPoly1]) t

private lemma bumpQ1_hasDerivAt (t : ℝ) : HasDerivAt bumpQ1 (bumpQ2 t) t :=
  bump_hasDerivAt bumpPoly1_hasDerivAt (by simp [bumpPoly1]) (by simp [bumpPoly1])
    (by simp [bumpPoly2]) (by simp [bumpPoly2]) t

/-- Global $C^2(\mathbb{R})$ smoothness of the cut-off bubble `bumpQ0`. -/
theorem contDiff_bumpQ0 : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) bumpQ0 := by
  have hc2 : Continuous bumpQ2 :=
    continuous_bump_if (by unfold bumpPoly2; fun_prop) (by simp [bumpPoly2]) (by simp [bumpPoly2])
  have hd1 : deriv bumpQ1 = bumpQ2 := funext fun t ↦ (bumpQ1_hasDerivAt t).deriv
  have hd0 : deriv bumpQ0 = bumpQ1 := funext fun t ↦ (bumpQ0_hasDerivAt t).deriv
  have h1 : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) bumpQ1 := by
    change ContDiff ℝ ((0 : WithTop ℕ∞) + 1) bumpQ1
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (bumpQ1_hasDerivAt t).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [hd1]; exact contDiff_zero.mpr hc2
  change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) bumpQ0
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (bumpQ0_hasDerivAt t).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [hd0]; exact h1

private lemma iteratedDeriv_bumpQ0_zero : iteratedDeriv 0 bumpQ0 = bumpQ0 := by
  ext t; simp

private lemma iteratedDeriv_bumpQ0_one : iteratedDeriv 1 bumpQ0 = bumpQ1 := by
  rw [iteratedDeriv_one]; exact funext fun t ↦ (bumpQ0_hasDerivAt t).deriv

private lemma iteratedDeriv_bumpQ0_two : iteratedDeriv 2 bumpQ0 = bumpQ2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_bumpQ0_one]
  exact funext fun t ↦ (bumpQ1_hasDerivAt t).deriv

private lemma bumpQ_bounds {t : ℝ} :
    0 ≤ bumpQ0 t ∧ bumpQ0 t ≤ 1 / 64 ∧ |bumpQ1 t| ≤ 3 / 16 ∧ |bumpQ2 t| ≤ 3 / 2 := by
  by_cases ht : 0 < t ∧ t < 1
  · set u := t * (1 - t)
    have hu0 : 0 ≤ u := mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)
    have hu14 : u ≤ 1 / 4 := by dsimp [u]; nlinarith [sq_nonneg (t - 1 / 2)]
    have h1m2 : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h5u : |1 - 5 * u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hq0_eq : bumpQ0 t = u ^ 3 := by
      rw [bumpQ0_def, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]; dsimp [u]; ring
    have hq1_eq : bumpQ1 t = 3 * u ^ 2 * (1 - 2 * t) := by
      rw [bumpQ1, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]; dsimp [bumpPoly1, u]; ring
    have hq2_eq : bumpQ2 t = 6 * u * (1 - 5 * u) := by
      rw [bumpQ2, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]; dsimp [bumpPoly2, u]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hq0_eq]; exact pow_nonneg hu0 3
    · rw [hq0_eq]; exact (pow_le_pow_left₀ hu0 hu14 3).trans_eq (by norm_num)
    · rw [hq1_eq, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
        abs_of_nonneg (sq_nonneg u)]
      have hu2 : u ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hu0 hu14 2
      nlinarith
    · rw [hq2_eq, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_of_nonneg hu0]
      nlinarith
  · simp [bumpQ0, bumpQ1, bumpQ2, ht]; norm_num

/-- Nonnegativity `0 ≤ bumpQ0 t` for all `t : ℝ`. -/
theorem bumpQ0_nonneg (t : ℝ) : 0 ≤ bumpQ0 t := bumpQ_bounds.1

/-- Exact unit-interval integral `∫ t in 0..1, bumpQ0 t = 1 / 140`. -/
theorem integral_bumpQ0 : ∫ t in (0 : ℝ)..1, bumpQ0 t = 1 / 140 := by
  have hcongr : Set.EqOn bumpQ0 bumpPoly0 (Set.uIcc 0 1) := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [bumpQ0, bumpPoly0]
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simp [bumpQ0, bumpPoly0]
      · simp [bumpQ0, bumpPoly0, ht0, ht1]
  rw [intervalIntegral.integral_congr hcongr]
  let F : ℝ → ℝ := fun t ↦ t ^ 4 / 4 - 3 * t ^ 5 / 5 + t ^ 6 / 2 - t ^ 7 / 7
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (bumpPoly0 t) t := fun t _ ↦ by
    have h4 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 4) (t ^ 3) t := by
      simpa using (hasDerivAt_pow 4 t).div_const 4
    have h5 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 5 / 5) (3 * t ^ 4) t := by
      convert ((hasDerivAt_pow 5 t).const_mul 3).div_const 5 using 1; ring
    have h6 : HasDerivAt (fun s : ℝ ↦ s ^ 6 / 2) (3 * t ^ 5) t := by
      convert (hasDerivAt_pow 6 t).div_const 2 using 1; ring
    have h7 : HasDerivAt (fun s : ℝ ↦ s ^ 7 / 7) (t ^ 6) t := by
      simpa using (hasDerivAt_pow 7 t).div_const 7
    exact (((h4.fun_sub h5).fun_add h6).fun_sub h7).congr_deriv (by dsimp [bumpPoly0]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by unfold bumpPoly0; fun_prop : Continuous bumpPoly0).intervalIntegrable 0 1)]
  dsimp [F]; norm_num

end BumpProfile

/-! ### 2. Multi-Cell Right-Layer Bubble Sum `xBump` and $C^2$ Derivative Bounds -/

section XBumpSection

/-- Amplitude weight `(1/4) h_{x, 2j}^2 μ₁^2 exp(-(1/2) μ₁ (1 - x_{2j}))` on cell `2j`. -/
@[expose] def bumpCoeff (T : TensorMesh) (μ₁ : ℝ) (j : ℕ) : ℝ :=
  (1 / 4 : ℝ) * (T.hx (2 * j)) ^ 2 * μ₁ ^ 2 * Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - T.x (2 * j)))

/-- Evaluation of `bumpCoeff`. -/
theorem bumpCoeff_def (T : TensorMesh) (μ₁ : ℝ) (j : ℕ) :
    bumpCoeff T μ₁ j = (1 / 4 : ℝ) * (T.hx (2 * j)) ^ 2 * μ₁ ^ 2 *
      Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - T.x (2 * j))) := rfl

/-- Nonnegativity of `bumpCoeff`. -/
theorem bumpCoeff_nonneg (T : TensorMesh) (μ₁ : ℝ) (j : ℕ) : 0 ≤ bumpCoeff T μ₁ j := by
  rw [bumpCoeff_def]; positivity

/-- Horizontal multi-bump right-layer factor supported on the even-indexed cells
`(x_{2j}, x_{2j+1})` with `3N/8 + 1 ≤ j < N/2`. -/
@[expose] def xBump (T : TensorMesh) (N : ℕ) (μ₁ x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico (3 * N / 8 + 1) (N / 2),
    bumpCoeff T μ₁ j * bumpQ0 ((x - T.x (2 * j)) / T.hx (2 * j))

/-- Definition of `xBump`. -/
theorem xBump_def (T : TensorMesh) (N : ℕ) (μ₁ x : ℝ) :
    xBump T N μ₁ x = ∑ j ∈ Finset.Ico (3 * N / 8 + 1) (N / 2),
      bumpCoeff T μ₁ j * bumpQ0 ((x - T.x (2 * j)) / T.hx (2 * j)) := rfl

private lemma iteratedDeriv_const_mul_comp_sub_div (c a h : ℝ) {g : ℝ → ℝ} {i : ℕ}
    (hi : i ≤ 2) (hg : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) g) (x : ℝ) :
    iteratedDeriv i (fun y ↦ c * g ((y - a) / h)) x =
      c * (h⁻¹) ^ i * iteratedDeriv i g ((x - a) / h) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_cast)
  have hd_aff : ∀ (f : ℝ → ℝ) (y : ℝ), Differentiable ℝ f →
      deriv (fun z ↦ f ((z - a) / h)) y = h⁻¹ * deriv f ((y - a) / h) := fun f y hf ↦ by
    have hfn : (fun z ↦ f ((z - a) / h)) = fun z ↦ f (h⁻¹ * (z + (-a))) := by
      ext z; congr 1; ring
    rw [hfn, deriv_comp_add_const (fun z ↦ f (h⁻¹ * z)) (-a) y,
      deriv_comp_mul_left h⁻¹ f (y + -a), smul_eq_mul]
    congr 2; ring
  rcases Nat.le_succ_iff.mp hi with hi1 | rfl
  · rcases Nat.le_succ_iff.mp hi1 with hi0 | rfl
    · simp [Nat.le_zero.mp hi0]
    · simp only [iteratedDeriv_one, pow_one]
      rw [deriv_const_mul_field, hd_aff g x (hg1.differentiable (by norm_num))]
      ring
  · have hd1 : deriv (fun z ↦ c * g ((z - a) / h)) =
        fun y ↦ (c * h⁻¹) * deriv g ((y - a) / h) := by
      ext y; rw [deriv_const_mul_field, hd_aff g y (hg1.differentiable (by norm_num))]; ring
    have hg' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) g := by
      rwa [show ((1 : WithTop ℕ∞) + 1) = ((2 : ℕ) : WithTop ℕ∞) by norm_num]
    have hdg : Differentiable ℝ (deriv g) :=
      (contDiff_succ_iff_deriv.mp hg').2.2.differentiable (by norm_num)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const_mul_field, hd_aff (deriv g) x hdg,
      iteratedDeriv_succ, iteratedDeriv_one]
    ring

/-- Global $C^2(\mathbb{R})$ regularity of `xBump T N μ₁`. -/
theorem contDiff_xBump (T : TensorMesh) (N : ℕ) (μ₁ : ℝ) :
    ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) (xBump T N μ₁) := by
  unfold xBump
  refine ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_bumpQ0.comp ?_)
  exact (contDiff_id.sub contDiff_const).div_const _

/-- `xBump` vanishes outside the open even-indexed intervals `(T.x (2j), T.x (2j + 1))`. -/
theorem xBump_eq_zero_of_not_in_cell {T : TensorMesh} (hT : T.IsRegular) {N : ℕ}
    (hN : N ≤ T.N) (μ₁ : ℝ) {x : ℝ}
    (hx : ∀ j ∈ Finset.Ico (3 * N / 8 + 1) (N / 2), ¬ (T.x (2 * j) < x ∧ x < T.x (2 * j + 1))) :
    xBump T N μ₁ x = 0 := by
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_lt : 2 * j < T.N := by have := (Finset.mem_Ico.mp hj).2; omega
  have hhx : 0 < T.hx (2 * j) := hT.hx_pos hj_lt
  have hnot : ¬ (0 < (x - T.x (2 * j)) / T.hx (2 * j) ∧
      (x - T.x (2 * j)) / T.hx (2 * j) < 1) := by
    rintro ⟨h0, h1⟩
    rw [lt_div_iff₀ hhx, zero_mul, sub_pos] at h0
    rw [div_lt_one hhx, sub_lt_iff_lt_add] at h1
    exact hx j hj ⟨h0, by linarith [TensorMesh.hx_def T (2 * j)]⟩
  simp [bumpQ0, hnot]

/-- `xBump` vanishes at every mesh node `T.x i` (`i ≤ T.N`). -/
theorem xBump_eq_zero_at_node {T : TensorMesh} (hT : T.IsRegular) {N : ℕ}
    (hN : N ≤ T.N) (μ₁ : ℝ) {i : ℕ} (hi : i ≤ T.N) : xBump T N μ₁ (T.x i) = 0 := by
  refine xBump_eq_zero_of_not_in_cell hT hN μ₁ fun j hj ⟨h1, h2⟩ ↦ ?_
  have hj_lt : 2 * j < T.N := by have := (Finset.mem_Ico.mp hj).2; omega
  have hlt1 : 2 * j < i := by
    by_contra! hle
    exact (hT.x_le_x hle hj_lt.le).not_gt h1
  have hlt2 : i < 2 * j + 1 := by
    by_contra! hle
    exact (hT.x_le_x hle hi).not_gt h2
  omega

/-- When `8 ∣ N`, `xBump` vanishes identically on `[0, x_{3N/4+2}]` and on `[x_{N-1}, 1]`. -/
theorem xBump_eq_zero_near_ends {T : TensorMesh} (hT : T.IsRegular) {N : ℕ}
    (hN8 : 8 ∣ N) (hN : N ≤ T.N) (μ₁ : ℝ) {x : ℝ}
    (hx : x ≤ T.x (3 * N / 4 + 2) ∨ T.x (N - 1) ≤ x) :
    xBump T N μ₁ x = 0 := by
  rcases hN8 with ⟨q, rfl⟩
  refine xBump_eq_zero_of_not_in_cell hT hN μ₁ fun j hj ⟨h1, h2⟩ ↦ ?_
  have hj' := Finset.mem_Ico.mp hj
  rcases hx with hxL | hxR
  · have h3q : 3 * (8 * q) / 4 + 2 ≤ 2 * j := by omega
    have hle : T.x (3 * (8 * q) / 4 + 2) ≤ T.x (2 * j) := hT.x_le_x h3q (by omega)
    linarith
  · have hle : T.x (2 * j + 1) ≤ T.x (8 * q - 1) := hT.x_le_x (by omega) (by omega)
    linarith

/-- Pointwise derivative decay `|d^i/dx^i xBump| ≤ (1/2) μ₁^i exp(-(1/2) μ₁ (1 - x))` for
`i ≤ 2`. -/
theorem iteratedDeriv_xBump_le {T : TensorMesh} (hT : T.IsRegular) {N : ℕ}
    (hN : N ≤ T.N) {μ₁ : ℝ} (hμ₁ : 0 < μ₁)
    (hhx : ∀ j ∈ Finset.Ico (3 * N / 8 + 1) (N / 2), T.hx (2 * j) ≤ 4 * μ₁⁻¹)
    {x : ℝ} (_hx : x ∈ Set.Icc (0 : ℝ) 1) {i : ℕ} (hi : i ≤ 2) :
    |iteratedDeriv i (xBump T N μ₁) x| ≤
      (1 / 2 : ℝ) * μ₁ ^ i * Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - x)) := by
  let S := Finset.Ico (3 * N / 8 + 1) (N / 2)
  have hsum_eq : iteratedDeriv i (xBump T N μ₁) x =
      ∑ j ∈ S, bumpCoeff T μ₁ j * (T.hx (2 * j))⁻¹ ^ i *
        iteratedDeriv i bumpQ0 ((x - T.x (2 * j)) / T.hx (2 * j)) := by
    have hterm : ∀ j ∈ S, ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞)
        (fun y ↦ bumpCoeff T μ₁ j * bumpQ0 ((y - T.x (2 * j)) / T.hx (2 * j))) := fun j _ ↦
      contDiff_const.mul (contDiff_bumpQ0.comp ((contDiff_id.sub contDiff_const).div_const _))
    have hsat : ∀ j ∈ S, ContDiffAt ℝ (i : ℕ)
        (fun y ↦ bumpCoeff T μ₁ j * bumpQ0 ((y - T.x (2 * j)) / T.hx (2 * j))) x := fun j hj ↦
      ((hterm j hj).of_le (by exact_mod_cast hi)).contDiffAt
    change iteratedDeriv i (fun y ↦ ∑ j ∈ S,
      bumpCoeff T μ₁ j * bumpQ0 ((y - T.x (2 * j)) / T.hx (2 * j))) x = _
    rw [iteratedDeriv_fun_sum hsat]
    exact Finset.sum_congr rfl fun j _ ↦
      iteratedDeriv_const_mul_comp_sub_div _ _ _ hi contDiff_bumpQ0 x
  rw [hsum_eq]
  have hterm_zero : ∀ j ∈ S, ¬ (T.x (2 * j) < x ∧ x < T.x (2 * j + 1)) →
      bumpCoeff T μ₁ j * (T.hx (2 * j))⁻¹ ^ i *
        iteratedDeriv i bumpQ0 ((x - T.x (2 * j)) / T.hx (2 * j)) = 0 := fun j hj hnot ↦ by
    have hj_lt : 2 * j < T.N := by have := (Finset.mem_Ico.mp hj).2; omega
    have hhx_pos : 0 < T.hx (2 * j) := hT.hx_pos hj_lt
    have hnt : ¬ (0 < (x - T.x (2 * j)) / T.hx (2 * j) ∧
        (x - T.x (2 * j)) / T.hx (2 * j) < 1) := by
      rintro ⟨h0, h1⟩
      rw [lt_div_iff₀ hhx_pos, zero_mul, sub_pos] at h0
      rw [div_lt_one hhx_pos, sub_lt_iff_lt_add] at h1
      exact hnot ⟨h0, by linarith [TensorMesh.hx_def T (2 * j)]⟩
    rcases Nat.le_succ_iff.mp hi with hi1 | rfl
    · rcases Nat.le_succ_iff.mp hi1 with hi0 | rfl
      · rw [Nat.le_zero.mp hi0, iteratedDeriv_bumpQ0_zero]; simp [bumpQ0, hnt]
      · rw [iteratedDeriv_bumpQ0_one]; simp [bumpQ1, hnt]
    · rw [iteratedDeriv_bumpQ0_two]; simp [bumpQ2, hnt]
  by_cases hex : ∃ j ∈ S, T.x (2 * j) < x ∧ x < T.x (2 * j + 1)
  · obtain ⟨j₀, hj₀, hlt0, hlt1⟩ := hex
    have hj₀_lt : 2 * j₀ < T.N := by have := (Finset.mem_Ico.mp hj₀).2; omega
    have hhx_pos : 0 < T.hx (2 * j₀) := hT.hx_pos hj₀_lt
    have hsingle : ∑ j ∈ S, bumpCoeff T μ₁ j * (T.hx (2 * j))⁻¹ ^ i *
        iteratedDeriv i bumpQ0 ((x - T.x (2 * j)) / T.hx (2 * j)) =
        bumpCoeff T μ₁ j₀ * (T.hx (2 * j₀))⁻¹ ^ i *
          iteratedDeriv i bumpQ0 ((x - T.x (2 * j₀)) / T.hx (2 * j₀)) := by
      refine Finset.sum_eq_single j₀ (fun j hj hne ↦ hterm_zero j hj fun ⟨ha, hb⟩ ↦ ?_)
        (fun h ↦ absurd hj₀ h)
      have hj_lt : 2 * j < T.N := by have := (Finset.mem_Ico.mp hj).2; omega
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle : T.x (2 * j + 1) ≤ T.x (2 * j₀) := hT.x_le_x (by omega) hj₀_lt.le
        linarith
      · have hle : T.x (2 * j₀ + 1) ≤ T.x (2 * j) := hT.x_le_x (by omega) hj_lt.le
        linarith
    rw [hsingle, abs_mul, abs_mul, abs_pow, abs_of_nonneg (inv_nonneg.mpr hhx_pos.le)]
    have hexp : Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - T.x (2 * j₀))) ≤
        Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - x)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hcoeff_nn : 0 ≤ bumpCoeff T μ₁ j₀ := bumpCoeff_nonneg T μ₁ j₀
    have hhm : T.hx (2 * j₀) * μ₁ ≤ 4 := by
      have h1 := mul_le_mul_of_nonneg_right (hhx j₀ hj₀) hμ₁.le
      rwa [mul_assoc, inv_mul_cancel₀ hμ₁.ne', mul_one] at h1
    rw [abs_of_nonneg hcoeff_nn]
    rcases bumpQ_bounds (t := (x - T.x (2 * j₀)) / T.hx (2 * j₀)) with ⟨hq0_nn, hq0, hq1, hq2⟩
    rcases Nat.le_succ_iff.mp hi with hi1 | rfl
    · rcases Nat.le_succ_iff.mp hi1 with hi0 | rfl
      · rw [Nat.le_zero.mp hi0, pow_zero, pow_zero, mul_one, mul_one,
          iteratedDeriv_bumpQ0_zero, abs_of_nonneg hq0_nn]
        calc bumpCoeff T μ₁ j₀ * bumpQ0 ((x - T.x (2 * j₀)) / T.hx (2 * j₀))
            ≤ bumpCoeff T μ₁ j₀ * (1 / 64 : ℝ) := mul_le_mul_of_nonneg_left hq0 hcoeff_nn
          _ = (1 / 256 : ℝ) * (T.hx (2 * j₀) * μ₁) ^ 2 *
                Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - T.x (2 * j₀))) := by
              rw [bumpCoeff_def]; ring
          _ ≤ (1 / 256 : ℝ) * 4 ^ 2 * Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - x)) := by
              gcongr
          _ ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - x)) := by
              nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * μ₁ * (1 - x))]
      · rw [pow_one, pow_one, iteratedDeriv_bumpQ0_one]
        calc bumpCoeff T μ₁ j₀ * (T.hx (2 * j₀))⁻¹ *
              |bumpQ1 ((x - T.x (2 * j₀)) / T.hx (2 * j₀))|
            ≤ bumpCoeff T μ₁ j₀ * (T.hx (2 * j₀))⁻¹ * (3 / 16 : ℝ) := by gcongr
          _ = (3 / 64 : ℝ) * (T.hx (2 * j₀) * μ₁) * μ₁ *
                Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - T.x (2 * j₀))) := by
              rw [bumpCoeff_def]; field_simp [hhx_pos.ne']; ring
          _ ≤ (3 / 64 : ℝ) * 4 * μ₁ * Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - x)) := by gcongr
          _ ≤ (1 / 2 : ℝ) * μ₁ * Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - x)) := by
              have : 0 ≤ μ₁ * Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - x)) := by positivity
              linarith
    · rw [iteratedDeriv_bumpQ0_two]
      calc bumpCoeff T μ₁ j₀ * (T.hx (2 * j₀))⁻¹ ^ 2 *
            |bumpQ2 ((x - T.x (2 * j₀)) / T.hx (2 * j₀))|
          ≤ bumpCoeff T μ₁ j₀ * (T.hx (2 * j₀))⁻¹ ^ 2 * (3 / 2 : ℝ) := by gcongr
        _ = (3 / 8 : ℝ) * μ₁ ^ 2 * Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - T.x (2 * j₀))) := by
            rw [bumpCoeff_def]; field_simp [hhx_pos.ne']; ring
        _ ≤ (1 / 2 : ℝ) * μ₁ ^ 2 * Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - x)) := by
            have h1 : (3 / 8 : ℝ) * μ₁ ^ 2 * Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - T.x (2 * j₀))) ≤
                (3 / 8 : ℝ) * μ₁ ^ 2 * Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - x)) := by gcongr
            have : 0 ≤ μ₁ ^ 2 * Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - x)) := by positivity
            linarith
  · push Not at hex
    rw [Finset.sum_eq_zero fun j hj ↦ hterm_zero j hj fun ⟨ha, hb⟩ ↦ (hex j hj ha).not_gt hb,
      abs_zero]
    positivity

end XBumpSection

/-! ### 3. Vertical Layer Derivatives, Zero-Node Vanishing, $Q_1$ Basis, and Dyadic Mesh Sums -/

section CounterexampleToolkit

private lemma iteratedDeriv_const_mul_exp_affine (c a b : ℝ) (i : ℕ) :
    iteratedDeriv i (fun t ↦ c * Real.exp (a * t + b)) =
      fun t ↦ c * a ^ i * Real.exp (a * t + b) := by
  induction i with
  | zero => ext t; simp
  | succ i ih =>
    ext t; rw [iteratedDeriv_succ, ih]
    have hlin : HasDerivAt (fun s ↦ a * s + b) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).fun_add (hasDerivAt_const t b)
    exact ((hlin.exp.const_mul (c * a ^ i)).congr_deriv (by ring)).deriv

/-- Derivative bounds for the vertical factors `exampleYS`, `exampleY20`, and `exampleY21`
entering the Assumption 1 check on `u = xBump * yex`. -/
theorem exampleY_deriv_bounds {ε₁ : ℝ} (hε₁ : 0 < ε₁) (y : ℝ)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) :
    |iteratedDeriv j (exampleYS ε₁) y| ≤ 2 ∧
      |iteratedDeriv j (exampleY20 ε₁) y| ≤
        1 * ε₁ ^ (-(j : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * y / Real.sqrt ε₁) ∧
      |iteratedDeriv j (exampleY21 ε₁) y| ≤
        1 * ε₁ ^ (-(j : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * (1 - y) / Real.sqrt ε₁) := by
  have hs : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hε₁
  have hS : |iteratedDeriv j (exampleYS ε₁) y| ≤ 2 := by
    have hexp : Real.exp (-1 / Real.sqrt ε₁) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hs).le
    cases j with
    | zero =>
      rw [iteratedDeriv_zero, exampleYS_apply, abs_of_pos (by positivity)]
      linarith
    | succ j =>
      have hz : ∀ m (t : ℝ), iteratedDeriv (m + 1) (exampleYS ε₁) t = 0 := fun m t ↦ by
        induction m generalizing t with
        | zero =>
          rw [iteratedDeriv_one]
          simp only [exampleYS_def, deriv_const']
        | succ m ih =>
          rw [iteratedDeriv_succ, show iteratedDeriv (m + 1) (exampleYS ε₁) = fun _ ↦ 0 from
            funext ih]
          simp
      rw [hz j y, abs_zero]; norm_num
  have hpow : ((Real.sqrt ε₁)⁻¹) ^ j = ε₁ ^ (-(j : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hε₁.le, ← Real.rpow_natCast, ← Real.rpow_mul hε₁.le]
    congr 1; ring
  have h20 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv j (exampleY20 ε₁) t| ≤
      1 * ε₁ ^ (-(j : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * t / Real.sqrt ε₁) := fun t ht ↦ by
    have hfn : exampleY20 ε₁ = fun s ↦ (-1 : ℝ) * Real.exp ((-(Real.sqrt ε₁)⁻¹) * s + 0) := by
      ext s; simp [exampleY20_def, div_eq_mul_inv, mul_comm]
    rw [hfn, congrFun (iteratedDeriv_const_mul_exp_affine (-1) (-(Real.sqrt ε₁)⁻¹) 0 j) t,
      abs_mul, abs_mul, abs_neg, abs_one, one_mul, abs_pow, abs_neg,
      abs_of_nonneg (inv_nonneg.mpr hs.le), abs_of_pos (Real.exp_pos _), hpow, one_mul, add_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [show -(Real.sqrt ε₁)⁻¹ * t = -t / Real.sqrt ε₁ by ring]
    exact div_le_div_of_nonneg_right (by linarith [ht.1]) hs.le
  have h21 : |iteratedDeriv j (exampleY21 ε₁) y| ≤
      1 * ε₁ ^ (-(j : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * (1 - y) / Real.sqrt ε₁) := by
    have hcomp : exampleY21 ε₁ = fun t ↦ exampleY20 ε₁ (1 - t) := rfl
    rw [hcomp, congrFun (iteratedDeriv_comp_const_sub j (exampleY20 ε₁) 1) y]
    simpa [smul_eq_mul, abs_mul] using
      h20 (1 - y) ⟨sub_nonneg.mpr hy.2, sub_le_self 1 hy.1⟩
  exact ⟨hS, h20 y hy, h21⟩

/-- If `v` vanishes at all coarse mesh vertices `(T.x i, T.y j)`, then `piMod T 1 v ≡ 0`. -/
theorem piMod_eq_zero_of_eq_zero_nodes {T : TensorMesh} (hN : 4 ≤ T.N) {v : ℝ × ℝ → ℝ}
    (hv : ∀ i ≤ T.N, ∀ j ≤ T.N, v (T.x i, T.y j) = 0) (p : ℝ × ℝ) :
    piMod T 1 v p = 0 := by
  have hlag : T.lagrangeInterp 1 v p = 0 := by
    rw [TensorMesh.lagrangeInterp_def]
    refine Finset.sum_eq_zero fun q₁ hq₁ ↦ Finset.sum_eq_zero fun q₂ hq₂ ↦ ?_
    rcases mem_nodeFinset_iff.mp hq₁ with ⟨hi, hs⟩ | hq1_end <;>
      rcases mem_nodeFinset_iff.mp hq₂ with ⟨hj, ht⟩ | hq2_end
    · rw [show q₁.2 = 0 by omega, show q₂.2 = 0 by omega, TensorMesh.subnodeX_zero,
        TensorMesh.subnodeY_zero, hv q₁.1 hi.le q₂.1 hj.le, zero_mul]
    · rw [show q₁.2 = 0 by omega, hq2_end.1, hq2_end.2, TensorMesh.subnodeX_zero,
        TensorMesh.subnodeY_zero, hv q₁.1 hi.le T.N le_rfl, zero_mul]
    · rw [hq1_end.1, hq1_end.2, show q₂.2 = 0 by omega, TensorMesh.subnodeX_zero,
        TensorMesh.subnodeY_zero, hv T.N le_rfl q₂.1 hj.le, zero_mul]
    · rw [hq1_end.1, hq1_end.2, hq2_end.1, hq2_end.2, TensorMesh.subnodeX_zero,
        TensorMesh.subnodeY_zero, hv T.N le_rfl T.N le_rfl, zero_mul]
  have hx1 : T.subnodeX 1 (3 * T.N / 4) 1 = T.x (3 * T.N / 4 + 1) :=
    T.subnodeX_self le_rfl (3 * T.N / 4)
  have h34 : 3 * T.N / 4 + 1 ≤ T.N := by omega
  have hP : projP T 1 v p = 0 := by
    rw [projP_def, Finset.Icc_self, Finset.sum_singleton, hx1, TensorMesh.subnodeY_zero,
      hv _ h34 T.N le_rfl, zero_mul, add_zero]
    exact Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun t ht ↦ by
      rw [show t = 0 by have := Finset.mem_range.mp ht; omega, TensorMesh.subnodeY_zero,
        hv _ h34 j (Finset.mem_range.mp hj).le, zero_mul]
  have hTh : projTheta T 1 v p = 0 := by
    rw [projTheta_def, Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton, hx1,
      TensorMesh.subnodeY_zero, TensorMesh.subnodeY_zero, hv _ h34 0 (Nat.zero_le _),
      hv _ h34 T.N le_rfl, zero_mul, zero_mul, add_zero]
  rw [piMod_def, hlag, hP, hTh]; ring

/-- Closed-form right `P₁` Lagrange basis function `(x - a) / (b - a)` on `[a, b]`. -/
theorem scaledBasis_one_one {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    scaledBasis 1 a b 1 x = (x - a) / (b - a) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  let P : Polynomial ℝ := (Polynomial.X - Polynomial.C a) * Polynomial.C (b - a)⁻¹
  have hPdeg : P ∈ Polynomial.degreeLE ℝ 1 := by
    rw [Polynomial.mem_degreeLE]
    have hd1 : (Polynomial.X - Polynomial.C a : Polynomial ℝ).degree ≤ (1 : ℕ) :=
      (Polynomial.degree_sub_le _ _).trans (max_le Polynomial.degree_X_le
        (Polynomial.degree_C_le.trans (by simp)))
    exact (Polynomial.degree_mul_le _ _).trans
      (by simpa using add_le_add hd1 (Polynomial.degree_C_le : (Polynomial.C (b - a)⁻¹).degree ≤ 0))
  have hval := lagrangeInterp1D_eval_poly 1 hab P hPdeg x
  rw [lagrangeInterp1D_def, Fin.sum_univ_two] at hval
  have h0 : P.eval (localNode 1 a b 0) = 0 := by simp [P, localNode_zero]
  have h1 : P.eval (localNode 1 a b 1) = 1 := by
    have : localNode 1 a b 1 = b := localNode_last le_rfl a b
    rw [this]; simp [P, mul_inv_cancel₀ hba]
  have hPx : P.eval x = (x - a) / (b - a) := by simp [P, div_eq_mul_inv]
  rw [h0, h1, zero_mul, one_mul, zero_add, hPx] at hval
  exact hval

/-- Closed-form left `P₁` Lagrange basis function `(b - x) / (b - a)` on `[a, b]`. -/
theorem scaledBasis_one_zero {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    scaledBasis 1 a b 0 x = (b - x) / (b - a) := by
  have hsum := sum_scaledBasis_eq_one 1 a b x
  rw [Fin.sum_univ_two, scaledBasis_one_one hab x] at hsum
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc scaledBasis 1 a b 0 x = 1 - (x - a) / (b - a) := by linarith
    _ = (b - x) / (b - a) := by field_simp [hba]; ring

/-- Affine interpolant on `[a, b]` taking values `v₀` at `a` and `v₁` at `b`. -/
@[expose] def segAffine (a b v₀ v₁ x : ℝ) : ℝ :=
  v₀ * ((b - x) / (b - a)) + v₁ * ((x - a) / (b - a))

/-- Evaluation formula for `segAffine`. -/
theorem segAffine_def (a b v₀ v₁ x : ℝ) :
    segAffine a b v₀ v₁ x = v₀ * ((b - x) / (b - a)) + v₁ * ((x - a) / (b - a)) := rfl

/-- Constant derivative `(v₁ - v₀) / (b - a)` of `segAffine a b v₀ v₁`. -/
theorem segAffine_deriv {a b : ℝ} (hab : a ≠ b) (v₀ v₁ x : ℝ) :
    deriv (segAffine a b v₀ v₁) x = (v₁ - v₀) / (b - a) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (b - s) / (b - a)) (-(b - a)⁻¹) x := by
    have hsub : HasDerivAt (fun s : ℝ ↦ b - s) (-1) x := by
      simpa using (hasDerivAt_const x b).fun_sub (hasDerivAt_id x)
    exact (hsub.div_const (b - a)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ (s - a) / (b - a)) (b - a)⁻¹ x := by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - a) 1 x := by
      simpa using (hasDerivAt_id x).fun_sub (hasDerivAt_const x a)
    exact (hsub.div_const (b - a)).congr_deriv (by ring)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  exact ((h1.const_mul v₀).fun_add (h2.const_mul v₁)).congr_deriv
    (by field_simp [hba]; ring) |>.deriv

/-- Convex-combination bounds `0 ≤ segAffine a b v₀ v₁ x ≤ max v₀ v₁` on `[a, b]`. -/
theorem segAffine_bounds {a b v₀ v₁ x : ℝ} (hab : a < b) (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁)
    (hx : x ∈ Set.Icc a b) :
    0 ≤ segAffine a b v₀ v₁ x ∧ segAffine a b v₀ v₁ x ≤ max v₀ v₁ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht0 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) hba.le
  have ht1 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by field_simp [hba.ne']; ring
  rw [segAffine_def]
  refine ⟨by positivity, ?_⟩
  have h1 : v₀ * ((b - x) / (b - a)) ≤ max v₀ v₁ * ((b - x) / (b - a)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) ht0
  have h2 : v₁ * ((x - a) / (b - a)) ≤ max v₀ v₁ * ((x - a) / (b - a)) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) ht1
  linarith [show max v₀ v₁ * ((b - x) / (b - a)) + max v₀ v₁ * ((x - a) / (b - a)) =
    max v₀ v₁ by rw [← mul_add, hsum, mul_one]]

/-- Dyadic harmonic-sum lower and upper bounds `K / 2 ≤ ∑_{r = 1}^{2^K - 1} r⁻¹ ≤ K`. -/
theorem harmonic_dyadic_bounds (K : ℕ) :
    (K : ℝ) / 2 ≤ ∑ r ∈ Finset.Ico (1 : ℕ) (2 ^ K), (r : ℝ)⁻¹ ∧
      ∑ r ∈ Finset.Ico (1 : ℕ) (2 ^ K), (r : ℝ)⁻¹ ≤ (K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    have h2 : 2 ^ K ≤ 2 ^ (K + 1) := by rw [pow_succ]; omega
    rw [← Finset.sum_Ico_consecutive (f := fun r : ℕ ↦ (r : ℝ)⁻¹) h1 h2]
    have hcard : (Finset.Ico (2 ^ K : ℕ) (2 ^ (K + 1) : ℕ)).card = 2 ^ K := by
      rw [Nat.card_Ico, pow_succ]; omega
    have h2K_pos : (0 : ℝ) < (2 ^ K : ℕ) := by positivity
    have hblock_lo :
        (1 / 2 : ℝ) ≤ ∑ r ∈ Finset.Ico (2 ^ K : ℕ) (2 ^ (K + 1) : ℕ), (r : ℝ)⁻¹ := by
      have hle : ∑ _ ∈ Finset.Ico (2 ^ K : ℕ) (2 ^ (K + 1) : ℕ), ((2 ^ (K + 1) : ℕ) : ℝ)⁻¹ ≤
          ∑ r ∈ Finset.Ico (2 ^ K : ℕ) (2 ^ (K + 1) : ℕ), (r : ℝ)⁻¹ :=
        Finset.sum_le_sum fun r hr ↦ by
          have hr' := Finset.mem_Ico.mp hr
          exact inv_anti₀ (by exact_mod_cast (by omega : 0 < r)) (by exact_mod_cast hr'.2.le)
      refine le_trans ?_ hle
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      push_cast; rw [pow_succ]; field_simp [h2K_pos.ne']; exact le_rfl
    have hblock_hi :
        ∑ r ∈ Finset.Ico (2 ^ K : ℕ) (2 ^ (K + 1) : ℕ), (r : ℝ)⁻¹ ≤ 1 := by
      have hle : ∑ r ∈ Finset.Ico (2 ^ K : ℕ) (2 ^ (K + 1) : ℕ), (r : ℝ)⁻¹ ≤
          ∑ _ ∈ Finset.Ico (2 ^ K : ℕ) (2 ^ (K + 1) : ℕ), ((2 ^ K : ℕ) : ℝ)⁻¹ :=
        Finset.sum_le_sum fun r hr ↦ by
          have hr' := Finset.mem_Ico.mp hr
          exact inv_anti₀ h2K_pos (by exact_mod_cast hr'.1)
      refine hle.trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      push_cast; exact mul_inv_cancel₀ (by positivity)
    push_cast
    exact ⟨by linarith, by linarith⟩

/-- Telescoping sum `∑ n ∈ Ico a b, (f (n + 1) - f n) = f b - f a` for `a ≤ b`. -/
theorem sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f (n + 1) - f n) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring

/-- Elementary logarithmic bound `log x / x ≤ 4 / B` when `B^4 ≤ x^3`. -/
theorem log_div_le_of_rpow_ge_erratum3 {x B : ℝ} (hx : 0 < x) (hB : 0 < B)
    (hge : B ^ (4 : ℝ) ≤ x ^ (3 : ℝ)) : Real.log x / x ≤ 4 / B := by
  have hlog : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 4 : ℝ))
    rw [Real.log_rpow hx] at h1; linarith
  have hB_le : B ≤ x ^ (3 / 4 : ℝ) := by
    have h2 := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul hB.le, ← Real.rpow_mul hx.le] at h2; norm_num at h2; exact h2
  have hrew : x ^ (1 / 4 : ℝ) / x = (x ^ (3 / 4 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hx.le, div_eq_mul_inv, show x⁻¹ = x ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
      ← Real.rpow_add hx]; congr 1; norm_num
  have hdiv : Real.log x / x ≤ 4 * (x ^ (3 / 4 : ℝ))⁻¹ :=
    (div_le_div_of_nonneg_right hlog hx.le).trans_eq (by rw [mul_div_assoc, hrew])
  linarith [inv_anti₀ hB hB_le, show 4 * B⁻¹ = 4 / B by rw [div_eq_mul_inv]]

/-- Right-branch Bakhvalov logarithm argument `1 - 4 (1 - μ₁⁻¹) (1 - m / N)`. -/
@[expose] def rightDenom (μ₁ : ℝ) (N m : ℕ) : ℝ :=
  1 - 4 * (1 - μ₁⁻¹) * (1 - (m : ℝ) / (N : ℝ))

/-- Evaluation of `rightDenom`. -/
theorem rightDenom_def (μ₁ : ℝ) (N m : ℕ) :
    rightDenom μ₁ N m = 1 - 4 * (1 - μ₁⁻¹) * (1 - (m : ℝ) / (N : ℝ)) := rfl

/-- Shifted identity `rightDenom μ₁ N (3N/4 + s) = μ₁⁻¹ + 4 (1 - μ₁⁻¹) (s / N)`. -/
theorem rightDenom_shift {μ₁ : ℝ} {N s : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N) :
    rightDenom μ₁ N (3 * N / 4 + s) = μ₁⁻¹ + 4 * (1 - μ₁⁻¹) * ((s : ℝ) / (N : ℝ)) := by
  rcases hN4 with ⟨q, rfl⟩
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  rw [rightDenom_def, show 3 * (4 * q) / 4 = 3 * q by omega]
  push_cast; field_simp [hq.ne']; ring

/-- Two-sided estimate `(7/2)(s/N) ≤ rightDenom μ₁ N (3N/4 + s) ≤ 5(s/N)` for `s ≥ 2`. -/
theorem rightDenom_bounds {μ₁ : ℝ} (hμ₁ : 0 < μ₁) {N s : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N)
    (hμ₁_N : μ₁⁻¹ ≤ (N : ℝ)⁻¹) (hμ₁_8 : μ₁⁻¹ ≤ 1 / 8) (hs2 : 2 ≤ s) :
    (7 / 2 : ℝ) * ((s : ℝ) / (N : ℝ)) ≤ rightDenom μ₁ N (3 * N / 4 + s) ∧
      rightDenom μ₁ N (3 * N / 4 + s) ≤ 5 * ((s : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [rightDenom_shift hN4 hN]
  have hs_ge1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have hinv_le : μ₁⁻¹ ≤ (s : ℝ) / (N : ℝ) :=
    hμ₁_N.trans ((div_le_div_of_nonneg_right hs_ge1 hNpos.le).trans_eq' (one_div (N : ℝ)))
  have hμ₁_nn : 0 ≤ μ₁⁻¹ := inv_nonneg.mpr hμ₁.le
  have h1m_lo : 7 / 8 ≤ 1 - μ₁⁻¹ := by linarith
  have h1m_hi : 1 - μ₁⁻¹ ≤ 1 := by linarith
  have hsN : 0 ≤ (s : ℝ) / (N : ℝ) := by positivity
  constructor <;> nlinarith

end CounterexampleToolkit

end Papers.arxiv_2011_12718
end
