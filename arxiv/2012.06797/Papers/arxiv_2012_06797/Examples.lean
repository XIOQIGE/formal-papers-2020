module

public import Papers.arxiv_2012_06797.ContinuousShadowing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Examples and Specializations of Continuous-Time Nonautonomous Shadowing

Formalization of Section 4 (lines 612–730) of Backes–Dragičević,
*A general approach to nonautonomous shadowing for nonlinear dynamics* (`arXiv:2012.06797v1`),
specializing the continuous-time quasi-shadowing and shadowing theorems to:

1. **Exponential dichotomies** (Subsection 4.1): `P₃ = 0`, `μ(t) = e^t`, `ν(t) = 1`, `d = 0`.
2. **Partial exponential dichotomies** (Subsection 4.2) and Example 4.1 on `ℝ³`
   (`EuclideanSpace ℝ (Fin 3)`).
3. **Tempered exponential dichotomies** (Subsection 4.3, equation (4.1)) and Example 4.2 on `ℝ`.
4. **Nonuniform polynomial dichotomies** (Subsection 4.4, equation (4.2)) and Example 4.3 on `ℝ²`
   (`EuclideanSpace ℝ (Fin 2)`).
5. **General `(μ, ν)`-dichotomies** (Subsection 4.5): `P₃ = 0`.

## Main declarations

- **General `(μ, ν)`-dichotomy shadowing (Subsection 4.5)**:
  `Papers.arxiv_2012_06797.muNuDichotomy_shadowing`.
- **Exponential and partial exponential dichotomies (Subsections 4.1–4.2)**:
  `Papers.arxiv_2012_06797.expDichotomy_shadowing`,
  `Papers.arxiv_2012_06797.partialExpDichotomy_quasiShadowing`,
  `Papers.arxiv_2012_06797.example1P₁`, `Papers.arxiv_2012_06797.example1P₁_def`,
  `Papers.arxiv_2012_06797.example1P₂`, `Papers.arxiv_2012_06797.example1P₂_def`,
  `Papers.arxiv_2012_06797.example1P₃`, `Papers.arxiv_2012_06797.example1P₃_def`,
  `Papers.arxiv_2012_06797.example1Op`, `Papers.arxiv_2012_06797.example1Evol`,
  `Papers.arxiv_2012_06797.isHalfLineODEEvol_example1`,
  `Papers.arxiv_2012_06797.hasHalfLineTrichotomyWith_example1`,
  `Papers.arxiv_2012_06797.example1Nonlin`, `Papers.arxiv_2012_06797.example1Nonlin_lipschitz`,
  `Papers.arxiv_2012_06797.example1_quasiShadowing`.
- **Tempered exponential dichotomies (Subsection 4.3)**:
  `Papers.arxiv_2012_06797.IsTemperedRate`, `Papers.arxiv_2012_06797.isTemperedRate_def`,
  `Papers.arxiv_2012_06797.isTemperedRate_iff`,
  `Papers.arxiv_2012_06797.temperedExpDichotomy_shadowing`,
  `Papers.arxiv_2012_06797.example2Op`, `Papers.arxiv_2012_06797.example2Evol`,
  `Papers.arxiv_2012_06797.example2Nu`, `Papers.arxiv_2012_06797.isHalfLineODEEvol_example2`,
  `Papers.arxiv_2012_06797.sqrt_one_add_sub_le_half`,
  `Papers.arxiv_2012_06797.hasHalfLineTrichotomyWith_example2`,
  `Papers.arxiv_2012_06797.isTemperedRate_example2Nu`,
  `Papers.arxiv_2012_06797.example2Nonlin`, `Papers.arxiv_2012_06797.example2_shadowing`,
  `Papers.arxiv_2012_06797.example2_uncorrected_not_isHalfLineODEEvol`.
- **Nonuniform polynomial dichotomies (Subsection 4.4)**:
  `Papers.arxiv_2012_06797.polyDichotomy_shadowing`,
  `Papers.arxiv_2012_06797.example3P₁`, `Papers.arxiv_2012_06797.example3P₁_def`,
  `Papers.arxiv_2012_06797.example3P₂`, `Papers.arxiv_2012_06797.example3P₂_def`,
  `Papers.arxiv_2012_06797.example3CoeffA`, `Papers.arxiv_2012_06797.example3CoeffB`,
  `Papers.arxiv_2012_06797.example3Op`, `Papers.arxiv_2012_06797.example3PhiA`,
  `Papers.arxiv_2012_06797.example3PhiB`, `Papers.arxiv_2012_06797.example3Evol`,
  `Papers.arxiv_2012_06797.isHalfLineODEEvol_example3`,
  `Papers.arxiv_2012_06797.hasHalfLineTrichotomyWith_example3`,
  `Papers.arxiv_2012_06797.example3Nonlin`, `Papers.arxiv_2012_06797.example3_shadowing`,
  `Papers.arxiv_2012_06797.example3_not_hasHalfLineTrichotomyWith_of_b_eq_zero`.

## Source correspondence

- `main.tex`, Section 4 (lines 612–730):
  - Subsection 4.1 (lines 614–623): `Papers.arxiv_2012_06797.expDichotomy_shadowing`.
  - Subsection 4.2, Example 4.1 (lines 625–647):
    `Papers.arxiv_2012_06797.partialExpDichotomy_quasiShadowing`,
    `Papers.arxiv_2012_06797.example1Op`, `Papers.arxiv_2012_06797.example1Evol`,
    `Papers.arxiv_2012_06797.example1P₁`, `Papers.arxiv_2012_06797.example1P₂`,
    `Papers.arxiv_2012_06797.example1P₃`, `Papers.arxiv_2012_06797.isHalfLineODEEvol_example1`,
    `Papers.arxiv_2012_06797.hasHalfLineTrichotomyWith_example1`,
    `Papers.arxiv_2012_06797.example1Nonlin`, `Papers.arxiv_2012_06797.example1Nonlin_lipschitz`,
    `Papers.arxiv_2012_06797.example1_quasiShadowing`.
  - Subsection 4.3, equation (4.1), Example 4.2 (lines 649–683):
    `Papers.arxiv_2012_06797.IsTemperedRate`,
    `Papers.arxiv_2012_06797.temperedExpDichotomy_shadowing`,
    `Papers.arxiv_2012_06797.example2Op`, `Papers.arxiv_2012_06797.example2Evol`,
    `Papers.arxiv_2012_06797.example2Nu`, `Papers.arxiv_2012_06797.isHalfLineODEEvol_example2`,
    `Papers.arxiv_2012_06797.sqrt_one_add_sub_le_half`,
    `Papers.arxiv_2012_06797.hasHalfLineTrichotomyWith_example2`,
    `Papers.arxiv_2012_06797.isTemperedRate_example2Nu`,
    `Papers.arxiv_2012_06797.example2Nonlin`, `Papers.arxiv_2012_06797.example2_shadowing`.
  - Subsection 4.4, equation (4.2), Example 4.3 (lines 684–723):
    `Papers.arxiv_2012_06797.polyDichotomy_shadowing`,
    `Papers.arxiv_2012_06797.example3P₁`, `Papers.arxiv_2012_06797.example3P₂`,
    `Papers.arxiv_2012_06797.example3CoeffA`, `Papers.arxiv_2012_06797.example3CoeffB`,
    `Papers.arxiv_2012_06797.example3Op`, `Papers.arxiv_2012_06797.example3PhiA`,
    `Papers.arxiv_2012_06797.example3PhiB`, `Papers.arxiv_2012_06797.example3Evol`,
    `Papers.arxiv_2012_06797.isHalfLineODEEvol_example3`,
    `Papers.arxiv_2012_06797.hasHalfLineTrichotomyWith_example3`,
    `Papers.arxiv_2012_06797.example3Nonlin`, `Papers.arxiv_2012_06797.example3_shadowing`.
  - Subsection 4.5 (lines 727–730):
    `Papers.arxiv_2012_06797.muNuDichotomy_shadowing`.

## Formalization notes

1. **Example 4.2 (`main.tex`, line 658)**: The linear coefficient is written as
   `A(t) = -1 + cos t / √(1 + t) - √(1 + t) sin t`, omitting the factor `1 / 2` from
   differentiating `√(1 + t)`. Differentiating the stated propagator
   `T(t, s) = exp(-(t - s) + √(1 + t) cos t - √(1 + s) cos s)` (line 662) gives
   `A(t) = -1 + cos t / (2 √(1 + t)) - √(1 + t) sin t`; at `t = 0`, the unscaled formula gives
   `0` rather than `-1 / 2` (verified by `example2_uncorrected_not_isHalfLineODEEvol`).
   `example2Op` formalizes the corrected operator with the `1 / 2` factor.
2. **Example 4.3 (`main.tex`, lines 699 and 714)**: Line 699 allows `a < 0 ≤ b`, whereas line 714
   claims `λ = min {-a, b} > 0`. When `b = 0`, `min (-a) b = 0`, so `λ > 0` fails (verified by
   `example3_not_hasHalfLineTrichotomyWith_of_b_eq_zero`). `hasHalfLineTrichotomyWith_example3`
   and `example3_shadowing` require `0 < b` alongside `a < 0` and `0 < d`.
3. **Nonlinear terms in Examples 4.1 and 4.3 (`main.tex`, lines 644 and 720)**: Both examples write
   scalar multiples of `sin |x|` on `ℝ³` and `ℝ²` with the unit direction vector suppressed.
   `example1Nonlin` and `example3Nonlin` explicitly parameterize by any unit vector `v₀` with
   `‖v₀‖ = 1`.
-/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2012_06797

/-! ### 0. Shared coordinate-projection, calculus, and Lipschitz helpers -/

section Helpers

private lemma smulRight_proj_single_apply {n : ℕ} (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single i (1 : ℝ))) x =
      EuclideanSpace.single i (x i) := by
  ext j
  simp [PiLp.smul_apply, EuclideanSpace.proj, PiLp.single_apply]

private lemma smulRight_proj_single_comp_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single i (1 : ℝ))).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (EuclideanSpace.single j (1 : ℝ))) = 0 := by
  ext x k
  simp [hij.symm]

private lemma opNorm_eucProj_le {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [smulRight_proj_single_apply, one_mul, PiLp.norm_single]
  exact PiLp.norm_apply_le x i

private lemma opNorm_smul_le_of_opNorm_le_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {P : X →L[ℝ] X} (hP : ‖P‖ ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖a • P‖ ≤ b := by
  rw [norm_smul, Real.norm_of_nonneg ha]
  exact (mul_le_of_le_one_right ha hP).trans hab

private lemma exp_derivWithin_div_self {t : ℝ} (ht : 0 ≤ t) :
    derivWithin Real.exp (Ici 0) t / Real.exp t = 1 := by
  rw [(Real.hasDerivAt_exp t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht),
    div_self (Real.exp_pos t).ne']

private lemma one_add_derivWithin_div {d t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun τ : ℝ ↦ 1 + τ) (Ici 0) t / ((1 + t) * (1 + t) ^ d) =
      1 / (1 + t) ^ (d + 1) := by
  have hd : HasDerivAt (fun τ : ℝ ↦ 1 + τ) 1 t := by
    convert (hasDerivAt_id' t).const_add (1 : ℝ)
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht),
    Real.rpow_add (by linarith : 0 < 1 + t), Real.rpow_one, mul_comm ((1 + t) ^ d) (1 + t)]

private lemma hasDerivAt_exp_sub {Φ α : ℝ → ℝ} {t s : ℝ} (hΦ : HasDerivAt Φ (α t) t) :
    HasDerivAt (fun τ ↦ Real.exp (Φ τ - Φ s)) (α t * Real.exp (Φ t - Φ s)) t := by
  simpa only [mul_comm] using (hΦ.sub_const (Φ s)).exp

private lemma norm_smul_sin_norm_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ} (hα : 0 ≤ α) {v₀ : X} (hv₀ : ‖v₀‖ = 1) (x₁ x₂ : X) :
    ‖(α * Real.sin ‖x₁‖) • v₀ - (α * Real.sin ‖x₂‖) • v₀‖ ≤ α * ‖x₁ - x₂‖ := by
  rw [← sub_smul, ← mul_sub, norm_smul, norm_mul, Real.norm_of_nonneg hα, hv₀, mul_one,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    ((Real.abs_sin_sub_sin_le ‖x₁‖ ‖x₂‖).trans (abs_norm_sub_norm_le x₁ x₂)) hα

end Helpers

/-! ### 1. General `(μ, ν)`-dichotomies (Subsection 4.5) -/

section MuNuDichotomy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- General `(μ, ν)`-dichotomy shadowing theorem on `[0, ∞)` (`P₃ = 0`), specializing
`continuous_shadowing` to the classical dichotomy setting (`main.tex`, Subsection 4.5). -/
theorem muNuDichotomy_shadowing {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    {P₁ P₂ : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {μ ν : ℝ → ℝ} {D lam d c : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (hf : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    (hμ : IsHalfLineMuRate μ) (htrich : HasHalfLineTrichotomyWith T P₁ P₂ 0 μ ν D lam d)
    (hc : 0 ≤ c)
    (hf_lip : ∀ t ≥ 0, ∀ x₁ x₂ : X,
      ‖f t x₁ - f t x₂‖ ≤ c * derivWithin μ (Ici 0) t / (μ t * ν t ^ d) * ‖x₁ - x₂‖)
    (hq : c * (2 * D + 1) + 2 * c * D * lam⁻¹ < 1) :
    ∃ C > 0, ∀ δ > 0, ∀ y : ℝ → X, DifferentiableOn ℝ y (Ici 0) →
      (∀ t ≥ 0, ‖derivWithin y (Ici 0) t - A t (y t) - f t (y t)‖ ≤
        δ * derivWithin μ (Ici 0) t / (μ t * ν t ^ d)) →
      ∃ x : ℝ → X, DifferentiableOn ℝ x (Ici 0) ∧
        (∀ t ≥ 0, derivWithin x (Ici 0) t = A t (x t) + f t (x t)) ∧
        (∀ t ≥ 0, ‖x t - y t‖ ≤ C * δ) :=
  continuous_shadowing hA hT hf hμ htrich (fun _ _ ↦ rfl) hc hf_lip hq

end MuNuDichotomy

/-! ### 2. Exponential dichotomies and partial exponential dichotomies (Subsections 4.1–4.2) -/

section ExpAndPartialExp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Exponential dichotomy shadowing theorem on `[0, ∞)` (`P₃ = 0`, `μ(t) = e^t`, `ν(t) = 1`,
`d = 0`), simplifying the Lipschitz and pseudo-trajectory conditions (`main.tex`,
Subsection 4.1). -/
theorem expDichotomy_shadowing {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    {P₁ P₂ : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {D lam c : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (hf : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ 0 Real.exp (fun _ ↦ 1) D lam 0)
    (hc : 0 ≤ c) (hf_lip : ∀ t ≥ 0, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ c * ‖x₁ - x₂‖)
    (hq : c * (2 * D + 1) + 2 * c * D * lam⁻¹ < 1) :
    ∃ C > 0, ∀ δ > 0, ∀ y : ℝ → X, DifferentiableOn ℝ y (Ici 0) →
      (∀ t ≥ 0, ‖derivWithin y (Ici 0) t - A t (y t) - f t (y t)‖ ≤ δ) →
      ∃ x : ℝ → X, DifferentiableOn ℝ x (Ici 0) ∧
        (∀ t ≥ 0, derivWithin x (Ici 0) t = A t (x t) + f t (x t)) ∧
        (∀ t ≥ 0, ‖x t - y t‖ ≤ C * δ) := by
  have hlip' : ∀ t ≥ 0, ∀ x₁ x₂ : X,
      ‖f t x₁ - f t x₂‖ ≤
        c * derivWithin Real.exp (Ici 0) t / (Real.exp t * (1 : ℝ) ^ (0 : ℝ)) * ‖x₁ - x₂‖ :=
    fun t ht x₁ x₂ ↦ by
      rw [Real.rpow_zero, mul_one, mul_div_assoc, exp_derivWithin_div_self ht, mul_one]
      exact hf_lip t ht x₁ x₂
  obtain ⟨C, hC_pos, hshad⟩ :=
    muNuDichotomy_shadowing hA hT hf isHalfLineMuRate_exp htrich hc hlip' hq
  refine ⟨C, hC_pos, fun δ hδ y hy hy_pseudo ↦ hshad δ hδ y hy fun t ht ↦ ?_⟩
  rw [Real.rpow_zero, mul_one, mul_div_assoc, exp_derivWithin_div_self ht, mul_one]
  exact hy_pseudo t ht

/-- Partial exponential dichotomy quasi-shadowing theorem on `[0, ∞)` (`μ(t) = e^t`,
`ν(t) = 1`, `d = 0`), specializing `continuous_quasiShadowing` (`main.tex`, Subsection 4.2). -/
theorem partialExpDichotomy_quasiShadowing {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    {P₁ P₂ P₃ : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {D lam c : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (hf : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ Real.exp (fun _ ↦ 1) D lam 0)
    (hc : 0 ≤ c) (hf_lip : ∀ t ≥ 0, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ c * ‖x₁ - x₂‖)
    (hq : c * (2 * D + 1) + 2 * c * D * lam⁻¹ < 1) :
    ∃ C > 0, ∀ δ > 0, ∀ y : ℝ → X, DifferentiableOn ℝ y (Ici 0) →
      (∀ t ≥ 0, ‖derivWithin y (Ici 0) t - A t (y t) - f t (y t)‖ ≤ δ) →
      ∃ x : ℝ → X, DifferentiableOn ℝ x (Ici 0) ∧
        (∀ t ≥ 0, P₃ t (x t - y t) = 0) ∧
        (∀ t ≥ 0, ‖x t - y t‖ ≤ C * δ) ∧
        (∀ t ≥ 0, derivWithin x (Ici 0) t - A t (x t) - f t (x t) ∈
          LinearMap.range (P₃ t : X →ₗ[ℝ] X)) ∧
        (∀ t ≥ 0, ‖derivWithin x (Ici 0) t - A t (x t) - f t (x t)‖ ≤ C * δ * (2 * D + 1)) := by
  have hlip' : ∀ t ≥ 0, ∀ x₁ x₂ : X,
      ‖f t x₁ - f t x₂‖ ≤
        c * derivWithin Real.exp (Ici 0) t / (Real.exp t * (1 : ℝ) ^ (0 : ℝ)) * ‖x₁ - x₂‖ :=
    fun t ht x₁ x₂ ↦ by
      rw [Real.rpow_zero, mul_one, mul_div_assoc, exp_derivWithin_div_self ht, mul_one]
      exact hf_lip t ht x₁ x₂
  obtain ⟨C, hC_pos, hqs⟩ :=
    continuous_quasiShadowing hA hT hf isHalfLineMuRate_exp htrich hc hlip' hq
  refine ⟨C, hC_pos, fun δ hδ y hy hy_pseudo ↦ ?_⟩
  obtain ⟨x, hx_diff, hx_P₃, hx_bd, hx_range, hx_est⟩ := hqs δ hδ y hy fun t ht ↦ by
    rw [Real.rpow_zero, mul_one, mul_div_assoc, exp_derivWithin_div_self ht, mul_one]
    exact hy_pseudo t ht
  refine ⟨x, hx_diff, hx_P₃, hx_bd, hx_range, fun t ht ↦ ?_⟩
  have hest := hx_est t ht
  rw [Real.rpow_zero, mul_one, exp_derivWithin_div_self ht, max_self, mul_one] at hest
  exact hest

end ExpAndPartialExp

section Example1

/-- First coordinate projection `(x₁, x₂, x₃) ↦ (x₁, 0, 0)` on `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def example1P₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single 0 (1 : ℝ))

/-- Second coordinate projection `(x₁, x₂, x₃) ↦ (0, x₂, 0)` on `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def example1P₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single 1 (1 : ℝ))

/-- Third (central) coordinate projection `(x₁, x₂, x₃) ↦ (0, 0, x₃)` on
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def example1P₃ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.single 2 (1 : ℝ))

lemma example1P₁_def :
    example1P₁ = (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single 0 (1 : ℝ)) :=
  rfl

lemma example1P₂_def :
    example1P₂ = (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single 1 (1 : ℝ)) :=
  rfl

lemma example1P₃_def :
    example1P₃ = (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.single 2 (1 : ℝ)) :=
  rfl

@[simp, grind =]
lemma example1P₁_apply (x : EuclideanSpace ℝ (Fin 3)) :
    example1P₁ x = EuclideanSpace.single 0 (x 0) := smulRight_proj_single_apply 0 x

@[simp, grind =]
lemma example1P₂_apply (x : EuclideanSpace ℝ (Fin 3)) :
    example1P₂ x = EuclideanSpace.single 1 (x 1) := smulRight_proj_single_apply 1 x

@[simp, grind =]
lemma example1P₃_apply (x : EuclideanSpace ℝ (Fin 3)) :
    example1P₃ x = EuclideanSpace.single 2 (x 2) := smulRight_proj_single_apply 2 x

/-- Linear generator `A(t) = diag(-(1 + 2t), 1 + 2t, 0)` of Example 4.1 (`main.tex`, line 632). -/
@[expose] noncomputable def example1Op (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (-(1 + 2 * t)) • example1P₁ + (1 + 2 * t) • example1P₂

lemma example1Op_def (t : ℝ) :
    example1Op t = (-(1 + 2 * t)) • example1P₁ + (1 + 2 * t) • example1P₂ := rfl

@[simp, grind =]
lemma example1Op_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    example1Op t x = (-(1 + 2 * t)) • example1P₁ x + (1 + 2 * t) • example1P₂ x := rfl

/-- Explicit evolution family `T(t, s) = diag(exp(-(t-s)-(t²-s²)), exp((t-s)+(t²-s²)), 1)` for
Example 4.1 on `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def example1Evol (t s : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Real.exp (-(t - s) - (t ^ 2 - s ^ 2)) • example1P₁ +
    Real.exp ((t - s) + (t ^ 2 - s ^ 2)) • example1P₂ + example1P₃

lemma example1Evol_def (t s : ℝ) :
    example1Evol t s =
      Real.exp (-(t - s) - (t ^ 2 - s ^ 2)) • example1P₁ +
        Real.exp ((t - s) + (t ^ 2 - s ^ 2)) • example1P₂ + example1P₃ := rfl

@[simp, grind =]
lemma example1Evol_apply (t s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    example1Evol t s x =
      Real.exp (-(t - s) - (t ^ 2 - s ^ 2)) • example1P₁ x +
        Real.exp ((t - s) + (t ^ 2 - s ^ 2)) • example1P₂ x + example1P₃ x := rfl

private lemma example1_sum_proj :
    example1P₁ + example1P₂ + example1P₃ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext x i
  fin_cases i <;> simp

/-- `example1Evol` is a half-line ODE propagator for `example1Op` on `[0, ∞)`. -/
theorem isHalfLineODEEvol_example1 : IsHalfLineODEEvol example1Op example1Evol := by
  rw [isHalfLineODEEvol_iff]
  refine ⟨fun t _ ↦ ?_, fun t _ s _ ↦ ?_⟩
  · simp [example1Evol_def, example1_sum_proj]
  · have h1 : HasDerivAt (fun τ ↦ Real.exp (-(τ - s) - (τ ^ 2 - s ^ 2)))
        (-(1 + 2 * t) * Real.exp (-(t - s) - (t ^ 2 - s ^ 2))) t := by
      have hp : HasDerivAt (fun τ ↦ -(τ - s) - (τ ^ 2 - s ^ 2)) (-(1 + 2 * t)) t := by
        have ha := ((hasDerivAt_id t).sub_const s).fun_neg
        have hb : HasDerivAt (fun τ ↦ τ ^ 2 - s ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_pow 2 t).sub_const (s ^ 2)
        refine (ha.fun_sub hb).congr_deriv ?_
        ring
      simpa [mul_comm] using hp.exp
    have h2 : HasDerivAt (fun τ ↦ Real.exp ((τ - s) + (τ ^ 2 - s ^ 2)))
        ((1 + 2 * t) * Real.exp ((t - s) + (t ^ 2 - s ^ 2))) t := by
      have hp : HasDerivAt (fun τ ↦ (τ - s) + (τ ^ 2 - s ^ 2)) (1 + 2 * t) t := by
        have ha := (hasDerivAt_id t).sub_const s
        have hb : HasDerivAt (fun τ ↦ τ ^ 2 - s ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_pow 2 t).sub_const (s ^ 2)
        refine (ha.fun_add hb).congr_deriv ?_
        ring
      simpa [mul_comm] using hp.exp
    refine (((h1.smul_const example1P₁).add (h2.smul_const example1P₂)).add
      (hasDerivAt_const t example1P₃)).hasDerivWithinAt.congr_deriv ?_
    ext x i
    fin_cases i <;> simp [mul_assoc]

/-- Example 4.1 admits a partial exponential dichotomy (three-way trichotomy) with `D = 1`,
`lam = 1`, `d = 0`, `μ = Real.exp`, and `ν = 1` (`main.tex`, line 638). -/
theorem hasHalfLineTrichotomyWith_example1 :
    HasHalfLineTrichotomyWith example1Evol (fun _ ↦ example1P₁) (fun _ ↦ example1P₂)
      (fun _ ↦ example1P₃) Real.exp (fun _ ↦ 1) 1 1 0 := by
  rw [hasHalfLineTrichotomyWith_iff]
  refine ⟨zero_lt_one, zero_lt_one, le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ example1_sum_proj,
    fun _ _ ↦ ⟨smulRight_proj_single_comp_of_ne (by decide),
      smulRight_proj_single_comp_of_ne (by decide),
      smulRight_proj_single_comp_of_ne (by decide),
      smulRight_proj_single_comp_of_ne (by decide),
      smulRight_proj_single_comp_of_ne (by decide),
      smulRight_proj_single_comp_of_ne (by decide)⟩,
    fun t _ s _ ↦ ⟨?_, ?_, ?_⟩, fun t _ s hs hst ↦ ?_, fun t ht s _ hts ↦ ?_⟩
  · ext x i; fin_cases i <;> simp
  · ext x i; fin_cases i <;> simp
  · ext x i; fin_cases i <;> simp
  · have hcomp : (example1Evol t s).comp example1P₁ =
        Real.exp (-(t - s) - (t ^ 2 - s ^ 2)) • example1P₁ := by
      ext x i; fin_cases i <;> simp
    rw [hcomp, Real.rpow_zero, mul_one, one_mul, ← Real.exp_sub, ← Real.exp_mul, mul_neg_one]
    have hexp : -(t - s) - (t ^ 2 - s ^ 2) ≤ -(t - s) := by nlinarith
    exact opNorm_smul_le_of_opNorm_le_one (by rw [example1P₁_def]; exact opNorm_eucProj_le 0)
      (Real.exp_nonneg _) (Real.exp_le_exp.mpr hexp)
  · have hcomp : (example1Evol t s).comp example1P₂ =
        Real.exp ((t - s) + (t ^ 2 - s ^ 2)) • example1P₂ := by
      ext x i; fin_cases i <;> simp
    rw [hcomp, Real.rpow_zero, mul_one, one_mul, ← Real.exp_sub, ← Real.exp_mul, mul_neg_one,
      show -(s - t) = t - s by ring]
    have hexp : (t - s) + (t ^ 2 - s ^ 2) ≤ t - s := by nlinarith
    exact opNorm_smul_le_of_opNorm_le_one (by rw [example1P₂_def]; exact opNorm_eucProj_le 1)
      (Real.exp_nonneg _) (Real.exp_le_exp.mpr hexp)

/-- Nonlinear perturbation `f(t, x) = (c * sin ‖x‖) • v₀` for Example 4.1 (`main.tex`, line 644),
explicitly parameterized by a direction vector `v₀ ∈ EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def example1Nonlin (c : ℝ) (v₀ : EuclideanSpace ℝ (Fin 3)) (_t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (c * Real.sin ‖x‖) • v₀

lemma example1Nonlin_def (c : ℝ) (v₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    example1Nonlin c v₀ t x = (c * Real.sin ‖x‖) • v₀ := rfl

/-- Lipschitz bound with constant `c` for `example1Nonlin c v₀` when `0 ≤ c` and `‖v₀‖ = 1`. -/
theorem example1Nonlin_lipschitz {c : ℝ} {v₀ : EuclideanSpace ℝ (Fin 3)}
    (hc : 0 ≤ c) (hv₀ : ‖v₀‖ = 1) (t : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin 3)) :
    ‖example1Nonlin c v₀ t x₁ - example1Nonlin c v₀ t x₂‖ ≤ c * ‖x₁ - x₂‖ :=
  norm_smul_sin_norm_sub_le hc hv₀ x₁ x₂

/-- Quasi-shadowing for Example 4.1 (`main.tex`, lines 629–647) when `0 ≤ c`, `5 * c < 1`, and
`‖v₀‖ = 1`. -/
theorem example1_quasiShadowing {c : ℝ} {v₀ : EuclideanSpace ℝ (Fin 3)}
    (hc : 0 ≤ c) (hc5 : 5 * c < 1) (hv₀ : ‖v₀‖ = 1) :
    ∃ C > 0, ∀ δ > 0, ∀ y : ℝ → EuclideanSpace ℝ (Fin 3), DifferentiableOn ℝ y (Ici 0) →
      (∀ t ≥ 0, ‖derivWithin y (Ici 0) t - example1Op t (y t) -
          example1Nonlin c v₀ t (y t)‖ ≤ δ) →
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 3), DifferentiableOn ℝ x (Ici 0) ∧
        (∀ t ≥ 0, example1P₃ (x t - y t) = 0) ∧
        (∀ t ≥ 0, ‖x t - y t‖ ≤ C * δ) ∧
        (∀ t ≥ 0, derivWithin x (Ici 0) t - example1Op t (x t) -
            example1Nonlin c v₀ t (x t) ∈
          LinearMap.range (example1P₃ :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) ∧
        (∀ t ≥ 0, ‖derivWithin x (Ici 0) t - example1Op t (x t) -
            example1Nonlin c v₀ t (x t)‖ ≤ C * δ * 3) := by
  have hA : ContinuousOn example1Op (Ici 0) :=
    (((continuous_const.add (continuous_const.mul continuous_id)).neg.smul continuous_const).add
      ((continuous_const.add (continuous_const.mul continuous_id)).smul
        continuous_const)).continuousOn
  have hf : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ example1Nonlin c v₀ p.1 p.2) (Ici 0 ×ˢ univ) :=
    ((continuous_const.mul (Real.continuous_sin.comp
      (continuous_norm.comp continuous_snd))).smul continuous_const).continuousOn
  have hq : c * (2 * 1 + 1) + 2 * c * 1 * (1 : ℝ)⁻¹ < 1 := by norm_num; linarith
  obtain ⟨C, hC_pos, hqs⟩ := partialExpDichotomy_quasiShadowing hA isHalfLineODEEvol_example1 hf
    hasHalfLineTrichotomyWith_example1 hc (fun t _ x₁ x₂ ↦ example1Nonlin_lipschitz hc hv₀ t x₁ x₂)
    hq
  refine ⟨C, hC_pos, fun δ hδ y hy hy_pseudo ↦ ?_⟩
  obtain ⟨x, hx_diff, hx_P₃, hx_bd, hx_range, hx_est⟩ := hqs δ hδ y hy hy_pseudo
  exact ⟨x, hx_diff, hx_P₃, hx_bd, hx_range, fun t ht ↦ by
    simpa only [show (2 : ℝ) * 1 + 1 = 3 by norm_num] using hx_est t ht⟩

end Example1

/-! ### 3. Tempered exponential dichotomies and Example 4.2 (Subsection 4.3) -/

section TemperedExp

/-- A rate `ν : ℝ → ℝ` is tempered on `[0, ∞)` if `1 ≤ ν(t)` for `t ≥ 0` and
`lim_{t → ∞} log(ν(t)) / t = 0` (`main.tex`, equation (4.1)). -/
@[expose] def IsTemperedRate (ν : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 1 ≤ ν t) ∧ Tendsto (fun t : ℝ ↦ Real.log (ν t) / t) atTop (𝓝 0)

lemma isTemperedRate_def (ν : ℝ → ℝ) :
    IsTemperedRate ν =
      ((∀ t ≥ 0, 1 ≤ ν t) ∧ Tendsto (fun t : ℝ ↦ Real.log (ν t) / t) atTop (𝓝 0)) := rfl

lemma isTemperedRate_iff {ν : ℝ → ℝ} :
    IsTemperedRate ν ↔
      ((∀ t ≥ 0, 1 ≤ ν t) ∧ Tendsto (fun t : ℝ ↦ Real.log (ν t) / t) atTop (𝓝 0)) := Iff.rfl

lemma IsTemperedRate.one_le {ν : ℝ → ℝ} (hν : IsTemperedRate ν) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ ν t := hν.1 t ht

lemma IsTemperedRate.tendsto_log_div {ν : ℝ → ℝ} (hν : IsTemperedRate ν) :
    Tendsto (fun t : ℝ ↦ Real.log (ν t) / t) atTop (𝓝 0) := hν.2

/-- Tempered exponential dichotomy shadowing theorem on `[0, ∞)` (`P₃ = 0`, `μ(t) = e^t`,
`IsTemperedRate ν`), specializing `continuous_shadowing` (`main.tex`, Subsection 4.3). -/
theorem temperedExpDichotomy_shadowing {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    {P₁ P₂ : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {ν : ℝ → ℝ} {D lam d c : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (hf : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    (hν : IsTemperedRate ν) (hD : 0 < D) (hlam : 0 < lam) (hd : 0 ≤ d)
    (hsum : ∀ t ≥ 0, P₁ t + P₂ t = ContinuousLinearMap.id ℝ X)
    (hortho : ∀ t ≥ 0, (P₁ t).comp (P₂ t) = 0 ∧ (P₂ t).comp (P₁ t) = 0)
    (hcomm : ∀ t ≥ 0, ∀ s ≥ 0,
      (T t s).comp (P₁ s) = (P₁ t).comp (T t s) ∧ (T t s).comp (P₂ s) = (P₂ t).comp (T t s))
    (hb₁ : ∀ t ≥ 0, ∀ s ≥ 0, s ≤ t →
      ‖(T t s).comp (P₁ s)‖ ≤ D * Real.exp (-lam * (t - s)) * ν s ^ d)
    (hb₂ : ∀ t ≥ 0, ∀ s ≥ 0, t ≤ s →
      ‖(T t s).comp (P₂ s)‖ ≤ D * Real.exp (-lam * (s - t)) * ν s ^ d)
    (hc : 0 ≤ c)
    (hf_lip : ∀ t ≥ 0, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ c / ν t ^ d * ‖x₁ - x₂‖)
    (hq : c * (2 * D + 1) + 2 * c * D * lam⁻¹ < 1) :
    ∃ C > 0, ∀ δ > 0, ∀ y : ℝ → X, DifferentiableOn ℝ y (Ici 0) →
      (∀ t ≥ 0, ‖derivWithin y (Ici 0) t - A t (y t) - f t (y t)‖ ≤ δ / ν t ^ d) →
      ∃ x : ℝ → X, DifferentiableOn ℝ x (Ici 0) ∧
        (∀ t ≥ 0, derivWithin x (Ici 0) t = A t (x t) + f t (x t)) ∧
        (∀ t ≥ 0, ‖x t - y t‖ ≤ C * δ) := by
  have htrich : HasHalfLineTrichotomyWith T P₁ P₂ 0 Real.exp ν D lam d := by
    rw [hasHalfLineTrichotomyWith_iff]
    refine ⟨hD, hlam, hd, fun t ht ↦ hν.one_le ht, fun t ht ↦ by simpa using hsum t ht,
      fun t ht ↦ ⟨(hortho t ht).1, ContinuousLinearMap.comp_zero _, (hortho t ht).2,
        ContinuousLinearMap.comp_zero _, ContinuousLinearMap.zero_comp _,
        ContinuousLinearMap.zero_comp _⟩,
      fun t ht s hs ↦ ⟨(hcomm t ht s hs).1, (hcomm t ht s hs).2, by simp⟩,
      fun t ht s hs hst ↦ ?_, fun t ht s hs hts ↦ ?_⟩
    · rw [← Real.exp_sub, ← Real.exp_mul, mul_neg, mul_comm (t - s) lam, ← neg_mul]
      exact hb₁ t ht s hs hst
    · rw [← Real.exp_sub, ← Real.exp_mul, mul_neg, mul_comm (s - t) lam, ← neg_mul]
      exact hb₂ t ht s hs hts
  have hwt : ∀ t ≥ 0, ∀ α : ℝ,
      α * derivWithin Real.exp (Ici 0) t / (Real.exp t * ν t ^ d) = α / ν t ^ d :=
    fun t ht α ↦ by
      calc α * derivWithin Real.exp (Ici 0) t / (Real.exp t * ν t ^ d)
          = (α * (derivWithin Real.exp (Ici 0) t / Real.exp t)) / ν t ^ d := by ring
        _ = α / ν t ^ d := by rw [exp_derivWithin_div_self ht, mul_one]
  have hlip' : ∀ t ≥ 0, ∀ x₁ x₂ : X,
      ‖f t x₁ - f t x₂‖ ≤
        c * derivWithin Real.exp (Ici 0) t / (Real.exp t * ν t ^ d) * ‖x₁ - x₂‖ :=
    fun t ht x₁ x₂ ↦ by rw [hwt t ht c]; exact hf_lip t ht x₁ x₂
  obtain ⟨C, hC_pos, hshad⟩ :=
    muNuDichotomy_shadowing hA hT hf isHalfLineMuRate_exp htrich hc hlip' hq
  refine ⟨C, hC_pos, fun δ hδ y hy hy_pseudo ↦ hshad δ hδ y hy fun t ht ↦ ?_⟩
  rw [hwt t ht δ]; exact hy_pseudo t ht

end TemperedExp

section Example2

/-- Corrected linear generator `A(t) = -1 + cos t / (2 √(1 + t)) - √(1 + t) sin t` of Example 4.2
(`main.tex`, line 658, supplying the missing `1 / 2` factor). -/
@[expose] noncomputable def example2Op (t : ℝ) : ℝ →L[ℝ] ℝ :=
  (-1 + Real.cos t / (2 * Real.sqrt (1 + t)) - Real.sqrt (1 + t) * Real.sin t) •
    ContinuousLinearMap.id ℝ ℝ

lemma example2Op_def (t : ℝ) :
    example2Op t =
      (-1 + Real.cos t / (2 * Real.sqrt (1 + t)) - Real.sqrt (1 + t) * Real.sin t) •
        ContinuousLinearMap.id ℝ ℝ := rfl

@[simp, grind =]
lemma example2Op_apply (t x : ℝ) :
    example2Op t x =
      (-1 + Real.cos t / (2 * Real.sqrt (1 + t)) - Real.sqrt (1 + t) * Real.sin t) * x := rfl

/-- Explicit propagator `T(t, s) = exp(-(t - s) + √(1 + t) cos t - √(1 + s) cos s)` of
Example 4.2 (`main.tex`, line 662). -/
@[expose] noncomputable def example2Evol (t s : ℝ) : ℝ →L[ℝ] ℝ :=
  Real.exp (-(t - s) + Real.sqrt (1 + t) * Real.cos t - Real.sqrt (1 + s) * Real.cos s) •
    ContinuousLinearMap.id ℝ ℝ

lemma example2Evol_def (t s : ℝ) :
    example2Evol t s =
      Real.exp (-(t - s) + Real.sqrt (1 + t) * Real.cos t - Real.sqrt (1 + s) * Real.cos s) •
        ContinuousLinearMap.id ℝ ℝ := rfl

@[simp, grind =]
lemma example2Evol_apply (t s x : ℝ) :
    example2Evol t s x =
      Real.exp (-(t - s) + Real.sqrt (1 + t) * Real.cos t - Real.sqrt (1 + s) * Real.cos s) *
        x := rfl

/-- Tempered weight `ν(t) = exp(√(1 + t))` of Example 4.2 (`main.tex`, line 676). -/
@[expose] noncomputable def example2Nu (t : ℝ) : ℝ := Real.exp (Real.sqrt (1 + t))

lemma example2Nu_def (t : ℝ) : example2Nu t = Real.exp (Real.sqrt (1 + t)) := rfl

/-- `example2Evol` is a half-line ODE propagator for `example2Op` on `[0, ∞)`. -/
theorem isHalfLineODEEvol_example2 : IsHalfLineODEEvol example2Op example2Evol := by
  rw [isHalfLineODEEvol_iff]
  refine ⟨fun t _ ↦ ContinuousLinearMap.ext fun x ↦ by simp, fun t ht s _ ↦ ?_⟩
  have h1t : (1 + t : ℝ) ≠ 0 := by linarith
  have hsq : HasDerivAt (fun τ ↦ Real.sqrt (1 + τ)) (1 / (2 * Real.sqrt (1 + t))) t :=
    ((hasDerivAt_id t).const_add 1).sqrt h1t
  have htrig : HasDerivAt (fun τ ↦ Real.sqrt (1 + τ) * Real.cos τ)
      (Real.cos t / (2 * Real.sqrt (1 + t)) - Real.sqrt (1 + t) * Real.sin t) t :=
    (hsq.fun_mul (Real.hasDerivAt_cos t)).congr_deriv (by ring)
  have hlin : HasDerivAt (fun τ ↦ -(τ - s)) (-1) t :=
    ((hasDerivAt_id t).sub_const s).fun_neg
  have hexp := ((hlin.fun_add htrig).sub_const (Real.sqrt (1 + s) * Real.cos s)).exp
  refine (hexp.smul_const (ContinuousLinearMap.id ℝ ℝ)).hasDerivWithinAt.congr_deriv ?_
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, example2Op_apply, example2Evol_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

/-- Elementary square-root difference bound `√(1 + t) - √(1 + s) ≤ (t - s) / 2` for
`0 ≤ s ≤ t` (`main.tex`, line 670). -/
theorem sqrt_one_add_sub_le_half {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.sqrt (1 + t) - Real.sqrt (1 + s) ≤ (t - s) / 2 := by
  have ha : 1 ≤ Real.sqrt (1 + t) := Real.one_le_sqrt.mpr (by linarith)
  have hb : 1 ≤ Real.sqrt (1 + s) := Real.one_le_sqrt.mpr (by linarith)
  have hdiff_nn : 0 ≤ Real.sqrt (1 + t) - Real.sqrt (1 + s) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hsq : Real.sqrt (1 + t) ^ 2 - Real.sqrt (1 + s) ^ 2 = t - s := by
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
  nlinarith

/-- Example 4.2 admits a tempered exponential dichotomy with `D = 1`, `lam = 1 / 2`, `d = 2`,
`μ = Real.exp`, and `ν = example2Nu` (`main.tex`, line 676). -/
theorem hasHalfLineTrichotomyWith_example2 :
    HasHalfLineTrichotomyWith example2Evol (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) 0 0
      Real.exp example2Nu 1 (1 / 2) 2 := by
  rw [hasHalfLineTrichotomyWith_iff]
  refine ⟨zero_lt_one, by norm_num, by norm_num, fun t _ ↦ Real.one_le_exp (Real.sqrt_nonneg _),
    fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ _ _ ↦ by simp [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp],
    fun t _ s hs hst ↦ ?_, fun _ _ _ _ _ ↦ ?_⟩
  · rw [ContinuousLinearMap.comp_id, example2Evol_def, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _), one_mul, ← Real.exp_sub, ← Real.exp_mul,
      example2Nu_def, ← Real.exp_mul, ← Real.exp_add]
    have h1 : Real.sqrt (1 + t) * Real.cos t ≤ Real.sqrt (1 + t) :=
      mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.cos_le_one t)
    have h2 : -(Real.sqrt (1 + s) * Real.cos s) ≤ Real.sqrt (1 + s) := by
      have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos s) (Real.sqrt_nonneg (1 + s))
      linarith
    have h3 := sqrt_one_add_sub_le_half hs hst
    have hexp : -(t - s) + Real.sqrt (1 + t) * Real.cos t - Real.sqrt (1 + s) * Real.cos s ≤
        (t - s) * -(1 / 2) + Real.sqrt (1 + s) * 2 := by linarith
    exact (mul_le_of_le_one_right (Real.exp_nonneg _) ContinuousLinearMap.norm_id_le).trans
      (Real.exp_le_exp.mpr hexp)
  · simp only [Pi.zero_apply, ContinuousLinearMap.comp_zero, norm_zero]
    rw [example2Nu_def]
    positivity

/-- The weight `example2Nu t = exp(√(1 + t))` satisfies `IsTemperedRate` (`main.tex`, line 676). -/
theorem isTemperedRate_example2Nu : IsTemperedRate example2Nu := by
  rw [isTemperedRate_iff]
  refine ⟨fun t _ ↦ Real.one_le_exp (Real.sqrt_nonneg _), ?_⟩
  have hev : (fun t : ℝ ↦ Real.log (example2Nu t) / t) =ᶠ[atTop]
      fun t : ℝ ↦ Real.sqrt ((t⁻¹) ^ 2 + t⁻¹) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [example2Nu_def, Real.log_exp]
    calc Real.sqrt (1 + t) / t
        = Real.sqrt (1 + t) / Real.sqrt (t ^ 2) := by rw [Real.sqrt_sq ht.le]
      _ = Real.sqrt ((1 + t) / t ^ 2) := (Real.sqrt_div (by positivity) _).symm
      _ = Real.sqrt ((t⁻¹) ^ 2 + t⁻¹) := by congr 1; field_simp
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinner : Tendsto (fun t : ℝ ↦ (t⁻¹) ^ 2 + t⁻¹) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), add_zero] using (hinv.pow 2).add hinv
  have htend : Tendsto (fun t : ℝ ↦ Real.sqrt ((t⁻¹) ^ 2 + t⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hinner
  exact htend.congr' hev.symm

/-- Nonlinear perturbation `f(t, x) = (c / ν(t)^2) sin x` of Example 4.2 (`main.tex`, line 678). -/
@[expose] noncomputable def example2Nonlin (c t x : ℝ) : ℝ :=
  (c / example2Nu t ^ 2) * Real.sin x

lemma example2Nonlin_def (c t x : ℝ) :
    example2Nonlin c t x = (c / example2Nu t ^ 2) * Real.sin x := rfl

/-- Shadowing for Example 4.2 (`main.tex`, lines 655–683) when `0 ≤ c` and `7 * c < 1`. -/
theorem example2_shadowing {c : ℝ} (hc : 0 ≤ c) (hc7 : 7 * c < 1) :
    ∃ C > 0, ∀ δ > 0, ∀ y : ℝ → ℝ, DifferentiableOn ℝ y (Ici 0) →
      (∀ t ≥ 0, ‖derivWithin y (Ici 0) t - example2Op t (y t) - example2Nonlin c t (y t)‖ ≤
        δ / example2Nu t ^ 2) →
      ∃ x : ℝ → ℝ, DifferentiableOn ℝ x (Ici 0) ∧
        (∀ t ≥ 0, derivWithin x (Ici 0) t = example2Op t (x t) + example2Nonlin c t (x t)) ∧
        (∀ t ≥ 0, ‖x t - y t‖ ≤ C * δ) := by
  have hA : ContinuousOn example2Op (Ici 0) := by
    have hsq_cont : ContinuousOn (fun t : ℝ ↦ Real.sqrt (1 + t)) (Ici 0) :=
      (continuous_const.add continuous_id).sqrt.continuousOn
    have hcoeff : ContinuousOn (fun t : ℝ ↦ -1 + Real.cos t / (2 * Real.sqrt (1 + t)) -
        Real.sqrt (1 + t) * Real.sin t) (Ici 0) :=
      ((continuousOn_const.add ((Real.continuous_cos.continuousOn).div
        (continuousOn_const.mul hsq_cont) fun t ht ↦
          mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by linarith [mem_Ici.mp ht])).ne')).sub
        (hsq_cont.mul Real.continuous_sin.continuousOn))
    exact hcoeff.smul continuousOn_const
  have hf : ContinuousOn (fun p : ℝ × ℝ ↦ example2Nonlin c p.1 p.2) (Ici 0 ×ˢ univ) := by
    have hnu_cont : Continuous (fun t : ℝ ↦ example2Nu t ^ 2) :=
      (Real.continuous_exp.comp (continuous_const.add continuous_id).sqrt).pow 2
    exact ((continuous_const.div (hnu_cont.comp continuous_fst)
      fun p ↦ pow_ne_zero 2 (Real.exp_pos _).ne').mul
      (Real.continuous_sin.comp continuous_snd)).continuousOn
  have htrich := hasHalfLineTrichotomyWith_example2
  have hlip : ∀ t ≥ 0, ∀ x₁ x₂ : ℝ,
      ‖example2Nonlin c t x₁ - example2Nonlin c t x₂‖ ≤
        c / example2Nu t ^ (2 : ℝ) * ‖x₁ - x₂‖ := fun t _ x₁ x₂ ↦ by
    rw [example2Nonlin_def, example2Nonlin_def, ← mul_sub, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg hc (sq_nonneg _)), Real.rpow_two]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le x₁ x₂)
      (div_nonneg hc (sq_nonneg _))
  have hq : c * (2 * 1 + 1) + 2 * c * 1 * (1 / 2 : ℝ)⁻¹ < 1 := by norm_num; linarith
  obtain ⟨C, hC_pos, hshad⟩ := temperedExpDichotomy_shadowing hA isHalfLineODEEvol_example2 hf
    isTemperedRate_example2Nu htrich.D_pos htrich.lam_pos htrich.d_nonneg
    (fun _ _ ↦ add_zero _)
    (fun t ht ↦ ⟨htrich.ortho₁₂ ht, htrich.ortho₂₁ ht⟩)
    (fun t ht s hs ↦ ⟨htrich.comm₁ ht hs, htrich.comm₂ ht hs⟩)
    (fun t ht s hs hst ↦ (htrich.bound₁ ht hs hst).trans_eq (by
      rw [← Real.exp_sub, ← Real.exp_mul]; congr 3; ring))
    (fun t ht s hs hts ↦ (htrich.bound₂ ht hs hts).trans_eq (by
      rw [← Real.exp_sub, ← Real.exp_mul]; congr 3; ring))
    hc hlip hq
  refine ⟨C, hC_pos, fun δ hδ y hy hy_pseudo ↦ hshad δ hδ y hy fun t ht ↦ ?_⟩
  rw [Real.rpow_two]; exact hy_pseudo t ht

/-- Counterexample for the `main.tex` line 658 discrepancy in Example 4.2: omitting the `1 / 2`
factor from `cos t / (2 √(1 + t))` produces an operator for which `example2Evol` is not a
half-line ODE propagator (evaluated at `t = s = 0`). -/
theorem example2_uncorrected_not_isHalfLineODEEvol :
    ¬ IsHalfLineODEEvol
      (fun t : ℝ ↦ (-1 + Real.cos t / Real.sqrt (1 + t) - Real.sqrt (1 + t) * Real.sin t) •
        ContinuousLinearMap.id ℝ ℝ)
      example2Evol := by
  intro hbad
  have hd1 := (hbad.hasDerivWithinAt_fst le_rfl le_rfl).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  have hd2 :=
    (isHalfLineODEEvol_example2.hasDerivWithinAt_fst le_rfl le_rfl).derivWithin
      (uniqueDiffOn_Ici 0 0 le_rfl)
  have heq := DFunLike.congr_fun (hd1.symm.trans hd2) (1 : ℝ)
  have hdiag : example2Evol 0 0 = ContinuousLinearMap.id ℝ ℝ :=
    isHalfLineODEEvol_example2.diag le_rfl
  simp only [ContinuousLinearMap.comp_apply, hdiag, ContinuousLinearMap.id_apply,
    smul_apply, smul_eq_mul, mul_one, add_zero, Real.cos_zero, Real.sin_zero,
    Real.sqrt_one, div_one, mul_zero, sub_zero, example2Op_apply] at heq
  norm_num at heq

end Example2

/-! ### 4. Nonuniform polynomial dichotomies and Example 4.3 (Subsection 4.4) -/

section PolyDichotomy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Nonuniform polynomial dichotomy shadowing theorem on `[0, ∞)` (`P₃ = 0`, `μ(t) = ν(t) = 1 + t`),
specializing `continuous_shadowing` (`main.tex`, Subsection 4.4). -/
theorem polyDichotomy_shadowing {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    {P₁ P₂ : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {D lam d c : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (hf : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ 0 (fun t ↦ 1 + t) (fun t ↦ 1 + t) D lam d)
    (hc : 0 ≤ c)
    (hf_lip : ∀ t ≥ 0, ∀ x₁ x₂ : X,
      ‖f t x₁ - f t x₂‖ ≤ c / (1 + t) ^ (d + 1) * ‖x₁ - x₂‖)
    (hq : c * (2 * D + 1) + 2 * c * D * lam⁻¹ < 1) :
    ∃ C > 0, ∀ δ > 0, ∀ y : ℝ → X, DifferentiableOn ℝ y (Ici 0) →
      (∀ t ≥ 0, ‖derivWithin y (Ici 0) t - A t (y t) - f t (y t)‖ ≤ δ / (1 + t) ^ (d + 1)) →
      ∃ x : ℝ → X, DifferentiableOn ℝ x (Ici 0) ∧
        (∀ t ≥ 0, derivWithin x (Ici 0) t = A t (x t) + f t (x t)) ∧
        (∀ t ≥ 0, ‖x t - y t‖ ≤ C * δ) := by
  have hlip' : ∀ t ≥ 0, ∀ x₁ x₂ : X,
      ‖f t x₁ - f t x₂‖ ≤
        c * derivWithin (fun τ : ℝ ↦ 1 + τ) (Ici 0) t / ((1 + t) * (1 + t) ^ d) * ‖x₁ - x₂‖ :=
    fun t ht x₁ x₂ ↦ by
      rw [mul_div_assoc, one_add_derivWithin_div ht, mul_one_div]
      exact hf_lip t ht x₁ x₂
  obtain ⟨C, hC_pos, hshad⟩ :=
    muNuDichotomy_shadowing hA hT hf isHalfLineMuRate_one_add htrich hc hlip' hq
  refine ⟨C, hC_pos, fun δ hδ y hy hy_pseudo ↦ hshad δ hδ y hy fun t ht ↦ ?_⟩
  rw [mul_div_assoc, one_add_derivWithin_div ht, mul_one_div]
  exact hy_pseudo t ht

end PolyDichotomy

section Example3

/-- First coordinate projection `(x, y) ↦ (x, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def example3P₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℝ))

/-- Second coordinate projection `(x, y) ↦ (0, y)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def example3P₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 1 (1 : ℝ))

lemma example3P₁_def :
    example3P₁ = (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℝ)) :=
  rfl

lemma example3P₂_def :
    example3P₂ = (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 1 (1 : ℝ)) :=
  rfl

@[simp, grind =]
lemma example3P₁_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example3P₁ x = EuclideanSpace.single 0 (x 0) := smulRight_proj_single_apply 0 x

@[simp, grind =]
lemma example3P₂_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example3P₂ x = EuclideanSpace.single 1 (x 1) := smulRight_proj_single_apply 1 x

/-- First diagonal coefficient `a(t)` of Example 4.3 (`main.tex`, line 708). -/
@[expose] noncomputable def example3CoeffA (a d t : ℝ) : ℝ :=
  a / (t + 1) + d / (2 * (t + 1)) * (Real.cos t - 1) - (d / 2) * Real.log (1 + t) * Real.sin t

/-- Second diagonal coefficient `b(t)` of Example 4.3 (`main.tex`, line 712). -/
@[expose] noncomputable def example3CoeffB (b d t : ℝ) : ℝ :=
  b / (t + 1) - d / (2 * (t + 1)) * (Real.cos t - 1) + (d / 2) * Real.log (1 + t) * Real.sin t

lemma example3CoeffA_def (a d t : ℝ) :
    example3CoeffA a d t =
      a / (t + 1) + d / (2 * (t + 1)) * (Real.cos t - 1) -
        (d / 2) * Real.log (1 + t) * Real.sin t := rfl

lemma example3CoeffB_def (b d t : ℝ) :
    example3CoeffB b d t =
      b / (t + 1) - d / (2 * (t + 1)) * (Real.cos t - 1) +
        (d / 2) * Real.log (1 + t) * Real.sin t := rfl

/-- Linear generator `A(t) = diag(a(t), b(t))` of Example 4.3 (`main.tex`, line 701). -/
@[expose] noncomputable def example3Op (a b d t : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  example3CoeffA a d t • example3P₁ + example3CoeffB b d t • example3P₂

lemma example3Op_def (a b d t : ℝ) :
    example3Op a b d t = example3CoeffA a d t • example3P₁ + example3CoeffB b d t • example3P₂ :=
  rfl

@[simp, grind =]
lemma example3Op_apply (a b d t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example3Op a b d t x =
      example3CoeffA a d t • example3P₁ x + example3CoeffB b d t • example3P₂ x := rfl

/-- Scalar antiderivative `Φ_a(t) = a log(1 + t) + (d / 2) log(1 + t) (cos t - 1)` of
`example3CoeffA a d`. -/
@[expose] noncomputable def example3PhiA (a d t : ℝ) : ℝ :=
  a * Real.log (1 + t) + (d / 2) * Real.log (1 + t) * (Real.cos t - 1)

/-- Scalar antiderivative `Φ_b(t) = b log(1 + t) - (d / 2) log(1 + t) (cos t - 1)` of
`example3CoeffB b d`. -/
@[expose] noncomputable def example3PhiB (b d t : ℝ) : ℝ :=
  b * Real.log (1 + t) - (d / 2) * Real.log (1 + t) * (Real.cos t - 1)

lemma example3PhiA_def (a d t : ℝ) :
    example3PhiA a d t =
      a * Real.log (1 + t) + (d / 2) * Real.log (1 + t) * (Real.cos t - 1) := rfl

lemma example3PhiB_def (b d t : ℝ) :
    example3PhiB b d t =
      b * Real.log (1 + t) - (d / 2) * Real.log (1 + t) * (Real.cos t - 1) := rfl

/-- Explicit diagonal evolution family `T(t, s) = diag(exp(Φ_a(t) - Φ_a(s)), exp(Φ_b(t) - Φ_b(s)))`
for Example 4.3 (`main.tex`, lines 698–717). -/
@[expose] noncomputable def example3Evol (a b d t s : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Real.exp (example3PhiA a d t - example3PhiA a d s) • example3P₁ +
    Real.exp (example3PhiB b d t - example3PhiB b d s) • example3P₂

lemma example3Evol_def (a b d t s : ℝ) :
    example3Evol a b d t s =
      Real.exp (example3PhiA a d t - example3PhiA a d s) • example3P₁ +
        Real.exp (example3PhiB b d t - example3PhiB b d s) • example3P₂ := rfl

@[simp, grind =]
lemma example3Evol_apply (a b d t s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example3Evol a b d t s x =
      Real.exp (example3PhiA a d t - example3PhiA a d s) • example3P₁ x +
        Real.exp (example3PhiB b d t - example3PhiB b d s) • example3P₂ x := rfl

private lemma example3_sum_proj :
    example3P₁ + example3P₂ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext x i
  fin_cases i <;> simp

private lemma hasDerivAt_example3PhiA (α β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (example3PhiA α β) (example3CoeffA α β t) t := by
  have h1t : (1 + t : ℝ) ≠ 0 := by linarith
  have ht1 : (t + 1 : ℝ) ≠ 0 := by linarith
  have hlog : HasDerivAt (fun τ ↦ Real.log (1 + τ)) (1 + t)⁻¹ t := by
    simpa using ((hasDerivAt_id t).const_add 1).log h1t
  have hcos : HasDerivAt (fun τ ↦ Real.cos τ - 1) (-Real.sin t) t := by
    simpa using (Real.hasDerivAt_cos t).sub_const 1
  have h1 := hlog.const_mul α
  have h2 := (hlog.const_mul (β / 2)).fun_mul hcos
  refine (h1.fun_add h2).congr_deriv ?_
  rw [example3CoeffA_def]
  field_simp [h1t, ht1]
  ring

/-- `example3Evol a b d` is a half-line ODE propagator for `example3Op a b d` on `[0, ∞)`. -/
theorem isHalfLineODEEvol_example3 (a b d : ℝ) :
    IsHalfLineODEEvol (example3Op a b d) (example3Evol a b d) := by
  rw [isHalfLineODEEvol_iff]
  refine ⟨fun t _ ↦ ?_, fun t ht s _ ↦ ?_⟩
  · simp [example3Evol_def, example3_sum_proj]
  · have hA := hasDerivAt_exp_sub (s := s) (hasDerivAt_example3PhiA a d ht)
    have hPhiB_eq : example3PhiB b d = example3PhiA b (-d) := by
      ext τ; simp [example3PhiA_def, example3PhiB_def]; ring
    have hCoeffB_eq : example3CoeffB b d t = example3CoeffA b (-d) t := by
      simp [example3CoeffA_def, example3CoeffB_def]; ring
    have hB : HasDerivAt (fun τ ↦ Real.exp (example3PhiB b d τ - example3PhiB b d s))
        (example3CoeffB b d t * Real.exp (example3PhiB b d t - example3PhiB b d s)) t := by
      simpa only [hPhiB_eq, hCoeffB_eq] using
        hasDerivAt_exp_sub (s := s) (hasDerivAt_example3PhiA b (-d) ht)
    refine ((hA.smul_const example3P₁).add (hB.smul_const example3P₂)).hasDerivWithinAt.congr_deriv
      ?_
    ext x i
    fin_cases i <;> simp [mul_assoc]

/-- Example 4.3 admits a nonuniform polynomial dichotomy (`D = 1`, `lam = min (-a) b`, `d`,
`μ(t) = ν(t) = 1 + t`) whenever `0 < d`, `a < 0`, and `0 < b` (`main.tex`, line 714, with
`0 < b` repaired from `0 ≤ b`). -/
theorem hasHalfLineTrichotomyWith_example3 {a b d : ℝ} (ha : a < 0) (hb : 0 < b) (hd : 0 < d) :
    HasHalfLineTrichotomyWith (example3Evol a b d) (fun _ ↦ example3P₁) (fun _ ↦ example3P₂) 0
      (fun t ↦ 1 + t) (fun t ↦ 1 + t) 1 (min (-a) b) d := by
  rw [hasHalfLineTrichotomyWith_iff]
  have hlam : 0 < min (-a) b := lt_min (neg_pos.mpr ha) hb
  refine ⟨zero_lt_one, hlam, hd.le, fun t ht ↦ by linarith,
    fun _ _ ↦ by simpa using example3_sum_proj,
    fun _ _ ↦ ⟨smulRight_proj_single_comp_of_ne (by decide), ContinuousLinearMap.comp_zero _,
      smulRight_proj_single_comp_of_ne (by decide), ContinuousLinearMap.comp_zero _,
      ContinuousLinearMap.zero_comp _, ContinuousLinearMap.zero_comp _⟩,
    fun t _ s _ ↦ ⟨?_, ?_, by simp⟩, fun t ht s hs hst ↦ ?_, fun t ht s hs hts ↦ ?_⟩
  · ext x i; fin_cases i <;> simp
  · ext x i; fin_cases i <;> simp
  · have hcomp : (example3Evol a b d t s).comp example3P₁ =
        Real.exp (example3PhiA a d t - example3PhiA a d s) • example3P₁ := by
      ext x i; fin_cases i <;> simp
    rw [hcomp, one_mul]
    have h1s : 0 < 1 + s := by linarith
    have h1t : 0 < 1 + t := by linarith
    have hlog_le : Real.log (1 + s) ≤ Real.log (1 + t) := Real.log_le_log h1s (by linarith)
    have hlog_t_nn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    have hlog_s_nn : 0 ≤ Real.log (1 + s) := Real.log_nonneg (by linarith)
    have h1 : a * (Real.log (1 + t) - Real.log (1 + s)) ≤
        (-min (-a) b) * (Real.log (1 + t) - Real.log (1 + s)) :=
      mul_le_mul_of_nonneg_right (le_neg.mpr (min_le_left (-a) b)) (sub_nonneg.mpr hlog_le)
    have h2 : (d / 2) * Real.log (1 + t) * (Real.cos t - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) hlog_t_nn)
        (sub_nonpos.mpr (Real.cos_le_one t))
    have h3 : -((d / 2) * Real.log (1 + s) * (Real.cos s - 1)) ≤ d * Real.log (1 + s) := by
      have hcos : -(Real.cos s - 1) ≤ 2 := by linarith [Real.neg_one_le_cos s]
      calc -((d / 2) * Real.log (1 + s) * (Real.cos s - 1))
          = (d / 2) * Real.log (1 + s) * (-(Real.cos s - 1)) := by ring
        _ ≤ (d / 2) * Real.log (1 + s) * 2 :=
            mul_le_mul_of_nonneg_left hcos (mul_nonneg (by positivity) hlog_s_nn)
        _ = d * Real.log (1 + s) := by ring
    have hexp : example3PhiA a d t - example3PhiA a d s ≤
        Real.log ((1 + t) / (1 + s)) * (-min (-a) b) + Real.log (1 + s) * d := by
      rw [example3PhiA_def, example3PhiA_def, Real.log_div h1t.ne' h1s.ne']
      linarith
    refine opNorm_smul_le_of_opNorm_le_one (by rw [example3P₁_def]; exact opNorm_eucProj_le 0)
      (Real.exp_nonneg _) ((Real.exp_le_exp.mpr hexp).trans_eq ?_)
    rw [Real.exp_add, Real.rpow_def_of_pos (div_pos h1t h1s), Real.rpow_def_of_pos h1s]
  · have hcomp : (example3Evol a b d t s).comp example3P₂ =
        Real.exp (example3PhiB b d t - example3PhiB b d s) • example3P₂ := by
      ext x i; fin_cases i <;> simp
    rw [hcomp, one_mul]
    have h1t : 0 < 1 + t := by linarith
    have h1s : 0 < 1 + s := by linarith
    have hlog_le : Real.log (1 + t) ≤ Real.log (1 + s) := Real.log_le_log h1t (by linarith)
    have hlog_t_nn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    have hlog_s_nn : 0 ≤ Real.log (1 + s) := Real.log_nonneg (by linarith)
    have h1 : b * (Real.log (1 + t) - Real.log (1 + s)) ≤
        (-min (-a) b) * (Real.log (1 + s) - Real.log (1 + t)) := by
      have hmb : -b ≤ -min (-a) b := neg_le_neg (min_le_right (-a) b)
      have := mul_le_mul_of_nonneg_right hmb (sub_nonneg.mpr hlog_le)
      linarith
    have h2 : -((d / 2) * Real.log (1 + t) * (Real.cos t - 1)) ≤ d * Real.log (1 + s) := by
      have hcos : -(Real.cos t - 1) ≤ 2 := by linarith [Real.neg_one_le_cos t]
      calc -((d / 2) * Real.log (1 + t) * (Real.cos t - 1))
          = (d / 2) * Real.log (1 + t) * (-(Real.cos t - 1)) := by ring
        _ ≤ (d / 2) * Real.log (1 + t) * 2 :=
            mul_le_mul_of_nonneg_left hcos (mul_nonneg (by positivity) hlog_t_nn)
        _ = d * Real.log (1 + t) := by ring
        _ ≤ d * Real.log (1 + s) := mul_le_mul_of_nonneg_left hlog_le hd.le
    have h3 : (d / 2) * Real.log (1 + s) * (Real.cos s - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) hlog_s_nn)
        (sub_nonpos.mpr (Real.cos_le_one s))
    have hexp : example3PhiB b d t - example3PhiB b d s ≤
        Real.log ((1 + s) / (1 + t)) * (-min (-a) b) + Real.log (1 + s) * d := by
      rw [example3PhiB_def, example3PhiB_def, Real.log_div h1s.ne' h1t.ne']
      linarith
    refine opNorm_smul_le_of_opNorm_le_one (by rw [example3P₂_def]; exact opNorm_eucProj_le 1)
      (Real.exp_nonneg _) ((Real.exp_le_exp.mpr hexp).trans_eq ?_)
    rw [Real.exp_add, Real.rpow_def_of_pos (div_pos h1s h1t), Real.rpow_def_of_pos h1s]

/-- Nonlinear perturbation `f(t, x) = (c / (1 + t)^(d + 1) * sin ‖x‖) • v₀` of Example 4.3
(`main.tex`, line 720), parameterized by a direction vector `v₀ ∈ EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def example3Nonlin (c d : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (c / (1 + t) ^ (d + 1) * Real.sin ‖x‖) • v₀

lemma example3Nonlin_def (c d : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    example3Nonlin c d v₀ t x = (c / (1 + t) ^ (d + 1) * Real.sin ‖x‖) • v₀ := rfl

/-- Shadowing for Example 4.3 (`main.tex`, lines 698–723) when `a < 0`, `0 < b`, `0 < d`, `0 ≤ c`,
`c * (3 + 2 * (min (-a) b)⁻¹) < 1`, and `‖v₀‖ = 1`. -/
theorem example3_shadowing {a b d c : ℝ} {v₀ : EuclideanSpace ℝ (Fin 2)}
    (ha : a < 0) (hb : 0 < b) (hd : 0 < d) (hc : 0 ≤ c)
    (hq : c * (3 + 2 * (min (-a) b)⁻¹) < 1) (hv₀ : ‖v₀‖ = 1) :
    ∃ C > 0, ∀ δ > 0, ∀ y : ℝ → EuclideanSpace ℝ (Fin 2), DifferentiableOn ℝ y (Ici 0) →
      (∀ t ≥ 0, ‖derivWithin y (Ici 0) t - example3Op a b d t (y t) -
          example3Nonlin c d v₀ t (y t)‖ ≤ δ / (1 + t) ^ (d + 1)) →
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 2), DifferentiableOn ℝ x (Ici 0) ∧
        (∀ t ≥ 0, derivWithin x (Ici 0) t =
          example3Op a b d t (x t) + example3Nonlin c d v₀ t (x t)) ∧
        (∀ t ≥ 0, ‖x t - y t‖ ≤ C * δ) := by
  have h1t_ne : ∀ t ∈ Ici (0 : ℝ), (1 + t : ℝ) ≠ 0 := fun t ht ↦ by linarith [mem_Ici.mp ht]
  have ht1_ne : ∀ t ∈ Ici (0 : ℝ), (t + 1 : ℝ) ≠ 0 := fun t ht ↦ by linarith [mem_Ici.mp ht]
  have hlog_cont : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t)) (Ici 0) :=
    (continuousOn_const.add continuousOn_id).log h1t_ne
  have hcoeff_cont : ∀ α β : ℝ, ContinuousOn (example3CoeffA α β) (Ici 0) := fun α β ↦
    ((continuousOn_const.div (continuousOn_id.add continuousOn_const)
      fun t ht ↦ ht1_ne t ht).add
      ((continuousOn_const.div (continuousOn_const.mul (continuousOn_id.add continuousOn_const))
        fun t ht ↦ mul_ne_zero two_ne_zero (ht1_ne t ht)).mul
        (Real.continuous_cos.continuousOn.sub continuousOn_const))).sub
      ((continuousOn_const.mul hlog_cont).mul Real.continuous_sin.continuousOn)
  have hA : ContinuousOn (example3Op a b d) (Ici 0) := by
    have hB_cont : ContinuousOn (example3CoeffB b d) (Ici 0) :=
      (hcoeff_cont b (-d)).congr fun t _ ↦ by simp [example3CoeffA_def, example3CoeffB_def]; ring
    exact ((hcoeff_cont a d).smul continuousOn_const).add (hB_cont.smul continuousOn_const)
  have hf : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ example3Nonlin c d v₀ p.1 p.2) (Ici 0 ×ˢ univ) := by
    have hpow : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (1 + p.1) ^ (d + 1))
        (Ici 0 ×ˢ univ) :=
      (continuousOn_const.add continuousOn_fst).rpow_const fun p hp ↦ Or.inl (h1t_ne p.1 hp.1)
    have hpow_ne : ∀ p ∈ Ici (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2))),
        (1 + p.1) ^ (d + 1) ≠ 0 :=
      fun p hp ↦ (Real.rpow_pos_of_pos (by linarith [mem_Ici.mp hp.1]) _).ne'
    exact (((continuousOn_const.div hpow hpow_ne).mul
      (Real.continuous_sin.comp (continuous_norm.comp continuous_snd)).continuousOn).smul
      continuousOn_const)
  have hlip : ∀ t ≥ 0, ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
      ‖example3Nonlin c d v₀ t x₁ - example3Nonlin c d v₀ t x₂‖ ≤
        c / (1 + t) ^ (d + 1) * ‖x₁ - x₂‖ := fun t ht x₁ x₂ ↦
    norm_smul_sin_norm_sub_le
      (div_nonneg hc (Real.rpow_nonneg (by linarith : 0 ≤ 1 + t) _)) hv₀ x₁ x₂
  have hq' : c * (2 * 1 + 1) + 2 * c * 1 * (min (-a) b)⁻¹ < 1 := by linarith
  exact polyDichotomy_shadowing hA (isHalfLineODEEvol_example3 a b d) hf
    (hasHalfLineTrichotomyWith_example3 ha hb hd) hc hlip hq'

/-- Counterexample for the `main.tex` line 699 / line 714 discrepancy in Example 4.3: when `b = 0`
(which satisfies `a < 0 ≤ b`), `min (-a) b = 0`, so `HasHalfLineTrichotomyWith` with exponent
`λ = min (-a) b` fails positivity `0 < λ`. -/
theorem example3_not_hasHalfLineTrichotomyWith_of_b_eq_zero {a d : ℝ} (ha : a < 0) :
    ¬ HasHalfLineTrichotomyWith (example3Evol a 0 d) (fun _ ↦ example3P₁) (fun _ ↦ example3P₂) 0
      (fun t ↦ 1 + t) (fun t ↦ 1 + t) 1 (min (-a) 0) d := by
  intro h
  have hlam : 0 < min (-a) 0 := h.lam_pos
  have h0 : min (-a) 0 = 0 := min_eq_right (neg_pos.mpr ha).le
  linarith

end Example3

end Papers.arxiv_2012_06797
