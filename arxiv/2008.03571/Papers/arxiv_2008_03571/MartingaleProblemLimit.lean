module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Koroliouk, V. S. Koroliuk, "Differential
   diffusion model with two equilibrium states", arXiv:2008.03571,
   https://arxiv.org/abs/2008.03571. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2008_03571.DiffusionApproximation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Martingale.Basic

/-!
# Clamped DSE Chains and Path Tightness on `C(ℝ≥0, ℝ)` (Section 7)

Formalization of the clamped discrete-continuous DSE scheme (`clampIcc`, `clampedBinaryDrift`,
`clampedBinaryDiffCoeff`, `clampedDiscreteDiffChain`, `polygonalDiffPath_clamped`) and tightness
of piecewise-linear polygonal trajectories on `C(ℝ≥0, ℝ)` (`thm6_1_polygonal_tightness`,
`thm6_1_polygonal_tightness_of_mem_Icc`, `thm6_1_unclamped_polygonal_tightness`) from Section 7
(Theorem 6.1, Eqs. 7.1–7.5) of D. Koroliouk and V. S. Koroliuk, "Differential diffusion model
with two equilibrium states" (`arXiv:2008.03571`), formalized under standard Lean axioms.

## Main declarations
- Clamped drift, volatility, discrete chain, and polygonal interpolation: `clampIcc`,
  `clampedBinaryDrift`, `clampedBinaryDiffCoeff`, `clampedDiscreteDiffChain`, and
  `polygonalDiffPath_clamped`.
- Path tightness on `C(ℝ≥0, ℝ)`: `thm6_1_polygonal_tightness`,
  `thm6_1_polygonal_tightness_of_mem_Icc`, and `thm6_1_unclamped_polygonal_tightness`.

## Source correspondence
- Section 7, Theorem 6.1 and Eqs. (7.1)–(7.5): `clampIcc`, `clampedBinaryDrift`,
  `clampedBinaryDiffCoeff`, `clampedDiscreteDiffChain`, `polygonalDiffPath_clamped`,
  `thm6_1_polygonal_tightness`, `thm6_1_polygonal_tightness_of_mem_Icc`, and
  `thm6_1_unclamped_polygonal_tightness`.

## Formalization Notes
None beyond those documented in `DiffusionApproximation.lean`.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2008_03571

/-! ### Clamped drift, volatility, and discrete-continuous chains -/

section ClampedChains

/-- Clamping projection onto `[-1, 1]`: `clampIcc c = max (-1) (min 1 c)`. -/
def clampIcc (c : ℝ) : ℝ := max (-1) (min 1 c)

/-- Definitional unfolding of `clampIcc`. -/
theorem clampIcc_def (c : ℝ) : clampIcc c = max (-1) (min 1 c) := rfl

/-- Pointwise evaluation of `clampIcc`. -/
@[simp, grind =] theorem clampIcc_apply (c : ℝ) : clampIcc c = max (-1) (min 1 c) := rfl

/-- `clampIcc c` always lies in `Set.Icc (-1 : ℝ) 1`. -/
theorem clampIcc_mem_Icc (c : ℝ) : clampIcc c ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- `clampIcc` acts as the identity on `Set.Icc (-1 : ℝ) 1`. -/
theorem clampIcc_eq_self {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) : clampIcc c = c := by
  rw [clampIcc_apply, min_eq_right hc.2, max_eq_right hc.1]

/-- For `1 ≤ c`, `clampIcc c = 1`. -/
theorem clampIcc_eq_one_of_one_le {c : ℝ} (hc : 1 ≤ c) : clampIcc c = 1 := by
  rw [clampIcc_apply, min_eq_left hc, max_eq_right (by norm_num)]

/-- For `c ≤ -1`, `clampIcc c = -1`. -/
theorem clampIcc_eq_neg_one_of_le_neg_one {c : ℝ} (hc : c ≤ -1) : clampIcc c = -1 := by
  rw [clampIcc_apply, min_eq_right (hc.trans (by norm_num)), max_eq_left hc]

/-- Continuity of `clampIcc`. -/
@[fun_prop] theorem continuous_clampIcc : Continuous clampIcc := by
  change Continuous (fun c : ℝ ↦ max (-1) (min 1 c)); fun_prop

/-- `clampIcc` is `1`-Lipschitz on `ℝ`. -/
theorem abs_clampIcc_sub_le (x y : ℝ) : |clampIcc x - clampIcc y| ≤ |x - y| := by
  rw [← Real.dist_eq, ← Real.dist_eq]
  exact ((LipschitzWith.id.const_max (-1 : ℝ)).comp
    (LipschitzWith.id.const_min (1 : ℝ))).dist_le_mul x y |>.trans_eq (by simp)

/-- Clamped binary regression drift `V₀(clampIcc c)`. -/
noncomputable def clampedBinaryDrift (πPlus πMinus V c : ℝ) : ℝ :=
  binaryDrift πPlus πMinus V (clampIcc c)

/-- Definitional unfolding of `clampedBinaryDrift`. -/
theorem clampedBinaryDrift_def (πPlus πMinus V c : ℝ) :
    clampedBinaryDrift πPlus πMinus V c = binaryDrift πPlus πMinus V (clampIcc c) := rfl

/-- Pointwise evaluation of `clampedBinaryDrift`. -/
@[simp, grind =] theorem clampedBinaryDrift_apply (πPlus πMinus V c : ℝ) :
    clampedBinaryDrift πPlus πMinus V c = binaryDrift πPlus πMinus V (clampIcc c) := rfl

/-- Agreement of `clampedBinaryDrift` with `binaryDrift` on `[-1, 1]`. -/
theorem clampedBinaryDrift_eq_of_mem_Icc (πPlus πMinus V : ℝ) {c : ℝ}
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    clampedBinaryDrift πPlus πMinus V c = binaryDrift πPlus πMinus V c := by
  rw [clampedBinaryDrift_apply, clampIcc_eq_self hc]

/-- Under `π₊ + π₋ = 1`, `clampedBinaryDrift` vanishes outside `(-1, 1)`. -/
theorem clampedBinaryDrift_eq_zero_of_not_mem_Ioo {πPlus πMinus V c : ℝ}
    (hπ : πPlus + πMinus = 1) (hc : c ∉ Set.Ioo (-1 : ℝ) 1) :
    clampedBinaryDrift πPlus πMinus V c = 0 := by
  rw [clampedBinaryDrift_apply]
  rcases not_and_or.mp hc with h1 | h2
  · rw [clampIcc_eq_neg_one_of_le_neg_one (not_lt.mp h1), binaryDrift_eq hπ]; ring
  · rw [clampIcc_eq_one_of_one_le (not_lt.mp h2), binaryDrift_eq hπ]; ring

/-- Global uniform bound on `clampedBinaryDrift`. -/
theorem abs_clampedBinaryDrift_le (πPlus πMinus V c : ℝ) :
    |clampedBinaryDrift πPlus πMinus V c| ≤ 2 * |V| * (1 + |πPlus|) * (1 + |πMinus|) := by
  have hc := clampIcc_mem_Icc c
  have hfreq : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      |p * (1 - p) * (p - πPlus) * (p - πMinus)| ≤ (1 + |πPlus|) * (1 + |πMinus|) := fun p hp ↦ by
    have hp1 : |p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
    have hp2 : |1 - p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have hp3 : |p - πPlus| ≤ 1 + |πPlus| := by linarith [abs_sub p πPlus]
    have hp4 : |p - πMinus| ≤ 1 + |πMinus| := by linarith [abs_sub p πMinus]
    rw [abs_mul, abs_mul, abs_mul]
    calc |p| * |1 - p| * |p - πPlus| * |p - πMinus|
        ≤ 1 * 1 * (1 + |πPlus|) * (1 + |πMinus|) := by gcongr
      _ = (1 + |πPlus|) * (1 + |πMinus|) := by ring
  rw [clampedBinaryDrift_apply, binaryDrift_apply, freqDriftPlus_apply, freqDriftMinus_apply]
  set u := clampIcc c
  have hf1 : |-V * ((1 + u) / 2) * (1 - (1 + u) / 2) * ((1 + u) / 2 - πPlus) *
      ((1 + u) / 2 - πMinus)| ≤ |V| * ((1 + |πPlus|) * (1 + |πMinus|)) := by
    rw [show -V * ((1 + u) / 2) * (1 - (1 + u) / 2) * ((1 + u) / 2 - πPlus) *
        ((1 + u) / 2 - πMinus) = (-V) * (((1 + u) / 2) * (1 - (1 + u) / 2) *
        ((1 + u) / 2 - πPlus) * ((1 + u) / 2 - πMinus)) by ring, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left
      (hfreq _ ⟨by linarith [hc.1], by linarith [hc.2]⟩) (abs_nonneg V)
  have hf2 : |V * ((1 - u) / 2) * (1 - (1 - u) / 2) * ((1 - u) / 2 - πMinus) *
      ((1 - u) / 2 - πPlus)| ≤ |V| * ((1 + |πPlus|) * (1 + |πMinus|)) := by
    rw [show V * ((1 - u) / 2) * (1 - (1 - u) / 2) * ((1 - u) / 2 - πMinus) *
        ((1 - u) / 2 - πPlus) = V * (((1 - u) / 2) * (1 - (1 - u) / 2) *
        ((1 - u) / 2 - πPlus) * ((1 - u) / 2 - πMinus)) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (hfreq _ ⟨by linarith [hc.2], by linarith [hc.1]⟩) (abs_nonneg V)
  rw [abs_neg]
  linarith [abs_sub (-V * ((1 + u) / 2) * (1 - (1 + u) / 2) * ((1 + u) / 2 - πPlus) *
    ((1 + u) / 2 - πMinus))
    (V * ((1 - u) / 2) * (1 - (1 - u) / 2) * ((1 - u) / 2 - πMinus) * ((1 - u) / 2 - πPlus))]

/-- Continuity of `clampedBinaryDrift`. -/
@[fun_prop] theorem continuous_clampedBinaryDrift {πPlus πMinus V : ℝ} :
    Continuous (clampedBinaryDrift πPlus πMinus V) :=
  continuous_binaryDrift.comp continuous_clampIcc

/-- Global Lipschitz bound for `clampedBinaryDrift`. -/
theorem exists_lipschitz_clampedBinaryDrift (πPlus πMinus V : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ,
      |clampedBinaryDrift πPlus πMinus V x - clampedBinaryDrift πPlus πMinus V y| ≤
        L * |x - y| := by
  have hcd : ContDiff ℝ 1 (binaryDrift πPlus πMinus V) := by
    rw [show binaryDrift πPlus πMinus V = fun u ↦ -(freqDriftPlus πPlus πMinus V ((1 + u) / 2) -
        freqDriftMinus πPlus πMinus V ((1 - u) / 2)) from
      funext fun u ↦ binaryDrift_apply πPlus πMinus V u]
    simp_rw [freqDriftPlus_apply, freqDriftMinus_apply]
    fun_prop
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hcd.continuous_deriv (by norm_num)).continuousOn
  have hL_nn : 0 ≤ L := (norm_nonneg _).trans (hL 0 ⟨by norm_num, by norm_num⟩)
  refine ⟨L, hL_nn, fun x y ↦ ?_⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hcd.differentiable (by norm_num) z).hasDerivAt.hasDerivWithinAt)
    (fun z hz ↦ hL z hz) (convex_Icc (-1 : ℝ) 1) (clampIcc_mem_Icc y) (clampIcc_mem_Icc x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  exact hmvt.trans (mul_le_mul_of_nonneg_left (abs_clampIcc_sub_le x y) hL_nn)

/-- Clamped binary diffusion volatility `σ(clampIcc c)`. -/
noncomputable def clampedBinaryDiffCoeff (πPlus πMinus V c : ℝ) : ℝ :=
  binaryDiffCoeff πPlus πMinus V (clampIcc c)

/-- Definitional unfolding of `clampedBinaryDiffCoeff`. -/
theorem clampedBinaryDiffCoeff_def (πPlus πMinus V c : ℝ) :
    clampedBinaryDiffCoeff πPlus πMinus V c = binaryDiffCoeff πPlus πMinus V (clampIcc c) := rfl

/-- Pointwise evaluation of `clampedBinaryDiffCoeff`. -/
@[simp, grind =] theorem clampedBinaryDiffCoeff_apply (πPlus πMinus V c : ℝ) :
    clampedBinaryDiffCoeff πPlus πMinus V c = binaryDiffCoeff πPlus πMinus V (clampIcc c) := rfl

/-- Agreement of `clampedBinaryDiffCoeff` with `binaryDiffCoeff` on `[-1, 1]`. -/
theorem clampedBinaryDiffCoeff_eq_of_mem_Icc (πPlus πMinus V : ℝ) {c : ℝ}
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    clampedBinaryDiffCoeff πPlus πMinus V c = binaryDiffCoeff πPlus πMinus V c := by
  rw [clampedBinaryDiffCoeff_apply, clampIcc_eq_self hc]

/-- Under `π₊ + π₋ = 1`, `clampedBinaryDiffCoeff` vanishes outside `(-1, 1)`. -/
theorem clampedBinaryDiffCoeff_eq_zero_of_not_mem_Ioo {πPlus πMinus V c : ℝ}
    (hπ : πPlus + πMinus = 1) (hc : c ∉ Set.Ioo (-1 : ℝ) 1) :
    clampedBinaryDiffCoeff πPlus πMinus V c = 0 := by
  rw [clampedBinaryDiffCoeff_apply, binaryDiffCoeff_apply, binaryDiffCoeffSq_apply,
    binaryCondMean_apply]
  rcases not_and_or.mp hc with h1 | h2
  · rw [clampIcc_eq_neg_one_of_le_neg_one (not_lt.mp h1), binaryDrift_eq hπ]; norm_num
  · rw [clampIcc_eq_one_of_one_le (not_lt.mp h2), binaryDrift_eq hπ]; norm_num

/-- Global uniform bound `|clampedBinaryDiffCoeff πPlus πMinus V c| ≤ 1`. -/
theorem abs_clampedBinaryDiffCoeff_le_one (πPlus πMinus V c : ℝ) :
    |clampedBinaryDiffCoeff πPlus πMinus V c| ≤ 1 := by
  rw [clampedBinaryDiffCoeff_apply, binaryDiffCoeff_apply, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
  rw [one_pow, binaryDiffCoeffSq_apply]
  linarith [sq_nonneg (binaryCondMean πPlus πMinus V (clampIcc c))]

/-- Continuity of `clampedBinaryDiffCoeff`. -/
@[fun_prop] theorem continuous_clampedBinaryDiffCoeff {πPlus πMinus V : ℝ} :
    Continuous (clampedBinaryDiffCoeff πPlus πMinus V) :=
  continuous_binaryDiffCoeff.comp continuous_clampIcc

/-- Global Lipschitz bound for `clampedBinaryDiffCoeff^2`. -/
theorem exists_lipschitz_clampedBinaryDiffCoeff_sq (πPlus πMinus V : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ,
      |clampedBinaryDiffCoeff πPlus πMinus V x ^ 2 -
        clampedBinaryDiffCoeff πPlus πMinus V y ^ 2| ≤ L * |x - y| := by
  have hcd : ContDiff ℝ 1 (binaryDiffCoeffSq πPlus πMinus V) := by
    rw [show binaryDiffCoeffSq πPlus πMinus V = fun u ↦ 1 - binaryCondMean πPlus πMinus V u ^ 2 from
      funext fun u ↦ binaryDiffCoeffSq_apply πPlus πMinus V u]
    simp_rw [binaryCondMean_apply, binaryDrift_apply, freqDriftPlus_apply, freqDriftMinus_apply]
    fun_prop
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hcd.continuous_deriv (by norm_num)).continuousOn
  have hL_nn : 0 ≤ L := (norm_nonneg _).trans (hL 0 ⟨by norm_num, by norm_num⟩)
  refine ⟨L, hL_nn, fun x y ↦ ?_⟩
  have hsq : ∀ z : ℝ, clampedBinaryDiffCoeff πPlus πMinus V z ^ 2 =
      max (binaryDiffCoeffSq πPlus πMinus V (clampIcc z)) 0 := fun z ↦ by
    rw [clampedBinaryDiffCoeff_apply, binaryDiffCoeff_apply]
    rcases le_total 0 (binaryDiffCoeffSq πPlus πMinus V (clampIcc z)) with hz | hz
    · rw [Real.sq_sqrt hz, max_eq_left hz]
    · rw [Real.sqrt_eq_zero_of_nonpos hz, sq, mul_zero, max_eq_right hz]
  rw [hsq x, hsq y]
  have hmax : |max (binaryDiffCoeffSq πPlus πMinus V (clampIcc x)) 0 -
      max (binaryDiffCoeffSq πPlus πMinus V (clampIcc y)) 0| ≤
      |binaryDiffCoeffSq πPlus πMinus V (clampIcc x) -
        binaryDiffCoeffSq πPlus πMinus V (clampIcc y)| := by
    rw [← Real.dist_eq, ← Real.dist_eq]
    exact (LipschitzWith.id.max_const (0 : ℝ)).dist_le_mul _ _ |>.trans_eq (by simp)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hcd.differentiable (by norm_num) z).hasDerivAt.hasDerivWithinAt)
    (fun z hz ↦ hL z hz) (convex_Icc (-1 : ℝ) 1) (clampIcc_mem_Icc y) (clampIcc_mem_Icc x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  exact hmax.trans (hmvt.trans (mul_le_mul_of_nonneg_left (abs_clampIcc_sub_le x y) hL_nn))

/-- Clamped discrete-continuous binary DSE recursion at scale `N`:
`ζ_N(k + 1) = ζ_N(k) - (1 / N) clampedBinaryDrift(ζ_N(k))`
`+ (1 / √N) clampedBinaryDiffCoeff(ζ_N(k)) η_k`. -/
noncomputable def clampedDiscreteDiffChain (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ) (c₀ : ℝ) :
    ℕ → ℝ
  | 0 => c₀
  | k + 1 =>
    let c := clampedDiscreteDiffChain πPlus πMinus V N η c₀ k
    c - (1 / (N : ℝ)) * clampedBinaryDrift πPlus πMinus V c +
      (1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V c * η k

/-- Definitional unfolding of `clampedDiscreteDiffChain`. -/
theorem clampedDiscreteDiffChain_def (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ) (c₀ : ℝ) (k : ℕ) :
    clampedDiscreteDiffChain πPlus πMinus V N η c₀ k = match k with
      | 0 => c₀
      | j + 1 =>
        let c := clampedDiscreteDiffChain πPlus πMinus V N η c₀ j
        c - (1 / (N : ℝ)) * clampedBinaryDrift πPlus πMinus V c +
          (1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V c * η j := by
  cases k <;> rfl

/-- Initial state of `clampedDiscreteDiffChain`. -/
@[simp, grind =] theorem clampedDiscreteDiffChain_zero (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ)
    (c₀ : ℝ) : clampedDiscreteDiffChain πPlus πMinus V N η c₀ 0 = c₀ := rfl

/-- One-step recursion for `clampedDiscreteDiffChain`. -/
@[simp, grind =] theorem clampedDiscreteDiffChain_succ (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ)
    (c₀ : ℝ) (k : ℕ) : clampedDiscreteDiffChain πPlus πMinus V N η c₀ (k + 1) =
      clampedDiscreteDiffChain πPlus πMinus V N η c₀ k -
        (1 / (N : ℝ)) * clampedBinaryDrift πPlus πMinus V
          (clampedDiscreteDiffChain πPlus πMinus V N η c₀ k) +
        (1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V
          (clampedDiscreteDiffChain πPlus πMinus V N η c₀ k) * η k := rfl

/-- Agreement between `clampedDiscreteDiffChain` and `discreteDiffChain` whenever the trajectory
stays in `[-1, 1]`. -/
theorem clampedDiscreteDiffChain_eq_discreteDiffChain (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ)
    (c₀ : ℝ) (k : ℕ)
    (hmem : ∀ j < k, discreteDiffChain πPlus πMinus V N η c₀ j ∈ Set.Icc (-1 : ℝ) 1) :
    clampedDiscreteDiffChain πPlus πMinus V N η c₀ k =
      discreteDiffChain πPlus πMinus V N η c₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_eq := ih (fun j hj ↦ hmem j (Nat.lt_succ_of_lt hj))
    have hk_mem := hmem k (Nat.lt_succ_self k)
    rw [clampedDiscreteDiffChain_succ, discreteDiffChain_succ, hk_eq,
      clampedBinaryDrift_eq_of_mem_Icc πPlus πMinus V hk_mem,
      clampedBinaryDiffCoeff_eq_of_mem_Icc πPlus πMinus V hk_mem]

/-- Continuous piecewise-linear polygonal interpolation of `clampedDiscreteDiffChain`
at rate `N`. -/
noncomputable def polygonalDiffPath_clamped (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ)
    (c₀ : ℝ) : C(ℝ≥0, ℝ) :=
  ProbabilityTheory.polygonalTrajectory (N : ℝ)
    (clampedDiscreteDiffChain πPlus πMinus V N η c₀)

/-- Definitional unfolding of `polygonalDiffPath_clamped`. -/
theorem polygonalDiffPath_clamped_def (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ) (c₀ : ℝ) :
    polygonalDiffPath_clamped πPlus πMinus V N η c₀ =
      ProbabilityTheory.polygonalTrajectory (N : ℝ)
        (clampedDiscreteDiffChain πPlus πMinus V N η c₀) := rfl

/-- Pointwise evaluation of `polygonalDiffPath_clamped`. -/
@[simp, grind =] theorem polygonalDiffPath_clamped_apply (πPlus πMinus V : ℝ) (N : ℕ)
    (η : ℕ → ℝ) (c₀ : ℝ) (t : ℝ≥0) :
    polygonalDiffPath_clamped πPlus πMinus V N η c₀ t =
      ProbabilityTheory.polygonalTrajectory (N : ℝ)
        (clampedDiscreteDiffChain πPlus πMinus V N η c₀) t := rfl

/-- At `t = 0`, `polygonalDiffPath_clamped` evaluates to `c₀`. -/
@[grind =] theorem polygonalDiffPath_clamped_zero (πPlus πMinus V : ℝ) (N : ℕ)
    (η : ℕ → ℝ) (c₀ : ℝ) : polygonalDiffPath_clamped πPlus πMinus V N η c₀ 0 = c₀ := by
  simp [polygonalDiffPath_clamped]

/-- Global equality `polygonalDiffPath_clamped = polygonalDiffPath` whenever `discreteDiffChain`
remains in `[-1, 1]` at all discrete steps. -/
theorem polygonalDiffPath_clamped_eq_polygonalDiffPath (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ)
    (c₀ : ℝ) (hmem : ∀ k : ℕ, discreteDiffChain πPlus πMinus V N η c₀ k ∈ Set.Icc (-1 : ℝ) 1) :
    polygonalDiffPath_clamped πPlus πMinus V N η c₀ =
      polygonalDiffPath πPlus πMinus V N η c₀ := by
  ext t
  have hchain : clampedDiscreteDiffChain πPlus πMinus V N η c₀ =
      discreteDiffChain πPlus πMinus V N η c₀ :=
    funext fun k ↦ clampedDiscreteDiffChain_eq_discreteDiffChain πPlus πMinus V N η c₀ k
      (fun j _ ↦ hmem j)
  rw [polygonalDiffPath_clamped_apply, polygonalDiffPath_apply, hchain]

/-- Pathwise discretization bound between `clampedDiscreteDiffChain` step path and
`polygonalDiffPath_clamped`. -/
theorem dist_clampedStep_polygonalDiffPath_clamped_le
    (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ) (c₀ : ℝ) (t : ℝ≥0) :
    dist (clampedDiscreteDiffChain πPlus πMinus V N η c₀ (gridStage N t))
      (polygonalDiffPath_clamped πPlus πMinus V N η c₀ t) ≤
      (1 / (N : ℝ)) * (2 * |V| * (1 + |πPlus|) * (1 + |πMinus|)) +
        (1 / Real.sqrt (N : ℝ)) * |η (gridStage N t)| := by
  have h := ProbabilityTheory.dist_stepPath_polygonalTrajectory_le (Nat.cast_nonneg N)
    (clampedDiscreteDiffChain πPlus πMinus V N η c₀) t
  rw [SkorokhodSpace.stepPath_apply_of_nonneg (Nat.cast_nonneg N), Real.norm_eq_abs,
    clampedDiscreteDiffChain_succ] at h
  simp only [polygonalDiffPath_clamped_apply, gridStage_apply]
  set k := Nat.floor ((N : ℝ) * (t : ℝ))
  set c := clampedDiscreteDiffChain πPlus πMinus V N η c₀ k
  have htri : |c - (1 / (N : ℝ)) * clampedBinaryDrift πPlus πMinus V c +
      (1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V c * η k - c| ≤
      (1 / (N : ℝ)) * |clampedBinaryDrift πPlus πMinus V c| +
        (1 / Real.sqrt (N : ℝ)) * |clampedBinaryDiffCoeff πPlus πMinus V c| * |η k| := by
    rw [show c - (1 / (N : ℝ)) * clampedBinaryDrift πPlus πMinus V c +
        (1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V c * η k - c =
        (1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V c * η k -
        (1 / (N : ℝ)) * clampedBinaryDrift πPlus πMinus V c by ring]
    have h1 := (abs_sub ((1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V c * η k)
      ((1 / (N : ℝ)) * clampedBinaryDrift πPlus πMinus V c)).trans_eq (add_comm _ _)
    simp only [abs_mul, abs_div, abs_one, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N),
      abs_of_nonneg (Real.sqrt_nonneg (N : ℝ))] at h1
    exact h1
  have hb := abs_clampedBinaryDrift_le πPlus πMinus V c
  have hs := abs_clampedBinaryDiffCoeff_le_one πPlus πMinus V c
  have h1 : (1 / (N : ℝ)) * |clampedBinaryDrift πPlus πMinus V c| ≤
      (1 / (N : ℝ)) * (2 * |V| * (1 + |πPlus|) * (1 + |πMinus|)) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have h2 : (1 / Real.sqrt (N : ℝ)) * |clampedBinaryDiffCoeff πPlus πMinus V c| * |η k| ≤
      (1 / Real.sqrt (N : ℝ)) * |η k| := by
    calc (1 / Real.sqrt (N : ℝ)) * |clampedBinaryDiffCoeff πPlus πMinus V c| * |η k|
        ≤ (1 / Real.sqrt (N : ℝ)) * 1 * |η k| := by gcongr
      _ = (1 / Real.sqrt (N : ℝ)) * |η k| := by ring
  linarith

end ClampedChains

/-! ### Path tightness on `C(ℝ≥0, ℝ)` -/

section PathTightness

private lemma memLp_mul_nat_clamped {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} {p : ℕ} (hf : MemLp f ((2 * p : ℕ) : ℝ≥0∞) μ)
    (hg : MemLp g ((2 * p : ℕ) : ℝ≥0∞) μ) : MemLp (fun ω ↦ f ω * g ω) (p : ℝ≥0∞) μ := by
  have : ENNReal.HolderTriple ((2 * p : ℕ) : ℝ≥0∞) ((2 * p : ℕ) : ℝ≥0∞) (p : ℝ≥0∞) := by
    constructor; push_cast
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  exact hf.fun_mul hg

private lemma measurable_clampedChain {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (πPlus πMinus V : ℝ) (N : ℕ) {c₀ : Ω → ℝ}
    (hc₀ : Measurable[ℱ 0] c₀) {η : ℕ → Ω → ℝ} (hη : ∀ j, Measurable[ℱ (j + 1)] (η j)) (k : ℕ) :
    Measurable[ℱ k]
      (fun ω ↦ clampedDiscreteDiffChain πPlus πMinus V N (fun j ↦ η j ω) (c₀ ω) k) := by
  induction k with
  | zero => simpa [clampedDiscreteDiffChain_zero] using hc₀
  | succ k ih =>
    have hk := ih.mono (ℱ.mono (Nat.le_succ k)) le_rfl
    simp_rw [clampedDiscreteDiffChain_succ]
    exact (hk.sub (measurable_const.mul (continuous_clampedBinaryDrift.measurable.comp hk))).add
      ((measurable_const.mul (continuous_clampedBinaryDiffCoeff.measurable.comp hk)).mul (hη k))

private lemma integral_floor_eq_polygonalPath (c : ℝ) (hc : 0 ≤ c) (x : ℕ → ℝ) (u : ℝ≥0) :
    (∫ s in (0 : ℝ)..(c * (u : ℝ)), x ⌊s⌋₊) = polygonalPath c x u := by
  have hint_nat : ∀ m : ℕ, IntervalIntegrable (fun s : ℝ ↦ x ⌊s⌋₊) volume 0 (m : ℝ) ∧
      (∫ s in (0 : ℝ)..(m : ℝ), x ⌊s⌋₊) = ∑ j ∈ Finset.range m, x j := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hab : (m : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
      have hne : ∀ᵐ s ∂volume, s ≠ ((m + 1 : ℕ) : ℝ) := ae_iff.mpr (by simp)
      have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (m : ℝ) ((m + 1 : ℕ) : ℝ) → x ⌊s⌋₊ = x m := by
        filter_upwards [hne] with s hsb hs
        rw [Set.uIoc_of_le hab] at hs
        have hlt : s < (m : ℝ) + 1 := by exact_mod_cast lt_of_le_of_ne hs.2 hsb
        congr 1; exact (Nat.floor_eq_iff ((Nat.cast_nonneg m).trans hs.1.le)).mpr ⟨hs.1.le, hlt⟩
      have hae_symm : ∀ᵐ s ∂volume, s ∈ Set.uIoc (m : ℝ) ((m + 1 : ℕ) : ℝ) → x m = x ⌊s⌋₊ :=
        hae.mono fun s hs hmem ↦ (hs hmem).symm
      have hstep_int :
          IntervalIntegrable (fun s : ℝ ↦ x ⌊s⌋₊) volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
        (intervalIntegrable_const (c := x m)).congr_ae
          ((ae_restrict_iff' measurableSet_uIoc).mpr hae_symm)
      refine ⟨ih.1.trans hstep_int, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hstep_int, ih.2,
        intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
        Finset.sum_range_succ]
      push_cast; ring
  set w : ℝ := c * (u : ℝ)
  have hw_nn : 0 ≤ w := mul_nonneg hc u.coe_nonneg
  set k : ℕ := ⌊w⌋₊
  have hk_le : (k : ℝ) ≤ w := Nat.floor_le hw_nn
  have hw_lt : w < (k : ℝ) + 1 := Nat.lt_floor_add_one w
  obtain ⟨h1, h2⟩ := hint_nat k
  have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (k : ℝ) w → x ⌊s⌋₊ = x k :=
    .of_forall fun s hs ↦ by
      rw [Set.uIoc_of_le hk_le] at hs
      congr 1; exact (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hs.1.le)).mpr
        ⟨hs.1.le, hs.2.trans_lt hw_lt⟩
  have hae_symm : ∀ᵐ s ∂volume, s ∈ Set.uIoc (k : ℝ) w → x k = x ⌊s⌋₊ :=
    hae.mono fun s hs hmem ↦ (hs hmem).symm
  have hstep : IntervalIntegrable (fun s : ℝ ↦ x ⌊s⌋₊) volume (k : ℝ) w :=
    (intervalIntegrable_const (c := x k)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr hae_symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 hstep, h2,
    intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
    polygonalPath_apply_of_nonneg hc]
  dsimp only [w, k]; ring

private lemma intervalIntegrable_floor_nonneg (x : ℕ → ℝ) {w : ℝ} (hw : 0 ≤ w) :
    IntervalIntegrable (fun s : ℝ ↦ x ⌊s⌋₊) volume 0 w := by
  obtain ⟨m, hm⟩ := exists_nat_ge w
  have h_nat : ∀ n : ℕ, IntervalIntegrable (fun s : ℝ ↦ x ⌊s⌋₊) volume 0 (n : ℝ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hab : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
      have hne : ∀ᵐ s ∂volume, s ≠ ((n + 1 : ℕ) : ℝ) := ae_iff.mpr (by simp)
      have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (n : ℝ) ((n + 1 : ℕ) : ℝ) → x n = x ⌊s⌋₊ := by
        filter_upwards [hne] with s hsb hs
        rw [Set.uIoc_of_le hab] at hs
        have hlt : s < (n : ℝ) + 1 := by exact_mod_cast lt_of_le_of_ne hs.2 hsb
        symm; congr 1
        exact (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hs.1.le)).mpr ⟨hs.1.le, hlt⟩
      exact ih.trans ((intervalIntegrable_const (c := x n)).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr hae))
  exact (h_nat m).mono_set (Set.uIcc_subset_uIcc
    (Set.mem_uIcc_of_le le_rfl (hw.trans hm)) (Set.mem_uIcc_of_le hw hm))

private lemma lipschitzWith_polygonalPath_of_forall_abs_le {c M₀ : ℝ} (hc : 0 ≤ c) (hM₀ : 0 ≤ M₀)
    {x : ℕ → ℝ} (hx : ∀ j, |x j| ≤ M₀) :
    LipschitzWith ⟨c * M₀, mul_nonneg hc hM₀⟩ (polygonalPath c x) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.dist_eq, ← integral_floor_eq_polygonalPath c hc x u,
    ← integral_floor_eq_polygonalPath c hc x v,
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_floor_nonneg x (mul_nonneg hc u.coe_nonneg))
      (intervalIntegrable_floor_nonneg x (mul_nonneg hc v.coe_nonneg))]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := c * (v : ℝ))
    (b := c * (u : ℝ)) (f := fun s : ℝ ↦ x ⌊s⌋₊) (C := M₀)
    fun s _ ↦ by rw [Real.norm_eq_abs]; exact hx ⌊s⌋₊
  rw [Real.norm_eq_abs] at hnorm
  change |∫ s in (c * (v : ℝ))..(c * (u : ℝ)), x ⌊s⌋₊| ≤ (c * M₀) * dist u v
  calc |∫ s in (c * (v : ℝ))..(c * (u : ℝ)), x ⌊s⌋₊|
      ≤ M₀ * |c * (u : ℝ) - c * (v : ℝ)| := hnorm
    _ = (c * M₀) * dist u v := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hc, NNReal.dist_eq]; ring

private lemma isTightMeasureSet_polygonalPath_Icc_of_lipschitz
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {r : (n : ℕ) → ℕ → Ω n → ℝ} {c : ℕ → ℝ} {B₀ : ℝ}
    (hc : ∀ n, 0 ≤ c n) (hB₀ : 0 ≤ B₀)
    (hr_meas : ∀ n k, Measurable (r n k))
    (hr_bd : ∀ n k ω, |r n k ω| ≤ B₀ / c n) (M : ℕ) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦
      (P n).map (fun ω ↦ polygonalPathIcc M (c n) (fun k ↦ r n k ω))) := by
  let W (n : ℕ) (ω : Ω n) : C(Set.Icc (0 : ℝ) (M : ℝ), ℝ) :=
    polygonalPathIcc M (c n) (fun k ↦ r n k ω)
  have hW_meas (n : ℕ) : Measurable (W n) :=
    (ContinuousMap.continuous_restrictIccReal M).measurable.comp
      (measurable_polygonalPath (c n) fun k ↦ hr_meas n k)
  rw [isTightMeasureSet_continuousMap_Icc_iff_eval_left_and_modulus (Nat.cast_nonneg M)]
  refine ⟨?_, ?_⟩
  · refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε _ ↦
      ⟨{(0 : ℝ)}, isCompact_singleton, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    dsimp only
    rw [Measure.map_map (continuous_eval_const _).measurable (hW_meas n)]
    have h0 : ((fun γ : C(Set.Icc (0 : ℝ) (M : ℝ), ℝ) ↦
        γ ⟨0, left_mem_Icc.mpr (Nat.cast_nonneg M)⟩) ∘ W n) = fun _ ↦ (0 : ℝ) := by
      ext ω; exact polygonalPathIcc_apply_zero M (c n) _
    simp [h0]
  · intro η hη ε _
    refine ⟨η / (2 * (B₀ + 1)), by positivity, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Measure.map_apply (hW_meas n)
      (measurableSet_le measurable_const (ContinuousMap.measurable_modulusOfContinuity _))]
    have hemp : W n ⁻¹' {γ | η ≤ γ.modulusOfContinuity (η / (2 * (B₀ + 1)))} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun ω hle ↦ ?_
      rw [Set.mem_preimage, Set.mem_ofPred_eq] at hle
      have hlip_full := lipschitzWith_polygonalPath_of_forall_abs_le (hc n)
        (div_nonneg hB₀ (hc n)) (fun k ↦ hr_bd n k ω)
      have hcM : c n * (B₀ / c n) ≤ B₀ := by
        rcases eq_or_lt_of_le (hc n) with hc0 | hcp
        · simp [← hc0, hB₀]
        · rw [mul_div_cancel₀ _ hcp.ne']
      have hlip_icc : LipschitzWith ⟨B₀, hB₀⟩ (W n ω) := by
        refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
        have h1 : dist (W n ω s) (W n ω t) ≤ (c n * (B₀ / c n)) * dist s t :=
          hlip_full.dist_le_mul ⟨s.1, s.2.1⟩ ⟨t.1, t.2.1⟩
        exact h1.trans (mul_le_mul_of_nonneg_right hcM dist_nonneg)
      have hmod : (W n ω).modulusOfContinuity (η / (2 * (B₀ + 1))) ≤
          B₀ * (η / (2 * (B₀ + 1))) :=
        (W n ω).modulusOfContinuity_le_of_lipschitzWith hlip_icc
          (by positivity : 0 ≤ η / (2 * (B₀ + 1)))
      have hb1 : B₀ + 1 ≠ 0 := by linarith
      have hlt : B₀ * (η / (2 * (B₀ + 1))) < η := by
        calc B₀ * (η / (2 * (B₀ + 1)))
            ≤ (B₀ + 1) * (η / (2 * (B₀ + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = η / 2 := by field_simp [hb1]
          _ < η := half_lt_self hη
      linarith
    rw [hemp, measure_empty]; exact bot_le

private lemma isTightMeasureSet_add_of_tight {E : Type*} [TopologicalSpace E] [T2Space E]
    [SecondCountableTopology E] [Add E] [ContinuousAdd E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    {X Y : (n : ℕ) → Ω n → E}
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hTX : IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n)))
    (hTY : IsTightMeasureSet (Set.range fun n ↦ (P n).map (Y n))) :
    IsTightMeasureSet (Set.range fun n ↦ (P n).map (fun ω ↦ X n ω + Y n ω)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hTX hTY ⊢
  intro ε hε
  obtain ⟨K₁, hK₁, hK₁S⟩ := hTX (ε / 2) (ENNReal.div_pos hε.ne' (by norm_num))
  obtain ⟨K₂, hK₂, hK₂S⟩ := hTY (ε / 2) (ENNReal.div_pos hε.ne' (by norm_num))
  let addMap : E × E → E := fun p ↦ p.1 + p.2
  have hadd_cont : Continuous addMap := continuous_fst.add continuous_snd
  have hK_comp : IsCompact (addMap '' (K₁ ×ˢ K₂)) := (hK₁.prod hK₂).image hadd_cont
  refine ⟨addMap '' (K₁ ×ˢ K₂), hK_comp, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hXY_meas : Measurable (fun ω ↦ X n ω + Y n ω) := (hX n).add (hY n)
  rw [Measure.map_apply hXY_meas hK_comp.isClosed.measurableSet.compl]
  have hsub : (fun ω ↦ X n ω + Y n ω) ⁻¹' (addMap '' (K₁ ×ˢ K₂))ᶜ ⊆
      X n ⁻¹' K₁ᶜ ∪ Y n ⁻¹' K₂ᶜ := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not] at hnot
    exact hω ⟨(X n ω, Y n ω), ⟨hnot.1, hnot.2⟩, rfl⟩
  calc P n ((fun ω ↦ X n ω + Y n ω) ⁻¹' (addMap '' (K₁ ×ˢ K₂))ᶜ)
      ≤ P n (X n ⁻¹' K₁ᶜ ∪ Y n ⁻¹' K₂ᶜ) := measure_mono hsub
    _ ≤ P n (X n ⁻¹' K₁ᶜ) + P n (Y n ⁻¹' K₂ᶜ) := measure_union_le _ _
    _ = ((P n).map (X n)) K₁ᶜ + ((P n).map (Y n)) K₂ᶜ := by
        rw [Measure.map_apply (hX n) hK₁.isClosed.measurableSet.compl,
          Measure.map_apply (hY n) hK₂.isClosed.measurableSet.compl]
    _ ≤ ε / 2 + ε / 2 := add_le_add (hK₁S _ ⟨n, rfl⟩) (hK₂S _ ⟨n, rfl⟩)
    _ = ε := ENNReal.add_halves ε

private lemma isTightMeasureSet_const_Icc_of_tight
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    {c₀ : (n : ℕ) → Ω n → ℝ} (hc₀_meas : ∀ n, Measurable (c₀ n))
    (hc₀_tight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (c₀ n))) (M : ℕ) :
    IsTightMeasureSet (Set.range fun n ↦ (P n).map (fun ω ↦
      ContinuousMap.restrictIccReal M (ContinuousMap.const ℝ≥0 (c₀ n ω)))) := by
  let f : ℝ → C(Set.Icc (0 : ℝ) (M : ℝ), ℝ) :=
    fun x ↦ ContinuousMap.restrictIccReal M (ContinuousMap.const ℝ≥0 x)
  have hf_cont : Continuous f :=
    (ContinuousMap.continuous_restrictIccReal M).comp
      (ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hc₀_tight ⊢
  intro ε hε
  obtain ⟨K₀, hK₀, hK₀S⟩ := hc₀_tight ε hε
  refine ⟨f '' K₀, hK₀.image hf_cont, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hcomp_meas : Measurable (fun ω ↦ f (c₀ n ω)) := hf_cont.measurable.comp (hc₀_meas n)
  rw [Measure.map_apply hcomp_meas (hK₀.image hf_cont).isClosed.measurableSet.compl]
  have hsub : (fun ω ↦ f (c₀ n ω)) ⁻¹' (f '' K₀)ᶜ ⊆ c₀ n ⁻¹' K₀ᶜ := fun ω hω hc ↦
    hω ⟨c₀ n ω, hc, rfl⟩
  calc P n ((fun ω ↦ f (c₀ n ω)) ⁻¹' (f '' K₀)ᶜ)
      ≤ P n (c₀ n ⁻¹' K₀ᶜ) := measure_mono hsub
    _ = ((P n).map (c₀ n)) K₀ᶜ :=
        (Measure.map_apply (hc₀_meas n) hK₀.isClosed.measurableSet.compl).symm
    _ ≤ ε := hK₀S _ ⟨n, rfl⟩

private lemma clampedMartInc_memLp_four (πPlus πMinus V : ℝ) {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} {𝒢 : Filtration ℕ mΩ₀} (N k : ℕ) (hN : 1 ≤ N)
    {X : Ω₀ → ℝ} (hX : Measurable[𝒢 k] X)
    {η : Ω₀ → ℝ} (hη4 : MemLp η 4 μ) :
    MemLp (fun ω ↦ (1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω) * η ω)
      (4 : ℕ) μ := by
  have hcoef_sm : StronglyMeasurable (fun ω ↦
      (1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω)) :=
    (measurable_const.mul (continuous_clampedBinaryDiffCoeff.measurable.comp
      (hX.mono (𝒢.le k) le_rfl))).stronglyMeasurable
  refine (hη4.const_mul 1).mono
    (hcoef_sm.aestronglyMeasurable.mul hη4.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, one_mul]
  have hsq_ge : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have h1 : |1 / Real.sqrt (N : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; exact div_le_one_of_le₀ hsq_ge (Real.sqrt_nonneg _)
  have h2 := abs_clampedBinaryDiffCoeff_le_one πPlus πMinus V (X ω)
  have hprod : |(1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω)| ≤ 1 := by
    rw [abs_mul]
    calc |1 / Real.sqrt (N : ℝ)| * |clampedBinaryDiffCoeff πPlus πMinus V (X ω)|
        ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact mul_le_of_le_one_left (abs_nonneg _) hprod

private lemma clampedMartInc_condExp_zero (πPlus πMinus V : ℝ) {Ω₀ : Type*}
    {mΩ₀ : MeasurableSpace Ω₀} {μ : Measure Ω₀} [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ₀}
    (N k : ℕ) (hN : 1 ≤ N) {X : Ω₀ → ℝ} (hX : Measurable[𝒢 k] X)
    {η : Ω₀ → ℝ} (hη_meas : Measurable[𝒢 (k + 1)] η)
    (hη_indep : Indep (MeasurableSpace.comap η inferInstance) (𝒢 k) μ)
    (hη_mean : ∫ ω, η ω ∂μ = 0) (hη4 : MemLp η 4 μ) :
    μ[fun ω ↦ (1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω) * η ω | 𝒢 k]
      =ᵐ[μ] 0 := by
  have hcoef_sm : StronglyMeasurable[𝒢 k] (fun ω ↦
      (1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω)) :=
    (measurable_const.mul (continuous_clampedBinaryDiffCoeff.measurable.comp hX)).stronglyMeasurable
  have hprod_int : Integrable (fun ω ↦
      (1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω) * η ω) μ :=
    (clampedMartInc_memLp_four πPlus πMinus V N k hN hX hη4).integrable (by norm_num)
  have hη_int : Integrable η μ := hη4.integrable (by norm_num)
  have hm1 : MeasurableSpace.comap η inferInstance ≤ mΩ₀ :=
    hη_meas.comap_le.trans (𝒢.le (k + 1))
  have hη_ce : ∀ᵐ ω ∂μ, μ[η | 𝒢 k] ω = 0 := by
    filter_upwards [condExp_indep_eq hm1 (𝒢.le k)
      (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable hη_indep] with ω hω
    exact hω.trans hη_mean
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hcoef_sm hprod_int hη_int, hη_ce] with
    ω hp h0
  have hp' : μ[fun ω' ↦ (1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω') *
      η ω' | 𝒢 k] ω =
      (1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω) * μ[η | 𝒢 k] ω := hp
  change μ[fun ω' ↦ (1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω') *
    η ω' | 𝒢 k] ω = (0 : ℝ)
  rw [hp', h0, mul_zero]

private lemma clampedMartInc_condExp_sq_le (πPlus πMinus V : ℝ) {Ω₀ : Type*}
    {mΩ₀ : MeasurableSpace Ω₀} {μ : Measure Ω₀} [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ₀}
    (N k : ℕ) {X : Ω₀ → ℝ} (hX : Measurable[𝒢 k] X)
    {η : Ω₀ → ℝ} (hη_meas : Measurable[𝒢 (k + 1)] η)
    (hη_indep : Indep (MeasurableSpace.comap η inferInstance) (𝒢 k) μ)
    (hη_var : ∫ ω, η ω ^ 2 ∂μ = 1) (hη4 : MemLp η 4 μ) :
    ∀ᵐ ω ∂μ, (μ[fun ω' ↦
      ((1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω') * η ω') ^ 2 |
      𝒢 k]) ω ≤ 1 / (N : ℝ) := by
  have hcoef_sm : StronglyMeasurable[𝒢 k] (fun ω ↦
      ((1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω)) ^ 2) :=
    ((measurable_const.mul (continuous_clampedBinaryDiffCoeff.measurable.comp
      hX)).pow_const 2).stronglyMeasurable
  have hη2_int : Integrable (fun ω ↦ η ω ^ 2) μ :=
    ((memLp_mul_nat_clamped (p := 2) hη4 hη4).integrable one_le_two).congr
      (.of_forall fun ω ↦ (sq (η ω)).symm)
  have hprod_int : Integrable (fun ω ↦
      ((1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω)) ^ 2 * η ω ^ 2) μ := by
    refine hη2_int.mono' (((hcoef_sm.mono (𝒢.le k)).aestronglyMeasurable).mul
      hη2_int.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    have hsq1 :
        ((1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω)) ^ 2 ≤ 1 := by
      rw [mul_pow, one_div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      have hN1 : (1 / (N : ℝ)) ≤ 1 := by
        rcases Nat.eq_zero_or_pos N with rfl | hN_pos
        · simp
        · exact div_le_one_of_le₀ (by exact_mod_cast hN_pos) (Nat.cast_nonneg N)
      have hσ2 : clampedBinaryDiffCoeff πPlus πMinus V (X ω) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_clampedBinaryDiffCoeff_le_one _ _ _ _)
      calc (1 / (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω) ^ 2
          ≤ 1 * 1 := mul_le_mul hN1 hσ2 (sq_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact mul_le_of_le_one_left (sq_nonneg _) hsq1
  have hm1 : MeasurableSpace.comap η inferInstance ≤ mΩ₀ :=
    hη_meas.comap_le.trans (𝒢.le (k + 1))
  have hη2_ce : μ[fun ω ↦ η ω ^ 2 | 𝒢 k] =ᵐ[μ] fun _ ↦ 1 :=
    (condExp_indep_eq hm1 (𝒢.le k)
      ((measurable_iff_comap_le.mpr le_rfl).pow_const 2).stronglyMeasurable hη_indep).trans
      (.of_forall fun _ ↦ hη_var)
  have hpi : (fun ω ↦
      ((1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω) * η ω) ^ 2) =ᵐ[μ]
      (fun ω ↦ ((1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω)) ^ 2) *
        (fun ω ↦ η ω ^ 2) :=
    .of_forall fun ω ↦ by simp only [Pi.mul_apply]; ring
  filter_upwards [condExp_congr_ae hpi,
    condExp_mul_of_stronglyMeasurable_left hcoef_sm hprod_int hη2_int, hη2_ce] with ω hc hp h2
  rw [hc, hp]; simp only [Pi.mul_apply] at h2 ⊢; rw [h2, mul_one, mul_pow, one_div_pow,
    Real.sq_sqrt (Nat.cast_nonneg N)]
  have hσ2 : clampedBinaryDiffCoeff πPlus πMinus V (X ω) ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_clampedBinaryDiffCoeff_le_one _ _ _ _)
  calc (1 / (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω) ^ 2
      ≤ (1 / (N : ℝ)) * 1 := mul_le_mul_of_nonneg_left hσ2 (by positivity)
    _ = 1 / (N : ℝ) := by ring

private lemma clampedMartInc_integral_pow_four_le (πPlus πMinus V M₄ : ℝ) {Ω₀ : Type*}
    {mΩ₀ : MeasurableSpace Ω₀} {μ : Measure Ω₀} {𝒢 : Filtration ℕ mΩ₀}
    (N k : ℕ) {X : Ω₀ → ℝ} (hX : Measurable[𝒢 k] X)
    {η : Ω₀ → ℝ} (hη_meas : Measurable[𝒢 (k + 1)] η) (hη4 : MemLp η 4 μ)
    (hη_m4 : ∫ ω, η ω ^ 4 ∂μ ≤ M₄) :
    ∫ ω, ((1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω) * η ω) ^ 4 ∂μ ≤
      (M₄ / (N : ℝ)) / (N : ℝ) := by
  have hη4_int : Integrable (fun ω ↦ η ω ^ 4) μ := by
    refine (hη4.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, show |η ω| ^ 4 = (|η ω| ^ 2) ^ 2 by ring, sq_abs]; ring
  have hpt : ∀ ω, ((1 / Real.sqrt (N : ℝ)) *
      clampedBinaryDiffCoeff πPlus πMinus V (X ω) * η ω) ^ 4 ≤
      (1 / (N : ℝ) ^ 2) * η ω ^ 4 := fun ω ↦ by
    have hinv4 : (1 / Real.sqrt (N : ℝ)) ^ 4 = 1 / (N : ℝ) ^ 2 := by
      calc (1 / Real.sqrt (N : ℝ)) ^ 4 = ((1 / Real.sqrt (N : ℝ)) ^ 2) ^ 2 := by ring
        _ = (1 / (N : ℝ)) ^ 2 := by rw [one_div_pow, Real.sq_sqrt (Nat.cast_nonneg N), one_div]
        _ = 1 / (N : ℝ) ^ 2 := by ring
    have hσ4 : clampedBinaryDiffCoeff πPlus πMinus V (X ω) ^ 4 ≤ 1 := by
      rw [show clampedBinaryDiffCoeff πPlus πMinus V (X ω) ^ 4 =
        (|clampedBinaryDiffCoeff πPlus πMinus V (X ω)| ^ 2) ^ 2 by rw [sq_abs]; ring]
      have hsq : |clampedBinaryDiffCoeff πPlus πMinus V (X ω)| ^ 2 ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (abs_clampedBinaryDiffCoeff_le_one _ _ _ _)
      nlinarith [sq_nonneg (|clampedBinaryDiffCoeff πPlus πMinus V (X ω)| ^ 2)]
    have hη4_nn : 0 ≤ η ω ^ 4 := by
      rw [show η ω ^ 4 = (η ω ^ 2) ^ 2 by ring]; exact sq_nonneg _
    calc ((1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω) * η ω) ^ 4
        = (1 / Real.sqrt (N : ℝ)) ^ 4 * clampedBinaryDiffCoeff πPlus πMinus V (X ω) ^ 4 *
            η ω ^ 4 := by ring
      _ ≤ (1 / (N : ℝ) ^ 2) * 1 * η ω ^ 4 := by rw [hinv4]; gcongr
      _ = (1 / (N : ℝ) ^ 2) * η ω ^ 4 := by ring
  have hmart_meas : Measurable (fun ω ↦
      (1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω) * η ω) :=
    (measurable_const.mul (continuous_clampedBinaryDiffCoeff.measurable.comp
      (hX.mono (𝒢.le k) le_rfl))).mul (hη_meas.mono (𝒢.le (k + 1)) le_rfl)
  have hmart4_int : Integrable (fun ω ↦
      ((1 / Real.sqrt (N : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V (X ω) * η ω) ^ 4) μ :=
    (hη4_int.const_mul (1 / (N : ℝ) ^ 2)).mono'
      (hmart_meas.pow_const 4).aestronglyMeasurable (.of_forall fun ω ↦ by
        have hm4_nn : 0 ≤ ((1 / Real.sqrt (N : ℝ)) *
            clampedBinaryDiffCoeff πPlus πMinus V (X ω) * η ω) ^ 4 := by
          rw [show ((1 / Real.sqrt (N : ℝ)) *
            clampedBinaryDiffCoeff πPlus πMinus V (X ω) * η ω) ^ 4 =
            (((1 / Real.sqrt (N : ℝ)) *
              clampedBinaryDiffCoeff πPlus πMinus V (X ω) * η ω) ^ 2) ^ 2 by ring]
          exact sq_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg hm4_nn]; exact hpt ω)
  calc ∫ ω, ((1 / Real.sqrt (N : ℝ)) *
        clampedBinaryDiffCoeff πPlus πMinus V (X ω) * η ω) ^ 4 ∂μ
      ≤ ∫ ω, (1 / (N : ℝ) ^ 2) * η ω ^ 4 ∂μ :=
        integral_mono hmart4_int (hη4_int.const_mul _) hpt
    _ = (1 / (N : ℝ) ^ 2) * ∫ ω, η ω ^ 4 ∂μ := integral_const_mul _ _
    _ ≤ (1 / (N : ℝ) ^ 2) * M₄ := mul_le_mul_of_nonneg_left hη_m4 (by positivity)
    _ = (M₄ / (N : ℝ)) / (N : ℝ) := by ring

private lemma isTightMeasureSet_clampedMartInc_Icc (πPlus πMinus V M₄ : ℝ) (hM₄_nn : 0 ≤ M₄)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (ℱ : (N : ℕ) → Filtration ℕ (mΩ N))
    (c₀ : (N : ℕ) → Ω N → ℝ) (hc₀_meas : ∀ N ≥ 1, Measurable[ℱ N 0] (c₀ N))
    (η : (N : ℕ) → ℕ → Ω N → ℝ)
    (hη_meas : ∀ N ≥ 1, ∀ j, Measurable[ℱ N (j + 1)] (η N j))
    (hη_indep : ∀ N ≥ 1, ∀ k, Indep (MeasurableSpace.comap (η N k) inferInstance) (ℱ N k) (P N))
    (hη_mean : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ∂P N = 0)
    (hη_var : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 2 ∂P N = 1)
    (hη_mem4 : ∀ N ≥ 1, ∀ k, MemLp (η N k) 4 (P N))
    (hη_m4 : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 4 ∂P N ≤ M₄) (M : ℕ) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦
      (P (n + 1)).map (fun ω ↦ polygonalPathIcc M ((n + 1 : ℕ) : ℝ) (fun k ↦
        (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V
          (clampedDiscreteDiffChain πPlus πMinus V (n + 1)
            (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) k) *
          η (n + 1) k ω))) := by
  have hXn_meas (n k : ℕ) : Measurable[ℱ (n + 1) k] (fun ω ↦
      clampedDiscreteDiffChain πPlus πMinus V (n + 1) (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) k) :=
    measurable_clampedChain (ℱ (n + 1)) πPlus πMinus V (n + 1)
      (hc₀_meas (n + 1) (by omega)) (hη_meas (n + 1) (by omega)) k
  have hmart_adapt (n k : ℕ) : StronglyMeasurable[ℱ (n + 1) (k + 1)] (fun ω ↦
      (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V
        (clampedDiscreteDiffChain πPlus πMinus V (n + 1)
          (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) k) *
        η (n + 1) k ω) := by
    have hk1 := (hXn_meas n k).mono ((ℱ (n + 1)).mono (Nat.le_succ k)) le_rfl
    exact ((measurable_const.mul (continuous_clampedBinaryDiffCoeff.measurable.comp hk1)).mul
      (hη_meas (n + 1) (by omega) k)).stronglyMeasurable
  have h_top : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hB_lim : Tendsto (fun n : ℕ ↦ M₄ / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h_top
  exact isTightMeasureSet_polygonalPath_Icc_of_martingale_diff (P := fun n ↦ P (n + 1))
    (ℱ := fun n ↦ ℱ (n + 1))
    (d := fun n k ω ↦ (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V
      (clampedDiscreteDiffChain πPlus πMinus V (n + 1) (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) k) *
      η (n + 1) k ω)
    (c := fun n ↦ ((n + 1 : ℕ) : ℝ)) (B := fun n ↦ M₄ / ((n + 1 : ℕ) : ℝ)) (A := 1) M
    (fun n ↦ by exact_mod_cast Nat.succ_pos n) h_top
    zero_le_one (fun n ↦ div_nonneg hM₄_nn (Nat.cast_nonneg (n + 1))) hB_lim hmart_adapt
    (fun n k _ ↦ clampedMartInc_memLp_four πPlus πMinus V (n + 1) k (Nat.succ_pos n)
      (hXn_meas n k) (hη_mem4 (n + 1) (by omega) k))
    (fun n k _ ↦ clampedMartInc_condExp_zero πPlus πMinus V (n + 1) k (Nat.succ_pos n)
      (hXn_meas n k) (hη_meas (n + 1) (by omega) k) (hη_indep (n + 1) (by omega) k)
      (hη_mean (n + 1) (by omega) k) (hη_mem4 (n + 1) (by omega) k))
    (fun n k _ ↦ clampedMartInc_condExp_sq_le πPlus πMinus V (n + 1) k
      (hXn_meas n k) (hη_meas (n + 1) (by omega) k) (hη_indep (n + 1) (by omega) k)
      (hη_var (n + 1) (by omega) k) (hη_mem4 (n + 1) (by omega) k))
    (fun n k _ ↦ clampedMartInc_integral_pow_four_le πPlus πMinus V M₄ (n + 1) k
      (hXn_meas n k) (hη_meas (n + 1) (by omega) k) (hη_mem4 (n + 1) (by omega) k)
      (hη_m4 (n + 1) (by omega) k))

/-- **Tightness of clamped discrete-continuous DSE polygonal trajectories** on `C(ℝ≥0, ℝ)`
(Theorem 6.1): when initial states form a tight family in `ℝ` and standardized innovations are
independent, zero-mean, unit-variance, and uniformly `L⁴`-bounded, the laws of
`polygonalDiffPath_clamped` form a tight family of probability measures on `C(ℝ≥0, ℝ)`. -/
theorem thm6_1_polygonal_tightness (πPlus πMinus V M₄ : ℝ)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (ℱ : (N : ℕ) → Filtration ℕ (mΩ N))
    (c₀ : (N : ℕ) → Ω N → ℝ)
    (hc₀_meas : ∀ N ≥ 1, Measurable[ℱ N 0] (c₀ N))
    (hc₀_tight : IsTightMeasureSet (Set.range fun n : ℕ ↦ (P (n + 1)).map (c₀ (n + 1))))
    (η : (N : ℕ) → ℕ → Ω N → ℝ)
    (hη_meas : ∀ N ≥ 1, ∀ j, Measurable[ℱ N (j + 1)] (η N j))
    (hη_indep : ∀ N ≥ 1, ∀ k, Indep (MeasurableSpace.comap (η N k) inferInstance) (ℱ N k) (P N))
    (hη_mean : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ∂P N = 0)
    (hη_var : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 2 ∂P N = 1)
    (hη_mem4 : ∀ N ≥ 1, ∀ k, MemLp (η N k) 4 (P N))
    (hη_m4 : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 4 ∂P N ≤ M₄) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦
      (P (n + 1)).map (fun ω ↦
        polygonalDiffPath_clamped πPlus πMinus V (n + 1)
          (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω))) := by
  have hM₄_nn : 0 ≤ M₄ := by
    have h0 : 0 ≤ ∫ ω, η 1 0 ω ^ 4 ∂P 1 := integral_nonneg fun ω ↦ by
      rw [show η 1 0 ω ^ 4 = (η 1 0 ω ^ 2) ^ 2 by ring]; exact sq_nonneg _
    exact h0.trans (hη_m4 1 le_rfl 0)
  refine MeasureTheory.isTightMeasureSet_continuousMap_nnreal_of_restrict_Icc fun M ↦ ?_
  let E := C(Set.Icc (0 : ℝ) (M : ℝ), ℝ)
  have hXn_meas (n k : ℕ) : Measurable[ℱ (n + 1) k] (fun ω ↦
      clampedDiscreteDiffChain πPlus πMinus V (n + 1) (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) k) :=
    measurable_clampedChain (ℱ (n + 1)) πPlus πMinus V (n + 1)
      (hc₀_meas (n + 1) (by omega)) (hη_meas (n + 1) (by omega)) k
  have hdrift_meas (n k : ℕ) : Measurable (fun ω ↦
      -(1 / ((n + 1 : ℕ) : ℝ)) * clampedBinaryDrift πPlus πMinus V
        (clampedDiscreteDiffChain πPlus πMinus V (n + 1)
          (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) k)) :=
    (measurable_const.mul (continuous_clampedBinaryDrift.measurable.comp
      (hXn_meas n k))).mono ((ℱ (n + 1)).le k) le_rfl
  have hmart_meas (n k : ℕ) : Measurable (fun ω ↦
      (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V
        (clampedDiscreteDiffChain πPlus πMinus V (n + 1)
          (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) k) *
        η (n + 1) k ω) := by
    have hk1 := (hXn_meas n k).mono ((ℱ (n + 1)).le k) le_rfl
    have hη1 := (hη_meas (n + 1) (by omega) k).mono ((ℱ (n + 1)).le (k + 1)) le_rfl
    exact (measurable_const.mul (continuous_clampedBinaryDiffCoeff.measurable.comp hk1)).mul hη1
  let Pdrift (n : ℕ) (ω : Ω (n + 1)) : E := polygonalPathIcc M ((n + 1 : ℕ) : ℝ) (fun k ↦
    -(1 / ((n + 1 : ℕ) : ℝ)) * clampedBinaryDrift πPlus πMinus V
      (clampedDiscreteDiffChain πPlus πMinus V (n + 1) (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) k))
  let Pmart (n : ℕ) (ω : Ω (n + 1)) : E := polygonalPathIcc M ((n + 1 : ℕ) : ℝ) (fun k ↦
    (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V
      (clampedDiscreteDiffChain πPlus πMinus V (n + 1) (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) k) *
      η (n + 1) k ω)
  let Pconst (n : ℕ) (ω : Ω (n + 1)) : E :=
    ContinuousMap.restrictIccReal M (ContinuousMap.const ℝ≥0 (c₀ (n + 1) ω))
  have hPdrift_meas (n : ℕ) : Measurable (Pdrift n) :=
    (ContinuousMap.continuous_restrictIccReal M).measurable.comp
      (measurable_polygonalPath ((n + 1 : ℕ) : ℝ) (hdrift_meas n))
  have hPmart_meas (n : ℕ) : Measurable (Pmart n) :=
    (ContinuousMap.continuous_restrictIccReal M).measurable.comp
      (measurable_polygonalPath ((n + 1 : ℕ) : ℝ) (hmart_meas n))
  have hPconst_meas (n : ℕ) : Measurable (Pconst n) :=
    (ContinuousMap.continuous_restrictIccReal M).measurable.comp
      ((ContinuousMap.continuous_of_continuous_uncurry
        (fun x : ℝ ↦ ContinuousMap.const ℝ≥0 x) continuous_fst).measurable.comp
        ((hc₀_meas (n + 1) (by omega)).mono ((ℱ (n + 1)).le 0) le_rfl))
  have hT_drift : IsTightMeasureSet (Set.range fun n ↦ (P (n + 1)).map (Pdrift n)) :=
    isTightMeasureSet_polygonalPath_Icc_of_lipschitz
      (B₀ := 2 * |V| * (1 + |πPlus|) * (1 + |πMinus|))
      (fun n ↦ Nat.cast_nonneg (n + 1)) (by positivity) hdrift_meas (fun n k ω ↦ by
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / ((n + 1 : ℕ) : ℝ)),
          one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (abs_clampedBinaryDrift_le πPlus πMinus V _)
          (Nat.cast_nonneg (n + 1))) M
  have hT_mart : IsTightMeasureSet (Set.range fun n ↦ (P (n + 1)).map (Pmart n)) :=
    isTightMeasureSet_clampedMartInc_Icc πPlus πMinus V M₄ hM₄_nn ℱ c₀ hc₀_meas
      η hη_meas hη_indep hη_mean hη_var hη_mem4 hη_m4 M
  have hT_inc : IsTightMeasureSet
      (Set.range fun n ↦ (P (n + 1)).map (fun ω ↦ Pdrift n ω + Pmart n ω)) :=
    isTightMeasureSet_add_of_tight hPdrift_meas hPmart_meas hT_drift hT_mart
  have hT_const : IsTightMeasureSet (Set.range fun n ↦ (P (n + 1)).map (Pconst n)) :=
    isTightMeasureSet_const_Icc_of_tight
      (fun n ↦ (hc₀_meas (n + 1) (by omega)).mono ((ℱ (n + 1)).le 0) le_rfl) hc₀_tight M
  have hT_tot : IsTightMeasureSet
      (Set.range fun n ↦ (P (n + 1)).map (fun ω ↦ Pconst n ω + (Pdrift n ω + Pmart n ω))) :=
    isTightMeasureSet_add_of_tight hPconst_meas (fun n ↦ (hPdrift_meas n).add (hPmart_meas n))
      hT_const hT_inc
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hT_tot ⊢
  intro ε hε
  obtain ⟨K, hK, hKS⟩ := hT_tot ε hε
  let ψ := (ContinuousMap.homeomorphIccNNRealReal (E := ℝ) M).symm
  refine ⟨ψ '' K, hK.image ψ.continuous, ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  dsimp only
  have hmeas_poly : Measurable (fun ω ↦
      polygonalDiffPath_clamped πPlus πMinus V (n + 1)
        (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω)) := by
    rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
    intro u _
    simp only [polygonalDiffPath_clamped_apply,
      ProbabilityTheory.polygonalTrajectory_apply_of_nonneg (Nat.cast_nonneg (n + 1))]
    have h1 := (hXn_meas n ⌊((n + 1 : ℕ) : ℝ) * (u : ℝ)⌋₊).mono ((ℱ (n + 1)).le _) le_rfl
    have h2 := (hXn_meas n (⌊((n + 1 : ℕ) : ℝ) * (u : ℝ)⌋₊ + 1)).mono ((ℱ (n + 1)).le _) le_rfl
    exact h1.add (measurable_const.mul (h2.sub h1))
  have htot_meas : Measurable (fun ω ↦ Pconst n ω + (Pdrift n ω + Pmart n ω)) :=
    (hPconst_meas n).add ((hPdrift_meas n).add (hPmart_meas n))
  have hpath_eq : (ContinuousMap.restrict (Set.Icc (0 : ℝ≥0) (M : ℝ≥0)) ∘ fun ω ↦
      polygonalDiffPath_clamped πPlus πMinus V (n + 1)
        (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω)) =
      ψ ∘ fun ω ↦ Pconst n ω + (Pdrift n ω + Pmart n ω) := by
    ext ω t
    have hdecomp : (fun k ↦ clampedDiscreteDiffChain πPlus πMinus V (n + 1)
          (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) (k + 1) -
        clampedDiscreteDiffChain πPlus πMinus V (n + 1)
          (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) k) =
        (fun k ↦ -(1 / ((n + 1 : ℕ) : ℝ)) * clampedBinaryDrift πPlus πMinus V
          (clampedDiscreteDiffChain πPlus πMinus V (n + 1)
            (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) k)) +
        (fun k ↦ (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) * clampedBinaryDiffCoeff πPlus πMinus V
          (clampedDiscreteDiffChain πPlus πMinus V (n + 1)
            (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) k) * η (n + 1) k ω) := by
      ext k; dsimp only [Pi.add_apply]; rw [clampedDiscreteDiffChain_succ]; ring
    have hres : ContinuousMap.restrictIccReal M
        (polygonalDiffPath_clamped πPlus πMinus V (n + 1)
          (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω)) =
        Pconst n ω + (Pdrift n ω + Pmart n ω) := by
      ext s
      let t₀ : ℝ≥0 := ⟨s.1, s.2.1⟩
      change polygonalDiffPath_clamped πPlus πMinus V (n + 1)
          (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) t₀ =
        c₀ (n + 1) ω + (Pdrift n ω s + Pmart n ω s)
      rw [polygonalDiffPath_clamped_apply, ProbabilityTheory.polygonalTrajectory_def,
        ContinuousMap.add_apply, ContinuousMap.const_apply, clampedDiscreteDiffChain_zero,
        hdecomp, polygonalPath_add, ContinuousMap.add_apply]
      rfl
    dsimp only [Function.comp_apply, ψ]
    rw [← hres, ← ContinuousMap.homeomorphIccNNRealReal_restrict_eq M]
    exact DFunLike.congr_fun ((ContinuousMap.homeomorphIccNNRealReal (E := ℝ) M).symm_apply_apply
      ((polygonalDiffPath_clamped πPlus πMinus V (n + 1)
        (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω)).restrict (Set.Icc (0 : ℝ≥0) (M : ℝ≥0)))) t
  rw [Measure.map_map (ContinuousMap.continuous_restrict _).measurable hmeas_poly, hpath_eq,
    ← Measure.map_map ψ.continuous.measurable htot_meas,
    Measure.map_apply ψ.continuous.measurable (hK.image ψ.continuous).isClosed.measurableSet.compl]
  have hpre : ψ ⁻¹' (ψ '' K)ᶜ ⊆ Kᶜ := fun x hx hxK ↦ hx ⟨x, hxK, rfl⟩
  exact (measure_mono hpre).trans (hKS _ ⟨n, rfl⟩)

/-- Tightness of clamped discrete-continuous DSE polygonal trajectories when initial states
take values in `[-1, 1]` almost surely. -/
theorem thm6_1_polygonal_tightness_of_mem_Icc (πPlus πMinus V M₄ : ℝ)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (ℱ : (N : ℕ) → Filtration ℕ (mΩ N))
    (c₀ : (N : ℕ) → Ω N → ℝ)
    (hc₀_meas : ∀ N ≥ 1, Measurable[ℱ N 0] (c₀ N))
    (hc₀_mem : ∀ N ≥ 1, ∀ᵐ ω ∂P N, c₀ N ω ∈ Set.Icc (-1 : ℝ) 1)
    (η : (N : ℕ) → ℕ → Ω N → ℝ)
    (hη_meas : ∀ N ≥ 1, ∀ j, Measurable[ℱ N (j + 1)] (η N j))
    (hη_indep : ∀ N ≥ 1, ∀ k, Indep (MeasurableSpace.comap (η N k) inferInstance) (ℱ N k) (P N))
    (hη_mean : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ∂P N = 0)
    (hη_var : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 2 ∂P N = 1)
    (hη_mem4 : ∀ N ≥ 1, ∀ k, MemLp (η N k) 4 (P N))
    (hη_m4 : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 4 ∂P N ≤ M₄) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦
      (P (n + 1)).map (fun ω ↦
        polygonalDiffPath_clamped πPlus πMinus V (n + 1)
          (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω))) := by
  refine thm6_1_polygonal_tightness πPlus πMinus V M₄ ℱ c₀ hc₀_meas ?_ η
    hη_meas hη_indep hη_mean hη_var hη_mem4 hη_m4
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε _
  refine ⟨Set.Icc (-1 : ℝ) 1, isCompact_Icc, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Measure.map_apply ((hc₀_meas (n + 1) (by omega)).mono ((ℱ (n + 1)).le 0) le_rfl)
    isClosed_Icc.measurableSet.compl]
  have hzero : P (n + 1) (c₀ (n + 1) ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ) = 0 :=
    ae_iff.mp (hc₀_mem (n + 1) (by omega))
  rw [hzero]; exact bot_le

/-- Tightness of unclamped discrete-continuous DSE polygonal trajectories when `discreteDiffChain`
remains in `[-1, 1]` almost surely for every `N ≥ 1`. -/
theorem thm6_1_unclamped_polygonal_tightness (πPlus πMinus V M₄ : ℝ)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (ℱ : (N : ℕ) → Filtration ℕ (mΩ N))
    (c₀ : (N : ℕ) → Ω N → ℝ)
    (hc₀_meas : ∀ N ≥ 1, Measurable[ℱ N 0] (c₀ N))
    (η : (N : ℕ) → ℕ → Ω N → ℝ)
    (hη_meas : ∀ N ≥ 1, ∀ j, Measurable[ℱ N (j + 1)] (η N j))
    (hη_indep : ∀ N ≥ 1, ∀ k, Indep (MeasurableSpace.comap (η N k) inferInstance) (ℱ N k) (P N))
    (hη_mean : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ∂P N = 0)
    (hη_var : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 2 ∂P N = 1)
    (hη_mem4 : ∀ N ≥ 1, ∀ k, MemLp (η N k) 4 (P N))
    (hη_m4 : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 4 ∂P N ≤ M₄)
    (hmem : ∀ N ≥ 1, ∀ᵐ ω ∂P N, ∀ k : ℕ,
      discreteDiffChain πPlus πMinus V N (fun j ↦ η N j ω) (c₀ N ω) k ∈ Set.Icc (-1 : ℝ) 1) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦
      (P (n + 1)).map (fun ω ↦
        polygonalDiffPath πPlus πMinus V (n + 1) (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω))) := by
  have hc₀_mem : ∀ N ≥ 1, ∀ᵐ ω ∂P N, c₀ N ω ∈ Set.Icc (-1 : ℝ) 1 := fun N hN ↦
    (hmem N hN).mono fun ω hω ↦ by simpa [discreteDiffChain_zero] using hω 0
  have htight := thm6_1_polygonal_tightness_of_mem_Icc πPlus πMinus V M₄ ℱ c₀ hc₀_meas hc₀_mem
    η hη_meas hη_indep hη_mean hη_var hη_mem4 hη_m4
  have heq : (Set.range fun n : ℕ ↦ (P (n + 1)).map (fun ω ↦
      polygonalDiffPath πPlus πMinus V (n + 1) (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω))) =
      Set.range fun n : ℕ ↦ (P (n + 1)).map (fun ω ↦
        polygonalDiffPath_clamped πPlus πMinus V (n + 1)
          (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω)) := by
    ext ν; simp only [Set.mem_range]
    constructor <;> rintro ⟨n, rfl⟩ <;> refine ⟨n, Measure.map_congr ?_⟩
    · filter_upwards [hmem (n + 1) (by omega)] with ω hω
      exact polygonalDiffPath_clamped_eq_polygonalDiffPath πPlus πMinus V (n + 1)
        (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) hω
    · filter_upwards [hmem (n + 1) (by omega)] with ω hω
      exact (polygonalDiffPath_clamped_eq_polygonalDiffPath πPlus πMinus V (n + 1)
        (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) hω).symm
  rwa [heq]

end PathTightness

end Papers.arxiv_2008_03571
