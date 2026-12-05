module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arlene K. H. Kim, Adityanand Guntuboyina,
   "Minimax bounds for estimating multivariate Gaussian location mixtures", arXiv:2012.00444,
   https://arxiv.org/abs/2012.00444. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00444.MomentGrid

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gaussian Divergence Identities and Perturbed Moment Lattice Spacing

Closed-form Gaussian Hellinger affinity and $\chi^2$ ratio integrals, together with the widened
lattice spacing `momentLBSpacing`, coordinates `momentLBCoord` / `momentLBPt`, unnormalized weights
`momentLBUnnormWeight`, normalization constant `momentLBNormConst`, atom lower bound `(2 n)⁻¹`, and
recursive tail sum `momentLBInnerSum` for Theorem 2.3, following Kim and Guntuboyina (*Minimax
bounds for estimating multivariate Gaussian location mixtures*, `arXiv:2012.00444v1`).

## Main declarations

- `Papers.«arxiv-2012.00444».integral_sqrt_mvNormalDensity_mul` and
  `Papers.«arxiv-2012.00444».integral_mvNormalDensity_sq_div`: exact Hellinger affinity and $\chi^2$
  ratio integrals between shifted multivariate standard Gaussian densities.
- `Papers.«arxiv-2012.00444».momentLBSpacing`, `Papers.«arxiv-2012.00444».momentLBPt`,
  `Papers.«arxiv-2012.00444».momentLBUnnormWeight`,
  `Papers.«arxiv-2012.00444».momentLBNormConst`, and
  `Papers.«arxiv-2012.00444».momentLBAtom_lb`: perturbed moment-grid geometry and atom lower
  bound `((n : ℝ) * 2)⁻¹ < momentLBNormConst d n p * momentLBUnnormWeight d n p ℓ`.
- `Papers.«arxiv-2012.00444».momentLBInnerSum_le`: inductive multidimensional tail bound.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.00444v1`):
- Section 3.4 (lines 1148–1230): Gaussian divergence integrals, lattice spacing, atom lower bound,
  and recursive tail bound.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2012_00444

/-! ### 1. Gaussian Hellinger Affinity and Chi-Squared Ratio Integrals -/

section GaussianDivergences

private lemma mvNormalDensity_sqrt_mul_eq (d : ℕ) (μ ν x : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt (mvNormalDensity d (x - μ) * mvNormalDensity d (x - ν)) =
      Real.exp (-‖μ - ν‖ ^ 2 / 8) * mvNormalDensity d (x - (1 / 2 : ℝ) • (μ + ν)) := by
  rw [mvNormalDensity_eq_exp, mvNormalDensity_eq_exp, mvNormalDensity_eq_exp]
  set A : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ d
  have hA_nn : 0 ≤ A := by positivity
  have hsq : A * Real.exp (-‖x - μ‖ ^ 2 / 2) * (A * Real.exp (-‖x - ν‖ ^ 2 / 2)) =
      (A * Real.exp (-(‖x - μ‖ ^ 2 + ‖x - ν‖ ^ 2) / 4)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    calc A * Real.exp (-‖x - μ‖ ^ 2 / 2) * (A * Real.exp (-‖x - ν‖ ^ 2 / 2))
        = A ^ 2 * (Real.exp (-‖x - μ‖ ^ 2 / 2) * Real.exp (-‖x - ν‖ ^ 2 / 2)) := by ring
      _ = A ^ 2 * Real.exp ((2 : ℕ) * (-(‖x - μ‖ ^ 2 + ‖x - ν‖ ^ 2) / 4)) := by
          rw [← Real.exp_add]
          congr 2
          push_cast
          ring
  rw [hsq, Real.sqrt_sq (mul_nonneg hA_nn (Real.exp_nonneg _))]
  have hexp_eq : -(‖x - μ‖ ^ 2 + ‖x - ν‖ ^ 2) / 4 =
      -‖μ - ν‖ ^ 2 / 8 + -‖x - (1 / 2 : ℝ) • (μ + ν)‖ ^ 2 / 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    rw [show -(∑ i : Fin d, (x i - μ i) ^ 2 + ∑ i : Fin d, (x i - ν i) ^ 2) / 4 =
        (-1 / 4 : ℝ) * ∑ i : Fin d, (x i - μ i) ^ 2 +
          (-1 / 4 : ℝ) * ∑ i : Fin d, (x i - ν i) ^ 2 by ring,
      show -(∑ i : Fin d, (μ i - ν i) ^ 2) / 8 +
          -(∑ i : Fin d, (x i - 1 / 2 * (μ i + ν i)) ^ 2) / 2 =
        (-1 / 8 : ℝ) * ∑ i : Fin d, (μ i - ν i) ^ 2 +
          (-1 / 2 : ℝ) * ∑ i : Fin d, (x i - 1 / 2 * (μ i + ν i)) ^ 2 by ring,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  calc A * Real.exp (-(‖x - μ‖ ^ 2 + ‖x - ν‖ ^ 2) / 4)
      = A * Real.exp (-‖μ - ν‖ ^ 2 / 8 + -‖x - (1 / 2 : ℝ) • (μ + ν)‖ ^ 2 / 2) := by
        rw [hexp_eq]
    _ = Real.exp (-‖μ - ν‖ ^ 2 / 8) *
          (A * Real.exp (-‖x - (1 / 2 : ℝ) • (μ + ν)‖ ^ 2 / 2)) := by
        rw [Real.exp_add]
        ring

lemma integrable_sqrt_mvNormalDensity_mul (d : ℕ) (μ ν : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (mvNormalDensity d (x - μ) * mvNormalDensity d (x - ν))) volume := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (mvNormalDensity d (x - μ) * mvNormalDensity d (x - ν))) =
      fun x ↦ Real.exp (-‖μ - ν‖ ^ 2 / 8) * mvNormalDensity d (x - (1 / 2 : ℝ) • (μ + ν)) :=
    funext fun x ↦ mvNormalDensity_sqrt_mul_eq d μ ν x
  rw [heq]
  exact ((integrable_mvNormalDensity d).comp_sub_right _).const_mul _

lemma integral_sqrt_mvNormalDensity_mul (d : ℕ) (μ ν : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d),
      Real.sqrt (mvNormalDensity d (x - μ) * mvNormalDensity d (x - ν)) =
        Real.exp (-‖μ - ν‖ ^ 2 / 8) := by
  simp_rw [mvNormalDensity_sqrt_mul_eq]
  rw [integral_const_mul, integral_sub_right_eq_self, integral_mvNormalDensity_eq_one, mul_one]

private lemma mvNormalDensity_sq_div_eq (d : ℕ) (μ ν x : EuclideanSpace ℝ (Fin d)) :
    mvNormalDensity d (x - ν) ^ 2 / mvNormalDensity d (x - μ) =
      Real.exp (‖μ - ν‖ ^ 2) * mvNormalDensity d (x - ((2 : ℝ) • ν - μ)) := by
  rw [mvNormalDensity_eq_exp, mvNormalDensity_eq_exp, mvNormalDensity_eq_exp]
  set A : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ d
  have hA_ne : A ≠ 0 := by positivity
  have hexp_ne : Real.exp (-‖x - μ‖ ^ 2 / 2) ≠ 0 := Real.exp_ne_zero _
  have hexp_eq : (2 : ℝ) * (-‖x - ν‖ ^ 2 / 2) - -‖x - μ‖ ^ 2 / 2 =
      ‖μ - ν‖ ^ 2 + -‖x - ((2 : ℝ) • ν - μ)‖ ^ 2 / 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show (2 : ℝ) * (-(∑ i : Fin d, (x i - ν i) ^ 2) / 2) -
          -(∑ i : Fin d, (x i - μ i) ^ 2) / 2 =
        (-1 : ℝ) * ∑ i : Fin d, (x i - ν i) ^ 2 +
          (1 / 2 : ℝ) * ∑ i : Fin d, (x i - μ i) ^ 2 by ring,
      show ∑ i : Fin d, (μ i - ν i) ^ 2 +
          -(∑ i : Fin d, (x i - (2 * ν i - μ i)) ^ 2) / 2 =
        (1 : ℝ) * ∑ i : Fin d, (μ i - ν i) ^ 2 +
          (-1 / 2 : ℝ) * ∑ i : Fin d, (x i - (2 * ν i - μ i)) ^ 2 by ring,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  calc (A * Real.exp (-‖x - ν‖ ^ 2 / 2)) ^ 2 / (A * Real.exp (-‖x - μ‖ ^ 2 / 2))
      = A * (Real.exp (-‖x - ν‖ ^ 2 / 2) ^ 2 / Real.exp (-‖x - μ‖ ^ 2 / 2)) := by
        field_simp [hA_ne, hexp_ne]
    _ = A * Real.exp ((2 : ℝ) * (-‖x - ν‖ ^ 2 / 2) - -‖x - μ‖ ^ 2 / 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_sub]
        push_cast
        rfl
    _ = A * Real.exp (‖μ - ν‖ ^ 2 + -‖x - ((2 : ℝ) • ν - μ)‖ ^ 2 / 2) := by
        rw [hexp_eq]
    _ = Real.exp (‖μ - ν‖ ^ 2) * (A * Real.exp (-‖x - ((2 : ℝ) • ν - μ)‖ ^ 2 / 2)) := by
        rw [Real.exp_add]
        ring

lemma integrable_mvNormalDensity_sq_div (d : ℕ) (μ ν : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        mvNormalDensity d (x - ν) ^ 2 / mvNormalDensity d (x - μ)) volume := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      mvNormalDensity d (x - ν) ^ 2 / mvNormalDensity d (x - μ)) =
      fun x ↦ Real.exp (‖μ - ν‖ ^ 2) * mvNormalDensity d (x - ((2 : ℝ) • ν - μ)) :=
    funext fun x ↦ mvNormalDensity_sq_div_eq d μ ν x
  rw [heq]
  exact ((integrable_mvNormalDensity d).comp_sub_right _).const_mul _

lemma integral_mvNormalDensity_sq_div (d : ℕ) (μ ν : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d),
      mvNormalDensity d (x - ν) ^ 2 / mvNormalDensity d (x - μ) =
        Real.exp (‖μ - ν‖ ^ 2) := by
  simp_rw [mvNormalDensity_sq_div_eq]
  rw [integral_const_mul, integral_sub_right_eq_self, integral_mvNormalDensity_eq_one, mul_one]

end GaussianDivergences

/-! ### 2. Perturbed Moment Lattice Spacing, Weights, and Recursive Tail Bound -/

section MomentLatticeGeometry

/-- Widened lattice scale factor `√(8 * (2d / (p + d) + 2))` for lattice separation. -/
noncomputable def momentLBScale (d : ℕ) (p : ℝ) : ℝ :=
  Real.sqrt (8 * (2 * (d : ℝ) / (p + d) + 2))

lemma momentLBScale_def (d : ℕ) (p : ℝ) :
    momentLBScale d p = Real.sqrt (8 * (2 * (d : ℝ) / (p + d) + 2)) := by rfl

lemma two_le_momentLBScale (d : ℕ) {p : ℝ} (hp : 0 < p) : 2 ≤ momentLBScale d p := by
  rw [momentLBScale_def]
  have hdiv : 0 ≤ 2 * (d : ℝ) / (p + d) := by positivity
  calc (2 : ℝ) = Real.sqrt (2 ^ (2 : ℕ)) := (Real.sqrt_sq zero_le_two).symm
    _ ≤ Real.sqrt (8 * (2 * (d : ℝ) / (p + d) + 2)) := Real.sqrt_le_sqrt (by norm_num; linarith)

lemma momentLBScale_pos (d : ℕ) {p : ℝ} (hp : 0 < p) : 0 < momentLBScale d p :=
  lt_of_lt_of_le (by norm_num) (two_le_momentLBScale d hp)

lemma momentLBScale_le_sqrt_32 (d : ℕ) {p : ℝ} (hp : 0 < p) :
    momentLBScale d p ≤ Real.sqrt 32 := by
  rw [momentLBScale_def]
  refine Real.sqrt_le_sqrt ?_
  have hdiv : (d : ℝ) / (p + d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hmul : 2 * (d : ℝ) / (p + d) ≤ 2 := by
    calc 2 * (d : ℝ) / (p + d) = 2 * ((d : ℝ) / (p + d)) := by ring
      _ ≤ 2 * 1 := by linarith
      _ = 2 := by ring
  linarith

private lemma momentGridC_le_momentLBScale (d : ℕ) (p : ℝ) :
    momentGridC d p ≤ momentLBScale d p := by
  rw [momentGridC_def, momentLBScale_def]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Widened lattice spacing parameter `M' = momentLBScale d p * √(log n)`. -/
noncomputable def momentLBSpacing (d n : ℕ) (p : ℝ) : ℝ :=
  momentLBScale d p * Real.sqrt (Real.log n)

lemma momentLBSpacing_def (d n : ℕ) (p : ℝ) :
    momentLBSpacing d n p = momentLBScale d p * Real.sqrt (Real.log n) := by rfl

lemma momentGridM_le_momentLBSpacing (d n : ℕ) (p : ℝ) :
    momentGridM d n p ≤ momentLBSpacing d n p := by
  rw [momentGridM_def, momentLBSpacing_def]
  exact mul_le_mul_of_nonneg_right (momentGridC_le_momentLBScale d p) (Real.sqrt_nonneg _)

lemma two_le_momentLBSpacing (d : ℕ) {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp : 0 < p) :
    2 ≤ momentLBSpacing d n p :=
  (two_le_momentGridM d hn hp).trans (momentGridM_le_momentLBSpacing d n p)

/-- 1D widened lattice coordinate `1 + l * M' * log ((l + 1) * e)`. -/
noncomputable def momentLBCoord (d n : ℕ) (p : ℝ) (l : ℕ) : ℝ :=
  1 + (l : ℝ) * momentLBSpacing d n p * Real.log (((l : ℝ) + 1) * Real.exp 1)

lemma momentLBCoord_def (d n : ℕ) (p : ℝ) (l : ℕ) :
    momentLBCoord d n p l =
      1 + (l : ℝ) * momentLBSpacing d n p * Real.log (((l : ℝ) + 1) * Real.exp 1) := by rfl

@[simp]
lemma momentLBCoord_zero (d n : ℕ) (p : ℝ) : momentLBCoord d n p 0 = 1 := by
  simp [momentLBCoord]

private lemma one_le_log_succ_exp (l : ℕ) :
    1 ≤ Real.log (((l : ℝ) + 1) * Real.exp 1) := by
  have hl : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (((l : ℝ) + 1) * Real.exp 1) :=
        Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_pos 1])

lemma one_le_momentLBCoord (d n : ℕ) (p : ℝ) (l : ℕ) :
    1 ≤ momentLBCoord d n p l := by
  rw [momentLBCoord_def, momentLBSpacing_def]
  have h1 : 0 ≤ momentLBScale d p * Real.sqrt (Real.log n) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h2 := one_le_log_succ_exp l
  have h3 : 0 ≤ (l : ℝ) * (momentLBScale d p * Real.sqrt (Real.log n)) *
      Real.log (((l : ℝ) + 1) * Real.exp 1) := by positivity
  linarith

lemma momentGridCoord_le_momentLBCoord (d n : ℕ) (p : ℝ) (l : ℕ) :
    momentGridCoord d n p l ≤ momentLBCoord d n p l := by
  rw [momentGridCoord_def, momentLBCoord_def]
  have hlog : 0 ≤ Real.log (((l : ℝ) + 1) * Real.exp 1) :=
    le_trans zero_le_one (one_le_log_succ_exp l)
  have h1 := mul_le_mul_of_nonneg_left (momentGridM_le_momentLBSpacing d n p)
    (Nat.cast_nonneg (α := ℝ) l)
  have h2 := mul_le_mul_of_nonneg_right h1 hlog
  linarith

private lemma momentLBSpacing_le_coord_sub {d n : ℕ} {p : ℝ} (hM : 0 < momentLBSpacing d n p)
    {a b : ℕ} (hab : a < b) :
    momentLBSpacing d n p ≤ momentLBCoord d n p b - momentLBCoord d n p a := by
  rw [momentLBCoord_def, momentLBCoord_def]
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hab1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
  have hlog_b : 1 ≤ Real.log (((b : ℝ) + 1) * Real.exp 1) := one_le_log_succ_exp b
  have hlog_le : Real.log (((a : ℝ) + 1) * Real.exp 1) ≤
      Real.log (((b : ℝ) + 1) * Real.exp 1) :=
    Real.log_le_log (by positivity) (by nlinarith [Real.exp_pos 1])
  have h1 := mul_le_mul_of_nonneg_left hlog_le ha0
  have h2 := mul_le_mul_of_nonneg_right hab1 (le_trans zero_le_one hlog_b)
  have h3 : (1 : ℝ) ≤ (b : ℝ) * Real.log (((b : ℝ) + 1) * Real.exp 1) -
      (a : ℝ) * Real.log (((a : ℝ) + 1) * Real.exp 1) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hM.le
  linarith

/-- Widened lattice point in `EuclideanSpace ℝ (Fin d)` at multi-index `ℓ`. -/
noncomputable def momentLBPt (d n : ℕ) (p : ℝ)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ momentLBCoord d n p (ℓ i)

lemma momentLBPt_apply (d n : ℕ) (p : ℝ)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) (i : Fin d) :
    momentLBPt d n p ℓ i = momentLBCoord d n p (ℓ i) := by rfl

lemma one_le_momentLBPt (d n : ℕ) (p : ℝ)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) (i : Fin d) :
    1 ≤ momentLBPt d n p ℓ i :=
  one_le_momentLBCoord d n p (ℓ i)

lemma momentLBSpacing_le_norm_sub_momentLBPt {d n : ℕ} {p : ℝ}
    (hM : 0 < momentLBSpacing d n p)
    {ℓ₁ ℓ₂ : Fin d → Fin (momentGridK0 d n p)} (hne : ℓ₁ ≠ ℓ₂) :
    momentLBSpacing d n p ≤ ‖momentLBPt d n p ℓ₁ - momentLBPt d n p ℓ₂‖ := by
  have hex : ∃ i : Fin d, ℓ₁ i ≠ ℓ₂ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hcoord : momentLBSpacing d n p ≤ |momentLBPt d n p ℓ₁ i - momentLBPt d n p ℓ₂ i| := by
    rw [momentLBPt_apply, momentLBPt_apply]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
    · have hsub := momentLBSpacing_le_coord_sub hM hlt
      rw [abs_sub_comm, abs_of_nonneg (le_trans hM.le hsub)]
      exact hsub
    · have hsub := momentLBSpacing_le_coord_sub hM hgt
      rw [abs_of_nonneg (le_trans hM.le hsub)]
      exact hsub
  calc momentLBSpacing d n p
      ≤ |momentLBPt d n p ℓ₁ i - momentLBPt d n p ℓ₂ i| := hcoord
    _ = ‖(momentLBPt d n p ℓ₁ - momentLBPt d n p ℓ₂) i‖ := by simp [Real.norm_eq_abs]
    _ ≤ ‖momentLBPt d n p ℓ₁ - momentLBPt d n p ℓ₂‖ :=
        PiLp.norm_apply_le (momentLBPt d n p ℓ₁ - momentLBPt d n p ℓ₂) i

/-- Unnormalized Pareto-type lattice weight `(1 + ∑ i, (momentLBPt d n p ℓ i - 1))^{-(p + d)}`. -/
noncomputable def momentLBUnnormWeight (d n : ℕ) (p : ℝ)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) : ℝ :=
  (1 + ∑ i : Fin d, (momentLBPt d n p ℓ i - 1)) ^ (-(p + d))

lemma momentLBUnnormWeight_def (d n : ℕ) (p : ℝ)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    momentLBUnnormWeight d n p ℓ =
      (1 + ∑ i : Fin d, (momentLBPt d n p ℓ i - 1)) ^ (-(p + d)) := by rfl

private lemma one_le_momentLBBase (d n : ℕ) (p : ℝ)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    1 ≤ 1 + ∑ i : Fin d, (momentLBPt d n p ℓ i - 1) := by
  have hsum : 0 ≤ ∑ i : Fin d, (momentLBPt d n p ℓ i - 1) :=
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (one_le_momentLBPt d n p ℓ i)
  linarith

lemma momentLBUnnormWeight_pos (d n : ℕ) (p : ℝ)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    0 < momentLBUnnormWeight d n p ℓ := by
  rw [momentLBUnnormWeight_def]
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_momentLBBase d n p ℓ)) _

private lemma momentLBUnnormWeight_zero (d n : ℕ) (p : ℝ) (hk0 : 0 < momentGridK0 d n p) :
    momentLBUnnormWeight d n p (fun _ : Fin d ↦ (⟨0, hk0⟩ : Fin (momentGridK0 d n p))) = 1 := by
  simp [momentLBUnnormWeight, momentLBPt_apply]

private lemma momentLBUnnormWeight_le_momentGridWeight (d n : ℕ) {p : ℝ} (hp : 0 < p)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    momentLBUnnormWeight d n p ℓ ≤ momentGridWeight d n p ℓ := by
  rw [momentGridWeight_def, momentLBUnnormWeight_def]
  have hbase_le : 1 + ∑ i : Fin d, (momentGridPt d n p ℓ i - 1) ≤
      1 + ∑ i : Fin d, (momentLBPt d n p ℓ i - 1) := by
    refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) 1
    simpa [momentLBPt_apply, momentGridPt_def] using momentGridCoord_le_momentLBCoord d n p (ℓ i)
  have hpos : 0 < 1 + ∑ i : Fin d, (momentGridPt d n p ℓ i - 1) := by
    have hsum : 0 ≤ ∑ i : Fin d, (momentGridPt d n p ℓ i - 1) :=
      Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (one_le_momentGridPt d n p ℓ i)
    linarith
  exact Real.rpow_le_rpow_of_nonpos hpos hbase_le (neg_nonpos.mpr (by positivity))

/-- Normalizing constant `(∑ ℓ, momentLBUnnormWeight d n p ℓ)⁻¹` for the widened lattice. -/
noncomputable def momentLBNormConst (d n : ℕ) (p : ℝ) : ℝ :=
  (∑ ℓ : Fin d → Fin (momentGridK0 d n p), momentLBUnnormWeight d n p ℓ)⁻¹

lemma momentLBNormConst_def (d n : ℕ) (p : ℝ) :
    momentLBNormConst d n p =
      (∑ ℓ : Fin d → Fin (momentGridK0 d n p), momentLBUnnormWeight d n p ℓ)⁻¹ := by rfl

lemma one_le_sum_momentLBUnnormWeight (d n : ℕ) (p : ℝ) (hk0 : 1 ≤ momentGridK0 d n p) :
    1 ≤ ∑ ℓ : Fin d → Fin (momentGridK0 d n p), momentLBUnnormWeight d n p ℓ := by
  let ℓ₀ : Fin d → Fin (momentGridK0 d n p) := fun _ ↦ ⟨0, hk0⟩
  calc (1 : ℝ) = momentLBUnnormWeight d n p ℓ₀ := (momentLBUnnormWeight_zero d n p hk0).symm
    _ ≤ ∑ ℓ : Fin d → Fin (momentGridK0 d n p), momentLBUnnormWeight d n p ℓ :=
        Finset.single_le_sum (fun ℓ _ ↦ (momentLBUnnormWeight_pos d n p ℓ).le)
          (Finset.mem_univ ℓ₀)

lemma momentLBNormConst_pos (d n : ℕ) (p : ℝ) (hk0 : 1 ≤ momentGridK0 d n p) :
    0 < momentLBNormConst d n p := by
  rw [momentLBNormConst_def]
  exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_sum_momentLBUnnormWeight d n p hk0))

lemma momentLBNormConst_le_one (d n : ℕ) (p : ℝ) (hk0 : 1 ≤ momentGridK0 d n p) :
    momentLBNormConst d n p ≤ 1 := by
  rw [momentLBNormConst_def]
  exact inv_le_one_of_one_le₀ (one_le_sum_momentLBUnnormWeight d n p hk0)

lemma half_lt_momentLBNormConst (d n : ℕ) {p : ℝ} (hp : 0 < p)
    (hk0 : 1 ≤ momentGridK0 d n p) (hM : 0 < momentGridM d n p)
    (hMp : (2 : ℝ) ^ d ≤ momentGridM d n p * p) :
    1 / 2 < momentLBNormConst d n p := by
  have hsum_le :
      ∑ ℓ : Fin d → Fin (momentGridK0 d n p), momentLBUnnormWeight d n p ℓ ≤
      ∑ ℓ : Fin d → Fin (momentGridK0 d n p), momentGridWeight d n p ℓ :=
    Finset.sum_le_sum fun ℓ _ ↦ momentLBUnnormWeight_le_momentGridWeight d n hp ℓ
  have hsum_pos : 0 < ∑ ℓ : Fin d → Fin (momentGridK0 d n p), momentLBUnnormWeight d n p ℓ :=
    lt_of_lt_of_le zero_lt_one (one_le_sum_momentLBUnnormWeight d n p hk0)
  have hconst_ge : momentGridNormConst d n p ≤ momentLBNormConst d n p := by
    rw [momentGridNormConst_def, momentLBNormConst_def]
    exact inv_anti₀ hsum_pos hsum_le
  exact lt_of_lt_of_le (half_lt_momentGridNormConst d n hp hk0 hM hMp) hconst_ge

lemma momentLBAtom_lb {d n : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p)
    (hn : 3 ≤ n) (hk0 : 1 ≤ momentGridK0 d n p)
    (hC : 1 / 2 < momentLBNormConst d n p)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    ((n : ℝ) * 2)⁻¹ < momentLBNormConst d n p * momentLBUnnormWeight d n p ℓ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpd_pos : 0 < p + (d : ℝ) := by positivity
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hexp : Real.exp 1 ≤ (n : ℝ) :=
      (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hn3
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlogn_ge1
  have hM_ge2 : 2 ≤ momentLBSpacing d n p := two_le_momentLBSpacing d hn hp
  have hk0_ge1 : (1 : ℝ) ≤ (momentGridK0 d n p : ℝ) := by exact_mod_cast hk0
  have hlog_k0e_ge1 : 1 ≤ Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) :=
          Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_pos 1])
  have hlog_k0e_le : Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) ≤
      (1 / (p + (d : ℝ))) * Real.log (n : ℝ) := by
    have h40e : Real.sqrt 40⁻¹ * Real.exp 1 ≤ 1 := by
      have he_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hsqrt40 : (3 : ℝ) ≤ Real.sqrt 40 := by
        calc (3 : ℝ) = Real.sqrt (3 ^ (2 : ℕ)) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt 40 := Real.sqrt_le_sqrt (by norm_num)
      have hinv : Real.sqrt 40⁻¹ ≤ (3 : ℝ)⁻¹ := by
        rw [Real.sqrt_inv]; exact inv_anti₀ (by norm_num) hsqrt40
      nlinarith [Real.exp_pos 1]
    have hlog_neg : (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlogn_ge1 (by norm_num)
    have hprod_le : (momentGridK0 d n p : ℝ) * Real.exp 1 ≤ (n : ℝ) ^ (1 / (p + (d : ℝ))) := by
      calc (momentGridK0 d n p : ℝ) * Real.exp 1
          ≤ (Real.sqrt 40⁻¹ * (n : ℝ) ^ (1 / (p + d)) *
              (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) * Real.exp 1 :=
            mul_le_mul_of_nonneg_right (momentGridK0_le d n p) (Real.exp_pos 1).le
        _ = (Real.sqrt 40⁻¹ * Real.exp 1) * (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) *
              (n : ℝ) ^ (1 / (p + (d : ℝ))) := by ring
        _ ≤ 1 * 1 * (n : ℝ) ^ (1 / (p + (d : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h40e hlog_neg (by positivity) zero_le_one) (by positivity)
        _ = (n : ℝ) ^ (1 / (p + (d : ℝ))) := by ring
    calc Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1)
        ≤ Real.log ((n : ℝ) ^ (1 / (p + (d : ℝ)))) := Real.log_le_log (by positivity) hprod_le
      _ = (1 / (p + (d : ℝ))) * Real.log (n : ℝ) := Real.log_rpow hn_pos _
  have hd0' : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hbase_le : 1 + ∑ i : Fin d, (momentLBPt d n p ℓ i - 1) ≤
      (n : ℝ) ^ (1 / (p + (d : ℝ))) := by
    have hcoord_le : ∀ i : Fin d, momentLBPt d n p ℓ i - 1 ≤
        ((momentGridK0 d n p : ℝ) - 1) * momentLBSpacing d n p *
          Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) := by
      intro i
      rw [momentLBPt_apply, momentLBCoord_def]
      have hlt' : (ℓ i : ℝ) + 1 ≤ (momentGridK0 d n p : ℝ) := by
        have : (ℓ i).val + 1 ≤ momentGridK0 d n p := (ℓ i).isLt
        exact_mod_cast this
      have hlog_le : Real.log (((ℓ i : ℝ) + 1) * Real.exp 1) ≤
          Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) :=
        Real.log_le_log (by positivity) (by nlinarith [Real.exp_pos 1])
      have h1 := mul_le_mul (by linarith : (ℓ i : ℝ) ≤ (momentGridK0 d n p : ℝ) - 1) hlog_le
        (le_trans zero_le_one (one_le_log_succ_exp (ℓ i))) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ momentLBSpacing d n p)
      linarith
    have hsum_le : 1 + ∑ i : Fin d, (momentLBPt d n p ℓ i - 1) ≤
        1 + (d : ℝ) * (((momentGridK0 d n p : ℝ) - 1) * momentLBSpacing d n p *
          Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1)) := by
      have hs := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) ↦ hcoord_le i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      linarith
    have h1_absorbs :
        1 + (d : ℝ) * (((momentGridK0 d n p : ℝ) - 1) * momentLBSpacing d n p *
          Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1)) ≤
        (d : ℝ) * (momentGridK0 d n p : ℝ) * momentLBSpacing d n p *
          Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) := by
      have hM1 : (1 : ℝ) ≤ momentLBSpacing d n p := by linarith
      have hdm : (1 : ℝ) ≤ (d : ℝ) * momentLBSpacing d n p := one_le_mul_of_one_le_of_one_le hd1 hM1
      have hterm : (1 : ℝ) ≤ (d : ℝ) * momentLBSpacing d n p *
          Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) :=
        one_le_mul_of_one_le_of_one_le hdm hlog_k0e_ge1
      have hsub_eq : (d : ℝ) * (((momentGridK0 d n p : ℝ) - 1) * momentLBSpacing d n p *
          Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1)) =
        (d : ℝ) * (momentGridK0 d n p : ℝ) * momentLBSpacing d n p *
          Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) -
        (d : ℝ) * momentLBSpacing d n p *
          Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) := by ring
      linarith
    have hlog_cancel : (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) *
        Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlogn_pos]
      conv_lhs => rhs; rw [← Real.rpow_one (Real.log (n : ℝ))]
      rw [← Real.rpow_add hlogn_pos, show -(3 / 2 : ℝ) + 1 / 2 + 1 = 0 by ring, Real.rpow_zero]
    have hconst_le : (d : ℝ) / (p + (d : ℝ)) * momentLBScale d p * Real.sqrt 40⁻¹ ≤ 1 := by
      have hdiv_le : (d : ℝ) / (p + (d : ℝ)) ≤ 1 := by rw [div_le_one hpd_pos]; linarith
      have h32_40 : Real.sqrt 32 * Real.sqrt 40⁻¹ ≤ 1 := by
        rw [← Real.sqrt_mul (by norm_num), Real.sqrt_le_one]; norm_num
      calc (d : ℝ) / (p + (d : ℝ)) * momentLBScale d p * Real.sqrt 40⁻¹
          ≤ 1 * Real.sqrt 32 * Real.sqrt 40⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hdiv_le (momentLBScale_le_sqrt_32 d hp)
                (momentLBScale_pos d hp).le zero_le_one) (Real.sqrt_nonneg _)
        _ = Real.sqrt 32 * Real.sqrt 40⁻¹ := by ring
        _ ≤ 1 := h32_40
    have hprod_bound :
        (d : ℝ) * (momentGridK0 d n p : ℝ) * momentLBSpacing d n p *
          Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) ≤
        ((d : ℝ) / (p + (d : ℝ)) * momentLBScale d p * Real.sqrt 40⁻¹) *
          (n : ℝ) ^ (1 / (p + (d : ℝ))) := by
      have ha := mul_le_mul_of_nonneg_left (momentGridK0_le d n p) hd0'
      have hb : (d : ℝ) * (momentGridK0 d n p : ℝ) * momentLBSpacing d n p ≤
          (d : ℝ) * (Real.sqrt 40⁻¹ * (n : ℝ) ^ (1 / (p + d)) *
            (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) *
            (momentLBScale d p * Real.sqrt (Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_right ha (by linarith)
      calc (d : ℝ) * (momentGridK0 d n p : ℝ) * momentLBSpacing d n p *
              Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1)
          ≤ (d : ℝ) * (Real.sqrt 40⁻¹ * (n : ℝ) ^ (1 / (p + d)) *
              (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) *
              (momentLBScale d p * Real.sqrt (Real.log (n : ℝ))) *
              ((1 / (p + (d : ℝ))) * Real.log (n : ℝ)) :=
            mul_le_mul hb hlog_k0e_le (le_trans zero_le_one hlog_k0e_ge1)
              (by have := momentLBScale_pos d hp; positivity)
        _ = ((d : ℝ) / (p + (d : ℝ)) * momentLBScale d p * Real.sqrt 40⁻¹) *
              (n : ℝ) ^ (1 / (p + (d : ℝ))) *
              ((Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) *
                Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ)) := by ring
        _ = ((d : ℝ) / (p + (d : ℝ)) * momentLBScale d p * Real.sqrt 40⁻¹) *
              (n : ℝ) ^ (1 / (p + (d : ℝ))) := by rw [hlog_cancel, mul_one]
    calc 1 + ∑ i : Fin d, (momentLBPt d n p ℓ i - 1)
        ≤ (d : ℝ) * (momentGridK0 d n p : ℝ) * momentLBSpacing d n p *
            Real.log ((momentGridK0 d n p : ℝ) * Real.exp 1) := hsum_le.trans h1_absorbs
      _ ≤ ((d : ℝ) / (p + (d : ℝ)) * momentLBScale d p * Real.sqrt 40⁻¹) *
            (n : ℝ) ^ (1 / (p + (d : ℝ))) := hprod_bound
      _ ≤ 1 * (n : ℝ) ^ (1 / (p + (d : ℝ))) :=
          mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = (n : ℝ) ^ (1 / (p + (d : ℝ))) := one_mul _
  have hw_ge : (n : ℝ)⁻¹ ≤ momentLBUnnormWeight d n p ℓ := by
    rw [momentLBUnnormWeight_def]
    have hpow := Real.rpow_le_rpow_of_nonpos
      (lt_of_lt_of_le zero_lt_one (one_le_momentLBBase d n p ℓ))
      hbase_le (neg_nonpos.mpr hpd_pos.le)
    have hn_inv : ((n : ℝ) ^ (1 / (p + (d : ℝ)))) ^ (-(p + (d : ℝ))) = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_mul hn_pos.le, mul_neg, one_div_mul_cancel hpd_pos.ne', Real.rpow_neg_one]
    linarith
  calc ((n : ℝ) * 2)⁻¹ = (1 / 2) * (n : ℝ)⁻¹ := by ring
    _ ≤ (1 / 2) * momentLBUnnormWeight d n p ℓ := mul_le_mul_of_nonneg_left hw_ge (by norm_num)
    _ < momentLBNormConst d n p * momentLBUnnormWeight d n p ℓ :=
        mul_lt_mul_of_pos_right hC (momentLBUnnormWeight_pos d n p ℓ)

/-- Recursive `m`-dimensional tail sum over widened lattice coordinates. -/
noncomputable def momentLBInnerSum (d n : ℕ) (p : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, q, a => a ^ (-q)
  | m + 1, q, a =>
      ∑ l : Fin (momentGridK0 d n p),
        momentLBInnerSum d n p m (q + 1) (a + (momentLBCoord d n p l - 1))

lemma momentLBInnerSum_eq_sum (d n : ℕ) (p : ℝ) :
    ∀ (m : ℕ) (q a : ℝ),
      momentLBInnerSum d n p m q a =
        ∑ ℓ : Fin m → Fin (momentGridK0 d n p),
          (a + ∑ j : Fin m, (momentLBCoord d n p (ℓ j) - 1)) ^ (-(q + (m : ℝ)))
  | 0, q, a => by simp [momentLBInnerSum]
  | m + 1, q, a => by
      rw [momentLBInnerSum]
      have hsplit := (Fin.consEquiv fun _ : Fin (m + 1) ↦ Fin (momentGridK0 d n p)).sum_comp
        (fun ℓ : Fin (m + 1) → Fin (momentGridK0 d n p) ↦
          (a + ∑ j : Fin (m + 1), (momentLBCoord d n p (ℓ j) - 1)) ^
            (-(q + ((m + 1 : ℕ) : ℝ))))
      rw [← hsplit, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [momentLBInnerSum_eq_sum d n p m (q + 1) (a + (momentLBCoord d n p l - 1))]
      refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
      simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Nat.cast_add, Nat.cast_one]
      congr 1 <;> ring

private lemma oneD_lb_rpow_sum_le {d n : ℕ} {p q b : ℝ}
    (hk0 : 1 ≤ momentGridK0 d n p) (hM : 0 < momentLBSpacing d n p)
    (hq : 0 < q) (hb : 1 ≤ b) :
    ∑ l : Fin (momentGridK0 d n p), (b + (momentLBCoord d n p l - 1)) ^ (-(q + 1)) ≤
      b ^ (-q) * (1 + (momentLBSpacing d n p * q)⁻¹) := by
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  obtain ⟨m, hm⟩ : ∃ m : ℕ, momentGridK0 d n p = m + 1 := ⟨momentGridK0 d n p - 1, by omega⟩
  rw [hm]
  have hstep1 : ∑ l : Fin (m + 1), (b + (momentLBCoord d n p l - 1)) ^ (-(q + 1)) ≤
      ∑ l : Fin (m + 1), (b + (l : ℝ) * momentLBSpacing d n p) ^ (-(q + 1)) := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hbase_le : b + (l : ℝ) * momentLBSpacing d n p ≤ b + (momentLBCoord d n p l - 1) := by
      rw [momentLBCoord_def]
      have h1 : 0 ≤ (l : ℝ) * momentLBSpacing d n p :=
        mul_nonneg (Nat.cast_nonneg l) hM.le
      linarith [mul_le_mul_of_nonneg_left (one_le_log_succ_exp l) h1]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase_le (by linarith)
  have hstep2 : ∑ l : Fin (m + 1), (b + (l : ℝ) * momentLBSpacing d n p) ^ (-(q + 1)) =
      b ^ (-(q + 1)) + ∑ l : Fin m, (b + ((l : ℝ) + 1) * momentLBSpacing d n p) ^ (-(q + 1)) := by
    rw [Fin.sum_univ_succ]
    simp
  have hcont_fn : ∀ (u v : ℝ), 0 ≤ u → u ≤ v →
      ContinuousOn (fun x : ℝ ↦ (b + x * momentLBSpacing d n p) ^ (-(q + 1))) (Set.uIcc u v) := by
    intro u v hu huv
    refine ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl ?_
    rw [Set.uIcc_of_le huv] at hx
    have : 0 < b + x * momentLBSpacing d n p := by linarith [mul_nonneg (le_trans hu hx.1) hM.le]
    exact this.ne'
  have hpiece : ∀ l : Fin m,
      (b + ((l : ℝ) + 1) * momentLBSpacing d n p) ^ (-(q + 1)) ≤
        ∫ x in (l : ℝ)..((l : ℝ) + 1), (b + x * momentLBSpacing d n p) ^ (-(q + 1)) := by
    intro l
    have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    have hint_le := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
      continuousOn_const.intervalIntegrable
      (hcont_fn (l : ℝ) ((l : ℝ) + 1) hl0 (by linarith)).intervalIntegrable
      fun x hx ↦ by
        have hx0 : 0 ≤ x := le_trans hl0 hx.1
        have hx_pos : 0 < b + x * momentLBSpacing d n p := by positivity
        have hx_le : b + x * momentLBSpacing d n p ≤ b + ((l : ℝ) + 1) * momentLBSpacing d n p := by
          nlinarith [hx.2]
        exact Real.rpow_le_rpow_of_nonpos hx_pos hx_le (by linarith)
    simpa using hint_le
  have hsum_int : ∑ l : Fin m,
      ∫ x in (l : ℝ)..((l : ℝ) + 1), (b + x * momentLBSpacing d n p) ^ (-(q + 1)) =
      ∫ x in (0 : ℝ)..(m : ℝ), (b + x * momentLBSpacing d n p) ^ (-(q + 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      ∫ x in (k : ℝ)..((k : ℝ) + 1), (b + x * momentLBSpacing d n p) ^ (-(q + 1)))]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := m)
      (f := fun x : ℝ ↦ (b + x * momentLBSpacing d n p) ^ (-(q + 1)))
      (a := fun k : ℕ ↦ (k : ℝ))
      (fun k _ ↦ by
        push_cast
        exact (hcont_fn (k : ℝ) ((k : ℝ) + 1) (Nat.cast_nonneg k) (by linarith)).intervalIntegrable)
    simpa using hadj
  have hftc : ∫ x in (0 : ℝ)..(m : ℝ), (b + x * momentLBSpacing d n p) ^ (-(q + 1)) =
      (momentLBSpacing d n p * q)⁻¹ *
        (b ^ (-q) - (b + (m : ℝ) * momentLBSpacing d n p) ^ (-q)) := by
    let F : ℝ → ℝ :=
      fun x ↦ -((momentLBSpacing d n p * q)⁻¹ * (b + x * momentLBSpacing d n p) ^ (-q))
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (m : ℝ),
        HasDerivAt F ((b + x * momentLBSpacing d n p) ^ (-(q + 1))) x := by
      intro x hx
      rw [Set.uIcc_of_le (Nat.cast_nonneg m)] at hx
      have hbx : 0 < b + x * momentLBSpacing d n p := by linarith [mul_nonneg hx.1 hM.le]
      have hlin : HasDerivAt (fun t : ℝ ↦ b + t * momentLBSpacing d n p)
          (momentLBSpacing d n p) x := by
        simpa using ((hasDerivAt_id x).mul_const (momentLBSpacing d n p)).const_add b
      have hrpow := hlin.rpow_const (p := -q) (Or.inl hbx.ne')
      have hF := (hrpow.const_mul (momentLBSpacing d n p * q)⁻¹).neg
      convert hF using 1
      have hexp : -q - 1 = -(q + 1) := by ring
      rw [hexp]
      field_simp [hM.ne', hq.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_fn 0 (m : ℝ) le_rfl (Nat.cast_nonneg m)).intervalIntegrable]
    dsimp only [F]
    simp only [zero_mul, add_zero]
    ring
  have hint_bound :
      ∫ x in (0 : ℝ)..(m : ℝ), (b + x * momentLBSpacing d n p) ^ (-(q + 1)) ≤
        b ^ (-q) * (momentLBSpacing d n p * q)⁻¹ := by
    rw [hftc]
    have hrem_pos : 0 < (b + (m : ℝ) * momentLBSpacing d n p) ^ (-q) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hinv_pos : 0 < (momentLBSpacing d n p * q)⁻¹ := by positivity
    nlinarith
  have hb_term : b ^ (-(q + 1)) ≤ b ^ (-q) :=
    Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  calc ∑ l : Fin (m + 1), (b + (momentLBCoord d n p l - 1)) ^ (-(q + 1))
      ≤ b ^ (-(q + 1)) +
          ∑ l : Fin m, (b + ((l : ℝ) + 1) * momentLBSpacing d n p) ^ (-(q + 1)) :=
        hstep1.trans_eq hstep2
    _ ≤ b ^ (-(q + 1)) +
          ∑ l : Fin m,
            ∫ x in (l : ℝ)..((l : ℝ) + 1), (b + x * momentLBSpacing d n p) ^ (-(q + 1)) :=
        add_le_add_right (Finset.sum_le_sum fun l _ ↦ hpiece l) _
    _ = b ^ (-(q + 1)) +
          ∫ x in (0 : ℝ)..(m : ℝ), (b + x * momentLBSpacing d n p) ^ (-(q + 1)) := by
        rw [hsum_int]
    _ ≤ b ^ (-q) + b ^ (-q) * (momentLBSpacing d n p * q)⁻¹ := add_le_add hb_term hint_bound
    _ = b ^ (-q) * (1 + (momentLBSpacing d n p * q)⁻¹) := by ring

lemma momentLBInnerSum_le {d n : ℕ} {p : ℝ}
    (hk0 : 1 ≤ momentGridK0 d n p) (hM : 0 < momentLBSpacing d n p) :
    ∀ (m : ℕ) {q a : ℝ}, 0 < q → 1 ≤ a →
      momentLBInnerSum d n p m q a ≤
        a ^ (-q) * ∏ j : Fin m, (1 + (momentLBSpacing d n p * (q + (j : ℝ)))⁻¹)
  | 0, q, a, _, _ => by simp [momentLBInnerSum]
  | m + 1, q, a, hq, ha => by
      rw [momentLBInnerSum]
      have hprod_nonneg : 0 ≤ ∏ j : Fin m, (1 + (momentLBSpacing d n p * (q + 1 + (j : ℝ)))⁻¹) :=
        Finset.prod_nonneg fun j _ ↦ by positivity
      calc ∑ l : Fin (momentGridK0 d n p),
              momentLBInnerSum d n p m (q + 1) (a + (momentLBCoord d n p l - 1))
          ≤ ∑ l : Fin (momentGridK0 d n p),
              (a + (momentLBCoord d n p l - 1)) ^ (-(q + 1)) *
                ∏ j : Fin m, (1 + (momentLBSpacing d n p * (q + 1 + (j : ℝ)))⁻¹) :=
            Finset.sum_le_sum fun l _ ↦
              momentLBInnerSum_le hk0 hM m (by linarith)
                (by linarith [one_le_momentLBCoord d n p l])
        _ = (∑ l : Fin (momentGridK0 d n p),
              (a + (momentLBCoord d n p l - 1)) ^ (-(q + 1))) *
              ∏ j : Fin m, (1 + (momentLBSpacing d n p * (q + 1 + (j : ℝ)))⁻¹) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (a ^ (-q) * (1 + (momentLBSpacing d n p * q)⁻¹)) *
              ∏ j : Fin m, (1 + (momentLBSpacing d n p * (q + 1 + (j : ℝ)))⁻¹) :=
            mul_le_mul_of_nonneg_right (oneD_lb_rpow_sum_le hk0 hM hq ha) hprod_nonneg
        _ = a ^ (-q) * ∏ j : Fin (m + 1), (1 + (momentLBSpacing d n p * (q + (j : ℝ)))⁻¹) := by
            rw [Fin.prod_univ_succ]
            simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_succ, Nat.cast_add,
              Nat.cast_one]
            have hprod_eq : ∏ j : Fin m, (1 + (momentLBSpacing d n p * (q + 1 + (j : ℝ)))⁻¹) =
                ∏ j : Fin m, (1 + (momentLBSpacing d n p * (q + ((j : ℝ) + 1)))⁻¹) :=
              Finset.prod_congr rfl fun j _ ↦ by ring_nf
            rw [hprod_eq]
            ring

end MomentLatticeGeometry

end Papers.arxiv_2012_00444
