module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananth Goyal, "Constructing Segmented
   Differentiable Quadratics to Determine Algorithmic Run Times and Model Non-Polynomial
   Functions", arXiv:2012.01420 (v1), https://arxiv.org/abs/2012.01420v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01420.PiecewiseQuadratic
public import Papers.arxiv_2012_01420.ConcavityAndAccuracy

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# Compiled-Source Mathematical Discrepancies and Counterexamples

This module formalizes standalone counterexamples on genuine polynomial, real-interval, and
convex-analytic carriers satisfying all standing assumptions of Ananth Goyal, *"Constructing
Segmented Differentiable Quadratics to Determine Algorithmic Run Times and Model Non-Polynomial
Functions"* (`arXiv:2012.01420v1`), under standard Lean axioms.

## Main declarations

* **Segment count, overlapping final interval, and cubic upper summation limit**:
  * `Papers.arxiv_2012_01420.errata_theorem_2_3_segment_count`: on `n + 1 = 5` strictly
    increasing nodes `x = ![0, 1, 2, 3, 4]` (`n = 4`), the sliding piecewise construction has
    `n - 1 = 3` distinct subinterval segments covering `[x_1, x_4]`, whereas `n / 2 = 2`.
  * `Papers.arxiv_2012_01420.errata_eq_2_40_last_interval_overlap`: on `x = ![0, 1, 2, 3]` and
    cubic data `y = ![0, 1, 8, 27]`, the adjacent sliding polynomials `slidingSegPoly x y 0` and
    `slidingSegPoly x y 1` take distinct values at `3 / 2 ∈ [x_1, x_2] ⊆ [x_1, x_3]`, showing the
    final case must be restricted to `[x_{n-1}, x_n]` rather than `[x_{n-2}, x_n]`.
  * `Papers.arxiv_2012_01420.errata_eq_2_7_cubic_upper_limit`: on `x = ![0, 1, 2, 3]` and
    `y = ![0, 1, 8, 27]`, the 4-point Lagrange sum (`k = j + 3`) equals `X ^ 3` (`natDegree = 3`),
    whereas the 3-point Lagrange sum (`k = j + 2`) has `natDegree ≤ 2`.
* **Sign restriction and zero-leading-coefficient division in the concavity proof**:
  * `Papers.arxiv_2012_01420.errata_theorem_2_4_negative_coeff`: on `(2, 4), (3, 8), (4, 16)`,
    `Q := segmentQuadPoly 2 4 3 8 4 16` has `0 < Q.coeff 2` and is strictly convex on `[3, 4]`
    while `Q.coeff 0 = -4 < 0`, and `L := quadLagrangePoly 2 4 3 8 4 16` has `L.coeff 2 = 2 > 0`
    while `L.coeff 1 = -6 < 0`, refuting `b > 0 ∧ c > 0`.
  * `Papers.arxiv_2012_01420.errata_theorem_2_4_collinear_zero_a`: on collinear nodes
    `(0, 0), (1, 1), (2, 2)`, `Q := segmentQuadPoly 0 0 1 1 2 2` has `Q.coeff 2 = 0`, is
    neither strictly convex nor strictly concave on `[1, 2]`, and yields `Q.coeff 2 / |Q.coeff 2|
    = 0`.
* **Rational coefficient discrepancies in tabulated non-polynomial approximations**:
  * `Papers.arxiv_2012_01420.errata_table2_log2_seg1`: the printed first segment for
    `log_2 x` (`-1/196 x^2 + 1/4 x + 4/3`) differs from `segmentQuadPoly 4 2 8 3 16 4`
    (`-1/192 x^2 + 1/4 x + 4/3`), fails to interpolate `(8, 3)` and `(16, 4)`, is discontinuous
    with the second segment at `x = 16`, and breaks the `a / 4` leading-coefficient recurrence.
  * `Papers.arxiv_2012_01420.errata_table2_rational_seg1`: the printed first segment for
    `(x - 1) / x` (`-1/16 x^2 + 1/2 x + 1/4`) differs from
    `segmentQuadPoly 1 0 2 (1 / 2) 4 (3 / 4)` (`-1/16 x^2 + 1/2 x - 1/4`), fails to interpolate
    `(2, 1/2)` and `(4, 3/4)`, and is discontinuous with the second segment at `x = 4`.

## Source correspondence

* `Template.tex` (`arXiv:2012.01420v1`):
  * Section 2.2, Eq. (2.7) (line 142) and Section 2.3.1, Eqs. (2.18)–(2.19) (lines 190–196):
    `errata_eq_2_7_cubic_upper_limit`.
  * Section 2.2, Eq. (2.10) (lines 152–158), Section 2.4, Theorem 2.3 (line 304) and Eq. (2.40)
    (lines 309–316): `errata_theorem_2_3_segment_count`, `errata_eq_2_40_last_interval_overlap`.
  * Section 2.4, Theorem 2.4 proof, Eqs. (2.42)–(2.43) (lines 336–342):
    `errata_theorem_2_4_negative_coeff`, `errata_theorem_2_4_collinear_zero_a`.
  * Section 3.2, Table 2 (lines 409 and 424) and Section 4.2 (line 472):
    `errata_table2_log2_seg1`, `errata_table2_rational_seg1`.
-/

@[expose] public section

namespace Papers.arxiv_2012_01420

open scoped Polynomial

noncomputable section

section Helpers

private lemma C_mul_sub_mul_sub_eq_quad (c a b : ℝ) :
    Polynomial.C c * ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) =
      Polynomial.C c * Polynomial.X ^ 2 +
        Polynomial.C (-c * (a + b)) * Polynomial.X +
        Polynomial.C (c * a * b) := by
  simp only [map_add, map_neg, map_mul]
  ring

private lemma quad_coeff_two (a b c : ℝ) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).coeff 2 =
      a := by
  simp [Polynomial.coeff_X_pow]

private lemma quad_coeff_one (a b c : ℝ) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).coeff 1 =
      b := by
  simp [Polynomial.coeff_X_pow]

private lemma quad_coeff_zero (a b c : ℝ) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).coeff 0 =
      c := by
  simp [Polynomial.coeff_X_pow]

private lemma quad_eval (a b c t : ℝ) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).eval t =
      a * t ^ 2 + b * t + c := by
  simp

private lemma segmentQuadPoly_eq_of_coeffs (x₀ y₀ x₁ y₁ x₂ y₂ a b c : ℝ)
    (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂)
    (h2 : ((y₂ - y₁) / (x₂ - x₁) - (y₁ - y₀) / (x₁ - x₀)) / (2 * (x₂ - x₀)) = a)
    (h1 : (1 / 2 : ℝ) * (-(y₀ / ((x₀ - x₁) * (x₀ - x₂))) * (x₁ + x₂) -
      y₁ / ((x₁ - x₀) * (x₁ - x₂)) * (x₀ + x₂) -
      y₂ / ((x₂ - x₀) * (x₂ - x₁)) * (x₀ + x₁) +
      (y₂ - y₁) / (x₂ - x₁)) = b)
    (h0 : (1 / 2 : ℝ) * (y₀ / ((x₀ - x₁) * (x₀ - x₂)) * x₁ * x₂ +
      y₁ / ((x₁ - x₀) * (x₁ - x₂)) * x₀ * x₂ +
      y₂ / ((x₂ - x₀) * (x₂ - x₁)) * x₀ * x₁ +
      y₂ - (y₂ - y₁) / (x₂ - x₁) * x₂) = c) :
    segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂ =
      Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c := by
  rw [segmentQuadPoly_eq_quadratic,
    segmentQuadPoly_coeff_two x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₀₂ h₁₂,
    segmentQuadPoly_coeff_one x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₀₂ h₁₂,
    segmentQuadPoly_coeff_zero x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₀₂ h₁₂, h2, h1, h0]

private lemma quadLagrangePoly_eq_of_coeffs (x₀ y₀ x₁ y₁ x₂ y₂ a b c : ℝ)
    (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂)
    (h2 : y₀ / ((x₀ - x₁) * (x₀ - x₂)) + y₁ / ((x₁ - x₀) * (x₁ - x₂)) +
      y₂ / ((x₂ - x₀) * (x₂ - x₁)) = a)
    (h1 : -(y₀ / ((x₀ - x₁) * (x₀ - x₂))) * (x₁ + x₂) -
      y₁ / ((x₁ - x₀) * (x₁ - x₂)) * (x₀ + x₂) -
      y₂ / ((x₂ - x₀) * (x₂ - x₁)) * (x₀ + x₁) = b)
    (h0 : y₀ / ((x₀ - x₁) * (x₀ - x₂)) * x₁ * x₂ +
      y₁ / ((x₁ - x₀) * (x₁ - x₂)) * x₀ * x₂ +
      y₂ / ((x₂ - x₀) * (x₂ - x₁)) * x₀ * x₁ = c) :
    quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂ =
      Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c := by
  rw [quadLagrangePoly_eq_explicit x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₀₂ h₁₂,
    C_mul_sub_mul_sub_eq_quad, C_mul_sub_mul_sub_eq_quad, C_mul_sub_mul_sub_eq_quad]
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs <;> linarith

private lemma slidingSegPoly_coeff_two {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (n + 1) → ℝ) (k : Fin (n - 1)) :
    (slidingSegPoly x y k).coeff 2 =
      ((y ⟨k.1 + 2, by omega⟩ - y ⟨k.1 + 1, by omega⟩) /
          (x ⟨k.1 + 2, by omega⟩ - x ⟨k.1 + 1, by omega⟩) -
        (y ⟨k.1 + 1, by omega⟩ - y ⟨k.1, by omega⟩) /
          (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩)) /
        (2 * (x ⟨k.1 + 2, by omega⟩ - x ⟨k.1, by omega⟩)) := by
  rw [slidingSegPoly_def]
  exact segmentQuadPoly_coeff_two _ _ _ _ _ _
    (hx.injective.ne (by simp)) (hx.injective.ne (by simp)) (hx.injective.ne (by simp))

end Helpers

section SegmentCountAndOverlap

/-- For `n = 4` (`5` strictly increasing nodes `x = ![0, 1, 2, 3, 4]`) and cubic values
`y = ![0, 1, 8, 27, 64]`, the sliding piecewise construction has `n - 1 = 3` distinct quadratic
segments covering `[x 1, x 4]`, whereas `n / 2 = 2`. -/
theorem errata_theorem_2_3_segment_count :
    let x : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
    let y : Fin 5 → ℝ := ![0, 1, 8, 27, 64]
    StrictMono x ∧
      Fintype.card (Fin (4 - 1)) = 3 ∧
      (⋃ k : Fin (4 - 1), Set.Icc (x ⟨k.1 + 1, by omega⟩) (x ⟨k.1 + 2, by omega⟩)) =
        Set.Icc (x 1) (x 4) ∧
      Function.Injective (slidingSegPoly x y) ∧
      (4 - 1 : ℕ) ≠ 4 / 2 := by
  intro x y
  have hx : StrictMono x :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [x]
  refine ⟨hx, by decide, ?_, ?_, by decide⟩
  · ext t
    simp only [Set.mem_iUnion, Set.mem_Icc]
    constructor
    · rintro ⟨k, hk1, hk2⟩
      fin_cases k <;> norm_num [x] at hk1 hk2 ⊢ <;> constructor <;> linarith
    · rintro ⟨ht1, ht4⟩
      rcases le_or_gt t 2 with ht2 | ht2
      · exact ⟨⟨0, by decide⟩, by norm_num [x]; exact ⟨ht1, ht2⟩⟩
      · rcases le_or_gt t 3 with ht3 | ht3
        · exact ⟨⟨1, by decide⟩, by norm_num [x]; exact ⟨ht2.le, ht3⟩⟩
        · exact ⟨⟨2, by decide⟩, by norm_num [x]; exact ⟨ht3.le, ht4⟩⟩
  · intro a b hab
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 2) hab
    rw [slidingSegPoly_coeff_two hx y a, slidingSegPoly_coeff_two hx y b] at hc
    fin_cases a <;> fin_cases b <;> simp [x, y] at hc ⊢ <;> norm_num at hc

/-- On strictly increasing nodes `x = ![0, 1, 2, 3]` and cubic data `y = ![0, 1, 8, 27]`, the
first two sliding segment polynomials `slidingSegPoly x y ⟨0, _⟩` (active on `[x 1, x 2]`) and
`slidingSegPoly x y ⟨1, _⟩` (active on `[x 2, x 3]`) take distinct values at
`3 / 2 ∈ Set.Icc (x 1) (x 2) ⊆ Set.Icc (x 1) (x 3)`, showing the final branch of the piecewise
specification must be restricted to `[x 2, x 3]` rather than `[x 1, x 3]`. -/
theorem errata_eq_2_40_last_interval_overlap :
    let x : Fin 4 → ℝ := ![0, 1, 2, 3]
    let y : Fin 4 → ℝ := ![0, 1, 8, 27]
    StrictMono x ∧
      (3 / 2 : ℝ) ∈ Set.Icc (x 1) (x 2) ∧
      (3 / 2 : ℝ) ∈ Set.Icc (x 1) (x 3) ∧
      (slidingSegPoly x y ⟨0, by omega⟩).eval (3 / 2) ≠
        (slidingSegPoly x y ⟨1, by omega⟩).eval (3 / 2) ∧
      slidingSegmentedQuadratic (by decide : 2 ≤ 3) x y (3 / 2) =
        (slidingSegPoly x y ⟨0, by omega⟩).eval (3 / 2) := by
  intro x y
  have hx : StrictMono x :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [x]
  have hmem12 : (3 / 2 : ℝ) ∈ Set.Icc (x 1) (x 2) := by norm_num [x]
  have hmem13 : (3 / 2 : ℝ) ∈ Set.Icc (x 1) (x 3) := by norm_num [x]
  refine ⟨hx, hmem12, hmem13, ?_, ?_⟩
  · rw [slidingSegPoly_eval, slidingSegPoly_eval, segmentQuadPoly_eval, segmentQuadPoly_eval,
      quadLagrangePoly_eval, quadLagrangePoly_eval, secantPoly_eval, secantPoly_eval]
    simp [x, y]
    norm_num
  · exact slidingSegmentedQuadratic_eqOn_Icc (by decide : 2 ≤ 3) hx y ⟨0, by omega⟩ hmem12

/-- On strictly increasing nodes `x = ![0, 1, 2, 3]` and cubic data `y = ![0, 1, 8, 27]`, the
4-point Lagrange sum `∑ j : Fin 4, Polynomial.C (y j) * lagrangeBasis x j` equals `X ^ 3` and
therefore has `natDegree = 3` (`2 < natDegree`), whereas the 3-point sum on the first three nodes
has `natDegree ≤ 2`. -/
theorem errata_eq_2_7_cubic_upper_limit :
    let x : Fin 4 → ℝ := ![0, 1, 2, 3]
    let y : Fin 4 → ℝ := ![0, 1, 8, 27]
    let P4 : ℝ[X] := ∑ j : Fin 4, Polynomial.C (y j) * lagrangeBasis x j
    let P3 : ℝ[X] :=
      ∑ j : Fin 3, Polynomial.C (y j.castSucc) * lagrangeBasis (fun i : Fin 3 ↦ x i.castSucc) j
    StrictMono x ∧
      P4 = Polynomial.X ^ 3 ∧
      P4.natDegree = 3 ∧
      2 < P4.natDegree ∧
      P3.natDegree ≤ 2 := by
  intro x y P4 P3
  have hx : StrictMono x :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [x]
  have hP4 : P4 = Polynomial.X ^ 3 := by
    dsimp only [P4]
    rw [← lagrangeInterpolant_eq_sum]
    refine (lemma_2_2_lagrange_interpolation_unique 4 x y hx.injective (Polynomial.X ^ 3)
      ?_ ?_).symm
    · rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (by decide)
    · intro k
      fin_cases k <;> simp [x, y] <;> norm_num
  refine ⟨hx, hP4, ?_, ?_, ?_⟩
  · rw [hP4, Polynomial.natDegree_X_pow]
  · rw [hP4, Polynomial.natDegree_X_pow]
    decide
  · dsimp only [P3]
    rw [← lagrangeInterpolant_eq_sum]
    exact lagrangeInterpolant_natDegree_le (fun i : Fin 3 ↦ x i.castSucc)
      (fun j : Fin 3 ↦ y j.castSucc)

end SegmentCountAndOverlap

section Theorem24SignAndCollinearity

/-- On strictly increasing nodes `2 < 3 < 4` and values `4, 8, 16` (`2 ^ x`), the segment
quadratic `Q := segmentQuadPoly 2 4 3 8 4 16` has strictly positive leading coefficient
`0 < Q.coeff 2` and is strictly convex on `[3, 4]` while its constant coefficient is negative
(`Q.coeff 0 = -4 < 0`), and the 3-point Lagrange interpolant `L := quadLagrangePoly 2 4 3 8 4 16`
has `L.coeff 2 = 2 > 0` while its linear coefficient is negative (`L.coeff 1 = -6 < 0`). -/
theorem errata_theorem_2_4_negative_coeff :
    let Q : ℝ[X] := segmentQuadPoly 2 4 3 8 4 16
    let L : ℝ[X] := quadLagrangePoly 2 4 3 8 4 16
    (2 : ℝ) < 3 ∧ (3 : ℝ) < 4 ∧
      0 < Q.coeff 2 ∧
      StrictConvexOn ℝ (Set.Icc (3 : ℝ) 4) (fun t ↦ Q.eval t) ∧
      Q.coeff 0 = -4 ∧ Q.coeff 0 < 0 ∧
      L.coeff 2 = 2 ∧ 0 < L.coeff 2 ∧
      L.coeff 1 = -6 ∧ L.coeff 1 < 0 := by
  intro Q L
  have hQ : Q =
      Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X + Polynomial.C (-4) :=
    segmentQuadPoly_eq_of_coeffs 2 4 3 8 4 16 1 1 (-4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL : L =
      Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (-6) * Polynomial.X + Polynomial.C 8 :=
    quadLagrangePoly_eq_of_coeffs 2 4 3 8 4 16 2 (-6) 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hQ2_pos : 0 < Q.coeff 2 := by
    rw [hQ, quad_coeff_two]
    norm_num
  have hQ_conv : StrictConvexOn ℝ (Set.Icc (3 : ℝ) 4) (fun t ↦ Q.eval t) :=
    (segmentQuadPoly_strictConvexOn_iff 2 4 3 8 4 16 (by norm_num) (by norm_num)).mp hQ2_pos
  have hQ0 : Q.coeff 0 = -4 := by rw [hQ, quad_coeff_zero]
  have hL2 : L.coeff 2 = 2 := by rw [hL, quad_coeff_two]
  have hL1 : L.coeff 1 = -6 := by rw [hL, quad_coeff_one]
  refine ⟨by norm_num, by norm_num, hQ2_pos, hQ_conv, hQ0, ?_, hL2, ?_, hL1, ?_⟩ <;> linarith

/-- On strictly increasing collinear nodes `0 < 1 < 2` with values `0, 1, 2`,
`Q := segmentQuadPoly 0 0 1 1 2 2` has vanishing quadratic coefficient `Q.coeff 2 = 0`, is neither
strictly convex nor strictly concave on `[1, 2]`, and makes `Q.coeff 2 / |Q.coeff 2| = 0`. -/
theorem errata_theorem_2_4_collinear_zero_a :
    let Q : ℝ[X] := segmentQuadPoly 0 0 1 1 2 2
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧
      Q.coeff 2 = 0 ∧
      ¬ StrictConvexOn ℝ (Set.Icc (1 : ℝ) 2) (fun t ↦ Q.eval t) ∧
      ¬ StrictConcaveOn ℝ (Set.Icc (1 : ℝ) 2) (fun t ↦ Q.eval t) ∧
      Q.coeff 2 / |Q.coeff 2| = 0 := by
  intro Q
  have hQ2 : Q.coeff 2 = 0 := by
    dsimp only [Q]
    rw [segmentQuadPoly_coeff_two 0 0 1 1 2 2 (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  refine ⟨by norm_num, by norm_num, hQ2, ?_, ?_, ?_⟩
  · intro hconv
    have hpos := (segmentQuadPoly_strictConvexOn_iff 0 0 1 1 2 2
      (by norm_num) (by norm_num)).mpr hconv
    linarith
  · intro hconc
    have hneg := (segmentQuadPoly_strictConcaveOn_iff 0 0 1 1 2 2
      (by norm_num) (by norm_num)).mpr hconc
    linarith
  · rw [hQ2]
    simp

end Theorem24SignAndCollinearity

section Table2RationalDiscrepancies

/-- The tabulated first-segment polynomial `P_printed` for `log_2 x` (`-1/196 x^2 + 1/4 x + 4/3`)
differs from the true segment quadratic `segmentQuadPoly 4 2 8 3 16 4`
(`-1/192 x^2 + 1/4 x + 4/3`), fails to interpolate `(8, 3)` and `(16, 4)`, is discontinuous with
the tabulated second segment `P_seg2` (`-1/768 x^2 + 1/8 x + 7/3`) at `x = 16`, and violates the
`a / 4` leading-coefficient recurrence satisfied by `segmentQuadPoly 4 2 8 3 16 4`. -/
theorem errata_table2_log2_seg1 :
    let P_printed : ℝ[X] :=
      Polynomial.C (-1 / 196 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 4 : ℝ) * Polynomial.X + Polynomial.C (4 / 3 : ℝ)
    let P_seg2 : ℝ[X] :=
      Polynomial.C (-1 / 768 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 8 : ℝ) * Polynomial.X + Polynomial.C (7 / 3 : ℝ)
    P_printed ≠ segmentQuadPoly 4 2 8 3 16 4 ∧
      segmentQuadPoly 4 2 8 3 16 4 =
        Polynomial.C (-1 / 192 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C (1 / 4 : ℝ) * Polynomial.X + Polynomial.C (4 / 3 : ℝ) ∧
      (P_printed.eval 8 ≠ 3 ∧ P_printed.eval 16 ≠ 4) ∧
      P_printed.eval 16 ≠ P_seg2.eval 16 ∧
      ((segmentQuadPoly 4 2 8 3 16 4).eval 16 = 4 ∧ P_seg2.eval 16 = 4) ∧
      P_printed.coeff 2 / 4 ≠ P_seg2.coeff 2 ∧
      (segmentQuadPoly 4 2 8 3 16 4).coeff 2 / 4 = P_seg2.coeff 2 := by
  intro P_printed P_seg2
  have h_exact : segmentQuadPoly 4 2 8 3 16 4 =
      Polynomial.C (-1 / 192 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 4 : ℝ) * Polynomial.X + Polynomial.C (4 / 3 : ℝ) :=
    segmentQuadPoly_eq_of_coeffs 4 2 8 3 16 4 (-1 / 192) (1 / 4) (4 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, h_exact, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro heq
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 2) heq
    rw [h_exact, quad_coeff_two, quad_coeff_two] at hc
    norm_num at hc
  · dsimp only [P_printed]
    rw [quad_eval]
    norm_num
  · dsimp only [P_printed]
    rw [quad_eval]
    norm_num
  · dsimp only [P_printed, P_seg2]
    rw [quad_eval, quad_eval]
    norm_num
  · exact segmentQuadPoly_eval_right 4 2 8 3 16 4 (by norm_num) (by norm_num) (by norm_num)
  · dsimp only [P_seg2]
    rw [quad_eval]
    norm_num
  · dsimp only [P_printed, P_seg2]
    rw [quad_coeff_two, quad_coeff_two]
    norm_num
  · rw [h_exact]
    dsimp only [P_seg2]
    rw [quad_coeff_two, quad_coeff_two]
    norm_num

/-- The tabulated first-segment polynomial `R_printed` for `(x - 1) / x`
(`-1/16 x^2 + 1/2 x + 1/4`) differs from the true segment quadratic
`segmentQuadPoly 1 0 2 (1 / 2) 4 (3 / 4)` (`-1/16 x^2 + 1/2 x - 1/4`), fails to interpolate
`(2, 1/2)` and `(4, 3/4)`, and is discontinuous with the tabulated second segment `R_seg2`
(`-1/128 x^2 + 1/8 x + 3/8`) at `x = 4`. -/
theorem errata_table2_rational_seg1 :
    let R_printed : ℝ[X] :=
      Polynomial.C (-1 / 16 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 4 : ℝ)
    let R_seg2 : ℝ[X] :=
      Polynomial.C (-1 / 128 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 8 : ℝ) * Polynomial.X + Polynomial.C (3 / 8 : ℝ)
    R_printed ≠ segmentQuadPoly 1 0 2 (1 / 2) 4 (3 / 4) ∧
      segmentQuadPoly 1 0 2 (1 / 2) 4 (3 / 4) =
        Polynomial.C (-1 / 16 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.C (-1 / 4 : ℝ) ∧
      (R_printed.eval 2 ≠ 1 / 2 ∧ R_printed.eval 4 ≠ 3 / 4) ∧
      R_printed.eval 4 ≠ R_seg2.eval 4 ∧
      ((segmentQuadPoly 1 0 2 (1 / 2) 4 (3 / 4)).eval 4 = 3 / 4 ∧ R_seg2.eval 4 = 3 / 4) := by
  intro R_printed R_seg2
  have h_exact : segmentQuadPoly 1 0 2 (1 / 2) 4 (3 / 4) =
      Polynomial.C (-1 / 16 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.C (-1 / 4 : ℝ) :=
    segmentQuadPoly_eq_of_coeffs 1 0 2 (1 / 2) 4 (3 / 4) (-1 / 16) (1 / 2) (-1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, h_exact, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro heq
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 0) heq
    rw [h_exact, quad_coeff_zero, quad_coeff_zero] at hc
    norm_num at hc
  · dsimp only [R_printed]
    rw [quad_eval]
    norm_num
  · dsimp only [R_printed]
    rw [quad_eval]
    norm_num
  · dsimp only [R_printed, R_seg2]
    rw [quad_eval, quad_eval]
    norm_num
  · exact segmentQuadPoly_eval_right 1 0 2 (1 / 2) 4 (3 / 4)
      (by norm_num) (by norm_num) (by norm_num)
  · dsimp only [R_seg2]
    rw [quad_eval]
    norm_num

end Table2RationalDiscrepancies

end

end Papers.arxiv_2012_01420
