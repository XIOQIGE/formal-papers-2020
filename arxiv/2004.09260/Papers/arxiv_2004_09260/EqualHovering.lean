module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Gournay, "Balancing non-rectangular
   tables", arXiv:2004.09260 (v3), https://arxiv.org/abs/2004.09260. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2004_09260.RigidCoordinates

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equal Hovering Position, Rigid Wobbling Function, and Theorem A (`arXiv:2004.09260v3`)

This module formalizes Section 4.2 (`wobbly28.tex`, lines 501–612) and Theorem A (`wobbly28.tex`,
lines 161–173) of Antoine Gournay, *Balancing non-rectangular tables* (`arXiv:2004.09260v3`):

1. **Smallness condition (Equation 4.3)**: `RigidTable.SmallL T L`, requiring `L * K ≤ 1/2` and
   `λ := (4 / √3) * (r / d_min) * (L * K)² < 1`.
2. **Equal hovering position (Proposition 4.4 & Remark 4.5(b))**: existence, uniqueness on the
   open unit ball `|q| < 1`, tilt bound `|q_AC(θ)| ≤ L * K`, continuity, `2π`-periodicity, and
   `C^k` regularity (`1 ≤ k ≤ ∞`) via Banach's contraction theorem and the inverse function
   theorem.
3. **Wobbling function and characterizations (Lemma 4.7, Propositions 4.8 & 4.9)**:
   `RigidTable.wobbleAC`, equivalence between four feet on the ground, `w_AC(θ) = 0`, and
   `w_BD(θ) = 0`, the exact formula `w_AC(θ) = ∑ c_E g(x_E(θ))`, and common tilt
   `q_BD = q_AC`, `c_BD = c_AC - w_AC`, `w_BD = -w_AC`.
4. **Third-order comparison with the idealised wobbling function (Proposition 4.10)**:
   `∫_0^{2π} F_0 = 0` and
   `|w_AC(θ) - F_0(θ)| ≤ 2 r K² L³ / (1 + √(1 - (LK)²)) ≤ 4(2 - √3) r K² L³`.
5. **Stabilization on flattened non-degenerate terrains (Corollary 4.11 & Theorem A)**:
   if `F_0^{(1)} ≢ 0`, then `T` can be stabilized on `ε g_1` for all small `ε > 0`.

## Main declarations

* `Papers.arxiv_2004_09260.RigidTable.SmallL`
* `Papers.arxiv_2004_09260.RigidTable.IsOnGround`,
  `Papers.arxiv_2004_09260.RigidTable.IsEqualHoveringAC`,
  `Papers.arxiv_2004_09260.RigidTable.IsEqualHoveringBD`,
  `Papers.arxiv_2004_09260.RigidTable.CanBeStabilized`
* `Papers.arxiv_2004_09260.RigidTable.hoverMap`, `Papers.arxiv_2004_09260.RigidTable.tiltAC`,
  `Papers.arxiv_2004_09260.RigidTable.heightAC`, `Papers.arxiv_2004_09260.RigidTable.wobbleAC`,
  `Papers.arxiv_2004_09260.RigidTable.idealWobble`
* `Papers.arxiv_2004_09260.RigidTable.existsUnique_equalHoveringAC`,
  `Papers.arxiv_2004_09260.RigidTable.continuous_tiltAC`,
  `Papers.arxiv_2004_09260.RigidTable.contDiff_tiltAC` (Proposition 4.4)
* `Papers.arxiv_2004_09260.RigidTable.four_feet_iff_wobbleAC_eq_zero` (Lemma 4.7)
* `Papers.arxiv_2004_09260.RigidTable.wobbleAC_eq_sum` (Proposition 4.8)
* `Papers.arxiv_2004_09260.RigidTable.equalHoveringBD_of_AC` (Proposition 4.9)
* `Papers.arxiv_2004_09260.RigidTable.abs_wobbleAC_sub_idealWobble_le` (Proposition 4.10)
* `Papers.arxiv_2004_09260.RigidTable.exists_stabilized_of_idealWobble_ne_zero` (Corollary 4.11)
* `Papers.arxiv_2004_09260.theorem_A` (Theorem A)
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2004_09260

/-! ### 1. Smallness Assumption (4.3) and Rigid Hovering Predicates -/

/-- The smallness assumption (Equation 4.3, `§4.2`, line 510):
`L * K ≤ 1/2` and `λ := (4 / √3) * (r / d_min) * (L * K)² < 1`. -/
@[expose]
def RigidTable.SmallL (T : RigidTable) (L : ℝ) : Prop :=
  0 ≤ L ∧ L * T.K ≤ 1 / 2 ∧
    (4 / Real.sqrt 3) * (T.radius / T.dMin) * (L * T.K) ^ 2 < 1

/-- Contraction factor `λ = (4 / √3) * (r / d_min) * (L * K)²` of Equation (4.3). -/
@[expose]
noncomputable def RigidTable.hoverLambda (T : RigidTable) (L : ℝ) : ℝ :=
  (4 / Real.sqrt 3) * (T.radius / T.dMin) * (L * T.K) ^ 2

theorem RigidTable.hoverLambda_nonneg (T : RigidTable) (L : ℝ) : 0 ≤ T.hoverLambda L := by
  rw [RigidTable.hoverLambda]
  have h1 : 0 ≤ 4 / Real.sqrt 3 := by positivity
  have h2 : 0 ≤ T.radius / T.dMin := div_nonneg T.radius_pos.le T.dMin_pos.le
  exact mul_nonneg (mul_nonneg h1 h2) (sq_nonneg _)

/-- All four feet of `T` lie on the terrain graph `g` in the tilted position `(θ, q, c)` with
`‖q‖ < 1` (`§4.2`, Lemma 4.7(a)). -/
@[expose]
def RigidTable.IsOnGround (T : RigidTable) (g : ℂ → ℝ) (θ : ℝ) (q : ℂ) (c : ℝ) : Prop :=
  ‖q‖ < 1 ∧ ∀ E : TableLeg, footHeight (rot θ * T.foot E) q c = g (footHoriz (rot θ * T.foot E) q)

/-- The table `T` can be stabilized on terrain `g` if there exists a position `(θ, q, c)` with
`‖q‖ < 1` in which all four feet lie on the ground (`§1.1`, `§4.2`). -/
@[expose]
def RigidTable.CanBeStabilized (T : RigidTable) (g : ℂ → ℝ) : Prop :=
  ∃ (θ : ℝ) (q : ℂ) (c : ℝ), T.IsOnGround g θ q c

/-- Equal hovering position with respect to diagonal `AC` at rotation angle `θ` (Equation 4.2,
`§4.2`, lines 503–506): `‖q‖ < 1`, feet `A` and `C` are on the ground, and feet `B` and `D` have
the same signed height above the ground. -/
@[expose]
def RigidTable.IsEqualHoveringAC (T : RigidTable) (g : ℂ → ℝ) (θ : ℝ) (q : ℂ) (c : ℝ) : Prop :=
  ‖q‖ < 1 ∧
    footHeight (rot θ * T.foot .A) q c = g (footHoriz (rot θ * T.foot .A) q) ∧
    footHeight (rot θ * T.foot .C) q c = g (footHoriz (rot θ * T.foot .C) q) ∧
    footHeight (rot θ * T.foot .B) q c - g (footHoriz (rot θ * T.foot .B) q) =
      footHeight (rot θ * T.foot .D) q c - g (footHoriz (rot θ * T.foot .D) q)

/-- Equal hovering position with respect to diagonal `BD` at rotation angle `θ` (Remark 4.5(b)):
`‖q‖ < 1`, feet `B` and `D` are on the ground, and feet `A` and `C` have the same signed height
above the ground. -/
@[expose]
def RigidTable.IsEqualHoveringBD (T : RigidTable) (g : ℂ → ℝ) (θ : ℝ) (q : ℂ) (c : ℝ) : Prop :=
  ‖q‖ < 1 ∧
    footHeight (rot θ * T.foot .B) q c = g (footHoriz (rot θ * T.foot .B) q) ∧
    footHeight (rot θ * T.foot .D) q c = g (footHoriz (rot θ * T.foot .D) q) ∧
    footHeight (rot θ * T.foot .A) q c - g (footHoriz (rot θ * T.foot .A) q) =
      footHeight (rot θ * T.foot .C) q c - g (footHoriz (rot θ * T.foot .C) q)

/-! ### 2. The Contraction Operator `Q_θ` and Proposition 4.4 -/

/-- The tilt operator `Q_θ(q)` (`§4.2`, lines 526–531): the unique vector `q' ∈ ℂ` satisfying
`w₁(θ) · q' = (g(x_A(q)) - g(x_C(q))) / d₁` and `w₂(θ) · q' = (g(x_B(q)) - g(x_D(q))) / d₂`. -/
@[expose]
noncomputable def RigidTable.hoverMap (T : RigidTable) (g : ℂ → ℝ) (θ : ℝ) (q : ℂ) : ℂ :=
  solve2 (rot θ * T.diagDir1) (rot θ * T.diagDir2)
    ((g (footHoriz (rot θ * T.foot .A) q) - g (footHoriz (rot θ * T.foot .C) q)) / T.diag1)
    ((g (footHoriz (rot θ * T.foot .B) q) - g (footHoriz (rot θ * T.foot .D) q)) / T.diag2)

theorem RigidTable.hoverMap_add_two_pi (T : RigidTable) (g : ℂ → ℝ) (θ : ℝ) (q : ℂ) :
    T.hoverMap g (θ + 2 * Real.pi) q = T.hoverMap g θ q := by
  simp only [RigidTable.hoverMap, rot_add_two_pi]

/-- Characterization of equal hovering with respect to `AC` as a fixed point of `Q_θ`. -/
theorem RigidTable.isEqualHoveringAC_iff (T : RigidTable) (g : ℂ → ℝ) (θ : ℝ) (q : ℂ) (c : ℝ) :
    T.IsEqualHoveringAC g θ q c ↔
      ‖q‖ < 1 ∧ T.hoverMap g θ q = q ∧
        c = g (footHoriz (rot θ * T.foot .A) q) - inner ℝ (rot θ * T.foot .A) q := by
  have hcross : (star (rot θ * T.diagDir1) * (rot θ * T.diagDir2)).im ≠ 0 := by
    rw [im_star_rot_mul]; exact T.diagDir_cross_ne_zero
  have hd1 : rot θ * T.diagDir1 = (T.diag1⁻¹ : ℝ) • (rot θ * T.foot .A - rot θ * T.foot .C) := by
    rw [RigidTable.diagDir1_eq, Complex.real_smul, Complex.real_smul, mul_sub]
    ring
  have hd2 : rot θ * T.diagDir2 = (T.diag2⁻¹ : ℝ) • (rot θ * T.foot .B - rot θ * T.foot .D) := by
    rw [RigidTable.diagDir2_eq, Complex.real_smul, Complex.real_smul, mul_sub]
    ring
  have hi1 : inner ℝ (rot θ * T.diagDir1) q =
      (inner ℝ (rot θ * T.foot .A) q - inner ℝ (rot θ * T.foot .C) q) / T.diag1 := by
    rw [hd1, real_inner_smul_left, inner_sub_left, inv_mul_eq_div]
  have hi2 : inner ℝ (rot θ * T.diagDir2) q =
      (inner ℝ (rot θ * T.foot .B) q - inner ℝ (rot θ * T.foot .D) q) / T.diag2 := by
    rw [hd2, real_inner_smul_left, inner_sub_left, inv_mul_eq_div]
  constructor
  · rintro ⟨hq, hA, hC, hBD⟩
    simp only [footHeight_eq] at hA hC hBD
    refine ⟨hq, ?_, by linarith⟩
    refine (eq_solve2_of_inner_eq hcross ?_ ?_).symm
    · rw [hi1]; congr 1; linarith
    · rw [hi2]; congr 1; linarith
  · rintro ⟨hq, hfix, hc⟩
    have h1 := inner_left_solve2 hcross
      ((g (footHoriz (rot θ * T.foot .A) q) - g (footHoriz (rot θ * T.foot .C) q)) / T.diag1)
      ((g (footHoriz (rot θ * T.foot .B) q) - g (footHoriz (rot θ * T.foot .D) q)) / T.diag2)
    have h2 := inner_right_solve2 hcross
      ((g (footHoriz (rot θ * T.foot .A) q) - g (footHoriz (rot θ * T.foot .C) q)) / T.diag1)
      ((g (footHoriz (rot θ * T.foot .B) q) - g (footHoriz (rot θ * T.foot .D) q)) / T.diag2)
    change inner ℝ (rot θ * T.diagDir1) (T.hoverMap g θ q) = _ at h1
    change inner ℝ (rot θ * T.diagDir2) (T.hoverMap g θ q) = _ at h2
    rw [hfix, hi1, div_left_inj₀ T.diag1_pos.ne'] at h1
    rw [hfix, hi2, div_left_inj₀ T.diag2_pos.ne'] at h2
    refine ⟨hq, ?_, ?_, ?_⟩ <;> simp only [footHeight_eq] <;> linarith

/-- Symmetric characterization of equal hovering with respect to `BD` via the SAME `Q_θ`. -/
theorem RigidTable.isEqualHoveringBD_iff (T : RigidTable) (g : ℂ → ℝ) (θ : ℝ) (q : ℂ) (c : ℝ) :
    T.IsEqualHoveringBD g θ q c ↔
      ‖q‖ < 1 ∧ T.hoverMap g θ q = q ∧
        c = g (footHoriz (rot θ * T.foot .B) q) - inner ℝ (rot θ * T.foot .B) q := by
  have hcross : (star (rot θ * T.diagDir1) * (rot θ * T.diagDir2)).im ≠ 0 := by
    rw [im_star_rot_mul]; exact T.diagDir_cross_ne_zero
  have hd1 : rot θ * T.diagDir1 = (T.diag1⁻¹ : ℝ) • (rot θ * T.foot .A - rot θ * T.foot .C) := by
    rw [RigidTable.diagDir1_eq, Complex.real_smul, Complex.real_smul, mul_sub]
    ring
  have hd2 : rot θ * T.diagDir2 = (T.diag2⁻¹ : ℝ) • (rot θ * T.foot .B - rot θ * T.foot .D) := by
    rw [RigidTable.diagDir2_eq, Complex.real_smul, Complex.real_smul, mul_sub]
    ring
  have hi1 : inner ℝ (rot θ * T.diagDir1) q =
      (inner ℝ (rot θ * T.foot .A) q - inner ℝ (rot θ * T.foot .C) q) / T.diag1 := by
    rw [hd1, real_inner_smul_left, inner_sub_left, inv_mul_eq_div]
  have hi2 : inner ℝ (rot θ * T.diagDir2) q =
      (inner ℝ (rot θ * T.foot .B) q - inner ℝ (rot θ * T.foot .D) q) / T.diag2 := by
    rw [hd2, real_inner_smul_left, inner_sub_left, inv_mul_eq_div]
  constructor
  · rintro ⟨hq, hB, hD, hAC⟩
    simp only [footHeight_eq] at hB hD hAC
    refine ⟨hq, ?_, by linarith⟩
    refine (eq_solve2_of_inner_eq hcross ?_ ?_).symm
    · rw [hi1]; congr 1; linarith
    · rw [hi2]; congr 1; linarith
  · rintro ⟨hq, hfix, hc⟩
    have h1 := inner_left_solve2 hcross
      ((g (footHoriz (rot θ * T.foot .A) q) - g (footHoriz (rot θ * T.foot .C) q)) / T.diag1)
      ((g (footHoriz (rot θ * T.foot .B) q) - g (footHoriz (rot θ * T.foot .D) q)) / T.diag2)
    have h2 := inner_right_solve2 hcross
      ((g (footHoriz (rot θ * T.foot .A) q) - g (footHoriz (rot θ * T.foot .C) q)) / T.diag1)
      ((g (footHoriz (rot θ * T.foot .B) q) - g (footHoriz (rot θ * T.foot .D) q)) / T.diag2)
    change inner ℝ (rot θ * T.diagDir1) (T.hoverMap g θ q) = _ at h1
    change inner ℝ (rot θ * T.diagDir2) (T.hoverMap g θ q) = _ at h2
    rw [hfix, hi1, div_left_inj₀ T.diag1_pos.ne'] at h1
    rw [hfix, hi2, div_left_inj₀ T.diag2_pos.ne'] at h2
    refine ⟨hq, ?_, ?_, ?_⟩ <;> simp only [footHeight_eq] <;> linarith

/-- `Q_θ` maps the unit ball into the closed ball of radius `L * K` (`§4.2`, line 534). -/
theorem RigidTable.norm_hoverMap_le (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (θ : ℝ) {q : ℂ} (hq : ‖q‖ ≤ 1) :
    ‖T.hoverMap g θ q‖ ≤ (L : ℝ) * T.K := by
  have hlip : ∀ x y : ℂ, |g x - g y| ≤ (L : ℝ) * ‖x - y‖ := by
    intro x y
    have h := hg.dist_le_mul x y
    simpa [Real.dist_eq, Complex.dist_eq] using h
  have hAC : |(g (footHoriz (rot θ * T.foot .A) q) - g (footHoriz (rot θ * T.foot .C) q)) /
      T.diag1| ≤ L := by
    rw [abs_div, abs_of_pos T.diag1_pos, div_le_iff₀ T.diag1_pos]
    calc
      |g (footHoriz (rot θ * T.foot .A) q) - g (footHoriz (rot θ * T.foot .C) q)|
        ≤ (L : ℝ) * ‖footHoriz (rot θ * T.foot .A) q - footHoriz (rot θ * T.foot .C) q‖ :=
          hlip _ _
      _ ≤ (L : ℝ) * ‖rot θ * T.foot .A - rot θ * T.foot .C‖ := by
          gcongr; exact norm_footHoriz_sub_le _ _ q hq
      _ = (L : ℝ) * T.diag1 := by
          rw [← mul_sub, norm_rot_mul, RigidTable.diag1_eq]
  have hBD : |(g (footHoriz (rot θ * T.foot .B) q) - g (footHoriz (rot θ * T.foot .D) q)) /
      T.diag2| ≤ L := by
    rw [abs_div, abs_of_pos T.diag2_pos, div_le_iff₀ T.diag2_pos]
    calc
      |g (footHoriz (rot θ * T.foot .B) q) - g (footHoriz (rot θ * T.foot .D) q)|
        ≤ (L : ℝ) * ‖footHoriz (rot θ * T.foot .B) q - footHoriz (rot θ * T.foot .D) q‖ :=
          hlip _ _
      _ ≤ (L : ℝ) * ‖rot θ * T.foot .B - rot θ * T.foot .D‖ := by
          gcongr; exact norm_footHoriz_sub_le _ _ q hq
      _ = (L : ℝ) * T.diag2 := by
          rw [← mul_sub, norm_rot_mul, RigidTable.diag2_eq]
  have h := T.norm_solve2_le θ (NNReal.coe_nonneg L) hAC hBD
  simpa [RigidTable.hoverMap, mul_comm] using h

/-- General Lipschitz bound for `Q_θ` on `closedBall 0 t` (`0 ≤ t ≤ 1/2`), used in both
Proposition 4.4 (`t = L * K`) and Theorem 5.11 (`t = √2 * K * L`). -/
theorem RigidTable.norm_hoverMap_sub_le (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (θ : ℝ) {t : ℝ} (ht1 : t ≤ 1 / 2)
    {q q' : ℂ} (hq : ‖q‖ ≤ t) (hq' : ‖q'‖ ≤ t) :
    ‖T.hoverMap g θ q - T.hoverMap g θ q'‖ ≤
      ((4 / Real.sqrt 3) * (T.radius / T.dMin) * T.K * (L : ℝ) * t) * ‖q - q'‖ := by
  have ht0 : 0 ≤ t := (norm_nonneg q).trans hq
  have hlip : ∀ x y : ℂ, |g x - g y| ≤ (L : ℝ) * ‖x - y‖ := by
    intro x y
    have h := hg.dist_le_mul x y
    simpa [Real.dist_eq, Complex.dist_eq] using h
  have hfoot : ∀ E : TableLeg,
      |g (footHoriz (rot θ * T.foot E) q) - g (footHoriz (rot θ * T.foot E) q')| ≤
        (L : ℝ) * ((2 / Real.sqrt 3) * T.radius * t * ‖q - q'‖) := by
    intro E
    calc
      |g (footHoriz (rot θ * T.foot E) q) - g (footHoriz (rot θ * T.foot E) q')|
        ≤ (L : ℝ) * ‖footHoriz (rot θ * T.foot E) q - footHoriz (rot θ * T.foot E) q'‖ :=
          hlip _ _
      _ = (L : ℝ) * ‖tiltShift (rot θ * T.foot E) q - tiltShift (rot θ * T.foot E) q'‖ := by
          congr 1
          rw [footHoriz_eq, footHoriz_eq, show rot θ * T.foot E - tiltShift (rot θ * T.foot E) q -
            (rot θ * T.foot E - tiltShift (rot θ * T.foot E) q') =
            -(tiltShift (rot θ * T.foot E) q - tiltShift (rot θ * T.foot E) q') by abel,
            norm_neg]
      _ ≤ (L : ℝ) * ((2 / Real.sqrt 3) * T.radius * t * ‖q - q'‖) := by
          gcongr
          exact norm_tiltShift_sub_le (by rw [norm_rot_mul, T.norm_foot]) ht1 hq hq'
  set s := (4 / Real.sqrt 3) * (T.radius / T.dMin) * (L : ℝ) * t * ‖q - q'‖
  have hs : 0 ≤ s := by
    have h1 : 0 ≤ 4 / Real.sqrt 3 := by positivity
    have h2 : 0 ≤ T.radius / T.dMin := div_nonneg T.radius_pos.le T.dMin_pos.le
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) (NNReal.coe_nonneg L)) ht0)
      (norm_nonneg _)
  have hpair : ∀ (E₁ E₂ : TableLeg) {d : ℝ}, T.dMin ≤ d →
      |(g (footHoriz (rot θ * T.foot E₁) q) - g (footHoriz (rot θ * T.foot E₂) q)) / d -
        (g (footHoriz (rot θ * T.foot E₁) q') - g (footHoriz (rot θ * T.foot E₂) q')) / d| ≤ s := by
    intro E₁ E₂ d hd
    have hd_pos : 0 < d := lt_of_lt_of_le T.dMin_pos hd
    rw [← sub_div, abs_div, abs_of_pos hd_pos]
    have htri : |(g (footHoriz (rot θ * T.foot E₁) q) - g (footHoriz (rot θ * T.foot E₂) q)) -
        (g (footHoriz (rot θ * T.foot E₁) q') - g (footHoriz (rot θ * T.foot E₂) q'))| ≤
        2 * ((L : ℝ) * ((2 / Real.sqrt 3) * T.radius * t * ‖q - q'‖)) := by
      have heq : (g (footHoriz (rot θ * T.foot E₁) q) - g (footHoriz (rot θ * T.foot E₂) q)) -
          (g (footHoriz (rot θ * T.foot E₁) q') - g (footHoriz (rot θ * T.foot E₂) q')) =
          (g (footHoriz (rot θ * T.foot E₁) q) - g (footHoriz (rot θ * T.foot E₁) q')) -
          (g (footHoriz (rot θ * T.foot E₂) q) - g (footHoriz (rot θ * T.foot E₂) q')) := by ring
      rw [heq]
      linarith [abs_sub (g (footHoriz (rot θ * T.foot E₁) q) -
          g (footHoriz (rot θ * T.foot E₁) q'))
        (g (footHoriz (rot θ * T.foot E₂) q) - g (footHoriz (rot θ * T.foot E₂) q')),
        hfoot E₁, hfoot E₂]
    calc
      |(g (footHoriz (rot θ * T.foot E₁) q) - g (footHoriz (rot θ * T.foot E₂) q)) -
          (g (footHoriz (rot θ * T.foot E₁) q') - g (footHoriz (rot θ * T.foot E₂) q'))| / d
        ≤ (2 * ((L : ℝ) * ((2 / Real.sqrt 3) * T.radius * t * ‖q - q'‖))) / T.dMin :=
          div_le_div₀ (by
            have := T.radius_pos; have : 0 ≤ t := (norm_nonneg q).trans hq; positivity)
            htri T.dMin_pos hd
      _ = s := by simp only [s]; ring
  have hsub : T.hoverMap g θ q - T.hoverMap g θ q' =
      solve2 (rot θ * T.diagDir1) (rot θ * T.diagDir2)
        ((g (footHoriz (rot θ * T.foot .A) q) - g (footHoriz (rot θ * T.foot .C) q)) / T.diag1 -
          (g (footHoriz (rot θ * T.foot .A) q') - g (footHoriz (rot θ * T.foot .C) q')) / T.diag1)
        ((g (footHoriz (rot θ * T.foot .B) q) - g (footHoriz (rot θ * T.foot .D) q)) / T.diag2 -
          (g (footHoriz (rot θ * T.foot .B) q') - g (footHoriz (rot θ * T.foot .D) q')) /
            T.diag2) := by
    rw [RigidTable.hoverMap, RigidTable.hoverMap, ← solve2_linear_sub]
  rw [hsub]
  have hbound := T.norm_solve2_le θ hs (hpair .A .C (min_le_left _ _))
    (hpair .B .D (min_le_right _ _))
  calc
    ‖solve2 (rot θ * T.diagDir1) (rot θ * T.diagDir2) _ _‖ ≤ T.K * s := hbound
    _ = ((4 / Real.sqrt 3) * (T.radius / T.dMin) * T.K * (L : ℝ) * t) * ‖q - q'‖ := by
      simp only [s]; ring

private noncomputable def hoverMapBall (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (θ : ℝ) :
    Metric.closedBall (0 : ℂ) ((L : ℝ) * T.K) → Metric.closedBall (0 : ℂ) ((L : ℝ) * T.K) :=
  fun q ↦ ⟨T.hoverMap g θ q.1, by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hq1 : ‖q.1‖ ≤ 1 := by
      have hq := Metric.mem_closedBall.mp q.2
      rw [dist_zero_right] at hq
      linarith [hL.2.1]
    exact T.norm_hoverMap_le hg θ hq1⟩

private noncomputable def hoverLambdaNN (T : RigidTable) (L : NNReal) : NNReal :=
  ⟨T.hoverLambda L, T.hoverLambda_nonneg L⟩

private theorem hoverMapBall_contracting (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (θ : ℝ) :
    ContractingWith (hoverLambdaNN T L) (hoverMapBall T hg hL θ) := by
  refine ⟨by exact_mod_cast hL.2.2, lipschitzWith_iff_dist_le_mul.mpr fun q q' ↦ ?_⟩
  have hq : ‖q.1‖ ≤ (L : ℝ) * T.K := by
    have h := Metric.mem_closedBall.mp q.2
    rwa [dist_zero_right] at h
  have hq' : ‖q'.1‖ ≤ (L : ℝ) * T.K := by
    have h := Metric.mem_closedBall.mp q'.2
    rwa [dist_zero_right] at h
  have h := T.norm_hoverMap_sub_le hg θ hL.2.1 hq hq'
  rw [Subtype.dist_eq, Subtype.dist_eq, Complex.dist_eq, Complex.dist_eq]
  change ‖T.hoverMap g θ q.1 - T.hoverMap g θ q'.1‖ ≤ T.hoverLambda L * ‖q.1 - q'.1‖
  have hfac : (4 / Real.sqrt 3) * (T.radius / T.dMin) * T.K * (L : ℝ) * ((L : ℝ) * T.K) =
      T.hoverLambda L := by
    rw [RigidTable.hoverLambda]; ring
  rwa [hfac] at h

/-- The unique equal hovering tilt `q_AC(θ)` of Proposition 4.4 under Equation (4.3). -/
noncomputable def RigidTable.tiltAC (T : RigidTable) (g : ℂ → ℝ) {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (θ : ℝ) : ℂ :=
  have : Nonempty (Metric.closedBall (0 : ℂ) ((L : ℝ) * T.K)) :=
    ⟨⟨0, Metric.mem_closedBall_self (mul_nonneg (NNReal.coe_nonneg L) T.K_pos.le)⟩⟩
  have : CompleteSpace (Metric.closedBall (0 : ℂ) ((L : ℝ) * T.K)) :=
    Metric.isClosed_closedBall.completeSpace_coe
  ((hoverMapBall_contracting T hg hL θ).fixedPoint (hoverMapBall T hg hL θ)).1

/-- The unique equal hovering center height `c_AC(θ)` of Proposition 4.4 under Equation (4.3). -/
@[expose]
noncomputable def RigidTable.heightAC (T : RigidTable) (g : ℂ → ℝ) {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (θ : ℝ) : ℝ :=
  g (footHoriz (rot θ * T.foot .A) (T.tiltAC g hg hL θ)) -
    inner ℝ (rot θ * T.foot .A) (T.tiltAC g hg hL θ)

/-- Proposition 4.4 (tilt bound): `‖q_AC(θ)‖ ≤ L * K`. -/
theorem RigidTable.norm_tiltAC_le (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (θ : ℝ) :
    ‖T.tiltAC g hg hL θ‖ ≤ (L : ℝ) * T.K := by
  have : Nonempty (Metric.closedBall (0 : ℂ) ((L : ℝ) * T.K)) :=
    ⟨⟨0, Metric.mem_closedBall_self (mul_nonneg (NNReal.coe_nonneg L) T.K_pos.le)⟩⟩
  have : CompleteSpace (Metric.closedBall (0 : ℂ) ((L : ℝ) * T.K)) :=
    Metric.isClosed_closedBall.completeSpace_coe
  have hmem := ((hoverMapBall_contracting T hg hL θ).fixedPoint (hoverMapBall T hg hL θ)).2
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem

/-- `‖q_AC(θ)‖ < 1`. -/
theorem RigidTable.norm_tiltAC_lt_one (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (θ : ℝ) :
    ‖T.tiltAC g hg hL θ‖ < 1 :=
  lt_of_le_of_lt (T.norm_tiltAC_le hg hL θ) (by linarith [hL.2.1])

/-- `q_AC(θ)` is a fixed point of `Q_θ`. -/
theorem RigidTable.hoverMap_tiltAC (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (θ : ℝ) :
    T.hoverMap g θ (T.tiltAC g hg hL θ) = T.tiltAC g hg hL θ := by
  have : Nonempty (Metric.closedBall (0 : ℂ) ((L : ℝ) * T.K)) :=
    ⟨⟨0, Metric.mem_closedBall_self (mul_nonneg (NNReal.coe_nonneg L) T.K_pos.le)⟩⟩
  have : CompleteSpace (Metric.closedBall (0 : ℂ) ((L : ℝ) * T.K)) :=
    Metric.isClosed_closedBall.completeSpace_coe
  have hfix := (hoverMapBall_contracting T hg hL θ).fixedPoint_isFixedPt
  exact congrArg Subtype.val hfix

/-- `(θ, q_AC(θ), c_AC(θ))` is an equal hovering position with respect to `AC`. -/
theorem RigidTable.isEqualHoveringAC_tiltAC (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (θ : ℝ) :
    T.IsEqualHoveringAC g θ (T.tiltAC g hg hL θ) (T.heightAC g hg hL θ) := by
  rw [T.isEqualHoveringAC_iff]
  exact ⟨T.norm_tiltAC_lt_one hg hL θ, T.hoverMap_tiltAC hg hL θ, rfl⟩

/-- Any fixed point of `Q_θ` in the open unit ball `‖q‖ < 1` equals `q_AC(θ)`. -/
theorem RigidTable.eq_tiltAC_of_hoverMap_eq (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (θ : ℝ) {q : ℂ} (hq : ‖q‖ < 1)
    (hfix : T.hoverMap g θ q = q) :
    q = T.tiltAC g hg hL θ := by
  have hq_ball : ‖q‖ ≤ (L : ℝ) * T.K := by
    rw [← hfix]; exact T.norm_hoverMap_le hg θ hq.le
  have hdist : ‖q - T.tiltAC g hg hL θ‖ ≤ T.hoverLambda L * ‖q - T.tiltAC g hg hL θ‖ := by
    calc
      ‖q - T.tiltAC g hg hL θ‖
        = ‖T.hoverMap g θ q - T.hoverMap g θ (T.tiltAC g hg hL θ)‖ := by
            rw [hfix, T.hoverMap_tiltAC]
      _ ≤ ((4 / Real.sqrt 3) * (T.radius / T.dMin) * T.K * (L : ℝ) * ((L : ℝ) * T.K)) *
            ‖q - T.tiltAC g hg hL θ‖ :=
          T.norm_hoverMap_sub_le hg θ hL.2.1 hq_ball (T.norm_tiltAC_le hg hL θ)
      _ = T.hoverLambda L * ‖q - T.tiltAC g hg hL θ‖ := by
          rw [RigidTable.hoverLambda]; ring
  have h0 : ‖q - T.tiltAC g hg hL θ‖ = 0 := by
    have hlt : T.hoverLambda L < 1 := hL.2.2
    nlinarith [norm_nonneg (q - T.tiltAC g hg hL θ)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Proposition 4.4 (existence and uniqueness): under Equation (4.3), there is a unique equal
hovering position `(θ, q, c)` with respect to `AC` at every angle `θ`. -/
theorem RigidTable.existsUnique_equalHoveringAC (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (θ : ℝ) :
    ∃! p : ℂ × ℝ, T.IsEqualHoveringAC g θ p.1 p.2 := by
  refine ⟨(T.tiltAC g hg hL θ, T.heightAC g hg hL θ), T.isEqualHoveringAC_tiltAC hg hL θ, ?_⟩
  rintro ⟨q, c⟩ hAC
  rw [T.isEqualHoveringAC_iff] at hAC
  have hq := T.eq_tiltAC_of_hoverMap_eq hg hL θ hAC.1 hAC.2.1
  subst hq
  exact Prod.ext rfl hAC.2.2

/-- `q_AC` is `2π`-periodic. -/
theorem RigidTable.tiltAC_periodic (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) :
    Function.Periodic (T.tiltAC g hg hL) (2 * Real.pi) := by
  intro θ
  apply T.eq_tiltAC_of_hoverMap_eq hg hL θ (T.norm_tiltAC_lt_one hg hL (θ + 2 * Real.pi))
  rw [← T.hoverMap_add_two_pi, T.hoverMap_tiltAC]

/-- `c_AC` is `2π`-periodic. -/
theorem RigidTable.heightAC_periodic (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) :
    Function.Periodic (T.heightAC g hg hL) (2 * Real.pi) := by
  intro θ
  simp only [RigidTable.heightAC, rot_add_two_pi, T.tiltAC_periodic hg hL θ]

private theorem continuous_rot : Continuous rot :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

private theorem continuous_footHoriz_theta (u : ℂ) (q : ℂ) :
    Continuous (fun θ : ℝ ↦ footHoriz (rot θ * u) q) := by
  have hu : Continuous (fun θ : ℝ ↦ rot θ * u) := continuous_rot.mul continuous_const
  refine hu.sub ?_
  have h1 : Continuous (fun θ : ℝ ↦ fHalf (‖q‖ ^ 2) * inner ℝ (rot θ * u) q) :=
    continuous_const.mul (hu.inner continuous_const)
  exact h1.smul continuous_const

/-- Proposition 4.4 (continuity): `q_AC` is continuous. -/
theorem RigidTable.continuous_tiltAC (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) :
    Continuous (T.tiltAC g hg hL) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  set q₀ := T.tiltAC g hg hL θ₀
  have hcont_Q : Continuous (fun θ : ℝ ↦ T.hoverMap g θ q₀) := by
    have hf : ∀ E : TableLeg, Continuous (fun θ : ℝ ↦ g (footHoriz (rot θ * T.foot E) q₀)) :=
      fun E ↦ hg.continuous.comp (continuous_footHoriz_theta (T.foot E) q₀)
    have hinv : ∀ θ, (star (rot θ * T.diagDir1) * (rot θ * T.diagDir2)).im =
        (star T.diagDir1 * T.diagDir2).im := fun θ ↦ im_star_rot_mul θ _ _
    simp only [RigidTable.hoverMap, solve2_eq, hinv]
    refine Continuous.smul (continuous_const (y := (star T.diagDir1 * T.diagDir2).im⁻¹)) ?_
    refine Continuous.mul ?_ continuous_const
    refine Continuous.sub ?_ ?_
    · exact (Complex.continuous_ofReal.comp (((hf .A).sub (hf .C)).div_const _)).mul
        (continuous_rot.mul continuous_const)
    · exact (Complex.continuous_ofReal.comp (((hf .B).sub (hf .D)).div_const _)).mul
        (continuous_rot.mul continuous_const)
  have hbound : ∀ θ : ℝ,
      ‖T.tiltAC g hg hL θ - q₀‖ ≤
        (1 - T.hoverLambda L)⁻¹ * ‖T.hoverMap g θ q₀ - T.hoverMap g θ₀ q₀‖ := by
    intro θ
    have h1 : ‖T.tiltAC g hg hL θ - q₀‖ ≤
        T.hoverLambda L * ‖T.tiltAC g hg hL θ - q₀‖ + ‖T.hoverMap g θ q₀ - T.hoverMap g θ₀ q₀‖ := by
      have hlip := T.norm_hoverMap_sub_le hg θ hL.2.1
        (T.norm_tiltAC_le hg hL θ) (T.norm_tiltAC_le hg hL θ₀)
      have hfac : (4 / Real.sqrt 3) * (T.radius / T.dMin) * T.K * (L : ℝ) * ((L : ℝ) * T.K) =
          T.hoverLambda L := by rw [RigidTable.hoverLambda]; ring
      rw [hfac] at hlip
      calc
        ‖T.tiltAC g hg hL θ - q₀‖
          = ‖T.hoverMap g θ (T.tiltAC g hg hL θ) - T.hoverMap g θ₀ q₀‖ := by
              rw [T.hoverMap_tiltAC, T.hoverMap_tiltAC]
        _ = ‖(T.hoverMap g θ (T.tiltAC g hg hL θ) - T.hoverMap g θ q₀) +
              (T.hoverMap g θ q₀ - T.hoverMap g θ₀ q₀)‖ := by abel_nf
        _ ≤ ‖T.hoverMap g θ (T.tiltAC g hg hL θ) - T.hoverMap g θ q₀‖ +
              ‖T.hoverMap g θ q₀ - T.hoverMap g θ₀ q₀‖ := norm_add_le _ _
        _ ≤ T.hoverLambda L * ‖T.tiltAC g hg hL θ - q₀‖ +
              ‖T.hoverMap g θ q₀ - T.hoverMap g θ₀ q₀‖ := by linarith
    have hpos : 0 < 1 - T.hoverLambda L := sub_pos.mpr hL.2.2
    rw [le_inv_mul_iff₀ hpos]
    linarith
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hpos : 0 < 1 - T.hoverLambda L := sub_pos.mpr hL.2.2
  have hQ_at := (Metric.continuousAt_iff.mp (hcont_Q.continuousAt (x := θ₀)))
    ((1 - T.hoverLambda L) * ε) (mul_pos hpos hε)
  rcases hQ_at with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun θ hθ ↦ ?_⟩
  have hQlt : ‖T.hoverMap g θ q₀ - T.hoverMap g θ₀ q₀‖ < (1 - T.hoverLambda L) * ε := by
    simpa [Complex.dist_eq] using hball hθ
  rw [Complex.dist_eq]
  calc
    ‖T.tiltAC g hg hL θ - q₀‖
      ≤ (1 - T.hoverLambda L)⁻¹ * ‖T.hoverMap g θ q₀ - T.hoverMap g θ₀ q₀‖ := hbound θ
    _ < (1 - T.hoverLambda L)⁻¹ * ((1 - T.hoverLambda L) * ε) :=
        mul_lt_mul_of_pos_left hQlt (inv_pos.mpr hpos)
    _ = ε := inv_mul_cancel_left₀ hpos.ne' ε

/-- Proposition 4.4 (continuity of height): `c_AC` is continuous. -/
theorem RigidTable.continuous_heightAC (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) :
    Continuous (T.heightAC g hg hL) := by
  have hq := T.continuous_tiltAC hg hL
  have hu : Continuous (fun θ : ℝ ↦ rot θ * T.foot .A) := continuous_rot.mul continuous_const
  have hf : Continuous (fun θ : ℝ ↦ fHalf (‖T.tiltAC g hg hL θ‖ ^ 2)) := by
    refine continuous_const.div ?_
      (fun θ ↦ by linarith [Real.sqrt_nonneg (1 - ‖T.tiltAC g hg hL θ‖ ^ 2)])
    exact continuous_const.add (Real.continuous_sqrt.comp (continuous_const.sub (hq.norm.pow 2)))
  have hx : Continuous (fun θ : ℝ ↦ footHoriz (rot θ * T.foot .A) (T.tiltAC g hg hL θ)) :=
    hu.sub ((hf.mul (hu.inner hq)).smul hq)
  exact (hg.continuous.comp hx).sub (hu.inner hq)

/-! ### 3. `C^k` Regularity of the Equal Hovering Position (Proposition 4.4) -/

private theorem contDiff_rot (k : WithTop ℕ∞) : ContDiff ℝ k rot := by
  have heq : rot = fun θ : ℝ ↦
      ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    funext θ
    rw [rot_eq, Complex.exp_mul_I]
    simp
  rw [heq]
  have hc : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun θ : ℝ ↦ ((Real.cos θ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_cos
  have hs : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun θ : ℝ ↦ ((Real.sin θ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_sin
  exact (hc.add (hs.mul contDiff_const)).of_le le_top

private theorem contDiffAt_footHoriz_pair {k : WithTop ℕ∞} (u : ℂ) {p : ℝ × ℂ} (hp : ‖p.2‖ < 1) :
    ContDiffAt ℝ k (fun x : ℝ × ℂ ↦ footHoriz (rot x.1 * u) x.2) p := by
  have hrot : ContDiffAt ℝ k (fun x : ℝ × ℂ ↦ rot x.1 * u) p :=
    ((contDiff_rot k).comp contDiff_fst).mul contDiff_const |>.contDiffAt
  have hq : ContDiffAt ℝ k (fun x : ℝ × ℂ ↦ x.2) p := contDiff_snd.contDiffAt
  have hnsq : ContDiffAt ℝ k (fun x : ℝ × ℂ ↦ ‖x.2‖ ^ 2) p := by
    have heq : (fun x : ℝ × ℂ ↦ ‖x.2‖ ^ 2) = fun x ↦ inner ℝ x.2 x.2 := by
      ext x; rw [real_inner_self_eq_norm_sq]
    rw [heq]
    exact hq.inner ℝ hq
  have h1m : 1 - ‖p.2‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg p.2]
  have hsqrt : ContDiffAt ℝ k (fun x : ℝ × ℂ ↦ Real.sqrt (1 - ‖x.2‖ ^ 2)) p :=
    (contDiffAt_const.sub hnsq).sqrt h1m
  have hden : 1 + Real.sqrt (1 - ‖p.2‖ ^ 2) ≠ 0 := by linarith [Real.sqrt_nonneg (1 - ‖p.2‖ ^ 2)]
  have hf : ContDiffAt ℝ k (fun x : ℝ × ℂ ↦ fHalf (‖x.2‖ ^ 2)) p :=
    contDiffAt_const.div (contDiffAt_const.add hsqrt) hden
  exact hrot.sub ((hf.mul (hrot.inner ℝ hq)).smul hq)

private theorem contDiffAt_hoverMap_pair (T : RigidTable) {g : ℂ → ℝ} {k : WithTop ℕ∞}
    (hg : ContDiff ℝ k g) {p : ℝ × ℂ} (hp : ‖p.2‖ < 1) :
    ContDiffAt ℝ k (fun x : ℝ × ℂ ↦ T.hoverMap g x.1 x.2) p := by
  have hinv : ∀ θ, (star (rot θ * T.diagDir1) * (rot θ * T.diagDir2)).im =
      (star T.diagDir1 * T.diagDir2).im := fun θ ↦ im_star_rot_mul θ _ _
  have hfoot : ∀ E : TableLeg,
      ContDiffAt ℝ k (fun x : ℝ × ℂ ↦ g (footHoriz (rot x.1 * T.foot E) x.2)) p :=
    fun E ↦ hg.contDiffAt.comp p (contDiffAt_footHoriz_pair (T.foot E) hp)
  have hrot1 : ContDiffAt ℝ k (fun x : ℝ × ℂ ↦ rot x.1 * T.diagDir1) p :=
    ((contDiff_rot k).comp contDiff_fst).mul contDiff_const |>.contDiffAt
  have hrot2 : ContDiffAt ℝ k (fun x : ℝ × ℂ ↦ rot x.1 * T.diagDir2) p :=
    ((contDiff_rot k).comp contDiff_fst).mul contDiff_const |>.contDiffAt
  have hcoe : ∀ {f : ℝ × ℂ → ℝ}, ContDiffAt ℝ k f p →
      ContDiffAt ℝ k (fun x : ℝ × ℂ ↦ (f x : ℂ)) p :=
    fun hf ↦ (Complex.ofRealCLM.contDiff.of_le le_top).contDiffAt.comp p hf
  have heq : (fun x : ℝ × ℂ ↦ T.hoverMap g x.1 x.2) =
      fun x ↦ ((star T.diagDir1 * T.diagDir2).im⁻¹ : ℝ) •
        (((((g (footHoriz (rot x.1 * T.foot .A) x.2) -
            g (footHoriz (rot x.1 * T.foot .C) x.2)) / T.diag1 : ℝ) : ℂ) *
            (rot x.1 * T.diagDir2) -
          (((g (footHoriz (rot x.1 * T.foot .B) x.2) -
            g (footHoriz (rot x.1 * T.foot .D) x.2)) / T.diag2 : ℝ) : ℂ) *
            (rot x.1 * T.diagDir1)) * (-Complex.I)) := by
    funext x
    simp only [RigidTable.hoverMap, solve2_eq, hinv]
  rw [heq]
  refine ContDiffAt.smul (contDiffAt_const (c := (star T.diagDir1 * T.diagDir2).im⁻¹)) ?_
  refine ContDiffAt.mul ?_ contDiffAt_const
  refine ContDiffAt.sub ?_ ?_
  · exact (hcoe (((hfoot .A).sub (hfoot .C)).div_const _)).mul hrot2
  · exact (hcoe (((hfoot .B).sub (hfoot .D)).div_const _)).mul hrot1

private theorem opNorm_fderiv_hoverMap_le (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    {k : WithTop ℕ∞} (hg : LipschitzWith L g) (hL : T.SmallL L) (hgk : ContDiff ℝ k g)
    (hk : 1 ≤ k) (θ₀ : ℝ) {q₀ : ℂ} (hq₀ : ‖q₀‖ ≤ (L : ℝ) * T.K) :
    ‖fderiv ℝ (T.hoverMap g θ₀) q₀‖ ≤ T.hoverLambda L := by
  by_cases hL0 : L = 0
  · subst hL0
    have hconst : ∀ x y : ℂ, g x = g y := by
      intro x y
      have h := hg.dist_le_mul x y
      simp only [NNReal.coe_zero, zero_mul, dist_le_zero] at h
      exact h
    have hzero : T.hoverMap g θ₀ = fun _ ↦ 0 := by
      funext q
      simp [RigidTable.hoverMap, solve2_eq, hconst _ (0 : ℂ)]
    rw [hzero, fderiv_const_apply]
    simp [T.hoverLambda_nonneg]
  · have hLK_pos : 0 < (L : ℝ) * T.K :=
      mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL0)) T.K_pos
    have hC1 : ContDiffOn ℝ 1 (T.hoverMap g θ₀) (Metric.ball 0 1) := by
      intro q hq
      have hpair := contDiffAt_hoverMap_pair T (hgk.of_le hk) (p := (θ₀, q))
        (by simpa [Metric.mem_ball] using hq)
      have hcomp := hpair.comp q (contDiffAt_const.prodMk contDiffAt_id)
      exact hcomp.contDiffWithinAt
    have hcont_fd : ContinuousAt (fun q : ℂ ↦ ‖fderiv ℝ (T.hoverMap g θ₀) q‖) q₀ := by
      have hq₀_lt : ‖q₀‖ < 1 := lt_of_le_of_lt hq₀ (by linarith [hL.2.1])
      exact (hC1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl |>.continuousAt
        (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hq₀_lt))).norm
    have hinterior : ∀ q : ℂ, ‖q‖ < (L : ℝ) * T.K →
        ‖fderiv ℝ (T.hoverMap g θ₀) q‖ ≤ T.hoverLambda L := by
      intro q hq
      have hq_lt : ‖q‖ < 1 := lt_of_lt_of_le hq (by linarith [hL.2.1])
      have hdiff : HasFDerivAt (T.hoverMap g θ₀) (fderiv ℝ (T.hoverMap g θ₀) q) q :=
        (hC1.differentiableOn one_ne_zero |>.differentiableAt
          (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hq_lt))).hasFDerivAt
      refine ContinuousLinearMap.opNorm_le_bound _ (T.hoverLambda_nonneg L) fun v ↦ ?_
      by_cases hv : v = 0
      · simp [hv]
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        set δ := ((L : ℝ) * T.K - ‖q‖) / ‖v‖
        have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hq) hv_pos
        have hratio : Tendsto (fun t : ℝ ↦ t⁻¹ * ‖T.hoverMap g θ₀ (q + t • v) - T.hoverMap g θ₀ q‖)
            (𝓝[>] 0) (nhds ‖fderiv ℝ (T.hoverMap g θ₀) q v‖) := by
          have h1 : HasDerivAt (fun t : ℝ ↦ T.hoverMap g θ₀ (q + t • v))
              (fderiv ℝ (T.hoverMap g θ₀) q v) 0 := by
            have hline : HasDerivAt (fun t : ℝ ↦ q + t • v) v 0 := by
              simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add q
            have hdiff' : HasFDerivAt (T.hoverMap g θ₀) (fderiv ℝ (T.hoverMap g θ₀) q)
                (q + (0 : ℝ) • v) := by
              simpa only [zero_smul, add_zero] using hdiff
            exact hdiff'.comp_hasDerivAt (l := T.hoverMap g θ₀) 0 hline
          rw [hasDerivAt_iff_tendsto_slope] at h1
          have h3 : Tendsto (fun t : ℝ ↦ ‖slope (fun s ↦ T.hoverMap g θ₀ (q + s • v)) 0 t‖)
              (𝓝[>] 0) (nhds ‖fderiv ℝ (T.hoverMap g θ₀) q v‖) :=
            h1.norm.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)
          refine h3.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          simp only [slope_def_module, sub_zero, zero_smul, add_zero, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos ht]
        have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
            t⁻¹ * ‖T.hoverMap g θ₀ (q + t • v) - T.hoverMap g θ₀ q‖ ≤
              T.hoverLambda L * ‖v‖ := by
          filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ⟨ht0, htδ⟩
          have hqt : ‖q + t • v‖ ≤ (L : ℝ) * T.K := by
            calc
              ‖q + t • v‖ ≤ ‖q‖ + ‖t • v‖ := norm_add_le _ _
              _ = ‖q‖ + t * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
              _ ≤ ‖q‖ + δ * ‖v‖ := by gcongr
              _ = (L : ℝ) * T.K := by simp only [δ]; field_simp [hv_pos.ne']; ring
          have hlip := T.norm_hoverMap_sub_le hg θ₀ hL.2.1 hqt hq.le
          have hfac : (4 / Real.sqrt 3) * (T.radius / T.dMin) * T.K * (L : ℝ) * ((L : ℝ) * T.K) =
              T.hoverLambda L := by rw [RigidTable.hoverLambda]; ring
          rw [hfac, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at hlip
          calc
            t⁻¹ * ‖T.hoverMap g θ₀ (q + t • v) - T.hoverMap g θ₀ q‖
              ≤ t⁻¹ * (T.hoverLambda L * (t * ‖v‖)) :=
                mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr ht0.le)
            _ = T.hoverLambda L * ‖v‖ := by field_simp [ht0.ne']
        exact le_of_tendsto hratio hle_ev
    have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) • q₀) atTop (nhds q₀) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (nhds 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub h0
        rw [sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hpos]; ring
      simpa using h1.smul_const q₀
    have hle_seq : ∀ n : ℕ, ‖fderiv ℝ (T.hoverMap g θ₀) (((n : ℝ) / ((n : ℝ) + 1)) • q₀)‖ ≤
        T.hoverLambda L := by
      intro n
      apply hinterior
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hlt1 : (n : ℝ) / ((n : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn0 (by positivity))]
      by_cases hq0 : q₀ = 0
      · simpa [hq0] using hLK_pos
      · exact lt_of_lt_of_le (mul_lt_of_lt_one_left (norm_pos_iff.mpr hq0) hlt1) hq₀
    exact le_of_tendsto (hcont_fd.tendsto.comp htend) (Eventually.of_forall hle_seq)

/-- Proposition 4.4 (`C^k` regularity): if `g` is `C^k` (`1 ≤ k ≤ ∞`) and `L`-Lipschitz under
Equation (4.3), then `q_AC` is `C^k`. -/
theorem RigidTable.contDiff_tiltAC (T : RigidTable) {g : ℂ → ℝ} {L : NNReal} {k : WithTop ℕ∞}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (hgk : ContDiff ℝ k g) (hk : 1 ≤ k) :
    ContDiff ℝ k (T.tiltAC g hg hL) := by
  rw [contDiff_iff_contDiffAt]
  intro θ₀
  set q₀ := T.tiltAC g hg hL θ₀
  let Ψ : ℝ × ℂ → ℝ × ℂ := fun p ↦ (p.1, T.hoverMap g p.1 p.2 - p.2)
  have hΨ_cd : ContDiffAt ℝ k Ψ (θ₀, q₀) :=
    contDiff_fst.contDiffAt.prodMk
      ((contDiffAt_hoverMap_pair T hgk (T.norm_tiltAC_lt_one hg hL θ₀)).sub contDiff_snd.contDiffAt)
  have hk0 : k ≠ 0 := by
    intro h0; rw [h0] at hk; exact absurd hk (by decide)
  have hΨ_diff : DifferentiableAt ℝ Ψ (θ₀, q₀) := hΨ_cd.differentiableAt hk0
  set DΨ : ℝ × ℂ →L[ℝ] ℝ × ℂ := fderiv ℝ Ψ (θ₀, q₀)
  have hDΨ_has : HasFDerivAt Ψ DΨ (θ₀, q₀) := hΨ_diff.hasFDerivAt
  -- Compute the block-triangular action of `DΨ`
  have hDΨ_fst : ∀ v : ℝ × ℂ, (DΨ v).1 = v.1 := by
    intro v
    have h1 : HasFDerivAt (Prod.fst ∘ Ψ) (ContinuousLinearMap.fst ℝ ℝ ℂ) (θ₀, q₀) :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (Prod.fst ∘ Ψ) ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp DΨ) (θ₀, q₀) :=
      hasFDerivAt_fst.comp (θ₀, q₀) hDΨ_has
    exact congrArg (fun f : ℝ × ℂ →L[ℝ] ℝ ↦ f v) (h2.unique h1)
  have hDΨ_snd_zero : ∀ w : ℂ, (DΨ (0, w)).2 = fderiv ℝ (T.hoverMap g θ₀) q₀ w - w := by
    intro w
    have hcomp : HasFDerivAt (fun q : ℂ ↦ (Ψ (θ₀, q)).2)
        ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (DΨ.comp (ContinuousLinearMap.inr ℝ ℝ ℂ))) q₀ :=
      hasFDerivAt_snd.comp q₀
        (hDΨ_has.comp q₀ ((hasFDerivAt_const θ₀ q₀).prodMk (hasFDerivAt_id q₀)))
    have hq_diff : DifferentiableAt ℝ (T.hoverMap g θ₀) q₀ :=
      ((contDiffAt_hoverMap_pair T hgk (T.norm_tiltAC_lt_one hg hL θ₀)).comp q₀
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt hk0
    have hdirect : HasFDerivAt (fun q : ℂ ↦ (Ψ (θ₀, q)).2)
        (fderiv ℝ (T.hoverMap g θ₀) q₀ - ContinuousLinearMap.id ℝ ℂ) q₀ :=
      hq_diff.hasFDerivAt.sub (hasFDerivAt_id q₀)
    exact congrArg (fun f : ℂ →L[ℝ] ℂ ↦ f w) (hcomp.unique hdirect)
  have hDΨ_inj : Function.Injective DΨ.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, w⟩ hv
    change DΨ (a, w) = 0 at hv
    have ha : a = 0 := by
      have h1 := congrArg Prod.fst hv
      rw [hDΨ_fst] at h1
      exact h1
    subst ha
    have hw0 : fderiv ℝ (T.hoverMap g θ₀) q₀ w - w = 0 := by
      have h2 := congrArg Prod.snd hv
      rw [hDΨ_snd_zero] at h2
      exact h2
    have hnorm : ‖w‖ ≤ T.hoverLambda L * ‖w‖ := by
      have heq : w = fderiv ℝ (T.hoverMap g θ₀) q₀ w := (sub_eq_zero.mp hw0).symm
      calc
        ‖w‖ = ‖fderiv ℝ (T.hoverMap g θ₀) q₀ w‖ := by rw [← heq]
        _ ≤ ‖fderiv ℝ (T.hoverMap g θ₀) q₀‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ T.hoverLambda L * ‖w‖ :=
            mul_le_mul_of_nonneg_right
              (opNorm_fderiv_hoverMap_le T hg hL hgk hk θ₀ (T.norm_tiltAC_le hg hL θ₀))
              (norm_nonneg w)
    have hw : w = 0 := by
      have hlt : T.hoverLambda L < 1 := hL.2.2
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])
    exact Prod.ext rfl hw
  let eDΨ : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
    (LinearEquiv.ofInjectiveEndo DΨ.toLinearMap hDΨ_inj).toContinuousLinearEquiv
  have heDΨ_has : HasFDerivAt Ψ (eDΨ : ℝ × ℂ →L[ℝ] ℝ × ℂ) (θ₀, q₀) := by
    have heq : (eDΨ : ℝ × ℂ →L[ℝ] ℝ × ℂ) = DΨ := by ext v <;> rfl
    rwa [heq]
  have hinv_cd : ContDiffAt ℝ k (hΨ_cd.localInverse heDΨ_has hk0) (Ψ (θ₀, q₀)) :=
    hΨ_cd.to_localInverse heDΨ_has hk0
  have hΨ0 : Ψ (θ₀, q₀) = (θ₀, 0) := by
    simp [Ψ, q₀, T.hoverMap_tiltAC]
  have hleft : ∀ᶠ p : ℝ × ℂ in 𝓝 (θ₀, q₀), hΨ_cd.localInverse heDΨ_has hk0 (Ψ p) = p := by
    have hstrict := hΨ_cd.hasStrictFDerivAt heDΨ_has hk0
    exact hstrict.eventually_left_inverse
  have hcurve : Tendsto (fun θ : ℝ ↦ (θ, T.tiltAC g hg hL θ)) (𝓝 θ₀) (𝓝 (θ₀, q₀)) :=
    continuous_id.continuousAt.tendsto.prodMk_nhds (T.continuous_tiltAC hg hL).continuousAt.tendsto
  have hev_eq : (fun θ : ℝ ↦ T.tiltAC g hg hL θ) =ᶠ[𝓝 θ₀]
      fun θ : ℝ ↦ (hΨ_cd.localInverse heDΨ_has hk0 (θ, 0)).2 := by
    filter_upwards [hcurve.eventually hleft] with θ hθ
    have hΨθ : Ψ (θ, T.tiltAC g hg hL θ) = (θ, 0) := by
      simp [Ψ, T.hoverMap_tiltAC]
    rw [hΨθ] at hθ
    exact (congrArg Prod.snd hθ).symm
  have hcomp_cd : ContDiffAt ℝ k (fun θ : ℝ ↦ (hΨ_cd.localInverse heDΨ_has hk0 (θ, 0)).2) θ₀ := by
    rw [hΨ0] at hinv_cd
    exact contDiff_snd.contDiffAt.comp θ₀
      (hinv_cd.comp θ₀ (contDiffAt_id.prodMk (contDiffAt_const (c := (0 : ℂ)))))
  exact hcomp_cd.congr_of_eventuallyEq hev_eq

/-- Proposition 4.4 (`C^k` regularity of height): if `g` is `C^k` (`1 ≤ k ≤ ∞`) and `L`-Lipschitz
under Equation (4.3), then `c_AC` is `C^k`. -/
theorem RigidTable.contDiff_heightAC (T : RigidTable) {g : ℂ → ℝ} {L : NNReal} {k : WithTop ℕ∞}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (hgk : ContDiff ℝ k g) (hk : 1 ≤ k) :
    ContDiff ℝ k (T.heightAC g hg hL) := by
  rw [contDiff_iff_contDiffAt]
  intro θ₀
  have hq := (T.contDiff_tiltAC hg hL hgk hk).contDiffAt (x := θ₀)
  have hp : ContDiffAt ℝ k (fun θ : ℝ ↦ (θ, T.tiltAC g hg hL θ)) θ₀ := contDiffAt_id.prodMk hq
  have hx : ContDiffAt ℝ k (fun θ : ℝ ↦ footHoriz (rot θ * T.foot .A) (T.tiltAC g hg hL θ)) θ₀ :=
    (contDiffAt_footHoriz_pair (T.foot .A) (T.norm_tiltAC_lt_one hg hL θ₀)).comp θ₀ hp
  have hu : ContDiffAt ℝ k (fun θ : ℝ ↦ rot θ * T.foot .A) θ₀ :=
    ((contDiff_rot k).mul contDiff_const).contDiffAt
  exact (hgk.contDiffAt.comp θ₀ hx).sub (hu.inner ℝ hq)

/-! ### 4. Wobbling Function, Lemma 4.7, Propositions 4.8, 4.9, and 4.10 -/

/-- The rigid wobbling function `w_AC(θ)` (Definition 4.6, `§4.2`, lines 551–553): the common
signed height `z_B - g(x_B) = z_D - g(x_D)` of feet `B` and `D` above the terrain in the equal
hovering position with respect to `AC`. -/
@[expose]
noncomputable def RigidTable.wobbleAC (T : RigidTable) (g : ℂ → ℝ) {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (θ : ℝ) : ℝ :=
  footHeight (rot θ * T.foot .B) (T.tiltAC g hg hL θ) (T.heightAC g hg hL θ) -
    g (footHoriz (rot θ * T.foot .B) (T.tiltAC g hg hL θ))

/-- The equal hovering center height `c_BD(θ)` with respect to `BD` (Proposition 4.9). -/
@[expose]
noncomputable def RigidTable.heightBD (T : RigidTable) (g : ℂ → ℝ) {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (θ : ℝ) : ℝ :=
  T.heightAC g hg hL θ - T.wobbleAC g hg hL θ

/-- The rigid wobbling function `w_BD(θ)` with respect to `BD` (Definition 4.6). -/
@[expose]
noncomputable def RigidTable.wobbleBD (T : RigidTable) (g : ℂ → ℝ) {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (θ : ℝ) : ℝ :=
  footHeight (rot θ * T.foot .A) (T.tiltAC g hg hL θ) (T.heightBD g hg hL θ) -
    g (footHoriz (rot θ * T.foot .A) (T.tiltAC g hg hL θ))

/-- Proposition 4.9 (`§4.2`, lines 579–584) and Remark 4.5(b): the equal hovering positions with
respect to `AC` and `BD` share the same tilt `q_BD(θ) = q_AC(θ)`, have center heights related by
`c_BD(θ) = c_AC(θ) - w_AC(θ)`, and satisfy `w_BD(θ) = -w_AC(θ)`. -/
theorem RigidTable.equalHoveringBD_of_AC (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (θ : ℝ) :
    T.IsEqualHoveringBD g θ (T.tiltAC g hg hL θ) (T.heightBD g hg hL θ) ∧
      (∀ q c, T.IsEqualHoveringBD g θ q c →
        q = T.tiltAC g hg hL θ ∧ c = T.heightBD g hg hL θ) ∧
      T.wobbleBD g hg hL θ = -T.wobbleAC g hg hL θ := by
  have hAC := T.isEqualHoveringAC_tiltAC hg hL θ
  rcases hAC with ⟨hq, hA, hC, hBD⟩
  have hBD_pos : T.IsEqualHoveringBD g θ (T.tiltAC g hg hL θ) (T.heightBD g hg hL θ) := by
    refine ⟨hq, ?_, ?_, ?_⟩ <;>
      simp only [RigidTable.heightBD, RigidTable.wobbleAC, footHeight_eq] at hA hC hBD ⊢ <;>
      linarith
  refine ⟨hBD_pos, ?_, ?_⟩
  · intro q c h
    rw [T.isEqualHoveringBD_iff] at h
    have hqeq := T.eq_tiltAC_of_hoverMap_eq hg hL θ h.1 h.2.1
    subst hqeq
    refine ⟨rfl, ?_⟩
    simp only [RigidTable.heightBD, RigidTable.wobbleAC, footHeight_eq] at h ⊢
    linarith [h.2.2]
  · simp only [RigidTable.wobbleBD, RigidTable.heightBD, RigidTable.wobbleAC, footHeight_eq] at hA ⊢
    linarith

/-- Proposition 4.8 (`§4.2`, lines 569–577): exact formula
`w_AC(θ) = ∑_E c_E g(x_E(θ))` in terms of actual shadowed foot positions `x_E(θ)`. -/
theorem RigidTable.wobbleAC_eq_sum (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (θ : ℝ) :
    T.wobbleAC g hg hL θ =
      ∑ E : TableLeg, T.cWeight E * g (footHoriz (rot θ * T.foot E) (T.tiltAC g hg hL θ)) := by
  have hAC := T.isEqualHoveringAC_tiltAC hg hL θ
  rcases hAC with ⟨_, hA, hC, hBD⟩
  have hplane := T.coplanar_heights_eq θ (T.tiltAC g hg hL θ) (T.heightAC g hg hL θ)
  have hwB : footHeight (rot θ * T.foot .B) (T.tiltAC g hg hL θ) (T.heightAC g hg hL θ) =
      g (footHoriz (rot θ * T.foot .B) (T.tiltAC g hg hL θ)) + T.wobbleAC g hg hL θ := by
    simp [RigidTable.wobbleAC]
  have hwD : footHeight (rot θ * T.foot .D) (T.tiltAC g hg hL θ) (T.heightAC g hg hL θ) =
      g (footHoriz (rot θ * T.foot .D) (T.tiltAC g hg hL θ)) + T.wobbleAC g hg hL θ := by
    simp only [RigidTable.wobbleAC]; linarith
  have huniv : (Finset.univ : Finset TableLeg) = {.A, .B, .C, .D} := rfl
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, RigidTable.cWeight_A, RigidTable.cWeight_B,
    RigidTable.cWeight_C, RigidTable.cWeight_D]
  rw [hA, hC, hwB, hwD] at hplane
  linarith

/-- Proposition 4.8 in expanded four-term form (`§4.2`, line 572). -/
theorem RigidTable.wobbleAC_eq (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (θ : ℝ) :
    T.wobbleAC g hg hL θ =
      T.τ * g (footHoriz (rot θ * T.foot .A) (T.tiltAC g hg hL θ)) +
        (1 - T.τ) * g (footHoriz (rot θ * T.foot .C) (T.tiltAC g hg hL θ)) -
        T.μ * g (footHoriz (rot θ * T.foot .B) (T.tiltAC g hg hL θ)) -
        (1 - T.μ) * g (footHoriz (rot θ * T.foot .D) (T.tiltAC g hg hL θ)) := by
  rw [T.wobbleAC_eq_sum hg hL θ]
  have huniv : (Finset.univ : Finset TableLeg) = {.A, .B, .C, .D} := rfl
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, RigidTable.cWeight_A, RigidTable.cWeight_B,
    RigidTable.cWeight_C, RigidTable.cWeight_D]
  ring

/-- Continuity of `w_AC` (`§4.2`, line 555). -/
theorem RigidTable.continuous_wobbleAC (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) :
    Continuous (T.wobbleAC g hg hL) := by
  have hq := T.continuous_tiltAC hg hL
  have hc := T.continuous_heightAC hg hL
  have hu : Continuous (fun θ : ℝ ↦ rot θ * T.foot .B) := continuous_rot.mul continuous_const
  have hf : Continuous (fun θ : ℝ ↦ fHalf (‖T.tiltAC g hg hL θ‖ ^ 2)) := by
    refine continuous_const.div ?_
      (fun θ ↦ by linarith [Real.sqrt_nonneg (1 - ‖T.tiltAC g hg hL θ‖ ^ 2)])
    exact continuous_const.add (Real.continuous_sqrt.comp (continuous_const.sub (hq.norm.pow 2)))
  have hx : Continuous (fun θ : ℝ ↦ footHoriz (rot θ * T.foot .B) (T.tiltAC g hg hL θ)) :=
    hu.sub ((hf.mul (hu.inner hq)).smul hq)
  exact (hc.add (hu.inner hq)).sub (hg.continuous.comp hx)

/-- `w_AC` is `2π`-periodic. -/
theorem RigidTable.wobbleAC_periodic (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) :
    Function.Periodic (T.wobbleAC g hg hL) (2 * Real.pi) := by
  intro θ
  simp only [RigidTable.wobbleAC, rot_add_two_pi, T.tiltAC_periodic hg hL θ,
    T.heightAC_periodic hg hL θ]

/-- Lemma 4.7 (`§4.2`, lines 557–567): under Equation (4.3), at any angle `θ`, the following are
equivalent: (a) there is a position `(θ, q, c)` (`‖q‖ < 1`) with all four feet on the ground,
(b) `w_AC(θ) = 0`, and (c) `w_BD(θ) = 0`. -/
theorem RigidTable.four_feet_iff_wobbleAC_eq_zero (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (θ : ℝ) :
    ((∃ (q : ℂ) (c : ℝ), T.IsOnGround g θ q c) ↔ T.wobbleAC g hg hL θ = 0) ∧
      (T.wobbleAC g hg hL θ = 0 ↔ T.wobbleBD g hg hL θ = 0) := by
  have h49 := (T.equalHoveringBD_of_AC hg hL θ).2.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨q, c, hq, hfeet⟩
    have hAC : T.IsEqualHoveringAC g θ q c :=
      ⟨hq, hfeet .A, hfeet .C, by rw [hfeet .B, hfeet .D, sub_self, sub_self]⟩
    have huniq := (T.existsUnique_equalHoveringAC hg hL θ).unique (y₁ := (q, c))
      (y₂ := (T.tiltAC g hg hL θ, T.heightAC g hg hL θ)) hAC
      (T.isEqualHoveringAC_tiltAC hg hL θ)
    have hqeq : q = T.tiltAC g hg hL θ := congrArg Prod.fst huniq
    have hceq : c = T.heightAC g hg hL θ := congrArg Prod.snd huniq
    rw [RigidTable.wobbleAC, ← hqeq, ← hceq, hfeet .B, sub_self]
  · intro hw0
    refine ⟨T.tiltAC g hg hL θ, T.heightAC g hg hL θ, ?_, ?_⟩
    · exact T.norm_tiltAC_lt_one hg hL θ
    · have hAC := T.isEqualHoveringAC_tiltAC hg hL θ
      intro E
      cases E
      · exact hAC.2.1
      · exact sub_eq_zero.mp hw0
      · exact hAC.2.2.1
      · rw [RigidTable.wobbleAC] at hw0
        linarith [hAC.2.2.2]
  · rw [h49, neg_eq_zero]

/-- The idealised wobbling function
`F_0(θ) = ∑_E c_E g(R_θ a_E) = τ g(R_θ a_A) + (1 - τ) g(R_θ a_C)
- μ g(R_θ a_B) - (1 - μ) g(R_θ a_D)`
(`§1.1`, Proposition 4.10). -/
@[expose]
noncomputable def RigidTable.idealWobble (T : RigidTable) (g : ℂ → ℝ) (θ : ℝ) : ℝ :=
  ∑ E : TableLeg, T.cWeight E * g (rot θ * T.foot E)

theorem RigidTable.idealWobble_eq (T : RigidTable) (g : ℂ → ℝ) (θ : ℝ) :
    T.idealWobble g θ =
      T.τ * g (rot θ * T.foot .A) + (1 - T.τ) * g (rot θ * T.foot .C) -
        T.μ * g (rot θ * T.foot .B) - (1 - T.μ) * g (rot θ * T.foot .D) := by
  rw [RigidTable.idealWobble]
  have huniv : (Finset.univ : Finset TableLeg) = {.A, .B, .C, .D} := rfl
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, RigidTable.cWeight_A, RigidTable.cWeight_B,
    RigidTable.cWeight_C, RigidTable.cWeight_D]
  ring

theorem RigidTable.continuous_idealWobble (T : RigidTable) {g : ℂ → ℝ} (hg : Continuous g) :
    Continuous (T.idealWobble g) := by
  have heq : T.idealWobble g = fun θ ↦
      T.τ * g (rot θ * T.foot .A) + (1 - T.τ) * g (rot θ * T.foot .C) -
        T.μ * g (rot θ * T.foot .B) - (1 - T.μ) * g (rot θ * T.foot .D) := by
    funext θ; exact T.idealWobble_eq g θ
  rw [heq]
  have hf : ∀ E : TableLeg, Continuous (fun θ : ℝ ↦ g (rot θ * T.foot E)) := fun E ↦
    hg.comp (continuous_rot.mul continuous_const)
  exact (((continuous_const.mul (hf .A)).add (continuous_const.mul (hf .C))).sub
    (continuous_const.mul (hf .B))).sub (continuous_const.mul (hf .D))

theorem RigidTable.idealWobble_periodic (T : RigidTable) (g : ℂ → ℝ) :
    Function.Periodic (T.idealWobble g) (2 * Real.pi) := by
  intro θ
  simp only [RigidTable.idealWobble, rot_add_two_pi]

/-- Proposition 4.10 (zero mean): `∫_0^{2π} F_0(θ) dθ = 0` for any continuous terrain `g`. -/
theorem RigidTable.integral_idealWobble (T : RigidTable) {g : ℂ → ℝ} (hg : Continuous g) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, T.idealWobble g θ = 0 := by
  have hint : ∀ E : TableLeg, IntervalIntegrable
      (fun θ : ℝ ↦ g (rot θ * T.foot E)) volume 0 (2 * Real.pi) := fun E ↦
    (hg.comp (continuous_rot.mul continuous_const)).intervalIntegrable _ _
  have hsum : ∫ θ in (0 : ℝ)..2 * Real.pi, T.idealWobble g θ =
      T.τ * (∫ θ in (0 : ℝ)..2 * Real.pi, g (rot θ * T.foot .A)) +
      (1 - T.τ) * (∫ θ in (0 : ℝ)..2 * Real.pi, g (rot θ * T.foot .C)) -
      T.μ * (∫ θ in (0 : ℝ)..2 * Real.pi, g (rot θ * T.foot .B)) -
      (1 - T.μ) * (∫ θ in (0 : ℝ)..2 * Real.pi, g (rot θ * T.foot .D)) := by
    have heq : T.idealWobble g = fun θ ↦
        T.τ * g (rot θ * T.foot .A) + (1 - T.τ) * g (rot θ * T.foot .C) -
          T.μ * g (rot θ * T.foot .B) - (1 - T.μ) * g (rot θ * T.foot .D) := by
      funext θ; exact T.idealWobble_eq g θ
    rw [heq]
    have hA := (hint .A).const_mul T.τ
    have hC := (hint .C).const_mul (1 - T.τ)
    have hB := (hint .B).const_mul T.μ
    have hD := (hint .D).const_mul (1 - T.μ)
    rw [intervalIntegral.integral_sub ((hA.add hC).sub hB) hD,
      intervalIntegral.integral_sub (hA.add hC) hB,
      intervalIntegral.integral_add hA hC,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have heq : ∀ E : TableLeg,
      ∫ θ in (0 : ℝ)..2 * Real.pi, g (rot θ * T.foot E) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, g (rot θ * (T.radius : ℂ)) := by
    intro E
    set α := Complex.arg (T.foot E)
    have hfoot : T.foot E = rot α * (T.radius : ℂ) := by
      have h := Complex.norm_mul_exp_arg_mul_I (T.foot E)
      rw [T.norm_foot E] at h
      simpa [rot_eq, mul_comm] using h.symm
    have hper : Function.Periodic (fun θ : ℝ ↦ g (rot θ * (T.radius : ℂ))) (2 * Real.pi) := by
      intro θ; simp [rot_add_two_pi]
    calc
      ∫ θ in (0 : ℝ)..2 * Real.pi, g (rot θ * T.foot E)
        = ∫ θ in (0 : ℝ)..2 * Real.pi, g (rot (θ + α) * (T.radius : ℂ)) := by
            congr 1; ext θ; rw [hfoot, rot_add, mul_assoc]
      _ = ∫ θ in (0 + α)..(2 * Real.pi + α), g (rot θ * (T.radius : ℂ)) :=
            intervalIntegral.integral_comp_add_right
              (fun θ : ℝ ↦ g (rot θ * (T.radius : ℂ))) α
      _ = ∫ θ in α..(α + 2 * Real.pi), g (rot θ * (T.radius : ℂ)) := by
            rw [zero_add, add_comm]
      _ = ∫ θ in (0 : ℝ)..(0 + 2 * Real.pi), g (rot θ * (T.radius : ℂ)) :=
            hper.intervalIntegral_add_eq α 0
      _ = ∫ θ in (0 : ℝ)..2 * Real.pi, g (rot θ * (T.radius : ℂ)) := by rw [zero_add]
  rw [hsum, heq .A, heq .C, heq .B, heq .D]
  ring

/-- Proposition 4.10 (`§4.2`, lines 588–600): third-order comparison bound
`|w_AC(θ) - F_0(θ)| ≤ 2 r K² L³ / (1 + √(1 - (LK)²)) ≤ 4(2 - √3) r K² L³`. -/
theorem RigidTable.abs_wobbleAC_sub_idealWobble_le (T : RigidTable) {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzWith L g) (hL : T.SmallL L) (θ : ℝ) :
    |T.wobbleAC g hg hL θ - T.idealWobble g θ| ≤
        2 * T.radius * T.K ^ 2 * (L : ℝ) ^ 3 / (1 + Real.sqrt (1 - ((L : ℝ) * T.K) ^ 2)) ∧
      2 * T.radius * T.K ^ 2 * (L : ℝ) ^ 3 / (1 + Real.sqrt (1 - ((L : ℝ) * T.K) ^ 2)) ≤
        4 * (2 - Real.sqrt 3) * T.radius * T.K ^ 2 * (L : ℝ) ^ 3 := by
  have hlip : ∀ x y : ℂ, |g x - g y| ≤ (L : ℝ) * ‖x - y‖ := by
    intro x y
    have h := hg.dist_le_mul x y
    simpa [Real.dist_eq, Complex.dist_eq] using h
  have h1 : |T.wobbleAC g hg hL θ - T.idealWobble g θ| ≤
      2 * T.radius * T.K ^ 2 * (L : ℝ) ^ 3 / (1 + Real.sqrt (1 - ((L : ℝ) * T.K) ^ 2)) := by
    rw [T.wobbleAC_eq_sum hg hL θ, RigidTable.idealWobble, ← Finset.sum_sub_distrib]
    calc
      |∑ E : TableLeg, (T.cWeight E * g (footHoriz (rot θ * T.foot E) (T.tiltAC g hg hL θ)) -
          T.cWeight E * g (rot θ * T.foot E))|
        ≤ ∑ E : TableLeg, |T.cWeight E * g (footHoriz (rot θ * T.foot E) (T.tiltAC g hg hL θ)) -
            T.cWeight E * g (rot θ * T.foot E)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ E : TableLeg, |T.cWeight E| *
            |g (footHoriz (rot θ * T.foot E) (T.tiltAC g hg hL θ)) - g (rot θ * T.foot E)| := by
          refine Finset.sum_congr rfl fun E _ ↦ by rw [← mul_sub, abs_mul]
      _ ≤ ∑ E : TableLeg, |T.cWeight E| *
            ((L : ℝ) * (T.radius * ((L : ℝ) * T.K) ^ 2 /
              (1 + Real.sqrt (1 - ((L : ℝ) * T.K) ^ 2)))) := by
          refine Finset.sum_le_sum fun E _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc
            |g (footHoriz (rot θ * T.foot E) (T.tiltAC g hg hL θ)) - g (rot θ * T.foot E)|
              ≤ (L : ℝ) * ‖footHoriz (rot θ * T.foot E) (T.tiltAC g hg hL θ) -
                  rot θ * T.foot E‖ := hlip _ _
            _ = (L : ℝ) * ‖tiltShift (rot θ * T.foot E) (T.tiltAC g hg hL θ)‖ := by
                rw [footHoriz_eq, sub_sub_cancel_left, norm_neg]
            _ ≤ (L : ℝ) * (T.radius * ((L : ℝ) * T.K) ^ 2 /
                  (1 + Real.sqrt (1 - ((L : ℝ) * T.K) ^ 2))) := by
                gcongr
                exact (norm_tiltShift_le (by rw [norm_rot_mul, T.norm_foot]) hL.2.1
                  (T.norm_tiltAC_le hg hL θ)).1
      _ = (∑ E : TableLeg, |T.cWeight E|) *
            ((L : ℝ) * (T.radius * ((L : ℝ) * T.K) ^ 2 /
              (1 + Real.sqrt (1 - ((L : ℝ) * T.K) ^ 2)))) := (Finset.sum_mul ..).symm
      _ = 2 * T.radius * T.K ^ 2 * (L : ℝ) ^ 3 / (1 + Real.sqrt (1 - ((L : ℝ) * T.K) ^ 2)) := by
          rw [T.sum_abs_cWeight]; ring
  have h2 : 2 * T.radius * T.K ^ 2 * (L : ℝ) ^ 3 / (1 + Real.sqrt (1 - ((L : ℝ) * T.K) ^ 2)) ≤
      4 * (2 - Real.sqrt 3) * T.radius * T.K ^ 2 * (L : ℝ) ^ 3 := by
    have hle := (norm_tiltShift_le (u := (T.radius : ℂ)) (q := 0) (r := T.radius)
      (t := (L : ℝ) * T.K) (by simp [abs_of_pos T.radius_pos]) hL.2.1
      (by simp only [norm_zero]; exact mul_nonneg (NNReal.coe_nonneg L) T.K_pos.le)).2
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * (L : ℝ) by positivity)
    calc
      2 * T.radius * T.K ^ 2 * (L : ℝ) ^ 3 / (1 + Real.sqrt (1 - ((L : ℝ) * T.K) ^ 2))
        = (2 * (L : ℝ)) * (T.radius * ((L : ℝ) * T.K) ^ 2 /
            (1 + Real.sqrt (1 - ((L : ℝ) * T.K) ^ 2))) := by ring
      _ ≤ (2 * (L : ℝ)) * (2 * (2 - Real.sqrt 3) * T.radius * ((L : ℝ) * T.K) ^ 2) := hmul
      _ = 4 * (2 - Real.sqrt 3) * T.radius * T.K ^ 2 * (L : ℝ) ^ 3 := by ring
  exact ⟨h1, h2⟩

/-! ### 5. Corollary 4.11 and Theorem A -/

/-- A continuous `2π`-periodic function with integral `0` on `[0, 2π]` that is not identically
zero takes both strictly positive and strictly negative values. -/
theorem exists_pos_and_neg_of_integral_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi))
    (hint : ∫ θ in (0 : ℝ)..2 * Real.pi, f θ = 0)
    (hne : ∃ θ₀, f θ₀ ≠ 0) :
    (∃ θ₁, 0 < f θ₁) ∧ (∃ θ₂, f θ₂ < 0) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Shift `θ₀` into `[0, 2π]`
  obtain ⟨θ₀, hθ₀⟩ := hne
  let k : ℤ := ⌊θ₀ / (2 * Real.pi)⌋
  let θ₀' : ℝ := θ₀ - k * (2 * Real.pi)
  have hθ₀'_mem : θ₀' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have h1 := Int.floor_le (θ₀ / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one (θ₀ / (2 * Real.pi))
    constructor
    · have : (k : ℝ) * (2 * Real.pi) ≤ θ₀ := (le_div_iff₀ h2pi).mp h1
      linarith
    · have : θ₀ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp h2
      linarith
  have hθ₀'_val : f θ₀' = f θ₀ := by
    have h := hper.int_mul (-k) θ₀
    simpa [θ₀', sub_eq_add_neg, add_comm] using h
  have hθ₀'_ne : f θ₀' ≠ 0 := hθ₀'_val ▸ hθ₀
  constructor
  · by_contra hall
    push Not at hall
    have hnonneg : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ -f θ := fun θ _ ↦
      neg_nonneg.mpr (hall θ)
    have hint_neg : ∫ θ in (0 : ℝ)..2 * Real.pi, (-f θ) = 0 := by
      rw [intervalIntegral.integral_neg, hint, neg_zero]
    have hneg_zero : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), -f θ = 0 := by
      intro θ hθ
      by_contra hne0
      have hpos : 0 < -f θ := lt_of_le_of_ne (hnonneg θ hθ) (Ne.symm hne0)
      have hopen : IsOpen {x : ℝ | 0 < -f x} := isOpen_lt continuous_const hf.neg
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen θ hpos
      let a := max 0 (θ - δ / 2)
      let b := min (2 * Real.pi) (θ + δ / 2)
      have hab : a < b := by
        simp only [a, b, lt_min_iff, max_lt_iff]
        exact ⟨⟨h2pi, by linarith [hθ.2, hδ]⟩, ⟨by linarith [hθ.1, hδ], by linarith [hδ]⟩⟩
      have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) (2 * Real.pi) :=
        fun x hx ↦ ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
      have hsub_ball : Set.Icc a b ⊆ Metric.ball θ δ := by
        intro x hx
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hx1 : θ - δ / 2 ≤ x := (le_max_right _ _).trans hx.1
        have hx2 : x ≤ θ + δ / 2 := hx.2.trans (min_le_right _ _)
        constructor <;> linarith
      obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.mpr hab.le) hf.neg.continuousOn
      have hm_pos : 0 < -f x₀ := hball (hsub_ball hx₀)
      have hint_ab : (b - a) * (-f x₀) ≤ ∫ x in a..b, (-f x) := by
        calc
          (b - a) * (-f x₀) = ∫ _ in a..b, (-f x₀) := by simp
          _ ≤ ∫ x in a..b, (-f x) :=
              intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
                (hf.neg.intervalIntegrable _ _) fun x hx ↦ hmin hx
      have hint_0a : 0 ≤ ∫ x in (0 : ℝ)..a, (-f x) :=
        intervalIntegral.integral_nonneg (le_max_left _ _) fun x hx ↦
          hnonneg x ⟨hx.1, hx.2.trans (hab.le.trans (min_le_left _ _))⟩
      have hint_b2 : 0 ≤ ∫ x in b..(2 * Real.pi), (-f x) :=
        intervalIntegral.integral_nonneg (min_le_left _ _) fun x hx ↦
          hnonneg x ⟨((le_max_left _ _).trans hab.le).trans hx.1, hx.2⟩
      have hsplit : ∫ x in (0 : ℝ)..2 * Real.pi, (-f x) =
          (∫ x in (0 : ℝ)..a, (-f x)) + (∫ x in a..b, (-f x)) +
            (∫ x in b..(2 * Real.pi), (-f x)) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hf.neg.intervalIntegrable (μ := MeasureTheory.volume) (a := 0) (b := a))
          (hf.neg.intervalIntegrable (μ := MeasureTheory.volume) (a := a) (b := b))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hf.neg.intervalIntegrable (μ := MeasureTheory.volume) (a := 0) (b := b))
          (hf.neg.intervalIntegrable (μ := MeasureTheory.volume) (a := b) (b := 2 * Real.pi))
        exact (h1 ▸ h2).symm
      have hpos_prod : 0 < (b - a) * (-f x₀) := mul_pos (sub_pos.mpr hab) hm_pos
      linarith
    exact hθ₀'_ne (neg_eq_zero.mp (hneg_zero θ₀' hθ₀'_mem))
  · by_contra hall
    push Not at hall
    have hnonneg : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f θ := fun θ _ ↦ hall θ
    have hzero : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), f θ = 0 := by
      intro θ hθ
      by_contra hne0
      have hpos : 0 < f θ := lt_of_le_of_ne (hnonneg θ hθ) (Ne.symm hne0)
      have hopen : IsOpen {x : ℝ | 0 < f x} := isOpen_lt continuous_const hf
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen θ hpos
      let a := max 0 (θ - δ / 2)
      let b := min (2 * Real.pi) (θ + δ / 2)
      have hab : a < b := by
        simp only [a, b, lt_min_iff, max_lt_iff]
        exact ⟨⟨h2pi, by linarith [hθ.2, hδ]⟩, ⟨by linarith [hθ.1, hδ], by linarith [hδ]⟩⟩
      have hsub_ball : Set.Icc a b ⊆ Metric.ball θ δ := by
        intro x hx
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hx1 : θ - δ / 2 ≤ x := (le_max_right _ _).trans hx.1
        have hx2 : x ≤ θ + δ / 2 := hx.2.trans (min_le_right _ _)
        constructor <;> linarith
      obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.mpr hab.le) hf.continuousOn
      have hm_pos : 0 < f x₀ := hball (hsub_ball hx₀)
      have hint_ab : (b - a) * f x₀ ≤ ∫ x in a..b, f x := by
        calc
          (b - a) * f x₀ = ∫ _ in a..b, f x₀ := by simp
          _ ≤ ∫ x in a..b, f x :=
              intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
                (hf.intervalIntegrable _ _) fun x hx ↦ hmin hx
      have hint_0a : 0 ≤ ∫ x in (0 : ℝ)..a, f x :=
        intervalIntegral.integral_nonneg (le_max_left _ _) fun x hx ↦
          hnonneg x ⟨hx.1, hx.2.trans (hab.le.trans (min_le_left _ _))⟩
      have hint_b2 : 0 ≤ ∫ x in b..(2 * Real.pi), f x :=
        intervalIntegral.integral_nonneg (min_le_left _ _) fun x hx ↦
          hnonneg x ⟨((le_max_left _ _).trans hab.le).trans hx.1, hx.2⟩
      have hsplit : ∫ x in (0 : ℝ)..2 * Real.pi, f x =
          (∫ x in (0 : ℝ)..a, f x) + (∫ x in a..b, f x) +
            (∫ x in b..(2 * Real.pi), f x) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
      have hpos_prod : 0 < (b - a) * f x₀ := mul_pos (sub_pos.mpr hab) hm_pos
      linarith
    exact hθ₀'_ne (hzero θ₀' hθ₀'_mem)

/-- Corollary 4.11 (`§4.2`, lines 602–611): if `g₁ : ℂ → ℝ` is Lipschitz and its idealised
wobbling function `F_0^{(1)}` is not identically zero, then there exists `ε₀ > 0` such that for
every `0 < ε ≤ ε₀`, the table can be stabilized by rotating it on the terrain `ε g₁`. -/
theorem RigidTable.exists_stabilized_of_idealWobble_ne_zero (T : RigidTable) {g₁ : ℂ → ℝ}
    {L₁ : NNReal} (hg₁ : LipschitzWith L₁ g₁) (hne : ∃ θ₀, T.idealWobble g₁ θ₀ ≠ 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → T.CanBeStabilized (fun z ↦ ε * g₁ z) := by
  obtain ⟨⟨θ₁, hpos⟩, ⟨θ₂, hneg⟩⟩ := exists_pos_and_neg_of_integral_zero
    (T.continuous_idealWobble hg₁.continuous) (T.idealWobble_periodic g₁)
    (T.integral_idealWobble hg₁.continuous) hne
  set m : ℝ := min (T.idealWobble g₁ θ₁) (-T.idealWobble g₁ θ₂)
  have hm_pos : 0 < m := lt_min hpos (neg_pos.mpr hneg)
  have hconst_pos : 0 < 4 * (2 - Real.sqrt 3) * T.radius * T.K ^ 2 := by
    have h23 : Real.sqrt 3 < 2 := by
      have : (Real.sqrt 3) ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    have hK : 0 < T.K := T.K_pos
    have hr : 0 < T.radius := T.radius_pos
    positivity
  set M : ℝ := (L₁ : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  set C1 : ℝ := 1 / (2 * M * T.K)
  set C2 : ℝ := Real.sqrt (Real.sqrt 3 * T.dMin / (8 * T.radius)) / (M * T.K)
  set C3 : ℝ := Real.sqrt (m / (8 * (2 - Real.sqrt 3) * T.radius * T.K ^ 2 * M ^ 3))
  have hC1_pos : 0 < C1 := by
    have hK := T.K_pos; positivity
  have hC2_pos : 0 < C2 := by
    have hK := T.K_pos; have hr := T.radius_pos; have hd := T.dMin_pos; positivity
  have hC3_pos : 0 < C3 := by
    have h23 : 0 < 2 - Real.sqrt 3 := by
      have : (Real.sqrt 3) ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    have hK := T.K_pos; have hr := T.radius_pos; positivity
  refine ⟨min C1 (min C2 C3), lt_min hC1_pos (lt_min hC2_pos hC3_pos), fun ε hε hε_le ↦ ?_⟩
  have hεC1 : ε ≤ C1 := hε_le.trans (min_le_left _ _)
  have hεC2 : ε ≤ C2 := hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεC3 : ε ≤ C3 := hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  let Lε : NNReal := ⟨ε * (L₁ : ℝ), by positivity⟩
  have hgε : LipschitzWith Lε (fun z ↦ ε * g₁ z) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have h := hg₁.dist_le_mul x y
    simp only [Real.dist_eq, Lε] at h ⊢
    rw [← mul_sub, abs_mul, abs_of_pos hε]
    calc
      ε * |g₁ x - g₁ y| ≤ ε * ((L₁ : ℝ) * dist x y) := mul_le_mul_of_nonneg_left h hε.le
      _ = ε * (L₁ : ℝ) * dist x y := by ring
  have hL1_lt_M : (L₁ : ℝ) < M := by simp [M]
  have hLε_small : T.SmallL Lε := by
    refine ⟨NNReal.coe_nonneg Lε, ?_, ?_⟩
    · have h1 : ε * M * T.K ≤ 1 / 2 := by
        have hK := T.K_pos
        have := (le_div_iff₀ (show 0 < 2 * M * T.K by positivity)).mp hεC1
        linarith
      have h2 : (Lε : ℝ) * T.K ≤ ε * M * T.K := by
        have hK := T.K_pos
        change (ε * (L₁ : ℝ)) * T.K ≤ ε * M * T.K
        nlinarith
      linarith
    · have hK := T.K_pos; have hr := T.radius_pos; have hd := T.dMin_pos
      have hsq : (ε * M * T.K) ^ 2 ≤ Real.sqrt 3 * T.dMin / (8 * T.radius) := by
        have h1 : ε * M * T.K ≤ Real.sqrt (Real.sqrt 3 * T.dMin / (8 * T.radius)) := by
          have := (le_div_iff₀ (show 0 < M * T.K by positivity)).mp hεC2
          linarith
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rwa [Real.sq_sqrt (by positivity)] at h2
      have h3 : ((Lε : ℝ) * T.K) ^ 2 ≤ (ε * M * T.K) ^ 2 := by
        have : (Lε : ℝ) * T.K ≤ ε * M * T.K := by
          change (ε * (L₁ : ℝ)) * T.K ≤ ε * M * T.K; nlinarith
        exact pow_le_pow_left₀ (by positivity) this 2
      have h4 : (4 / Real.sqrt 3) * (T.radius / T.dMin) * ((Lε : ℝ) * T.K) ^ 2 ≤
          (4 / Real.sqrt 3) * (T.radius / T.dMin) * (Real.sqrt 3 * T.dMin / (8 * T.radius)) := by
        gcongr
        exact h3.trans hsq
      have h5 : (4 / Real.sqrt 3) * (T.radius / T.dMin) *
          (Real.sqrt 3 * T.dMin / (8 * T.radius)) = 1 / 2 := by
        have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hsq3, hr.ne', hd.ne']
        ring
      linarith
  have herr_lt : 4 * (2 - Real.sqrt 3) * T.radius * T.K ^ 2 * (Lε : ℝ) ^ 3 < ε * m := by
    have hsq3 : ε ^ 2 ≤ m / (8 * (2 - Real.sqrt 3) * T.radius * T.K ^ 2 * M ^ 3) := by
      have h1 := pow_le_pow_left₀ hε.le hεC3 2
      have h23 : 0 < 2 - Real.sqrt 3 := by
        have : (Real.sqrt 3) ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 3]
      have hK := T.K_pos; have hr := T.radius_pos
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hden_pos : 0 < 8 * (2 - Real.sqrt 3) * T.radius * T.K ^ 2 * M ^ 3 := by
      have h23 : 0 < 2 - Real.sqrt 3 := by
        have : (Real.sqrt 3) ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 3]
      have hK := T.K_pos; have hr := T.radius_pos
      positivity
    have hmul := (le_div_iff₀ hden_pos).mp hsq3
    have hL3 : (Lε : ℝ) ^ 3 ≤ ε ^ 3 * M ^ 3 := by
      have h1 : (Lε : ℝ) ≤ ε * M := by change ε * (L₁ : ℝ) ≤ ε * M; nlinarith
      calc
        (Lε : ℝ) ^ 3 ≤ (ε * M) ^ 3 := pow_le_pow_left₀ (NNReal.coe_nonneg Lε) h1 3
        _ = ε ^ 3 * M ^ 3 := by ring
    have hbound : 4 * (2 - Real.sqrt 3) * T.radius * T.K ^ 2 * (Lε : ℝ) ^ 3 ≤ ε * m / 2 := by
      calc
        4 * (2 - Real.sqrt 3) * T.radius * T.K ^ 2 * (Lε : ℝ) ^ 3
          ≤ 4 * (2 - Real.sqrt 3) * T.radius * T.K ^ 2 * (ε ^ 3 * M ^ 3) :=
            mul_le_mul_of_nonneg_left hL3 hconst_pos.le
        _ = (ε / 2) * (ε ^ 2 * (8 * (2 - Real.sqrt 3) * T.radius * T.K ^ 2 * M ^ 3)) := by ring
        _ ≤ (ε / 2) * m := mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = ε * m / 2 := by ring
    linarith [mul_pos hε hm_pos]
  have hF_scale : ∀ θ, T.idealWobble (fun z ↦ ε * g₁ z) θ = ε * T.idealWobble g₁ θ := by
    intro θ
    simp only [RigidTable.idealWobble, Finset.mul_sum]
    refine Finset.sum_congr rfl fun E _ ↦ by ring
  have hw1 : 0 < T.wobbleAC (fun z ↦ ε * g₁ z) hgε hLε_small θ₁ := by
    have herr := (T.abs_wobbleAC_sub_idealWobble_le hgε hLε_small θ₁).1.trans
      (T.abs_wobbleAC_sub_idealWobble_le hgε hLε_small θ₁).2
    rw [hF_scale] at herr
    have hm1 : m ≤ T.idealWobble g₁ θ₁ := min_le_left _ _
    have hle1 : ε * m ≤ ε * T.idealWobble g₁ θ₁ := mul_le_mul_of_nonneg_left hm1 hε.le
    linarith [abs_sub_le_iff.mp herr]
  have hw2 : T.wobbleAC (fun z ↦ ε * g₁ z) hgε hLε_small θ₂ < 0 := by
    have herr := (T.abs_wobbleAC_sub_idealWobble_le hgε hLε_small θ₂).1.trans
      (T.abs_wobbleAC_sub_idealWobble_le hgε hLε_small θ₂).2
    rw [hF_scale] at herr
    have hm2 : m ≤ -T.idealWobble g₁ θ₂ := min_le_right _ _
    have hle2 : ε * m ≤ -(ε * T.idealWobble g₁ θ₂) := by nlinarith
    linarith [abs_sub_le_iff.mp herr]
  -- Apply IVT between `θ₁` and `θ₂`
  have hcont := T.continuous_wobbleAC hgε hLε_small
  have hzero : ∃ θ : ℝ, T.wobbleAC (fun z ↦ ε * g₁ z) hgε hLε_small θ = 0 := by
    rcases le_total θ₁ θ₂ with h12 | h21
    · obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' h12 hcont.continuousOn ⟨hw2.le, hw1.le⟩
      exact ⟨θ, hθ⟩
    · obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc h21 hcont.continuousOn ⟨hw2.le, hw1.le⟩
      exact ⟨θ, hθ⟩
  obtain ⟨θ, hθ⟩ := hzero
  obtain ⟨q, c, hground⟩ := (T.four_feet_iff_wobbleAC_eq_zero hgε hLε_small θ).1.mpr hθ
  exact ⟨θ, q, c, hground⟩

/-- **Theorem A** (`wobbly28.tex`, lines 161–173; summarizing Propositions 4.4 and 4.10 and
Corollary 4.11):
1. Under Equation (4.3) (`T.SmallL L`), the equal hovering position `(θ, q_AC(θ), c_AC(θ))` is
   uniquely defined and continuous in `θ`, and `|w_AC(θ) - F_0(θ)| ≤ 4(2 - √3) r K² L³` for every
   `θ`.
2. Consequently, for any Lipschitz function `g₁` whose idealised wobbling function `F_0^{(1)}` is
   not identically `0`, `T` can be stabilized on `ε g₁` for every small enough `ε > 0`. -/
theorem theorem_A (T : RigidTable) :
    (∀ {g : ℂ → ℝ} {L : NNReal} (hg : LipschitzWith L g) (hL : T.SmallL L),
      (∀ θ, ∃! p : ℂ × ℝ, T.IsEqualHoveringAC g θ p.1 p.2) ∧
      Continuous (T.tiltAC g hg hL) ∧
      Continuous (T.heightAC g hg hL) ∧
      ∀ θ, |T.wobbleAC g hg hL θ - T.idealWobble g θ| ≤
        4 * (2 - Real.sqrt 3) * T.radius * T.K ^ 2 * (L : ℝ) ^ 3) ∧
    (∀ {g₁ : ℂ → ℝ} {L₁ : NNReal}, LipschitzWith L₁ g₁ →
      (∃ θ₀, T.idealWobble g₁ θ₀ ≠ 0) →
      ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → T.CanBeStabilized (fun z ↦ ε * g₁ z)) := by
  refine ⟨fun hg hL ↦ ⟨T.existsUnique_equalHoveringAC hg hL, T.continuous_tiltAC hg hL,
      T.continuous_heightAC hg hL,
      fun θ ↦ (T.abs_wobbleAC_sub_idealWobble_le hg hL θ).1.trans
        (T.abs_wobbleAC_sub_idealWobble_le hg hL θ).2⟩,
    fun hg₁ hne ↦ T.exists_stabilized_of_idealWobble_ne_zero hg₁ hne⟩

theorem RigidTable.hoverMap_eq (T : RigidTable) (g : ℂ → ℝ) (θ : ℝ) (q : ℂ) :
    T.hoverMap g θ q =
      solve2 (rot θ * T.diagDir1) (rot θ * T.diagDir2)
        ((g (footHoriz (rot θ * T.foot .A) q) - g (footHoriz (rot θ * T.foot .C) q)) / T.diag1)
        ((g (footHoriz (rot θ * T.foot .B) q) - g (footHoriz (rot θ * T.foot .D) q)) / T.diag2) :=
  rfl

theorem RigidTable.idealWobble_apply (T : RigidTable) (g : ℂ → ℝ) (θ : ℝ) :
    T.idealWobble g θ = ∑ E : TableLeg, T.cWeight E * g (rot θ * T.foot E) := rfl

end Papers.arxiv_2004_09260
