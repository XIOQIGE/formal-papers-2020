module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Meng and Xiuxian Li, "Aug-PDG: Linear Convergence of Convex Optimization with Inequality
Constraints", arXiv:2011.08569 (v1), https://arxiv.org/abs/2011.08569. Original paper copyright
(c) 2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2011_08569.Convergence

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Source Discrepancy Counterexamples and Sharpness Verifications

Compiling counterexamples on genuine Euclidean optimization carriers demonstrating the five
statement and proof discrepancies in
`Linear_Convergence_Nonlinear_Constriants.tex`
(`arXiv:2011.08569v1`):

1. **Note 1 (Assumption 1: unique feasible vs. unique optimal solution)**:
   `erratum1_unique_optimal_not_unique_feasible` exhibits `f(x) = (x - 1)^2` subject to
   `g₀(x) = x ≤ 0` on `EuclideanSpace ℝ (Fin 1)` satisfying all standing assumptions (KKT, active
   LICQ, quadratic gradient growth, smoothness, and bounded constraint gradient) with unique
   optimal point `x* = 0`, while `x = -1 ≠ x*` is also feasible.
2. **Note 2 (Theorem 1, line 387: `a₁ = 2l + 4θ₁²` vs. `a₁ = 2l² + 4θ₁²`)**:
   `erratum2_paramA1_linear_lt_quadratic` verifies that for `l = 2` and `θ₁ = 0`, the printed
   formula `2 * l + 4 * θ₁ ^ 2 = 4` is strictly smaller than `2 * l ^ 2 + 4 * θ₁ ^ 2 = 8` required
   by proof equation (28).
3. **Note 3 (Theorem 1, eq. (13), line 382: stepsize bound `2μ / (b₁ + 2a₄δ)` vs.
   `2(μ - a₃δ) / (b₁ + 2a₄δ)`)**: `erratum3_exists_alpha_printed_bound_rateC1_neg` proves that
   for any valid parameters with `0 < δ < μ / (2 * a₃)`, there exists `α > 0` strictly below
   `2 * μ / (b₁ + 2 * a₄ * δ)` for which `rateC1` is strictly negative.
4. **Note 4 (Proof equation (38), line 552: `θ₁ = ρ B_g² + L_g ‖λ*‖` vs. `theta1Tilde`)**:
   `erratum4_same_dual_grad_diff_exceeds_unshifted_theta1` exhibits a smooth convex constraint
   `g₀(x) = √(1 + x^2) - √2` on `EuclideanSpace ℝ (Fin 1)` with `x* = 1`, `λ* = 0`, `ρ = 1`,
   `B_g = 1`, `L_g = 1`, satisfying active LICQ (`∇ g₀(1) = (1/√2) e₀ ≠ 0`), global convexity,
   `‖∇ g₀‖ ≤ 1`, and `1`-Lipschitz gradient, where at `x = 0` and `λ = 2` the same-dual gradient
   difference satisfies
   `‖∇_x U_ρ(0, 2) - ∇_x U_ρ(1, 2)‖ = √2 > 1 = (ρ * B_g^2 + L_g * ‖λ*‖) * ‖0 - 1‖`.
5. **Note 5 (Proof line 656, eq. (14), and `c₃`: `L_g²` vs. `B_g²` in the Qu–Li diagonal Gram
   inequality)**: `erratum5_quLi_gram_with_Lg_sq_neg` (with `L_g = 0`) and
   `erratum5_quLi_gram_with_pos_Lg_sq_neg` (with strictly positive `L_g = 1 / 3 > 0`) construct
   `J = [1, 0; 1, 1]` on `EuclideanSpace ℝ (Fin 2)` and diagonal weights `d = (0, 1)` for which
   replacing `B_g²` by `L_g²` yields `-2 < 0` and `-1 < 0`, respectively.

## Main declarations

- `Papers.arxiv_2011_08569.erratum1_unique_optimal_not_unique_feasible`.
- `Papers.arxiv_2011_08569.erratum2_paramA1_linear_lt_quadratic`.
- `Papers.arxiv_2011_08569.erratum3_exists_alpha_printed_bound_rateC1_neg`.
- `Papers.arxiv_2011_08569.erratum4_same_dual_grad_diff_exceeds_unshifted_theta1`.
- `Papers.arxiv_2011_08569.erratum5_quLi_gram_with_Lg_sq_neg`.
- `Papers.arxiv_2011_08569.erratum5_quLi_gram_with_pos_Lg_sq_neg`.

## Source correspondence

Anchored to `Linear_Convergence_Nonlinear_Constriants.tex`
(`arXiv:2011.08569v1`):

- Section 3.1, Assumption 1 (line 341): `erratum1_unique_optimal_not_unique_feasible`.
- Section 3.1, Theorem 1 (line 387) & Section 3.2, equation (28) (line 488):
  `erratum2_paramA1_linear_lt_quadratic`.
- Section 3.1, Theorem 1, equation (13) (lines 382, 393):
  `erratum3_exists_alpha_printed_bound_rateC1_neg`.
- Section 3.2, equation (38) (line 552):
  `erratum4_same_dual_grad_diff_exceeds_unshifted_theta1`.
- Section 3.2, proof line 656 & Section 3.1, equation (14) (lines 385, 395):
  `erratum5_quLi_gram_with_Lg_sq_neg`, `erratum5_quLi_gram_with_pos_Lg_sq_neg`.

## Formalization notes

All theorems in this module serve as formal counterexamples and sharpness verifications for the
discrepancies documented in `README.md`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2011_08569

/-! ### 1. Erratum 1: Assumption 1 ("unique feasible solution" vs. "unique optimal solution") -/

section ErratumOne

/-- Counterexample objective `f(x) = (x₀ - 1)^2` on `EuclideanSpace ℝ (Fin 1)` for Erratum 1. -/
def erratum1Obj (x : EuclideanSpace ℝ (Fin 1)) : ℝ := (x 0 - 1) ^ 2

/-- Definitional unfolding of `erratum1Obj`. -/
theorem erratum1Obj_def (x : EuclideanSpace ℝ (Fin 1)) :
    erratum1Obj x = (x 0 - 1) ^ 2 := rfl

/-- Counterexample constraint `g₀(x) = x₀ ≤ 0` on `EuclideanSpace ℝ (Fin 1)` for Erratum 1. -/
def erratum1Con : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ
  | 0 => fun x ↦ x 0

/-- Definitional unfolding of `erratum1Con`. -/
theorem erratum1Con_def (x : EuclideanSpace ℝ (Fin 1)) :
    erratum1Con 0 x = x 0 := rfl

private lemma hasFDerivAt_coord0_fin1 (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
      (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) x := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) =
      (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) : EuclideanSpace ℝ (Fin 1) → ℝ) := by
    ext z; simp [EuclideanSpace.inner_single_left]
  rw [hfun]
  exact (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).hasFDerivAt

private lemma hasGradientAt_erratum1Obj (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt erratum1Obj ((2 * (x 0 - 1)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := ((hasFDerivAt_coord0_fin1 x).sub_const 1).pow 2
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      ((2 * (x 0 - 1)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      innerSL ℝ ((2 * (x 0 - 1)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [heq]
  refine h1.congr_fderiv ?_
  ext v
  simp only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_apply, innerSL_apply_apply,
    real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul, smul_eq_mul]

private lemma hasGradientAt_erratum1Con (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (erratum1Con 0) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [heq]
  exact hasFDerivAt_coord0_fin1 x

/-- **Erratum 1 counterexample**: `f(x) = (x - 1)^2` subject to `g₀(x) = x ≤ 0` on
`EuclideanSpace ℝ (Fin 1)` satisfies KKT optimality at `(x*, λ*) = (0, 2)`, active LICQ at `x* = 0`,
quadratic gradient growth (`μ = 2`), smoothness, convexity, and bounded constraint gradient, yet
`x = -1 ≠ x*` is also feasible (`g₀(-1) = -1 ≤ 0`), so `x*` is the unique *optimal* solution
rather than the unique *feasible* solution. -/
theorem erratum1_unique_optimal_not_unique_feasible :
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let xAlt : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    IsKKT erratum1Obj erratum1Con xStar lamStar ∧
    HasActiveLICQ erratum1Con xStar ∧
    HasQuadraticGradGrowth erratum1Obj xStar 2 ∧
    (∀ x : EuclideanSpace ℝ (Fin 1), IsFeasible erratum1Con x → x ≠ xStar →
      erratum1Obj xStar < erratum1Obj x) ∧
    IsFeasible erratum1Con xAlt ∧ xAlt ≠ xStar := by
  dsimp only
  have hkkt : IsKKT erratum1Obj erratum1Con 0 (WithLp.toLp 2 ![2]) := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i; simp [erratum1Con_def]
    · fin_cases i; simp
    · fin_cases i; simp [erratum1Con_def]
    · rw [(hasGradientAt_erratum1Obj 0).gradient, Fin.sum_univ_one,
        (hasGradientAt_erratum1Con 0).gradient]
      ext k; fin_cases k; simp
  have hlicq : HasActiveLICQ erratum1Con 0 := by
    rw [hasActiveLICQ_iff, Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : ∑ j : {j : Fin 1 // erratum1Con j 0 = 0}, c j • ∇ (erratum1Con j.1) 0 =
        c i • ∇ (erratum1Con 0) 0 := by
      rw [Finset.sum_eq_single i]
      · have hi0 : i.1 = 0 := Subsingleton.elim _ _
        rw [hi0]
      · intro j _ hji; exact absurd (Subtype.ext (Subsingleton.elim _ _)) hji
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum, (hasGradientAt_erratum1Con 0).gradient] at hc
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hc
    simpa [Pi.single_apply] using h0
  have hgrowth : HasQuadraticGradGrowth erratum1Obj 0 2 := by
    refine ⟨two_pos, fun x ↦ ?_⟩
    rw [(hasGradientAt_erratum1Obj x).gradient, (hasGradientAt_erratum1Obj 0).gradient, sub_zero,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, sq_abs]
    nlinarith
  have huniq : ∀ x : EuclideanSpace ℝ (Fin 1), IsFeasible erratum1Con x → x ≠ 0 →
      erratum1Obj 0 < erratum1Obj x := by
    intro x hx hne
    have hx0 : x 0 ≤ 0 := hx 0
    have hxne : x 0 ≠ 0 := fun h0 ↦ hne (by ext k; fin_cases k; exact h0)
    have hxlt : x 0 < 0 := lt_of_le_of_ne hx0 hxne
    simp only [erratum1Obj_def, WithLp.ofLp_zero, Pi.zero_apply, zero_sub]
    nlinarith
  refine ⟨hkkt, hlicq, hgrowth, huniq, fun i ↦ ?_, fun h0 ↦ ?_⟩
  · fin_cases i; simp [erratum1Con_def]
  · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp at h

end ErratumOne

/-! ### 2. Erratum 2: Theorem 1 (`a₁ = 2l + 4θ₁²` vs. `a₁ = 2l² + 4θ₁²`) -/

section ErratumTwo

/-- **Note 2 counterexample**: for `l = 2` and `θ₁ = 0`, the printed expression
`2 * l + 4 * θ₁ ^ 2` equals `4`, which is strictly less than
`paramA1 2 0 = 2 * l ^ 2 + 4 * θ₁ ^ 2 = 8` needed in proof equation (28). -/
theorem erratum2_paramA1_linear_lt_quadratic :
    let l : ℝ := 2
    let θ₁ : ℝ := 0
    2 * l + 4 * θ₁ ^ 2 < paramA1 l θ₁ := by
  dsimp only
  rw [paramA1_def]
  norm_num

end ErratumTwo

/-! ### 3. Erratum 3: Theorem 1 Stepsize Bound (`2μ / (b₁ + 2a₄δ)` vs. `2(μ - a₃δ) / (b₁ + 2a₄δ)`)
-/

section ErratumThree

/-- **Erratum 3 counterexample**: whenever `0 < μ`, `0 < a₃`, `0 < b₁`, `0 ≤ a₄`, and
`0 < δ < μ / (2 * a₃)`, there exists `α > 0` satisfying the printed bound
`α < 2 * μ / (b₁ + 2 * a₄ * δ)` for which
`c₁ = μ*α - a₃*δ*α - b₁*α^2/2 - a₄*δ*α^2 < 0`, contradicting Remark 1's claim that `c₁ > 0`. -/
theorem erratum3_exists_alpha_printed_bound_rateC1_neg
    {μ l θ₁ Bg κ ρ δ : ℝ} (hμ : 0 < μ) (hBg : 0 < Bg) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hδpos : 0 < δ) (hδ : δ < μ / (2 * paramA3 Bg l θ₁ κ ρ)) :
    ∃ α : ℝ,
      0 < α ∧
      α < 2 * μ / (paramB1 l θ₁ Bg + 2 * paramA4 Bg l θ₁ * δ) ∧
      rateC1 μ l θ₁ Bg κ ρ δ α < 0 := by
  have ha3 : 0 < paramA3 Bg l θ₁ κ ρ := paramA3_pos hBg hκ hρ
  have hb1 : 0 < paramB1 l θ₁ Bg := paramB1_pos hBg
  have ha4 : 0 ≤ paramA4 Bg l θ₁ := paramA4_nonneg
  have hden : 0 < paramB1 l θ₁ Bg + 2 * paramA4 Bg l θ₁ * δ := by positivity
  have hδa3 : 2 * paramA3 Bg l θ₁ κ ρ * δ < μ := by
    have h1 := (lt_div_iff₀ (mul_pos two_pos ha3)).mp hδ
    linarith
  have hsub_pos : 0 < μ - paramA3 Bg l θ₁ κ ρ * δ := by linarith [mul_pos ha3 hδpos]
  let α : ℝ := (2 * μ - paramA3 Bg l θ₁ κ ρ * δ) / (paramB1 l θ₁ Bg + 2 * paramA4 Bg l θ₁ * δ)
  refine ⟨α, div_pos (by linarith [mul_pos ha3 hδpos]) hden, ?_, ?_⟩
  · exact div_lt_div_of_pos_right (by linarith [mul_pos ha3 hδpos]) hden
  · rw [rateC1_def]
    have heq : μ * α - paramA3 Bg l θ₁ κ ρ * δ * α - paramB1 l θ₁ Bg * α ^ 2 / 2 -
        paramA4 Bg l θ₁ * δ * α ^ 2 =
        α / 2 * (2 * (μ - paramA3 Bg l θ₁ κ ρ * δ) -
          α * (paramB1 l θ₁ Bg + 2 * paramA4 Bg l θ₁ * δ)) := by ring
    rw [heq]
    have hα_pos : 0 < α := div_pos (by linarith [mul_pos ha3 hδpos]) hden
    have hmul : α * (paramB1 l θ₁ Bg + 2 * paramA4 Bg l θ₁ * δ) =
        2 * μ - paramA3 Bg l θ₁ κ ρ * δ :=
      div_mul_cancel₀ _ hden.ne'
    have hneg : 2 * (μ - paramA3 Bg l θ₁ κ ρ * δ) -
        α * (paramB1 l θ₁ Bg + 2 * paramA4 Bg l θ₁ * δ) < 0 := by
      linarith [mul_pos ha3 hδpos]
    exact mul_neg_of_pos_of_neg (half_pos hα_pos) hneg

end ErratumThree

/-! ### 4. Note 4: Equation (38) (`θ₁ = ρ B_g² + L_g ‖λ*‖` vs. `theta1Tilde`) -/

section ErratumFour

/-- Counterexample constraint `g₀(x) = √(1 + x₀^2) - √2` on `EuclideanSpace ℝ (Fin 1)` for
Note 4. Active at `x* = 1` with nonzero gradient `(1 / √2) e₀`, globally convex,
`1`-Lipschitz-gradient, and `‖∇ g₀‖ ≤ 1`. -/
def erratum4Con : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ
  | 0 => fun x ↦ Real.sqrt (1 + x 0 ^ 2) - Real.sqrt 2

/-- Definitional unfolding of `erratum4Con`. -/
theorem erratum4Con_def (x : EuclideanSpace ℝ (Fin 1)) :
    erratum4Con 0 x = Real.sqrt (1 + x 0 ^ 2) - Real.sqrt 2 := rfl

private lemma hasGradientAt_erratum4Con (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (erratum4Con 0) ((x 0 / Real.sqrt (1 + x 0 ^ 2)) •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hs_pos : 0 < 1 + x 0 ^ 2 := by positivity
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 ^ 2)
      ((2 * x 0) • innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) x := by
    simpa using (hasFDerivAt_coord0_fin1 x).pow 2
  have h1 := ((hasFDerivAt_const (1 : ℝ) x).fun_add hsq)
  have hsqrt := (Real.hasDerivAt_sqrt hs_pos.ne').comp_hasFDerivAt x h1
  have hsub := hsqrt.sub_const (Real.sqrt 2)
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      ((x 0 / Real.sqrt (1 + x 0 ^ 2)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      innerSL ℝ ((x 0 / Real.sqrt (1 + x 0 ^ 2)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [heq]
  have hfun : erratum4Con 0 =
      fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt (1 + z 0 ^ 2) - Real.sqrt 2 := rfl
  rw [hfun]
  refine hsub.congr_fderiv ?_
  ext v
  simp only [zero_add, smul_apply, innerSL_apply_apply, real_inner_smul_left,
    EuclideanSpace.inner_single_left, map_one, one_mul, smul_eq_mul]
  have hs_ne : Real.sqrt (1 + x 0 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  field_simp [hs_ne]

private lemma convexOn_erratum4Con : ConvexOn ℝ Set.univ (erratum4Con 0) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [erratum4Con_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  suffices h : Real.sqrt (1 + (a * x 0 + b * y 0) ^ 2) ≤
      a * Real.sqrt (1 + x 0 ^ 2) + b * Real.sqrt (1 + y 0 ^ 2) by
    have hrt : a * Real.sqrt 2 + b * Real.sqrt 2 = Real.sqrt 2 := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hx_pos : 0 ≤ 1 + x 0 ^ 2 := by positivity
  have hy_pos : 0 ≤ 1 + y 0 ^ 2 := by positivity
  have hsx : 0 ≤ Real.sqrt (1 + x 0 ^ 2) := Real.sqrt_nonneg _
  have hsy : 0 ≤ Real.sqrt (1 + y 0 ^ 2) := Real.sqrt_nonneg _
  have hrhs_nn : 0 ≤ a * Real.sqrt (1 + x 0 ^ 2) + b * Real.sqrt (1 + y 0 ^ 2) := by positivity
  rw [← Real.sqrt_sq hrhs_nn]
  apply Real.sqrt_le_sqrt
  have hcs : 1 + x 0 * y 0 ≤ Real.sqrt (1 + x 0 ^ 2) * Real.sqrt (1 + y 0 ^ 2) := by
    have hsq_le : (1 + x 0 * y 0) ^ 2 ≤
        (Real.sqrt (1 + x 0 ^ 2) * Real.sqrt (1 + y 0 ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx_pos, Real.sq_sqrt hy_pos]
      nlinarith only [sq_nonneg (x 0 - y 0)]
    have hprod_nn : 0 ≤ Real.sqrt (1 + x 0 ^ 2) * Real.sqrt (1 + y 0 ^ 2) := mul_nonneg hsx hsy
    nlinarith only [hsq_le, hprod_nn,
      sq_nonneg (1 + x 0 * y 0 - Real.sqrt (1 + x 0 ^ 2) * Real.sqrt (1 + y 0 ^ 2))]
  have h1 : (a * Real.sqrt (1 + x 0 ^ 2) + b * Real.sqrt (1 + y 0 ^ 2)) ^ 2 =
      a ^ 2 * (1 + x 0 ^ 2) + b ^ 2 * (1 + y 0 ^ 2) +
        2 * a * b * (Real.sqrt (1 + x 0 ^ 2) * Real.sqrt (1 + y 0 ^ 2)) := by
    calc (a * Real.sqrt (1 + x 0 ^ 2) + b * Real.sqrt (1 + y 0 ^ 2)) ^ 2
        = a ^ 2 * Real.sqrt (1 + x 0 ^ 2) ^ 2 + b ^ 2 * Real.sqrt (1 + y 0 ^ 2) ^ 2 +
            2 * a * b * (Real.sqrt (1 + x 0 ^ 2) * Real.sqrt (1 + y 0 ^ 2)) := by ring
      _ = a ^ 2 * (1 + x 0 ^ 2) + b ^ 2 * (1 + y 0 ^ 2) +
            2 * a * b * (Real.sqrt (1 + x 0 ^ 2) * Real.sqrt (1 + y 0 ^ 2)) := by
          rw [Real.sq_sqrt hx_pos, Real.sq_sqrt hy_pos]
  rw [h1]
  have hab_sq : (a + b) ^ 2 = 1 := by rw [hab]; ring
  nlinarith only [hcs, hab_sq, mul_nonneg ha hb]

private lemma norm_grad_erratum4Con_le (z : EuclideanSpace ℝ (Fin 1)) :
    ‖∇ (erratum4Con 0) z‖ ≤ 1 := by
  rw [(hasGradientAt_erratum4Con z).gradient, norm_smul]
  have hsingle : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp
  rw [hsingle, mul_one, Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma hasLipschitzGrad_erratum4Con :
    TauCeti.HasLipschitzGrad 1 (erratum4Con 0) (∇ (erratum4Con 0)) := by
  refine ⟨zero_le_one, fun z ↦ (hasGradientAt_erratum4Con z).gradient ▸ hasGradientAt_erratum4Con z,
    fun x y ↦ ?_⟩
  rw [(hasGradientAt_erratum4Con x).gradient, (hasGradientAt_erratum4Con y).gradient, ← sub_smul,
    norm_smul, one_mul]
  have hsingle : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp
  have hxy : ‖x - y‖ = |x 0 - y 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  rw [hsingle, mul_one, hxy, Real.norm_eq_abs]
  set a := x 0
  set b := y 0
  set s := Real.sqrt (1 + a ^ 2)
  set t := Real.sqrt (1 + b ^ 2)
  have hs_ge : 1 ≤ s := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg a))
  have ht_ge : 1 ≤ t := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg b))
  have hs_sq : s ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have ht_sq : t ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hst_pos : 0 < s * t * (s + t) := by positivity
  have hident : a / s - b / t = (a - b) * ((1 + s * t - a * b) / (s * t * (s + t))) := by
    have hs_ne : s ≠ 0 := by linarith
    have ht_ne : t ≠ 0 := by linarith
    have hsum_ne : s + t ≠ 0 := by linarith
    field_simp [hs_ne, ht_ne, hsum_ne]
    linear_combination a * ht_sq - b * hs_sq
  rw [hident, abs_mul]
  have hratio_nn : 0 ≤ 1 + s * t - a * b := by
    have hsq : (a * b) ^ 2 ≤ (s * t) ^ 2 := by
      rw [mul_pow, mul_pow, hs_sq, ht_sq]
      nlinarith only [sq_nonneg a, sq_nonneg b]
    have hst_nn : 0 ≤ s * t := by positivity
    nlinarith only [hsq, hst_nn, sq_nonneg (s * t - a * b)]
  have hratio_le : 1 + s * t - a * b ≤ s * t * (s + t) := by
    set u := s - 1
    set v := t - 1
    have hu : 0 ≤ u := by linarith
    have hv : 0 ≤ v := by linarith
    have hs_eq : s = u + 1 := by ring
    have ht_eq : t = v + 1 := by ring
    have ha_sq : a ^ 2 = u ^ 2 + 2 * u := by linear_combination -hs_sq + (s + u + 1) * hs_eq
    have hb_sq : b ^ 2 = v ^ 2 + 2 * v := by linear_combination -ht_sq + (t + v + 1) * ht_eq
    have hD_eq : s * t * (s + t) - (1 + s * t) =
        (u + v) ^ 2 + 2 * (u + v) + u * v * (1 + u + v) := by
      rw [hs_eq, ht_eq]; ring
    have hD_ge : 2 * u + 2 * v + u * v ≤ s * t * (s + t) - (1 + s * t) := by
      have hrem : s * t * (s + t) - (1 + s * t) - (2 * u + 2 * v + u * v) =
          (u + v) ^ 2 + u * v * (u + v) := by rw [hD_eq]; ring
      have hrem_nn : 0 ≤ (u + v) ^ 2 + u * v * (u + v) := by positivity
      linarith
    have hab_sq : (a * b) ^ 2 ≤ (2 * u + 2 * v + u * v) ^ 2 := by
      have h1 : (a * b) ^ 2 = (u ^ 2 + 2 * u) * (v ^ 2 + 2 * v) := by
        calc (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
          _ = (u ^ 2 + 2 * u) * (v ^ 2 + 2 * v) := by rw [ha_sq, hb_sq]
      have hdiff : (2 * u + 2 * v + u * v) ^ 2 - (u ^ 2 + 2 * u) * (v ^ 2 + 2 * v) =
          4 * u ^ 2 + 4 * v ^ 2 + 4 * u * v + 2 * u ^ 2 * v + 2 * u * v ^ 2 := by ring
      have hdiff_nn : 0 ≤ 4 * u ^ 2 + 4 * v ^ 2 + 4 * u * v + 2 * u ^ 2 * v + 2 * u * v ^ 2 := by
        positivity
      linarith
    have hM_nn : 0 ≤ 2 * u + 2 * v + u * v := by positivity
    have hneg_ab : -(a * b) ≤ 2 * u + 2 * v + u * v := by
      nlinarith only [hab_sq, hM_nn, sq_nonneg (2 * u + 2 * v + u * v + a * b)]
    linarith
  have habs_le : |(1 + s * t - a * b) / (s * t * (s + t))| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hratio_nn hst_pos.le), div_le_one hst_pos]
    exact hratio_le
  calc |a - b| * |(1 + s * t - a * b) / (s * t * (s + t))|
      ≤ |a - b| * 1 := mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
    _ = |a - b| := mul_one _

/-- **Note 4 counterexample**: for the smooth convex constraint `g₀(x) = √(1 + x^2) - √2` on
`EuclideanSpace ℝ (Fin 1)` with objective `f(x) = (x - 1)^2`, KKT optimal pair
`(x*, λ*) = (1, 0)`, `ρ = 1`, `B_g = 1`, `L_g = 1`, and dual iterate `λ = 2`, all standing
assumptions hold (KKT optimality, active LICQ at `x* = 1`, global convexity, `‖∇ g₀‖ ≤ 1`,
`1`-Lipschitz gradient), yet evaluating the same-dual gradient difference at `x = 0` and `x* = 1`
for the common dual iterate `λ = 2` gives
`‖∇_x U_ρ(0, 2) - ∇_x U_ρ(1, 2)‖ = √2 > 1 = (ρ B_g^2 + L_g ‖λ*‖) * ‖0 - 1‖`,
violating proof equation (38) with unshifted `θ₁`. -/
theorem erratum4_same_dual_grad_diff_exceeds_unshifted_theta1 :
    let x : EuclideanSpace ℝ (Fin 1) := 0
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let lam : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let lamStar : EuclideanSpace ℝ (Fin 1) := 0
    let ρ : ℝ := 1
    let Bg : ℝ := 1
    let Lg : ℝ := 1
    IsKKT erratum1Obj erratum4Con xStar lamStar ∧
    HasActiveLICQ erratum4Con xStar ∧
    ConvexOn ℝ Set.univ (erratum4Con 0) ∧
    (∀ z : EuclideanSpace ℝ (Fin 1), ‖∇ (erratum4Con 0) z‖ ≤ Bg) ∧
    TauCeti.HasLipschitzGrad Lg (erratum4Con 0) (∇ (erratum4Con 0)) ∧
    (ρ * Bg ^ 2 + Lg * ‖lamStar‖) * ‖x - xStar‖ <
      ‖∇ (fun y ↦ augPenalty erratum4Con ρ y lam) x -
        ∇ (fun y ↦ augPenalty erratum4Con ρ y lam) xStar‖ := by
  dsimp only
  have hrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hrt2_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hstar_val : erratum4Con 0 (WithLp.toLp 2 ![1]) = 0 := by
    simp [erratum4Con_def]; norm_num
  have hkkt : IsKKT erratum1Obj erratum4Con (WithLp.toLp 2 ![1]) 0 := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i; exact hstar_val.le
    · fin_cases i; simp
    · fin_cases i; simp
    · rw [(hasGradientAt_erratum1Obj _).gradient, Fin.sum_univ_one]
      ext k; fin_cases k; simp
  have hlicq : HasActiveLICQ erratum4Con (WithLp.toLp 2 ![1]) := by
    rw [hasActiveLICQ_iff, Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : ∑ j : {j : Fin 1 // erratum4Con j (WithLp.toLp 2 ![1]) = 0},
        c j • ∇ (erratum4Con j.1) (WithLp.toLp 2 ![1]) =
        c i • ∇ (erratum4Con 0) (WithLp.toLp 2 ![1]) := by
      rw [Finset.sum_eq_single i]
      · have hi0 : i.1 = 0 := Subsingleton.elim _ _
        rw [hi0]
      · intro j _ hji; exact absurd (Subtype.ext (Subsingleton.elim _ _)) hji
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum, (hasGradientAt_erratum4Con _).gradient] at hc
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hc
    have hs0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Matrix.cons_val_zero, hs0,
      mul_one] at h0
    have hcoef : (1 : ℝ) / Real.sqrt (1 + 1 ^ 2) ≠ 0 := by
      have : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
      rw [this]
      exact div_ne_zero one_ne_zero hrt2_pos.ne'
    exact (mul_eq_zero.mp h0).resolve_right hcoef
  refine ⟨hkkt, hlicq, convexOn_erratum4Con, norm_grad_erratum4Con_le,
    hasLipschitzGrad_erratum4Con, ?_⟩
  have hx_norm : ‖(0 : EuclideanSpace ℝ (Fin 1)) - WithLp.toLp 2 ![1]‖ = 1 := by
    rw [zero_sub, norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp
  have hlam_norm : ‖(0 : EuclideanSpace ℝ (Fin 1))‖ = 0 := norm_zero
  rw [hx_norm, hlam_norm, mul_zero, add_zero, one_pow, mul_one, mul_one]
  have hg_diff : ∀ i : Fin 1, ∀ z : EuclideanSpace ℝ (Fin 1),
      DifferentiableAt ℝ (erratum4Con i) z := fun i z ↦ by
    fin_cases i
    exact (hasGradientAt_erratum4Con z).differentiableAt
  rw [gradient_augPenalty_primal zero_lt_one (WithLp.toLp 2 ![2]) (fun i ↦ hg_diff i _),
    gradient_augPenalty_primal zero_lt_one (WithLp.toLp 2 ![2]) (fun i ↦ hg_diff i _),
    Fin.sum_univ_one, Fin.sum_univ_one, (hasGradientAt_erratum4Con _).gradient,
    (hasGradientAt_erratum4Con _).gradient]
  have hgrad0 : (((0 : EuclideanSpace ℝ (Fin 1)) 0 /
        Real.sqrt (1 + (0 : EuclideanSpace ℝ (Fin 1)) 0 ^ 2)) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 0 := by
    simp
  rw [hgrad0, smul_zero, zero_sub, norm_neg, hstar_val]
  have harg_pos : (0 : ℝ) ≤ 1 * 0 + (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1)) 0 := by
    simp
  rw [max_eq_left harg_pos]
  have hnorm_rhs : ‖((1 * 0 + (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1)) 0) •
        (((WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) 0 /
          Real.sqrt (1 + (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) 0 ^ 2)) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))‖ = Real.sqrt 2 := by
    have h1 : (1 + (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) 0 ^ 2) = 2 := by
      simp; norm_num
    have hsingle : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp
    rw [h1, norm_smul, norm_smul, hsingle, mul_one]
    simp only [mul_zero, zero_add, Matrix.cons_val_zero, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2)]
    field_simp [hrt2_pos.ne']
    linarith
  rw [hnorm_rhs]
  exact hrt2_gt

end ErratumFour

/-! ### 5. Note 5: Qu–Li Diagonal Gram Inequality (`L_g²` vs. `B_g²` at Proof Line 656) -/

section ErratumFive

/-- **Note 5 counterexample (affine case `L_g = 0`)**: for affine constraints `g₀(x) = x₀` and
`g₁(x) = x₀ + x₁` on `EuclideanSpace ℝ (Fin 2)` (so `L_g = 0` and `J = [1, 0; 1, 1]`), diagonal
weights `d = (0, 1)`, and vector `w = (3, -1)`, replacing `B_g²` by `L_g² = 0` in the Qu–Li
diagonal Gram inequality at proof line 656 produces
`0 + 2 * ∑ i, d i * w i * (J * Jᵀ *ᵥ w) i = -2 < 0`. -/
theorem erratum5_quLi_gram_with_Lg_sq_neg :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
    let Lg : ℝ := 0
    let d : Fin 2 → ℝ := ![0, 1]
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, -1]
    Lg ^ 2 * (∑ i : Fin 2, (1 - d i) * w i ^ 2) +
      2 * (∑ i : Fin 2, d i * w i * ((J * Jᵀ) *ᵥ w.ofLp) i) < 0 := by
  dsimp only
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

/-- **Note 5 counterexample (strictly positive `L_g > 0`)**: even under Assumption 3 with strictly
positive constraint gradient Lipschitz constant `L_g = 1 / 3 > 0`, for Jacobian
`J = [1, 0; 1, 1]` on `EuclideanSpace ℝ (Fin 2)`, diagonal weights `d = (0, 1)`, and
`w = (3, -1)`, replacing `B_g²` by `L_g² = 1 / 9` yields `1 - 2 = -1 < 0`. -/
theorem erratum5_quLi_gram_with_pos_Lg_sq_neg :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
    let Lg : ℝ := 1 / 3
    let d : Fin 2 → ℝ := ![0, 1]
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, -1]
    0 < Lg ∧
    Lg ^ 2 * (∑ i : Fin 2, (1 - d i) * w i ^ 2) +
      2 * (∑ i : Fin 2, d i * w i * ((J * Jᵀ) *ᵥ w.ofLp) i) < 0 := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

end ErratumFive

end Papers.arxiv_2011_08569

end
