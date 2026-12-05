module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakash Kumar Das, "New multi-hump exact
   solitons of a coupled Korteweg-de-Vries system with conformable derivative describing shallow
   water waves via RCAM", arXiv:2011.01471, https://arxiv.org/abs/2011.01471v1, DOI:
   https://doi.org/10.1088/1402-4896/abb738. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_01471.Defs
import Papers.arxiv_2011_01471.ModifiedRCAM
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# RCAM Iterations and Generating Functions (Section 4)

Formalizes Section 4 (`FcKdV_IOP.tex:259-326`) of `arXiv:2011.01471v1`:

1. Explicit RCAM iterates `rcamU0..rcamU3` and `rcamV0..rcamV3` (`FcKdV_IOP.tex:263-289`).
2. All six RCAM recurrence identities and vanishing boundary limits at
   `-\infty` (`tendsto_rcamU0_atBot` .. `tendsto_rcamV3_atBot`) when `\lambda_1, \lambda_2 > 0`.
3. Generating-function Taylor expansion match at `\epsilon = 0` (`genQ_at_zero_ne_zero`,
   `adomianPoly_genU_zero` .. `adomianPoly_genU_three`,
   `adomianPoly_genV_zero` .. `adomianPoly_genV_three`) and specialization at `\epsilon = 1`
   recovering `solQ`, `solU`, `solV` (`genQ_one_eq_solQ`, `genU_one_eq_solU`, `genV_one_eq_solV`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2011_01471

public section

open Filter Set Topology

/-! ### 1. Explicit RCAM Iterates (`U_0..3`, `V_0..3`) -/

/-- Zeroth RCAM iterate `U_0(\xi) = c_1 e^{\lambda_1 \xi}`. -/
noncomputable def rcamU0 (c1 l1 ξ : ℝ) : ℝ := c1 * Real.exp (l1 * ξ)

/-- Definitional unfolding of `rcamU0`. -/
theorem rcamU0_def (c1 l1 ξ : ℝ) : rcamU0 c1 l1 ξ = c1 * Real.exp (l1 * ξ) := by rfl

/-- Evaluation formula for `rcamU0`. -/
@[simp]
theorem rcamU0_apply (c1 l1 ξ : ℝ) : rcamU0 c1 l1 ξ = c1 * Real.exp (l1 * ξ) := by rfl

/-- Zeroth RCAM iterate `V_0(\xi) = c_2 e^{\lambda_2 \xi}`. -/
noncomputable def rcamV0 (c2 l2 ξ : ℝ) : ℝ := c2 * Real.exp (l2 * ξ)

/-- Definitional unfolding of `rcamV0`. -/
theorem rcamV0_def (c2 l2 ξ : ℝ) : rcamV0 c2 l2 ξ = c2 * Real.exp (l2 * ξ) := by rfl

/-- Evaluation formula for `rcamV0`. -/
@[simp]
theorem rcamV0_apply (c2 l2 ξ : ℝ) : rcamV0 c2 l2 ξ = c2 * Real.exp (l2 * ξ) := by rfl

/-- First RCAM iterate `U_1(\xi)`. -/
noncomputable def rcamU1 (a b k c1 c2 l1 l2 ξ : ℝ) : ℝ :=
  -(Real.exp (2 * l2 * ξ) *
      (a * c1 ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2) * Real.exp (2 * (l1 - l2) * ξ) +
        b * c2 ^ 2 * l1 ^ 2)) /
    (a * k ^ 2 * (l1 ^ 4 - 4 * l1 ^ 2 * l2 ^ 2))

/-- Definitional unfolding of `rcamU1`. -/
theorem rcamU1_def (a b k c1 c2 l1 l2 ξ : ℝ) :
    rcamU1 a b k c1 c2 l1 l2 ξ =
      -(Real.exp (2 * l2 * ξ) *
          (a * c1 ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2) * Real.exp (2 * (l1 - l2) * ξ) +
            b * c2 ^ 2 * l1 ^ 2)) /
        (a * k ^ 2 * (l1 ^ 4 - 4 * l1 ^ 2 * l2 ^ 2)) := by rfl

/-- Evaluation formula for `rcamU1`. -/
theorem rcamU1_apply (a b k c1 c2 l1 l2 ξ : ℝ) :
    rcamU1 a b k c1 c2 l1 l2 ξ =
      -(Real.exp (2 * l2 * ξ) *
          (a * c1 ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2) * Real.exp (2 * (l1 - l2) * ξ) +
            b * c2 ^ 2 * l1 ^ 2)) /
        (a * k ^ 2 * (l1 ^ 4 - 4 * l1 ^ 2 * l2 ^ 2)) := by rfl

/-- First RCAM iterate `V_1(\xi)`. -/
noncomputable def rcamV1 (k c1 c2 l1 l2 ξ : ℝ) : ℝ :=
  -(3 * c1 * c2 * l2 * Real.exp ((l1 + l2) * ξ)) /
    (k ^ 2 * l1 * (l1 + l2) * (l1 + 2 * l2))

/-- Definitional unfolding of `rcamV1`. -/
theorem rcamV1_def (k c1 c2 l1 l2 ξ : ℝ) :
    rcamV1 k c1 c2 l1 l2 ξ =
      -(3 * c1 * c2 * l2 * Real.exp ((l1 + l2) * ξ)) /
        (k ^ 2 * l1 * (l1 + l2) * (l1 + 2 * l2)) := by rfl

/-- Evaluation formula for `rcamV1`. -/
theorem rcamV1_apply (k c1 c2 l1 l2 ξ : ℝ) :
    rcamV1 k c1 c2 l1 l2 ξ =
      -(3 * c1 * c2 * l2 * Real.exp ((l1 + l2) * ξ)) /
        (k ^ 2 * l1 * (l1 + l2) * (l1 + 2 * l2)) := by rfl

/-- Second RCAM iterate `U_2(\xi)`. -/
noncomputable def rcamU2 (a b k c1 c2 l1 l2 ξ : ℝ) : ℝ :=
  (3 * c1 * Real.exp (l1 * ξ) *
      (a * c1 ^ 2 * l2 * (l1 + l2) ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2) * Real.exp (2 * l1 * ξ) +
        2 * b * c2 ^ 2 * (l1 ^ 2 + 2 * l2 ^ 2) * l1 ^ 3 * Real.exp (2 * l2 * ξ))) /
    (4 * a * k ^ 4 * l1 ^ 4 * l2 * (l1 + l2) ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2))

/-- Definitional unfolding of `rcamU2`. -/
theorem rcamU2_def (a b k c1 c2 l1 l2 ξ : ℝ) :
    rcamU2 a b k c1 c2 l1 l2 ξ =
      (3 * c1 * Real.exp (l1 * ξ) *
          (a * c1 ^ 2 * l2 * (l1 + l2) ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2) * Real.exp (2 * l1 * ξ) +
            2 * b * c2 ^ 2 * (l1 ^ 2 + 2 * l2 ^ 2) * l1 ^ 3 * Real.exp (2 * l2 * ξ))) /
        (4 * a * k ^ 4 * l1 ^ 4 * l2 * (l1 + l2) ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2)) := by rfl

/-- Evaluation formula for `rcamU2`. -/
theorem rcamU2_apply (a b k c1 c2 l1 l2 ξ : ℝ) :
    rcamU2 a b k c1 c2 l1 l2 ξ =
      (3 * c1 * Real.exp (l1 * ξ) *
          (a * c1 ^ 2 * l2 * (l1 + l2) ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2) * Real.exp (2 * l1 * ξ) +
            2 * b * c2 ^ 2 * (l1 ^ 2 + 2 * l2 ^ 2) * l1 ^ 3 * Real.exp (2 * l2 * ξ))) /
        (4 * a * k ^ 4 * l1 ^ 4 * l2 * (l1 + l2) ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2)) := by rfl

/-- Second RCAM iterate `V_2(\xi)`. -/
noncomputable def rcamV2 (a b k c1 c2 l1 l2 ξ : ℝ) : ℝ :=
  (c2 * Real.exp (l2 * ξ) *
      (12 * a * c1 ^ 2 * (l1 - 2 * l2) * l2 ^ 3 * Real.exp (2 * l1 * ξ) +
        b * c2 ^ 2 * (l1 + l2) * l1 ^ 3 * Real.exp (2 * l2 * ξ))) /
    (8 * a * k ^ 4 * l1 ^ 3 * l2 ^ 2 * (l1 + l2) * (l1 ^ 2 - 4 * l2 ^ 2))

/-- Definitional unfolding of `rcamV2`. -/
theorem rcamV2_def (a b k c1 c2 l1 l2 ξ : ℝ) :
    rcamV2 a b k c1 c2 l1 l2 ξ =
      (c2 * Real.exp (l2 * ξ) *
          (12 * a * c1 ^ 2 * (l1 - 2 * l2) * l2 ^ 3 * Real.exp (2 * l1 * ξ) +
            b * c2 ^ 2 * (l1 + l2) * l1 ^ 3 * Real.exp (2 * l2 * ξ))) /
        (8 * a * k ^ 4 * l1 ^ 3 * l2 ^ 2 * (l1 + l2) * (l1 ^ 2 - 4 * l2 ^ 2)) := by rfl

/-- Evaluation formula for `rcamV2`. -/
theorem rcamV2_apply (a b k c1 c2 l1 l2 ξ : ℝ) :
    rcamV2 a b k c1 c2 l1 l2 ξ =
      (c2 * Real.exp (l2 * ξ) *
          (12 * a * c1 ^ 2 * (l1 - 2 * l2) * l2 ^ 3 * Real.exp (2 * l1 * ξ) +
            b * c2 ^ 2 * (l1 + l2) * l1 ^ 3 * Real.exp (2 * l2 * ξ))) /
        (8 * a * k ^ 4 * l1 ^ 3 * l2 ^ 2 * (l1 + l2) * (l1 ^ 2 - 4 * l2 ^ 2)) := by rfl

/-- Third RCAM iterate `U_3(\xi)`. -/
noncomputable def rcamU3 (a b k c1 c2 l1 l2 ξ : ℝ) : ℝ :=
  -(2 * a ^ 2 * c1 ^ 4 * (l1 - 2 * l2) ^ 2 * l2 ^ 2 * (l1 + 2 * l2) ^ 3 * Real.exp (4 * l1 * ξ) +
      12 * a * b * c1 ^ 2 * c2 ^ 2 * l2 *
          (l1 ^ 3 - 2 * l2 * l1 ^ 2 + 2 * l2 ^ 2 * l1 - 4 * l2 ^ 3) * l1 ^ 3 *
        Real.exp (2 * (l1 + l2) * ξ) +
      b ^ 2 * c2 ^ 4 * (l1 + 2 * l2) * l1 ^ 6 * Real.exp (4 * l2 * ξ)) /
    (4 * a ^ 2 * k ^ 6 * l1 ^ 6 * (l1 - 2 * l2) ^ 2 * l2 ^ 2 * (l1 + 2 * l2) ^ 3)

/-- Definitional unfolding of `rcamU3`. -/
theorem rcamU3_def (a b k c1 c2 l1 l2 ξ : ℝ) :
    rcamU3 a b k c1 c2 l1 l2 ξ =
      -(2 * a ^ 2 * c1 ^ 4 * (l1 - 2 * l2) ^ 2 * l2 ^ 2 * (l1 + 2 * l2) ^ 3 *
            Real.exp (4 * l1 * ξ) +
          12 * a * b * c1 ^ 2 * c2 ^ 2 * l2 *
              (l1 ^ 3 - 2 * l2 * l1 ^ 2 + 2 * l2 ^ 2 * l1 - 4 * l2 ^ 3) * l1 ^ 3 *
            Real.exp (2 * (l1 + l2) * ξ) +
          b ^ 2 * c2 ^ 4 * (l1 + 2 * l2) * l1 ^ 6 * Real.exp (4 * l2 * ξ)) /
        (4 * a ^ 2 * k ^ 6 * l1 ^ 6 * (l1 - 2 * l2) ^ 2 * l2 ^ 2 * (l1 + 2 * l2) ^ 3) := by rfl

/-- Evaluation formula for `rcamU3`. -/
theorem rcamU3_apply (a b k c1 c2 l1 l2 ξ : ℝ) :
    rcamU3 a b k c1 c2 l1 l2 ξ =
      -(2 * a ^ 2 * c1 ^ 4 * (l1 - 2 * l2) ^ 2 * l2 ^ 2 * (l1 + 2 * l2) ^ 3 *
            Real.exp (4 * l1 * ξ) +
          12 * a * b * c1 ^ 2 * c2 ^ 2 * l2 *
              (l1 ^ 3 - 2 * l2 * l1 ^ 2 + 2 * l2 ^ 2 * l1 - 4 * l2 ^ 3) * l1 ^ 3 *
            Real.exp (2 * (l1 + l2) * ξ) +
          b ^ 2 * c2 ^ 4 * (l1 + 2 * l2) * l1 ^ 6 * Real.exp (4 * l2 * ξ)) /
        (4 * a ^ 2 * k ^ 6 * l1 ^ 6 * (l1 - 2 * l2) ^ 2 * l2 ^ 2 * (l1 + 2 * l2) ^ 3) := by rfl

/-- Third RCAM iterate `V_3(\xi)`. -/
noncomputable def rcamV3 (a b k c1 c2 l1 l2 ξ : ℝ) : ℝ :=
  -(3 * c1 * c2 * Real.exp ((l1 + l2) * ξ) *
      (2 * a * c1 ^ 2 * l2 ^ 2 * (l1 + 2 * l2) ^ 2 * (l1 ^ 2 - l1 * l2 - 2 * l2 ^ 2) *
          Real.exp (2 * l1 * ξ) +
        3 * b * c2 ^ 2 * (l1 ^ 2 + l2 * l1 + 2 * l2 ^ 2) * l1 ^ 4 * Real.exp (2 * l2 * ξ))) /
    (8 * a * k ^ 6 * l1 ^ 5 * (l1 - 2 * l2) * l2 * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3)

/-- Definitional unfolding of `rcamV3`. -/
theorem rcamV3_def (a b k c1 c2 l1 l2 ξ : ℝ) :
    rcamV3 a b k c1 c2 l1 l2 ξ =
      -(3 * c1 * c2 * Real.exp ((l1 + l2) * ξ) *
          (2 * a * c1 ^ 2 * l2 ^ 2 * (l1 + 2 * l2) ^ 2 * (l1 ^ 2 - l1 * l2 - 2 * l2 ^ 2) *
              Real.exp (2 * l1 * ξ) +
            3 * b * c2 ^ 2 * (l1 ^ 2 + l2 * l1 + 2 * l2 ^ 2) * l1 ^ 4 * Real.exp (2 * l2 * ξ))) /
        (8 * a * k ^ 6 * l1 ^ 5 * (l1 - 2 * l2) * l2 * (l1 + l2) ^ 2 *
          (l1 + 2 * l2) ^ 3) := by rfl

/-- Evaluation formula for `rcamV3`. -/
theorem rcamV3_apply (a b k c1 c2 l1 l2 ξ : ℝ) :
    rcamV3 a b k c1 c2 l1 l2 ξ =
      -(3 * c1 * c2 * Real.exp ((l1 + l2) * ξ) *
          (2 * a * c1 ^ 2 * l2 ^ 2 * (l1 + 2 * l2) ^ 2 * (l1 ^ 2 - l1 * l2 - 2 * l2 ^ 2) *
              Real.exp (2 * l1 * ξ) +
            3 * b * c2 ^ 2 * (l1 ^ 2 + l2 * l1 + 2 * l2 ^ 2) * l1 ^ 4 * Real.exp (2 * l2 * ξ))) /
        (8 * a * k ^ 6 * l1 ^ 5 * (l1 - 2 * l2) * l2 * (l1 + l2) ^ 2 *
          (l1 + 2 * l2) ^ 3) := by rfl

/-! ### 2. Exponential Normal Forms and Recurrence Equations -/

private theorem hasDerivAt_exp_const_mul' (a x : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (a * s)) (a * Real.exp (a * x)) x := by
  have h1 : HasDerivAt (fun s ↦ a * s) a x := by simpa using (hasDerivAt_id x).const_mul a
  simpa [mul_comm] using h1.exp

private theorem deriv_const_mul_exp' (A μ : ℝ) :
    deriv (fun s ↦ A * Real.exp (μ * s)) = fun s ↦ (A * μ) * Real.exp (μ * s) := by
  ext s; rw [((hasDerivAt_exp_const_mul' μ s).const_mul A).deriv]; ring

private theorem deriv_sum2_exp (A₁ μ₁ A₂ μ₂ : ℝ) :
    deriv (fun s ↦ A₁ * Real.exp (μ₁ * s) + A₂ * Real.exp (μ₂ * s)) =
      fun s ↦ (A₁ * μ₁) * Real.exp (μ₁ * s) + (A₂ * μ₂) * Real.exp (μ₂ * s) := by
  ext s
  have h1 : HasDerivAt (fun s ↦ A₁ * Real.exp (μ₁ * s)) ((A₁ * μ₁) * Real.exp (μ₁ * s)) s := by
    convert (hasDerivAt_exp_const_mul' μ₁ s).const_mul A₁ using 1; ring
  have h2 : HasDerivAt (fun s ↦ A₂ * Real.exp (μ₂ * s)) ((A₂ * μ₂) * Real.exp (μ₂ * s)) s := by
    convert (hasDerivAt_exp_const_mul' μ₂ s).const_mul A₂ using 1; ring
  exact (h1.add h2).deriv

private theorem rcamScalarOp_sum2_exp (lam A₁ μ₁ A₂ μ₂ x : ℝ) :
    rcamScalarOp lam (fun s ↦ A₁ * Real.exp (μ₁ * s) + A₂ * Real.exp (μ₂ * s)) x =
      A₁ * μ₁ * (μ₁ ^ 2 - lam ^ 2) * Real.exp (μ₁ * x) +
        A₂ * μ₂ * (μ₂ ^ 2 - lam ^ 2) * Real.exp (μ₂ * x) := by
  rw [rcamScalarOp_add (by fun_prop) (by fun_prop),
    rcamScalarOp_const_mul_exp, rcamScalarOp_const_mul_exp]

private theorem rcamScalarOp_sum3_exp (lam A₁ μ₁ A₂ μ₂ A₃ μ₃ x : ℝ) :
    rcamScalarOp lam
        (fun s ↦ A₁ * Real.exp (μ₁ * s) + A₂ * Real.exp (μ₂ * s) + A₃ * Real.exp (μ₃ * s)) x =
      A₁ * μ₁ * (μ₁ ^ 2 - lam ^ 2) * Real.exp (μ₁ * x) +
        A₂ * μ₂ * (μ₂ ^ 2 - lam ^ 2) * Real.exp (μ₂ * x) +
        A₃ * μ₃ * (μ₃ ^ 2 - lam ^ 2) * Real.exp (μ₃ * x) := by
  rw [rcamScalarOp_add (by fun_prop) (by fun_prop), rcamScalarOp_sum2_exp,
    rcamScalarOp_const_mul_exp]

private theorem exp_two_mul (a ξ : ℝ) : Real.exp (2 * a * ξ) = Real.exp (a * ξ) ^ 2 := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private theorem exp_three_mul (a ξ : ℝ) : Real.exp (3 * a * ξ) = Real.exp (a * ξ) ^ 3 := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private theorem exp_four_mul (a ξ : ℝ) : Real.exp (4 * a * ξ) = Real.exp (a * ξ) ^ 4 := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private theorem exp_add_mul (a b ξ : ℝ) :
    Real.exp ((a + b) * ξ) = Real.exp (a * ξ) * Real.exp (b * ξ) := by
  rw [← Real.exp_add]; congr 1; ring

private theorem rcamU0_eq_mono (c1 l1 : ℝ) : rcamU0 c1 l1 = fun s ↦ c1 * Real.exp (l1 * s) := rfl
private theorem rcamV0_eq_mono (c2 l2 : ℝ) : rcamV0 c2 l2 = fun s ↦ c2 * Real.exp (l2 * s) := rfl

private theorem rcamU1_eq_sum (a b k c1 c2 l1 l2 : ℝ) :
    rcamU1 a b k c1 c2 l1 l2 = fun s ↦
      (-a * c1 ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2) /
          (a * k ^ 2 * (l1 ^ 4 - 4 * l1 ^ 2 * l2 ^ 2))) * Real.exp (2 * l1 * s) +
        (-b * c2 ^ 2 * l1 ^ 2 /
          (a * k ^ 2 * (l1 ^ 4 - 4 * l1 ^ 2 * l2 ^ 2))) * Real.exp (2 * l2 * s) := by
  ext s; rw [rcamU1_apply]
  have hexp : Real.exp (2 * l2 * s) * Real.exp (2 * (l1 - l2) * s) = Real.exp (2 * l1 * s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← hexp]; ring

private theorem rcamV1_eq_mono (k c1 c2 l1 l2 : ℝ) :
    rcamV1 k c1 c2 l1 l2 = fun s ↦
      (-(3 * c1 * c2 * l2) / (k ^ 2 * l1 * (l1 + l2) * (l1 + 2 * l2))) *
        Real.exp ((l1 + l2) * s) := by
  ext s; rw [rcamV1_apply]; ring

private theorem rcamU2_eq_sum (a b k c1 c2 l1 l2 : ℝ) :
    rcamU2 a b k c1 c2 l1 l2 = fun s ↦
      (3 * c1 * a * c1 ^ 2 * l2 * (l1 + l2) ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2) /
          (4 * a * k ^ 4 * l1 ^ 4 * l2 * (l1 + l2) ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2))) *
          Real.exp (3 * l1 * s) +
        (3 * c1 * 2 * b * c2 ^ 2 * (l1 ^ 2 + 2 * l2 ^ 2) * l1 ^ 3 /
          (4 * a * k ^ 4 * l1 ^ 4 * l2 * (l1 + l2) ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2))) *
          Real.exp ((l1 + 2 * l2) * s) := by
  ext s; rw [rcamU2_apply]
  simp only [exp_add_mul, exp_three_mul, exp_two_mul]; ring

private theorem rcamV2_eq_sum (a b k c1 c2 l1 l2 : ℝ) :
    rcamV2 a b k c1 c2 l1 l2 = fun s ↦
      (c2 * 12 * a * c1 ^ 2 * (l1 - 2 * l2) * l2 ^ 3 /
          (8 * a * k ^ 4 * l1 ^ 3 * l2 ^ 2 * (l1 + l2) * (l1 ^ 2 - 4 * l2 ^ 2))) *
          Real.exp ((2 * l1 + l2) * s) +
        (c2 * b * c2 ^ 2 * (l1 + l2) * l1 ^ 3 /
          (8 * a * k ^ 4 * l1 ^ 3 * l2 ^ 2 * (l1 + l2) * (l1 ^ 2 - 4 * l2 ^ 2))) *
          Real.exp (3 * l2 * s) := by
  ext s; rw [rcamV2_apply]
  simp only [exp_add_mul, exp_three_mul, exp_two_mul]; ring

private theorem rcamU3_eq_sum (a b k c1 c2 l1 l2 : ℝ) :
    rcamU3 a b k c1 c2 l1 l2 = fun s ↦
      (-(2 * a ^ 2 * c1 ^ 4 * (l1 - 2 * l2) ^ 2 * l2 ^ 2 * (l1 + 2 * l2) ^ 3) /
          (4 * a ^ 2 * k ^ 6 * l1 ^ 6 * (l1 - 2 * l2) ^ 2 * l2 ^ 2 * (l1 + 2 * l2) ^ 3)) *
          Real.exp (4 * l1 * s) +
        (-(12 * a * b * c1 ^ 2 * c2 ^ 2 * l2 *
              (l1 ^ 3 - 2 * l2 * l1 ^ 2 + 2 * l2 ^ 2 * l1 - 4 * l2 ^ 3) * l1 ^ 3) /
          (4 * a ^ 2 * k ^ 6 * l1 ^ 6 * (l1 - 2 * l2) ^ 2 * l2 ^ 2 * (l1 + 2 * l2) ^ 3)) *
          Real.exp (2 * (l1 + l2) * s) +
        (-(b ^ 2 * c2 ^ 4 * (l1 + 2 * l2) * l1 ^ 6) /
          (4 * a ^ 2 * k ^ 6 * l1 ^ 6 * (l1 - 2 * l2) ^ 2 * l2 ^ 2 * (l1 + 2 * l2) ^ 3)) *
          Real.exp (4 * l2 * s) := by
  ext s; rw [rcamU3_apply]; ring

private theorem rcamV3_eq_sum (a b k c1 c2 l1 l2 : ℝ) :
    rcamV3 a b k c1 c2 l1 l2 = fun s ↦
      (-(3 * c1 * c2 * 2 * a * c1 ^ 2 * l2 ^ 2 * (l1 + 2 * l2) ^ 2 *
              (l1 ^ 2 - l1 * l2 - 2 * l2 ^ 2)) /
          (8 * a * k ^ 6 * l1 ^ 5 * (l1 - 2 * l2) * l2 * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3)) *
          Real.exp ((3 * l1 + l2) * s) +
        (-(3 * c1 * c2 * 3 * b * c2 ^ 2 * (l1 ^ 2 + l2 * l1 + 2 * l2 ^ 2) * l1 ^ 4) /
          (8 * a * k ^ 6 * l1 ^ 5 * (l1 - 2 * l2) * l2 * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3)) *
          Real.exp ((l1 + 3 * l2) * s) := by
  ext s; rw [rcamV3_apply]
  simp only [exp_add_mul, exp_three_mul, exp_two_mul]; ring

/-- First `U`-component RCAM recurrence (, step `1`):
`\hat{O}_{\lambda_1}[U_1] = -\frac{6}{k^2} U_0 U_0' + \frac{2 b}{a k^2} V_0 V_0'`. -/
theorem rcam_step_U1 {a b k c1 c2 l1 l2 : ℝ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hl1 : l1 ≠ 0) (hl1m2 : l1 - 2 * l2 ≠ 0)
    (hl1p2 : l1 + 2 * l2 ≠ 0) (ξ : ℝ) :
    rcamScalarOp l1 (rcamU1 a b k c1 c2 l1 l2) ξ =
      -(6 / k ^ 2) * rcamU0 c1 l1 ξ * deriv (rcamU0 c1 l1) ξ +
        (2 * b / (a * k ^ 2)) * rcamV0 c2 l2 ξ * deriv (rcamV0 c2 l2) ξ := by
  have h1 : l1 ^ 2 - 4 * l2 ^ 2 ≠ 0 := by grind
  have h2 : l1 ^ 4 - 4 * l1 ^ 2 * l2 ^ 2 ≠ 0 := by grind
  rw [rcamU1_eq_sum, rcamScalarOp_sum2_exp, rcamU0_eq_mono, rcamV0_eq_mono,
    deriv_const_mul_exp', deriv_const_mul_exp']
  dsimp only; simp only [exp_two_mul]; field_simp (disch := grind); ring

/-- First `V`-component RCAM recurrence (, step `1`):
`\hat{O}_{\lambda_2}[V_1] = -\frac{3}{k^2} U_0 V_0'`. -/
theorem rcam_step_V1 {k c1 c2 l1 l2 : ℝ}
    (hk : k ≠ 0) (hl1 : l1 ≠ 0) (hl12 : l1 + l2 ≠ 0) (hl1p2 : l1 + 2 * l2 ≠ 0) (ξ : ℝ) :
    rcamScalarOp l2 (rcamV1 k c1 c2 l1 l2) ξ =
      -(3 / k ^ 2) * rcamU0 c1 l1 ξ * deriv (rcamV0 c2 l2) ξ := by
  rw [rcamV1_eq_mono, rcamScalarOp_const_mul_exp, rcamU0_eq_mono, rcamV0_eq_mono,
    deriv_const_mul_exp']
  dsimp only; rw [exp_add_mul]; field_simp (disch := grind); ring

/-- Second `U`-component RCAM recurrence (, step `2`):
`\hat{O}_{\lambda_1}[U_2] = -\frac{6}{k^2} (U_0 U_1' + U_1 U_0') +`
`\frac{2 b}{a k^2} (V_0 V_1' + V_1 V_0')`. -/
theorem rcam_step_U2 {a b k c1 c2 l1 l2 : ℝ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0)
    (hl12 : l1 + l2 ≠ 0) (hl1m2 : l1 - 2 * l2 ≠ 0) (hl1p2 : l1 + 2 * l2 ≠ 0) (ξ : ℝ) :
    rcamScalarOp l1 (rcamU2 a b k c1 c2 l1 l2) ξ =
      -(6 / k ^ 2) * (rcamU0 c1 l1 ξ * deriv (rcamU1 a b k c1 c2 l1 l2) ξ +
          rcamU1 a b k c1 c2 l1 l2 ξ * deriv (rcamU0 c1 l1) ξ) +
        (2 * b / (a * k ^ 2)) * (rcamV0 c2 l2 ξ * deriv (rcamV1 k c1 c2 l1 l2) ξ +
          rcamV1 k c1 c2 l1 l2 ξ * deriv (rcamV0 c2 l2) ξ) := by
  have h1 : l1 ^ 2 - 4 * l2 ^ 2 ≠ 0 := by grind
  have h2 : l1 ^ 4 - 4 * l1 ^ 2 * l2 ^ 2 ≠ 0 := by grind
  rw [rcamU2_eq_sum, rcamScalarOp_sum2_exp, rcamU1_eq_sum, rcamV1_eq_mono,
    rcamU0_eq_mono, rcamV0_eq_mono, deriv_sum2_exp, deriv_const_mul_exp',
    deriv_const_mul_exp', deriv_const_mul_exp']
  dsimp only; simp only [exp_add_mul, exp_three_mul, exp_two_mul]
  field_simp (disch := grind); ring

/-- Second `V`-component RCAM recurrence (, step `2`):
`\hat{O}_{\lambda_2}[V_2] = -\frac{3}{k^2} (U_0 V_1' + U_1 V_0')`. -/
theorem rcam_step_V2 {a b k c1 c2 l1 l2 : ℝ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0)
    (hl12 : l1 + l2 ≠ 0) (hl1m2 : l1 - 2 * l2 ≠ 0) (hl1p2 : l1 + 2 * l2 ≠ 0) (ξ : ℝ) :
    rcamScalarOp l2 (rcamV2 a b k c1 c2 l1 l2) ξ =
      -(3 / k ^ 2) * (rcamU0 c1 l1 ξ * deriv (rcamV1 k c1 c2 l1 l2) ξ +
          rcamU1 a b k c1 c2 l1 l2 ξ * deriv (rcamV0 c2 l2) ξ) := by
  have h1 : l1 ^ 2 - 4 * l2 ^ 2 ≠ 0 := by grind
  have h2 : l1 ^ 4 - 4 * l1 ^ 2 * l2 ^ 2 ≠ 0 := by grind
  rw [rcamV2_eq_sum, rcamScalarOp_sum2_exp, rcamU1_eq_sum, rcamV1_eq_mono,
    rcamU0_eq_mono, rcamV0_eq_mono, deriv_const_mul_exp', deriv_const_mul_exp']
  dsimp only; simp only [exp_add_mul, exp_three_mul, exp_two_mul]
  field_simp (disch := grind); ring

/-- Third `U`-component RCAM recurrence (, step `3`):
`\hat{O}_{\lambda_1}[U_3] = -\frac{6}{k^2} (U_0 U_2' + U_1 U_1' + U_2 U_0') +`
`\frac{2 b}{a k^2} (V_0 V_2' + V_1 V_1' + V_2 V_0')`. -/
theorem rcam_step_U3 {a b k c1 c2 l1 l2 : ℝ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0)
    (hl12 : l1 + l2 ≠ 0) (hl1m2 : l1 - 2 * l2 ≠ 0) (hl1p2 : l1 + 2 * l2 ≠ 0) (ξ : ℝ) :
    rcamScalarOp l1 (rcamU3 a b k c1 c2 l1 l2) ξ =
      -(6 / k ^ 2) * (rcamU0 c1 l1 ξ * deriv (rcamU2 a b k c1 c2 l1 l2) ξ +
          rcamU1 a b k c1 c2 l1 l2 ξ * deriv (rcamU1 a b k c1 c2 l1 l2) ξ +
          rcamU2 a b k c1 c2 l1 l2 ξ * deriv (rcamU0 c1 l1) ξ) +
        (2 * b / (a * k ^ 2)) * (rcamV0 c2 l2 ξ * deriv (rcamV2 a b k c1 c2 l1 l2) ξ +
          rcamV1 k c1 c2 l1 l2 ξ * deriv (rcamV1 k c1 c2 l1 l2) ξ +
          rcamV2 a b k c1 c2 l1 l2 ξ * deriv (rcamV0 c2 l2) ξ) := by
  have h1 : l1 ^ 2 - 4 * l2 ^ 2 ≠ 0 := by grind
  have h2 : l1 ^ 4 - 4 * l1 ^ 2 * l2 ^ 2 ≠ 0 := by grind
  rw [rcamU3_eq_sum, rcamScalarOp_sum3_exp, rcamU2_eq_sum, rcamV2_eq_sum,
    rcamU1_eq_sum, rcamV1_eq_mono, rcamU0_eq_mono, rcamV0_eq_mono,
    deriv_sum2_exp, deriv_sum2_exp, deriv_sum2_exp,
    deriv_const_mul_exp', deriv_const_mul_exp', deriv_const_mul_exp']
  dsimp only; simp only [mul_add, exp_add_mul, exp_four_mul, exp_three_mul, exp_two_mul]
  field_simp (disch := grind); ring

/-- Third `V`-component RCAM recurrence (, step `3`):
`\hat{O}_{\lambda_2}[V_3] = -\frac{3}{k^2} (U_0 V_2' + U_1 V_1' + U_2 V_0')`. -/
theorem rcam_step_V3 {a b k c1 c2 l1 l2 : ℝ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0)
    (hl12 : l1 + l2 ≠ 0) (hl1m2 : l1 - 2 * l2 ≠ 0) (hl1p2 : l1 + 2 * l2 ≠ 0) (ξ : ℝ) :
    rcamScalarOp l2 (rcamV3 a b k c1 c2 l1 l2) ξ =
      -(3 / k ^ 2) * (rcamU0 c1 l1 ξ * deriv (rcamV2 a b k c1 c2 l1 l2) ξ +
          rcamU1 a b k c1 c2 l1 l2 ξ * deriv (rcamV1 k c1 c2 l1 l2) ξ +
          rcamU2 a b k c1 c2 l1 l2 ξ * deriv (rcamV0 c2 l2) ξ) := by
  have h1 : l1 ^ 2 - 4 * l2 ^ 2 ≠ 0 := by grind
  have h2 : l1 ^ 4 - 4 * l1 ^ 2 * l2 ^ 2 ≠ 0 := by grind
  rw [rcamV3_eq_sum, rcamScalarOp_sum2_exp, rcamU2_eq_sum, rcamV2_eq_sum,
    rcamU1_eq_sum, rcamV1_eq_mono, rcamU0_eq_mono, rcamV0_eq_mono,
    deriv_sum2_exp, deriv_const_mul_exp', deriv_const_mul_exp']
  dsimp only; simp only [exp_add_mul, exp_three_mul, exp_two_mul]
  field_simp (disch := grind); ring

/-! ### 3. Boundary Decay of Iterates as `\xi \to -\infty` -/

private theorem tendsto_const_mul_exp_atBot {A μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun ξ ↦ A * Real.exp (μ * ξ)) atBot (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hμ tendsto_id)).const_mul A

/-- Decay of `U_0` at `-\infty` when `\lambda_1 > 0`. -/
theorem tendsto_rcamU0_atBot (c1 : ℝ) {l1 : ℝ} (hl1 : 0 < l1) :
    Tendsto (rcamU0 c1 l1) atBot (𝓝 0) :=
  tendsto_const_mul_exp_atBot hl1

/-- Decay of `V_0` at `-\infty` when `\lambda_2 > 0`. -/
theorem tendsto_rcamV0_atBot (c2 : ℝ) {l2 : ℝ} (hl2 : 0 < l2) :
    Tendsto (rcamV0 c2 l2) atBot (𝓝 0) :=
  tendsto_const_mul_exp_atBot hl2

/-- Decay of `U_1` at `-\infty` when `\lambda_1, \lambda_2 > 0`. -/
theorem tendsto_rcamU1_atBot (a b k c1 c2 : ℝ) {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) :
    Tendsto (rcamU1 a b k c1 c2 l1 l2) atBot (𝓝 0) := by
  rw [rcamU1_eq_sum]
  simpa using (tendsto_const_mul_exp_atBot (by linarith : 0 < 2 * l1)).add
    (tendsto_const_mul_exp_atBot (by linarith : 0 < 2 * l2))

/-- Decay of `V_1` at `-\infty` when `\lambda_1, \lambda_2 > 0`. -/
theorem tendsto_rcamV1_atBot (k c1 c2 : ℝ) {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) :
    Tendsto (rcamV1 k c1 c2 l1 l2) atBot (𝓝 0) := by
  rw [rcamV1_eq_mono]
  exact tendsto_const_mul_exp_atBot (by linarith : 0 < l1 + l2)

/-- Decay of `U_2` at `-\infty` when `\lambda_1, \lambda_2 > 0`. -/
theorem tendsto_rcamU2_atBot (a b k c1 c2 : ℝ) {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) :
    Tendsto (rcamU2 a b k c1 c2 l1 l2) atBot (𝓝 0) := by
  rw [rcamU2_eq_sum]
  simpa using (tendsto_const_mul_exp_atBot (by linarith : 0 < 3 * l1)).add
    (tendsto_const_mul_exp_atBot (by linarith : 0 < l1 + 2 * l2))

/-- Decay of `V_2` at `-\infty` when `\lambda_1, \lambda_2 > 0`. -/
theorem tendsto_rcamV2_atBot (a b k c1 c2 : ℝ) {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) :
    Tendsto (rcamV2 a b k c1 c2 l1 l2) atBot (𝓝 0) := by
  rw [rcamV2_eq_sum]
  simpa using (tendsto_const_mul_exp_atBot (by linarith : 0 < 2 * l1 + l2)).add
    (tendsto_const_mul_exp_atBot (by linarith : 0 < 3 * l2))

/-- Decay of `U_3` at `-\infty` when `\lambda_1, \lambda_2 > 0`. -/
theorem tendsto_rcamU3_atBot (a b k c1 c2 : ℝ) {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) :
    Tendsto (rcamU3 a b k c1 c2 l1 l2) atBot (𝓝 0) := by
  rw [rcamU3_eq_sum]
  simpa using ((tendsto_const_mul_exp_atBot (by linarith : 0 < 4 * l1)).add
    (tendsto_const_mul_exp_atBot (by linarith : 0 < 2 * (l1 + l2)))).add
    (tendsto_const_mul_exp_atBot (by linarith : 0 < 4 * l2))

/-- Decay of `V_3` at `-\infty` when `\lambda_1, \lambda_2 > 0`. -/
theorem tendsto_rcamV3_atBot (a b k c1 c2 : ℝ) {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) :
    Tendsto (rcamV3 a b k c1 c2 l1 l2) atBot (𝓝 0) := by
  rw [rcamV3_eq_sum]
  simpa using (tendsto_const_mul_exp_atBot (by linarith : 0 < 3 * l1 + l2)).add
    (tendsto_const_mul_exp_atBot (by linarith : 0 < l1 + 3 * l2))

/-! ### 4. Generating-Function Taylor Expansion Match (`FcKdV_IOP.tex:294-326`) -/

private theorem genQ0_ne_zero {a k l1 l2 : ℝ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0)
    (hl12 : l1 + l2 ≠ 0) (hl1m2 : l1 - 2 * l2 ≠ 0) (hl1p2 : l1 + 2 * l2 ≠ 0) :
    16 * a * k ^ 6 * l1 ^ 2 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3 ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) ha) (pow_ne_zero 6 hk)) (pow_ne_zero 2 hl1))
    (pow_ne_zero 2 hl2)) hl1m2) (pow_ne_zero 2 hl12)) (pow_ne_zero 3 hl1p2)

/-- Nonvanishing of `Q(\xi, 0)` under the non-degeneracy assumptions on
`a, k, \lambda_1, \lambda_2`. -/
theorem genQ_at_zero_ne_zero {a b k c1 c2 l1 l2 : ℝ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0)
    (hl12 : l1 + l2 ≠ 0) (hl1m2 : l1 - 2 * l2 ≠ 0) (hl1p2 : l1 + 2 * l2 ≠ 0) (ξ : ℝ) :
    genQ a b k c1 c2 l1 l2 ξ 0 ≠ 0 := by
  rw [show genQ a b k c1 c2 l1 l2 ξ 0 =
      16 * a * k ^ 6 * l1 ^ 2 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3 by
    rw [genQ_apply]; ring]
  exact genQ0_ne_zero ha hk hl1 hl2 hl12 hl1m2 hl1p2

private theorem adomianPoly_poly4 (c0 c1 c2 c3 c4 : ℝ) (n : ℕ) :
    adomianPoly n (fun ε ↦ c0 + c1 * ε + c2 * ε ^ 2 + c3 * ε ^ 3 + c4 * ε ^ 4) =
      match n with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | _ => 0 := by
  have heq : (fun ε : ℝ ↦ c0 + c1 * ε + c2 * ε ^ 2 + c3 * ε ^ 3 + c4 * ε ^ 4) =
      fun ε ↦ (c0 * ε ^ 0 + c1 * ε ^ 1 + c2 * ε ^ 2 + c3 * ε ^ 3) + c4 * ε ^ 4 := by
    ext ε; simp
  rw [heq, adomianPoly_add (by fun_prop) (by fun_prop),
    adomianPoly_add (by fun_prop) (by fun_prop), adomianPoly_add (by fun_prop) (by fun_prop),
    adomianPoly_add (by fun_prop) (by fun_prop)]
  simp only [adomianPoly_const_mul, adomianPoly_pow_self]
  rcases n with _ | _ | _ | _ | _ | n <;> simp

private theorem genVNum_eq_poly (a k c1 c2 l1 l2 ξ : ℝ) :
    genVNum a k c1 c2 l1 l2 ξ = fun ε ↦
      16 * a * c2 * k ^ 6 * l1 ^ 2 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) *
          (l1 + 2 * l2) ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) * Real.exp (l2 * ξ) +
        (8 * a * c1 * c2 * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) * (l1 + 2 * l2) ^ 2 *
            (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) * Real.exp (l1 * ξ) * Real.exp (l2 * ξ)) * ε +
        0 * ε ^ 2 + 0 * ε ^ 3 + 0 * ε ^ 4 := by
  ext ε; rw [genVNum_apply]; ring

private theorem genUNum_eq_poly (a b k c1 c2 l1 l2 ξ : ℝ) :
    genUNum a b k c1 c2 l1 l2 ξ = fun ε ↦
      (256 * c1 * a ^ 2 * k ^ 12 * l1 ^ 4 * l2 ^ 4 * (l1 - 2 * l2) ^ 2 * (l1 + l2) ^ 4 *
          (l1 + 2 * l2) ^ 6 * Real.exp (l1 * ξ)) +
        (-256 * a * b * k ^ 10 * c2 ^ 2 * l1 ^ 4 * l2 ^ 4 * (l1 - 2 * l2) * (l1 + l2) ^ 2 *
            (l1 + 2 * l2) ^ 3 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 *
            Real.exp (2 * l2 * ξ)) * ε +
        (-64 * a * b * c1 * c2 ^ 2 * k ^ 8 * l1 ^ 2 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) ^ 2 *
            (l1 + 2 * l2) ^ 3 * (l1 ^ 2 - 4 * l2 ^ 2) ^ 2 * (l1 ^ 2 + l2 ^ 2) *
            Real.exp ((l1 + 2 * l2) * ξ)) * ε ^ 2 +
        (-64 * a * b * c1 ^ 2 * c2 ^ 2 * k ^ 6 * l2 ^ 4 * (l1 - 2 * l2) * (l1 + l2) ^ 2 *
            (l1 + 2 * l2) ^ 3 * (l1 ^ 2 - 3 * l1 * l2 + 2 * l2 ^ 2) ^ 2 *
            Real.exp (2 * (l1 + l2) * ξ)) * ε ^ 3 +
        (4 * b ^ 2 * c1 * c2 ^ 4 * k ^ 4 * l1 ^ 4 * (l1 - 2 * l2) ^ 2 * (l1 + l2) ^ 2 *
            (l1 + 2 * l2) ^ 2 * (l1 - l2) ^ 2 * Real.exp ((l1 + 4 * l2) * ξ)) * ε ^ 4 := by
  ext ε; rw [genUNum_apply]; ring

private theorem contDiffAt_genQ (a b k c1 c2 l1 l2 ξ ε : ℝ) :
    ContDiffAt ℝ ⊤ (genQ a b k c1 c2 l1 l2 ξ) ε := by
  have heq : genQ a b k c1 c2 l1 l2 ξ = fun t ↦
      8 * a * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3 *
          (t * c1 * Real.exp (l1 * ξ) + 2 * k ^ 2 * l1 ^ 2) -
        b * t ^ 2 * c2 ^ 2 * Real.exp (2 * l2 * ξ) *
          (t * c1 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 * Real.exp (l1 * ξ) +
            2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2) :=
    funext (genQ_apply a b k c1 c2 l1 l2 ξ)
  rw [heq]; fun_prop

private theorem adomianPoly_genQ (a b k c1 c2 l1 l2 ξ : ℝ) (n : ℕ) :
    adomianPoly n (genQ a b k c1 c2 l1 l2 ξ) =
      match n with
      | 0 => 16 * a * k ^ 6 * l1 ^ 2 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3
      | 1 => 8 * a * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3 *
          c1 * Real.exp (l1 * ξ)
      | 2 => -2 * b * c2 ^ 2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 *
          Real.exp (2 * l2 * ξ)
      | 3 => -b * c1 * c2 ^ 2 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 *
          Real.exp (l1 * ξ) * Real.exp (2 * l2 * ξ)
      | _ => 0 := by
  have heq : genQ a b k c1 c2 l1 l2 ξ = fun ε ↦
      16 * a * k ^ 6 * l1 ^ 2 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3 +
        (8 * a * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3 *
            c1 * Real.exp (l1 * ξ)) * ε +
        (-2 * b * c2 ^ 2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 *
            Real.exp (2 * l2 * ξ)) * ε ^ 2 +
        (-b * c1 * c2 ^ 2 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 *
            Real.exp (l1 * ξ) * Real.exp (2 * l2 * ξ)) * ε ^ 3 + 0 * ε ^ 4 := by
    ext ε; rw [genQ_apply]; ring
  rw [heq, adomianPoly_poly4]
  rcases n with _ | _ | _ | _ | _ | n <;> simp

private theorem adomianPoly_genQ2 (n : ℕ) (a b k c1 c2 l1 l2 ξ : ℝ) :
    adomianPoly n (fun ε ↦ (genQ a b k c1 c2 l1 l2 ξ ε) ^ 2) =
      ∑ j ∈ Finset.range (n + 1),
        adomianPoly j (genQ a b k c1 c2 l1 l2 ξ) *
          adomianPoly (n - j) (genQ a b k c1 c2 l1 l2 ξ) := by
  have hsq : (fun ε ↦ (genQ a b k c1 c2 l1 l2 ξ ε) ^ 2) =
      fun ε ↦ genQ a b k c1 c2 l1 l2 ξ ε * genQ a b k c1 c2 l1 l2 ξ ε := by ext ε; ring
  have hQ : ContDiffAt ℝ n (genQ a b k c1 c2 l1 l2 ξ) 0 :=
    (contDiffAt_genQ a b k c1 c2 l1 l2 ξ 0).of_le (by exact_mod_cast le_top)
  rw [hsq, adomianPoly_mul hQ hQ]

private theorem genV_match_eq (n : ℕ) {a b k c1 c2 l1 l2 : ℝ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0)
    (hl12 : l1 + l2 ≠ 0) (hl1m2 : l1 - 2 * l2 ≠ 0) (hl1p2 : l1 + 2 * l2 ≠ 0) (ξ : ℝ) :
    ∑ j ∈ Finset.range (n + 1),
        adomianPoly j (genQ a b k c1 c2 l1 l2 ξ) *
          adomianPoly (n - j) (genV a b k c1 c2 l1 l2 ξ) =
      adomianPoly n (genVNum a k c1 c2 l1 l2 ξ) := by
  have hQ0 := genQ_at_zero_ne_zero (b := b) (c1 := c1) (c2 := c2) ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ
  have hQ : ContDiffAt ℝ n (genQ a b k c1 c2 l1 l2 ξ) 0 :=
    (contDiffAt_genQ a b k c1 c2 l1 l2 ξ 0).of_le (by exact_mod_cast le_top)
  have hV : ContDiffAt ℝ n (genV a b k c1 c2 l1 l2 ξ) 0 := by
    have hnum : ContDiffAt ℝ ⊤ (genVNum a k c1 c2 l1 l2 ξ) 0 := by rw [genVNum_eq_poly]; fun_prop
    have heq : genV a b k c1 c2 l1 l2 ξ = fun ε ↦
        genVNum a k c1 c2 l1 l2 ξ ε / genQ a b k c1 c2 l1 l2 ξ ε :=
      funext (genV_apply a b k c1 c2 l1 l2 ξ)
    rw [heq]
    exact (hnum.div (contDiffAt_genQ a b k c1 c2 l1 l2 ξ 0) hQ0).of_le (by exact_mod_cast le_top)
  rw [← adomianPoly_mul hQ hV]
  apply adomianPoly_congr
  filter_upwards [(contDiffAt_genQ a b k c1 c2 l1 l2 ξ 0).continuousAt.eventually_ne hQ0] with ε hQε
  rw [genV_apply, mul_div_cancel₀ _ hQε]

private theorem genU_match_eq (n : ℕ) {a b k c1 c2 l1 l2 : ℝ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0)
    (hl12 : l1 + l2 ≠ 0) (hl1m2 : l1 - 2 * l2 ≠ 0) (hl1p2 : l1 + 2 * l2 ≠ 0) (ξ : ℝ) :
    ∑ j ∈ Finset.range (n + 1),
        adomianPoly j (fun ε ↦ (genQ a b k c1 c2 l1 l2 ξ ε) ^ 2) *
          adomianPoly (n - j) (genU a b k c1 c2 l1 l2 ξ) =
      adomianPoly n (genUNum a b k c1 c2 l1 l2 ξ) := by
  have hQ0 := genQ_at_zero_ne_zero (b := b) (c1 := c1) (c2 := c2) ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ
  have hQ2 : ContDiffAt ℝ n (fun ε ↦ (genQ a b k c1 c2 l1 l2 ξ ε) ^ 2) 0 :=
    ((contDiffAt_genQ a b k c1 c2 l1 l2 ξ 0).pow 2).of_le (by exact_mod_cast le_top)
  have hU : ContDiffAt ℝ n (genU a b k c1 c2 l1 l2 ξ) 0 := by
    have hnum : ContDiffAt ℝ ⊤ (genUNum a b k c1 c2 l1 l2 ξ) 0 := by rw [genUNum_eq_poly]; fun_prop
    have heq : genU a b k c1 c2 l1 l2 ξ = fun ε ↦
        genUNum a b k c1 c2 l1 l2 ξ ε / (genQ a b k c1 c2 l1 l2 ξ ε) ^ 2 :=
      funext (genU_apply a b k c1 c2 l1 l2 ξ)
    rw [heq]
    exact (hnum.div ((contDiffAt_genQ a b k c1 c2 l1 l2 ξ 0).pow 2)
      (pow_ne_zero 2 hQ0)).of_le (by exact_mod_cast le_top)
  rw [← adomianPoly_mul hQ2 hU]
  apply adomianPoly_congr
  filter_upwards [(contDiffAt_genQ a b k c1 c2 l1 l2 ξ 0).continuousAt.eventually_ne hQ0] with ε hQε
  rw [genU_apply, mul_div_cancel₀ _ (pow_ne_zero 2 hQε)]

/-- Zeroth Adomian polynomial of `V(\xi, \epsilon)` matches `V_0(\xi)`. -/
theorem adomianPoly_genV_zero {a b k c1 c2 l1 l2 : ℝ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0)
    (hl12 : l1 + l2 ≠ 0) (hl1m2 : l1 - 2 * l2 ≠ 0) (hl1p2 : l1 + 2 * l2 ≠ 0) (ξ : ℝ) :
    adomianPoly 0 (genV a b k c1 c2 l1 l2 ξ) = rcamV0 c2 l2 ξ := by
  have hm := genV_match_eq 0 (b := b) (c1 := c1) (c2 := c2) ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self,
    adomianPoly_genQ, genVNum_eq_poly, adomianPoly_poly4] at hm
  rw [rcamV0_apply]
  apply mul_left_cancel₀ (genQ0_ne_zero ha hk hl1 hl2 hl12 hl1m2 hl1p2)
  linear_combination hm

/-- First Adomian polynomial of `V(\xi, \epsilon)` matches `V_1(\xi)`. -/
theorem adomianPoly_genV_one {a b k c1 c2 l1 l2 : ℝ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0)
    (hl12 : l1 + l2 ≠ 0) (hl1m2 : l1 - 2 * l2 ≠ 0) (hl1p2 : l1 + 2 * l2 ≠ 0) (ξ : ℝ) :
    adomianPoly 1 (genV a b k c1 c2 l1 l2 ξ) = rcamV1 k c1 c2 l1 l2 ξ := by
  have hm := genV_match_eq 1 (b := b) (c1 := c1) (c2 := c2) ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    adomianPoly_genV_zero ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ, rcamV0_apply, adomianPoly_genQ,
    genVNum_eq_poly, adomianPoly_poly4] at hm
  rw [rcamV1_apply]
  apply mul_left_cancel₀ (genQ0_ne_zero ha hk hl1 hl2 hl12 hl1m2 hl1p2)
  rw [eq_sub_of_add_eq hm, exp_add_mul]
  field_simp (disch := grind); ring

/-- Second Adomian polynomial of `V(\xi, \epsilon)` matches `V_2(\xi)`. -/
theorem adomianPoly_genV_two {a b k c1 c2 l1 l2 : ℝ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0)
    (hl12 : l1 + l2 ≠ 0) (hl1m2 : l1 - 2 * l2 ≠ 0) (hl1p2 : l1 + 2 * l2 ≠ 0) (ξ : ℝ) :
    adomianPoly 2 (genV a b k c1 c2 l1 l2 ξ) = rcamV2 a b k c1 c2 l1 l2 ξ := by
  have hm := genV_match_eq 2 (b := b) (c1 := c1) (c2 := c2) ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.reduceSub, Nat.sub_self, adomianPoly_genV_zero ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ,
    adomianPoly_genV_one ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ,
    rcamV0_apply, rcamV1_apply, adomianPoly_genQ, genVNum_eq_poly, adomianPoly_poly4] at hm
  simp only [add_assoc] at hm
  have h1 : l1 ^ 2 - 4 * l2 ^ 2 ≠ 0 := by grind
  rw [rcamV2_apply]
  apply mul_left_cancel₀ (genQ0_ne_zero ha hk hl1 hl2 hl12 hl1m2 hl1p2)
  rw [eq_sub_of_add_eq hm]
  simp only [exp_add_mul, exp_two_mul]
  field_simp (disch := grind); ring

/-- Third Adomian polynomial of `V(\xi, \epsilon)` matches `V_3(\xi)`. -/
theorem adomianPoly_genV_three {a b k c1 c2 l1 l2 : ℝ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0)
    (hl12 : l1 + l2 ≠ 0) (hl1m2 : l1 - 2 * l2 ≠ 0) (hl1p2 : l1 + 2 * l2 ≠ 0) (ξ : ℝ) :
    adomianPoly 3 (genV a b k c1 c2 l1 l2 ξ) = rcamV3 a b k c1 c2 l1 l2 ξ := by
  have hm := genV_match_eq 3 (b := b) (c1 := c1) (c2 := c2) ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.reduceSub, Nat.sub_self, adomianPoly_genV_zero ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ,
    adomianPoly_genV_one ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ,
    adomianPoly_genV_two ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ,
    rcamV0_apply, rcamV1_apply, rcamV2_apply, adomianPoly_genQ, genVNum_eq_poly,
    adomianPoly_poly4] at hm
  simp only [add_assoc] at hm
  have h1 : l1 ^ 2 - 4 * l2 ^ 2 ≠ 0 := by grind
  rw [rcamV3_apply]
  apply mul_left_cancel₀ (genQ0_ne_zero ha hk hl1 hl2 hl12 hl1m2 hl1p2)
  rw [eq_sub_of_add_eq hm]
  simp only [exp_add_mul, exp_two_mul]
  field_simp (disch := grind); ring

/-- Zeroth Adomian polynomial of `U(\xi, \epsilon)` matches `U_0(\xi)`. -/
theorem adomianPoly_genU_zero {a b k c1 c2 l1 l2 : ℝ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0)
    (hl12 : l1 + l2 ≠ 0) (hl1m2 : l1 - 2 * l2 ≠ 0) (hl1p2 : l1 + 2 * l2 ≠ 0) (ξ : ℝ) :
    adomianPoly 0 (genU a b k c1 c2 l1 l2 ξ) = rcamU0 c1 l1 ξ := by
  have hm := genU_match_eq 0 (b := b) (c1 := c1) (c2 := c2) ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self,
    adomianPoly_genQ2, adomianPoly_genQ, genUNum_eq_poly, adomianPoly_poly4] at hm
  rw [rcamU0_apply]
  apply mul_left_cancel₀ (pow_ne_zero 2 (genQ0_ne_zero ha hk hl1 hl2 hl12 hl1m2 hl1p2))
  linear_combination hm

/-- First Adomian polynomial of `U(\xi, \epsilon)` matches `U_1(\xi)`. -/
theorem adomianPoly_genU_one {a b k c1 c2 l1 l2 : ℝ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0)
    (hl12 : l1 + l2 ≠ 0) (hl1m2 : l1 - 2 * l2 ≠ 0) (hl1p2 : l1 + 2 * l2 ≠ 0) (ξ : ℝ) :
    adomianPoly 1 (genU a b k c1 c2 l1 l2 ξ) = rcamU1 a b k c1 c2 l1 l2 ξ := by
  have hm := genU_match_eq 1 (b := b) (c1 := c1) (c2 := c2) ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    adomianPoly_genU_zero ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ, rcamU0_apply,
    adomianPoly_genQ2, adomianPoly_genQ, genUNum_eq_poly, adomianPoly_poly4] at hm
  simp only [add_assoc] at hm
  have h1 : l1 ^ 2 - 4 * l2 ^ 2 ≠ 0 := by grind
  have h2 : l1 ^ 4 - 4 * l1 ^ 2 * l2 ^ 2 ≠ 0 := by grind
  apply mul_left_cancel₀ (pow_ne_zero 2 (genQ0_ne_zero ha hk hl1 hl2 hl12 hl1m2 hl1p2))
  rw [sq, eq_sub_of_add_eq hm, rcamU1_eq_sum]
  dsimp only; simp only [exp_two_mul]; field_simp (disch := grind); ring

/-- Second Adomian polynomial of `U(\xi, \epsilon)` matches `U_2(\xi)`. -/
theorem adomianPoly_genU_two {a b k c1 c2 l1 l2 : ℝ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0)
    (hl12 : l1 + l2 ≠ 0) (hl1m2 : l1 - 2 * l2 ≠ 0) (hl1p2 : l1 + 2 * l2 ≠ 0) (ξ : ℝ) :
    adomianPoly 2 (genU a b k c1 c2 l1 l2 ξ) = rcamU2 a b k c1 c2 l1 l2 ξ := by
  have hm := genU_match_eq 2 (b := b) (c1 := c1) (c2 := c2) ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.reduceSub, Nat.sub_self, adomianPoly_genU_zero ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ,
    adomianPoly_genU_one ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ,
    rcamU0_apply, adomianPoly_genQ2, adomianPoly_genQ, genUNum_eq_poly, adomianPoly_poly4] at hm
  simp only [add_assoc] at hm
  have h1 : l1 ^ 2 - 4 * l2 ^ 2 ≠ 0 := by grind
  have h2 : l1 ^ 4 - 4 * l1 ^ 2 * l2 ^ 2 ≠ 0 := by grind
  apply mul_left_cancel₀ (pow_ne_zero 2 (genQ0_ne_zero ha hk hl1 hl2 hl12 hl1m2 hl1p2))
  rw [sq, eq_sub_of_add_eq hm, rcamU2_apply, rcamU1_eq_sum]
  dsimp only; simp only [exp_add_mul, exp_two_mul]; field_simp (disch := grind); ring

/-- Third Adomian polynomial of `U(\xi, \epsilon)` matches `U_3(\xi)`. -/
theorem adomianPoly_genU_three {a b k c1 c2 l1 l2 : ℝ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0)
    (hl12 : l1 + l2 ≠ 0) (hl1m2 : l1 - 2 * l2 ≠ 0) (hl1p2 : l1 + 2 * l2 ≠ 0) (ξ : ℝ) :
    adomianPoly 3 (genU a b k c1 c2 l1 l2 ξ) = rcamU3 a b k c1 c2 l1 l2 ξ := by
  have hm := genU_match_eq 3 (b := b) (c1 := c1) (c2 := c2) ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.reduceSub, Nat.sub_self, adomianPoly_genU_zero ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ,
    adomianPoly_genU_one ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ,
    adomianPoly_genU_two ha hk hl1 hl2 hl12 hl1m2 hl1p2 ξ,
    rcamU0_apply, rcamU2_apply, adomianPoly_genQ2, adomianPoly_genQ, genUNum_eq_poly,
    adomianPoly_poly4] at hm
  simp only [add_assoc] at hm
  have h1 : l1 ^ 2 - 4 * l2 ^ 2 ≠ 0 := by grind
  have h2 : l1 ^ 4 - 4 * l1 ^ 2 * l2 ^ 2 ≠ 0 := by grind
  apply mul_left_cancel₀ (pow_ne_zero 2 (genQ0_ne_zero ha hk hl1 hl2 hl12 hl1m2 hl1p2))
  rw [sq, eq_sub_of_add_eq hm, rcamU3_apply, rcamU1_eq_sum]
  dsimp only; simp only [mul_add, exp_add_mul, exp_four_mul, exp_two_mul]
  field_simp (disch := grind); ring

/-- Evaluating `Q(\xi, \epsilon)` at `\epsilon = 1` recovers `solQ(\xi)`. -/
theorem genQ_one_eq_solQ (a b k c1 c2 l1 l2 ξ : ℝ) :
    genQ a b k c1 c2 l1 l2 ξ 1 = solQ a b k c1 c2 l1 l2 ξ := by
  rw [genQ_apply, solQ_apply]
  simp only [one_mul, mul_one, one_pow]

/-- Evaluating `U(\xi, \epsilon)` at `\epsilon = 1` recovers `solU(\xi)`. -/
theorem genU_one_eq_solU (a b k c1 c2 l1 l2 ξ : ℝ) :
    genU a b k c1 c2 l1 l2 ξ 1 = solU a b k c1 c2 l1 l2 ξ := by
  rw [genU_apply, solU_apply, genQ_one_eq_solQ, genUNum_apply, solUNum_apply]
  simp only [one_mul, mul_one, one_pow]

/-- Evaluating `V(\xi, \epsilon)` at `\epsilon = 1` recovers `solV(\xi)`. -/
theorem genV_one_eq_solV (a b k c1 c2 l1 l2 ξ : ℝ) :
    genV a b k c1 c2 l1 l2 ξ 1 = solV a b k c1 c2 l1 l2 ξ := by
  rw [genV_apply, solV_apply, genQ_one_eq_solQ, genVNum_apply, solVNum_apply]
  simp only [one_mul]

end

end Papers.arxiv_2011_01471
