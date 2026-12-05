module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julia Brandes and Igor E. Shparlinski, "Two-dimensional Weyl sums failing square-root
cancellation along lines", arXiv:2012.08877v1 (https://arxiv.org/abs/2012.08877v1; Arkiv för
Matematik 61 (2023), no. 2, Art. 1, DOI: https://doi.org/10.4310/arkiv.2023.v61.n2.a1). Original
paper copyright (c) 2020, 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.GaussSum.LinearQuadratic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Data.ZMod.Count

/-!
# Two-Dimensional Weyl Sums, Torus Descents, Modular Polynomial Sums, and Linear Integrals

Foundational definitions and basic APIs for the two-dimensional Weyl exponential sums
`Papers.«arxiv_2012_08877».twoDimWeylSum` and `Papers.«arxiv_2012_08877».linearPolyWeylSum`,
their unit-torus descents
`Papers.«arxiv_2012_08877».twoDimWeylSumTorus` and
`Papers.«arxiv_2012_08877».linearPolyWeylSumTorus` onto `UnitAddCircle`,
the complete rational polynomial sum `Papers.«arxiv_2012_08877».completeLinearPolySum`, and the
continuous
linear oscillatory integral `Papers.«arxiv_2012_08877».linearOscIntegral`.

## Main declarations

- `Papers.«arxiv_2012_08877».twoDimWeylSum`, `Papers.«arxiv_2012_08877».twoDimWeylSum_def`,
  `Papers.«arxiv_2012_08877».twoDimWeylSum_periodic_left`,
  `Papers.«arxiv_2012_08877».twoDimWeylSum_periodic_right`,
  `Papers.«arxiv_2012_08877».continuous_twoDimWeylSum`,
  `Papers.«arxiv_2012_08877».norm_twoDimWeylSum_le`:
  two-dimensional Weyl sum $f(\alpha_1, \alpha_2)$ over $1 \le x \le P$, periodicity, joint
  continuity, and trivial upper bound.
- `Papers.«arxiv_2012_08877».linearPolyWeylSum`, `Papers.«arxiv_2012_08877».linearPolyWeylSum_def`,
  `Papers.«arxiv_2012_08877».twoDimWeylSum_eq_linearPolyWeylSum`,
  `Papers.«arxiv_2012_08877».linearPolyWeylSum_zero_right`:
  reparametrized sum $g(\alpha, \gamma)$ and the identity
  $f(\alpha_1, \alpha_2) = g(\alpha_1, \alpha_1 + \alpha_2)$.
- `Papers.«arxiv_2012_08877».twoDimWeylSumTorus`,
  `Papers.«arxiv_2012_08877».linearPolyWeylSumTorus`,
  `Papers.«arxiv_2012_08877».twoDimWeylSumTorus_eq_linearPolyWeylSumTorus`,
  `Papers.«arxiv_2012_08877».bddAbove_range_norm_twoDimWeylSumTorus`:
  well-defined descents onto `UnitAddCircle` (`AddCircle (1 : ℝ)`), torus reparametrization, and
  upper boundedness of $|f(\cdot, \alpha_2)|$.
- `Papers.«arxiv_2012_08877».completeLinearPolySum`,
  `Papers.«arxiv_2012_08877».completeLinearPolySum_eq_sum_range`,
  `Papers.«arxiv_2012_08877».completeLinearPolySum_eq_sum_stdAddChar`,
  `Papers.«arxiv_2012_08877».completeLinearPolySum_deg_two_eq`,
  `Papers.«arxiv_2012_08877».norm_completeLinearPolySum_deg_two_eq`:
  complete exponential sum $S(q; a, c)$ modulo $q$, character bridge to `ZMod.stdAddChar`, and
  identification with `GaussSum.linQuadGaussSum` when $\deg \varphi = 2$.
- `Papers.«arxiv_2012_08877».linearOscIntegral`,
  `Papers.«arxiv_2012_08877».linearOscIntegral_eq_div`,
  `Papers.«arxiv_2012_08877».norm_linearOscIntegral_eq_abs_sin_div`,
  `Papers.«arxiv_2012_08877».norm_linearOscIntegral_le_min`,
  `Papers.«arxiv_2012_08877».norm_linearOscIntegral_le_expSumCap`,
  `Papers.«arxiv_2012_08877».le_norm_linearOscIntegral_of_abs_mul_le`,
  `Papers.«arxiv_2012_08877».le_norm_linearOscIntegral_of_abs_pi_mul_le`:
  continuous linear oscillatory integral $I(\beta)$, closed-form evaluation, upper bounds, and
  Jordan-inequality lower bounds.

## Source correspondence

- `main.tex` (`arXiv:2012.08877v1`):
  - Eq. (1.3) (Section 1, Theorem 1): `Papers.«arxiv_2012_08877».twoDimWeylSum`,
    `Papers.«arxiv_2012_08877».twoDimWeylSumTorus`.
  - Eq. (2.1) (Section 2.1): `Papers.«arxiv_2012_08877».linearPolyWeylSum`,
    `Papers.«arxiv_2012_08877».twoDimWeylSum_eq_linearPolyWeylSum`,
    `Papers.«arxiv_2012_08877».linearPolyWeylSumTorus`,
    `Papers.«arxiv_2012_08877».twoDimWeylSumTorus_eq_linearPolyWeylSumTorus`.
  - Section 2.1, definition of $S(q; a, c)$ and $I(\beta)$:
    `Papers.«arxiv_2012_08877».completeLinearPolySum`,
    `Papers.«arxiv_2012_08877».linearOscIntegral`.
  - Eq. (2.2) (Section 2.1): `Papers.«arxiv_2012_08877».linearOscIntegral_eq_div`,
    `Papers.«arxiv_2012_08877».norm_linearOscIntegral_eq_abs_sin_div`,
    `Papers.«arxiv_2012_08877».norm_linearOscIntegral_le_min`,
    `Papers.«arxiv_2012_08877».norm_linearOscIntegral_le_expSumCap`,
    `Papers.«arxiv_2012_08877».le_norm_linearOscIntegral_of_abs_mul_le`,
    `Papers.«arxiv_2012_08877».le_norm_linearOscIntegral_of_abs_pi_mul_le`.
-/

public section

open scoped Polynomial
open CircleMethod

namespace Papers.«arxiv_2012_08877»

/-! ### Two-dimensional and reparametrized Weyl sums -/

/-- The two-dimensional Weyl exponential sum
$f(\alpha_1, \alpha_2) = \sum_{1 \le x \le P} e(\alpha_1 (\varphi(x) + x) + \alpha_2 \varphi(x))$
associated with $\varphi \in \mathbb{Z}[X]$ and length parameter $P \in \mathbb{R}$. -/
noncomputable def twoDimWeylSum (φ : ℤ[X]) (P : ℝ) (α₁ α₂ : ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 ⌊P⌋₊,
    stdExp (α₁ * ((φ.eval (x : ℤ) + (x : ℤ) : ℤ) : ℝ) + α₂ * ((φ.eval (x : ℤ) : ℤ) : ℝ))

/-- Definitional equality for `CircleMethod.twoDimWeylSum`. -/
theorem twoDimWeylSum_def (φ : ℤ[X]) (P α₁ α₂ : ℝ) :
    twoDimWeylSum φ P α₁ α₂ =
      ∑ x ∈ Finset.Icc 1 ⌊P⌋₊,
        stdExp (α₁ * ((φ.eval (x : ℤ) + (x : ℤ) : ℤ) : ℝ) + α₂ * ((φ.eval (x : ℤ) : ℤ) : ℝ)) := by
  rfl

/-- At length bound $P = 0$, `CircleMethod.twoDimWeylSum` vanishes. -/
@[simp, grind =]
theorem twoDimWeylSum_zero (φ : ℤ[X]) (α₁ α₂ : ℝ) : twoDimWeylSum φ 0 α₁ α₂ = 0 := by
  simp [twoDimWeylSum_def]

/-- For $P < 1$, the index set $1 \le x \le \lfloor P \rfloor$ is empty, so
`CircleMethod.twoDimWeylSum` vanishes. -/
theorem twoDimWeylSum_of_lt_one (φ : ℤ[X]) {P : ℝ} (hP : P < 1) (α₁ α₂ : ℝ) :
    twoDimWeylSum φ P α₁ α₂ = 0 := by
  simp [twoDimWeylSum_def, Nat.floor_eq_zero.mpr hP]

/-- Integer-translation invariance in the first frequency of `CircleMethod.twoDimWeylSum`. -/
@[simp, grind =]
theorem twoDimWeylSum_add_intCast_left (φ : ℤ[X]) (P α₁ α₂ : ℝ) (m : ℤ) :
    twoDimWeylSum φ P (α₁ + m) α₂ = twoDimWeylSum φ P α₁ α₂ := by
  simp only [twoDimWeylSum_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show (α₁ + (m : ℝ)) * ((φ.eval (x : ℤ) + (x : ℤ) : ℤ) : ℝ) +
      α₂ * ((φ.eval (x : ℤ) : ℤ) : ℝ) =
      (α₁ * ((φ.eval (x : ℤ) + (x : ℤ) : ℤ) : ℝ) + α₂ * ((φ.eval (x : ℤ) : ℤ) : ℝ)) +
        ((m * (φ.eval (x : ℤ) + (x : ℤ)) : ℤ) : ℝ) by push_cast; ring,
    stdExp_add_intCast]

/-- Integer-translation invariance in the second frequency of `CircleMethod.twoDimWeylSum`. -/
@[simp, grind =]
theorem twoDimWeylSum_add_intCast_right (φ : ℤ[X]) (P α₁ α₂ : ℝ) (m : ℤ) :
    twoDimWeylSum φ P α₁ (α₂ + m) = twoDimWeylSum φ P α₁ α₂ := by
  simp only [twoDimWeylSum_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show α₁ * ((φ.eval (x : ℤ) + (x : ℤ) : ℤ) : ℝ) +
      (α₂ + (m : ℝ)) * ((φ.eval (x : ℤ) : ℤ) : ℝ) =
      (α₁ * ((φ.eval (x : ℤ) + (x : ℤ) : ℤ) : ℝ) + α₂ * ((φ.eval (x : ℤ) : ℤ) : ℝ)) +
        ((m * φ.eval (x : ℤ) : ℤ) : ℝ) by push_cast; ring,
    stdExp_add_intCast]

/-- Periodicity of `CircleMethod.twoDimWeylSum` with period $1$ in the first frequency. -/
theorem twoDimWeylSum_periodic_left (φ : ℤ[X]) (P α₂ : ℝ) :
    Function.Periodic (fun α₁ ↦ twoDimWeylSum φ P α₁ α₂) 1 := fun α₁ ↦ by
  simpa using twoDimWeylSum_add_intCast_left φ P α₁ α₂ 1

/-- Periodicity of `CircleMethod.twoDimWeylSum` with period $1$ in the second frequency. -/
theorem twoDimWeylSum_periodic_right (φ : ℤ[X]) (P α₁ : ℝ) :
    Function.Periodic (twoDimWeylSum φ P α₁) 1 := fun α₂ ↦ by
  simpa using twoDimWeylSum_add_intCast_right φ P α₁ α₂ 1

/-- Joint continuity of `CircleMethod.twoDimWeylSum` on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem continuous_twoDimWeylSum (φ : ℤ[X]) (P : ℝ) :
    Continuous (fun α : ℝ × ℝ ↦ twoDimWeylSum φ P α.1 α.2) := by
  rw [show (fun α : ℝ × ℝ ↦ twoDimWeylSum φ P α.1 α.2) = fun α : ℝ × ℝ ↦
      ∑ x ∈ Finset.Icc 1 ⌊P⌋₊,
        stdExp (α.1 * ((φ.eval (x : ℤ) + (x : ℤ) : ℤ) : ℝ) + α.2 * ((φ.eval (x : ℤ) : ℤ) : ℝ))
    from funext fun α ↦ twoDimWeylSum_def φ P α.1 α.2]
  fun_prop

/-- Trivial triangle-inequality bound $\|f(\alpha_1, \alpha_2)\| \le \lfloor P \rfloor_+$. -/
theorem norm_twoDimWeylSum_le (φ : ℤ[X]) (P α₁ α₂ : ℝ) :
    ‖twoDimWeylSum φ P α₁ α₂‖ ≤ ⌊P⌋₊ := by
  rw [twoDimWeylSum_def]
  exact (norm_sum_le _ _).trans (by simp)

/-- The reparametrized linear-plus-polynomial Weyl sum
$g(\alpha, \gamma) = \sum_{1 \le x \le P} e(\alpha x + \gamma \varphi(x))$. -/
noncomputable def linearPolyWeylSum (φ : ℤ[X]) (P : ℝ) (α γ : ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (α * (x : ℝ) + γ * ((φ.eval (x : ℤ) : ℤ) : ℝ))

/-- Definitional equality for `CircleMethod.linearPolyWeylSum`. -/
theorem linearPolyWeylSum_def (φ : ℤ[X]) (P α γ : ℝ) :
    linearPolyWeylSum φ P α γ =
      ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (α * (x : ℝ) + γ * ((φ.eval (x : ℤ) : ℤ) : ℝ)) := by
  rfl

/-- At length bound $P = 0$, `CircleMethod.linearPolyWeylSum` vanishes. -/
@[simp, grind =]
theorem linearPolyWeylSum_zero (φ : ℤ[X]) (α γ : ℝ) : linearPolyWeylSum φ 0 α γ = 0 := by
  simp [linearPolyWeylSum_def]

/-- For $P < 1$, `CircleMethod.linearPolyWeylSum` vanishes. -/
theorem linearPolyWeylSum_of_lt_one (φ : ℤ[X]) {P : ℝ} (hP : P < 1) (α γ : ℝ) :
    linearPolyWeylSum φ P α γ = 0 := by
  simp [linearPolyWeylSum_def, Nat.floor_eq_zero.mpr hP]

/-- Integer-translation invariance in the first frequency of `CircleMethod.linearPolyWeylSum`. -/
@[simp, grind =]
theorem linearPolyWeylSum_add_intCast_left (φ : ℤ[X]) (P α γ : ℝ) (m : ℤ) :
    linearPolyWeylSum φ P (α + m) γ = linearPolyWeylSum φ P α γ := by
  simp only [linearPolyWeylSum_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show (α + (m : ℝ)) * (x : ℝ) + γ * ((φ.eval (x : ℤ) : ℤ) : ℝ) =
      (α * (x : ℝ) + γ * ((φ.eval (x : ℤ) : ℤ) : ℝ)) + ((m * (x : ℤ) : ℤ) : ℝ) by
      push_cast; ring,
    stdExp_add_intCast]

/-- Integer-translation invariance in the second frequency of `CircleMethod.linearPolyWeylSum`. -/
@[simp, grind =]
theorem linearPolyWeylSum_add_intCast_right (φ : ℤ[X]) (P α γ : ℝ) (m : ℤ) :
    linearPolyWeylSum φ P α (γ + m) = linearPolyWeylSum φ P α γ := by
  simp only [linearPolyWeylSum_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show α * (x : ℝ) + (γ + (m : ℝ)) * ((φ.eval (x : ℤ) : ℤ) : ℝ) =
      (α * (x : ℝ) + γ * ((φ.eval (x : ℤ) : ℤ) : ℝ)) + ((m * φ.eval (x : ℤ) : ℤ) : ℝ) by
      push_cast; ring,
    stdExp_add_intCast]

/-- Periodicity of `CircleMethod.linearPolyWeylSum` with period $1$ in the first frequency. -/
theorem linearPolyWeylSum_periodic_left (φ : ℤ[X]) (P γ : ℝ) :
    Function.Periodic (fun α ↦ linearPolyWeylSum φ P α γ) 1 := fun α ↦ by
  simpa using linearPolyWeylSum_add_intCast_left φ P α γ 1

/-- Periodicity of `CircleMethod.linearPolyWeylSum` with period $1$ in the second frequency. -/
theorem linearPolyWeylSum_periodic_right (φ : ℤ[X]) (P α : ℝ) :
    Function.Periodic (linearPolyWeylSum φ P α) 1 := fun γ ↦ by
  simpa using linearPolyWeylSum_add_intCast_right φ P α γ 1

/-- Trivial triangle-inequality bound $\|g(\alpha, \gamma)\| \le \lfloor P \rfloor_+$. -/
theorem norm_linearPolyWeylSum_le (φ : ℤ[X]) (P α γ : ℝ) :
    ‖linearPolyWeylSum φ P α γ‖ ≤ ⌊P⌋₊ := by
  rw [linearPolyWeylSum_def]
  exact (norm_sum_le _ _).trans (by simp)

/-- Change of variables $f(\alpha_1, \alpha_2) = g(\alpha_1, \alpha_1 + \alpha_2)$. -/
theorem twoDimWeylSum_eq_linearPolyWeylSum (φ : ℤ[X]) (P α₁ α₂ : ℝ) :
    twoDimWeylSum φ P α₁ α₂ = linearPolyWeylSum φ P α₁ (α₁ + α₂) := by
  simp only [twoDimWeylSum_def, linearPolyWeylSum_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  push_cast
  ring

/-- Evaluation of `CircleMethod.linearPolyWeylSum` at $\gamma = 0$ as a linear exponential sum. -/
theorem linearPolyWeylSum_zero_right (φ : ℤ[X]) (P α : ℝ) :
    linearPolyWeylSum φ P α 0 = ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (α * (x : ℝ)) := by
  simp [linearPolyWeylSum_def]

/-! ### Descents onto the unit torus -/

/-- Descent of `CircleMethod.twoDimWeylSum` onto `UnitAddCircle` ($\mathbb{R} / \mathbb{Z}$). -/
noncomputable def twoDimWeylSumTorus (φ : ℤ[X]) (P : ℝ) (α₁ α₂ : UnitAddCircle) : ℂ :=
  Function.Periodic.lift
    (f := fun x : ℝ ↦ Function.Periodic.lift (twoDimWeylSum_periodic_right φ P x) α₂)
    (fun x ↦ Quotient.ind (motive := fun q : UnitAddCircle ↦
      Function.Periodic.lift (twoDimWeylSum_periodic_right φ P (x + 1)) q =
        Function.Periodic.lift (twoDimWeylSum_periodic_right φ P x) q)
      (fun y ↦ twoDimWeylSum_periodic_left φ P y x) α₂)
    α₁

/-- Definitional equality for `CircleMethod.twoDimWeylSumTorus`. -/
theorem twoDimWeylSumTorus_def (φ : ℤ[X]) (P : ℝ) (α₁ α₂ : UnitAddCircle) :
    twoDimWeylSumTorus φ P α₁ α₂ =
      Function.Periodic.lift
        (f := fun x : ℝ ↦ Function.Periodic.lift (twoDimWeylSum_periodic_right φ P x) α₂)
        (fun x ↦ Quotient.ind (motive := fun q : UnitAddCircle ↦
          Function.Periodic.lift (twoDimWeylSum_periodic_right φ P (x + 1)) q =
            Function.Periodic.lift (twoDimWeylSum_periodic_right φ P x) q)
          (fun y ↦ twoDimWeylSum_periodic_left φ P y x) α₂)
        α₁ := by
  rfl

/-- Evaluation of `CircleMethod.twoDimWeylSumTorus` on real representatives. -/
@[simp, grind =]
theorem twoDimWeylSumTorus_coe (φ : ℤ[X]) (P α₁ α₂ : ℝ) :
    twoDimWeylSumTorus φ P (α₁ : UnitAddCircle) (α₂ : UnitAddCircle) =
      twoDimWeylSum φ P α₁ α₂ := by
  rfl

/-- Trivial triangle-inequality bound for `CircleMethod.twoDimWeylSumTorus`. -/
theorem norm_twoDimWeylSumTorus_le (φ : ℤ[X]) (P : ℝ) (α₁ α₂ : UnitAddCircle) :
    ‖twoDimWeylSumTorus φ P α₁ α₂‖ ≤ ⌊P⌋₊ := by
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective α₁
  obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective α₂
  rw [twoDimWeylSumTorus_coe]
  exact norm_twoDimWeylSum_le φ P x₁ x₂

/-- For fixed $\alpha_2 \in \mathbb{T}$, the norms $\|f(\alpha_1, \alpha_2)\|$ as $\alpha_1$
varies over $\mathbb{T}$ are bounded above. -/
theorem bddAbove_range_norm_twoDimWeylSumTorus (φ : ℤ[X]) (P : ℝ) (α₂ : UnitAddCircle) :
    BddAbove (Set.range fun α₁ : UnitAddCircle ↦ ‖twoDimWeylSumTorus φ P α₁ α₂‖) :=
  ⟨⌊P⌋₊, Set.forall_mem_range.mpr fun α₁ ↦ norm_twoDimWeylSumTorus_le φ P α₁ α₂⟩

/-- Descent of `CircleMethod.linearPolyWeylSum` onto `UnitAddCircle` ($\mathbb{R} / \mathbb{Z}$). -/
noncomputable def linearPolyWeylSumTorus (φ : ℤ[X]) (P : ℝ) (α γ : UnitAddCircle) : ℂ :=
  Function.Periodic.lift
    (f := fun x : ℝ ↦ Function.Periodic.lift (linearPolyWeylSum_periodic_right φ P x) γ)
    (fun x ↦ Quotient.ind (motive := fun q : UnitAddCircle ↦
      Function.Periodic.lift (linearPolyWeylSum_periodic_right φ P (x + 1)) q =
        Function.Periodic.lift (linearPolyWeylSum_periodic_right φ P x) q)
      (fun y ↦ linearPolyWeylSum_periodic_left φ P y x) γ)
    α

/-- Definitional equality for `CircleMethod.linearPolyWeylSumTorus`. -/
theorem linearPolyWeylSumTorus_def (φ : ℤ[X]) (P : ℝ) (α γ : UnitAddCircle) :
    linearPolyWeylSumTorus φ P α γ =
      Function.Periodic.lift
        (f := fun x : ℝ ↦ Function.Periodic.lift (linearPolyWeylSum_periodic_right φ P x) γ)
        (fun x ↦ Quotient.ind (motive := fun q : UnitAddCircle ↦
          Function.Periodic.lift (linearPolyWeylSum_periodic_right φ P (x + 1)) q =
            Function.Periodic.lift (linearPolyWeylSum_periodic_right φ P x) q)
          (fun y ↦ linearPolyWeylSum_periodic_left φ P y x) γ)
        α := by
  rfl

/-- Evaluation of `CircleMethod.linearPolyWeylSumTorus` on real representatives. -/
@[simp, grind =]
theorem linearPolyWeylSumTorus_coe (φ : ℤ[X]) (P α γ : ℝ) :
    linearPolyWeylSumTorus φ P (α : UnitAddCircle) (γ : UnitAddCircle) =
      linearPolyWeylSum φ P α γ := by
  rfl

/-- Torus change of variables $f(\alpha_1, \alpha_2) = g(\alpha_1, \alpha_1 + \alpha_2)$ on
`UnitAddCircle`. -/
theorem twoDimWeylSumTorus_eq_linearPolyWeylSumTorus (φ : ℤ[X]) (P : ℝ)
    (α₁ α₂ : UnitAddCircle) :
    twoDimWeylSumTorus φ P α₁ α₂ = linearPolyWeylSumTorus φ P α₁ (α₁ + α₂) := by
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective α₁
  obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective α₂
  rw [← AddCircle.coe_add, twoDimWeylSumTorus_coe, linearPolyWeylSumTorus_coe,
    twoDimWeylSum_eq_linearPolyWeylSum]

/-! ### Complete rational polynomial sums -/

/-- Complete exponential sum $S(q; a, c) = \sum_{x=1}^q e((a x + c \varphi(x)) / q)$ modulo
$q \in \mathbb{N}$. -/
noncomputable def completeLinearPolySum (φ : ℤ[X]) (q : ℕ) (a c : ℤ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 q, stdExp (((a * (x : ℤ) + c * φ.eval (x : ℤ) : ℤ) : ℝ) / q)

/-- Definitional equality for `CircleMethod.completeLinearPolySum`. -/
theorem completeLinearPolySum_def (φ : ℤ[X]) (q : ℕ) (a c : ℤ) :
    completeLinearPolySum φ q a c =
      ∑ x ∈ Finset.Icc 1 q, stdExp (((a * (x : ℤ) + c * φ.eval (x : ℤ) : ℤ) : ℝ) / q) := by
  rfl

/-- At modulus $q = 0$, `CircleMethod.completeLinearPolySum` vanishes. -/
@[simp, grind =]
theorem completeLinearPolySum_zero_mod (φ : ℤ[X]) (a c : ℤ) :
    completeLinearPolySum φ 0 a c = 0 := by
  simp [completeLinearPolySum_def]

/-- Reindexing `CircleMethod.completeLinearPolySum` from `Finset.Icc 1 q` to `Finset.range q`. -/
theorem completeLinearPolySum_eq_sum_range (φ : ℤ[X]) (q : ℕ) (a c : ℤ) :
    completeLinearPolySum φ q a c =
      ∑ x ∈ Finset.range q, stdExp (((a * (x : ℤ) + c * φ.eval (x : ℤ) : ℤ) : ℝ) / q) := by
  rcases eq_zero_or_neZero q with rfl | _
  · simp
  · have hq : 0 < q := NeZero.pos q
    have hIcc : Finset.Icc 1 q = insert q (Finset.Ico 1 q) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hrange : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [completeLinearPolySum_def, hIcc, hrange, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp)]
    congr 1
    rw [stdExp_div_eq_stdAddChar, stdExp_div_eq_stdAddChar]
    congr 1
    have hqZ : ((q : ℤ) : ZMod q) = 0 := by simp
    have hEval : ((φ.eval (q : ℤ) : ℤ) : ZMod q) = ((φ.eval (0 : ℤ) : ℤ) : ZMod q) := by
      change (Int.castRingHom (ZMod q)) (φ.eval (q : ℤ)) =
        (Int.castRingHom (ZMod q)) (φ.eval (0 : ℤ))
      rw [← Polynomial.eval_map_apply, ← Polynomial.eval_map_apply]
      simp
    simp only [Int.cast_add, Int.cast_mul, Nat.cast_zero, Int.cast_zero, hqZ, hEval]

/-- Character-sum representation of `CircleMethod.completeLinearPolySum` over `ZMod q` via
`ZMod.stdAddChar` for nonzero modulus $q$. -/
theorem completeLinearPolySum_eq_sum_stdAddChar (φ : ℤ[X]) (q : ℕ) [NeZero q] (a c : ℤ) :
    completeLinearPolySum φ q a c =
      ∑ x : ZMod q, (ZMod.stdAddChar
        ((a : ZMod q) * x + (c : ZMod q) * (φ.map (Int.castRingHom (ZMod q))).eval x) : ℂ) := by
  rw [completeLinearPolySum_eq_sum_range, ← ZMod.sum_val_eq_sum_range
    (fun x ↦ stdExp (((a * (x : ℤ) + c * φ.eval (x : ℤ) : ℤ) : ℝ) / q))]
  refine Fintype.sum_congr _ _ fun x ↦ ?_
  rw [stdExp_div_eq_stdAddChar]
  congr 1
  have hx : ((x.val : ℤ) : ZMod q) = x := by simp
  have hEval : ((φ.eval (x.val : ℤ) : ℤ) : ZMod q) =
      (φ.map (Int.castRingHom (ZMod q))).eval x := by
    change (Int.castRingHom (ZMod q)) (φ.eval (x.val : ℤ)) = _
    rw [← Polynomial.eval_map_apply]
    simp
  simp only [Int.cast_add, Int.cast_mul, hx, hEval]

/-- Residue-class congruence in the linear coefficient $a$ of
`CircleMethod.completeLinearPolySum`. -/
theorem completeLinearPolySum_congr_left (φ : ℤ[X]) {q : ℕ} {a₁ a₂ : ℤ}
    (h : a₁ ≡ a₂ [ZMOD q]) (c : ℤ) :
    completeLinearPolySum φ q a₁ c = completeLinearPolySum φ q a₂ c := by
  rcases eq_zero_or_neZero q with rfl | _
  · simp
  · rw [completeLinearPolySum_eq_sum_stdAddChar, completeLinearPolySum_eq_sum_stdAddChar,
      (ZMod.intCast_eq_intCast_iff a₁ a₂ q).mpr h]

/-- Residue-class congruence in the polynomial coefficient $c$ of
`CircleMethod.completeLinearPolySum`. -/
theorem completeLinearPolySum_congr_right (φ : ℤ[X]) {q : ℕ} (a : ℤ) {c₁ c₂ : ℤ}
    (h : c₁ ≡ c₂ [ZMOD q]) :
    completeLinearPolySum φ q a c₁ = completeLinearPolySum φ q a c₂ := by
  rcases eq_zero_or_neZero q with rfl | _
  · simp
  · rw [completeLinearPolySum_eq_sum_stdAddChar, completeLinearPolySum_eq_sum_stdAddChar,
      (ZMod.intCast_eq_intCast_iff c₁ c₂ q).mpr h]

/-- Trivial triangle-inequality bound $\|S(q; a, c)\| \le q$. -/
theorem norm_completeLinearPolySum_le (φ : ℤ[X]) (q : ℕ) (a c : ℤ) :
    ‖completeLinearPolySum φ q a c‖ ≤ q := by
  rw [completeLinearPolySum_def]
  exact (norm_sum_le _ _).trans (by simp)

private lemma polynomial_eval_deg_two {φ : ℤ[X]} (hφ : φ.natDegree = 2) (x : ℤ) :
    φ.eval x = φ.coeff 0 + φ.coeff 1 * x + φ.coeff 2 * x ^ 2 := by
  rw [Polynomial.eval_eq_sum_range, hφ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- When $\deg \varphi = 2$, `CircleMethod.completeLinearPolySum` factors as a unit-modulus phase
times `GaussSum.linQuadGaussSum`. -/
theorem completeLinearPolySum_deg_two_eq {φ : ℤ[X]} (hφ : φ.natDegree = 2) (q : ℕ) (a c : ℤ) :
    completeLinearPolySum φ q a c =
      stdExp (((c * φ.coeff 0 : ℤ) : ℝ) / q) *
        GaussSum.linQuadGaussSum (c * φ.coeff 2) (a + c * φ.coeff 1) q := by
  rw [completeLinearPolySum_def, GaussSum.linQuadGaussSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [stdExp_def, stdExp_def, ← Complex.exp_add]
  congr 1
  have hval : a * (x : ℤ) + c * φ.eval (x : ℤ) =
      c * φ.coeff 0 + ((a + c * φ.coeff 1) * (x : ℤ) + (c * φ.coeff 2) * (x : ℤ) ^ 2) := by
    rw [polynomial_eval_deg_two hφ]
    ring
  rw [hval]
  push_cast
  ring

/-- Norm identification between `CircleMethod.completeLinearPolySum` and
`GaussSum.linQuadGaussSum` when $\deg \varphi = 2$. -/
theorem norm_completeLinearPolySum_deg_two_eq {φ : ℤ[X]} (hφ : φ.natDegree = 2) (q : ℕ)
    (a c : ℤ) :
    ‖completeLinearPolySum φ q a c‖ =
      ‖GaussSum.linQuadGaussSum (c * φ.coeff 2) (a + c * φ.coeff 1) q‖ := by
  rw [completeLinearPolySum_deg_two_eq hφ, norm_mul, norm_stdExp, one_mul]

/-! ### Continuous linear oscillatory integral -/

/-- Continuous linear oscillatory integral $I(\beta) = \int_0^P e(\beta x)\, dx$. -/
noncomputable def linearOscIntegral (P β : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..P, stdExp (β * x)

/-- Definitional equality for `CircleMethod.linearOscIntegral`. -/
theorem linearOscIntegral_def (P β : ℝ) :
    linearOscIntegral P β = ∫ x in (0 : ℝ)..P, stdExp (β * x) := by
  rfl

/-- At integration bound $P = 0$, `CircleMethod.linearOscIntegral` vanishes. -/
@[simp, grind =]
theorem linearOscIntegral_zero_bound (β : ℝ) : linearOscIntegral 0 β = 0 := by
  simp [linearOscIntegral_def]

/-- At frequency $\beta = 0$, `CircleMethod.linearOscIntegral P 0` equals $P$. -/
@[simp, grind =]
theorem linearOscIntegral_zero_freq (P : ℝ) : linearOscIntegral P 0 = P := by
  simp [linearOscIntegral_def]

/-- Trivial upper bound $\|I(\beta)\| \le P$ for $P \ge 0$. -/
theorem norm_linearOscIntegral_le_of_nonneg {P : ℝ} (hP : 0 ≤ P) (β : ℝ) :
    ‖linearOscIntegral P β‖ ≤ P := by
  rw [linearOscIntegral_def]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (a := (0 : ℝ)) (b := P) (f := fun x ↦ stdExp (β * x)) fun x _ ↦ (norm_stdExp _).le
  simpa [abs_of_nonneg hP] using h1

/-- Exact closed-form evaluation $I(\beta) = (e(\beta P) - 1) / (2\pi i \beta)$ for
$\beta \ne 0$. -/
theorem linearOscIntegral_eq_div (P : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    linearOscIntegral P β = (stdExp (β * P) - 1) / (2 * Real.pi * Complex.I * β) := by
  set c : ℂ := 2 * Real.pi * Complex.I * β
  have hc_ne : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hβ)
  set F : ℝ → ℂ := fun x ↦ stdExp (β * x) / c
  have hF_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) P, HasDerivAt F (stdExp (β * x)) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ β * t) β x := by
      simpa using (hasDerivAt_id x).const_mul β
    have hdiv := ((hasDerivAt_stdExp (β * x)).scomp x hlin).div_const c
    have hd_eq : (β • (2 * Real.pi * Complex.I * stdExp (β * x))) / c = stdExp (β * x) := by
      rw [Complex.real_smul]
      dsimp [c]
      field_simp [Complex.ofReal_ne_zero.mpr hβ, Real.pi_ne_zero]
    simpa only [Function.comp_def, hd_eq] using hdiv
  have hint : IntervalIntegrable (fun x : ℝ ↦ stdExp (β * x)) MeasureTheory.volume 0 P :=
    (by fun_prop : Continuous fun x : ℝ ↦ stdExp (β * x)).intervalIntegrable 0 P
  rw [linearOscIntegral_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
  dsimp [F]
  rw [mul_zero, stdExp_zero, sub_div]

/-- Exact modulus formula $\|I(\beta)\| = |\sin(\pi \beta P)| / (\pi |\beta|)$ for $\beta \ne 0$. -/
theorem norm_linearOscIntegral_eq_abs_sin_div (P : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    ‖linearOscIntegral P β‖ = |Real.sin (Real.pi * β * P)| / (Real.pi * |β|) := by
  rw [linearOscIntegral_eq_div P hβ, norm_div]
  have hexp : stdExp (β * P) = Complex.exp (Complex.I * ((2 * Real.pi * β * P : ℝ) : ℂ)) := by
    rw [stdExp_def]
    push_cast
    ring_nf
  rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one,
    show (2 * Real.pi * β * P) / 2 = Real.pi * β * P by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have hden : ‖(2 : ℂ) * Real.pi * Complex.I * β‖ = 2 * Real.pi * |β| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hden]
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  field_simp [h2]

/-- Decay bound $\|I(\beta)\| \le \min(P, |\beta|^{-1})$ for $P \ge 0$ and $\beta \ne 0$. -/
theorem norm_linearOscIntegral_le_min {P : ℝ} (hP : 0 ≤ P) {β : ℝ} (hβ : β ≠ 0) :
    ‖linearOscIntegral P β‖ ≤ min P |β|⁻¹ := by
  refine le_min (norm_linearOscIntegral_le_of_nonneg hP β) ?_
  rw [norm_linearOscIntegral_eq_abs_sin_div P hβ]
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  have hpi_ge : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
  have hnum : |Real.sin (Real.pi * β * P)| ≤ 1 := Real.abs_sin_le_one _
  have hden : |β| ≤ Real.pi * |β| := le_mul_of_one_le_left hβ_pos.le hpi_ge
  calc |Real.sin (Real.pi * β * P)| / (Real.pi * |β|)
      ≤ 1 / (Real.pi * |β|) := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ 1 / |β| := one_div_le_one_div_of_le hβ_pos hden
    _ = |β|⁻¹ := one_div _

/-- Uniform cap bound $\|I(\beta)\| \le \kappa(P, \beta)$ for $P \ge 0$. -/
theorem norm_linearOscIntegral_le_expSumCap {P : ℝ} (hP : 0 ≤ P) (β : ℝ) :
    ‖linearOscIntegral P β‖ ≤ Real.expSumCap P β := by
  by_cases h0 : Real.distInt β = 0
  · rw [Real.expSumCap_of_distInt_eq_zero h0]
    exact norm_linearOscIntegral_le_of_nonneg hP β
  · have hpos : 0 < Real.distInt β := lt_of_le_of_ne (Real.distInt_nonneg β) (Ne.symm h0)
    have hβ : β ≠ 0 := by
      intro rfl
      simp at h0
    have hdist_le : Real.distInt β ≤ |β| := by
      simpa using Real.distInt_le_abs_sub_int β 0
    have hinv_le : |β|⁻¹ ≤ (Real.distInt β)⁻¹ :=
      inv_anti₀ hpos hdist_le
    rw [Real.expSumCap_of_distInt_pos hpos]
    exact (norm_linearOscIntegral_le_min hP hβ).trans (min_le_min_left P hinv_le)

/-- Jordan-inequality lower bound $\|I(\beta)\| \ge (2 / \pi) P$ whenever $P \ge 0$ and
$|\beta P| \le 1 / 2$. -/
theorem le_norm_linearOscIntegral_of_abs_mul_le {P β : ℝ} (hP : 0 ≤ P)
    (h : |β * P| ≤ 1 / 2) :
    (2 / Real.pi) * P ≤ ‖linearOscIntegral P β‖ := by
  by_cases hβ : β = 0
  · subst hβ
    rw [linearOscIntegral_zero_freq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP]
    have hdiv_le : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
    nlinarith
  · rw [norm_linearOscIntegral_eq_abs_sin_div P hβ]
    have hβ_pos : 0 < |β| := abs_pos.mpr hβ
    have hx_le : |Real.pi * β * P| ≤ Real.pi / 2 := by
      rw [mul_assoc, abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    have hjordan := Real.mul_abs_le_abs_sin hx_le
    have hden_pos : 0 < Real.pi * |β| := mul_pos Real.pi_pos hβ_pos
    rw [le_div_iff₀ hden_pos]
    calc (2 / Real.pi) * P * (Real.pi * |β|)
        = 2 / Real.pi * (Real.pi * |β| * P) := by
          field_simp [Real.pi_ne_zero]
      _ = 2 / Real.pi * |Real.pi * β * P| := by
          rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hP]
      _ ≤ |Real.sin (Real.pi * β * P)| := hjordan

/-- Jordan-inequality lower bound $\|I(\beta)\| \ge (2 / \pi) P$ whenever $P \ge 0$ and
$|\pi \beta P| \le 1$. -/
theorem le_norm_linearOscIntegral_of_abs_pi_mul_le {P β : ℝ} (hP : 0 ≤ P)
    (h : |Real.pi * β * P| ≤ 1) :
    (2 / Real.pi) * P ≤ ‖linearOscIntegral P β‖ := by
  refine le_norm_linearOscIntegral_of_abs_mul_le hP ?_
  have hpi : |Real.pi * β * P| = Real.pi * |β * P| := by
    rw [mul_assoc, abs_mul, abs_of_pos Real.pi_pos]
  have hle : Real.pi * |β * P| ≤ 1 := hpi ▸ h
  nlinarith [Real.two_le_pi]

end Papers.«arxiv_2012_08877»
