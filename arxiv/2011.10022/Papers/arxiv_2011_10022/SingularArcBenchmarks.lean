module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahya Aghaee, William W. Hager, "The Switch
   Point Algorithm", arXiv:2011.10022 (2021 revision), https://arxiv.org/abs/2011.10022, DOI:
   https://doi.org/10.1137/21M1393315. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2011_10022.FreeTerminalTime

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Singular-Arc Benchmark Problems: Jacobson, Bressan, and Goddard's Rocket Problem

Analytical formalization of the singular-arc benchmark problems in `arXiv:2011.10022` (Sections
6.2–6.4) on `EuclideanSpace ℝ (Fin 3)` under standard Lean axioms, together with genuine 3D
instantiations of Theorem 2.4 (`hasDerivAt_cost_perturbSwitch`) and Theorem 4.1
(`hasDerivAt_cost_terminalTime`) and counterexamples to two Section 6.4 formula discrepancies.

## Main declarations

* **Jacobson's Problem (Section 6.2):** `jacobsonCost`, `jacobsonInit`, `jacobsonDynamics`,
  `isMayerCostateSol_jacobson_coords`, `hasDerivAt_jacobsonSwitchingFn`,
  `jacobson_switch_eq_iff`, `exists_jacobson_switch_root`.
* **Bressan's Problem (Section 6.3):** `bressanCost`, `bressanInit`, `bressanDynamics`,
  `isMayerCostateSol_bressan_coords`, `bressanSwitchedField`,
  `hasDerivAt_cost_bressan_perturbSwitch`, `bressan_isPontryaginMinimum_optimal`.
* **Goddard's Rocket Problem (Section 6.4):** `goddardMass_antitone`, `goddardPenaltyCost`,
  `fderiv_goddardPenaltyCost_at_empty`, `goddardDrag`, `goddardSingularThrust`,
  `goddard_secondDeriv_eq_zero_iff`, `erratum_goddard_singular_thrust_pos_exp`,
  `erratum_goddard_literal_bracketed_gravity`, `hasDerivAt_cost_goddard_terminalTime`.

## Source correspondence

* `paper.tex` (`arXiv:2011.10022`), Sections 6.2–6.4
  (lines 1728–1976).

## Formalization notes

* `paper.tex` (`arXiv:2011.10022`), Sec. 6.4, line 1900 prints
  `\frac{1}{m}[u(t) - \sigma v^2 e^{-h(t)/h_0} - g]` (`-g/m` instead of `-g`) and line 1959
  prints `e^{h(t)/h_0}` (`+h/h_0` instead of `-h/h_0`) in `u_{sing}`; both fail `S'' = 0`
  (`erratum_goddard_singular_thrust_pos_exp`, `erratum_goddard_literal_bracketed_gravity`).
-/

public section

namespace Papers.arxiv_2011_10022

open Filter Function MeasureTheory Set
open scoped NNReal Topology

private lemma euclidean3_decomp (v : EuclideanSpace ℝ (Fin 3)) :
    v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) +
      v 2 • EuclideanSpace.single 2 (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.single]

private lemma clm_apply_euclidean3 (p : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    p v = v 0 * p (EuclideanSpace.single 0 1) + v 1 * p (EuclideanSpace.single 1 1) +
      v 2 * p (EuclideanSpace.single 2 1) := by
  conv_lhs => rw [euclidean3_decomp v]; simp only [map_add, map_smul, smul_eq_mul]

private lemma single3_apply (i j : Fin 3) :
    EuclideanSpace.single i (1 : ℝ) j = if j = i then 1 else 0 := by
  simp [EuclideanSpace.single, PiLp.single_apply]

private lemma proj_single3 (i j : Fin 3) :
    EuclideanSpace.proj (𝕜 := ℝ) i (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then 1 else 0 := by
  change EuclideanSpace.single j (1 : ℝ) i = if i = j then 1 else 0
  rw [single3_apply, eq_comm]

/-! ### Section 6.2: Jacobson's Problem -/

section JacobsonProblem

/-- Mayer terminal cost `C(x) = x₀` for Jacobson's problem (`EuclideanSpace ℝ (Fin 3)`). -/
def jacobsonCost (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 0
theorem jacobsonCost_def : jacobsonCost = fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 := by rfl
@[simp, grind =] theorem jacobsonCost_apply (x : EuclideanSpace ℝ (Fin 3)) :
    jacobsonCost x = x 0 := by rfl

theorem hasFDerivAt_jacobsonCost (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt jacobsonCost (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt

theorem fderiv_jacobsonCost (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ jacobsonCost x = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) :=
  (hasFDerivAt_jacobsonCost x).fderiv

/-- Initial Mayer state `(0, 0, 1)` for Jacobson's problem. -/
noncomputable def jacobsonInit : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
theorem jacobsonInit_def : jacobsonInit = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by rfl
@[simp, grind =] theorem jacobsonInit_apply (i : Fin 3) :
    jacobsonInit i = if i = 2 then 1 else 0 := by
  rw [jacobsonInit_def, single3_apply]

/-- Mayer dynamics `((x₁² + x₂²)/2, x₂, u)` for Jacobson's problem (`paper.tex` lines
1732–1740). -/
noncomputable def jacobsonDynamics (x : EuclideanSpace ℝ (Fin 3)) (u : Fin 1 → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(x 1 ^ 2 + x 2 ^ 2) / 2, x 2, u 0]

theorem jacobsonDynamics_def : jacobsonDynamics = fun (x : EuclideanSpace ℝ (Fin 3))
    (u : Fin 1 → ℝ) ↦ !₂[(x 1 ^ 2 + x 2 ^ 2) / 2, x 2, u 0] := by rfl

@[simp, grind =] theorem jacobsonDynamics_zero (x : EuclideanSpace ℝ (Fin 3)) (u : Fin 1 → ℝ) :
    jacobsonDynamics x u 0 = (x 1 ^ 2 + x 2 ^ 2) / 2 := by simp [jacobsonDynamics_def]

@[simp, grind =] theorem jacobsonDynamics_one (x : EuclideanSpace ℝ (Fin 3)) (u : Fin 1 → ℝ) :
    jacobsonDynamics x u 1 = x 2 := by simp [jacobsonDynamics_def]

@[simp, grind =] theorem jacobsonDynamics_two (x : EuclideanSpace ℝ (Fin 3)) (u : Fin 1 → ℝ) :
    jacobsonDynamics x u 2 = u 0 := by simp [jacobsonDynamics_def]

private noncomputable def jacobsonStateLin (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (x 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
    x 2 • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (EuclideanSpace.single 0 1) +
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (EuclideanSpace.single 1 1)

private lemma hasFDerivAt_jacobsonDynamics (x : EuclideanSpace ℝ (Fin 3)) (u : Fin 1 → ℝ) :
    HasFDerivAt (fun z ↦ jacobsonDynamics z u) (jacobsonStateLin x) x := by
  have heq : (fun z ↦ jacobsonDynamics z u) = fun z ↦
      (((z 1 ^ 2 + z 2 ^ 2) / 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
       (z 2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
      (u 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext z i; fin_cases i <;> simp [jacobsonDynamics_def]
  rw [heq]
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := x)
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x)
  have hsq1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1 ^ 2)
      ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x :=
    ((h1.mul h1).congr_fderiv (by ext v; simp; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [pow_two])
  have hsq2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2 ^ 2)
      ((2 * x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
    ((h2.mul h2).congr_fderiv (by ext v; simp; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [pow_two])
  have hcoord0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 1 ^ 2 + z 2 ^ 2) / 2)
      (x 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
       x 2 • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
    (((hsq1.add hsq2).const_mul (1 / 2 : ℝ)).congr_fderiv
      (by ext v; simp; ring)).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by dsimp; ring)
  exact ((hcoord0.smul_const _).add (h2.smul_const _)).add_const _

/-- Mayer reduction (`p₀(t) = 1`) and costate ODEs for Jacobson's problem (`paper.tex`
lines 1740–1754). -/
theorem isMayerCostateSol_jacobson_coords {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → Fin 1 → ℝ} {p : ℝ → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)}
    (hp : IsMayerCostateSol 5 jacobsonCost jacobsonDynamics x u p) :
    (∀ t ∈ Icc (0 : ℝ) 5, p t (EuclideanSpace.single 0 1) = 1) ∧
      p 5 (EuclideanSpace.single 1 1) = 0 ∧ p 5 (EuclideanSpace.single 2 1) = 0 ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 5),
        HasDerivAt (fun τ ↦ p τ (EuclideanSpace.single 1 1)) (-(x t 1)) t ∧
        HasDerivAt (fun τ ↦ p τ (EuclideanSpace.single 2 1))
          (-p t (EuclideanSpace.single 1 1) - x t 2) t := by
  have hT := hp.terminal_eq.trans (fderiv_jacobsonCost (x 5))
  have hp0_5 : p 5 (EuclideanSpace.single 0 1) = 1 := by
    simpa [single3_apply] using DFunLike.congr_fun hT (EuclideanSpace.single 0 1)
  have hp1_5 : p 5 (EuclideanSpace.single 1 1) = 0 := by
    simpa [single3_apply] using DFunLike.congr_fun hT (EuclideanSpace.single 1 1)
  have hp2_5 : p 5 (EuclideanSpace.single 2 1) = 0 := by
    simpa [single3_apply] using DFunLike.congr_fun hT (EuclideanSpace.single 2 1)
  have hp0_ac : AbsolutelyContinuousOnInterval
      (fun τ ↦ p τ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 5 :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      ).lipschitzWith.comp_absolutelyContinuousOnInterval hp.absolutelyContinuousOnInterval
  have hp0_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 5),
      HasDerivAt (fun τ ↦ p τ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 t := by
    filter_upwards [hp.ae_hasDerivAt] with t hpt
    rw [(hasFDerivAt_jacobsonDynamics (x t) (u t)).fderiv] at hpt
    have h0 := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 3) 1)).hasFDerivAt
      |>.comp_hasDerivAt t hpt
    refine h0.congr_deriv ?_
    simp [jacobsonStateLin]
  have hp0_const : ∀ t ∈ Icc (0 : ℝ) 5, p t (EuclideanSpace.single 0 1) = 1 := by
    intro t ht
    have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (by norm_num : (0 : ℝ) ≤ 5)
      (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 5))).mp
      ⟨hp0_ac, hp0_ae⟩
    have ht_eq := heq t ht
    have h5_eq := heq 5 ⟨by norm_num, le_rfl⟩
    simp only [intervalIntegral.integral_zero, add_zero] at ht_eq h5_eq
    linarith [ht_eq, h5_eq, hp0_5]
  refine ⟨hp0_const, hp1_5, hp2_5, ?_⟩
  filter_upwards [hp.ae_hasDerivAt, ae_restrict_mem measurableSet_Icc] with t hpt ht
  rw [(hasFDerivAt_jacobsonDynamics (x t) (u t)).fderiv] at hpt
  have h1 : HasDerivAt (fun τ ↦ p τ (EuclideanSpace.single 1 1)) (-(x t 1)) t := by
    refine ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (1 : Fin 3) 1)).hasFDerivAt
      |>.comp_hasDerivAt t hpt).congr_deriv ?_
    simp [jacobsonStateLin, hp0_const t ht]
  have h2 : HasDerivAt (fun τ ↦ p τ (EuclideanSpace.single 2 1))
      (-p t (EuclideanSpace.single 1 1) - x t 2) t := by
    refine ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (2 : Fin 3) 1)).hasFDerivAt
      |>.comp_hasDerivAt t hpt).congr_deriv ?_
    simp [jacobsonStateLin, hp0_const t ht]; ring
  exact ⟨h1, h2⟩

/-- Reduced Hamiltonian on `p₀ = 1` matches `(x₁² + x₂²)/2 + p₁ x₂ + p₂ u` (line 1745). -/
theorem mayerHamiltonian_jacobsonDynamics {x : EuclideanSpace ℝ (Fin 3)} {u : Fin 1 → ℝ}
    {p : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} (hp0 : p (EuclideanSpace.single 0 1) = 1) :
    mayerHamiltonian jacobsonDynamics x u p =
      (x 1 ^ 2 + x 2 ^ 2) / 2 + p (EuclideanSpace.single 1 1) * x 2 +
        p (EuclideanSpace.single 2 1) * u 0 := by
  rw [mayerHamiltonian_apply, clm_apply_euclidean3]
  simp only [jacobsonDynamics_zero, jacobsonDynamics_one, jacobsonDynamics_two, hp0, mul_one]
  ring

/-- First and second time derivatives of Jacobson's switching function `S = p₂`, giving
`S'(t) = -p₁(t) - x₂(t)` and `S''(t) = x₁(t) - u(t)` (lines 1755–1758). -/
theorem hasDerivAt_jacobsonSwitchingFn {x₁ x₂ p₁ p₂ : ℝ → ℝ} {t u : ℝ}
    (_hx₁ : HasDerivAt x₁ (x₂ t) t) (hx₂ : HasDerivAt x₂ u t)
    (hp₁ : HasDerivAt p₁ (-(x₁ t)) t) (hp₂ : HasDerivAt p₂ (-p₁ t - x₂ t) t) :
    HasDerivAt p₂ (-p₁ t - x₂ t) t ∧
      HasDerivAt (fun τ ↦ -p₁ τ - x₂ τ) (x₁ t - u) t :=
  ⟨hp₂, (hp₁.neg.sub hx₂).congr_deriv (by ring)⟩

/-- Bang arc trajectory on `[0, s₁]` with `u = -1` from `(x₁(0), x₂(0)) = (0, 1)`. -/
noncomputable def jacobsonBangState (t : ℝ) : ℝ × ℝ := (t - t ^ 2 / 2, 1 - t)

theorem jacobsonBangState_solves (t : ℝ) :
    jacobsonBangState 0 = (0, 1) ∧
      HasDerivAt (fun τ ↦ (jacobsonBangState τ).1) (jacobsonBangState t).2 t ∧
      HasDerivAt (fun τ ↦ (jacobsonBangState τ).2) (-1) t := by
  refine ⟨by simp [jacobsonBangState], ?_, ?_⟩
  · refine ((hasDerivAt_id' t).sub (((hasDerivAt_pow 2 t).div_const 2))).congr_deriv ?_
    simp [jacobsonBangState]
  · refine ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv ?_; ring

/-- Singular arc trajectory (`u = x₁`, i.e., `x₁' = x₂, x₂' = x₁`) launched from `jacobsonBangState`
at `s₁`. -/
noncomputable def jacobsonSingularState (s₁ t : ℝ) : ℝ × ℝ :=
  let c₁ := (1 - s₁ ^ 2 / 2) / 2
  let c₂ := (-1 + 2 * s₁ - s₁ ^ 2 / 2) / 2
  (c₁ * Real.exp (t - s₁) + c₂ * Real.exp (s₁ - t),
   c₁ * Real.exp (t - s₁) - c₂ * Real.exp (s₁ - t))

theorem jacobsonSingularState_solves (s₁ t : ℝ) :
    jacobsonSingularState s₁ s₁ = jacobsonBangState s₁ ∧
      HasDerivAt (fun τ ↦ (jacobsonSingularState s₁ τ).1) (jacobsonSingularState s₁ t).2 t ∧
      HasDerivAt (fun τ ↦ (jacobsonSingularState s₁ τ).2) (jacobsonSingularState s₁ t).1 t := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [jacobsonSingularState, jacobsonBangState] <;> ring
  · have he₁ : HasDerivAt (fun τ ↦ Real.exp (τ - s₁)) (Real.exp (t - s₁)) t := by
      simpa using ((hasDerivAt_id' t).sub_const s₁).exp
    have he₂ : HasDerivAt (fun τ ↦ Real.exp (s₁ - τ)) (-Real.exp (s₁ - t)) t := by
      simpa using ((hasDerivAt_const t s₁).sub (hasDerivAt_id' t)).exp
    exact ((he₁.const_mul _).add (he₂.const_mul _)).congr_deriv (by
      simp [jacobsonSingularState]; ring)
  · have he₁ : HasDerivAt (fun τ ↦ Real.exp (τ - s₁)) (Real.exp (t - s₁)) t := by
      simpa using ((hasDerivAt_id' t).sub_const s₁).exp
    have he₂ : HasDerivAt (fun τ ↦ Real.exp (s₁ - τ)) (-Real.exp (s₁ - t)) t := by
      simpa using ((hasDerivAt_const t s₁).sub (hasDerivAt_id' t)).exp
    exact ((he₁.const_mul _).sub (he₂.const_mul _)).congr_deriv (by
      simp [jacobsonSingularState])

/-- Exact characterization of the Jacobson transcendental switch equation (`paper.tex` line 1768):
`(jacobsonSingularState s₁ 5).2 = 0` iff `1 - s₁^2 / 2 = exp(2 s₁ - 10)(-1 + 2 s₁ - s₁^2 / 2)`. -/
theorem jacobson_switch_eq_iff (s₁ : ℝ) :
    (jacobsonSingularState s₁ 5).2 = 0 ↔
      1 - s₁ ^ 2 / 2 = Real.exp (2 * s₁ - 10) * (-1 + 2 * s₁ - s₁ ^ 2 / 2) := by
  dsimp only [jacobsonSingularState]
  have hexp_pos : 0 < Real.exp (5 - s₁) := Real.exp_pos _
  have hmul : Real.exp (s₁ - 5) * (Real.exp (5 - s₁))⁻¹ = Real.exp (2 * s₁ - 10) := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  constructor
  · intro h
    have h1 : (1 - s₁ ^ 2 / 2) * Real.exp (5 - s₁) =
        (-1 + 2 * s₁ - s₁ ^ 2 / 2) * Real.exp (s₁ - 5) := by linarith
    have h2 := congrArg (· * (Real.exp (5 - s₁))⁻¹) h1
    rw [mul_assoc, mul_inv_cancel₀ hexp_pos.ne', mul_one, mul_assoc, hmul, mul_comm] at h2
    exact h2
  · intro h
    have h1 := congrArg (· * Real.exp (5 - s₁)) h
    have hmul2 : Real.exp (2 * s₁ - 10) * Real.exp (5 - s₁) = Real.exp (s₁ - 5) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_comm (Real.exp (2 * s₁ - 10)), mul_assoc, mul_comm _ (Real.exp (5 - s₁)),
      hmul2, mul_comm] at h1
    linarith

/-- Existence of the optimal Jacobson switch point `s₁ ∈ (1.41, 1.42)` via IVT
(`paper.tex` lines 1762, 1788). -/
theorem exists_jacobson_switch_root :
    ∃ s₁ ∈ Ioo (141 / 100 : ℝ) (142 / 100),
      1 - s₁ ^ 2 / 2 = Real.exp (2 * s₁ - 10) * (-1 + 2 * s₁ - s₁ ^ 2 / 2) := by
  let g : ℝ → ℝ := fun s ↦ (1 - s ^ 2 / 2) - Real.exp (2 * s - 10) * (-1 + 2 * s - s ^ 2 / 2)
  have hg_cont : ContinuousOn g (Icc (141 / 100 : ℝ) (142 / 100)) := by
    dsimp only [g]; fun_prop
  have hexp7 : (4553 : ℝ) / 24 ≤ Real.exp 7 := by
    have hs := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 by norm_num) 5
    have hval : (∑ i ∈ Finset.range 5, (7 : ℝ) ^ i / (i.factorial : ℝ)) = 4553 / 24 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith
  have hlo : 0 < g (141 / 100) := by
    dsimp only [g]
    have hexp_lt : Real.exp (2 * (141 / 100 : ℝ) - 10) < (24 : ℝ) / 4553 := by
      have hm : Real.exp (2 * (141 / 100 : ℝ) - 10) < Real.exp (-7) :=
        Real.exp_lt_exp.mpr (by norm_num)
      rw [Real.exp_neg] at hm
      exact hm.trans_le (inv_le_of_inv_le₀ (by norm_num) (by linarith))
    have hprod : Real.exp (2 * (141 / 100 : ℝ) - 10) *
        (-1 + 2 * (141 / 100 : ℝ) - (141 / 100 : ℝ) ^ 2 / 2) < 24 / 4553 * 1 := by
      have hpos : 0 < (-1 + 2 * (141 / 100 : ℝ) - (141 / 100 : ℝ) ^ 2 / 2) := by norm_num
      have hlt1 : (-1 + 2 * (141 / 100 : ℝ) - (141 / 100 : ℝ) ^ 2 / 2) < 1 := by norm_num
      nlinarith [Real.exp_pos (2 * (141 / 100 : ℝ) - 10)]
    linarith [show (1 - (141 / 100 : ℝ) ^ 2 / 2) = 119 / 20000 by norm_num]
  have hhi : g (142 / 100) < 0 := by
    dsimp only [g]
    have hexp_p : 0 < Real.exp (2 * (142 / 100 : ℝ) - 10) := Real.exp_pos _
    nlinarith
  have h0 : (0 : ℝ) ∈ Ioo (g (142 / 100)) (g (141 / 100)) := ⟨hhi, hlo⟩
  obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (141 / 100 : ℝ) ≤ 142 / 100) hg_cont ⟨h0.1.le, h0.2.le⟩
  refine ⟨s₁, ⟨lt_of_le_of_ne hs₁_mem.1 ?_, lt_of_le_of_ne hs₁_mem.2 ?_⟩, sub_eq_zero.mp hs₁_eq⟩
  · intro heq; rw [← heq] at hs₁_eq; linarith
  · intro heq; rw [heq] at hs₁_eq; linarith

end JacobsonProblem

/-! ### Section 6.3: Bressan's Problem & Full 3D Theorem 2.4 Instantiation -/

section BressanProblem

/-- Mayer terminal cost `C(x) = x₀` for Bressan's problem (`EuclideanSpace ℝ (Fin 3)`). -/
def bressanCost (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 0
theorem bressanCost_def : bressanCost = fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 := by rfl
@[simp, grind =] theorem bressanCost_apply (x : EuclideanSpace ℝ (Fin 3)) :
    bressanCost x = x 0 := by rfl

theorem hasFDerivAt_bressanCost (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt bressanCost (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt

theorem fderiv_bressanCost (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ bressanCost x = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) :=
  (hasFDerivAt_bressanCost x).fderiv

/-- Mayer dynamics `(x₁² - x₂, u, -x₁)` for Bressan's problem (`paper.tex` lines 1831–1842). -/
noncomputable def bressanDynamics (x : EuclideanSpace ℝ (Fin 3)) (u : Fin 1 → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[x 1 ^ 2 - x 2, u 0, -(x 1)]

theorem bressanDynamics_def : bressanDynamics = fun (x : EuclideanSpace ℝ (Fin 3))
    (u : Fin 1 → ℝ) ↦ !₂[x 1 ^ 2 - x 2, u 0, -(x 1)] := by rfl

@[simp, grind =] theorem bressanDynamics_zero (x : EuclideanSpace ℝ (Fin 3)) (u : Fin 1 → ℝ) :
    bressanDynamics x u 0 = x 1 ^ 2 - x 2 := by simp [bressanDynamics_def]

@[simp, grind =] theorem bressanDynamics_one (x : EuclideanSpace ℝ (Fin 3)) (u : Fin 1 → ℝ) :
    bressanDynamics x u 1 = u 0 := by simp [bressanDynamics_def]

@[simp, grind =] theorem bressanDynamics_two (x : EuclideanSpace ℝ (Fin 3)) (u : Fin 1 → ℝ) :
    bressanDynamics x u 2 = -(x 1) := by simp [bressanDynamics_def]

private noncomputable def bressanStateLin (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) -
    EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (EuclideanSpace.single 0 1) +
  (-(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))).smulRight (EuclideanSpace.single 2 1)

private lemma hasFDerivAt_bressanDynamics (x : EuclideanSpace ℝ (Fin 3)) (u : Fin 1 → ℝ) :
    HasFDerivAt (fun z ↦ bressanDynamics z u) (bressanStateLin x) x := by
  have heq : (fun z ↦ bressanDynamics z u) = fun z ↦
      (z 1 ^ 2 - z 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (u 0) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (-(z 1)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext z i; fin_cases i <;> simp [bressanDynamics_def]
  rw [heq]
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := x)
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x)
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1 ^ 2 - z 2)
      ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) -
       EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x := by
    refine (((h1.mul h1).sub h2).congr_fderiv (by ext v; simp; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [pow_two])
  exact ((h0.smul_const _).add_const _).add (h1.neg.smul_const _)

/-- Mayer costate reduction (`p₀ = 1`) and costate ODEs for Bressan's problem (lines 1843–1850). -/
theorem isMayerCostateSol_bressan_coords {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → Fin 1 → ℝ}
    {p : ℝ → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)}
    (hp : IsMayerCostateSol T bressanCost bressanDynamics x u p) :
    (∀ t ∈ Icc (0 : ℝ) T, p t (EuclideanSpace.single 0 1) = 1) ∧
      p T (EuclideanSpace.single 1 1) = 0 ∧ p T (EuclideanSpace.single 2 1) = 0 ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
        HasDerivAt (fun τ ↦ p τ (EuclideanSpace.single 1 1))
          (p t (EuclideanSpace.single 2 1) - 2 * x t 1) t ∧
        HasDerivAt (fun τ ↦ p τ (EuclideanSpace.single 2 1)) 1 t := by
  have hT_eq := hp.terminal_eq.trans (fderiv_bressanCost (x T))
  have hp0_T : p T (EuclideanSpace.single 0 1) = 1 := by
    simpa [single3_apply] using DFunLike.congr_fun hT_eq (EuclideanSpace.single 0 1)
  have hp1_T : p T (EuclideanSpace.single 1 1) = 0 := by
    simpa [single3_apply] using DFunLike.congr_fun hT_eq (EuclideanSpace.single 1 1)
  have hp2_T : p T (EuclideanSpace.single 2 1) = 0 := by
    simpa [single3_apply] using DFunLike.congr_fun hT_eq (EuclideanSpace.single 2 1)
  have hp0_ac : AbsolutelyContinuousOnInterval
      (fun τ ↦ p τ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 T :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      ).lipschitzWith.comp_absolutelyContinuousOnInterval hp.absolutelyContinuousOnInterval
  have hp0_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt (fun τ ↦ p τ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 t := by
    filter_upwards [hp.ae_hasDerivAt] with t hpt
    rw [(hasFDerivAt_bressanDynamics (x t) (u t)).fderiv] at hpt
    refine ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 3) 1)).hasFDerivAt
      |>.comp_hasDerivAt t hpt).congr_deriv ?_
    simp [bressanStateLin]
  have hp0_const : ∀ t ∈ Icc (0 : ℝ) T, p t (EuclideanSpace.single 0 1) = 1 := by
    intro t ht
    have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 T))).mp
      ⟨hp0_ac, hp0_ae⟩
    have ht_eq := heq t ht; have hT_val := heq T ⟨hT, le_rfl⟩
    simp only [intervalIntegral.integral_zero, add_zero] at ht_eq hT_val
    linarith [ht_eq, hT_val, hp0_T]
  refine ⟨hp0_const, hp1_T, hp2_T, ?_⟩
  filter_upwards [hp.ae_hasDerivAt, ae_restrict_mem measurableSet_Icc] with t hpt ht
  rw [(hasFDerivAt_bressanDynamics (x t) (u t)).fderiv] at hpt
  have h1 : HasDerivAt (fun τ ↦ p τ (EuclideanSpace.single 1 1))
      (p t (EuclideanSpace.single 2 1) - 2 * x t 1) t := by
    refine ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (1 : Fin 3) 1)).hasFDerivAt
      |>.comp_hasDerivAt t hpt).congr_deriv ?_
    simp [bressanStateLin, hp0_const t ht]; ring
  have h2 : HasDerivAt (fun τ ↦ p τ (EuclideanSpace.single 2 1)) 1 t := by
    refine ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (2 : Fin 3) 1)).hasFDerivAt
      |>.comp_hasDerivAt t hpt).congr_deriv ?_
    simp [bressanStateLin, hp0_const t ht]
  exact ⟨h1, h2⟩

/-- Bressan switching function derivatives `S'(t) = p₂(t) - 2 x₁(t)` and `S''(t) = 1 - 2 u`,
giving the singular control `u = 1/2` (lines 1851–1854). -/
theorem hasDerivAt_bressanSwitchingFn {x₁ p₁ p₂ : ℝ → ℝ} {t u : ℝ}
    (hx₁ : HasDerivAt x₁ u t) (hp₁ : HasDerivAt p₁ (p₂ t - 2 * x₁ t) t)
    (hp₂ : HasDerivAt p₂ 1 t) :
    HasDerivAt p₁ (p₂ t - 2 * x₁ t) t ∧
      HasDerivAt (fun τ ↦ p₂ τ - 2 * x₁ τ) (1 - 2 * u) t :=
  ⟨hp₁, (hp₂.sub (hx₁.const_mul 2)).congr_deriv (by ring)⟩

/-- Two-mode switched vector field for Bressan's problem (`u = -1` on `[0, s₁]`, `u = 1/2` on
`[s₁, T]`). -/
noncomputable def bressanSwitchedField :
    Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun j x _ ↦ bressanDynamics x (if j = 0 then fun _ ↦ -1 else fun _ ↦ 1 / 2)

theorem bressanSwitchedField_def : bressanSwitchedField = fun j x _ ↦
    bressanDynamics x (if j = 0 then fun _ ↦ -1 else fun _ ↦ 1 / 2) := by rfl

@[simp, grind =] theorem bressanSwitchedField_zero (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    bressanSwitchedField 0 x t = !₂[x 1 ^ 2 - x 2, -1, -(x 1)] := by
  simp [bressanSwitchedField_def, bressanDynamics_def]

@[simp, grind =] theorem bressanSwitchedField_one (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    bressanSwitchedField 1 x t = !₂[x 1 ^ 2 - x 2, 1 / 2, -(x 1)] := by
  simp [bressanSwitchedField_def, bressanDynamics_def]

/-- Closed-form bang-singular trajectory for Bressan's problem with switch `s₁`. -/
noncomputable def bressanStateCurve (s₁ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if t ≤ s₁ then !₂[t ^ 3 / 6, -t, t ^ 2 / 2]
  else !₂[(t ^ 3 - 9 * s₁ * t ^ 2 + 18 * s₁ ^ 2 * t - 9 * s₁ ^ 3) / 6,
    (t - 3 * s₁) / 2, s₁ ^ 2 / 2 - (t - s₁) ^ 2 / 4 + s₁ * (t - s₁)]

/-- Closed-form dual costate curve `(1, p₁(t), t - T)` for Bressan's problem. -/
noncomputable def bressanCostateCurve (T s₁ t : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  let p₁ := if t ≤ s₁ then (3 / 2 : ℝ) * (t ^ 2 - s₁ ^ 2) - T * (t - s₁) +
      (3 * s₁ - T) * (s₁ - T) else (3 * s₁ - T) * (t - T)
  EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
    p₁ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
    (t - T) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)

private lemma bressanCostateCurve_single0 (T s₁ t : ℝ) :
    bressanCostateCurve T s₁ t (EuclideanSpace.single 0 1) = 1 := by
  dsimp only [bressanCostateCurve]
  simp only [add_apply, smul_apply, smul_eq_mul, proj_single3, ite_true, ite_false,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
  ring

private lemma bressanCostateCurve_single1 (T s₁ t : ℝ) :
    bressanCostateCurve T s₁ t (EuclideanSpace.single 1 1) =
      if t ≤ s₁ then (3 / 2 : ℝ) * (t ^ 2 - s₁ ^ 2) - T * (t - s₁) +
        (3 * s₁ - T) * (s₁ - T) else (3 * s₁ - T) * (t - T) := by
  dsimp only [bressanCostateCurve]
  simp only [add_apply, smul_apply, smul_eq_mul, proj_single3, ite_true, ite_false,
    show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
    mul_zero, mul_one, zero_add, add_zero]

private lemma bressanCostateCurve_single2 (T s₁ t : ℝ) :
    bressanCostateCurve T s₁ t (EuclideanSpace.single 2 1) = t - T := by
  dsimp only [bressanCostateCurve]
  simp only [add_apply, smul_apply, smul_eq_mul, proj_single3, ite_true, ite_false,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
  ring

private lemma bressanStateLin_apply (x v : EuclideanSpace ℝ (Fin 3)) :
    bressanStateLin x v 0 = 2 * x 1 * v 1 - v 2 ∧
      bressanStateLin x v 1 = 0 ∧ bressanStateLin x v 2 = -v 1 := by
  dsimp only [bressanStateLin]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, sub_apply, smul_apply, neg_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, single3_apply]
  refine ⟨?_, ?_, ?_⟩
  · simp only [ite_true, ite_false, show (0 : Fin 3) ≠ 2 by decide]; ring
  · simp only [ite_false, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide]; ring
  · simp only [ite_true, ite_false, show (2 : Fin 3) ≠ 0 by decide]; ring

private lemma hasStateRegularity_bressan {T s₁ : ℝ} (hs : IsSwitchSchedule T ![0, s₁, T])
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) : HasStateRegularity ![0, s₁, T] bressanSwitchedField x := by
  refine hasStateRegularity_of_contDiff hs one_pos (by norm_num : (0 : ℝ) ≤ 2)
    (fun j q _ ↦ ?_) (fun j t _ ↦ ?_)
  · have heq : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ bressanSwitchedField j p.1 p.2) = fun p ↦
        (p.1 1 ^ 2 - p.1 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (if j = 0 then (-1 : ℝ) else 1 / 2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (-(p.1 1)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      ext p i; fin_cases j <;> fin_cases i <;> simp [bressanSwitchedField_def, bressanDynamics_def]
    rw [heq]
    have h1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ p.1 1) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).contDiff
    have h2 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ p.1 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).contDiff
    exact ((((h1.pow 2).sub h2).smul contDiff_const).add contDiff_const).add
      (h1.neg.smul contDiff_const) |>.contDiffAt
  · refine LipschitzOnWith.of_dist_le_mul fun χ₁ _ χ₂ _ ↦ ?_
    rw [Real.coe_toNNReal (2 : ℝ) (by norm_num), dist_eq_norm, dist_eq_norm]
    have hfd (χ : EuclideanSpace ℝ (Fin 3)) :
        fderiv ℝ (fun z ↦ bressanSwitchedField j z t) χ = bressanStateLin χ :=
      (hasFDerivAt_bressanDynamics χ (if j = 0 then fun _ ↦ -1 else fun _ ↦ 1 / 2)).fderiv
    rw [hfd χ₁, hfd χ₂]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hdiff : (bressanStateLin χ₁ - bressanStateLin χ₂) v =
        (2 * (χ₁ 1 - χ₂ 1) * v 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [bressanStateLin]; ring
    rw [hdiff, norm_smul, Real.norm_eq_abs,
      show ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 by simp [PiLp.norm_single],
      mul_one, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have h1 : |χ₁ 1 - χ₂ 1| ≤ ‖χ₁ - χ₂‖ := by
      simpa [EuclideanSpace.norm_eq] using PiLp.norm_apply_le (χ₁ - χ₂) 1
    have hv1 : |v 1| ≤ ‖v‖ := by
      simpa [EuclideanSpace.norm_eq] using PiLp.norm_apply_le v 1
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) hv1 (abs_nonneg _) (by positivity)

private lemma isSwitchedIVPSol_bressan {T s₁ : ℝ} (hs : IsSwitchSchedule T ![0, s₁, T]) :
    IsSwitchedIVPSol ![0, s₁, T] bressanSwitchedField 0 (bressanStateCurve s₁) := by
  have hs0 : (![0, s₁, T] : Fin 3 → ℝ) 0 = 0 := rfl
  have hs1 : (![0, s₁, T] : Fin 3 → ℝ) 1 = s₁ := rfl
  have hs2 : (![0, s₁, T] : Fin 3 → ℝ) (Fin.last 2) = T := rfl
  have hs01 : 0 ≤ s₁ := hs.castSucc_le_succ 0
  have hs1T : s₁ ≤ T := hs.castSucc_le_succ 1
  let f₀ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ !₂[t ^ 3 / 6, -t, t ^ 2 / 2]
  let f₁ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    !₂[(t ^ 3 - 9 * s₁ * t ^ 2 + 18 * s₁ ^ 2 * t - 9 * s₁ ^ 3) / 6,
      (t - 3 * s₁) / 2, s₁ ^ 2 / 2 - (t - s₁) ^ 2 / 4 + s₁ * (t - s₁)]
  have hf₀_match : f₀ s₁ = f₁ s₁ := by
    ext i; fin_cases i <;> simp [f₀, f₁] <;> ring
  have hcd₀ : ContDiff ℝ 1 f₀ := by
    rw [show f₀ = fun t ↦ (t ^ 3 / 6) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (-t) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (t ^ 2 / 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) from funext fun t ↦ by
      ext i; fin_cases i <;> simp [f₀]]
    fun_prop
  have hcd₁ : ContDiff ℝ 1 f₁ := by
    rw [show f₁ = fun t ↦ ((t ^ 3 - 9 * s₁ * t ^ 2 + 18 * s₁ ^ 2 * t - 9 * s₁ ^ 3) / 6) •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        ((t - 3 * s₁) / 2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (s₁ ^ 2 / 2 - (t - s₁) ^ 2 / 4 + s₁ * (t - s₁)) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) from funext fun t ↦ by
      ext i; fin_cases i <;> simp [f₁]]
    fun_prop
  have heq₀ : EqOn (bressanStateCurve s₁) f₀ (uIcc 0 s₁) := fun t ht ↦ by
    rw [uIcc_of_le hs01] at ht; simp [bressanStateCurve, ht.2, f₀]
  have heq₁ : EqOn (bressanStateCurve s₁) f₁ (uIcc s₁ T) := fun t ht ↦ by
    rw [uIcc_of_le hs1T] at ht; dsimp only [bressanStateCurve]
    split_ifs with h
    · have hts : t = s₁ := le_antisymm h ht.1; subst hts; exact hf₀_match
    · rfl
  have hac0 : AbsolutelyContinuousOnInterval (bressanStateCurve s₁) 0 s₁ :=
    (hcd₀.contDiffOn.absolutelyContinuousOnInterval).congr heq₀.symm
  have hac1 : AbsolutelyContinuousOnInterval (bressanStateCurve s₁) s₁ T :=
    (hcd₁.contDiffOn.absolutelyContinuousOnInterval).congr heq₁.symm
  have hac : AbsolutelyContinuousOnInterval (bressanStateCurve s₁) 0 T := hac0.trans hac1
  have hne : ∀ᵐ t : ℝ, t ≠ s₁ := by simp [ae_iff, measure_singleton]
  rw [isSwitchedIVPSol_iff]
  refine ⟨by simpa only [hs0, hs2] using hac, by simp [bressanStateCurve, hs01], ?_⟩
  refine Fin.cases ?_ (fun j ↦ ?_)
  · rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, hs0, hs1, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hne] with t htn ht
    have hev : bressanStateCurve s₁ =ᶠ[𝓝 t] f₀ :=
      Eventually.mono (Iio_mem_nhds (ht.2.lt_of_ne htn)) fun r hr ↦ by
        simp [bressanStateCurve, hr.le, f₀]
    have hd₀ : HasDerivAt f₀ (bressanSwitchedField 0 (bressanStateCurve s₁ t) t) t := by
      have hm : (fun r ↦ (r ^ 3 / 6) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (-r) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          (r ^ 2 / 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = f₀ := by
        ext r i; fin_cases i <;> simp [f₀]
      rw [← hm]
      have hd_c := ((((((hasDerivAt_id' t).pow 3).div_const 6).smul_const
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
        ((hasDerivAt_id' t).neg.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
        (((((hasDerivAt_id' t).pow 2).div_const 2).smul_const
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))))
      refine hd_c.congr_deriv ?_
      ext i; fin_cases i <;> simp [bressanStateCurve, ht.2]; ring
    exact hd₀.congr_of_eventuallyEq hev
  · rw [Fin.eq_zero j, show (0 : Fin 1).succ.castSucc = 1 from rfl,
      show (0 : Fin 1).succ.succ = Fin.last 2 from rfl, hs1, hs2,
      ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hne] with t htn ht
    have hgt : s₁ < t := ht.1.lt_of_ne' htn
    have hev : bressanStateCurve s₁ =ᶠ[𝓝 t] f₁ :=
      Eventually.mono (Ioi_mem_nhds hgt) fun r hr ↦ by
        simp [bressanStateCurve, not_le.mpr hr, f₁]
    have hd₁ : HasDerivAt f₁ (bressanSwitchedField 1 (bressanStateCurve s₁ t) t) t := by
      have hm : (fun r ↦ ((r ^ 3 - 9 * s₁ * r ^ 2 + 18 * s₁ ^ 2 * r - 9 * s₁ ^ 3) / 6) •
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          ((r - 3 * s₁) / 2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          (s₁ ^ 2 / 2 - (r - s₁) ^ 2 / 4 + s₁ * (r - s₁)) •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = f₁ := by
        ext r i; fin_cases i <;> simp [f₁]
      rw [← hm]
      have hd0 : HasDerivAt (fun r ↦ (r ^ 3 - 9 * s₁ * r ^ 2 + 18 * s₁ ^ 2 * r - 9 * s₁ ^ 3) / 6)
          (t ^ 2 / 2 - 3 * s₁ * t + 3 * s₁ ^ 2) t := by
        have hp := (((((hasDerivAt_id' t).pow 3).sub
          (((hasDerivAt_id' t).pow 2).const_mul (9 * s₁))).add
          ((hasDerivAt_id' t).const_mul (18 * s₁ ^ 2))).sub_const (9 * s₁ ^ 3)).div_const 6
        exact hp.congr_deriv (by ring)
      have hd1 : HasDerivAt (fun r ↦ (r - 3 * s₁) / 2) (1 / 2) t := by
        simpa using ((hasDerivAt_id' t).sub_const (3 * s₁)).div_const 2
      have hd2 : HasDerivAt (fun r ↦ s₁ ^ 2 / 2 - (r - s₁) ^ 2 / 4 + s₁ * (r - s₁))
          (-(t - 3 * s₁) / 2) t := by
        have hsq : HasDerivAt (fun r ↦ (r - s₁) ^ 2 / 4) ((t - s₁) / 2) t := by
          simpa [pow_two] using
            (((hasDerivAt_id' t).sub_const s₁).pow 2).div_const 4 |>.congr_deriv (by ring)
        have hlin : HasDerivAt (fun r ↦ s₁ * (r - s₁)) s₁ t := by
          simpa using ((hasDerivAt_id' t).sub_const s₁).const_mul s₁
        exact (((hasDerivAt_const t (s₁ ^ 2 / 2)).sub hsq).add hlin).congr_deriv (by ring)
      refine ((hd0.smul_const _).add (hd1.smul_const _)).add (hd2.smul_const _) |>.congr_deriv ?_
      ext i; fin_cases i <;> simp [bressanStateCurve, not_le.mpr hgt] <;> ring
    exact hd₁.congr_of_eventuallyEq hev

private lemma isCase1CostateSol_bressan {T s₁ : ℝ} (hs : IsSwitchSchedule T ![0, s₁, T]) :
    IsCase1CostateSol ![0, s₁, T] bressanCost bressanSwitchedField (bressanStateCurve s₁)
      (bressanCostateCurve T s₁) := by
  have hs0 : (![0, s₁, T] : Fin 3 → ℝ) 0 = 0 := rfl
  have hs1 : (![0, s₁, T] : Fin 3 → ℝ) 1 = s₁ := rfl
  have hs2 : (![0, s₁, T] : Fin 3 → ℝ) (Fin.last 2) = T := rfl
  have hs01 : 0 ≤ s₁ := hs.castSucc_le_succ 0
  have hs1T : s₁ ≤ T := hs.castSucc_le_succ 1
  let q₀ : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun t ↦
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
    ((3 / 2 : ℝ) * (t ^ 2 - s₁ ^ 2) - T * (t - s₁) + (3 * s₁ - T) * (s₁ - T)) •
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
    (t - T) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  let q₁ : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun t ↦
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
    ((3 * s₁ - T) * (t - T)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
    (t - T) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hmatch : q₀ s₁ = q₁ s₁ := by simp [q₀, q₁]
  have hcd0 : ContDiff ℝ 1 q₀ := by dsimp only [q₀]; fun_prop
  have hcd1 : ContDiff ℝ 1 q₁ := by dsimp only [q₁]; fun_prop
  have heq0 : EqOn (bressanCostateCurve T s₁) q₀ (uIcc 0 s₁) := fun t ht ↦ by
    rw [uIcc_of_le hs01] at ht; simp [bressanCostateCurve, ht.2, q₀]
  have heq1 : EqOn (bressanCostateCurve T s₁) q₁ (uIcc s₁ T) := fun t ht ↦ by
    rw [uIcc_of_le hs1T] at ht; dsimp only [bressanCostateCurve]
    split_ifs with h
    · have hts : t = s₁ := le_antisymm h ht.1; subst hts; exact hmatch
    · rfl
  have hac0 : AbsolutelyContinuousOnInterval (bressanCostateCurve T s₁) 0 s₁ :=
    (hcd0.contDiffOn.absolutelyContinuousOnInterval).congr heq0.symm
  have hac1 : AbsolutelyContinuousOnInterval (bressanCostateCurve T s₁) s₁ T :=
    (hcd1.contDiffOn.absolutelyContinuousOnInterval).congr heq1.symm
  have hac : AbsolutelyContinuousOnInterval (bressanCostateCurve T s₁) 0 T := hac0.trans hac1
  have hT_eq : bressanCostateCurve T s₁ T = fderiv ℝ bressanCost (bressanStateCurve s₁ T) := by
    rw [fderiv_bressanCost]; dsimp only [bressanCostateCurve]
    split_ifs with h
    · have hTs : T = s₁ := le_antisymm h hs1T; subst hTs; simp
    · simp
  have hne : ∀ᵐ t : ℝ, t ≠ s₁ := by simp [ae_iff, measure_singleton]
  rw [isCase1CostateSol_iff, isSwitchedDualCostateSol_iff]
  refine ⟨by simpa only [hs0, hs2] using hac, by simpa only [hs2] using hT_eq, ?_⟩
  refine Fin.cases ?_ (fun j ↦ ?_)
  · rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, hs0, hs1, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hne] with t htn ht
    have hev : bressanCostateCurve T s₁ =ᶠ[𝓝 t] q₀ :=
      Eventually.mono (Iio_mem_nhds (ht.2.lt_of_ne htn)) fun r hr ↦ by
        simp [bressanCostateCurve, hr.le, q₀]
    have hdp1 : HasDerivAt (fun r ↦ (3 / 2 : ℝ) * (r ^ 2 - s₁ ^ 2) - T * (r - s₁) +
        (3 * s₁ - T) * (s₁ - T)) (3 * t - T) t := by
      have hp := ((((((hasDerivAt_id' t).pow 2).sub_const (s₁ ^ 2)).const_mul (3 / 2 : ℝ)).sub
        (((hasDerivAt_id' t).sub_const s₁).const_mul T)).add_const ((3 * s₁ - T) * (s₁ - T)))
      exact hp.congr_deriv (by ring)
    have hdq : HasDerivAt q₀ (-(bressanCostateCurve T s₁ t).comp
        (case1Linearization bressanSwitchedField (bressanStateCurve s₁) 0 t)) t := by
      refine (((hasDerivAt_const t (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))).add
        (hdp1.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))).add
        (((hasDerivAt_id' t).sub_const T).smul_const
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)))).congr_deriv ?_
      rw [case1Linearization_apply,
        show (fun z ↦ bressanSwitchedField 0 z t) =
          fun z ↦ bressanDynamics z (fun _ ↦ -1) from rfl,
        (hasFDerivAt_bressanDynamics (bressanStateCurve s₁ t) _).fderiv]
      apply ContinuousLinearMap.ext; intro v
      rw [add_apply, add_apply, smul_apply, smul_apply, neg_apply,
        ContinuousLinearMap.comp_apply, clm_apply_euclidean3 (bressanCostateCurve T s₁ t),
        bressanCostateCurve_single0, bressanCostateCurve_single1, bressanCostateCurve_single2]
      have hsl := bressanStateLin_apply (bressanStateCurve s₁ t) v
      rw [hsl.1, hsl.2.1, hsl.2.2]
      simp [bressanStateCurve, ht.2]; ring
    exact hdq.congr_of_eventuallyEq hev
  · rw [Fin.eq_zero j, show (0 : Fin 1).succ.castSucc = 1 from rfl,
      show (0 : Fin 1).succ.succ = Fin.last 2 from rfl, hs1, hs2,
      ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hne] with t htn ht
    have hgt : s₁ < t := ht.1.lt_of_ne' htn
    have hev : bressanCostateCurve T s₁ =ᶠ[𝓝 t] q₁ :=
      Eventually.mono (Ioi_mem_nhds hgt) fun r hr ↦ by
        simp [bressanCostateCurve, not_le.mpr hr, q₁]
    have hdp1 : HasDerivAt (fun r ↦ (3 * s₁ - T) * (r - T)) (3 * s₁ - T) t := by
      simpa using ((hasDerivAt_id' t).sub_const T).const_mul (3 * s₁ - T)
    have hdq : HasDerivAt q₁ (-(bressanCostateCurve T s₁ t).comp
        (case1Linearization bressanSwitchedField (bressanStateCurve s₁) 1 t)) t := by
      refine (((hasDerivAt_const t (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))).add
        (hdp1.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))).add
        (((hasDerivAt_id' t).sub_const T).smul_const
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)))).congr_deriv ?_
      rw [case1Linearization_apply,
        show (fun z ↦ bressanSwitchedField 1 z t) =
          fun z ↦ bressanDynamics z (fun _ ↦ 1 / 2) from rfl,
        (hasFDerivAt_bressanDynamics (bressanStateCurve s₁ t) _).fderiv]
      apply ContinuousLinearMap.ext; intro v
      rw [add_apply, add_apply, smul_apply, smul_apply, neg_apply,
        ContinuousLinearMap.comp_apply, clm_apply_euclidean3 (bressanCostateCurve T s₁ t),
        bressanCostateCurve_single0, bressanCostateCurve_single1, bressanCostateCurve_single2]
      have hsl := bressanStateLin_apply (bressanStateCurve s₁ t) v
      rw [hsl.1, hsl.2.1, hsl.2.2]
      simp [bressanStateCurve, not_le.mpr hgt]; ring
    exact hdq.congr_of_eventuallyEq hev

/-- **Full 3D nonlinear instantiation of Theorem 2.4 on Bressan's problem:**
the switch derivative of `bressanCost` wrt `s₁ ∈ (0, T)` is `(3/2)(T - s₁)(3 s₁ - T)`
(`paper.tex` lines 1855–1868). -/
theorem hasDerivAt_cost_bressan_perturbSwitch {T s₁ : ℝ} (hs₁ : s₁ ∈ Ioo 0 T) :
    HasDerivAt (fun Δ ↦ bressanCost (switchedTrajectory bressanSwitchedField 0
        (perturbSwitch ![0, s₁, T] 0 Δ) T)) ((3 / 2 : ℝ) * (T - s₁) * (3 * s₁ - T)) 0 := by
  have hs : IsSwitchSchedule T ![0, s₁, T] := isSwitchSchedule_iff.mpr
    ⟨rfl, rfl, Fin.strictMono_iff_lt_succ.mpr
      (fun | ⟨0, _⟩ => hs₁.1 | ⟨1, _⟩ => hs₁.2 | ⟨_ + 2, h⟩ => by omega)⟩
  have hd := hasDerivAt_cost_perturbSwitch hs (isSwitchedIVPSol_bressan hs)
    (hasStateRegularity_bressan hs _) (hasFDerivAt_bressanCost _).differentiableAt
    (isCase1CostateSol_bressan hs) 0
  refine hd.congr_deriv ?_
  have hs_pt : (![0, s₁, T] : Fin 3 → ℝ) 1 = s₁ := rfl
  rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_zero_eq_one, hs_pt]
  simp only [switchedHamiltonian_apply]
  rw [clm_apply_euclidean3 _ (bressanSwitchedField 0 _ _),
    clm_apply_euclidean3 _ (bressanSwitchedField 1 _ _), bressanCostateCurve_single0,
    bressanCostateCurve_single1, bressanCostateCurve_single2]
  simp [bressanStateCurve]; ring

/-- **Pontryagin optimality of `s₁ = T / 3` on `[-1, 1]` for Bressan's problem** (line 1855). -/
theorem bressan_isPontryaginMinimum_optimal {T : ℝ} :
    IsPontryaginMinimum T bressanDynamics (boxSet (fun _ _ ↦ -1) (fun _ _ ↦ 1))
      (bressanStateCurve (T / 3)) (fun t _ ↦ if t ≤ T / 3 then -1 else 1 / 2)
      (bressanCostateCurve T (T / 3)) := by
  rw [isPontryaginMinimum_iff]
  refine Eventually.of_forall fun t v hv ↦ ?_
  have hv1 : v 0 ∈ Icc (-1 : ℝ) 1 := (mem_boxSet_iff.mp hv) 0
  have hp0 : bressanCostateCurve T (T / 3) t (EuclideanSpace.single 0 1) = 1 :=
    bressanCostateCurve_single0 T (T / 3) t
  have hm (u : Fin 1 → ℝ) : mayerHamiltonian bressanDynamics (bressanStateCurve (T / 3) t) u
      (bressanCostateCurve T (T / 3) t) =
      (bressanStateCurve (T / 3) t 1 ^ 2 - bressanStateCurve (T / 3) t 2) +
        bressanCostateCurve T (T / 3) t (EuclideanSpace.single 1 1) * u 0 -
        bressanCostateCurve T (T / 3) t (EuclideanSpace.single 2 1) *
          bressanStateCurve (T / 3) t 1 := by
    rw [mayerHamiltonian_apply, clm_apply_euclidean3]
    simp only [bressanDynamics_zero, bressanDynamics_one, bressanDynamics_two, hp0, mul_one]
    ring
  rw [hm, hm, bressanCostateCurve_single1]
  split_ifs with ht3
  · have hcoef : (3 / 2 : ℝ) * (t ^ 2 - (T / 3) ^ 2) - T * (t - T / 3) +
        (3 * (T / 3) - T) * (T / 3 - T) = (3 / 2 : ℝ) * (t - T / 3) ^ 2 := by ring
    rw [hcoef]
    nlinarith [sq_nonneg (t - T / 3), hv1.1]
  · have hzero : 3 * (T / 3) - T = 0 := by ring
    simp [hzero]

end BressanProblem

/-! ### Section 6.4: Goddard's Rocket Problem & Discrepancy Counterexamples -/

section GoddardProblem

/-- Mass monotonicity (`0 ≤ u`, `0 < c`): `m T = 1` implies `1 ≤ m t` on `[0, T]` (lines
1921–1926). -/
theorem goddardMass_antitone {T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c) {m u : ℝ → ℝ}
    (hm : AbsolutelyContinuousOnInterval m 0 T)
    (hm_ode : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt m (-u t / c) t)
    (hu_nn : ∀ t ∈ Icc 0 T, 0 ≤ u t) : AntitoneOn m (Icc 0 T) := by
  intro t₁ ht₁ t₂ ht₂ h12
  have h12_u : uIcc t₁ t₂ ⊆ uIcc 0 T := by
    rw [uIcc_of_le h12, uIcc_of_le hT]; exact Icc_subset_Icc ht₁.1 ht₂.2
  have hm_sub : AbsolutelyContinuousOnInterval m t₁ t₂ := hm.mono h12_u
  have hi : IntervalIntegrable (deriv m) volume t₁ t₂ := hm_sub.intervalIntegrable_deriv
  have hsub := hm_sub.integral_deriv_eq_sub
  have hint_nonpos : ∫ t in t₁..t₂, deriv m t ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg_of_ae_restrict h12 ?_
    have hm_ae : ∀ᵐ t ∂volume.restrict (Icc t₁ t₂), deriv m t ≤ 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ht₁.1 ht₂.2) hm_ode,
        ae_restrict_mem measurableSet_Icc] with t hdt ht
      rw [hdt.deriv, div_eq_mul_inv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (hu_nn t ⟨ht₁.1.trans ht.1, ht.2.trans ht₂.2⟩)) (inv_nonneg.mpr hc.le)
    exact hm_ae.mono fun t ht ↦ neg_nonneg.mpr ht
  linarith

theorem goddardMass_ge_one_of_terminal_eq_one {T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c) {m u : ℝ → ℝ}
    (hm : AbsolutelyContinuousOnInterval m 0 T)
    (hm_ode : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt m (-u t / c) t)
    (hu_nn : ∀ t ∈ Icc 0 T, 0 ≤ u t) (hmT : m T = 1) : ∀ t ∈ Icc 0 T, 1 ≤ m t :=
  fun _ ht ↦ hmT ▸ goddardMass_antitone hT hc hm hm_ode hu_nn ht ⟨hT, le_rfl⟩ ht.2

/-- Augmented-Lagrangian / penalty objective `(6.5)` (`\label{obj}`, line 1935). -/
noncomputable def goddardPenaltyCost (β ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(x 0) + β * (x 2 - 1) + (ρ / 2) * (x 2 - 1) ^ 2

theorem goddardPenaltyCost_def (β ρ : ℝ) : goddardPenaltyCost β ρ =
    fun x : EuclideanSpace ℝ (Fin 3) ↦ -(x 0) + β * (x 2 - 1) + (ρ / 2) * (x 2 - 1) ^ 2 := by rfl

@[simp, grind =] theorem goddardPenaltyCost_apply (β ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    goddardPenaltyCost β ρ x = -(x 0) + β * (x 2 - 1) + (ρ / 2) * (x 2 - 1) ^ 2 := by rfl

theorem fderiv_goddardPenaltyCost_at_empty (β ρ : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx2 : x 2 = 1) : fderiv ℝ (goddardPenaltyCost β ρ) x =
      -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
        β • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x)
  have hq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ (ρ / 2) * (z 2 - 1) ^ 2)
      ((ρ * (x 2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x := by
    refine (((((h2.sub_const 1).mul (h2.sub_const 1)).const_mul (ρ / 2))).congr_fderiv
      (by ext v; simp; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [pow_two])
  have hd := (h0.neg.add ((h2.sub_const 1).const_mul β)).add hq
  have hfn : goddardPenaltyCost β ρ =
      (-⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
        fun y : EuclideanSpace ℝ (Fin 3) ↦ β * (EuclideanSpace.proj (𝕜 := ℝ) 2 y - 1)) +
      fun z : EuclideanSpace ℝ (Fin 3) ↦ ρ / 2 * (z 2 - 1) ^ 2 := by
    ext z; simp [goddardPenaltyCost_apply]
  rw [hfn, hd.fderiv, hx2, sub_self, mul_zero, zero_smul, add_zero]

theorem goddardPenaltyCost_ge_lagrangian {β ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : EuclideanSpace ℝ (Fin 3)) : -(x 0) + β * (x 2 - 1) ≤ goddardPenaltyCost β ρ x := by
  rw [goddardPenaltyCost_apply]; nlinarith [sq_nonneg (x 2 - 1)]

/-- Aerodynamic drag `D(h, v) = σ * v^2 * exp(-h / h₀)` (line 1900). -/
noncomputable def goddardDrag (σ h₀ h v : ℝ) : ℝ := σ * v ^ 2 * Real.exp (-h / h₀)
theorem goddardDrag_def (σ h₀ : ℝ) :
    goddardDrag σ h₀ = fun h v ↦ σ * v ^ 2 * Real.exp (-h / h₀) := by rfl
@[simp, grind =] theorem goddardDrag_apply (σ h₀ h v : ℝ) :
    goddardDrag σ h₀ h v = σ * v ^ 2 * Real.exp (-h / h₀) := by rfl

/-- Repaired singular thrust formula on `[s₁, s₂]` (`e^{-h/h₀}` matching `(6.4a)` and standard
`-g` outside `1/m`, lines 1900, 1958–1963). -/
noncomputable def goddardSingularThrust (σ c g h₀ h v m : ℝ) : ℝ :=
  let κ := c / v
  goddardDrag σ h₀ h v + m * g +
    (m * g / (1 + 4 * κ + 2 * κ ^ 2)) * ((c ^ 2 / (h₀ * g)) * (1 + κ⁻¹) - 1 - 2 * κ)

/-- Exact first and second derivatives of Goddard's switching function `S = p_v / m - p_m / c`
under standard gravity `(u - D)/m - g`, yielding `S'' = 0 ↔ u = goddardSingularThrust`. -/
theorem goddard_secondDeriv_eq_zero_iff {σ c g h₀ t u : ℝ}
    (hc : 0 < c) (hg : 0 < g) (hh₀ : 0 < h₀) (hσ : 0 < σ)
    {h v m p_h p_v p_m : ℝ → ℝ} (hv : 0 < v t) (hm : 0 < m t) (hpv : p_v t ≠ 0)
    (hh_d : HasDerivAt h (v t) t)
    (hv_d : HasDerivAt v ((u - goddardDrag σ h₀ (h t) (v t)) / m t - g) t)
    (hm_d : HasDerivAt m (-u / c) t)
    (hph_d : HasDerivAt p_h (-(p_v t * goddardDrag σ h₀ (h t) (v t) / (m t * h₀))) t)
    (hpv_d : HasDerivAt p_v (-p_h t + 2 * p_v t * goddardDrag σ h₀ (h t) (v t) / (m t * v t)) t)
    (hpm_d : HasDerivAt p_m (p_v t * (u - goddardDrag σ h₀ (h t) (v t)) / m t ^ 2) t)
    (hS1 : -p_h t / m t + (p_v t * goddardDrag σ h₀ (h t) (v t) / m t ^ 2) *
      (2 / v t + 1 / c) = 0) :
    let S := fun τ ↦ p_v τ / m τ - p_m τ / c
    let S' := fun τ ↦ -p_h τ / m τ +
      (p_v τ * goddardDrag σ h₀ (h τ) (v τ) / m τ ^ 2) * (2 / v τ + 1 / c)
    HasDerivAt S (S' t) t ∧
      (∃ s'', HasDerivAt S' s'' t ∧
        (s'' = 0 ↔ u = goddardSingularThrust σ c g h₀ (h t) (v t) (m t))) := by
  let D := fun τ ↦ goddardDrag σ h₀ (h τ) (v τ)
  have hS0_d : HasDerivAt (fun τ ↦ p_v τ / m τ - p_m τ / c)
      (-p_h t / m t + (p_v t * D t / m t ^ 2) * (2 / v t + 1 / c)) t := by
    refine ((hpv_d.div hm_d hm.ne').sub (hpm_d.div_const c)).congr_deriv ?_
    field_simp [hc.ne', hv.ne', hm.ne']; ring
  have hD_d : HasDerivAt D (σ * (2 * v t * ((u - D t) / m t - g)) * Real.exp (-h t / h₀) +
      σ * v t ^ 2 * ((-v t / h₀) * Real.exp (-h t / h₀))) t := by
    have he : HasDerivAt (fun τ ↦ Real.exp (-h τ / h₀))
        (Real.exp (-h t / h₀) * (-v t / h₀)) t :=
      (((hh_d.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).div_const
        h₀).exp).congr_deriv (by simp)
    have hv2 : HasDerivAt (fun τ ↦ σ * v τ ^ 2)
        (σ * (2 * v t * ((u - D t) / m t - g))) t :=
      (((hv_d.pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).const_mul
        σ).congr_deriv (by dsimp only [D]; norm_num)
    refine (hv2.mul he).congr_deriv ?_
    dsimp only [D, goddardDrag_apply]; ring
  have hS'_d := (hph_d.neg.div hm_d hm.ne').add
    ((((hpv_d.mul hD_d).div (hm_d.pow 2) (pow_ne_zero 2 hm.ne')).mul
      (((hasDerivAt_const t (2 : ℝ)).div hv_d hv.ne').add_const (1 / c))))
  have hph_val : p_h t = (p_v t * D t / m t) * (2 / v t + 1 / c) := by
    have h1 := congrArg (· * m t) hS1
    field_simp [hm.ne'] at h1 ⊢; linarith
  have hkap : 1 + 4 * (c / v t) + 2 * (c / v t) ^ 2 ≠ 0 := by positivity
  have hexp_pos : 0 < Real.exp (-h t / h₀) := Real.exp_pos _
  have hD_pos : 0 < D t := mul_pos (mul_pos hσ (sq_pos_of_pos hv)) hexp_pos
  have hfac_ne :
      -(p_v t * D t * (1 + 4 * (c / v t) + 2 * (c / v t) ^ 2)) / (m t ^ 3 * c ^ 2) ≠ 0 := by
    refine div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hpv hD_pos.ne') hkap))
      (mul_ne_zero (pow_ne_zero 3 hm.ne') (pow_ne_zero 2 hc.ne'))
  let s'' := (-( -(p_v t * D t / (m t * h₀)) ) * m t - -p_h t * (-u / c)) / m t ^ 2 +
      ((( (-p_h t + 2 * p_v t * D t / (m t * v t)) * D t +
          p_v t * (σ * (2 * v t * ((u - D t) / m t - g)) * Real.exp (-h t / h₀) +
            σ * v t ^ 2 * ((-v t / h₀) * Real.exp (-h t / h₀)))) * m t ^ 2 -
        p_v t * D t * (2 * m t * (-u / c))) / (m t ^ 2) ^ 2 * (2 / v t + 1 / c) +
      p_v t * D t / m t ^ 2 * (-2 * ((u - D t) / m t - g) / v t ^ 2))
  have hderiv_eq : s'' =
      (-(p_v t * D t * (1 + 4 * (c / v t) + 2 * (c / v t) ^ 2)) / (m t ^ 3 * c ^ 2)) *
        (goddardSingularThrust σ c g h₀ (h t) (v t) (m t) - u) := by
    dsimp only [s'']
    rw [hph_val]
    simp only [goddardSingularThrust, D, goddardDrag_apply]
    field_simp [hc.ne', hg.ne', hh₀.ne', hv.ne', hm.ne', hkap]
    ring
  have hS'_d' : HasDerivAt (fun τ ↦ -p_h τ / m τ +
      (p_v τ * goddardDrag σ h₀ (h τ) (v τ) / m τ ^ 2) * (2 / v τ + 1 / c)) s'' t := by
    refine (hS'_d.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
      simp only [Pi.add_apply, Pi.neg_apply, Pi.div_apply, Pi.mul_apply, Pi.pow_apply,
        D])).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.pow_apply, Pi.mul_apply, Pi.div_apply, s'', D]
    norm_num
  refine ⟨hS0_d, s'', hS'_d', ?_⟩
  rw [hderiv_eq, mul_eq_zero, or_iff_right hfac_ne, sub_eq_zero, eq_comm]

/-- **Section 6.4 erratum 1:** substituting literal `exp(+h/h₀)` from `paper.tex` line 1959
into the second derivative of Goddard's switching function fails `S'' = 0` at `h = h₀ > 0`. -/
theorem erratum_goddard_singular_thrust_pos_exp :
    let σ : ℝ := 1; let c : ℝ := 1; let g : ℝ := 1; let h₀ : ℝ := 1
    let h_val : ℝ := 1; let v_val : ℝ := 1; let m_val : ℝ := 2
    let u_lit := σ * v_val ^ 2 * Real.exp (h_val / h₀) + m_val * g +
      (m_val * g / (1 + 4 * (c / v_val) + 2 * (c / v_val) ^ 2)) *
        ((c ^ 2 / (h₀ * g)) * (1 + (c / v_val)⁻¹) - 1 - 2 * (c / v_val))
    u_lit ≠ goddardSingularThrust σ c g h₀ h_val v_val m_val := by
  intro σ c g h₀ h_val v_val m_val u_lit heq
  simp only [u_lit, goddardSingularThrust, goddardDrag_apply, σ, c, g, h₀, h_val, v_val, m_val]
    at heq
  have hexp : Real.exp (1 : ℝ) = Real.exp (-1 : ℝ) := by linarith
  have hinj := Real.exp_injective hexp
  norm_num at hinj

/-- **Section 6.4 erratum 2:** using the literal line-1900 bracketed dynamics
`v' = (u - D - g)/m` at `m = 2` contradicts `u_sing` (where `m * g` requires `-g` outside
`1 / m`). -/
theorem erratum_goddard_literal_bracketed_gravity :
    let σ : ℝ := 1; let c : ℝ := 1; let g : ℝ := 1; let h₀ : ℝ := 1
    let h_val : ℝ := 0; let v_val : ℝ := 1; let m_val : ℝ := 2
    let u_sing := goddardSingularThrust σ c g h₀ h_val v_val m_val
    let D_val := goddardDrag σ h₀ h_val v_val
    (u_sing - D_val - g) / m_val ≠ (u_sing - D_val) / m_val - g := by
  intro σ c g h₀ h_val v_val m_val u_sing D_val heq
  dsimp only [m_val, g] at heq
  linarith

/-- **3D Smooth Rocket Instantiation of Theorem 4.1 (`hasDerivAt_cost_terminalTime`):**
for `T_bar = 1`, `C(h, v, m) = -h`, and constant-thrust zero-drag rocket dynamics `(v, u₀/m - g,
-u₀/c)` along `(h(τ), v(τ), m(τ)) = (-g τ²/2, -g τ, 3)` on `EuclideanSpace ℝ (Fin 3)`, all
hypotheses of Theorem 4.1 hold jointly and yield `d(-h(1))/dT|_{T=1} = g`! -/
theorem hasDerivAt_cost_goddard_terminalTime {g : ℝ} :
    let f_g : Fin 1 → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun _ x _ ↦ !₂[x 1, -g, 0]
    let C_g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ -(x 0)
    let x_bar : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦ !₂[-(g / 2) * τ ^ 2, -g * τ, 3]
    let p_bar : ℝ → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := fun τ ↦
      -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
      (-(1 - τ)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
    let s₀ := uniformSwitchSchedule 0 1
    IsSwitchSchedule 1 s₀ ∧
      IsSwitchedIVPSol s₀ (fun j z τ ↦ (1 : ℝ) • f_g j z τ) !₂[0, 0, 3] x_bar ∧
      IsTerminalTimeCostateSol s₀ C_g 1 f_g x_bar p_bar ∧
      HasDerivAt (fun T : ℝ ↦ C_g (switchedTrajectory (fun j z τ ↦ T • f_g j z τ)
        !₂[0, 0, 3] s₀ 1)) g (1 : ℝ) := by
  intro f_g C_g x_bar p_bar s₀
  have hs₀ : IsSwitchSchedule 1 s₀ := isSwitchSchedule_uniformSwitchSchedule zero_lt_one
  have hs0 : s₀ 0 = 0 := hs₀.zero_eq
  have hs1 : s₀ (Fin.last 1) = 1 := hs₀.last_eq
  have hC_fd (z : EuclideanSpace ℝ (Fin 3)) :
      HasFDerivAt C_g (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.neg
  have hf_eq : (fun z : EuclideanSpace ℝ (Fin 3) ↦ f_g 0 z 0) = fun z ↦
      (z 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (-g) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    ext z i; fin_cases i <;> simp [f_g]
  have hf_fd (z : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) : HasFDerivAt (fun w ↦ f_g 0 w τ)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) z := by
    rw [show (fun w ↦ f_g 0 w τ) = fun w ↦ f_g 0 w 0 from rfl, hf_eq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.smul_const _).add_const _
  have hx_sol : IsSwitchedIVPSol s₀ (fun j z τ ↦ (1 : ℝ) • f_g j z τ) !₂[0, 0, 3] x_bar := by
    rw [isSwitchedIVPSol_iff]
    have hcd : ContDiff ℝ 1 x_bar := by
      rw [show x_bar = fun τ ↦ (-(g / 2) * τ ^ 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (-g * τ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          (3 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) from funext fun τ ↦ by
        ext i; fin_cases i <;> simp [x_bar]]
      fun_prop
    refine ⟨hcd.contDiffOn.absolutelyContinuousOnInterval, ?_, fun j ↦ ?_⟩
    · rw [hs0]; ext i; fin_cases i <;> simp [x_bar]
    · rw [Fin.eq_zero j]
      refine Eventually.of_forall fun τ ↦ ?_
      have hx_eq : x_bar = fun r ↦ (-(g / 2) * r ^ 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (-g * r) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          (3 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
        ext r i; fin_cases i <;> simp [x_bar]
      rw [hx_eq]
      have hd := (((((hasDerivAt_id' τ).pow 2).const_mul (-(g / 2))).smul_const
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
        (((hasDerivAt_id' τ).const_mul (-g)).smul_const
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add_const
        ((3 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      refine hd.congr_deriv ?_
      ext i; fin_cases i <;> simp [f_g]; ring
  have hp_sol : IsTerminalTimeCostateSol s₀ C_g 1 f_g x_bar p_bar := by
    rw [isTerminalTimeCostateSol_iff, isSwitchedDualCostateSol_iff]
    have hcd : ContDiff ℝ 1 p_bar := by dsimp only [p_bar]; fun_prop
    refine ⟨hcd.contDiffOn.absolutelyContinuousOnInterval, ?_, fun j ↦ ?_⟩
    · rw [hs1, (hC_fd _).fderiv]; simp [p_bar]
    · rw [Fin.eq_zero j]
      refine Eventually.of_forall fun τ ↦ ?_
      have hd := (hasDerivAt_const τ (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)))).add
        ((((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id' τ)).neg).smul_const
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))
      refine hd.congr_deriv ?_
      rw [one_smul, case1Linearization_apply, (hf_fd (x_bar τ) τ).fderiv]
      apply ContinuousLinearMap.ext; intro v
      simp [p_bar]
  have hf_cont : ∀ j : Fin 1, ContinuousOn (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ f_g j q.1 q.2)
      (stateTube x_bar 1 (s₀ j.castSucc) (s₀ j.succ)) := fun j ↦ by
    rw [Fin.eq_zero j,
      show (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ f_g 0 q.1 q.2) = fun q ↦ f_g 0 q.1 0 from rfl,
      show (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ f_g 0 q.1 0) = fun q ↦
        (q.1 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (-g) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) from funext fun q ↦ congrFun hf_eq q.1]
    fun_prop
  have hf_lip : ∀ j : Fin 1, ∀ τ ∈ Icc (s₀ j.castSucc) (s₀ j.succ),
      LipschitzOnWith (Real.toNNReal 1) (fun χ ↦ f_g j χ τ) (Metric.closedBall (x_bar τ) 1) :=
    fun j τ _ ↦ LipschitzOnWith.of_dist_le_mul fun χ₁ _ χ₂ _ ↦ by
      rw [Fin.eq_zero j, Real.coe_toNNReal 1 zero_le_one, one_mul, dist_eq_norm, dist_eq_norm]
      have hsub : f_g 0 χ₁ τ - f_g 0 χ₂ τ =
          (χ₁ 1 - χ₂ 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [f_g]
      rw [hsub, norm_smul, Real.norm_eq_abs,
        show ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 by simp [PiLp.norm_single], mul_one]
      simpa [EuclideanSpace.norm_eq] using PiLp.norm_apply_le (χ₁ - χ₂) 1
  have hf_diff : ∀ j : Fin 1, ∀ᵐ τ ∂volume.restrict (Icc (s₀ j.castSucc) (s₀ j.succ)),
      DifferentiableAt ℝ (fun z ↦ f_g j z τ) (x_bar τ) := fun j ↦
    Eventually.of_forall fun τ ↦ Fin.eq_zero j ▸ (hf_fd (x_bar τ) τ).differentiableAt
  have hd := hasDerivAt_cost_terminalTime hs₀ hx_sol one_pos zero_le_one hf_cont hf_lip hf_diff
    (hC_fd (x_bar 1)).differentiableAt hp_sol
  have hint_eq : ∫ τ in (0 : ℝ)..1, piecewiseSwitchedHamiltonian s₀ f_g x_bar p_bar τ = g := by
    have heq : EqOn (piecewiseSwitchedHamiltonian s₀ f_g x_bar p_bar) (fun _ ↦ g) (Ioo 0 1) :=
      fun τ hτ ↦ by
        rw [piecewiseSwitchedHamiltonian_eq_of_mem_Ioo hs₀.isOrderedPartition f_g x_bar p_bar
          (j := 0) (by rwa [Fin.castSucc_zero, show (0 : Fin 1).succ = Fin.last 1 from rfl,
            hs0, hs1])]
        simp [p_bar, f_g, x_bar]; ring
    rw [intervalIntegral.integral_congr_Ioo_of_le (zero_le_one' ℝ) heq]; simp
  exact ⟨hs₀, hx_sol, hp_sol, hint_eq ▸ hd⟩

end GoddardProblem

end Papers.arxiv_2011_10022
