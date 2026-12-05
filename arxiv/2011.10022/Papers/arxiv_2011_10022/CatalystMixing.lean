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
public import Papers.arxiv_2011_10022.Case2Derivative

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Catalyst Mixing Problem: Pontryagin Structure, Singular Control, and Jackson's Formulas

Analytical formalization of the Catalyst Mixing Problem (`arXiv:2011.10022`, Section 6.1) on
`EuclideanSpace ℝ (Fin 2)` under standard Lean axioms: problem dynamics, Mayer Hamiltonian and
switching function bridges, Pontryagin bang-singular-off regime characterization, first and second
switching derivatives along state-costate trajectories, the state-costate singular feedback law
(`\label{u1}`), algebraic derivation of Jackson's constant singular control (`\label{u2}`),
closed-form ODE derivations of Jackson's switching times `s₁` and `s₂`, valid switch schedules, and
state-only (`SPA1`) State Regularity and switch derivatives.

## Main declarations

* Problem & Pontryagin structure: `catalystCost`, `catalystInit`, `catalystDynamics`,
  `catalystInputMap`, `catalystHamiltonian`, `mayerHamiltonian_catalystDynamics`,
  `catalystSwitchingFn`, `switchingCoord_catalystInputMap`, `isMayerCostateSol_catalyst_coords`.
* Singular control & Jackson's formulas: `hasDerivAt_catalystSwitchingFn`,
  `hasDerivAt_catalystSwitchingFn_deriv`, `catalystCase2SingularControl`,
  `catalyst_singularArc_relations`, `catalystConstantSingularControl`,
  `catalystCase2SingularControl_eq_constant_of_singular`, `catalystSwitch1`, `catalystSwitch2`,
  `catalystBang_hits_singular_iff`, `catalystOff_singular_exit_iff`, `catalystOptimalControl`,
  `isSwitchSchedule_catalyst_benchmark`, `hasDerivAt_cost_catalystCase1_perturbSwitch`.

## Source correspondence

* `paper.tex` (`arXiv:2011.10022`), Section 6.1 (lines 1532–1644).
-/

public section

namespace Papers.arxiv_2011_10022

open Filter Function MeasureTheory Set
open scoped NNReal Topology

/-! ### Problem data, control-affine dynamics, Hamiltonian, and switching function -/

section ProblemData

private lemma euclidean2_decomp (v : EuclideanSpace ℝ (Fin 2)) :
    v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; refine Fin.cases ?_ (fun j ↦ Fin.eq_zero j ▸ ?_) i <;> simp [EuclideanSpace.single]
private lemma clm_apply_euclidean2 (p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    p v = v 0 * p (EuclideanSpace.single 0 1) + v 1 * p (EuclideanSpace.single 1 1) := by
  conv_lhs => rw [euclidean2_decomp v]; simp only [map_add, map_smul, smul_eq_mul]
private noncomputable def catalystStateLin (k₁ k₂ k₃ u₀ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((-(u₀ * k₁)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
    (u₀ * k₂) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single 0 1) +
  ((u₀ * k₁) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + (-(u₀ * k₂) - (1 - u₀) * k₃) •
    EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single 1 1)

/-- Terminal objective `C(a, b) = a + b - 1` of the Catalyst Mixing Problem. -/
def catalystCost (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 + x 1 - 1
theorem catalystCost_def : catalystCost = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + x 1 - 1 := by rfl
@[simp, grind =] theorem catalystCost_apply (x : EuclideanSpace ℝ (Fin 2)) :
    catalystCost x = x 0 + x 1 - 1 := by rfl
theorem hasFDerivAt_catalystCost (x : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt catalystCost
    (EuclideanSpace.proj (𝕜 := ℝ) 0 + EuclideanSpace.proj (𝕜 := ℝ) 1) x :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
    (x := x)).sub_const (1 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [catalystCost_apply])
theorem fderiv_catalystCost (x : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ catalystCost x =
    EuclideanSpace.proj (𝕜 := ℝ) 0 + EuclideanSpace.proj (𝕜 := ℝ) 1 :=
  (hasFDerivAt_catalystCost x).fderiv

/-- Initial state `(a(0), b(0)) = (1, 0)` of the Catalyst Mixing Problem. -/
noncomputable def catalystInit : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
theorem catalystInit_def : catalystInit = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by rfl
@[simp, grind =] theorem catalystInit_apply (i : Fin 2) :
    catalystInit i = if i = 0 then 1 else 0 := by
  simp [catalystInit_def, EuclideanSpace.single, PiLp.single_apply]
/-- State dynamics `a' = -u(k₁ a - k₂ b)`, `b' = u(k₁ a - k₂ b) - (1 - u) k₃ b`. -/
noncomputable def catalystDynamics (k₁ k₂ k₃ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : Fin 1 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-(u 0 * (k₁ * x 0 - k₂ * x 1)), u 0 * (k₁ * x 0 - k₂ * x 1) - (1 - u 0) * k₃ * x 1]
theorem catalystDynamics_def (k₁ k₂ k₃ : ℝ) : catalystDynamics k₁ k₂ k₃ = fun x u ↦
    !₂[-(u 0 * (k₁ * x 0 - k₂ * x 1)), u 0 * (k₁ * x 0 - k₂ * x 1) - (1 - u 0) * k₃ * x 1] := by
  rfl
@[simp, grind =] theorem catalystDynamics_zero (k₁ k₂ k₃ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : Fin 1 → ℝ) : catalystDynamics k₁ k₂ k₃ x u 0 =
      -(u 0 * (k₁ * x 0 - k₂ * x 1)) := by simp [catalystDynamics_def]
@[simp, grind =] theorem catalystDynamics_one (k₁ k₂ k₃ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : Fin 1 → ℝ) : catalystDynamics k₁ k₂ k₃ x u 1 =
      u 0 * (k₁ * x 0 - k₂ * x 1) - (1 - u 0) * k₃ * x 1 := by simp [catalystDynamics_def]

private lemma catalystDynamics_eq_stateLin (k₁ k₂ k₃ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : Fin 1 → ℝ) : catalystDynamics k₁ k₂ k₃ x u = catalystStateLin k₁ k₂ k₃ (u 0) x := by
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [catalystDynamics_zero, catalystStateLin, add_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
      PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, ite_true,
      show (0 : Fin 2) ≠ 1 by decide, ite_false]; ring
  · rw [Fin.eq_zero j]
    simp only [Fin.succ_zero_eq_one, catalystDynamics_one, catalystStateLin, add_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
      PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false]; ring

/-- Control-affine input operator `B(a, b) u = u₀ (-(k₁ a - k₂ b), k₁ a - k₂ b + k₃ b)`. -/
noncomputable def catalystInputMap (k₁ k₂ k₃ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (Fin 1 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).smulRight
    !₂[-(k₁ * x 0 - k₂ * x 1), k₁ * x 0 - k₂ * x 1 + k₃ * x 1]
theorem catalystInputMap_def (k₁ k₂ k₃ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    catalystInputMap k₁ k₂ k₃ x = (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).smulRight
      !₂[-(k₁ * x 0 - k₂ * x 1), k₁ * x 0 - k₂ * x 1 + k₃ * x 1] := by rfl
@[simp, grind =] theorem catalystInputMap_zero (k₁ k₂ k₃ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : Fin 1 → ℝ) : catalystInputMap k₁ k₂ k₃ x u 0 = -(u 0 * (k₁ * x 0 - k₂ * x 1)) := by
  simp only [catalystInputMap_def, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]; ring
@[simp, grind =] theorem catalystInputMap_one (k₁ k₂ k₃ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : Fin 1 → ℝ) : catalystInputMap k₁ k₂ k₃ x u 1 = u 0 * (k₁ * x 0 - k₂ * x 1 + k₃ * x 1) := by
  simp only [catalystInputMap_def, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
theorem catalystDynamics_eq_drift_add_inputMap (k₁ k₂ k₃ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : Fin 1 → ℝ) : catalystDynamics k₁ k₂ k₃ x u =
      (!₂[(0 : ℝ), -(k₃ * x 1)] : EuclideanSpace ℝ (Fin 2)) + catalystInputMap k₁ k₂ k₃ x u := by
  ext i; refine Fin.cases (by simp) (fun j ↦ ?_) i; rw [Fin.eq_zero j]
  simp only [Fin.succ_zero_eq_one, catalystDynamics_one, PiLp.add_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, catalystInputMap_one]; ring

/-- Scalar Pontryagin Hamiltonian `H(a, b, u, p₁, p₂)` of the Catalyst Mixing Problem. -/
def catalystHamiltonian (k₁ k₂ k₃ a b u p₁ p₂ : ℝ) : ℝ :=
  ((p₂ - p₁) * (k₁ * a - k₂ * b) + p₂ * k₃ * b) * u - p₂ * k₃ * b
theorem catalystHamiltonian_def : catalystHamiltonian = fun k₁ k₂ k₃ a b u p₁ p₂ : ℝ ↦
    ((p₂ - p₁) * (k₁ * a - k₂ * b) + p₂ * k₃ * b) * u - p₂ * k₃ * b := by rfl
@[simp, grind =] theorem catalystHamiltonian_apply (k₁ k₂ k₃ a b u p₁ p₂ : ℝ) :
    catalystHamiltonian k₁ k₂ k₃ a b u p₁ p₂ =
      ((p₂ - p₁) * (k₁ * a - k₂ * b) + p₂ * k₃ * b) * u - p₂ * k₃ * b := by rfl
theorem mayerHamiltonian_catalystDynamics (k₁ k₂ k₃ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (u : Fin 1 → ℝ) (p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    mayerHamiltonian (catalystDynamics k₁ k₂ k₃) x u p = catalystHamiltonian k₁ k₂ k₃ (x 0) (x 1)
      (u 0) (p (EuclideanSpace.single 0 1)) (p (EuclideanSpace.single 1 1)) := by
  rw [mayerHamiltonian_apply, clm_apply_euclidean2]
  simp only [catalystDynamics_zero, catalystDynamics_one, catalystHamiltonian_apply]; ring

/-- Switching function `S = (p₂ - p₁)(k₁ a - k₂ b) + k₃ p₂ b` of the Catalyst Mixing Problem. -/
def catalystSwitchingFn (k₁ k₂ k₃ a b p₁ p₂ : ℝ) : ℝ :=
  (p₂ - p₁) * (k₁ * a - k₂ * b) + k₃ * p₂ * b
theorem catalystSwitchingFn_def : catalystSwitchingFn = fun k₁ k₂ k₃ a b p₁ p₂ : ℝ ↦
    (p₂ - p₁) * (k₁ * a - k₂ * b) + k₃ * p₂ * b := by rfl
@[simp, grind =] theorem catalystSwitchingFn_apply (k₁ k₂ k₃ a b p₁ p₂ : ℝ) :
    catalystSwitchingFn k₁ k₂ k₃ a b p₁ p₂ = (p₂ - p₁) * (k₁ * a - k₂ * b) + k₃ * p₂ * b := by rfl
theorem catalystHamiltonian_eq_switchingFn (k₁ k₂ k₃ a b u p₁ p₂ : ℝ) :
    catalystHamiltonian k₁ k₂ k₃ a b u p₁ p₂ =
      catalystSwitchingFn k₁ k₂ k₃ a b p₁ p₂ * u - p₂ * k₃ * b := by
  simp only [catalystHamiltonian_apply, catalystSwitchingFn_apply]; ring
theorem switchingCoord_catalystInputMap (k₁ k₂ k₃ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    switchingCoord (catalystInputMap k₁ k₂ k₃) x p 0 = catalystSwitchingFn k₁ k₂ k₃ (x 0) (x 1)
      (p (EuclideanSpace.single 0 1)) (p (EuclideanSpace.single 1 1)) := by
  rw [switchingCoord_apply, clm_apply_euclidean2]
  simp only [catalystInputMap_zero, catalystInputMap_one, Pi.single_eq_same,
    catalystSwitchingFn_apply]; ring

/-- **Bang regime (`S < 0`):** `u = 1` uniquely minimizes `catalystHamiltonian` on `[0, 1]`. -/
theorem catalystHamiltonian_min_iff_eq_one_of_switchingFn_neg {k₁ k₂ k₃ a b u p₁ p₂ : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hS : catalystSwitchingFn k₁ k₂ k₃ a b p₁ p₂ < 0) :
    (∀ v ∈ Icc (0 : ℝ) 1,
      catalystHamiltonian k₁ k₂ k₃ a b u p₁ p₂ ≤ catalystHamiltonian k₁ k₂ k₃ a b v p₁ p₂) ↔
      u = 1 :=
  ⟨fun h ↦ by have h1 := h 1 ⟨zero_le_one, le_rfl⟩
              simp only [catalystHamiltonian_eq_switchingFn] at h1; nlinarith [hu.2],
   fun hu1 _ hv ↦ by simp only [hu1, catalystHamiltonian_eq_switchingFn]; nlinarith [hv.2]⟩
/-- **Off regime (`S > 0`):** `u = 0` uniquely minimizes `catalystHamiltonian` on `[0, 1]`. -/
theorem catalystHamiltonian_min_iff_eq_zero_of_switchingFn_pos {k₁ k₂ k₃ a b u p₁ p₂ : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hS : 0 < catalystSwitchingFn k₁ k₂ k₃ a b p₁ p₂) :
    (∀ v ∈ Icc (0 : ℝ) 1,
      catalystHamiltonian k₁ k₂ k₃ a b u p₁ p₂ ≤ catalystHamiltonian k₁ k₂ k₃ a b v p₁ p₂) ↔
      u = 0 :=
  ⟨fun h ↦ by have h0 := h 0 ⟨le_rfl, zero_le_one⟩
              simp only [catalystHamiltonian_eq_switchingFn] at h0; nlinarith [hu.1],
   fun hu0 _ hv ↦ by simp only [hu0, catalystHamiltonian_eq_switchingFn]; nlinarith [hv.1]⟩
/-- **Singular regime (`S = 0`):** `catalystHamiltonian` is independent of `u`. -/
theorem catalystHamiltonian_eq_of_switchingFn_eq_zero {k₁ k₂ k₃ a b p₁ p₂ : ℝ}
    (hS : catalystSwitchingFn k₁ k₂ k₃ a b p₁ p₂ = 0) (u : ℝ) :
    catalystHamiltonian k₁ k₂ k₃ a b u p₁ p₂ = -(p₂ * k₃ * b) := by
  rw [catalystHamiltonian_eq_switchingFn, hS, zero_mul, zero_sub]

/-- Box-level Pontryagin minimality characterization on `boxSet (fun _ _ ↦ 0) (fun _ _ ↦ 1)`. -/
theorem forall_mem_boxSet_catalystDynamics_le_iff {k₁ k₂ k₃ t : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {u : Fin 1 → ℝ}
    (hu : u ∈ boxSet (fun _ (_ : Fin 1) ↦ (0 : ℝ)) (fun _ _ ↦ 1) t) :
    (∀ v ∈ boxSet (fun _ (_ : Fin 1) ↦ (0 : ℝ)) (fun _ _ ↦ 1) t,
      mayerHamiltonian (catalystDynamics k₁ k₂ k₃) x u p ≤
        mayerHamiltonian (catalystDynamics k₁ k₂ k₃) x v p) ↔
      (0 < catalystSwitchingFn k₁ k₂ k₃ (x 0) (x 1)
          (p (EuclideanSpace.single 0 1)) (p (EuclideanSpace.single 1 1)) → u 0 = 0) ∧
        (catalystSwitchingFn k₁ k₂ k₃ (x 0) (x 1)
          (p (EuclideanSpace.single 0 1)) (p (EuclideanSpace.single 1 1)) < 0 → u 0 = 1) := by
  rw [funext₂ (catalystDynamics_eq_drift_add_inputMap k₁ k₂ k₃),
    forall_mem_boxSet_mayerHamiltonian_le_iff (fun z ↦ !₂[(0 : ℝ), -(k₃ * z 1)])
      (catalystInputMap k₁ k₂ k₃) (fun _ _ ↦ 0) (fun _ _ ↦ 1) hu]
  exact ⟨fun h ↦ by simpa only [switchingCoord_catalystInputMap] using h 0,
    fun h i ↦ Fin.eq_zero i ▸ by simpa only [switchingCoord_catalystInputMap] using h⟩

/-- Coordinate extraction of the backward costate system from `IsMayerCostateSol`. -/
theorem isMayerCostateSol_catalyst_coords {T k₁ k₂ k₃ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → Fin 1 → ℝ}
    {p : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)}
    (hp : IsMayerCostateSol T catalystCost (catalystDynamics k₁ k₂ k₃) x u p) :
    p T (EuclideanSpace.single 0 1) = 1 ∧ p T (EuclideanSpace.single 1 1) = 1 ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt (fun τ ↦ p τ (EuclideanSpace.single 0 1))
          (-(p t (EuclideanSpace.single 1 1) - p t (EuclideanSpace.single 0 1)) * k₁ * u t 0) t ∧
        HasDerivAt (fun τ ↦ p τ (EuclideanSpace.single 1 1))
          ((p t (EuclideanSpace.single 1 1) - p t (EuclideanSpace.single 0 1)) * k₂ * u t 0 +
            k₃ * (1 - u t 0) * p t (EuclideanSpace.single 1 1)) t := by
  have hT := hp.terminal_eq.trans (fderiv_catalystCost (x T))
  refine ⟨by simpa [EuclideanSpace.single, PiLp.single_apply] using
      DFunLike.congr_fun hT (EuclideanSpace.single 0 1),
    by simpa [EuclideanSpace.single, PiLp.single_apply] using
      DFunLike.congr_fun hT (EuclideanSpace.single 1 1), ?_⟩
  filter_upwards [hp.ae_hasDerivAt] with t hpt
  rw [show (fun z ↦ catalystDynamics k₁ k₂ k₃ z (u t)) = ⇑(catalystStateLin k₁ k₂ k₃ (u t 0)) from
    funext fun z ↦ catalystDynamics_eq_stateLin k₁ k₂ k₃ z (u t),
    (catalystStateLin k₁ k₂ k₃ (u t 0)).hasFDerivAt.fderiv] at hpt
  have coord (i : Fin 2) : HasDerivAt (fun τ ↦ p τ (EuclideanSpace.single i 1))
      (-(p t (catalystDynamics k₁ k₂ k₃ (EuclideanSpace.single i 1) (u t)))) t := by
    refine ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp_hasDerivAt
      t hpt).congr_deriv ?_
    simp only [ContinuousLinearMap.apply_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ← catalystDynamics_eq_stateLin]
  refine ⟨(coord 0).congr_deriv ?_, (coord 1).congr_deriv ?_⟩
  · rw [clm_apply_euclidean2]; simp only [catalystDynamics_zero, catalystDynamics_one,
      EuclideanSpace.single, PiLp.single_apply, ite_true, show (1 : Fin 2) ≠ 0 by decide,
      ite_false]; ring
  · rw [clm_apply_euclidean2]; simp only [catalystDynamics_zero, catalystDynamics_one,
      EuclideanSpace.single, PiLp.single_apply, ite_true, show (0 : Fin 2) ≠ 1 by decide,
      ite_false]; ring

end ProblemData

/-! ### Switching function trajectory derivatives and state-costate singular feedback law -/

section SwitchingDerivatives

/-- **First switching derivative:** `S'(t) = k₃ (k₁ a(t) p₂(t) - k₂ b(t) p₁(t))`. -/
theorem hasDerivAt_catalystSwitchingFn {k₁ k₂ k₃ u t : ℝ} {a b p₁ p₂ : ℝ → ℝ}
    (ha : HasDerivAt a (-u * (k₁ * a t - k₂ * b t)) t)
    (hb : HasDerivAt b (u * (k₁ * a t - k₂ * b t) - (1 - u) * k₃ * b t) t)
    (hp₁ : HasDerivAt p₁ (-(p₂ t - p₁ t) * k₁ * u) t)
    (hp₂ : HasDerivAt p₂ ((p₂ t - p₁ t) * k₂ * u + k₃ * (1 - u) * p₂ t) t) :
    HasDerivAt (fun τ ↦ catalystSwitchingFn k₁ k₂ k₃ (a τ) (b τ) (p₁ τ) (p₂ τ))
      (k₃ * (k₁ * a t * p₂ t - k₂ * b t * p₁ t)) t :=
  (((hp₂.sub hp₁).mul ((ha.const_mul k₁).sub (hb.const_mul k₂))).add
    ((hp₂.const_mul k₃).mul hb)).congr_deriv (by dsimp only [Pi.sub_apply]; ring)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [catalystSwitchingFn_apply])

/-- **Second switching derivative:** differentiating `S'` exposes the control `u`. -/
theorem hasDerivAt_catalystSwitchingFn_deriv {k₁ k₂ k₃ u t : ℝ} {a b p₁ p₂ : ℝ → ℝ}
    (ha : HasDerivAt a (-u * (k₁ * a t - k₂ * b t)) t)
    (hb : HasDerivAt b (u * (k₁ * a t - k₂ * b t) - (1 - u) * k₃ * b t) t)
    (hp₁ : HasDerivAt p₁ (-(p₂ t - p₁ t) * k₁ * u) t)
    (hp₂ : HasDerivAt p₂ ((p₂ t - p₁ t) * k₂ * u + k₃ * (1 - u) * p₂ t) t) :
    HasDerivAt (fun τ ↦ k₃ * (k₁ * a τ * p₂ τ - k₂ * b τ * p₁ τ))
      (k₃ * (u * p₁ t * (k₂ * b t * (k₂ - k₃ - k₁) - 2 * k₁ * k₂ * a t) +
        u * p₂ t * (k₁ * a t * (k₂ - k₃ - k₁) + 2 * k₁ * k₂ * b t) +
        k₃ * (k₁ * p₂ t * a t + k₂ * p₁ t * b t))) t :=
  ((((ha.const_mul k₁).mul hp₂).sub ((hb.const_mul k₂).mul hp₁)).const_mul k₃).congr_deriv (by ring)

private abbrev catalystCase2Denom (k₁ k₂ k₃ a b p₁ p₂ : ℝ) : ℝ :=
  p₁ * (k₂ * b * (k₂ - k₃ - k₁) - 2 * k₁ * k₂ * a) +
    p₂ * (k₁ * a * (k₂ - k₃ - k₁) + 2 * k₁ * k₂ * b)

/-- **State-costate singular feedback control** obtained by solving `S''(t) = 0` for `u`. -/
noncomputable def catalystCase2SingularControl (k₁ k₂ k₃ a b p₁ p₂ : ℝ) : ℝ :=
  (-k₃ * (k₁ * a * p₂ + k₂ * b * p₁)) / catalystCase2Denom k₁ k₂ k₃ a b p₁ p₂
theorem catalystCase2SingularControl_def : catalystCase2SingularControl = fun k₁ k₂ k₃ a b p₁ p₂ ↦
    (-k₃ * (k₁ * a * p₂ + k₂ * b * p₁)) / (p₁ * (k₂ * b * (k₂ - k₃ - k₁) - 2 * k₁ * k₂ * a) +
      p₂ * (k₁ * a * (k₂ - k₃ - k₁) + 2 * k₁ * k₂ * b)) := by rfl
@[simp, grind =] theorem catalystCase2SingularControl_apply (k₁ k₂ k₃ a b p₁ p₂ : ℝ) :
    catalystCase2SingularControl k₁ k₂ k₃ a b p₁ p₂ = (-k₃ * (k₁ * a * p₂ + k₂ * b * p₁)) /
      (p₁ * (k₂ * b * (k₂ - k₃ - k₁) - 2 * k₁ * k₂ * a) +
        p₂ * (k₁ * a * (k₂ - k₃ - k₁) + 2 * k₁ * k₂ * b)) := by rfl

/-- Solving `S''(t) = 0` for `u` yields `catalystCase2SingularControl` when `k₃ ≠ 0` and `D ≠ 0`. -/
theorem catalystSwitchingFn_secondDeriv_eq_zero_iff {k₁ k₂ k₃ a b p₁ p₂ u : ℝ} (hk₃ : k₃ ≠ 0)
    (hD : p₁ * (k₂ * b * (k₂ - k₃ - k₁) - 2 * k₁ * k₂ * a) +
      p₂ * (k₁ * a * (k₂ - k₃ - k₁) + 2 * k₁ * k₂ * b) ≠ 0) :
    k₃ * (u * p₁ * (k₂ * b * (k₂ - k₃ - k₁) - 2 * k₁ * k₂ * a) +
        u * p₂ * (k₁ * a * (k₂ - k₃ - k₁) + 2 * k₁ * k₂ * b) +
        k₃ * (k₁ * p₂ * a + k₂ * p₁ * b)) = 0 ↔
      u = catalystCase2SingularControl k₁ k₂ k₃ a b p₁ p₂ := by
  let D := catalystCase2Denom k₁ k₂ k₃ a b p₁ p₂
  have hlin : u * p₁ * (k₂ * b * (k₂ - k₃ - k₁) - 2 * k₁ * k₂ * a) +
      u * p₂ * (k₁ * a * (k₂ - k₃ - k₁) + 2 * k₁ * k₂ * b) +
      k₃ * (k₁ * p₂ * a + k₂ * p₁ * b) = u * D + k₃ * (k₁ * a * p₂ + k₂ * b * p₁) := by
    dsimp only [D, catalystCase2Denom]; ring
  rw [hlin, mul_eq_zero, or_iff_right hk₃, catalystCase2SingularControl_apply]
  change u * D + k₃ * (k₁ * a * p₂ + k₂ * b * p₁) = 0 ↔ u = (-k₃ * (k₁ * a * p₂ + k₂ * b * p₁)) / D
  rw [eq_div_iff hD]; constructor <;> intro h <;> linarith

/-- **Singular-interval vanishing:** `S = 0` on `[σ, τ]` forces `S' = 0` and the singular law. -/
theorem catalyst_singularArc_relations {k₁ k₂ k₃ σ τ : ℝ} {a b p₁ p₂ u : ℝ → ℝ}
    (hS : ∀ s ∈ Icc σ τ, catalystSwitchingFn k₁ k₂ k₃ (a s) (b s) (p₁ s) (p₂ s) = 0)
    (hode : ∀ s ∈ Ioo σ τ, HasDerivAt a (-u s * (k₁ * a s - k₂ * b s)) s ∧
      HasDerivAt b (u s * (k₁ * a s - k₂ * b s) - (1 - u s) * k₃ * b s) s ∧
      HasDerivAt p₁ (-(p₂ s - p₁ s) * k₁ * u s) s ∧
      HasDerivAt p₂ ((p₂ s - p₁ s) * k₂ * u s + k₃ * (1 - u s) * p₂ s) s)
    {t : ℝ} (ht : t ∈ Ioo σ τ) (hk₃ : k₃ ≠ 0)
    (hD : p₁ t * (k₂ * b t * (k₂ - k₃ - k₁) - 2 * k₁ * k₂ * a t) +
      p₂ t * (k₁ * a t * (k₂ - k₃ - k₁) + 2 * k₁ * k₂ * b t) ≠ 0) :
    catalystSwitchingFn k₁ k₂ k₃ (a t) (b t) (p₁ t) (p₂ t) = 0 ∧
      k₃ * (k₁ * a t * p₂ t - k₂ * b t * p₁ t) = 0 ∧
      u t = catalystCase2SingularControl k₁ k₂ k₃ (a t) (b t) (p₁ t) (p₂ t) := by
  have hS1 : ∀ s ∈ Ioo σ τ, k₃ * (k₁ * a s * p₂ s - k₂ * b s * p₁ s) = 0 := fun s hs ↦ by
    obtain ⟨ha_s, hb_s, hp1_s, hp2_s⟩ := hode s hs
    exact (hasDerivAt_catalystSwitchingFn ha_s hb_s hp1_s hp2_s).unique
      (hasDerivAt_and_iteratedDeriv_eq_zero_of_eq_zero_on_Icc hS hs).1
  have hd_S1 : HasDerivAt (fun s ↦ k₃ * (k₁ * a s * p₂ s - k₂ * b s * p₁ s)) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hS1 s hs)
  obtain ⟨ha_t, hb_t, hp1_t, hp2_t⟩ := hode t ht
  exact ⟨hS t (Ioo_subset_Icc_self ht), hS1 t ht,
    (catalystSwitchingFn_secondDeriv_eq_zero_iff hk₃ hD).mp
      ((hasDerivAt_catalystSwitchingFn_deriv ha_t hb_t hp1_t hp2_t).unique hd_S1)⟩

end SwitchingDerivatives

/-! ### Jackson's constant singular control -/

section JacksonSingularControl

/-- Dimensionless parameter `α = √(k₃ / k₂)`. -/
noncomputable def catalystAlpha (k₂ k₃ : ℝ) : ℝ := √(k₃ / k₂)
theorem catalystAlpha_def : catalystAlpha = fun k₂ k₃ : ℝ ↦ √(k₃ / k₂) := by rfl
@[simp, grind =] theorem catalystAlpha_apply (k₂ k₃ : ℝ) :
    catalystAlpha k₂ k₃ = √(k₃ / k₂) := by rfl
theorem catalystAlpha_pos {k₂ k₃ : ℝ} (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) : 0 < catalystAlpha k₂ k₃ :=
  Real.sqrt_pos.mpr (div_pos hk₃ hk₂)
theorem catalystAlpha_sq {k₂ k₃ : ℝ} (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    catalystAlpha k₂ k₃ ^ 2 = k₃ / k₂ := Real.sq_sqrt (div_nonneg hk₃.le hk₂.le)

/-- Dimensionless parameter `β = k₁ / k₂`. -/
noncomputable def catalystBeta (k₁ k₂ : ℝ) : ℝ := k₁ / k₂
theorem catalystBeta_def : catalystBeta = fun k₁ k₂ : ℝ ↦ k₁ / k₂ := by rfl
@[simp, grind =] theorem catalystBeta_apply (k₁ k₂ : ℝ) : catalystBeta k₁ k₂ = k₁ / k₂ := by rfl
theorem catalystBeta_pos {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) : 0 < catalystBeta k₁ k₂ :=
  div_pos hk₁ hk₂

/-- **Jackson's constant singular control `u_sing = α (1 + α) / (β + (1 + α)²)`.** -/
noncomputable def catalystConstantSingularControl (k₁ k₂ k₃ : ℝ) : ℝ :=
  catalystAlpha k₂ k₃ * (1 + catalystAlpha k₂ k₃) /
    (catalystBeta k₁ k₂ + (1 + catalystAlpha k₂ k₃) ^ 2)
theorem catalystConstantSingularControl_def : catalystConstantSingularControl = fun k₁ k₂ k₃ : ℝ ↦
    catalystAlpha k₂ k₃ * (1 + catalystAlpha k₂ k₃) /
      (catalystBeta k₁ k₂ + (1 + catalystAlpha k₂ k₃) ^ 2) := by rfl
@[simp, grind =] theorem catalystConstantSingularControl_apply (k₁ k₂ k₃ : ℝ) :
    catalystConstantSingularControl k₁ k₂ k₃ =
      √(k₃ / k₂) * (1 + √(k₃ / k₂)) / (k₁ / k₂ + (1 + √(k₃ / k₂)) ^ 2) := by rfl
theorem catalystConstantSingularControl_mem_Ioo {k₁ k₂ k₃ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    catalystConstantSingularControl k₁ k₂ k₃ ∈ Ioo 0 1 := by
  have hα := catalystAlpha_pos hk₂ hk₃; have hβ := catalystBeta_pos hk₁ hk₂
  rw [catalystConstantSingularControl_def]; dsimp only; rw [mem_Ioo]
  have hden : 0 < catalystBeta k₁ k₂ + (1 + catalystAlpha k₂ k₃) ^ 2 := by positivity
  exact ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr (by nlinarith)⟩

/-- **Costate elimination:** `S = 0` and `S' = 0` imply `(k₁ a / (k₂ b) - 1)² = k₃ / k₂`. -/
theorem catalyst_singular_ratio_sq {k₁ k₂ k₃ a b p₁ p₂ : ℝ}
    (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hb : 0 < b) (hp_ne : (p₁, p₂) ≠ (0, 0))
    (hS : catalystSwitchingFn k₁ k₂ k₃ a b p₁ p₂ = 0)
    (hS' : k₃ * (k₁ * a * p₂ - k₂ * b * p₁) = 0) :
    (k₁ * a / (k₂ * b) - 1) ^ 2 = k₃ / k₂ := by
  have hrel := sub_eq_zero.mp ((mul_eq_zero.mp hS').resolve_left hk₃.ne')
  have hp₂_ne : p₂ ≠ 0 := fun hp2 ↦ hp_ne <| Prod.ext
    (by exact (mul_eq_zero.mp (show k₂ * b * p₁ = 0 by rw [← hrel, hp2, mul_zero])).resolve_left
          (mul_pos hk₂ hb).ne') hp2
  rw [catalystSwitchingFn_apply] at hS
  have hquad : p₂ * (-(k₁ * a - k₂ * b) ^ 2 + k₃ * k₂ * b ^ 2) = 0 := by
    linear_combination k₂ * b * hS - (k₁ * a - k₂ * b) * hrel
  have hsq : (k₁ * a - k₂ * b) ^ 2 = k₃ * k₂ * b ^ 2 := by
    linarith [(mul_eq_zero.mp hquad).resolve_left hp₂_ne]
  rw [show k₁ * a / (k₂ * b) - 1 = (k₁ * a - k₂ * b) / (k₂ * b) by field_simp [hk₂.ne', hb.ne'],
    div_pow, hsq]; field_simp [hk₂.ne', hb.ne']

/-- **Singular manifold branch (`0 < p₂ < p₁`):** `k₁ a = (1 + α) k₂ b` and `p₁ = (1 + α) p₂`. -/
theorem catalyst_singular_manifold_branch {k₁ k₂ k₃ a b p₁ p₂ : ℝ}
    (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hb : 0 < b) (hp₂ : 0 < p₂) (hpp : p₂ < p₁)
    (hS : catalystSwitchingFn k₁ k₂ k₃ a b p₁ p₂ = 0)
    (hS' : k₃ * (k₁ * a * p₂ - k₂ * b * p₁) = 0) :
    k₁ * a = (1 + catalystAlpha k₂ k₃) * (k₂ * b) ∧ p₁ = (1 + catalystAlpha k₂ k₃) * p₂ := by
  have hsq := catalyst_singular_ratio_sq hk₂ hk₃ hb (fun h ↦ hp₂.ne' (Prod.mk.inj h).2) hS hS'
  have hα_pos := catalystAlpha_pos hk₂ hk₃; rw [← catalystAlpha_sq hk₂ hk₃] at hsq
  have hrel := sub_eq_zero.mp ((mul_eq_zero.mp hS').resolve_left hk₃.ne')
  have hkb : 0 < k₂ * b := mul_pos hk₂ hb
  have hrat_gt : 0 < k₁ * a / (k₂ * b) - 1 := by rw [sub_pos, one_lt_div hkb]; nlinarith
  have hfac : (k₁ * a / (k₂ * b) - 1 - catalystAlpha k₂ k₃) *
      (k₁ * a / (k₂ * b) - 1 + catalystAlpha k₂ k₃) = 0 := by linarith [hsq]
  have hrat_eq : k₁ * a / (k₂ * b) - 1 = catalystAlpha k₂ k₃ := by
    rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith
  have ha_eq : k₁ * a = (1 + catalystAlpha k₂ k₃) * (k₂ * b) := by
    have h := congrArg (· * (k₂ * b)) hrat_eq
    rw [sub_mul, div_mul_cancel₀ _ hkb.ne', one_mul] at h; linarith
  exact ⟨ha_eq, mul_left_cancel₀ hkb.ne' (by linear_combination -hrel + p₂ * ha_eq)⟩

/-- Converse verification: on `k₁ a = (1 + α) k₂ b` and `p₁ = (1 + α) p₂`, `S = 0` and `S' = 0`. -/
theorem catalystSwitchingFn_and_deriv_eq_zero_of_branch {k₁ k₂ k₃ a b p₁ p₂ : ℝ}
    (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (ha_eq : k₁ * a = (1 + catalystAlpha k₂ k₃) * (k₂ * b))
    (hp_eq : p₁ = (1 + catalystAlpha k₂ k₃) * p₂) :
    catalystSwitchingFn k₁ k₂ k₃ a b p₁ p₂ = 0 ∧ k₃ * (k₁ * a * p₂ - k₂ * b * p₁) = 0 := by
  have hk₃_eq : k₃ = catalystAlpha k₂ k₃ ^ 2 * k₂ := by
    rw [catalystAlpha_sq hk₂ hk₃, div_mul_cancel₀ _ hk₂.ne']
  generalize catalystAlpha k₂ k₃ = α at ha_eq hp_eq hk₃_eq
  exact ⟨by rw [catalystSwitchingFn_apply, ha_eq, hp_eq, hk₃_eq]; ring, by rw [ha_eq, hp_eq]; ring⟩

/-- **Full algebraic derivation of Jackson's constant singular control:** `0 < p₂ < p₁`, `S = 0`,
and `S' = 0` force `a > 0`, negative denominator, and `catalystConstantSingularControl`. -/
theorem catalystCase2SingularControl_eq_constant_of_singular {k₁ k₂ k₃ a b p₁ p₂ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hb : 0 < b)
    (hp₂ : 0 < p₂) (hpp : p₂ < p₁) (hS : catalystSwitchingFn k₁ k₂ k₃ a b p₁ p₂ = 0)
    (hS' : k₃ * (k₁ * a * p₂ - k₂ * b * p₁) = 0) :
    0 < a ∧ p₁ * (k₂ * b * (k₂ - k₃ - k₁) - 2 * k₁ * k₂ * a) +
        p₂ * (k₁ * a * (k₂ - k₃ - k₁) + 2 * k₁ * k₂ * b) < 0 ∧
      catalystCase2SingularControl k₁ k₂ k₃ a b p₁ p₂ =
        catalystConstantSingularControl k₁ k₂ k₃ := by
  obtain ⟨ha_eq, hp_eq⟩ := catalyst_singular_manifold_branch hk₂ hk₃ hb hp₂ hpp hS hS'
  have hα := catalystAlpha_pos hk₂ hk₃; have hβ := catalystBeta_pos hk₁ hk₂
  have ha_pos : 0 < a := pos_of_mul_pos_right (ha_eq.symm ▸ by positivity) hk₁.le
  have hk₃_eq : k₃ = catalystAlpha k₂ k₃ ^ 2 * k₂ := by
    rw [catalystAlpha_sq hk₂ hk₃, div_mul_cancel₀ _ hk₂.ne']
  have hk₁_eq : k₁ = catalystBeta k₁ k₂ * k₂ := by
    rw [catalystBeta_apply, div_mul_cancel₀ _ hk₂.ne']
  change 0 < a ∧ catalystCase2Denom k₁ k₂ k₃ a b p₁ p₂ < 0 ∧
    (-k₃ * (k₁ * a * p₂ + k₂ * b * p₁)) / catalystCase2Denom k₁ k₂ k₃ a b p₁ p₂ = _
  rw [catalystConstantSingularControl_def]; dsimp only
  generalize catalystAlpha k₂ k₃ = α at hα ha_eq hp_eq hk₃_eq ⊢
  generalize catalystBeta k₁ k₂ = β at hβ hk₁_eq ⊢
  have hden : catalystCase2Denom k₁ k₂ k₃ a b p₁ p₂ =
      -(2 * k₂ ^ 2 * b * p₂ * α) * (β + (1 + α) ^ 2) := by
    dsimp only [catalystCase2Denom]
    rw [show 2 * k₁ * k₂ * a = 2 * k₂ * (k₁ * a) by ring, ha_eq, hp_eq, hk₃_eq, hk₁_eq]; ring
  have hnum : -k₃ * (k₁ * a * p₂ + k₂ * b * p₁) = -(2 * k₂ ^ 2 * b * p₂ * α) * (α * (1 + α)) := by
    rw [ha_eq, hp_eq, hk₃_eq]; ring
  refine ⟨ha_pos, by rw [hden, neg_mul]; exact neg_lt_zero.mpr (by positivity), ?_⟩
  rw [hnum, hden, mul_div_mul_left _ _ (neg_ne_zero.mpr (by positivity))]

end JacksonSingularControl

/-! ### Jackson's switching times `s₁`, `s₂`, ODE derivations, and state-only State Regularity -/

section SwitchingTimesAndSchedule

/-- **Jackson's first switching time `s₁`.** -/
noncomputable def catalystSwitch1 (k₁ k₂ k₃ : ℝ) : ℝ :=
  1 / (k₂ * (1 + catalystBeta k₁ k₂)) *
    Real.log ((1 + catalystAlpha k₂ k₃ + catalystBeta k₁ k₂) / catalystAlpha k₂ k₃)
theorem catalystSwitch1_def : catalystSwitch1 = fun k₁ k₂ k₃ : ℝ ↦
    1 / (k₂ * (1 + catalystBeta k₁ k₂)) *
      Real.log ((1 + catalystAlpha k₂ k₃ + catalystBeta k₁ k₂) / catalystAlpha k₂ k₃) := by rfl
@[simp, grind =] theorem catalystSwitch1_apply (k₁ k₂ k₃ : ℝ) : catalystSwitch1 k₁ k₂ k₃ =
    1 / (k₂ * (1 + k₁ / k₂)) * Real.log ((1 + √(k₃ / k₂) + k₁ / k₂) / √(k₃ / k₂)) := by rfl
theorem catalystSwitch1_pos {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    0 < catalystSwitch1 k₁ k₂ k₃ := by
  have hα := catalystAlpha_pos hk₂ hk₃; have hβ := catalystBeta_pos hk₁ hk₂
  rw [catalystSwitch1_def]; dsimp only
  exact mul_pos (div_pos one_pos (by positivity)) (Real.log_pos ((one_lt_div hα).mpr (by linarith)))
/-- **Jackson's second switching time `s₂ = T - k₃⁻¹ log (1 + α)`.** -/
noncomputable def catalystSwitch2 (k₂ k₃ T : ℝ) : ℝ :=
  T - k₃⁻¹ * Real.log (1 + catalystAlpha k₂ k₃)
theorem catalystSwitch2_def :
    catalystSwitch2 = fun k₂ k₃ T : ℝ ↦ T - k₃⁻¹ * Real.log (1 + catalystAlpha k₂ k₃) := by rfl
@[simp, grind =] theorem catalystSwitch2_apply (k₂ k₃ T : ℝ) :
    catalystSwitch2 k₂ k₃ T = T - k₃⁻¹ * Real.log (1 + √(k₃ / k₂)) := by rfl
theorem catalystSwitch2_lt_horizon {k₂ k₃ T : ℝ} (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    catalystSwitch2 k₂ k₃ T < T := by
  have hα := catalystAlpha_pos hk₂ hk₃; rw [catalystSwitch2_def]; dsimp only; rw [sub_lt_self_iff]
  exact mul_pos (inv_pos.mpr hk₃) (Real.log_pos (by linarith))

/-- Closed-form 2D bang trajectory `(a_bang(t), b_bang(t))` (`u = 1`, `a(0) = 1, b(0) = 0`). -/
noncomputable def catalystBangState (k₁ k₂ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(k₂ + k₁ * Real.exp (-(k₁ + k₂) * t)) / (k₁ + k₂),
    k₁ * (1 - Real.exp (-(k₁ + k₂) * t)) / (k₁ + k₂)]
theorem catalystBangState_def : catalystBangState = fun k₁ k₂ t : ℝ ↦
    !₂[(k₂ + k₁ * Real.exp (-(k₁ + k₂) * t)) / (k₁ + k₂),
      k₁ * (1 - Real.exp (-(k₁ + k₂) * t)) / (k₁ + k₂)] := by rfl
@[simp, grind =] theorem catalystBangState_zero_coord (k₁ k₂ t : ℝ) :
    catalystBangState k₁ k₂ t 0 = (k₂ + k₁ * Real.exp (-(k₁ + k₂) * t)) / (k₁ + k₂) := by
  simp [catalystBangState_def]
@[simp, grind =] theorem catalystBangState_one_coord (k₁ k₂ t : ℝ) :
    catalystBangState k₁ k₂ t 1 = k₁ * (1 - Real.exp (-(k₁ + k₂) * t)) / (k₁ + k₂) := by
  simp [catalystBangState_def]
theorem catalystBangState_solves_ode {k₁ k₂ : ℝ} (hk : k₁ + k₂ ≠ 0) (k₃ t : ℝ) :
    catalystBangState k₁ k₂ 0 = catalystInit ∧ HasDerivAt (catalystBangState k₁ k₂)
      (catalystDynamics k₁ k₂ k₃ (catalystBangState k₁ k₂ t) (fun _ ↦ 1)) t := by
  refine ⟨by ext i; refine Fin.cases ?_ (fun j ↦ Fin.eq_zero j ▸ ?_) i
             · simp only [catalystBangState_zero_coord, mul_zero, Real.exp_zero, mul_one,
                 catalystInit_apply, ite_true]; field_simp; ring
             · simp [show (1 : Fin 2) ≠ 0 by decide], ?_⟩
  let x := catalystBangState k₁ k₂ t
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-(k₁ + k₂) * τ))
      (-(k₁ + k₂) * Real.exp (-(k₁ + k₂) * t)) t := by
    simpa only [mul_one, mul_comm (Real.exp _)] using
      ((hasDerivAt_id' t).const_mul (-(k₁ + k₂))).exp
  have hdA := (((hexp.const_mul k₁).const_add k₂).div_const (k₁ + k₂)).congr_deriv
    (show k₁ * (-(k₁ + k₂) * Real.exp (-(k₁ + k₂) * t)) / (k₁ + k₂) =
        -(1 * (k₁ * x 0 - k₂ * x 1)) by
      dsimp only [x]; rw [catalystBangState_zero_coord, catalystBangState_one_coord]
      field_simp [hk]; ring)
  have hdB := (((hexp.const_sub 1).const_mul k₁).div_const (k₁ + k₂)).congr_deriv
    (show k₁ * -(-(k₁ + k₂) * Real.exp (-(k₁ + k₂) * t)) / (k₁ + k₂) =
        1 * (k₁ * x 0 - k₂ * x 1) - (1 - 1) * k₃ * x 1 by
      dsimp only [x]; rw [catalystBangState_zero_coord, catalystBangState_one_coord]
      field_simp [hk]; ring)
  have hvec := (hdA.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (hdB.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have hval : (-(1 * (k₁ * x 0 - k₂ * x 1))) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (1 * (k₁ * x 0 - k₂ * x 1) - (1 - 1) * k₃ * x 1) • EuclideanSpace.single (1 : Fin 2) 1 =
      catalystDynamics k₁ k₂ k₃ x (fun _ ↦ 1) := by
    rw [euclidean2_decomp (catalystDynamics k₁ k₂ k₃ x (fun _ ↦ 1))]; simp
  refine (hval ▸ hvec).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
  ext i; refine Fin.cases ?_ (fun j ↦ Fin.eq_zero j ▸ ?_) i <;> simp [EuclideanSpace.single]
theorem catalystBangState_pos {k₁ k₂ t : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (ht : 0 < t) :
    0 < catalystBangState k₁ k₂ t 0 ∧ 0 < catalystBangState k₁ k₂ t 1 := by
  have hexp_lt : Real.exp (-(k₁ + k₂) * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  rw [catalystBangState_zero_coord, catalystBangState_one_coord]
  exact ⟨div_pos (by positivity) (by positivity),
    div_pos (mul_pos hk₁ (sub_pos.mpr hexp_lt)) (by positivity)⟩

/-- **Exact ODE derivation of `s₁`:** `catalystBangState k₁ k₂ t` hits `k₁ a = (1 + α) k₂ b`
uniquely at `t = catalystSwitch1 k₁ k₂ k₃`. -/
theorem catalystBang_hits_singular_iff {k₁ k₂ k₃ t : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    k₁ * catalystBangState k₁ k₂ t 0 =
        (1 + catalystAlpha k₂ k₃) * (k₂ * catalystBangState k₁ k₂ t 1) ↔
      t = catalystSwitch1 k₁ k₂ k₃ := by
  have hα := catalystAlpha_pos hk₂ hk₃; have hβ := catalystBeta_pos hk₁ hk₂
  have hk_sum : 0 < k₁ + k₂ := add_pos hk₁ hk₂
  have hk_beta : k₂ * (1 + catalystBeta k₁ k₂) = k₁ + k₂ := by
    rw [catalystBeta_apply]; field_simp [hk₂.ne']; ring
  have hk₁_eq : k₁ = catalystBeta k₁ k₂ * k₂ := by
    rw [catalystBeta_apply, div_mul_cancel₀ _ hk₂.ne']
  rw [catalystBangState_zero_coord, catalystBangState_one_coord, catalystSwitch1_def]; dsimp only
  rw [hk_beta]
  generalize catalystAlpha k₂ k₃ = α at hα ⊢; generalize catalystBeta k₁ k₂ = β at hβ hk₁_eq ⊢
  have hnum_iff : k₁ * ((k₂ + k₁ * Real.exp (-(k₁ + k₂) * t)) / (k₁ + k₂)) =
      (1 + α) * (k₂ * (k₁ * (1 - Real.exp (-(k₁ + k₂) * t)) / (k₁ + k₂))) ↔
      Real.exp (-(k₁ + k₂) * t) * (1 + α + β) = α := by
    generalize Real.exp (-(k₁ + k₂) * t) = E; field_simp [hk_sum.ne', hk₁.ne']
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [hk₁_eq]; linear_combination k₂ * h⟩
    rw [hk₁_eq] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show k₂ * (E * (1 + α + β) - α) = 0 by
      linear_combination h)).resolve_left hk₂.ne')
  rw [hnum_iff]
  have hsum_pos : 0 < 1 + α + β := by positivity
  have hrat_pos : 0 < (1 + α + β) / α := div_pos hsum_pos hα
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hexp_eq : Real.exp ((k₁ + k₂) * t) = (1 + α + β) / α := by
      rw [show -(k₁ + k₂) * t = -((k₁ + k₂) * t) by ring, Real.exp_neg] at h
      have hexp_ne : Real.exp ((k₁ + k₂) * t) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hexp_ne, hα.ne'] at h ⊢; linarith
    have hlog := congrArg Real.log hexp_eq
    rw [Real.log_exp] at hlog; field_simp [hk_sum.ne']; linarith
  · rw [h, show -(k₁ + k₂) * (1 / (k₁ + k₂) * Real.log ((1 + α + β) / α)) =
        -Real.log ((1 + α + β) / α) by field_simp [hk_sum.ne'],
      Real.exp_neg, Real.exp_log hrat_pos]; field_simp [hsum_pos.ne', hα.ne']

/-- Off-arc costates `(1, exp(k₃ (t - T)))` solve the backward costate ODEs with `u = 0`. -/
theorem catalystOff_solves_ode (k₁ k₂ k₃ T t : ℝ) :
    (fun _ : ℝ ↦ (1 : ℝ)) T = 1 ∧ (fun τ : ℝ ↦ Real.exp (k₃ * (τ - T))) T = 1 ∧
      HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) (-(Real.exp (k₃ * (t - T)) - 1) * k₁ * 0) t ∧
      HasDerivAt (fun τ : ℝ ↦ Real.exp (k₃ * (τ - T)))
        ((Real.exp (k₃ * (t - T)) - 1) * k₂ * 0 + k₃ * (1 - 0) * Real.exp (k₃ * (t - T))) t :=
  ⟨rfl, by simp, by simpa only [mul_zero] using hasDerivAt_const t (1 : ℝ),
    ((((hasDerivAt_id' t).sub_const T).const_mul k₃).exp).congr_deriv (by ring)⟩
/-- **Exact ODE derivation of `s₂`:** along the off-arc costate `(1, exp(k₃ (t - T)))` on `t ≤ T`,
`S(t) = 0` and `S'(t) = 0` hold iff `t = catalystSwitch2 k₂ k₃ T` and `k₁ a = (1 + α) k₂ b`. -/
theorem catalystOff_singular_exit_iff {k₁ k₂ k₃ T a b t : ℝ}
    (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hb : 0 < b) (ht : t ≤ T) :
    catalystSwitchingFn k₁ k₂ k₃ a b 1 (Real.exp (k₃ * (t - T))) = 0 ∧
        k₃ * (k₁ * a * Real.exp (k₃ * (t - T)) - k₂ * b * 1) = 0 ↔
      t = catalystSwitch2 k₂ k₃ T ∧ k₁ * a = (1 + catalystAlpha k₂ k₃) * (k₂ * b) := by
  let α := catalystAlpha k₂ k₃; have hα : 0 < α := catalystAlpha_pos hk₂ hk₃
  refine ⟨fun ⟨hS, hS'⟩ ↦ ?_, fun ⟨ht_eq, ha_eq⟩ ↦ ?_⟩
  · have hp2_lt : Real.exp (k₃ * (t - T)) < 1 :=
      (Real.exp_le_one_iff.mpr (by nlinarith)).lt_of_ne fun heq ↦ by
        rw [heq, catalystSwitchingFn_apply, sub_self, zero_mul, zero_add] at hS
        nlinarith [mul_pos hk₃ hb]
    obtain ⟨ha_eq, hp_eq⟩ :=
      catalyst_singular_manifold_branch hk₂ hk₃ hb (Real.exp_pos _) hp2_lt hS hS'
    have hexp : Real.exp (k₃ * (T - t)) = 1 + α := by
      rw [show k₃ * (t - T) = -(k₃ * (T - t)) by ring, Real.exp_neg] at hp_eq
      have hexp_ne : Real.exp (k₃ * (T - t)) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hexp_ne] at hp_eq; linarith
    have hlog := congrArg Real.log hexp; rw [Real.log_exp] at hlog
    refine ⟨?_, ha_eq⟩
    rw [catalystSwitch2_def]; change t = T - k₃⁻¹ * Real.log (1 + α)
    rw [← hlog]; field_simp [hk₃.ne']; ring
  · rw [ht_eq]
    have hp_eq : (1 : ℝ) = (1 + α) * Real.exp (k₃ * (catalystSwitch2 k₂ k₃ T - T)) := by
      rw [catalystSwitch2_def]; dsimp only
      rw [show k₃ * (T - k₃⁻¹ * Real.log (1 + α) - T) = -Real.log (1 + α) by
          field_simp [hk₃.ne']; ring,
        Real.exp_neg, Real.exp_log (by positivity), mul_inv_cancel₀ (by positivity)]
    exact catalystSwitchingFn_and_deriv_eq_zero_of_branch hk₂ hk₃ ha_eq hp_eq

/-- **Piecewise bang–singular–off optimal control.** -/
noncomputable def catalystOptimalControl (k₁ k₂ k₃ T t : ℝ) : ℝ :=
  if t < catalystSwitch1 k₁ k₂ k₃ then 1
  else if t < catalystSwitch2 k₂ k₃ T then catalystConstantSingularControl k₁ k₂ k₃ else 0
theorem catalystOptimalControl_def : catalystOptimalControl = fun k₁ k₂ k₃ T t : ℝ ↦
    if t < catalystSwitch1 k₁ k₂ k₃ then 1
    else if t < catalystSwitch2 k₂ k₃ T then catalystConstantSingularControl k₁ k₂ k₃ else 0 := by
  rfl
@[simp, grind =] theorem catalystOptimalControl_apply (k₁ k₂ k₃ T t : ℝ) :
    catalystOptimalControl k₁ k₂ k₃ T t = if t < catalystSwitch1 k₁ k₂ k₃ then 1
      else if t < catalystSwitch2 k₂ k₃ T then catalystConstantSingularControl k₁ k₂ k₃ else 0 := by
  rfl
theorem catalystOptimalControl_mem_Icc {k₁ k₂ k₃ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (T t : ℝ) :
    catalystOptimalControl k₁ k₂ k₃ T t ∈ Icc 0 1 := by
  rw [catalystOptimalControl_apply]; split_ifs
  exacts [⟨zero_le_one, le_rfl⟩,
    Ioo_subset_Icc_self (catalystConstantSingularControl_mem_Ioo hk₁ hk₂ hk₃),
    ⟨le_rfl, zero_le_one⟩]

/-- `![0, s₁, s₂, T]` is a valid `IsSwitchSchedule T` whenever `s₁ < s₂` and `0 < k₁, k₂, k₃`. -/
theorem isSwitchSchedule_catalyst {k₁ k₂ k₃ T : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    (h12 : catalystSwitch1 k₁ k₂ k₃ < catalystSwitch2 k₂ k₃ T) :
    IsSwitchSchedule T ![0, catalystSwitch1 k₁ k₂ k₃, catalystSwitch2 k₂ k₃ T, T] :=
  isSwitchSchedule_iff.mpr ⟨rfl, rfl, Fin.strictMono_iff_lt_succ.mpr fun
    | ⟨0, _⟩ => catalystSwitch1_pos hk₁ hk₂ hk₃ | ⟨1, _⟩ => h12
    | ⟨2, _⟩ => catalystSwitch2_lt_horizon (T := T) hk₂ hk₃ | ⟨_ + 3, hi⟩ => by omega⟩
/-- Concrete benchmark verification at `k₁ = 1, k₂ = 10, k₃ = 1, T = 1`: `0 < s₁ < s₂ < 1`. -/
theorem isSwitchSchedule_catalyst_benchmark :
    IsSwitchSchedule 1 ![0, catalystSwitch1 1 10 1, catalystSwitch2 10 1 1, 1] := by
  refine isSwitchSchedule_catalyst one_pos (by norm_num) one_pos ?_
  have hα_lo : (3 : ℝ) / 10 < catalystAlpha 10 1 := by
    rw [catalystAlpha_apply, Real.lt_sqrt (by norm_num)]; norm_num
  have hα_hi : catalystAlpha 10 1 < (1 : ℝ) / 2 := by
    rw [catalystAlpha_apply, Real.sqrt_lt' (by norm_num)]; norm_num
  have hs1 : catalystSwitch1 1 10 1 < 1 / 2 := by
    rw [catalystSwitch1_def]; dsimp only; rw [catalystBeta_apply]
    have hlog5 : Real.log 5 ≤ 5 / 2 := by
      rw [show (5 : ℝ) = 2 * (5 / 2) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num),
        Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 2 by norm_num)]
    have hlog_lt : Real.log ((1 + catalystAlpha 10 1 + 1 / 10) / catalystAlpha 10 1) < 5 / 2 :=
      (Real.log_lt_log (div_pos (by linarith) (by linarith)) ((div_lt_iff₀ (by linarith)).mpr
        (show 1 + catalystAlpha 10 1 + 1 / 10 < 5 * catalystAlpha 10 1 by linarith))).trans_le hlog5
    rw [show (1 : ℝ) / (10 * (1 + 1 / 10)) = 1 / 11 by norm_num]; linarith
  have hs2 : (1 : ℝ) / 2 < catalystSwitch2 10 1 1 := by
    rw [catalystSwitch2_def]; dsimp only; rw [inv_one, one_mul]
    have hlog_lt : Real.log (1 + catalystAlpha 10 1) < 1 / 2 := (Real.log_lt_log (by linarith)
      (show 1 + catalystAlpha 10 1 < 3 / 2 by linarith)).trans_le
        (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)])
    linarith
  linarith

private noncomputable def catalystCase1Control (k₁ k₂ k₃ : ℝ) :
    Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ → (Fin 1 → ℝ) :=
  ![fun _ _ _ ↦ 1, fun _ _ _ ↦ catalystConstantSingularControl k₁ k₂ k₃, fun _ _ _ ↦ 0]
/-- State-only 3-piece vector field `(u = 1, u = u_sing, u = 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def catalystCase1Field (k₁ k₂ k₃ : ℝ) :
    Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
  feedbackField (catalystDynamics k₁ k₂ k₃) (catalystCase1Control k₁ k₂ k₃)
theorem catalystCase1Field_def (k₁ k₂ k₃ : ℝ) : catalystCase1Field k₁ k₂ k₃ =
    feedbackField (catalystDynamics k₁ k₂ k₃)
      ![fun _ _ _ ↦ 1, fun _ _ _ ↦ catalystConstantSingularControl k₁ k₂ k₃, fun _ _ _ ↦ 0] := by
  rfl
@[simp, grind =] theorem catalystCase1Field_zero (k₁ k₂ k₃ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : catalystCase1Field k₁ k₂ k₃ 0 x t = catalystDynamics k₁ k₂ k₃ x (fun _ ↦ 1) := by
  rw [catalystCase1Field_def, feedbackField_apply]; rfl
@[simp, grind =] theorem catalystCase1Field_one (k₁ k₂ k₃ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : catalystCase1Field k₁ k₂ k₃ 1 x t =
      catalystDynamics k₁ k₂ k₃ x (fun _ ↦ catalystConstantSingularControl k₁ k₂ k₃) := by
  rw [catalystCase1Field_def, feedbackField_apply]; rfl
@[simp, grind =] theorem catalystCase1Field_two (k₁ k₂ k₃ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : catalystCase1Field k₁ k₂ k₃ 2 x t = catalystDynamics k₁ k₂ k₃ x (fun _ ↦ 0) := by
  rw [catalystCase1Field_def, feedbackField_apply]; rfl
private lemma catalystCase1Control_const (k₁ k₂ k₃ : ℝ) (j : Fin 3)
    (z : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) : catalystCase1Control k₁ k₂ k₃ j z τ 0 =
      (![1, catalystConstantSingularControl k₁ k₂ k₃, 0] : Fin 3 → ℝ) j :=
  match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl | ⟨_ + 3, hj⟩ => by omega
private lemma catalystCase1Field_eq_stateLin (k₁ k₂ k₃ : ℝ) (j : Fin 3)
    (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : catalystCase1Field k₁ k₂ k₃ j z t =
      catalystStateLin k₁ k₂ k₃ ((![1, catalystConstantSingularControl k₁ k₂ k₃, 0] :
        Fin 3 → ℝ) j) z := by
  dsimp only [catalystCase1Field]
  rw [feedbackField_apply, catalystDynamics_eq_stateLin, catalystCase1Control_const]

/-- **State-only State Regularity on `EuclideanSpace ℝ (Fin 2)`.** -/
theorem hasStateRegularity_catalystCase1Field {T : ℝ} {s : Fin 4 → ℝ} (hs : IsSwitchSchedule T s)
    (k₁ k₂ k₃ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    HasStateRegularity s (catalystCase1Field k₁ k₂ k₃) x := by
  refine hasStateRegularity_of_contDiff hs one_pos le_rfl (fun j q _ ↦ ?_) (fun j t _ ↦ ?_)
  · let L := (catalystStateLin k₁ k₂ k₃ ((![1, catalystConstantSingularControl k₁ k₂ k₃, 0] :
      Fin 3 → ℝ) j)).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
    rw [show (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ catalystCase1Field k₁ k₂ k₃ j p.1 p.2) = ⇑L
      from funext fun p ↦ catalystCase1Field_eq_stateLin k₁ k₂ k₃ j p.1 p.2]
    exact L.contDiff.contDiffAt
  · let L := catalystStateLin k₁ k₂ k₃
      ((![1, catalystConstantSingularControl k₁ k₂ k₃, 0] : Fin 3 → ℝ) j)
    have hfd : (fun χ ↦ fderiv ℝ (fun z ↦ catalystCase1Field k₁ k₂ k₃ j z t) χ) = fun _ ↦ L := by
      ext χ v i; rw [show (fun z ↦ catalystCase1Field k₁ k₂ k₃ j z t) = ⇑L from
        funext fun z ↦ catalystCase1Field_eq_stateLin k₁ k₂ k₃ j z t, L.hasFDerivAt.fderiv]
    rw [hfd, Real.toNNReal_zero]; exact (LipschitzWith.const _).lipschitzOnWith

/-- **Switch-point objective derivative instantiated on the Catalyst Mixing Problem.** -/
theorem hasDerivAt_cost_catalystCase1_perturbSwitch {T k₁ k₂ k₃ : ℝ} {s : Fin 4 → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {p : ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)}
    (hs : IsSwitchSchedule T s)
    (hx : IsSwitchedIVPSol s (catalystCase1Field k₁ k₂ k₃) catalystInit x)
    (hp : IsCase1CostateSol s catalystCost (catalystCase1Field k₁ k₂ k₃) x p) (i : Fin 2) :
    HasDerivAt (fun Δ ↦ catalystCost
      (switchedTrajectory (catalystCase1Field k₁ k₂ k₃) catalystInit (perturbSwitch s i Δ) T))
      ((((![1, catalystConstantSingularControl k₁ k₂ k₃, 0] : Fin 3 → ℝ) i.castSucc) -
          (![1, catalystConstantSingularControl k₁ k₂ k₃, 0] : Fin 3 → ℝ) i.succ) *
        catalystSwitchingFn k₁ k₂ k₃ (x (s i.castSucc.succ) 0) (x (s i.castSucc.succ) 1)
          (p (s i.castSucc.succ) (EuclideanSpace.single 0 1))
          (p (s i.castSucc.succ) (EuclideanSpace.single 1 1))) 0 := by
  refine (hasDerivAt_cost_perturbSwitch hs hx (hasStateRegularity_catalystCase1Field hs k₁ k₂ k₃ x)
    (hasFDerivAt_catalystCost (x T)).differentiableAt hp i).congr_deriv ?_
  dsimp only [catalystCase1Field]
  rw [switchedHamiltonian_feedbackField, switchedHamiltonian_feedbackField,
    mayerHamiltonian_catalystDynamics, mayerHamiltonian_catalystDynamics,
    catalystCase1Control_const, catalystCase1Control_const,
    catalystHamiltonian_eq_switchingFn, catalystHamiltonian_eq_switchingFn]; ring

end SwitchingTimesAndSchedule
end Papers.arxiv_2011_10022
