module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Relations among Open-loop
   Control Ability, Control Strategy Space and Closed-loop Performance for Linear Discrte-time
   Systems", arXiv:2004.05619 (v1), https://arxiv.org/abs/2004.05619v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_05619.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Numerical Examples (§4.1 Figure 1 and §6 Example 1)

This module formalizes the concrete numerical linear discrete-time (LDT) systems from Mingwang
Zhao, *"Relations among Open-loop Control Ability, Control Strategy Space and Closed-loop
Performance for Linear Discrte-time Systems"* (`arXiv:2004.05619v1`), under standard Lean axioms:

1. **§4.1 Figure 1 two-dimensional LDT system**: exact rational definition of `fig1System`,
   nonsingularity of its state transition matrix (`isUnit_det_fig1System`), and full state
   controllability (`isControllable_fig1System`).
2. **§6 Example 1 DC and AC motor models**: exact rational companion-form models `dcMotorSystem`
   and `acMotorSystem`, rated input/state bounds, expected operation bounds, nonsingularity, and
   controllability (proved via a general controllability criterion `isControllable_companion3` for
   three-dimensional companion-form systems).
3. **§6 Example 1, Part (1) rated-interval normalized models**: `dcMotorRated` and `acMotorRated`,
   preservation of nonsingularity and controllability, exact rational matrix entries, and
   entrywise agreement within `5 / 100000` (and hence `1 / 10000`) with the paper's four-decimal
   displayed matrices.
4. **§6 Example 1, Part (2) expecting-interval normalized models**: `dcMotorExpected` and
   `acMotorExpected`, preservation of nonsingularity and controllability, exact rational matrix
   entries, and entrywise agreement within `5 / 100000` (and hence `1 / 10000`) with the paper's
   four-decimal displayed matrices.
-/

public section

namespace Papers.arxiv_2004_05619

open Matrix

/-! ## §4.1 Figure 1 Two-Dimensional LDT System -/

/-- The two-dimensional single-input LDT system used to illustrate the narrow controllability
region in the Figure 1 example. -/
noncomputable def fig1System : LDTSystem (Fin 2) (Fin 1) where
  A := !![11616 / 10000, -5051 / 10000; -505 / 10000, 16162 / 10000]
  B := !![18182 / 10000; -8182 / 10000]

@[simp]
theorem fig1System_A :
    fig1System.A = !![11616 / 10000, -5051 / 10000; -505 / 10000, 16162 / 10000] := by rfl

@[simp]
theorem fig1System_B :
    fig1System.B = !![18182 / 10000; -8182 / 10000] := by rfl

/-- Exact determinant of the state transition matrix of `fig1System`. -/
theorem det_fig1System : fig1System.A.det = 185187037 / 100000000 := by
  rw [fig1System_A, Matrix.det_fin_two]
  norm_num

/-- The state transition matrix of `fig1System` is nonsingular. -/
theorem isUnit_det_fig1System : IsUnit fig1System.A.det := by
  rw [det_fig1System, isUnit_iff_ne_zero]
  norm_num

private lemma isControllable_fin2_fin1_of_det_ne_zero (sys : LDTSystem (Fin 2) (Fin 1))
    (hdet :
      ((sys.A ^ 0 * sys.B) *ᵥ ![1]) 0 * ((sys.A ^ 1 * sys.B) *ᵥ ![1]) 1 -
        ((sys.A ^ 0 * sys.B) *ᵥ ![1]) 1 * ((sys.A ^ 1 * sys.B) *ᵥ ![1]) 0 ≠ 0) :
    sys.IsControllable := by
  rw [LDTSystem.isControllable_iff, Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro x
  set v₀ : Fin 2 → ℝ := (sys.A ^ 0 * sys.B) *ᵥ ![1]
  set v₁ : Fin 2 → ℝ := (sys.A ^ 1 * sys.B) *ᵥ ![1]
  set d : ℝ := v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0
  have hd : d ≠ 0 := hdet
  have hv₀ : v₀ ∈ Matrix.reachableSubmodule sys.A sys.B :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule sys.A sys.B 0 ![1]
  have hv₁ : v₁ ∈ Matrix.reachableSubmodule sys.A sys.B :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule sys.A sys.B 1 ![1]
  let c₀ : ℝ := (v₁ 1 * x 0 - v₁ 0 * x 1) / d
  let c₁ : ℝ := (-v₀ 1 * x 0 + v₀ 0 * x 1) / d
  have hx : x = c₀ • v₀ + c₁ • v₁ := by
    ext i
    fin_cases i
    · change x 0 = c₀ * v₀ 0 + c₁ * v₁ 0
      dsimp only [c₀, c₁]
      field_simp [hd]
      dsimp only [d]
      ring
    · change x 1 = c₀ * v₀ 1 + c₁ * v₁ 1
      dsimp only [c₀, c₁]
      field_simp [hd]
      dsimp only [d]
      ring
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ c₀ hv₀) (Submodule.smul_mem _ c₁ hv₁)

/-- The Figure 1 two-dimensional LDT system is state controllable. -/
theorem isControllable_fig1System : fig1System.IsControllable := by
  apply isControllable_fin2_fin1_of_det_ne_zero
  simp only [pow_zero, pow_one, fig1System_A, fig1System_B, mulVec, dotProduct,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-! ## §6 Example 1: Companion-Form Motor Models -/

/-- A three-dimensional single-input LDT system in controllable companion form. -/
def companion3System (a₀ a₁ a₂ b : ℝ) : LDTSystem (Fin 3) (Fin 1) where
  A := !![0, 1, 0; 0, 0, 1; a₀, a₁, a₂]
  B := !![0; 0; b]

@[simp]
theorem companion3System_A (a₀ a₁ a₂ b : ℝ) :
    (companion3System a₀ a₁ a₂ b).A = !![0, 1, 0; 0, 0, 1; a₀, a₁, a₂] := by rfl

@[simp]
theorem companion3System_B (a₀ a₁ a₂ b : ℝ) :
    (companion3System a₀ a₁ a₂ b).B = !![0; 0; b] := by rfl

/-- The determinant of a three-dimensional companion state matrix equals its `(2, 0)` entry. -/
theorem det_companion3System (a₀ a₁ a₂ b : ℝ) :
    (companion3System a₀ a₁ a₂ b).A.det = a₀ := by
  simp [companion3System_A, Matrix.det_fin_three]

/-- A three-dimensional companion state matrix is nonsingular if its `(2, 0)` entry is nonzero. -/
theorem isUnit_det_companion3System {a₀ a₁ a₂ b : ℝ} (ha₀ : a₀ ≠ 0) :
    IsUnit (companion3System a₀ a₁ a₂ b).A.det := by
  rw [det_companion3System]
  exact isUnit_iff_ne_zero.mpr ha₀

/-- Any three-dimensional single-input companion-form system with nonzero bottom input entry
`b ≠ 0` is state controllable. -/
theorem isControllable_companion3 (a₀ a₁ a₂ : ℝ) {b : ℝ} (hb : b ≠ 0) :
    (companion3System a₀ a₁ a₂ b).IsControllable := by
  rw [LDTSystem.isControllable_iff, Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro x
  set sys := companion3System a₀ a₁ a₂ b
  set v₀ : Fin 3 → ℝ := (sys.A ^ 0 * sys.B) *ᵥ ![1]
  set v₁ : Fin 3 → ℝ := (sys.A ^ 1 * sys.B) *ᵥ ![1]
  set v₂ : Fin 3 → ℝ := (sys.A ^ 2 * sys.B) *ᵥ ![1]
  have hv₀_mem : v₀ ∈ Matrix.reachableSubmodule sys.A sys.B :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule sys.A sys.B 0 ![1]
  have hv₁_mem : v₁ ∈ Matrix.reachableSubmodule sys.A sys.B :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule sys.A sys.B 1 ![1]
  have hv₂_mem : v₂ ∈ Matrix.reachableSubmodule sys.A sys.B :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule sys.A sys.B 2 ![1]
  have hv₀ : v₀ = ![0, 0, b] := by
    ext i
    fin_cases i <;> simp [v₀, sys]
  have hv₁ : v₁ = ![0, b, a₂ * b] := by
    ext i
    fin_cases i <;> simp [v₁, sys]
  have hv₂ : v₂ = ![b, a₂ * b, (a₁ + a₂ ^ 2) * b] := by
    ext i
    fin_cases i <;> simp [v₂, sys, pow_two]
  let c₂ : ℝ := x 0 / b
  let c₁ : ℝ := (x 1 - a₂ * x 0) / b
  let c₀ : ℝ := (x 2 - a₂ * x 1 - a₁ * x 0) / b
  have hx : x = c₀ • v₀ + c₁ • v₁ + c₂ • v₂ := by
    rw [hv₀, hv₁, hv₂]
    ext i
    fin_cases i
    · change x 0 = c₀ * 0 + c₁ * 0 + c₂ * b
      dsimp only [c₀, c₁, c₂]
      field_simp [hb]
      ring
    · change x 1 = c₀ * 0 + c₁ * b + c₂ * (a₂ * b)
      dsimp only [c₀, c₁, c₂]
      field_simp [hb]
      ring
    · change x 2 = c₀ * b + c₁ * (a₂ * b) + c₂ * ((a₁ + a₂ ^ 2) * b)
      dsimp only [c₀, c₁, c₂]
      field_simp [hb]
      ring
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ c₀ hv₀_mem) (Submodule.smul_mem _ c₁ hv₁_mem))
    (Submodule.smul_mem _ c₂ hv₂_mem)

/-- The DC motor LDT system model $\Sigma_d(A_d, B_d)$ with excitation controller. -/
noncomputable def dcMotorSystem : LDTSystem (Fin 3) (Fin 1) :=
  companion3System (69527 / 100000) (-23565 / 10000) (2660 / 1000) (874 / 100)

@[simp]
theorem dcMotorSystem_A :
    dcMotorSystem.A =
      !![0, 1, 0; 0, 0, 1; 69527 / 100000, -23565 / 10000, 2660 / 1000] := by rfl

@[simp]
theorem dcMotorSystem_B :
    dcMotorSystem.B = !![0; 0; 874 / 100] := by rfl

/-- The AC motor LDT system model $\Sigma_a(A_a, B_a)$ with variable frequency controller. -/
noncomputable def acMotorSystem : LDTSystem (Fin 3) (Fin 1) :=
  companion3System (65711 / 100000) (-22691 / 10000) (2610 / 1000) (1917 / 100)

@[simp]
theorem acMotorSystem_A :
    acMotorSystem.A =
      !![0, 1, 0; 0, 0, 1; 65711 / 100000, -22691 / 10000, 2610 / 1000] := by rfl

@[simp]
theorem acMotorSystem_B :
    acMotorSystem.B = !![0; 0; 1917 / 100] := by rfl

/-- Rated input voltage bound $u_d^* = 24\mathrm{V}$ for the DC motor. -/
def dcRatedInput : ℝ := 24

/-- Rated state variable bounds $(i_d^*, y_d^*, \dot{y}_d^*) = (30, 200, 30)$ for the DC motor. -/
def dcRatedState : Fin 3 → ℝ := ![30, 200, 30]

/-- Rated input voltage bound $u_a^* = 12\mathrm{V}$ for the AC motor. -/
def acRatedInput : ℝ := 12

/-- Rated state variable bounds $(i_a^*, y_a^*, \dot{y}_a^*) = (30, 230, 35)$ for the AC motor. -/
def acRatedState : Fin 3 → ℝ := ![30, 230, 35]

/-- Expected operating interval state bounds $(30, 180, 30)$ shared by both motors. -/
def expectedStateBounds : Fin 3 → ℝ := ![30, 180, 30]

theorem dcRatedInput_def : dcRatedInput = 24 := by rfl

theorem dcRatedState_def : dcRatedState = ![30, 200, 30] := by rfl

theorem acRatedInput_def : acRatedInput = 12 := by rfl

theorem acRatedState_def : acRatedState = ![30, 230, 35] := by rfl

theorem expectedStateBounds_def : expectedStateBounds = ![30, 180, 30] := by rfl

private lemma dcRatedState_ne_zero : ∀ i : Fin 3, dcRatedState i ≠ 0 := by
  intro i; fin_cases i <;> norm_num [dcRatedState_def]

private lemma acRatedState_ne_zero : ∀ i : Fin 3, acRatedState i ≠ 0 := by
  intro i; fin_cases i <;> norm_num [acRatedState_def]

private lemma expectedStateBounds_ne_zero : ∀ i : Fin 3, expectedStateBounds i ≠ 0 := by
  intro i; fin_cases i <;> norm_num [expectedStateBounds_def]

private lemma dcRatedInput_ne_zero : dcRatedInput ≠ 0 := by
  norm_num [dcRatedInput_def]

private lemma acRatedInput_ne_zero : acRatedInput ≠ 0 := by
  norm_num [acRatedInput_def]

/-- Exact determinant of the DC motor state transition matrix. -/
theorem det_dcMotorSystem : dcMotorSystem.A.det = 69527 / 100000 :=
  det_companion3System _ _ _ _

/-- Exact determinant of the AC motor state transition matrix. -/
theorem det_acMotorSystem : acMotorSystem.A.det = 65711 / 100000 :=
  det_companion3System _ _ _ _

/-- The DC motor state transition matrix is nonsingular. -/
theorem isUnit_det_dcMotorSystem : IsUnit dcMotorSystem.A.det :=
  isUnit_det_companion3System (by norm_num)

/-- The AC motor state transition matrix is nonsingular. -/
theorem isUnit_det_acMotorSystem : IsUnit acMotorSystem.A.det :=
  isUnit_det_companion3System (by norm_num)

/-- The DC motor LDT system is state controllable. -/
theorem isControllable_dcMotorSystem : dcMotorSystem.IsControllable :=
  isControllable_companion3 _ _ _ (by norm_num)

/-- The AC motor LDT system is state controllable. -/
theorem isControllable_acMotorSystem : acMotorSystem.IsControllable :=
  isControllable_companion3 _ _ _ (by norm_num)

/-! ## §6 Example 1, Part (1): Rated-Interval Normalized Models -/

/-- The DC motor LDT model normalized with respect to its rated input and state intervals. -/
noncomputable def dcMotorRated : LDTSystem (Fin 3) (Fin 1) :=
  dcMotorSystem.normalizeModel dcRatedState dcRatedInput

/-- The AC motor LDT model normalized with respect to its rated input and state intervals. -/
noncomputable def acMotorRated : LDTSystem (Fin 3) (Fin 1) :=
  acMotorSystem.normalizeModel acRatedState acRatedInput

theorem dcMotorRated_def :
    dcMotorRated = dcMotorSystem.normalizeModel dcRatedState dcRatedInput := by rfl

theorem acMotorRated_def :
    acMotorRated = acMotorSystem.normalizeModel acRatedState acRatedInput := by rfl

/-- Nonsingularity of the rated-interval normalized DC motor state matrix. -/
theorem isUnit_det_dcMotorRated : IsUnit dcMotorRated.A.det :=
  (dcMotorSystem.isUnit_det_normalizeModel dcRatedState_ne_zero dcRatedInput).mpr
    isUnit_det_dcMotorSystem

/-- Nonsingularity of the rated-interval normalized AC motor state matrix. -/
theorem isUnit_det_acMotorRated : IsUnit acMotorRated.A.det :=
  (acMotorSystem.isUnit_det_normalizeModel acRatedState_ne_zero acRatedInput).mpr
    isUnit_det_acMotorSystem

/-- State controllability of the rated-interval normalized DC motor model. -/
theorem isControllable_dcMotorRated : dcMotorRated.IsControllable :=
  (dcMotorSystem.isControllable_normalizeModel dcRatedState_ne_zero dcRatedInput_ne_zero).mpr
    isControllable_dcMotorSystem

/-- State controllability of the rated-interval normalized AC motor model. -/
theorem isControllable_acMotorRated : acMotorRated.IsControllable :=
  (acMotorSystem.isControllable_normalizeModel acRatedState_ne_zero acRatedInput_ne_zero).mpr
    isControllable_acMotorSystem

/-- Exact rational state transition matrix of the rated-interval normalized DC motor model. -/
theorem dcMotorRated_A_eq :
    dcMotorRated.A =
      !![0, 20 / 3, 0;
         0, 0, 3 / 20;
         69527 / 100000, -1571 / 100, 133 / 50] := by
  ext i j
  rw [dcMotorRated_def, (dcMotorSystem.normalizeModel_entries dcRatedState dcRatedInput i j 0).1,
    dcMotorSystem_A, dcRatedState_def]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Exact rational input matrix of the rated-interval normalized DC motor model. -/
theorem dcMotorRated_B_eq :
    dcMotorRated.B = !![0; 0; 874 / 125] := by
  ext i m
  rw [dcMotorRated_def, (dcMotorSystem.normalizeModel_entries dcRatedState dcRatedInput i 0 m).2,
    dcMotorSystem_B, dcRatedState_def, dcRatedInput_def]
  fin_cases i <;> fin_cases m <;> norm_num

/-- Exact rational state transition matrix of the rated-interval normalized AC motor model. -/
theorem acMotorRated_A_eq :
    acMotorRated.A =
      !![0, 23 / 3, 0;
         0, 0, 7 / 46;
         197133 / 350000, -521893 / 35000, 261 / 100] := by
  ext i j
  rw [acMotorRated_def, (acMotorSystem.normalizeModel_entries acRatedState acRatedInput i j 0).1,
    acMotorSystem_A, acRatedState_def]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Exact rational input matrix of the rated-interval normalized AC motor model. -/
theorem acMotorRated_B_eq :
    acMotorRated.B = !![0; 0; 5751 / 875] := by
  ext i m
  rw [acMotorRated_def, (acMotorSystem.normalizeModel_entries acRatedState acRatedInput i 0 m).2,
    acMotorSystem_B, acRatedState_def, acRatedInput_def]
  fin_cases i <;> fin_cases m <;> norm_num

/-- Four-decimal rounded matrix pair displayed for the rated-interval normalized DC motor. -/
noncomputable def dcMotorRatedDisplayed : LDTSystem (Fin 3) (Fin 1) where
  A := !![0, 66667 / 10000, 0;
          0, 0, 1500 / 10000;
          6953 / 10000, -157100 / 10000, 26600 / 10000]
  B := !![0; 0; 69920 / 10000]

@[simp]
theorem dcMotorRatedDisplayed_A :
    dcMotorRatedDisplayed.A =
      !![0, 66667 / 10000, 0;
         0, 0, 1500 / 10000;
         6953 / 10000, -157100 / 10000, 26600 / 10000] := by rfl

@[simp]
theorem dcMotorRatedDisplayed_B :
    dcMotorRatedDisplayed.B = !![0; 0; 69920 / 10000] := by rfl

/-- Four-decimal rounded matrix pair displayed for the rated-interval normalized AC motor. -/
noncomputable def acMotorRatedDisplayed : LDTSystem (Fin 3) (Fin 1) where
  A := !![0, 76667 / 10000, 0;
          0, 0, 1522 / 10000;
          5632 / 10000, -149112 / 10000, 26100 / 10000]
  B := !![0; 0; 65726 / 10000]

@[simp]
theorem acMotorRatedDisplayed_A :
    acMotorRatedDisplayed.A =
      !![0, 76667 / 10000, 0;
         0, 0, 1522 / 10000;
         5632 / 10000, -149112 / 10000, 26100 / 10000] := by rfl

@[simp]
theorem acMotorRatedDisplayed_B :
    acMotorRatedDisplayed.B = !![0; 0; 65726 / 10000] := by rfl

/-- Every entry of the exact rated-interval normalized DC motor model agrees with the displayed
four-decimal matrix pair to within half a unit in the fourth decimal place (`5 / 100000`). -/
theorem dcMotorRated_approx_displayed :
    (∀ i j : Fin 3, |dcMotorRated.A i j - dcMotorRatedDisplayed.A i j| < 5 / 100000) ∧
      (∀ i : Fin 3, ∀ m : Fin 1,
        |dcMotorRated.B i m - dcMotorRatedDisplayed.B i m| < 5 / 100000) := by
  constructor
  · intro i j
    rw [dcMotorRated_A_eq, dcMotorRatedDisplayed_A]
    fin_cases i <;> fin_cases j <;> norm_num
  · intro i m
    rw [dcMotorRated_B_eq, dcMotorRatedDisplayed_B]
    fin_cases i <;> fin_cases m <;> norm_num

/-- Every entry of the exact rated-interval normalized AC motor model agrees with the displayed
four-decimal matrix pair to within half a unit in the fourth decimal place (`5 / 100000`). -/
theorem acMotorRated_approx_displayed :
    (∀ i j : Fin 3, |acMotorRated.A i j - acMotorRatedDisplayed.A i j| < 5 / 100000) ∧
      (∀ i : Fin 3, ∀ m : Fin 1,
        |acMotorRated.B i m - acMotorRatedDisplayed.B i m| < 5 / 100000) := by
  constructor
  · intro i j
    rw [acMotorRated_A_eq, acMotorRatedDisplayed_A]
    fin_cases i <;> fin_cases j <;> norm_num
  · intro i m
    rw [acMotorRated_B_eq, acMotorRatedDisplayed_B]
    fin_cases i <;> fin_cases m <;> norm_num

/-! ## §6 Example 1, Part (2): Expecting-Interval Normalized Models -/

/-- The DC motor LDT model normalized with respect to the expected operating state bounds. -/
noncomputable def dcMotorExpected : LDTSystem (Fin 3) (Fin 1) :=
  dcMotorSystem.normalizeModel expectedStateBounds dcRatedInput

/-- The AC motor LDT model normalized with respect to the expected operating state bounds. -/
noncomputable def acMotorExpected : LDTSystem (Fin 3) (Fin 1) :=
  acMotorSystem.normalizeModel expectedStateBounds acRatedInput

theorem dcMotorExpected_def :
    dcMotorExpected = dcMotorSystem.normalizeModel expectedStateBounds dcRatedInput := by rfl

theorem acMotorExpected_def :
    acMotorExpected = acMotorSystem.normalizeModel expectedStateBounds acRatedInput := by rfl

/-- Nonsingularity of the expecting-interval normalized DC motor state matrix. -/
theorem isUnit_det_dcMotorExpected : IsUnit dcMotorExpected.A.det :=
  (dcMotorSystem.isUnit_det_normalizeModel expectedStateBounds_ne_zero dcRatedInput).mpr
    isUnit_det_dcMotorSystem

/-- Nonsingularity of the expecting-interval normalized AC motor state matrix. -/
theorem isUnit_det_acMotorExpected : IsUnit acMotorExpected.A.det :=
  (acMotorSystem.isUnit_det_normalizeModel expectedStateBounds_ne_zero acRatedInput).mpr
    isUnit_det_acMotorSystem

/-- State controllability of the expecting-interval normalized DC motor model. -/
theorem isControllable_dcMotorExpected : dcMotorExpected.IsControllable :=
  (dcMotorSystem.isControllable_normalizeModel expectedStateBounds_ne_zero
    dcRatedInput_ne_zero).mpr isControllable_dcMotorSystem

/-- State controllability of the expecting-interval normalized AC motor model. -/
theorem isControllable_acMotorExpected : acMotorExpected.IsControllable :=
  (acMotorSystem.isControllable_normalizeModel expectedStateBounds_ne_zero
    acRatedInput_ne_zero).mpr isControllable_acMotorSystem

/-- Exact rational state transition matrix of the expecting-interval normalized DC motor model. -/
theorem dcMotorExpected_A_eq :
    dcMotorExpected.A =
      !![0, 6, 0;
         0, 0, 1 / 6;
         69527 / 100000, -14139 / 1000, 133 / 50] := by
  ext i j
  rw [dcMotorExpected_def,
    (dcMotorSystem.normalizeModel_entries expectedStateBounds dcRatedInput i j 0).1,
    dcMotorSystem_A, expectedStateBounds_def]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Exact rational input matrix of the expecting-interval normalized DC motor model. -/
theorem dcMotorExpected_B_eq :
    dcMotorExpected.B = !![0; 0; 874 / 125] := by
  ext i m
  rw [dcMotorExpected_def,
    (dcMotorSystem.normalizeModel_entries expectedStateBounds dcRatedInput i 0 m).2,
    dcMotorSystem_B, expectedStateBounds_def, dcRatedInput_def]
  fin_cases i <;> fin_cases m <;> norm_num

/-- Exact rational state transition matrix of the expecting-interval normalized AC motor model. -/
theorem acMotorExpected_A_eq :
    acMotorExpected.A =
      !![0, 6, 0;
         0, 0, 1 / 6;
         65711 / 100000, -68073 / 5000, 261 / 100] := by
  ext i j
  rw [acMotorExpected_def,
    (acMotorSystem.normalizeModel_entries expectedStateBounds acRatedInput i j 0).1,
    acMotorSystem_A, expectedStateBounds_def]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Exact rational input matrix of the expecting-interval normalized AC motor model. -/
theorem acMotorExpected_B_eq :
    acMotorExpected.B = !![0; 0; 1917 / 250] := by
  ext i m
  rw [acMotorExpected_def,
    (acMotorSystem.normalizeModel_entries expectedStateBounds acRatedInput i 0 m).2,
    acMotorSystem_B, expectedStateBounds_def, acRatedInput_def]
  fin_cases i <;> fin_cases m <;> norm_num

/-- Four-decimal rounded matrix pair displayed for the expecting-interval normalized DC motor. -/
noncomputable def dcMotorExpectedDisplayed : LDTSystem (Fin 3) (Fin 1) where
  A := !![0, 60000 / 10000, 0;
          0, 0, 1667 / 10000;
          6953 / 10000, -141390 / 10000, 26600 / 10000]
  B := !![0; 0; 69920 / 10000]

@[simp]
theorem dcMotorExpectedDisplayed_A :
    dcMotorExpectedDisplayed.A =
      !![0, 60000 / 10000, 0;
         0, 0, 1667 / 10000;
         6953 / 10000, -141390 / 10000, 26600 / 10000] := by rfl

@[simp]
theorem dcMotorExpectedDisplayed_B :
    dcMotorExpectedDisplayed.B = !![0; 0; 69920 / 10000] := by rfl

/-- Four-decimal rounded matrix pair displayed for the expecting-interval normalized AC motor. -/
noncomputable def acMotorExpectedDisplayed : LDTSystem (Fin 3) (Fin 1) where
  A := !![0, 60000 / 10000, 0;
          0, 0, 1667 / 10000;
          6571 / 10000, -136146 / 10000, 26100 / 10000]
  B := !![0; 0; 76680 / 10000]

@[simp]
theorem acMotorExpectedDisplayed_A :
    acMotorExpectedDisplayed.A =
      !![0, 60000 / 10000, 0;
         0, 0, 1667 / 10000;
         6571 / 10000, -136146 / 10000, 26100 / 10000] := by rfl

@[simp]
theorem acMotorExpectedDisplayed_B :
    acMotorExpectedDisplayed.B = !![0; 0; 76680 / 10000] := by rfl

/-- Every entry of the exact expecting-interval normalized DC motor model agrees with the
displayed four-decimal matrix pair to within half a unit in the fourth decimal place
(`5 / 100000`). -/
theorem dcMotorExpected_approx_displayed :
    (∀ i j : Fin 3, |dcMotorExpected.A i j - dcMotorExpectedDisplayed.A i j| < 5 / 100000) ∧
      (∀ i : Fin 3, ∀ m : Fin 1,
        |dcMotorExpected.B i m - dcMotorExpectedDisplayed.B i m| < 5 / 100000) := by
  constructor
  · intro i j
    rw [dcMotorExpected_A_eq, dcMotorExpectedDisplayed_A]
    fin_cases i <;> fin_cases j <;> norm_num
  · intro i m
    rw [dcMotorExpected_B_eq, dcMotorExpectedDisplayed_B]
    fin_cases i <;> fin_cases m <;> norm_num

/-- Every entry of the exact expecting-interval normalized AC motor model agrees with the
displayed four-decimal matrix pair to within half a unit in the fourth decimal place
(`5 / 100000`). -/
theorem acMotorExpected_approx_displayed :
    (∀ i j : Fin 3, |acMotorExpected.A i j - acMotorExpectedDisplayed.A i j| < 5 / 100000) ∧
      (∀ i : Fin 3, ∀ m : Fin 1,
        |acMotorExpected.B i m - acMotorExpectedDisplayed.B i m| < 5 / 100000) := by
  constructor
  · intro i j
    rw [acMotorExpected_A_eq, acMotorExpectedDisplayed_A]
    fin_cases i <;> fin_cases j <;> norm_num
  · intro i m
    rw [acMotorExpected_B_eq, acMotorExpectedDisplayed_B]
    fin_cases i <;> fin_cases m <;> norm_num

end Papers.arxiv_2004_05619
