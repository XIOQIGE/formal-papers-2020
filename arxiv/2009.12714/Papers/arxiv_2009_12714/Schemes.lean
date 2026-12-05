module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Thai Luan, "Efficient exponential
   Runge--Kutta methods of high order: construction and implementation", arXiv:2009.12714v1,
   https://arxiv.org/abs/2009.12714. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_12714.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Explicit ExpRK Tableaux, Parallel Stage Structure, `phipm` Realizations, and Examples

Concrete explicit exponential Runge–Kutta schemes, structural invariants, `phipmComb`
identities, and §6 numerical setups from Vu Thai Luan (*"Efficient exponential Runge--Kutta
methods of high order: construction and implementation"*, `arXiv:2009.12714v1`, BIT Numer. Math.
61 (2021), DOI `10.1007/s10543-020-00834-z`).
-/

public section
open MeasureTheory NormedSpace NumericalAnalysis TauCeti.Semigroups
open scoped BigOperators
namespace Papers.arxiv_2009_12714
open PhiWeight (phi)

/-! ### 1. Existing Stiffly Accurate Schemes (§2.2, `(2.5)`–`(2.8)`) -/
private noncomputable def phi23 (a b s : ℝ) : PhiWeight := phi a 2 s + phi b 3 s
private noncomputable def phi234 (a b c s : ℝ) : PhiWeight := phi a 2 s + phi b 3 s + phi c 4 s
/-- Two-stage second-order explicit expRK tableau `expRK2s2` (`(2.5)`). -/
noncomputable def expRK2s2Tableau (c₂ : ℝ) : ExpRKTableau 2 :=
  { c := ![0, c₂], a := fun _ _ ↦ 0, b := ![0, phi c₂⁻¹ 2 1] }
theorem expRK2s2Tableau_def (c₂ : ℝ) : expRK2s2Tableau c₂ =
    { c := ![0, c₂], a := fun _ _ ↦ 0, b := ![0, phi c₂⁻¹ 2 1] } := by unfold expRK2s2Tableau; rfl
@[simp] theorem expRK2s2Tableau_c (c₂ : ℝ) :
    (expRK2s2Tableau c₂).c = ![0, c₂] := by rw [expRK2s2Tableau_def]
@[simp] theorem expRK2s2Tableau_a (c₂ : ℝ) (i j : Fin 2) :
    (expRK2s2Tableau c₂).a i j = 0 := by rw [expRK2s2Tableau_def]
@[simp] theorem expRK2s2Tableau_b (c₂ : ℝ) :
    (expRK2s2Tableau c₂).b = ![0, phi c₂⁻¹ 2 1] := by rw [expRK2s2Tableau_def]
/-- Repaired three-stage third-order explicit expRK tableau `expRK3s3` (`(2.6)` with
`b₁ = 0` and `b₂ = (3 / 2) φ₂(Z)`, matching `D_{n3}` in Hochbruck–Ostermann 2005). -/
noncomputable def expRK3s3Tableau (c₂ : ℝ) : ExpRKTableau 3 :=
  { c := ![0, c₂, 2 / 3], b := ![0, 0, phi (3 / 2) 2 1]
    a := fun i j ↦ if i = 2 ∧ j = 1 then phi (4 / (9 * c₂)) 2 (2 / 3) else 0 }
theorem expRK3s3Tableau_def (c₂ : ℝ) : expRK3s3Tableau c₂ =
    { c := ![0, c₂, 2 / 3], b := ![0, 0, phi (3 / 2) 2 1], a := fun i j ↦ if i = 2 ∧ j = 1 then
      phi (4 / (9 * c₂)) 2 (2 / 3) else 0 } := by unfold expRK3s3Tableau; rfl
@[simp] theorem expRK3s3Tableau_c (c₂ : ℝ) :
    (expRK3s3Tableau c₂).c = ![0, c₂, 2 / 3] := by rw [expRK3s3Tableau_def]
@[simp] theorem expRK3s3Tableau_a_two_one (c₂ : ℝ) : (expRK3s3Tableau c₂).a 2 1 =
    phi (4 / (9 * c₂)) 2 (2 / 3) := by rw [expRK3s3Tableau_def]; simp
@[simp] theorem expRK3s3Tableau_a_of_ne (c₂ : ℝ) {i j : Fin 3} (h : ¬ (i = 2 ∧ j = 1)) :
    (expRK3s3Tableau c₂).a i j = 0 := by rw [expRK3s3Tableau_def]; simp [h]
@[simp] theorem expRK3s3Tableau_b (c₂ : ℝ) :
    (expRK3s3Tableau c₂).b = ![0, 0, phi (3 / 2) 2 1] := by rw [expRK3s3Tableau_def]
/-- Raw `expRK3s3` tableau matching the typographical error in `(2.6)` (`D_{n2}` in place
of `D_{n3}` in the step formula). -/
noncomputable def expRK3s3RawTableau (c₂ : ℝ) : ExpRKTableau 3 :=
  { c := ![0, c₂, 2 / 3], b := ![0, phi (3 / 2) 2 1, 0]
    a := fun i j ↦ if i = 2 ∧ j = 1 then phi (4 / (9 * c₂)) 2 (2 / 3) else 0 }
theorem expRK3s3RawTableau_def (c₂ : ℝ) : expRK3s3RawTableau c₂ =
    { c := ![0, c₂, 2 / 3], b := ![0, phi (3 / 2) 2 1, 0], a := fun i j ↦ if i = 2 ∧ j = 1 then
      phi (4 / (9 * c₂)) 2 (2 / 3) else 0 } := by unfold expRK3s3RawTableau; rfl
@[simp] theorem expRK3s3RawTableau_c (c₂ : ℝ) :
    (expRK3s3RawTableau c₂).c = ![0, c₂, 2 / 3] := by rw [expRK3s3RawTableau_def]
@[simp] theorem expRK3s3RawTableau_a (c₂ : ℝ) (i j : Fin 3) : (expRK3s3RawTableau c₂).a i j =
    (expRK3s3Tableau c₂).a i j := by rw [expRK3s3RawTableau_def, expRK3s3Tableau_def]
@[simp] theorem expRK3s3RawTableau_b (c₂ : ℝ) :
    (expRK3s3RawTableau c₂).b = ![0, phi (3 / 2) 2 1, 0] := by rw [expRK3s3RawTableau_def]
/-- Five-stage fourth-order explicit expRK tableau `expRK4s5` (`(2.7)`). -/
noncomputable def expRK4s5Tableau : ExpRKTableau 5 where
  c := ![0, 1 / 2, 1 / 2, 1, 1 / 2]
  a := fun i j ↦ match (i : ℕ), (j : ℕ) with
    | 2, 1 => phi 1 2 (1 / 2)
    | 3, 1 | 3, 2 => phi 1 2 1
    | 4, 1 | 4, 2 => phi23 (1 / 2) (-(1 / 2)) (1 / 2) + phi (1 / 4) 2 1 + phi (-1) 3 1
    | 4, 3 => phi23 (-(1 / 4)) (1 / 2) (1 / 2) + phi (-(1 / 4)) 2 1 + phi 1 3 1
    | _, _ => 0
  b := ![0, 0, 0, phi (-1) 2 1 + phi 4 3 1, phi 4 2 1 + phi (-8) 3 1]
@[simp] theorem expRK4s5Tableau_c : expRK4s5Tableau.c = ![0, 1 / 2, 1 / 2, 1, 1 / 2] := by
  unfold expRK4s5Tableau; rfl
@[simp] theorem expRK4s5Tableau_b : expRK4s5Tableau.b = ![0, 0, 0, phi (-1) 2 1 + phi 4 3 1,
    phi 4 2 1 + phi (-8) 3 1] := by unfold expRK4s5Tableau; rfl
@[simp] theorem expRK4s5Tableau_a (i j : Fin 5) :
    expRK4s5Tableau.a i j = match (i : ℕ), (j : ℕ) with
      | 2, 1 => phi 1 2 (1 / 2)
      | 3, 1 | 3, 2 => phi 1 2 1
      | 4, 1 | 4, 2 => phi (1 / 2) 2 (1 / 2) + phi (-(1 / 2)) 3 (1 / 2) +
          phi (1 / 4) 2 1 + phi (-1) 3 1
      | 4, 3 => phi (-(1 / 4)) 2 (1 / 2) + phi (1 / 2) 3 (1 / 2) + phi (-(1 / 4)) 2 1 + phi 1 3 1
      | _, _ => 0 := by unfold expRK4s5Tableau phi23; rfl
/-- Eight-stage fifth-order explicit expRK tableau `expRK5s8` (`(2.8)`). -/
noncomputable def expRK5s8Tableau : ExpRKTableau 8 where
  c := ![0, 1 / 2, 1 / 2, 1 / 4, 1 / 2, 1 / 5, 2 / 3, 1]
  a := fun i j ↦ match (i : ℕ), (j : ℕ) with
    | 2, 1 => phi (1 / 2) 2 (1 / 2)
    | 3, 2 => phi (1 / 8) 2 (1 / 4)
    | 4, 2 => phi (-(1 / 2)) 2 (1 / 2) + phi 2 3 (1 / 2)
    | 4, 3 => phi 2 2 (1 / 2) + phi (-4) 3 (1 / 2)
    | 5, 3 => phi (8 / 25) 2 (1 / 5) + phi (-(32 / 125)) 3 (1 / 5)
    | 5, 4 => phi (-(2 / 25)) 2 (1 / 5) + phi (16 / 125) 3 (1 / 5)
    | 6, 3 => phi (-(20 / 81)) 2 (1 / 5) + phi (16 / 81) 3 (1 / 5)
    | 6, 4 => phi (-(16 / 27)) 2 (2 / 3) + phi (320 / 81) 3 (2 / 3) +
        phi (5 / 243) 2 (1 / 5) + phi (-(4 / 243)) 3 (1 / 5)
    | 6, 5 => phi (100 / 27) 2 (2 / 3) + phi (-(800 / 81)) 3 (2 / 3) +
        phi (125 / 486) 2 (1 / 5) + phi (-(50 / 243)) 3 (1 / 5)
    | 7, 4 => phi234 (-(16 / 3)) (208 / 3) (-240) 1 + phi (-(4 / 7)) 2 (1 / 5) +
        phi (8 / 5) 3 (1 / 5) + phi (-(48 / 35)) 4 (1 / 5) + phi (-(288 / 35)) 2 (2 / 3) +
        phi (384 / 5) 3 (2 / 3) + phi (-(1536 / 7)) 4 (2 / 3)
    | 7, 5 => phi234 (250 / 21) (-(250 / 3)) (1500 / 7) 1 + phi (25 / 49) 2 (1 / 5) +
        phi (-(10 / 7)) 3 (1 / 5) + phi (60 / 49) 4 (1 / 5) + phi (360 / 49) 2 (2 / 3) +
        phi (-(480 / 7)) 3 (2 / 3) + phi (9600 / 49) 4 (2 / 3)
    | 7, 6 => phi234 (27 / 14) (-27) (810 / 7) 1 + phi (27 / 98) 2 (1 / 5) +
        phi (-(27 / 35)) 3 (1 / 5) + phi (162 / 245) 4 (1 / 5) + phi (972 / 245) 2 (2 / 3) +
        phi (-(1296 / 35)) 3 (2 / 3) + phi (5184 / 49) 4 (2 / 3)
    | _, _ => 0
  b := ![0, 0, 0, 0, 0, phi234 (125 / 14) (-(625 / 14)) (1125 / 14) 1,
    phi234 (-(27 / 14)) (162 / 7) (-(405 / 7)) 1, phi234 (1 / 2) (-(13 / 2)) (45 / 2) 1]
@[simp] theorem expRK5s8Tableau_c : expRK5s8Tableau.c =
    ![0, 1 / 2, 1 / 2, 1 / 4, 1 / 2, 1 / 5, 2 / 3, 1] := by unfold expRK5s8Tableau; rfl
@[simp] theorem expRK5s8Tableau_b : expRK5s8Tableau.b = ![0, 0, 0, 0, 0,
    phi (125 / 14) 2 1 + phi (-(625 / 14)) 3 1 + phi (1125 / 14) 4 1,
    phi (-(27 / 14)) 2 1 + phi (162 / 7) 3 1 + phi (-(405 / 7)) 4 1,
    phi (1 / 2) 2 1 + phi (-(13 / 2)) 3 1 + phi (45 / 2) 4 1] := by
  unfold expRK5s8Tableau phi234; rfl
@[simp] theorem expRK5s8Tableau_a (i j : Fin 8) :
    expRK5s8Tableau.a i j = match (i : ℕ), (j : ℕ) with
      | 2, 1 => phi (1 / 2) 2 (1 / 2)
      | 3, 2 => phi (1 / 8) 2 (1 / 4)
      | 4, 2 => phi (-(1 / 2)) 2 (1 / 2) + phi 2 3 (1 / 2)
      | 4, 3 => phi 2 2 (1 / 2) + phi (-4) 3 (1 / 2)
      | 5, 3 => phi (8 / 25) 2 (1 / 5) + phi (-(32 / 125)) 3 (1 / 5)
      | 5, 4 => phi (-(2 / 25)) 2 (1 / 5) + phi (16 / 125) 3 (1 / 5)
      | 6, 3 => phi (-(20 / 81)) 2 (1 / 5) + phi (16 / 81) 3 (1 / 5)
      | 6, 4 => phi (-(16 / 27)) 2 (2 / 3) + phi (320 / 81) 3 (2 / 3) +
          phi (5 / 243) 2 (1 / 5) + phi (-(4 / 243)) 3 (1 / 5)
      | 6, 5 => phi (100 / 27) 2 (2 / 3) + phi (-(800 / 81)) 3 (2 / 3) +
          phi (125 / 486) 2 (1 / 5) + phi (-(50 / 243)) 3 (1 / 5)
      | 7, 4 => phi (-(16 / 3)) 2 1 + phi (208 / 3) 3 1 + phi (-240) 4 1 +
          phi (-(4 / 7)) 2 (1 / 5) + phi (8 / 5) 3 (1 / 5) + phi (-(48 / 35)) 4 (1 / 5) +
          phi (-(288 / 35)) 2 (2 / 3) + phi (384 / 5) 3 (2 / 3) + phi (-(1536 / 7)) 4 (2 / 3)
      | 7, 5 => phi (250 / 21) 2 1 + phi (-(250 / 3)) 3 1 + phi (1500 / 7) 4 1 +
          phi (25 / 49) 2 (1 / 5) + phi (-(10 / 7)) 3 (1 / 5) + phi (60 / 49) 4 (1 / 5) +
          phi (360 / 49) 2 (2 / 3) + phi (-(480 / 7)) 3 (2 / 3) + phi (9600 / 49) 4 (2 / 3)
      | 7, 6 => phi (27 / 14) 2 1 + phi (-27) 3 1 + phi (810 / 7) 4 1 +
          phi (27 / 98) 2 (1 / 5) + phi (-(27 / 35)) 3 (1 / 5) + phi (162 / 245) 4 (1 / 5) +
          phi (972 / 245) 2 (2 / 3) + phi (-(1296 / 35)) 3 (2 / 3) + phi (5184 / 49) 4 (2 / 3)
      | _, _ => 0 := by unfold expRK5s8Tableau phi234; rfl

/-! ### 2. Parallel-Stage Fourth- and Fifth-Order Families (§4.1–4.2, `(4.7)`–`(4.26)`) -/
private noncomputable def pairStageWeight (c_i c_j c_k : ℝ) : PhiWeight :=
  phi ((-c_i ^ 2 * c_k) / (c_j * (c_j - c_k))) 2 c_i +
    phi (2 * c_i ^ 3 / (c_j * (c_j - c_k))) 3 c_i
/-- Parametric six-stage fourth-order parallel-stage tableau `expRK4s6` (`(4.7)`–`(4.10)`). -/
noncomputable def expRK4s6Tableau (c₂ c₃ c₄ c₅ c₆ : ℝ) : ExpRKTableau 6 where
  c := ![0, c₂, c₃, c₄, c₅, c₆]
  a := fun i j ↦ let ci := ![0, c₂, c₃, c₄, c₅, c₆] i
    match (i : ℕ), (j : ℕ) with
    | 2, 1 | 3, 1 => phi (ci ^ 2 / c₂) 2 ci
    | 4, 2 | 5, 2 => pairStageWeight ci c₃ c₄
    | 4, 3 | 5, 3 => pairStageWeight ci c₄ c₃
    | _, _ => 0
  b := ![0, 0, 0, 0, phi (-c₆ / (c₅ * (c₅ - c₆))) 2 1 + phi (2 / (c₅ * (c₅ - c₆))) 3 1,
    phi (-c₅ / (c₆ * (c₆ - c₅))) 2 1 + phi (2 / (c₆ * (c₆ - c₅))) 3 1]
@[simp] theorem expRK4s6Tableau_c (c₂ c₃ c₄ c₅ c₆ : ℝ) :
    (expRK4s6Tableau c₂ c₃ c₄ c₅ c₆).c = ![0, c₂, c₃, c₄, c₅, c₆] := by
  unfold expRK4s6Tableau; rfl
@[simp] theorem expRK4s6Tableau_b (c₂ c₃ c₄ c₅ c₆ : ℝ) :
    (expRK4s6Tableau c₂ c₃ c₄ c₅ c₆).b = ![0, 0, 0, 0, phi (-c₆ / (c₅ * (c₅ - c₆))) 2 1 +
      phi (2 / (c₅ * (c₅ - c₆))) 3 1, phi (-c₅ / (c₆ * (c₆ - c₅))) 2 1 +
      phi (2 / (c₆ * (c₆ - c₅))) 3 1] := by unfold expRK4s6Tableau; rfl
@[simp] theorem expRK4s6Tableau_a (c₂ c₃ c₄ c₅ c₆ : ℝ) (i j : Fin 6) :
    (expRK4s6Tableau c₂ c₃ c₄ c₅ c₆).a i j = let ci := ![0, c₂, c₃, c₄, c₅, c₆] i
      match (i : ℕ), (j : ℕ) with
      | 2, 1 | 3, 1 => phi (ci ^ 2 / c₂) 2 ci
      | 4, 2 | 5, 2 => phi ((-ci ^ 2 * c₄) / (c₃ * (c₃ - c₄))) 2 ci +
          phi (2 * ci ^ 3 / (c₃ * (c₃ - c₄))) 3 ci
      | 4, 3 | 5, 3 => phi ((-ci ^ 2 * c₃) / (c₄ * (c₄ - c₃))) 2 ci +
          phi (2 * ci ^ 3 / (c₄ * (c₄ - c₃))) 3 ci
      | _, _ => 0 := by unfold expRK4s6Tableau pairStageWeight; rfl
/-- Concrete fourth-order parallel-stage tableau `expRK4s6Concrete`. -/
noncomputable def expRK4s6Concrete : ExpRKTableau 6 :=
  expRK4s6Tableau (1 / 2) (1 / 2) (1 / 3) (5 / 6) (1 / 3)
theorem expRK4s6Concrete_def : expRK4s6Concrete =
    expRK4s6Tableau (1 / 2) (1 / 2) (1 / 3) (5 / 6) (1 / 3) := by unfold expRK4s6Concrete; rfl
theorem expRK4s6Concrete_node_cond :
    (5 / 6 : ℝ) = (4 * (1 / 3 : ℝ) - 3) / (6 * (1 / 3 : ℝ) - 4) := by norm_num
/-- Rational Lagrange weight $\alpha_i(x; y, z)$ from `(4.26)`. -/
noncomputable def alphaCoeff (x y z : ℝ) : ℝ := (y * z) / (x * (x - y) * (x - z))
/-- Rational Lagrange weight $\beta_i(x; y, z)$ from `(4.26)`. -/
noncomputable def betaCoeff (x y z : ℝ) : ℝ := (2 * (y + z)) / (x * (x - y) * (x - z))
/-- Rational Lagrange weight $\gamma_i(x; y, z)$ from `(4.26)`. -/
noncomputable def gammaCoeff (x y z : ℝ) : ℝ := 6 / (x * (x - y) * (x - z))
theorem alphaCoeff_def (x y z : ℝ) : alphaCoeff x y z = (y * z) / (x * (x - y) * (x - z)) := by
  unfold alphaCoeff; rfl
theorem betaCoeff_def (x y z : ℝ) :
    betaCoeff x y z = (2 * (y + z)) / (x * (x - y) * (x - z)) := by unfold betaCoeff; rfl
theorem gammaCoeff_def (x y z : ℝ) :
    gammaCoeff x y z = 6 / (x * (x - y) * (x - z)) := by unfold gammaCoeff; rfl
@[simp] theorem alphaCoeff_apply (x y z : ℝ) :
    alphaCoeff x y z = (y * z) / (x * (x - y) * (x - z)) := alphaCoeff_def x y z
@[simp] theorem betaCoeff_apply (x y z : ℝ) :
    betaCoeff x y z = (2 * (y + z)) / (x * (x - y) * (x - z)) := betaCoeff_def x y z
@[simp] theorem gammaCoeff_apply (x y z : ℝ) :
    gammaCoeff x y z = 6 / (x * (x - y) * (x - z)) := gammaCoeff_def x y z
private noncomputable def tripleStageWeight (c_i c_j c_k c_l : ℝ) : PhiWeight :=
  phi (c_i ^ 2 * alphaCoeff c_j c_k c_l) 2 c_i + phi (-(c_i ^ 3 * betaCoeff c_j c_k c_l)) 3 c_i +
    phi (c_i ^ 4 * gammaCoeff c_j c_k c_l) 4 c_i
private noncomputable def tripleStepWeight (c_i c_k c_l : ℝ) : PhiWeight :=
  phi (alphaCoeff c_i c_k c_l) 2 1 + phi (-betaCoeff c_i c_k c_l) 3 1 +
    phi (gammaCoeff c_i c_k c_l) 4 1
/-- Repaired ten-stage fifth-order parallel-stage tableau `expRK5s10` (`(4.13)`, `(4.20)`,
`(4.24)`, `(4.25)`), using `- β₅` on `a_{q,5}` (`j = 4`) matching `(4.20)`. -/
noncomputable def expRK5s10Tableau (c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ) : ExpRKTableau 10 where
  c := ![0, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀]
  a := fun i j ↦ let ci := ![0, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀] i
    match (i : ℕ), (j : ℕ) with
    | 2, 1 | 3, 1 => phi (ci ^ 2 / c₂) 2 ci
    | 4, 2 | 5, 2 | 6, 2 => pairStageWeight ci c₃ c₄
    | 4, 3 | 5, 3 | 6, 3 => pairStageWeight ci c₄ c₃
    | 7, 4 | 8, 4 | 9, 4 => tripleStageWeight ci c₅ c₆ c₇
    | 7, 5 | 8, 5 | 9, 5 => tripleStageWeight ci c₆ c₅ c₇
    | 7, 6 | 8, 6 | 9, 6 => tripleStageWeight ci c₇ c₅ c₆
    | _, _ => 0
  b := ![0, 0, 0, 0, 0, 0, 0,
    tripleStepWeight c₈ c₉ c₁₀, tripleStepWeight c₉ c₈ c₁₀, tripleStepWeight c₁₀ c₈ c₉]
@[simp] theorem expRK5s10Tableau_c (c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ) :
    (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).c =
      ![0, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀] := by unfold expRK5s10Tableau; rfl
@[simp] theorem expRK5s10Tableau_b (c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ) :
    (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).b = ![0, 0, 0, 0, 0, 0, 0,
      phi (alphaCoeff c₈ c₉ c₁₀) 2 1 + phi (-betaCoeff c₈ c₉ c₁₀) 3 1 +
      phi (gammaCoeff c₈ c₉ c₁₀) 4 1, phi (alphaCoeff c₉ c₈ c₁₀) 2 1 +
      phi (-betaCoeff c₉ c₈ c₁₀) 3 1 + phi (gammaCoeff c₉ c₈ c₁₀) 4 1,
      phi (alphaCoeff c₁₀ c₈ c₉) 2 1 + phi (-betaCoeff c₁₀ c₈ c₉) 3 1 +
      phi (gammaCoeff c₁₀ c₈ c₉) 4 1] := by unfold expRK5s10Tableau tripleStepWeight; rfl
@[simp] theorem expRK5s10Tableau_a (c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ) (i j : Fin 10) :
    (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).a i j =
      let ci := ![0, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀] i
      match (i : ℕ), (j : ℕ) with
      | 2, 1 | 3, 1 => phi (ci ^ 2 / c₂) 2 ci
      | 4, 2 | 5, 2 | 6, 2 => phi ((-ci ^ 2 * c₄) / (c₃ * (c₃ - c₄))) 2 ci +
          phi (2 * ci ^ 3 / (c₃ * (c₃ - c₄))) 3 ci
      | 4, 3 | 5, 3 | 6, 3 => phi ((-ci ^ 2 * c₃) / (c₄ * (c₄ - c₃))) 2 ci +
          phi (2 * ci ^ 3 / (c₄ * (c₄ - c₃))) 3 ci
      | 7, 4 | 8, 4 | 9, 4 => phi (ci ^ 2 * alphaCoeff c₅ c₆ c₇) 2 ci +
          phi (-(ci ^ 3 * betaCoeff c₅ c₆ c₇)) 3 ci + phi (ci ^ 4 * gammaCoeff c₅ c₆ c₇) 4 ci
      | 7, 5 | 8, 5 | 9, 5 => phi (ci ^ 2 * alphaCoeff c₆ c₅ c₇) 2 ci +
          phi (-(ci ^ 3 * betaCoeff c₆ c₅ c₇)) 3 ci + phi (ci ^ 4 * gammaCoeff c₆ c₅ c₇) 4 ci
      | 7, 6 | 8, 6 | 9, 6 => phi (ci ^ 2 * alphaCoeff c₇ c₅ c₆) 2 ci +
          phi (-(ci ^ 3 * betaCoeff c₇ c₅ c₆)) 3 ci + phi (ci ^ 4 * gammaCoeff c₇ c₅ c₆) 4 ci
      | _, _ => 0 := by unfold expRK5s10Tableau pairStageWeight tripleStageWeight; rfl
/-- Raw `expRK5s10` tableau matching the typographical `+ β₅` sign error in the §4.2(a)
unnumbered `expRK5s10` display (`Efficient_expRK_revised.tex:636`, `j = 4`, `i ∈ {7, 8, 9}`). -/
noncomputable def expRK5s10RawTableau (c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ) : ExpRKTableau 10 where
  c := (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).c
  a := fun i j ↦ if (i = 7 ∨ i = 8 ∨ i = 9) ∧ j = 4 then
      let ci := (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).c i
      phi (ci ^ 2 * alphaCoeff c₅ c₆ c₇) 2 ci + phi (ci ^ 3 * betaCoeff c₅ c₆ c₇) 3 ci +
        phi (ci ^ 4 * gammaCoeff c₅ c₆ c₇) 4 ci
    else (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).a i j
  b := (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).b
@[simp] theorem expRK5s10RawTableau_c (c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ) :
    (expRK5s10RawTableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).c =
      ![0, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀] := by unfold expRK5s10RawTableau; simp
@[simp] theorem expRK5s10RawTableau_b (c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ) :
    (expRK5s10RawTableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).b =
      (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).b := by unfold expRK5s10RawTableau; rfl
@[simp] theorem expRK5s10RawTableau_a_four (c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ) {i : Fin 10}
    (hi : i = 7 ∨ i = 8 ∨ i = 9) : (expRK5s10RawTableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).a i 4 =
      let ci := ![0, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀] i
      phi (ci ^ 2 * alphaCoeff c₅ c₆ c₇) 2 ci + phi (ci ^ 3 * betaCoeff c₅ c₆ c₇) 3 ci +
        phi (ci ^ 4 * gammaCoeff c₅ c₆ c₇) 4 ci := by unfold expRK5s10RawTableau; simp [hi]
@[simp] theorem expRK5s10RawTableau_a_of_ne (c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ) {i j : Fin 10}
    (h : ¬ ((i = 7 ∨ i = 8 ∨ i = 9) ∧ j = 4)) :
    (expRK5s10RawTableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).a i j =
      (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).a i j := by
  unfold expRK5s10RawTableau; simp [h]
/-- Concrete fifth-order parallel-stage tableau `expRK5s10Concrete`. -/
noncomputable def expRK5s10Concrete : ExpRKTableau 10 :=
  expRK5s10Tableau (1 / 2) (1 / 2) (1 / 3) (1 / 2) (1 / 3) (1 / 4) (3 / 10) (3 / 4) 1
theorem expRK5s10Concrete_def : expRK5s10Concrete = expRK5s10Tableau
    (1 / 2) (1 / 2) (1 / 3) (1 / 2) (1 / 3) (1 / 4) (3 / 10) (3 / 4) 1 := by
  unfold expRK5s10Concrete; rfl
theorem expRK5s10Concrete_node_cond :
    ((3 / 10 : ℝ) + 3 / 4 + 1) / 4 - ((3 / 10 : ℝ) * (3 / 4) + (3 / 10) * 1 + (3 / 4) * 1) / 3 +
      ((3 / 10 : ℝ) * (3 / 4) * 1) / 2 = 1 / 5 := by norm_num

/-! ### 3. Structural Properties, Closed-Form Stages/Steps, and Parallelism -/
theorem expRK2s2Tableau_isExplicit (c₂ : ℝ) : (expRK2s2Tableau c₂).IsExplicit := by simp
theorem expRK3s3Tableau_isExplicit (c₂ : ℝ) : (expRK3s3Tableau c₂).IsExplicit := by
  exact ExpRKTableau.isExplicit_iff.mpr
    ⟨fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all, by simp⟩
theorem expRK3s3RawTableau_isExplicit (c₂ : ℝ) : (expRK3s3RawTableau c₂).IsExplicit := by
  exact ExpRKTableau.isExplicit_iff.mpr
    ⟨fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all, by simp⟩
theorem expRK4s5Tableau_isExplicit : expRK4s5Tableau.IsExplicit := by
  exact ExpRKTableau.isExplicit_iff.mpr
    ⟨fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all, by simp⟩
theorem expRK5s8Tableau_isExplicit : expRK5s8Tableau.IsExplicit := by
  exact ExpRKTableau.isExplicit_iff.mpr
    ⟨fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all, by simp⟩
theorem expRK4s6Tableau_isExplicit (c₂ c₃ c₄ c₅ c₆ : ℝ) :
    (expRK4s6Tableau c₂ c₃ c₄ c₅ c₆).IsExplicit := by
  exact ExpRKTableau.isExplicit_iff.mpr
    ⟨fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all, by simp⟩
theorem expRK4s6Concrete_isExplicit : expRK4s6Concrete.IsExplicit :=
  expRK4s6Concrete_def ▸ expRK4s6Tableau_isExplicit _ _ _ _ _
theorem expRK5s10Tableau_isExplicit (c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ) :
    (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).IsExplicit := by
  exact ExpRKTableau.isExplicit_iff.mpr
    ⟨fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all, by simp⟩
theorem expRK5s10RawTableau_isExplicit (c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ) :
    (expRK5s10RawTableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).IsExplicit := by
  exact ExpRKTableau.isExplicit_iff.mpr
    ⟨fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all, by simp⟩
theorem expRK5s10Concrete_isExplicit : expRK5s10Concrete.IsExplicit :=
  expRK5s10Concrete_def ▸ expRK5s10Tableau_isExplicit _ _ _ _ _ _ _ _ _
theorem expRK2s2Tableau_hasNonnegScales (c₂ : ℝ) : (expRK2s2Tableau c₂).HasNonnegScales := by
  exact ExpRKTableau.hasNonnegScales_iff.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [*],
      fun i ↦ by fin_cases i <;> simp⟩
theorem expRK3s3Tableau_hasNonnegScales (c₂ : ℝ) : (expRK3s3Tableau c₂).HasNonnegScales := by
  exact ExpRKTableau.hasNonnegScales_iff.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [*]; norm_num,
      fun i ↦ by fin_cases i <;> simp⟩
theorem expRK4s5Tableau_hasNonnegScales : expRK4s5Tableau.HasNonnegScales := by
  exact ExpRKTableau.hasNonnegScales_iff.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [*],
      fun i ↦ by fin_cases i <;> simp⟩
theorem expRK5s8Tableau_hasNonnegScales : expRK5s8Tableau.HasNonnegScales := by
  exact ExpRKTableau.hasNonnegScales_iff.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [*] <;> norm_num,
      fun i ↦ by fin_cases i <;> simp⟩
theorem expRK4s6Tableau_hasNonnegScales {c₂ c₃ c₄ c₅ c₆ : ℝ}
    (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hc₅ : 0 ≤ c₅) (hc₆ : 0 ≤ c₆) :
    (expRK4s6Tableau c₂ c₃ c₄ c₅ c₆).HasNonnegScales := by
  exact ExpRKTableau.hasNonnegScales_iff.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [*],
      fun i ↦ by fin_cases i <;> simp⟩
theorem expRK4s6Concrete_hasNonnegScales : expRK4s6Concrete.HasNonnegScales := by
  rw [expRK4s6Concrete_def]; apply expRK4s6Tableau_hasNonnegScales <;> norm_num
theorem expRK5s10Tableau_hasNonnegScales {c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ}
    (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hc₅ : 0 ≤ c₅) (hc₆ : 0 ≤ c₆) (hc₇ : 0 ≤ c₇)
    (hc₈ : 0 ≤ c₈) (hc₉ : 0 ≤ c₉) (hc₁₀ : 0 ≤ c₁₀) :
    (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).HasNonnegScales := by
  exact ExpRKTableau.hasNonnegScales_iff.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [*],
      fun i ↦ by fin_cases i <;> simp⟩
theorem expRK5s10Concrete_hasNonnegScales : expRK5s10Concrete.HasNonnegScales := by
  rw [expRK5s10Concrete_def]; apply expRK5s10Tableau_hasNonnegScales <;> norm_num
theorem expRK4s5Tableau_hasUnitNodes : expRK4s5Tableau.HasUnitNodes := by
  rw [ExpRKTableau.hasUnitNodes_iff]; intro i; fin_cases i <;> simp <;> norm_num
theorem expRK5s8Tableau_hasUnitNodes : expRK5s8Tableau.HasUnitNodes := by
  rw [ExpRKTableau.hasUnitNodes_iff]; intro i; fin_cases i <;> simp <;> norm_num
theorem expRK4s6Concrete_hasUnitNodes : expRK4s6Concrete.HasUnitNodes := by
  rw [expRK4s6Concrete_def, ExpRKTableau.hasUnitNodes_iff]
  intro i; fin_cases i <;> simp <;> norm_num
theorem expRK5s10Concrete_hasUnitNodes : expRK5s10Concrete.HasUnitNodes := by
  rw [expRK5s10Concrete_def, ExpRKTableau.hasUnitNodes_iff]
  intro i; fin_cases i <;> simp <;> norm_num

section ClosedFormAndParallel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem sum_univ_ten {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ i : Fin 10, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_eight]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue]; abel
private theorem inv_sub_symm (x y : ℝ) : (y - x)⁻¹ = -(x - y)⁻¹ := by rw [← neg_sub x y, inv_neg]
section
variable (c₂ : ℝ) (A : E →L[ℝ] E) (g : ℝ → E → E) (tₙ h : ℝ) (uₙ : E)
theorem expRK2s2Tableau_stage_one : (expRK2s2Tableau c₂).stage A g tₙ h uₙ 1 =
    uₙ + (c₂ * h) • phiSeries 1 ((c₂ * h) • A) (A uₙ + g tₙ uₙ) := by
  rw [ExpRKTableau.stage_eq]; simp
theorem expRK2s2Tableau_step : (expRK2s2Tableau c₂).step A g tₙ h uₙ =
    uₙ + h • phiSeries 1 (h • A) (A uₙ + g tₙ uₙ) +
      (h * c₂⁻¹) • phiSeries 2 (h • A) ((expRK2s2Tableau c₂).stageDefect A g tₙ h uₙ 1) := by
  rw [ExpRKTableau.step_def, Fin.sum_univ_two]; simp [smul_smul]
theorem expRK3s3Tableau_stage_one : (expRK3s3Tableau c₂).stage A g tₙ h uₙ 1 =
    uₙ + (c₂ * h) • phiSeries 1 ((c₂ * h) • A) (A uₙ + g tₙ uₙ) := by
  rw [ExpRKTableau.stage_eq]; simp
theorem expRK3s3Tableau_stage_two : (expRK3s3Tableau c₂).stage A g tₙ h uₙ 2 =
    uₙ + ((2 / 3 : ℝ) * h) • phiSeries 1 (((2 / 3 : ℝ) * h) • A) (A uₙ + g tₙ uₙ) +
      (h * (4 / (9 * c₂))) • phiSeries 2 (((2 / 3 : ℝ) * h) • A)
        ((expRK3s3Tableau c₂).stageDefect A g tₙ h uₙ 1) := by
  rw [ExpRKTableau.stage_eq, Fin.sum_univ_three]; simp [smul_smul]
theorem expRK3s3Tableau_step : (expRK3s3Tableau c₂).step A g tₙ h uₙ =
    uₙ + h • phiSeries 1 (h • A) (A uₙ + g tₙ uₙ) + (h * (3 / 2 : ℝ)) •
      phiSeries 2 (h • A) ((expRK3s3Tableau c₂).stageDefect A g tₙ h uₙ 2) := by
  rw [ExpRKTableau.step_def, Fin.sum_univ_three]; simp [smul_smul]
end
section
variable (A : E →L[ℝ] E) (g : ℝ → E → E) (tₙ h : ℝ) (uₙ : E)
theorem expRK4s5Tableau_stage_one : expRK4s5Tableau.stage A g tₙ h uₙ 1 =
    uₙ + ((1 / 2 : ℝ) * h) • phiSeries 1 (((1 / 2 : ℝ) * h) • A) (A uₙ + g tₙ uₙ) := by
  rw [ExpRKTableau.stage_eq]; simp
theorem expRK4s5Tableau_stage_two : expRK4s5Tableau.stage A g tₙ h uₙ 2 =
    uₙ + ((1 / 2 : ℝ) * h) • phiSeries 1 (((1 / 2 : ℝ) * h) • A) (A uₙ + g tₙ uₙ) +
      h • phiSeries 2 (((1 / 2 : ℝ) * h) • A) (expRK4s5Tableau.stageDefect A g tₙ h uₙ 1) := by
  rw [ExpRKTableau.stage_eq, Fin.sum_univ_five]; simp [smul_smul]
theorem expRK4s5Tableau_stage_three : let D := expRK4s5Tableau.stageDefect A g tₙ h uₙ
    expRK4s5Tableau.stage A g tₙ h uₙ 3 = uₙ + h • phiSeries 1 (h • A) (A uₙ + g tₙ uₙ) +
      h • phiSeries 2 (h • A) (D 1 + D 2) := by
  dsimp only; rw [ExpRKTableau.stage_eq, Fin.sum_univ_five]; simp
theorem expRK4s5Tableau_stage_four : let D := expRK4s5Tableau.stageDefect A g tₙ h uₙ
    expRK4s5Tableau.stage A g tₙ h uₙ 4 =
      uₙ + ((1 / 2 : ℝ) * h) • phiSeries 1 (((1 / 2 : ℝ) * h) • A) (A uₙ + g tₙ uₙ) +
        ((1 / 4 : ℝ) * h) • phiSeries 2 (((1 / 2 : ℝ) * h) • A) (2 • D 1 + 2 • D 2 - D 3) +
        ((1 / 2 : ℝ) * h) • phiSeries 3 (((1 / 2 : ℝ) * h) • A) (-D 1 - D 2 + D 3) +
        ((1 / 4 : ℝ) * h) • phiSeries 2 (h • A) (D 1 + D 2 - D 3) +
        h • phiSeries 3 (h • A) (-D 1 - D 2 + D 3) := by
  dsimp only; rw [ExpRKTableau.stage_eq]; simp [Fin.sum_univ_five, smul_smul]; module
theorem expRK4s5Tableau_step : let D := expRK4s5Tableau.stageDefect A g tₙ h uₙ
    expRK4s5Tableau.step A g tₙ h uₙ = uₙ + h • phiSeries 1 (h • A) (A uₙ + g tₙ uₙ) +
      h • phiSeries 2 (h • A) (-D 3 + 4 • D 4) + h • phiSeries 3 (h • A) (4 • D 3 - 8 • D 4) := by
  dsimp only; rw [ExpRKTableau.step_def, Fin.sum_univ_five]; simp; module
theorem expRK5s8Tableau_stage_one : expRK5s8Tableau.stage A g tₙ h uₙ 1 =
    uₙ + ((1 / 2 : ℝ) * h) • phiSeries 1 (((1 / 2 : ℝ) * h) • A) (A uₙ + g tₙ uₙ) := by
  rw [ExpRKTableau.stage_eq]; simp
theorem expRK5s8Tableau_stage_two : expRK5s8Tableau.stage A g tₙ h uₙ 2 =
    uₙ + ((1 / 2 : ℝ) * h) • phiSeries 1 (((1 / 2 : ℝ) * h) • A) (A uₙ + g tₙ uₙ) +
      ((1 / 2 : ℝ) * h) • phiSeries 2 (((1 / 2 : ℝ) * h) • A)
        (expRK5s8Tableau.stageDefect A g tₙ h uₙ 1) := by
  rw [ExpRKTableau.stage_eq, Fin.sum_univ_eight]; simp [smul_smul, mul_comm h]
theorem expRK5s8Tableau_stage_three : expRK5s8Tableau.stage A g tₙ h uₙ 3 =
    uₙ + ((1 / 4 : ℝ) * h) • phiSeries 1 (((1 / 4 : ℝ) * h) • A) (A uₙ + g tₙ uₙ) +
      ((1 / 8 : ℝ) * h) • phiSeries 2 (((1 / 4 : ℝ) * h) • A)
        (expRK5s8Tableau.stageDefect A g tₙ h uₙ 2) := by
  rw [ExpRKTableau.stage_eq, Fin.sum_univ_eight]; simp [smul_smul, mul_comm h]
theorem expRK5s8Tableau_stage_four : let D := expRK5s8Tableau.stageDefect A g tₙ h uₙ
    expRK5s8Tableau.stage A g tₙ h uₙ 4 =
      uₙ + ((1 / 2 : ℝ) * h) • phiSeries 1 (((1 / 2 : ℝ) * h) • A) (A uₙ + g tₙ uₙ) +
        ((1 / 2 : ℝ) * h) • phiSeries 2 (((1 / 2 : ℝ) * h) • A) (-D 2 + 4 • D 3) +
        h • phiSeries 3 (((1 / 2 : ℝ) * h) • A) (2 • D 2 - 4 • D 3) := by
  dsimp only; rw [ExpRKTableau.stage_eq]; simp [Fin.sum_univ_eight, smul_smul]; module
theorem expRK5s8Tableau_stage_five : let D := expRK5s8Tableau.stageDefect A g tₙ h uₙ
    expRK5s8Tableau.stage A g tₙ h uₙ 5 =
      uₙ + ((1 / 5 : ℝ) * h) • phiSeries 1 (((1 / 5 : ℝ) * h) • A) (A uₙ + g tₙ uₙ) +
        ((1 / 25 : ℝ) * h) • phiSeries 2 (((1 / 5 : ℝ) * h) • A) (8 • D 3 - 2 • D 4) +
        ((1 / 125 : ℝ) * h) • phiSeries 3 (((1 / 5 : ℝ) * h) • A) (-32 • D 3 + 16 • D 4) := by
  dsimp only; rw [ExpRKTableau.stage_eq]; simp [Fin.sum_univ_eight, smul_smul]; module
theorem expRK5s8Tableau_stage_six : let D := expRK5s8Tableau.stageDefect A g tₙ h uₙ
    let A₆ := ((1 / 5 : ℝ) * h) • A; let A₇ := ((2 / 3 : ℝ) * h) • A
    expRK5s8Tableau.stage A g tₙ h uₙ 6 =
      uₙ + ((2 / 3 : ℝ) * h) • phiSeries 1 A₇ (A uₙ + g tₙ uₙ) +
      h • phiSeries 2 A₇ ((-16 / 27 : ℝ) • D 4 + (100 / 27 : ℝ) • D 5) +
      h • phiSeries 3 A₇ ((320 / 81 : ℝ) • D 4 - (800 / 81 : ℝ) • D 5) +
      h • phiSeries 2 A₆ ((-20 / 81 : ℝ) • D 3 + (5 / 243 : ℝ) • D 4 + (125 / 486 : ℝ) • D 5) +
      h • phiSeries 3 A₆ ((16 / 81 : ℝ) • D 3 - (4 / 243 : ℝ) • D 4 - (50 / 243 : ℝ) • D 5) := by
  dsimp only; rw [ExpRKTableau.stage_eq]; simp [Fin.sum_univ_eight, smul_smul]; module
theorem expRK5s8Tableau_stage_seven : let D := expRK5s8Tableau.stageDefect A g tₙ h uₙ
    let A₆ := ((1 / 5 : ℝ) * h) • A; let A₇ := ((2 / 3 : ℝ) * h) • A
    expRK5s8Tableau.stage A g tₙ h uₙ 7 = uₙ + h • phiSeries 1 (h • A) (A uₙ + g tₙ uₙ) +
      h • phiSeries 2 (h • A) ((-16 / 3 : ℝ) • D 4 + (250 / 21 : ℝ) • D 5 + (27 / 14 : ℝ) • D 6) +
      h • phiSeries 3 (h • A) ((208 / 3 : ℝ) • D 4 - (250 / 3 : ℝ) • D 5 - (27 : ℝ) • D 6) +
      h • phiSeries 4 (h • A) ((-240 : ℝ) • D 4 + (1500 / 7 : ℝ) • D 5 + (810 / 7 : ℝ) • D 6) +
      h • phiSeries 2 A₆ ((-4 / 7 : ℝ) • D 4 + (25 / 49 : ℝ) • D 5 + (27 / 98 : ℝ) • D 6) +
      h • phiSeries 3 A₆ ((8 / 5 : ℝ) • D 4 - (10 / 7 : ℝ) • D 5 - (27 / 35 : ℝ) • D 6) +
      h • phiSeries 4 A₆ ((-48 / 35 : ℝ) • D 4 + (60 / 49 : ℝ) • D 5 + (162 / 245 : ℝ) • D 6) +
      h • phiSeries 2 A₇ ((-288 / 35 : ℝ) • D 4 + (360 / 49 : ℝ) • D 5 + (972 / 245 : ℝ) • D 6) +
      h • phiSeries 3 A₇ ((384 / 5 : ℝ) • D 4 - (480 / 7 : ℝ) • D 5 - (1296 / 35 : ℝ) • D 6) +
      h • phiSeries 4 A₇
        ((-1536 / 7 : ℝ) • D 4 + (9600 / 49 : ℝ) • D 5 + (5184 / 49 : ℝ) • D 6) := by
  dsimp only; rw [ExpRKTableau.stage_eq]; simp [Fin.sum_univ_eight, smul_smul]; module
theorem expRK5s8Tableau_step : let D := expRK5s8Tableau.stageDefect A g tₙ h uₙ
    expRK5s8Tableau.step A g tₙ h uₙ = uₙ + h • phiSeries 1 (h • A) (A uₙ + g tₙ uₙ) +
      h • phiSeries 2 (h • A) ((125 / 14 : ℝ) • D 5 - (27 / 14 : ℝ) • D 6 + (1 / 2 : ℝ) • D 7) +
      h • phiSeries 3 (h • A) ((-625 / 14 : ℝ) • D 5 + (162 / 7 : ℝ) • D 6 - (13 / 2 : ℝ) • D 7) +
      h • phiSeries 4 (h • A)
        ((1125 / 14 : ℝ) • D 5 - (405 / 7 : ℝ) • D 6 + (45 / 2 : ℝ) • D 7) := by
  dsimp only; rw [ExpRKTableau.step_def, Fin.sum_univ_eight]; simp; module
end
section
variable (c₂ c₃ c₄ c₅ c₆ : ℝ) (A : E →L[ℝ] E) (g : ℝ → E → E) (tₙ h : ℝ) (uₙ : E)
theorem expRK4s6Tableau_stage_one : (expRK4s6Tableau c₂ c₃ c₄ c₅ c₆).stage A g tₙ h uₙ 1 =
    uₙ + (c₂ * h) • phiSeries 1 ((c₂ * h) • A) (A uₙ + g tₙ uₙ) := by
  rw [ExpRKTableau.stage_eq]; simp
theorem expRK4s6Tableau_stage_two_three {k : Fin 6} (hk : k = 2 ∨ k = 3) :
    let T := expRK4s6Tableau c₂ c₃ c₄ c₅ c₆
    T.stage A g tₙ h uₙ k = uₙ + (T.c k * h) • phiSeries 1 ((T.c k * h) • A) (A uₙ + g tₙ uₙ) +
      ((T.c k ^ 2 / c₂) * h) • phiSeries 2 ((T.c k * h) • A) (T.stageDefect A g tₙ h uₙ 1) := by
  dsimp only; rcases hk with rfl | rfl <;>
    · rw [ExpRKTableau.stage_eq, Fin.sum_univ_six]; simp [smul_smul]; ring_nf
theorem expRK4s6Tableau_stage_four_five {j : Fin 6} (hj : j = 4 ∨ j = 5) :
    let T := expRK4s6Tableau c₂ c₃ c₄ c₅ c₆; let D := T.stageDefect A g tₙ h uₙ
    T.stage A g tₙ h uₙ j = uₙ + (T.c j * h) • phiSeries 1 ((T.c j * h) • A) (A uₙ + g tₙ uₙ) +
      ((T.c j ^ 2 / (c₃ - c₄)) * h) • phiSeries 2 ((T.c j * h) • A)
        ((-c₄ / c₃) • D 2 + (c₃ / c₄) • D 3) +
      ((2 * T.c j ^ 3 / (c₃ - c₄)) * h) • phiSeries 3 ((T.c j * h) • A)
        (c₃⁻¹ • D 2 - c₄⁻¹ • D 3) := by
  dsimp only; have hs := inv_sub_symm c₃ c₄; rcases hj with rfl | rfl <;>
    · rw [ExpRKTableau.stage_eq, Fin.sum_univ_six]; simp [smul_smul, div_eq_mul_inv, hs]; module
theorem expRK4s6Tableau_step : let T := expRK4s6Tableau c₂ c₃ c₄ c₅ c₆
    let D := T.stageDefect A g tₙ h uₙ
    T.step A g tₙ h uₙ = uₙ + h • phiSeries 1 (h • A) (A uₙ + g tₙ uₙ) +
      (h / (c₅ - c₆)) • phiSeries 2 (h • A) ((-c₆ / c₅) • D 4 + (c₅ / c₆) • D 5) +
      ((2 / (c₅ - c₆)) * h) • phiSeries 3 (h • A) (c₅⁻¹ • D 4 - c₆⁻¹ • D 5) := by
  dsimp only; rw [ExpRKTableau.step_def, Fin.sum_univ_six]
  simp [div_eq_mul_inv, inv_sub_symm c₅ c₆]; module
end
section
variable (c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ) (A : E →L[ℝ] E) (g : ℝ → E → E) (tₙ h : ℝ) (uₙ : E)
theorem expRK5s10Tableau_stage_one : (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).stage
    A g tₙ h uₙ 1 = uₙ + (c₂ * h) • phiSeries 1 ((c₂ * h) • A) (A uₙ + g tₙ uₙ) := by
  rw [ExpRKTableau.stage_eq]; simp
theorem expRK5s10Tableau_stage_two_three {ℓ : Fin 10} (hℓ : ℓ = 2 ∨ ℓ = 3) :
    let T := expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀
    T.stage A g tₙ h uₙ ℓ = uₙ + (T.c ℓ * h) • phiSeries 1 ((T.c ℓ * h) • A) (A uₙ + g tₙ uₙ) +
      ((T.c ℓ ^ 2 / c₂) * h) • phiSeries 2 ((T.c ℓ * h) • A) (T.stageDefect A g tₙ h uₙ 1) := by
  dsimp only; rcases hℓ with rfl | rfl <;>
    · rw [ExpRKTableau.stage_eq, sum_univ_ten]; simp [smul_smul]; ring_nf
theorem expRK5s10Tableau_stage_four_to_six {m : Fin 10} (hm : m = 4 ∨ m = 5 ∨ m = 6) :
    let T := expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀; let D := T.stageDefect A g tₙ h uₙ
    T.stage A g tₙ h uₙ m = uₙ + (T.c m * h) • phiSeries 1 ((T.c m * h) • A) (A uₙ + g tₙ uₙ) +
      (T.c m ^ 2 * h) • phiSeries 2 ((T.c m * h) • A)
        ((c₄ / (c₃ * (c₄ - c₃))) • D 2 + (c₃ / (c₄ * (c₃ - c₄))) • D 3) +
      (T.c m ^ 3 * h) • phiSeries 3 ((T.c m * h) • A)
        ((2 / (c₃ * (c₃ - c₄))) • D 2 - (2 / (c₄ * (c₃ - c₄))) • D 3) := by
  dsimp only; have hs := inv_sub_symm c₃ c₄; rcases hm with rfl | rfl | rfl <;>
    · rw [ExpRKTableau.stage_eq, sum_univ_ten]; simp [smul_smul, div_eq_mul_inv, hs]; module
theorem expRK5s10Tableau_stage_seven_to_nine {q : Fin 10} (hq : q = 7 ∨ q = 8 ∨ q = 9) :
    let T := expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀; let D := T.stageDefect A g tₙ h uₙ
    T.stage A g tₙ h uₙ q = uₙ + (T.c q * h) • phiSeries 1 ((T.c q * h) • A) (A uₙ + g tₙ uₙ) +
      (T.c q ^ 2 * h) • phiSeries 2 ((T.c q * h) • A)
        (alphaCoeff c₅ c₆ c₇ • D 4 + alphaCoeff c₆ c₅ c₇ • D 5 + alphaCoeff c₇ c₅ c₆ • D 6) -
      (T.c q ^ 3 * h) • phiSeries 3 ((T.c q * h) • A)
        (betaCoeff c₅ c₆ c₇ • D 4 + betaCoeff c₆ c₅ c₇ • D 5 + betaCoeff c₇ c₅ c₆ • D 6) +
      (T.c q ^ 4 * h) • phiSeries 4 ((T.c q * h) • A)
        (gammaCoeff c₅ c₆ c₇ • D 4 + gammaCoeff c₆ c₅ c₇ • D 5 + gammaCoeff c₇ c₅ c₆ • D 6) := by
  dsimp only; rcases hq with rfl | rfl | rfl <;>
    · rw [ExpRKTableau.stage_eq, sum_univ_ten]; simp [smul_smul]; module
theorem expRK5s10Tableau_step : let T := expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀
    let D := T.stageDefect A g tₙ h uₙ
    T.step A g tₙ h uₙ = uₙ + h • phiSeries 1 (h • A) (A uₙ + g tₙ uₙ) + h • phiSeries 2 (h • A)
        (alphaCoeff c₈ c₉ c₁₀ • D 7 + alphaCoeff c₉ c₈ c₁₀ • D 8 + alphaCoeff c₁₀ c₈ c₉ • D 9) -
      h • phiSeries 3 (h • A)
        (betaCoeff c₈ c₉ c₁₀ • D 7 + betaCoeff c₉ c₈ c₁₀ • D 8 + betaCoeff c₁₀ c₈ c₉ • D 9) +
      h • phiSeries 4 (h • A) (gammaCoeff c₈ c₉ c₁₀ • D 7 + gammaCoeff c₉ c₈ c₁₀ • D 8 +
        gammaCoeff c₁₀ c₈ c₉ • D 9) := by
  dsimp only; rw [ExpRKTableau.step_def, sum_univ_ten]; simp; module
end
/-- Support-based stage invariance: `T.stage` at `i` depends only on `g tₙ uₙ` and predecessors
`j < i` with `T.a i j ≠ 0`. -/
theorem stage_congr_of_support {s : ℕ} (T : ExpRKTableau s) (A : E →L[ℝ] E) (g₁ g₂ : ℝ → E → E)
    (tₙ h : ℝ) (uₙ : E) (i : Fin s) (hg0 : g₁ tₙ uₙ = g₂ tₙ uₙ)
    (hdep : ∀ j : Fin s, (j : ℕ) < (i : ℕ) → T.a i j ≠ 0 →
      T.stage A g₁ tₙ h uₙ j = T.stage A g₂ tₙ h uₙ j ∧
        g₁ (tₙ + T.c j * h) (T.stage A g₁ tₙ h uₙ j) =
          g₂ (tₙ + T.c j * h) (T.stage A g₁ tₙ h uₙ j)) :
    T.stage A g₁ tₙ h uₙ i = T.stage A g₂ tₙ h uₙ i := by
  rw [ExpRKTableau.stage_eq, ExpRKTableau.stage_eq, hg0]; congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with hlt <;> [skip; rfl]
  by_cases ha : T.a i j = 0; · simp [ha]
  obtain ⟨hs, hg⟩ := hdep j hlt ha
  rw [ExpRKTableau.stageDefect_def, ExpRKTableau.stageDefect_def, hg0, ← hs, hg]
/-- Semigroup counterpart of `stage_congr_of_support`. -/
theorem semigroupStage_congr_of_support {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {s : ℕ} (T : ExpRKTableau s) (S : StronglyContinuousSemigroup X)
    (g₁ g₂ : ℝ → X → X) (tₙ h : ℝ) (uₙ : X) (i : Fin s) (hg0 : g₁ tₙ uₙ = g₂ tₙ uₙ)
    (hdep : ∀ j : Fin s, (j : ℕ) < (i : ℕ) → T.a i j ≠ 0 →
      T.semigroupStage S g₁ tₙ h uₙ j = T.semigroupStage S g₂ tₙ h uₙ j ∧
        g₁ (tₙ + T.c j * h) (T.semigroupStage S g₁ tₙ h uₙ j) =
          g₂ (tₙ + T.c j * h) (T.semigroupStage S g₁ tₙ h uₙ j)) :
    T.semigroupStage S g₁ tₙ h uₙ i = T.semigroupStage S g₂ tₙ h uₙ i := by
  rw [ExpRKTableau.semigroupStage_eq, ExpRKTableau.semigroupStage_eq, hg0]; congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with hlt <;> [skip; rfl]
  by_cases ha : T.a i j = 0; · simp [ha]
  obtain ⟨hs, hg⟩ := hdep j hlt ha
  rw [ExpRKTableau.semigroupStageDefect_def, ExpRKTableau.semigroupStageDefect_def, hg0, ← hs, hg]
/-- Remark 4.1 sparsity for `expRK4s6`: `a_{4,3} = a_{5,2} = a_{6,2} = a_{6,5} = 0`. -/
theorem expRK4s6Tableau_sparsity (c₂ c₃ c₄ c₅ c₆ : ℝ) : let T := expRK4s6Tableau c₂ c₃ c₄ c₅ c₆
    T.a 3 2 = 0 ∧ T.a 4 1 = 0 ∧ T.a 5 1 = 0 ∧ T.a 5 4 = 0 := by simp
section
variable (c₂ c₃ c₄ c₅ c₆ : ℝ) (A : E →L[ℝ] E) (g₁ g₂ : ℝ → E → E) (tₙ h : ℝ) (uₙ : E)
/-- Parallelism in `expRK4s6` (`{U_{n3}, U_{n4}}` and `{U_{n5}, U_{n6}}`). -/
theorem expRK4s6Tableau_stage_three_indep (hg0 : g₁ tₙ uₙ = g₂ tₙ uₙ)
    (hg1 : g₁ (tₙ + c₂ * h) ((expRK4s6Tableau c₂ c₃ c₄ c₅ c₆).stage A g₁ tₙ h uₙ 1) =
      g₂ (tₙ + c₂ * h) ((expRK4s6Tableau c₂ c₃ c₄ c₅ c₆).stage A g₁ tₙ h uₙ 1)) :
    (expRK4s6Tableau c₂ c₃ c₄ c₅ c₆).stage A g₁ tₙ h uₙ 3 =
      (expRK4s6Tableau c₂ c₃ c₄ c₅ c₆).stage A g₂ tₙ h uₙ 3 := by
  refine stage_congr_of_support _ A g₁ g₂ tₙ h uₙ 3 hg0 fun j _ ha ↦ ?_
  obtain rfl : j = 1 := by fin_cases j <;> first | rfl | simp at ha
  exact ⟨by rw [expRK4s6Tableau_stage_one, expRK4s6Tableau_stage_one, hg0], by simpa using hg1⟩
theorem expRK4s6Tableau_stage_four_five_indep {j : Fin 6} (hj : j = 4 ∨ j = 5)
    (hg0 : g₁ tₙ uₙ = g₂ tₙ uₙ) (hprev : let T := expRK4s6Tableau c₂ c₃ c₄ c₅ c₆
      ∀ k : Fin 6, (k = 2 ∨ k = 3) → T.stage A g₁ tₙ h uₙ k = T.stage A g₂ tₙ h uₙ k ∧
        g₁ (tₙ + T.c k * h) (T.stage A g₁ tₙ h uₙ k) =
          g₂ (tₙ + T.c k * h) (T.stage A g₁ tₙ h uₙ k)) :
    (expRK4s6Tableau c₂ c₃ c₄ c₅ c₆).stage A g₁ tₙ h uₙ j =
      (expRK4s6Tableau c₂ c₃ c₄ c₅ c₆).stage A g₂ tₙ h uₙ j := by
  refine stage_congr_of_support _ A g₁ g₂ tₙ h uₙ j hg0 fun k _ ha ↦ ?_
  rcases hj with rfl | rfl <;> fin_cases k <;> first | exact hprev _ (by decide) | simp at ha
end
/-- Remark 4.2 sparsity for `expRK5s10` (`(4.17)`, `(4.19)`, `(4.22)`, plus parallel stage
choices `a_{4,3} = 0` and `a_{6,5} = a_{7,5} = a_{7,6} = 0`). -/
theorem expRK5s10Tableau_sparsity (c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ) :
    let T := expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀
    T.a 3 2 = 0 ∧ (T.a 4 1 = 0 ∧ T.a 5 1 = 0 ∧ T.a 6 1 = 0) ∧
      (T.a 5 4 = 0 ∧ T.a 6 4 = 0 ∧ T.a 6 5 = 0) ∧ (T.a 7 1 = 0 ∧ T.a 7 2 = 0 ∧ T.a 7 3 = 0 ∧
        T.a 8 1 = 0 ∧ T.a 8 2 = 0 ∧ T.a 8 3 = 0 ∧ T.a 9 1 = 0 ∧ T.a 9 2 = 0 ∧ T.a 9 3 = 0) ∧
      (T.a 8 7 = 0 ∧ T.a 9 7 = 0 ∧ T.a 9 8 = 0) := by simp
section
variable (c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ) (A : E →L[ℝ] E) (g₁ g₂ : ℝ → E → E) (tₙ h : ℝ)
  (uₙ : E)
/-- Parallelism in `expRK5s10`: `{U_{n3}, U_{n4}}`, `{U_{n5}, U_{n6}, U_{n7}}`, and
`{U_{n8}, U_{n9}, U_{n10}}` mutual independence. -/
theorem expRK5s10Tableau_stage_three_indep (hg0 : g₁ tₙ uₙ = g₂ tₙ uₙ)
    (hg1 : let T := expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀
      g₁ (tₙ + c₂ * h) (T.stage A g₁ tₙ h uₙ 1) = g₂ (tₙ + c₂ * h) (T.stage A g₁ tₙ h uₙ 1)) :
    (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).stage A g₁ tₙ h uₙ 3 =
      (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).stage A g₂ tₙ h uₙ 3 := by
  refine stage_congr_of_support _ A g₁ g₂ tₙ h uₙ 3 hg0 fun j _ ha ↦ ?_
  obtain rfl : j = 1 := by fin_cases j <;> first | rfl | simp at ha
  exact ⟨by rw [expRK5s10Tableau_stage_one, expRK5s10Tableau_stage_one, hg0], by simpa using hg1⟩
theorem expRK5s10Tableau_stage_mid_indep {m : Fin 10} (hm : m = 4 ∨ m = 5 ∨ m = 6)
    (hg0 : g₁ tₙ uₙ = g₂ tₙ uₙ) (hprev : let T := expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀
      ∀ j : Fin 10, (j = 2 ∨ j = 3) → T.stage A g₁ tₙ h uₙ j = T.stage A g₂ tₙ h uₙ j ∧
        g₁ (tₙ + T.c j * h) (T.stage A g₁ tₙ h uₙ j) =
          g₂ (tₙ + T.c j * h) (T.stage A g₁ tₙ h uₙ j)) :
    (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).stage A g₁ tₙ h uₙ m =
      (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).stage A g₂ tₙ h uₙ m := by
  refine stage_congr_of_support _ A g₁ g₂ tₙ h uₙ m hg0 fun j _ ha ↦ ?_
  rcases hm with rfl | rfl | rfl <;> fin_cases j <;>
    first | exact hprev _ (by decide) | simp at ha
theorem expRK5s10Tableau_stage_high_indep {q : Fin 10} (hq : q = 7 ∨ q = 8 ∨ q = 9)
    (hg0 : g₁ tₙ uₙ = g₂ tₙ uₙ) (hmid : let T := expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀
      ∀ j : Fin 10, (j = 4 ∨ j = 5 ∨ j = 6) → T.stage A g₁ tₙ h uₙ j = T.stage A g₂ tₙ h uₙ j ∧
        g₁ (tₙ + T.c j * h) (T.stage A g₁ tₙ h uₙ j) =
          g₂ (tₙ + T.c j * h) (T.stage A g₁ tₙ h uₙ j)) :
    (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).stage A g₁ tₙ h uₙ q =
      (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).stage A g₂ tₙ h uₙ q := by
  refine stage_congr_of_support _ A g₁ g₂ tₙ h uₙ q hg0 fun j _ ha ↦ ?_
  rcases hq with rfl | rfl | rfl <;> fin_cases j <;> first | exact hmid _ (by decide) | simp at ha
end
end ClosedFormAndParallel

/-! ### 4. Section 5 `phipmComb` Implementation Equivalences (`(5.1)`–`(5.3)`) -/
section PhipmEquivalences
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem phipmComb_fin2 (A : E →L[ℝ] E) (h ρ : ℝ) (v₀ v₁ : E) :
    phipmComb (h • A) ρ ![v₀, v₁] =
      phiSeries 0 ((ρ * h) • A) v₀ + ρ • phiSeries 1 ((ρ * h) • A) v₁ := by
  rw [phipmComb_smul, Fin.sum_univ_two]; simp
private theorem phipmComb_fin3 (A : E →L[ℝ] E) (h ρ : ℝ) (v₀ v₁ v₂ : E) :
    phipmComb (h • A) ρ ![v₀, v₁, v₂] = phiSeries 0 ((ρ * h) • A) v₀ +
      ρ • phiSeries 1 ((ρ * h) • A) v₁ + (ρ ^ 2) • phiSeries 2 ((ρ * h) • A) v₂ := by
  rw [phipmComb_smul, Fin.sum_univ_three]; simp [add_assoc]
private theorem phipmComb_fin4 (A : E →L[ℝ] E) (h ρ : ℝ) (v₀ v₁ v₂ v₃ : E) :
    phipmComb (h • A) ρ ![v₀, v₁, v₂, v₃] = phiSeries 0 ((ρ * h) • A) v₀ +
      ρ • phiSeries 1 ((ρ * h) • A) v₁ + (ρ ^ 2) • phiSeries 2 ((ρ * h) • A) v₂ +
      (ρ ^ 3) • phiSeries 3 ((ρ * h) • A) v₃ := by
  rw [phipmComb_smul, Fin.sum_univ_four]; simp [add_assoc]
private theorem phipmComb_fin5 (A : E →L[ℝ] E) (h ρ : ℝ) (v₀ v₁ v₂ v₃ v₄ : E) :
    phipmComb (h • A) ρ ![v₀, v₁, v₂, v₃, v₄] = phiSeries 0 ((ρ * h) • A) v₀ +
      ρ • phiSeries 1 ((ρ * h) • A) v₁ + (ρ ^ 2) • phiSeries 2 ((ρ * h) • A) v₂ +
      (ρ ^ 3) • phiSeries 3 ((ρ * h) • A) v₃ + (ρ ^ 4) • phiSeries 4 ((ρ * h) • A) v₄ := by
  rw [phipmComb_smul, Fin.sum_univ_five]; simp [add_assoc]
section
variable (A : E →L[ℝ] E) (g : ℝ → E → E) (tₙ h : ℝ) (uₙ : E)
theorem expRK4s5_phipm_i : uₙ + phipmComb (h • A) (1 / 2) ![0, h • (A uₙ + g tₙ uₙ)] =
    expRK4s5Tableau.stage A g tₙ h uₙ 1 := by
  rw [expRK4s5Tableau_stage_one, phipmComb_fin2]; simp [smul_smul, mul_comm]
theorem expRK4s5_phipm_ii : let d := fun j ↦ h • expRK4s5Tableau.stageDefect A g tₙ h uₙ j
    uₙ + phipmComb (h • A) (1 / 2) ![0, h • (A uₙ + g tₙ uₙ), ((1 / 2 : ℝ) ^ 2)⁻¹ • d 1] =
      expRK4s5Tableau.stage A g tₙ h uₙ 2 := by
  dsimp only; rw [expRK4s5Tableau_stage_two, phipmComb_fin3]; simp [smul_smul, div_eq_mul_inv]
  module
theorem expRK4s5_phipm_iii : let d := fun j ↦ h • expRK4s5Tableau.stageDefect A g tₙ h uₙ j
    uₙ + phipmComb (h • A) 1 ![0, h • (A uₙ + g tₙ uₙ), d 1 + d 2] =
      expRK4s5Tableau.stage A g tₙ h uₙ 3 := by
  dsimp only; rw [expRK4s5Tableau_stage_three, phipmComb_fin3]; simp [smul_smul]; module
theorem expRK4s5_phipm_iv_v : let d := fun j ↦ h • expRK4s5Tableau.stageDefect A g tₙ h uₙ j
    let V₁ : Fin 4 → E := ![0, h • (A uₙ + g tₙ uₙ), 2 • d 1 + 2 • d 2 - d 3,
      ((1 / 2 : ℝ) ^ 2)⁻¹ • (-d 1 - d 2 + d 3)]
    let V₂ : Fin 4 → E := ![0, 0, (1 / 4 : ℝ) • (d 1 + d 2 - d 3), -d 1 - d 2 + d 3]
    uₙ + phipmComb (h • A) (1 / 2) V₁ + phipmComb (h • A) 1 V₂ =
      expRK4s5Tableau.stage A g tₙ h uₙ 4 := by
  dsimp only; rw [expRK4s5Tableau_stage_four, phipmComb_fin4, phipmComb_fin4]
  simp [smul_smul, div_eq_mul_inv]; module
/-- Repaired step (vi) for `expRK4s5` (`-d₄ + 4 d₅`). -/
theorem expRK4s5_phipm_vi : let d := fun j ↦ h • expRK4s5Tableau.stageDefect A g tₙ h uₙ j
    uₙ + phipmComb (h • A) 1 ![0, h • (A uₙ + g tₙ uₙ), -d 3 + 4 • d 4, 4 • d 3 - 8 • d 4] =
      expRK4s5Tableau.step A g tₙ h uₙ := by
  dsimp only; rw [expRK4s5Tableau_step, phipmComb_fin4]; simp [smul_smul]; module
theorem expRK5s8_phipm_i : uₙ + phipmComb (h • A) (1 / 2) ![0, h • (A uₙ + g tₙ uₙ)] =
    expRK5s8Tableau.stage A g tₙ h uₙ 1 := by
  rw [expRK5s8Tableau_stage_one, phipmComb_fin2]; simp [smul_smul, mul_comm]
/-- Repaired §5 `(ii)` for `expRK5s8` (includes factor `1/2` from `(2.8)` `:231`, omitted
at `:771`). -/
theorem expRK5s8_phipm_ii : let d := fun j ↦ h • expRK5s8Tableau.stageDefect A g tₙ h uₙ j
    uₙ + phipmComb (h • A) (1 / 2) ![0, h • (A uₙ + g tₙ uₙ), ((1 / 2 : ℝ) / (1 / 2) ^ 2) • d 1] =
      expRK5s8Tableau.stage A g tₙ h uₙ 2 := by
  dsimp only; rw [expRK5s8Tableau_stage_two, phipmComb_fin3]; simp [smul_smul, div_eq_mul_inv]
  module
/-- Repaired §5 `(iii)` for `expRK5s8` (includes factor `1/8` from `(2.8)` `:232`, omitted
at `:774`). -/
theorem expRK5s8_phipm_iii : let d := fun j ↦ h • expRK5s8Tableau.stageDefect A g tₙ h uₙ j
    uₙ + phipmComb (h • A) (1 / 4) ![0, h • (A uₙ + g tₙ uₙ), ((1 / 8 : ℝ) / (1 / 4) ^ 2) • d 2] =
      expRK5s8Tableau.stage A g tₙ h uₙ 3 := by
  dsimp only; rw [expRK5s8Tableau_stage_three, phipmComb_fin3]; simp [smul_smul, div_eq_mul_inv]
  module
/-- Repaired §5 `(iv)` for `expRK5s8` (includes factor `1/2` in `v₂` from `(2.8)` `:234`,
omitted at `:777`). -/
theorem expRK5s8_phipm_iv : let d := fun j ↦ h • expRK5s8Tableau.stageDefect A g tₙ h uₙ j
    uₙ + phipmComb (h • A) (1 / 2) ![0, h • (A uₙ + g tₙ uₙ),
        ((1 / 2 : ℝ) / (1 / 2) ^ 2) • (-d 2 + 4 • d 3),
        ((1 / 2 : ℝ) ^ 3)⁻¹ • (2 • d 2 - 4 • d 3)] = expRK5s8Tableau.stage A g tₙ h uₙ 4 := by
  dsimp only; rw [expRK5s8Tableau_stage_four, phipmComb_fin4]; simp [smul_smul, div_eq_mul_inv]
  module
/-- Repaired §5 `(v)` for `expRK5s8` (includes factors `1/25` and `1/125` from `(2.8)`
`:237–238`, omitted at `:780`). -/
theorem expRK5s8_phipm_v : let d := fun j ↦ h • expRK5s8Tableau.stageDefect A g tₙ h uₙ j
    uₙ + phipmComb (h • A) (1 / 5) ![0, h • (A uₙ + g tₙ uₙ), ((1 / 25 : ℝ) / (1 / 5) ^ 2) •
      (8 • d 3 - 2 • d 4), ((1 / 125 : ℝ) / (1 / 5) ^ 3) • (-32 • d 3 + 16 • d 4)] =
      expRK5s8Tableau.stage A g tₙ h uₙ 5 := by
  dsimp only; rw [expRK5s8Tableau_stage_five, phipmComb_fin4]; simp [smul_smul, div_eq_mul_inv]
  module
theorem expRK5s8_phipm_vi_vii : let d := fun j ↦ h • expRK5s8Tableau.stageDefect A g tₙ h uₙ j
    let V₁ : Fin 4 → E := ![0, h • (A uₙ + g tₙ uₙ),
      ((2 / 3 : ℝ) ^ 2)⁻¹ • ((-16 / 27 : ℝ) • d 4 + (100 / 27 : ℝ) • d 5),
      ((2 / 3 : ℝ) ^ 3)⁻¹ • ((320 / 81 : ℝ) • d 4 - (800 / 81 : ℝ) • d 5)]
    let V₂ : Fin 4 → E := ![0, 0,
      ((1 / 5 : ℝ) ^ 2)⁻¹ • ((-20 / 81 : ℝ) • d 3 + (5 / 243 : ℝ) • d 4 + (125 / 486 : ℝ) • d 5),
      ((1 / 5 : ℝ) ^ 3)⁻¹ • ((16 / 81 : ℝ) • d 3 - (4 / 243 : ℝ) • d 4 - (50 / 243 : ℝ) • d 5)]
    uₙ + phipmComb (h • A) (2 / 3) V₁ + phipmComb (h • A) (1 / 5) V₂ =
      expRK5s8Tableau.stage A g tₙ h uₙ 6 := by
  dsimp only; rw [expRK5s8Tableau_stage_six, phipmComb_fin4, phipmComb_fin4]
  simp [smul_smul, div_eq_mul_inv]; module
theorem expRK5s8_phipm_viii_x : let d := fun j ↦ h • expRK5s8Tableau.stageDefect A g tₙ h uₙ j
    let V₁ : Fin 5 → E := ![0, h • (A uₙ + g tₙ uₙ),
      (-16 / 3 : ℝ) • d 4 + (250 / 21 : ℝ) • d 5 + (27 / 14 : ℝ) • d 6,
      (208 / 3 : ℝ) • d 4 - (250 / 3 : ℝ) • d 5 - (27 : ℝ) • d 6,
      (-240 : ℝ) • d 4 + (1500 / 7 : ℝ) • d 5 + (810 / 7 : ℝ) • d 6]
    let V₂ : Fin 5 → E := ![0, 0,
      ((1 / 5 : ℝ) ^ 2)⁻¹ • ((-4 / 7 : ℝ) • d 4 + (25 / 49 : ℝ) • d 5 + (27 / 98 : ℝ) • d 6),
      ((1 / 5 : ℝ) ^ 3)⁻¹ • ((8 / 5 : ℝ) • d 4 - (10 / 7 : ℝ) • d 5 - (27 / 35 : ℝ) • d 6),
      ((1 / 5 : ℝ) ^ 4)⁻¹ • ((-48 / 35 : ℝ) • d 4 + (60 / 49 : ℝ) • d 5 + (162 / 245 : ℝ) • d 6)]
    let V₃ : Fin 5 → E := ![0, 0, ((2 / 3 : ℝ) ^ 2)⁻¹ • ((-288 / 35 : ℝ) • d 4 +
        (360 / 49 : ℝ) • d 5 + (972 / 245 : ℝ) • d 6),
      ((2 / 3 : ℝ) ^ 3)⁻¹ • ((384 / 5 : ℝ) • d 4 - (480 / 7 : ℝ) • d 5 - (1296 / 35 : ℝ) • d 6),
      ((2 / 3 : ℝ) ^ 4)⁻¹ •
        ((-1536 / 7 : ℝ) • d 4 + (9600 / 49 : ℝ) • d 5 + (5184 / 49 : ℝ) • d 6)]
    uₙ + phipmComb (h • A) 1 V₁ + phipmComb (h • A) (1 / 5) V₂ + phipmComb (h • A) (2 / 3) V₃ =
      expRK5s8Tableau.stage A g tₙ h uₙ 7 := by
  dsimp only; rw [expRK5s8Tableau_stage_seven, phipmComb_fin5, phipmComb_fin5, phipmComb_fin5]
  simp [smul_smul, div_eq_mul_inv]; module
theorem expRK5s8_phipm_xi : let d := fun j ↦ h • expRK5s8Tableau.stageDefect A g tₙ h uₙ j
    let V : Fin 5 → E := ![0, h • (A uₙ + g tₙ uₙ),
      (125 / 14 : ℝ) • d 5 - (27 / 14 : ℝ) • d 6 + (1 / 2 : ℝ) • d 7,
      (-625 / 14 : ℝ) • d 5 + (162 / 7 : ℝ) • d 6 - (13 / 2 : ℝ) • d 7,
      (1125 / 14 : ℝ) • d 5 - (405 / 7 : ℝ) • d 6 + (45 / 2 : ℝ) • d 7]
    uₙ + phipmComb (h • A) 1 V = expRK5s8Tableau.step A g tₙ h uₙ := by
  dsimp only; rw [expRK5s8Tableau_step, phipmComb_fin5]; simp [smul_smul, div_eq_mul_inv]
  module
end
section
variable (c₂ c₃ c₄ c₅ c₆ : ℝ) (A : E →L[ℝ] E) (g : ℝ → E → E) (tₙ h : ℝ) (uₙ : E)
theorem expRK4s6_phipm_i : uₙ + phipmComb (h • A) c₂ ![0, h • (A uₙ + g tₙ uₙ)] =
    (expRK4s6Tableau c₂ c₃ c₄ c₅ c₆).stage A g tₙ h uₙ 1 := by
  rw [expRK4s6Tableau_stage_one, phipmComb_fin2]; simp [smul_smul]
theorem expRK4s6_phipm_ii {k : Fin 6} (hk : k = 2 ∨ k = 3) :
    let T := expRK4s6Tableau c₂ c₃ c₄ c₅ c₆; let d := fun j ↦ h • T.stageDefect A g tₙ h uₙ j
    uₙ + phipmComb (h • A) (T.c k) ![0, h • (A uₙ + g tₙ uₙ), c₂⁻¹ • d 1] =
      T.stage A g tₙ h uₙ k := by
  dsimp only; rw [expRK4s6Tableau_stage_two_three (hk := hk), phipmComb_fin3]
  simp [smul_smul, div_eq_mul_inv]; module
/-- Repaired simultaneous step (iii) for `expRK4s6` (factor `2` in `φ₃`). -/
theorem expRK4s6_phipm_iii {j : Fin 6} (hj : j = 4 ∨ j = 5) :
    let T := expRK4s6Tableau c₂ c₃ c₄ c₅ c₆; let d := fun j ↦ h • T.stageDefect A g tₙ h uₙ j
    let V : Fin 4 → E := ![0, h • (A uₙ + g tₙ uₙ),
      (-c₄ / ((c₃ - c₄) * c₃)) • d 2 + (c₃ / ((c₃ - c₄) * c₄)) • d 3,
      (2 : ℝ) • ((1 / ((c₃ - c₄) * c₃)) • d 2 - (1 / ((c₃ - c₄) * c₄)) • d 3)]
    uₙ + phipmComb (h • A) (T.c j) V = T.stage A g tₙ h uₙ j := by
  dsimp only; rw [expRK4s6Tableau_stage_four_five (hj := hj), phipmComb_fin4]
  simp [smul_smul, div_eq_mul_inv]; module
theorem expRK4s6_phipm_iv : let T := expRK4s6Tableau c₂ c₃ c₄ c₅ c₆
    let d := fun j ↦ h • T.stageDefect A g tₙ h uₙ j
    let V : Fin 4 → E := ![0, h • (A uₙ + g tₙ uₙ),
      (1 / (c₅ - c₆)) • ((-c₆ / c₅) • d 4 + (c₅ / c₆) • d 5),
      (2 / (c₅ - c₆)) • (c₅⁻¹ • d 4 - c₆⁻¹ • d 5)]
    uₙ + phipmComb (h • A) 1 V = T.step A g tₙ h uₙ := by
  dsimp only; rw [expRK4s6Tableau_step, phipmComb_fin4]; simp [smul_smul, div_eq_mul_inv]
  module
end
section
variable (c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ) (A : E →L[ℝ] E) (g : ℝ → E → E) (tₙ h : ℝ) (uₙ : E)
theorem expRK5s10_phipm_i : uₙ + phipmComb (h • A) c₂ ![0, h • (A uₙ + g tₙ uₙ)] =
    (expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀).stage A g tₙ h uₙ 1 := by
  rw [expRK5s10Tableau_stage_one, phipmComb_fin2]; simp [smul_smul]
theorem expRK5s10_phipm_ii {ℓ : Fin 10} (hℓ : ℓ = 2 ∨ ℓ = 3) :
    let T := expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀
    let d := fun j ↦ h • T.stageDefect A g tₙ h uₙ j
    uₙ + phipmComb (h • A) (T.c ℓ) ![0, h • (A uₙ + g tₙ uₙ), c₂⁻¹ • d 1] =
      T.stage A g tₙ h uₙ ℓ := by
  dsimp only; rw [expRK5s10Tableau_stage_two_three (hℓ := hℓ), phipmComb_fin3]
  simp [smul_smul, div_eq_mul_inv]; module
theorem expRK5s10_phipm_iii {m : Fin 10} (hm : m = 4 ∨ m = 5 ∨ m = 6) :
    let T := expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀
    let d := fun j ↦ h • T.stageDefect A g tₙ h uₙ j
    let V : Fin 4 → E := ![0, h • (A uₙ + g tₙ uₙ),
      (c₄ / (c₃ * (c₄ - c₃))) • d 2 + (c₃ / (c₄ * (c₃ - c₄))) • d 3,
      (2 / (c₃ * (c₃ - c₄))) • d 2 - (2 / (c₄ * (c₃ - c₄))) • d 3]
    uₙ + phipmComb (h • A) (T.c m) V = T.stage A g tₙ h uₙ m := by
  dsimp only; rw [expRK5s10Tableau_stage_four_to_six (hm := hm), phipmComb_fin4]
  simp [smul_smul, div_eq_mul_inv]; module
/-- Repaired simultaneous step (iv) for `expRK5s10` (`-β₅ d₅`). -/
theorem expRK5s10_phipm_iv {q : Fin 10} (hq : q = 7 ∨ q = 8 ∨ q = 9) :
    let T := expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀
    let d := fun j ↦ h • T.stageDefect A g tₙ h uₙ j
    let V : Fin 5 → E := ![0, h • (A uₙ + g tₙ uₙ),
      alphaCoeff c₅ c₆ c₇ • d 4 + alphaCoeff c₆ c₅ c₇ • d 5 + alphaCoeff c₇ c₅ c₆ • d 6,
      -(betaCoeff c₅ c₆ c₇ • d 4 + betaCoeff c₆ c₅ c₇ • d 5 + betaCoeff c₇ c₅ c₆ • d 6),
      gammaCoeff c₅ c₆ c₇ • d 4 + gammaCoeff c₆ c₅ c₇ • d 5 + gammaCoeff c₇ c₅ c₆ • d 6]
    uₙ + phipmComb (h • A) (T.c q) V = T.stage A g tₙ h uₙ q := by
  dsimp only; rw [expRK5s10Tableau_stage_seven_to_nine (hq := hq), phipmComb_fin5]
  simp [smul_smul]; module
/-- Repaired step (v) for `expRK5s10` (`-(β₈ d₈ + β₉ d₉ + β₁₀ d₁₀)`). -/
theorem expRK5s10_phipm_v : let T := expRK5s10Tableau c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀
    let d := fun j ↦ h • T.stageDefect A g tₙ h uₙ j
    let V : Fin 5 → E := ![0, h • (A uₙ + g tₙ uₙ),
      alphaCoeff c₈ c₉ c₁₀ • d 7 + alphaCoeff c₉ c₈ c₁₀ • d 8 + alphaCoeff c₁₀ c₈ c₉ • d 9,
      -(betaCoeff c₈ c₉ c₁₀ • d 7 + betaCoeff c₉ c₈ c₁₀ • d 8 + betaCoeff c₁₀ c₈ c₉ • d 9),
      gammaCoeff c₈ c₉ c₁₀ • d 7 + gammaCoeff c₉ c₈ c₁₀ • d 8 + gammaCoeff c₁₀ c₈ c₉ • d 9]
    uₙ + phipmComb (h • A) 1 V = T.step A g tₙ h uₙ := by
  dsimp only; rw [expRK5s10Tableau_step, phipmComb_fin5]; simp [smul_smul]; module
end
end PhipmEquivalences

/-! ### 5. Numerical Experiment Setups (§6, Examples 6.1–6.3) -/
section Examples
/-- Exact solution `u(x, t) = x (1 - x) e^t` for Example 6.1 (`(6.1)`). -/
noncomputable def ex1ExactSol (x t : ℝ) : ℝ := x * (1 - x) * Real.exp t
/-- Inhomogeneous source term $\Phi(x, t)$ for Example 6.1 (`(6.1)`). -/
noncomputable def ex1Source (x t : ℝ) : ℝ :=
  (x * (1 - x) + 2) * Real.exp t - 1 / (1 + ex1ExactSol x t ^ 2)
theorem ex1ExactSol_def (x t : ℝ) : ex1ExactSol x t = x * (1 - x) * Real.exp t := by
  unfold ex1ExactSol; rfl
theorem ex1Source_def (x t : ℝ) : ex1Source x t =
    (x * (1 - x) + 2) * Real.exp t - 1 / (1 + ex1ExactSol x t ^ 2) := by unfold ex1Source; rfl
theorem ex1ExactSol_bc_zero (t : ℝ) : ex1ExactSol 0 t = 0 := by simp [ex1ExactSol_def]
theorem ex1ExactSol_bc_one (t : ℝ) : ex1ExactSol 1 t = 0 := by simp [ex1ExactSol_def]
/-- Exact PDE identity `∂_t u - ∂_xx u = 1 / (1 + u^2) + Φ(x, t)` for `ex1ExactSol`. -/
theorem ex1ExactSol_pde (x t : ℝ) :
    deriv (fun τ ↦ ex1ExactSol x τ) t - deriv (fun ξ ↦ deriv (fun ζ ↦ ex1ExactSol ζ t) ξ) x =
      1 / (1 + ex1ExactSol x t ^ 2) + ex1Source x t := by
  simp only [ex1ExactSol_def, ex1Source_def]
  have ht := ((Real.hasDerivAt_exp t).const_mul (x * (1 - x))).deriv
  have hx1 (ξ) : deriv (fun ζ ↦ ζ * (1 - ζ) * Real.exp t) ξ = (1 - 2 * ξ) * Real.exp t := by
    have hd : HasDerivAt (fun ζ ↦ ζ * (1 - ζ) * Real.exp t)
        ((1 * (1 - ξ) + ξ * (0 - 1)) * Real.exp t) ξ :=
      ((hasDerivAt_id ξ).mul ((hasDerivAt_const ξ 1).sub (hasDerivAt_id ξ))).mul_const _
    rw [hd.deriv]; ring
  have hx2 : HasDerivAt (fun ξ ↦ (1 - 2 * ξ) * Real.exp t) ((0 - 2 * 1) * Real.exp t) x :=
    ((hasDerivAt_const x 1).sub ((hasDerivAt_id x).const_mul 2)).mul_const _
  rw [ht, funext hx1, hx2.deriv]; ring
/-- Second-order Dirichlet finite-difference matrix (`N = 199`, `Δx = 1/200`) for `ex1`. -/
noncomputable def ex1FDMatrix : Matrix (Fin 199) (Fin 199) ℝ := Matrix.of fun i j ↦
  if i = j then -80000 else if (i : ℤ) - (j : ℤ) = 1 ∨ (j : ℤ) - (i : ℤ) = 1 then 40000 else 0
/-- Bounded linear FD Laplacian operator for `ex1`. -/
noncomputable def ex1LinearOp : (Fin 199 → ℝ) →L[ℝ] (Fin 199 → ℝ) :=
  (Matrix.toLin' ex1FDMatrix).toContinuousLinearMap
/-- Nonlinear reaction-source map for `ex1`. -/
noncomputable def ex1Nonlinearity (t : ℝ) (u : Fin 199 → ℝ) : Fin 199 → ℝ :=
  fun i ↦ 1 / (1 + u i ^ 2) + ex1Source (((i : ℝ) + 1) / 200) t
/-- Initial grid vector for `ex1`. -/
noncomputable def ex1Init : Fin 199 → ℝ := fun i ↦ ex1ExactSol (((i : ℝ) + 1) / 200) 0
/-- Time-step counts for `ex1`. -/ def ex1TimeSteps : List ℕ := [4, 8, 16, 32, 64]

/-- External potential $V(x)$ for the 1D NLS (`ex2`). -/
noncomputable def ex2Potential (x : ℝ) : ℝ := 1 / (1 + Real.sin x ^ 2)
/-- Initial wave profile $\Psi_0(x)$ for `ex2`. -/
noncomputable def ex2InitCond (x : ℝ) : ℝ := Real.exp (Real.sin (2 * x))
/-- Nonlinearity parameter $\lambda = 1$ for `ex2`. -/ def ex2Lambda : ℝ := 1
theorem ex2Potential_pos (x : ℝ) : 0 < ex2Potential x := by unfold ex2Potential; positivity
theorem ex2InitCond_periodic : ex2InitCond (-Real.pi) = ex2InitCond Real.pi := by
  unfold ex2InitCond; simp
/-- Fourier mode index for `ex2`. -/ def ex2Mode (k : Fin 128) : ℤ := (k : ℤ) - 63
/-- Spatial collocation node for `ex2`. -/
noncomputable def ex2GridPoint (j : Fin 128) : ℝ := -Real.pi + 2 * Real.pi * (j : ℝ) / 128
/-- Discrete Fourier transform for `ex2`. -/
noncomputable def ex2DFT (f : Fin 128 → ℂ) (k : Fin 128) : ℂ := (1 / 128 : ℂ) * ∑ j : Fin 128,
  f j * Complex.exp (-Complex.I * (ex2Mode k : ℂ) * (ex2GridPoint j : ℂ))
/-- Inverse discrete Fourier transform for `ex2`. -/
noncomputable def ex2IDFT (u : Fin 128 → ℂ) (j : Fin 128) : ℂ :=
  ∑ k : Fin 128, u k * Complex.exp (Complex.I * (ex2Mode k : ℂ) * (ex2GridPoint j : ℂ))
/-- Diagonal spectral linear operator for `ex2`. -/
noncomputable def ex2LinearOp : (Fin 128 → ℂ) →L[ℝ] (Fin 128 → ℂ) :=
  ({ toFun := fun u k ↦ (-Complex.I * ((ex2Mode k : ℂ) ^ 2)) * u k
     map_add' := fun u v ↦ funext fun k ↦ by simp [mul_add]
     map_smul' := fun r u ↦ funext fun k ↦ by simp [Algebra.smul_def]; ring } :
    (Fin 128 → ℂ) →ₗ[ℝ] (Fin 128 → ℂ)).toContinuousLinearMap
/-- Pseudospectral cubic nonlinearity for `ex2`. -/
noncomputable def ex2Nonlinearity (_t : ℝ) (u : Fin 128 → ℂ) : Fin 128 → ℂ := fun k ↦ -Complex.I *
  ex2DFT (fun j ↦ ((ex2Potential (ex2GridPoint j) + ex2Lambda * ‖ex2IDFT u j‖ ^ 2 : ℝ) : ℂ) *
    ex2IDFT u j) k
/-- Initial Fourier data for `ex2`. -/
noncomputable def ex2Init : Fin 128 → ℂ := ex2DFT (fun j ↦ (ex2InitCond (ex2GridPoint j) : ℂ))
/-- Final time $T = 3$ for `ex2`. -/ def ex2FinalTime : ℝ := 3
/-- Time-step counts for `ex2`. -/ def ex2TimeSteps : List ℕ := [64, 128, 256, 512, 1024]

/-- 2D periodic grid state space for `ex3`. -/ abbrev Ex3Grid : Type := Fin 150 × Fin 150 → ℝ
/-- Domain half-width $3/2$ for the 2D Gray–Scott system (`ex3`). -/
noncomputable def ex3DomainLen : ℝ := 3 / 2
/-- Spatial mesh size for `ex3`. -/ noncomputable def ex3Mesh : ℝ := ex3DomainLen / 150
/-- Diffusion coefficient $D_u$ for `ex3`. -/ noncomputable def ex3Du : ℝ := 1 / 50
/-- Diffusion coefficient $D_v$ for `ex3`. -/ noncomputable def ex3Dv : ℝ := 1 / 100
/-- Feed rate $\alpha$ for `ex3`. -/ noncomputable def ex3Alpha : ℝ := 13 / 200
/-- Kill rate $\beta$ for `ex3`. -/ noncomputable def ex3Beta : ℝ := 7 / 200
/-- Initial profile $u_0(x, y)$ for `ex3`. -/ noncomputable def ex3InitU (x y : ℝ) : ℝ :=
  1 - Real.exp (-150 * ((x - ex3DomainLen) ^ 2 + (y - ex3DomainLen) ^ 2))
/-- Initial profile $v_0(x, y)$ for `ex3`. -/ noncomputable def ex3InitV (x y : ℝ) : ℝ :=
  Real.exp (-150 * ((x - ex3DomainLen) ^ 2 + 2 * (y - ex3DomainLen) ^ 2))
/-- Five-point periodic discrete Laplacian for `ex3`. -/
noncomputable def ex3Laplacian (w : Ex3Grid) (p : Fin 150 × Fin 150) : ℝ :=
  (w (p.1 + 1, p.2) + w (p.1 - 1, p.2) + w (p.1, p.2 + 1) + w (p.1, p.2 - 1) - 4 * w p) /
    (ex3Mesh ^ 2)
/-- Diffusion linear operator for `ex3`. -/
noncomputable def ex3LinearOp : (Ex3Grid × Ex3Grid) →L[ℝ] (Ex3Grid × Ex3Grid) :=
  ({ toFun := fun w ↦ (ex3Du • ex3Laplacian w.1, ex3Dv • ex3Laplacian w.2)
     map_add' := fun w₁ w₂ ↦ by ext p <;> (unfold ex3Laplacian; simp; ring)
     map_smul' := fun r w ↦ by ext p <;> (unfold ex3Laplacian; simp; ring) } :
    (Ex3Grid × Ex3Grid) →ₗ[ℝ] (Ex3Grid × Ex3Grid)).toContinuousLinearMap
/-- Gray–Scott reaction nonlinearity for `ex3`. -/
noncomputable def ex3Nonlinearity (_t : ℝ) (w : Ex3Grid × Ex3Grid) : Ex3Grid × Ex3Grid :=
  (fun p ↦ -w.1 p * w.2 p ^ 2 + ex3Alpha * (1 - w.1 p),
   fun p ↦ w.1 p * w.2 p ^ 2 - (ex3Alpha + ex3Beta) * w.2 p)
/-- Initial grid state pair for `ex3`. -/ noncomputable def ex3Init : Ex3Grid × Ex3Grid :=
  (fun p ↦ ex3InitU ((p.1 : ℝ) * ex3Mesh) ((p.2 : ℝ) * ex3Mesh),
   fun p ↦ ex3InitV ((p.1 : ℝ) * ex3Mesh) ((p.2 : ℝ) * ex3Mesh))
/-- Final time $T = 2$ for `ex3`. -/ def ex3FinalTime : ℝ := 2
/-- Time-step counts for `ex3`. -/ def ex3TimeSteps : List ℕ := [32, 64, 128, 256, 512, 1024]
end Examples

end Papers.arxiv_2009_12714
