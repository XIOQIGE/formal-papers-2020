module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cihan Tugrul Cicek, Zuo-Jun Max Shen, Hakan Gultekin, Bulent Tavli,
"3-D Dynamic UAV Base Station Location Problem", arXiv:2012.04909 (v1),
https://arxiv.org/abs/2012.04909, DOI: 10.1287/ijoc.2020.1034.
Original paper copyright (c) 2020 Cihan Tugrul Cicek, Zuo-Jun Max Shen, Hakan Gultekin,
Bulent Tavli, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2012_04909.DiscreteFormulation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Lagrangian Decomposition Algorithm for `3MCLP_D` (`arXiv:2012.04909v1`)

Formalization of Section 4.1 (`arxiv.tex`, lines 252–353) of
Cicek–Shen–Gultekin–Tavli, *3-D Dynamic UAV Base Station Location Problem* (`arXiv:2012.04909v1`),
under standard Lean axioms.

## Main declarations

- **Lagrangian relaxation `3MCLP_LR`, decomposition, and weak duality**: `omega1`–`omega4`,
  `lagrangianObj`, `p1Obj`, `p2Obj`, `lagrangianConst`, `IsP1Feasible`, `IsDualNonneg`,
  `lagrangianObj_eq_omega_sum`, `lagrangianObj_eq_p1_add_p2_add_const`,
  `linearizedObj_le_lagrangianObj`, `linearizedObj_le_p1_add_p2_add_const`.
- **Closed-form solution of `(P_1)` (Table 1 `\label{tab:zs}`)**: `p1OptZ`, `p1OptS`,
  `p1OptZMat`, `p1OptSMat`, `p1Opt_feasible`, `p1Opt_optimal`, `p1Opt_value_eq`,
  `p1Obj_le_p1Opt`, `p1Obj_p1Opt_eq`.
- **LoS relaxation `(P_2')`, 3-D non-convexity, and Algorithm 1 (`\label{algo:lr}`)**:
  `omega5`, `p2PrimeConst`, `posCoeffUsers`, `negCoeffUsers`, `p2PrimeObj`,
  `p2PrimeObj_eq_const_add`, `p2PrimeObj_eq_pos_add_neg`, `strictConcaveOn_logb_ten_Ioi`,
  `concaveOn_pos_mul_logb_ten_Ioi`, `convexOn_neg_mul_logb_ten_Ioi`,
  `not_concaveOn_logb_norm_paperRegionQ`, `not_convexOn_logb_norm_paperRegionQ`,
  `p2Obj_le_p2PrimeObj_of_nonpos`, `p2PrimeObj_lt_p2Obj_of_pos`, `LDAIterate`, `ldaInit`,
  `ldaUpdateUB`, `ldaTrackLB`, `ldaStep`, `ldaSubgradProject`, `isDualNonneg_ldaSubgradProject`,
  `lda_stopping_optimal`, `lagrangianObj_ge_discreteObj_of_p2_opt`.
- **Physical suburban instantiations and errata witnesses**: `suburban_lagrangian_upper_bound`,
  `suburban_p2Prime_lt_p2_at_positive_omega3`, `suburban_p2Prime_lt_p2_witness`,
  `suburban_joint_inhabited`.

## Source correspondence

`arxiv.tex` (`arXiv:2012.04909v1`):
- Eq. `\label{eqn:conslr}` and decomposition into `(P_1)` and `(P_2)` (lines 255–275):
  `omega1`–`omega4`, `lagrangianObj`, `p1Obj`, `p2Obj`, `lagrangianObj_eq_p1_add_p2_add_const`,
  `linearizedObj_le_lagrangianObj`.
- Table 1 `\label{tab:zs}` (lines 277–294): `p1OptZ`, `p1OptS`, `p1Opt_optimal`, `p1Obj_le_p1Opt`,
  `p1Obj_p1Opt_eq`.
- Relaxation `(P_2')` and Eq. `\label{eqn:x}` (lines 296–315): `p2PrimeObj`,
  `p2PrimeObj_eq_const_add`, `p2PrimeObj_eq_pos_add_neg`, `strictConcaveOn_logb_ten_Ioi`,
  `not_concaveOn_logb_norm_paperRegionQ`, `not_convexOn_logb_norm_paperRegionQ`.
- Algorithm 1 `\label{algo:lr}` (lines 317–352): `LDAIterate`, `ldaStep`, `ldaSubgradProject`,
  `lda_stopping_optimal`, `lagrangianObj_ge_discreteObj_of_p2_opt`,
  `suburban_lagrangian_upper_bound`, `suburban_joint_inhabited`.

## Formalization notes

1. **Line 308 3-D concavity/convexity**: univariate `d ↦ \log_{10} d` is strictly concave on
   `(0, \infty)`, whereas `x ↦ \log_{10}\|x - y\|` is neither concave nor convex on `paperRegionQ`
   (`not_concaveOn_logb_norm_paperRegionQ`, `not_convexOn_logb_norm_paperRegionQ`).
2. **Lines 296–300 `(P_2')` vs `(P_2)`**: `(P_2')` upper-bounds `(P_2)` when `\omega_{3,it} \le 0`,
   but strictly underestimates `(P_2)` when `\omega_{3,it} > 0`
   (`suburban_p2Prime_lt_p2_at_positive_omega3`, `suburban_p2Prime_lt_p2_witness`).
-/

public section

namespace Papers.arxiv_2012_04909

/-! ### 1. Lagrangian relaxation, decomposition, and weak duality -/

section LagrangianDecomposition

/-- Lagrangian multiplier coefficient `\omega_{1,it} = \nu_{it} - M(\vartheta_{it} +
\delta_{it})`. -/
noncomputable def omega1 (w d Lmin M th de : ℝ) : ℝ := nuParam w d Lmin - M * (th + de)

lemma omega1_def (w d Lmin M th de : ℝ) :
    omega1 w d Lmin M th de = nuParam w d Lmin - M * (th + de) := by rfl

/-- Lagrangian multiplier coefficient `\omega_{2,it} = -\kappa_{it} - \lambda_{it} +
\vartheta_{it}`. -/
noncomputable def omega2 (w d Lmin la th : ℝ) : ℝ := -kappaParam w d Lmin - la + th

lemma omega2_def (w d Lmin la th : ℝ) :
    omega2 w d Lmin la th = -kappaParam w d Lmin - la + th := by rfl

/-- Lagrangian multiplier coefficient `\omega_{3,it} = \lambda_{it} - \vartheta_{it} -
\delta_{it}`. -/
def omega3 (la th de : ℝ) : ℝ := la - th - de

lemma omega3_def (la th de : ℝ) : omega3 la th de = la - th - de := by rfl

/-- Lagrangian constant term `\omega_{4,it} = M(\vartheta_{it} + \delta_{it}) +
\delta_{it} d_{it}`. -/
def omega4 (d M th de : ℝ) : ℝ := M * (th + de) + de * d

lemma omega4_def (d M th de : ℝ) : omega4 d M th de = M * (th + de) + de * d := by rfl

variable {n T : ℕ}

/-- Objective `\Omega_{P_1}` of the discrete `(Z, S)` subproblem `(P_1)`. -/
noncomputable def p1Obj (Lmin M : ℝ) (w : Fin n → ℝ) (D : Fin n → Fin T → ℝ)
    (Z S lam theta delta : Fin n → Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ i : Fin n, (omega1 (w i) (D i t) Lmin M (theta i t) (delta i t) * Z i t +
    omega2 (w i) (D i t) Lmin (lam i t) (theta i t) * S i t)

lemma p1Obj_def (Lmin M : ℝ) (w : Fin n → ℝ) (D : Fin n → Fin T → ℝ)
    (Z S lam theta delta : Fin n → Fin T → ℝ) : p1Obj Lmin M w D Z S lam theta delta =
      ∑ t : Fin T, ∑ i : Fin n, (omega1 (w i) (D i t) Lmin M (theta i t) (delta i t) * Z i t +
        omega2 (w i) (D i t) Lmin (lam i t) (theta i t) * S i t) := by rfl

/-- Objective `\Omega_{P_2}` of the trajectory subproblem `(P_2)`. -/
noncomputable def p2Obj (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ) (p : ℝ)
    (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ) (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2))
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) (lam theta delta : Fin n → Fin T → ℝ) : ℝ :=
  -p * g X + ∑ t : Fin T, ∑ i : Fin n, omega3 (lam i t) (theta i t) (delta i t) * L (X t) (Y i t)

lemma p2Obj_def (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ) (p : ℝ)
    (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ) (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2))
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) (lam theta delta : Fin n → Fin T → ℝ) :
    p2Obj L p g Y X lam theta delta = -p * g X +
      ∑ t : Fin T, ∑ i : Fin n, omega3 (lam i t) (theta i t) (delta i t) * L (X t) (Y i t) := by
  rfl

/-- Constant offset `W = \sum_{t,i} \omega_{4,it}` in the Lagrangian objective. -/
def lagrangianConst (M : ℝ) (D theta delta : Fin n → Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ i : Fin n, omega4 (D i t) M (theta i t) (delta i t)

lemma lagrangianConst_def (M : ℝ) (D theta delta : Fin n → Fin T → ℝ) :
    lagrangianConst M D theta delta =
      ∑ t : Fin T, ∑ i : Fin n, omega4 (D i t) M (theta i t) (delta i t) := by rfl

/-- Feasibility predicate for `(P_1)`: `IsBinary (Z i t)` and `0 ≤ S i t ≤ M * Z i t`. -/
def IsP1Feasible (M : ℝ) (Z S : Fin n → Fin T → ℝ) : Prop :=
  ∀ i t, IsBinary (Z i t) ∧ 0 ≤ S i t ∧ S i t ≤ M * Z i t

lemma isP1Feasible_def (M : ℝ) (Z S : Fin n → Fin T → ℝ) : IsP1Feasible M Z S =
    ∀ i t, IsBinary (Z i t) ∧ 0 ≤ S i t ∧ S i t ≤ M * Z i t := by rfl

@[simp, grind =] lemma isP1Feasible_iff (M : ℝ) (Z S : Fin n → Fin T → ℝ) :
    IsP1Feasible M Z S ↔ ∀ i t, IsBinary (Z i t) ∧ 0 ≤ S i t ∧ S i t ≤ M * Z i t := by
  rfl

/-- Every linearized-feasible `(X, Z, S)` projects to a feasible `(P_1)` pair `(Z, S)`. -/
theorem IsLinearizedFeasible.isP1Feasible
    {L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    {Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)} {D : Fin n → Fin T → ℝ}
    {X : Fin T → EuclideanSpace ℝ (Fin 3)} {Z S : Fin n → Fin T → ℝ}
    (hfeas : IsLinearizedFeasible L M Y D X Z S) : IsP1Feasible M Z S := by
  rw [isLinearizedFeasible_iff, isBinaryFeasible_iff] at hfeas
  rw [isP1Feasible_iff]
  exact fun i t ↦ ⟨(hfeas.1 i t).2, (hfeas.2 i t).2.2.2, (hfeas.2 i t).1⟩

/-- Nonnegativity predicate `\lambda_{it}, \vartheta_{it}, \delta_{it} \ge 0` for the dual
multipliers. -/
def IsDualNonneg (lam theta delta : Fin n → Fin T → ℝ) : Prop :=
  ∀ i t, 0 ≤ lam i t ∧ 0 ≤ theta i t ∧ 0 ≤ delta i t

lemma isDualNonneg_def (lam theta delta : Fin n → Fin T → ℝ) :
    IsDualNonneg lam theta delta = ∀ i t, 0 ≤ lam i t ∧ 0 ≤ theta i t ∧ 0 ≤ delta i t := by rfl

@[simp, grind =] lemma isDualNonneg_iff (lam theta delta : Fin n → Fin T → ℝ) :
    IsDualNonneg lam theta delta ↔ ∀ i t, 0 ≤ lam i t ∧ 0 ≤ theta i t ∧ 0 ≤ delta i t := by rfl

section LagrangianObjBlock
variable (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ)
variable (Lmin M p : ℝ) (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ) (w : Fin n → ℝ)
variable (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) (D : Fin n → Fin T → ℝ)
variable (X : Fin T → EuclideanSpace ℝ (Fin 3)) (Z S lam theta delta : Fin n → Fin T → ℝ)

/-- Objective `\Omega_{LR}` of the Lagrangian relaxation `3MCLP_LR`. -/
noncomputable def lagrangianObj : ℝ :=
  -p * g X + ∑ t : Fin T, ∑ i : Fin n, (nuParam (w i) (D i t) Lmin * Z i t -
    kappaParam (w i) (D i t) Lmin * S i t - lam i t * (S i t - L (X t) (Y i t)) -
    theta i t * (L (X t) (Y i t) - M * (1 - Z i t) - S i t) -
    delta i t * (L (X t) (Y i t) - D i t - M * (1 - Z i t)))

lemma lagrangianObj_def : lagrangianObj L Lmin M p g w Y D X Z S lam theta delta =
    -p * g X + ∑ t : Fin T, ∑ i : Fin n, (nuParam (w i) (D i t) Lmin * Z i t -
      kappaParam (w i) (D i t) Lmin * S i t - lam i t * (S i t - L (X t) (Y i t)) -
      theta i t * (L (X t) (Y i t) - M * (1 - Z i t) - S i t) -
      delta i t * (L (X t) (Y i t) - D i t - M * (1 - Z i t))) := by rfl

/-- Exact rearrangement of `lagrangianObj` in terms of `omega1`–`omega4`. -/
theorem lagrangianObj_eq_omega_sum :
    lagrangianObj L Lmin M p g w Y D X Z S lam theta delta = -p * g X + ∑ t : Fin T, ∑ i : Fin n,
      (omega1 (w i) (D i t) Lmin M (theta i t) (delta i t) * Z i t +
        omega2 (w i) (D i t) Lmin (lam i t) (theta i t) * S i t +
        omega3 (lam i t) (theta i t) (delta i t) * L (X t) (Y i t) +
        omega4 (D i t) M (theta i t) (delta i t)) := by
  rw [lagrangianObj_def]; congr 1
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [omega1_def, omega2_def, omega3_def, omega4_def]; ring

/-- Exact decomposition `\Omega_{LR} = \Omega_{P_1} + \Omega_{P_2} + W`. -/
theorem lagrangianObj_eq_p1_add_p2_add_const :
    lagrangianObj L Lmin M p g w Y D X Z S lam theta delta =
      p1Obj Lmin M w D Z S lam theta delta + p2Obj L p g Y X lam theta delta +
        lagrangianConst M D theta delta := by
  rw [lagrangianObj_eq_omega_sum, p1Obj_def, p2Obj_def, lagrangianConst_def]
  have hsum :
      (∑ t : Fin T, ∑ i : Fin n, (omega1 (w i) (D i t) Lmin M (theta i t) (delta i t) * Z i t +
        omega2 (w i) (D i t) Lmin (lam i t) (theta i t) * S i t)) +
      (∑ t : Fin T, ∑ i : Fin n, omega3 (lam i t) (theta i t) (delta i t) * L (X t) (Y i t)) +
      (∑ t : Fin T, ∑ i : Fin n, omega4 (D i t) M (theta i t) (delta i t)) =
      ∑ t : Fin T, ∑ i : Fin n, (omega1 (w i) (D i t) Lmin M (theta i t) (delta i t) * Z i t +
        omega2 (w i) (D i t) Lmin (lam i t) (theta i t) * S i t +
        omega3 (lam i t) (theta i t) (delta i t) * L (X t) (Y i t) +
        omega4 (D i t) M (theta i t) (delta i t)) := by
    simp_rw [← Finset.sum_add_distrib]
  linarith

end LagrangianObjBlock

/-- Weak duality: for any linearized-feasible `(X, Z, S)` and nonnegative multipliers,
`linearizedObj ≤ lagrangianObj`. -/
theorem linearizedObj_le_lagrangianObj
    {L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ} {Lmin M : ℝ} (p : ℝ)
    (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ) (w : Fin n → ℝ)
    {Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)} {D : Fin n → Fin T → ℝ}
    {X : Fin T → EuclideanSpace ℝ (Fin 3)} {Z S lam theta delta : Fin n → Fin T → ℝ}
    (hfeas : IsLinearizedFeasible L M Y D X Z S) (hdual : IsDualNonneg lam theta delta) :
    linearizedObj Lmin p g w D X Z S ≤
      lagrangianObj L Lmin M p g w Y D X Z S lam theta delta := by
  rw [isLinearizedFeasible_iff, isBinaryFeasible_iff] at hfeas
  rw [isDualNonneg_iff] at hdual
  rw [linearizedObj_def, lagrangianObj_def]
  refine add_le_add le_rfl (Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_)
  obtain ⟨_, hs2, hs3, _⟩ := hfeas.2 i t
  obtain ⟨hcon, _⟩ := hfeas.1 i t; obtain ⟨hlam, hth, hde⟩ := hdual i t
  have h1 : lam i t * (S i t - L (X t) (Y i t)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hs2)
  have h2 : theta i t * (L (X t) (Y i t) - M * (1 - Z i t) - S i t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hth (sub_nonpos.mpr hs3)
  have h3 : delta i t * (L (X t) (Y i t) - D i t - M * (1 - Z i t)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hde (sub_nonpos.mpr hcon)
  linarith

/-- Decomposition upper bound from `(P_1)` and `(P_2)` upper bounds. -/
theorem linearizedObj_le_p1_add_p2_add_const
    {L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ} {Lmin M : ℝ} (p : ℝ)
    (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ) (w : Fin n → ℝ)
    {Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)} {D : Fin n → Fin T → ℝ}
    {X XOpt : Fin T → EuclideanSpace ℝ (Fin 3)} {Z S ZOpt SOpt lam theta delta : Fin n → Fin T → ℝ}
    (hfeas : IsLinearizedFeasible L M Y D X Z S) (hdual : IsDualNonneg lam theta delta)
    (hP1 : p1Obj Lmin M w D Z S lam theta delta ≤ p1Obj Lmin M w D ZOpt SOpt lam theta delta)
    (hP2 : p2Obj L p g Y X lam theta delta ≤ p2Obj L p g Y XOpt lam theta delta) :
    linearizedObj Lmin p g w D X Z S ≤ p1Obj Lmin M w D ZOpt SOpt lam theta delta +
      p2Obj L p g Y XOpt lam theta delta + lagrangianConst M D theta delta := by
  calc
    linearizedObj Lmin p g w D X Z S
      ≤ lagrangianObj L Lmin M p g w Y D X Z S lam theta delta :=
        linearizedObj_le_lagrangianObj p g w hfeas hdual
    _ = p1Obj Lmin M w D Z S lam theta delta +
          p2Obj L p g Y X lam theta delta + lagrangianConst M D theta delta :=
        lagrangianObj_eq_p1_add_p2_add_const L Lmin M p g w Y D X Z S lam theta delta
    _ ≤ p1Obj Lmin M w D ZOpt SOpt lam theta delta +
          p2Obj L p g Y XOpt lam theta delta + lagrangianConst M D theta delta := by linarith

end LagrangianDecomposition

/-! ### 2. Closed-form optimal solution of subproblem `(P_1)` (Table 1 `\label{tab:zs}`) -/

section P1ClosedForm

/-- Closed-form optimal binary variable `z_{it}^*` for cell `(i, t)` of `(P_1)`. -/
noncomputable def p1OptZ (M w1 w2 : ℝ) : ℝ :=
  if 0 ≤ w1 then 1 else if 0 ≤ w2 ∧ 0 ≤ w1 + M * w2 then 1 else 0

lemma p1OptZ_def (M w1 w2 : ℝ) :
    p1OptZ M w1 w2 = if 0 ≤ w1 then 1 else if 0 ≤ w2 ∧ 0 ≤ w1 + M * w2 then 1 else 0 := by rfl

/-- Closed-form optimal auxiliary variable `s_{it}^*` for cell `(i, t)` of `(P_1)`. -/
noncomputable def p1OptS (M w1 w2 : ℝ) : ℝ :=
  if 0 ≤ w1 then (if 0 ≤ w2 then M else 0) else if 0 ≤ w2 ∧ 0 ≤ w1 + M * w2 then M else 0

lemma p1OptS_def (M w1 w2 : ℝ) : p1OptS M w1 w2 =
    if 0 ≤ w1 then (if 0 ≤ w2 then M else 0) else if 0 ≤ w2 ∧ 0 ≤ w1 + M * w2 then M else 0 := by
  rfl

/-- For `0 ≤ M`, `(p1OptZ M w1 w2, p1OptS M w1 w2)` satisfies `IsBinary z` and `0 ≤ s ≤ M * z`. -/
theorem p1Opt_feasible {M : ℝ} (hM : 0 ≤ M) (w1 w2 : ℝ) :
    IsBinary (p1OptZ M w1 w2) ∧ 0 ≤ p1OptS M w1 w2 ∧
      p1OptS M w1 w2 ≤ M * p1OptZ M w1 w2 := by
  rw [p1OptZ_def, p1OptS_def]
  split_ifs with hw1 hw2 hcond
  · exact ⟨isBinary_one, hM, by simp⟩
  · exact ⟨isBinary_one, le_rfl, by simp [hM]⟩
  · exact ⟨isBinary_one, hM, by simp⟩
  · exact ⟨isBinary_zero, le_rfl, by simp⟩

/-- For `0 ≤ M`, `(p1OptZ M w1 w2, p1OptS M w1 w2)` maximizes `w1 * z + w2 * s` over
`IsBinary z`, `0 ≤ s ≤ M * z`. -/
theorem p1Opt_optimal {M z s : ℝ} (hM : 0 ≤ M) (hz : IsBinary z)
    (hs0 : 0 ≤ s) (hsM : s ≤ M * z) (w1 w2 : ℝ) :
    w1 * z + w2 * s ≤ w1 * p1OptZ M w1 w2 + w2 * p1OptS M w1 w2 := by
  rw [p1OptZ_def, p1OptS_def]
  rw [isBinary_iff] at hz
  rcases hz with rfl | rfl
  · rw [mul_zero] at hsM; have hs : s = 0 := le_antisymm hsM hs0
    rw [hs, mul_zero, mul_zero, add_zero]
    split_ifs <;> nlinarith
  · rw [mul_one] at hsM; rw [mul_one]
    split_ifs with hw1 hw2 hcond
    · nlinarith
    · nlinarith
    · nlinarith [hcond.1]
    · push Not at hw1 hcond
      by_cases hw2_nonneg : 0 ≤ w2
      · have hneg : w1 + M * w2 < 0 := hcond hw2_nonneg
        nlinarith [mul_le_mul_of_nonneg_left hsM hw2_nonneg]
      · have hw2_neg : w2 < 0 := lt_of_not_ge hw2_nonneg
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hw2_neg.le hs0]

/-- Closed-form optimal cell value `max 0 (w1 + M * max 0 w2)` of `(P_1)` for `0 ≤ M`. -/
theorem p1Opt_value_eq {M : ℝ} (hM : 0 ≤ M) (w1 w2 : ℝ) :
    w1 * p1OptZ M w1 w2 + w2 * p1OptS M w1 w2 = max 0 (w1 + M * max 0 w2) := by
  rw [p1OptZ_def, p1OptS_def]
  split_ifs with hw1 hw2 hcond
  · simp [max_eq_right hw2, max_eq_right (add_nonneg hw1 (mul_nonneg hM hw2))]; ring
  · have hw2lt : w2 < 0 := lt_of_not_ge hw2; simp [max_eq_left hw2lt.le, max_eq_right hw1]
  · simp [max_eq_right hcond.1, max_eq_right hcond.2]; ring
  · push Not at hw1 hcond
    by_cases hw2_nonneg : 0 ≤ w2
    · have hneg : w1 + M * w2 < 0 := hcond hw2_nonneg
      simp [max_eq_right hw2_nonneg, max_eq_left hneg.le]
    · have hw2lt : w2 < 0 := lt_of_not_ge hw2_nonneg
      simp [max_eq_left hw2lt.le, max_eq_left hw1.le]

variable {n T : ℕ}

/-- Matrix of optimal `(P_1)` binary indicators across all `(i, t)`. -/
noncomputable def p1OptZMat (Lmin M : ℝ) (w : Fin n → ℝ) (D lam theta delta : Fin n → Fin T → ℝ) :
    Fin n → Fin T → ℝ := fun i t ↦
  p1OptZ M (omega1 (w i) (D i t) Lmin M (theta i t) (delta i t))
    (omega2 (w i) (D i t) Lmin (lam i t) (theta i t))

lemma p1OptZMat_def (Lmin M : ℝ) (w : Fin n → ℝ) (D lam theta delta : Fin n → Fin T → ℝ) :
    p1OptZMat Lmin M w D lam theta delta = fun i t ↦
      p1OptZ M (omega1 (w i) (D i t) Lmin M (theta i t) (delta i t))
        (omega2 (w i) (D i t) Lmin (lam i t) (theta i t)) := by rfl

/-- Matrix of optimal `(P_1)` auxiliary variables `s_{it}^*` across all `(i, t)`. -/
noncomputable def p1OptSMat (Lmin M : ℝ) (w : Fin n → ℝ) (D lam theta delta : Fin n → Fin T → ℝ) :
    Fin n → Fin T → ℝ := fun i t ↦
  p1OptS M (omega1 (w i) (D i t) Lmin M (theta i t) (delta i t))
    (omega2 (w i) (D i t) Lmin (lam i t) (theta i t))

lemma p1OptSMat_def (Lmin M : ℝ) (w : Fin n → ℝ) (D lam theta delta : Fin n → Fin T → ℝ) :
    p1OptSMat Lmin M w D lam theta delta = fun i t ↦
      p1OptS M (omega1 (w i) (D i t) Lmin M (theta i t) (delta i t))
        (omega2 (w i) (D i t) Lmin (lam i t) (theta i t)) := by rfl

/-- For `0 ≤ M`, `(p1OptZMat, p1OptSMat)` is feasible for `(P_1)`. -/
theorem isP1Feasible_p1OptMat {Lmin M : ℝ} (hM : 0 ≤ M) (w : Fin n → ℝ)
    (D lam theta delta : Fin n → Fin T → ℝ) :
    IsP1Feasible M (p1OptZMat Lmin M w D lam theta delta)
      (p1OptSMat Lmin M w D lam theta delta) := by
  rw [isP1Feasible_iff, p1OptZMat_def, p1OptSMat_def]
  exact fun _ _ ↦ p1Opt_feasible hM _ _

/-- Global optimality of `(p1OptZMat, p1OptSMat)` for `(P_1)` when `0 ≤ M`. -/
theorem p1Obj_le_p1Opt {Lmin M : ℝ} (hM : 0 ≤ M) (w : Fin n → ℝ)
    (D Z S lam theta delta : Fin n → Fin T → ℝ) (hP1 : IsP1Feasible M Z S) :
    p1Obj Lmin M w D Z S lam theta delta ≤ p1Obj Lmin M w D
      (p1OptZMat Lmin M w D lam theta delta) (p1OptSMat Lmin M w D lam theta delta)
      lam theta delta := by
  rw [isP1Feasible_iff] at hP1
  rw [p1Obj_def, p1Obj_def, p1OptZMat_def, p1OptSMat_def]
  refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨hz, hs0, hsM⟩ := hP1 i t; exact p1Opt_optimal hM hz hs0 hsM _ _

/-- Exact closed-form optimal value of `(P_1)` for `0 ≤ M`. -/
theorem p1Obj_p1Opt_eq {Lmin M : ℝ} (hM : 0 ≤ M) (w : Fin n → ℝ)
    (D lam theta delta : Fin n → Fin T → ℝ) :
    p1Obj Lmin M w D (p1OptZMat Lmin M w D lam theta delta)
        (p1OptSMat Lmin M w D lam theta delta) lam theta delta =
      ∑ t : Fin T, ∑ i : Fin n, max 0 (omega1 (w i) (D i t) Lmin M (theta i t) (delta i t) +
        M * max 0 (omega2 (w i) (D i t) Lmin (lam i t) (theta i t))) := by
  rw [p1Obj_def, p1OptZMat_def, p1OptSMat_def]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ p1Opt_value_eq hM _ _

end P1ClosedForm

/-! ### 3. LoS relaxation `(P_2')`, 3-D non-convexity analysis, and Algorithm 1 -/

section P2RelaxationAndLDA

/-- Logarithmic multiplier `\omega_{5,it} = 10 \eta \omega_{3,it}` in `(P_2')`. -/
def omega5 (eta w3 : ℝ) : ℝ := 10 * eta * w3

lemma omega5_def (eta w3 : ℝ) : omega5 eta w3 = 10 * eta * w3 := by rfl

section P2PrimeDefs
variable {n T : ℕ}

/-- Constant term `O = \sum_{t,i} \omega_{3,it}(F + B)` in `(P_2')`. -/
def p2PrimeConst (F B : ℝ) (lam theta delta : Fin n → Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ i : Fin n, omega3 (lam i t) (theta i t) (delta i t) * (F + B)

lemma p2PrimeConst_def (F B : ℝ) (lam theta delta : Fin n → Fin T → ℝ) :
    p2PrimeConst F B lam theta delta =
      ∑ t : Fin T, ∑ i : Fin n, omega3 (lam i t) (theta i t) (delta i t) * (F + B) := by rfl

section CoeffSets
variable (eta : ℝ) (lam theta delta : Fin n → Fin T → ℝ) (t : Fin T)

/-- Users `\mathcal{I}_t^+ = \{i : \omega_{5,it} \ge 0\}` at interval `t`. -/
noncomputable def posCoeffUsers : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ 0 ≤ omega5 eta (omega3 (lam i t) (theta i t) (delta i t)))

lemma posCoeffUsers_def : posCoeffUsers eta lam theta delta t =
    Finset.univ.filter (fun i ↦ 0 ≤ omega5 eta (omega3 (lam i t) (theta i t) (delta i t))) := by
  rfl

@[simp, grind =] lemma mem_posCoeffUsers_iff (i : Fin n) :
    i ∈ posCoeffUsers eta lam theta delta t ↔
      0 ≤ omega5 eta (omega3 (lam i t) (theta i t) (delta i t)) := by simp [posCoeffUsers_def]

/-- Users `\mathcal{I}_t^- = \{i : \omega_{5,it} < 0\}` at interval `t`. -/
noncomputable def negCoeffUsers : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ omega5 eta (omega3 (lam i t) (theta i t) (delta i t)) < 0)

lemma negCoeffUsers_def : negCoeffUsers eta lam theta delta t =
    Finset.univ.filter (fun i ↦ omega5 eta (omega3 (lam i t) (theta i t) (delta i t)) < 0) := by
  rfl

@[simp, grind =] lemma mem_negCoeffUsers_iff (i : Fin n) :
    i ∈ negCoeffUsers eta lam theta delta t ↔
      omega5 eta (omega3 (lam i t) (theta i t) (delta i t)) < 0 := by simp [negCoeffUsers_def]

end CoeffSets

section P2PrimeObjBlock
variable (F eta B p : ℝ) (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
variable (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) (X : Fin T → EuclideanSpace ℝ (Fin 3))
variable (lam theta delta : Fin n → Fin T → ℝ)

/-- Objective `\Omega_{P_2'}(\mathbf{X})` of the LoS-relaxed subproblem `(P_2')`. -/
noncomputable def p2PrimeObj : ℝ :=
  -p * g X + ∑ t : Fin T, ∑ i : Fin n,
    omega3 (lam i t) (theta i t) (delta i t) * lossLoS F eta B (X t) (Y i t)

lemma p2PrimeObj_def : p2PrimeObj F eta B p g Y X lam theta delta = -p * g X +
    ∑ t : Fin T, ∑ i : Fin n,
      omega3 (lam i t) (theta i t) (delta i t) * lossLoS F eta B (X t) (Y i t) := by rfl

/-- Exact algebraic form `\Omega_{P_2'}(\mathbf{X}) = O - p g(\mathbf{X}) + \sum_{t,i}
\omega_{5,it} \log_{10} ‖x_t - y_{it}‖`. -/
theorem p2PrimeObj_eq_const_add :
    p2PrimeObj F eta B p g Y X lam theta delta = p2PrimeConst F B lam theta delta - p * g X +
      ∑ t : Fin T, ∑ i : Fin n, omega5 eta (omega3 (lam i t) (theta i t) (delta i t)) *
        Real.logb 10 ‖X t - groundLift (Y i t)‖ := by
  rw [p2PrimeObj_def, p2PrimeConst_def]; simp_rw [lossLoS_def, omega5_def]
  have hsplit :
      ∑ t : Fin T, ∑ i : Fin n, omega3 (lam i t) (theta i t) (delta i t) *
        (F + 10 * eta * Real.logb 10 ‖X t - groundLift (Y i t)‖ + B) =
        ∑ t : Fin T, ∑ i : Fin n, omega3 (lam i t) (theta i t) (delta i t) * (F + B) +
          ∑ t : Fin T, ∑ i : Fin n, 10 * eta * omega3 (lam i t) (theta i t) (delta i t) *
            Real.logb 10 ‖X t - groundLift (Y i t)‖ := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hsplit]; ring

/-- Exact sign-split identity of `(P_2')` across `posCoeffUsers` and `negCoeffUsers`. -/
theorem p2PrimeObj_eq_pos_add_neg :
    p2PrimeObj F eta B p g Y X lam theta delta = p2PrimeConst F B lam theta delta - p * g X +
      (∑ t : Fin T, ∑ i ∈ posCoeffUsers eta lam theta delta t,
        omega5 eta (omega3 (lam i t) (theta i t) (delta i t)) *
          Real.logb 10 ‖X t - groundLift (Y i t)‖) +
      (∑ t : Fin T, ∑ i ∈ negCoeffUsers eta lam theta delta t,
        omega5 eta (omega3 (lam i t) (theta i t) (delta i t)) *
          Real.logb 10 ‖X t - groundLift (Y i t)‖) := by
  rw [p2PrimeObj_eq_const_add]
  have hsum :
      ∑ t : Fin T, ∑ i : Fin n, omega5 eta (omega3 (lam i t) (theta i t) (delta i t)) *
        Real.logb 10 ‖X t - groundLift (Y i t)‖ =
        (∑ t : Fin T, ∑ i ∈ posCoeffUsers eta lam theta delta t,
          omega5 eta (omega3 (lam i t) (theta i t) (delta i t)) *
            Real.logb 10 ‖X t - groundLift (Y i t)‖) +
        (∑ t : Fin T, ∑ i ∈ negCoeffUsers eta lam theta delta t,
          omega5 eta (omega3 (lam i t) (theta i t) (delta i t)) *
            Real.logb 10 ‖X t - groundLift (Y i t)‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [posCoeffUsers_def, negCoeffUsers_def]
    have hcomp : Finset.univ.filter (fun i : Fin n ↦
        omega5 eta (omega3 (lam i t) (theta i t) (delta i t)) < 0) =
        Finset.univ.filter (fun i : Fin n ↦
          ¬ (0 ≤ omega5 eta (omega3 (lam i t) (theta i t) (delta i t)))) := by ext i; simp [not_le]
    rw [hcomp]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ 0 ≤ omega5 eta (omega3 (lam i t) (theta i t) (delta i t)))
      (fun i : Fin n ↦ omega5 eta (omega3 (lam i t) (theta i t) (delta i t)) *
        Real.logb 10 ‖X t - groundLift (Y i t)‖)).symm
  rw [hsum]; ring

end P2PrimeObjBlock

end P2PrimeDefs

/-- Univariate `d ↦ Real.logb 10 d` is strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_logb_ten_Ioi : StrictConcaveOn ℝ (Set.Ioi 0) (Real.logb 10) := by
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hinv : 0 < (Real.log 10)⁻¹ := inv_pos.mpr hlog10
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hsc := strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab
  simp only [Real.logb, div_eq_mul_inv, smul_eq_mul]
  calc
    a * (Real.log x * (Real.log 10)⁻¹) + b * (Real.log y * (Real.log 10)⁻¹)
      = (a * Real.log x + b * Real.log y) * (Real.log 10)⁻¹ := by ring
    _ < Real.log (a * x + b * y) * (Real.log 10)⁻¹ := mul_lt_mul_of_pos_right hsc hinv

/-- For `0 ≤ c`, univariate `d ↦ c * Real.logb 10 d` is concave on `(0, ∞)`. -/
theorem concaveOn_pos_mul_logb_ten_Ioi {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ (Set.Ioi 0) (fun d ↦ c * Real.logb 10 d) := by
  simpa [smul_eq_mul] using strictConcaveOn_logb_ten_Ioi.concaveOn.smul hc

/-- For `c ≤ 0`, univariate `d ↦ c * Real.logb 10 d` is convex on `(0, ∞)`. -/
theorem convexOn_neg_mul_logb_ten_Ioi {c : ℝ} (hc : c ≤ 0) :
    ConvexOn ℝ (Set.Ioi 0) (fun d ↦ c * Real.logb 10 d) := by
  have hneg : ConvexOn ℝ (Set.Ioi 0) (fun d ↦ -((-c) • Real.logb 10 d)) :=
    (strictConcaveOn_logb_ten_Ioi.concaveOn.smul (neg_nonneg.mpr hc)).neg
  simpa [smul_eq_mul] using hneg

private lemma norm_sub_center_of_nonneg (h : ℝ) (hh : 0 ≤ h) :
    ‖(!₂[750, 750, h] : EuclideanSpace ℝ (Fin 3)) - groundLift !₂[750, 750]‖ = h := by
  have hsq :
      ‖(!₂[750, 750, h] : EuclideanSpace ℝ (Fin 3)) - groundLift !₂[750, 750]‖ ^ 2 = h ^ 2 := by
    rw [norm_sub_groundLift_sq]; norm_num
  nlinarith [norm_nonneg ((!₂[750, 750, h] : EuclideanSpace ℝ (Fin 3)) - groundLift !₂[750, 750])]

/-- Counterexample refuting concavity of `x ↦ Real.logb 10 ‖x - groundLift y‖` on
`paperRegionQ` with `y = !₂[750, 750] ∈ paperRegionS` along `(700, 750, 100)`–`(800, 750, 100)`. -/
theorem not_concaveOn_logb_norm_paperRegionQ :
    let y : EuclideanSpace ℝ (Fin 2) := !₂[750, 750]
    y ∈ paperRegionS ∧
      ¬ ConcaveOn ℝ paperRegionQ (fun x ↦ Real.logb 10 ‖x - groundLift y‖) := by
  intro y
  refine ⟨by simp [mem_paperRegionS_iff, y]; norm_num, fun hconc ↦ ?_⟩
  let x1 : EuclideanSpace ℝ (Fin 3) := !₂[700, 750, 100]
  let x2 : EuclideanSpace ℝ (Fin 3) := !₂[800, 750, 100]
  have hx1 : x1 ∈ paperRegionQ := by simp only [mem_paperRegionQ_iff, Set.mem_Ioo, x1]; norm_num
  have hx2 : x2 ∈ paperRegionQ := by simp only [mem_paperRegionQ_iff, Set.mem_Ioo, x2]; norm_num
  have hmid : (1 / 2 : ℝ) • x1 + (1 / 2 : ℝ) • x2 = !₂[750, 750, 100] := by
    ext i; fin_cases i <;> simp [x1, x2] <;> norm_num
  have hn1 : ‖x1 - groundLift y‖ = Real.sqrt 12500 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_groundLift_sq]; norm_num [x1, y]
  have hn2 : ‖x2 - groundLift y‖ = Real.sqrt 12500 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_groundLift_sq]; norm_num [x2, y]
  have hnm : ‖(!₂[750, 750, 100] : EuclideanSpace ℝ (Fin 3)) - groundLift y‖ = 100 :=
    norm_sub_center_of_nonneg 100 (by norm_num)
  have h2 := hconc.2
  have nineq := h2 hx1 hx2 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at nineq; rw [hmid, hn1, hn2, hnm] at nineq
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlt_log : Real.log 100 < Real.log (Real.sqrt 12500) :=
    Real.log_lt_log (by norm_num) (Real.lt_sqrt_of_sq_lt (by norm_num))
  have hlt_logb : Real.logb 10 100 < Real.logb 10 (Real.sqrt 12500) := by
    rw [Real.logb, Real.logb]; exact div_lt_div_of_pos_right hlt_log hlog10
  simp only [smul_eq_mul] at nineq; linarith

/-- Counterexample refuting convexity of `x ↦ Real.logb 10 ‖x - groundLift y‖` on
`paperRegionQ` with `y = !₂[750, 750] ∈ paperRegionS` along `(750, 750, 100)`–`(750, 750, 300)`. -/
theorem not_convexOn_logb_norm_paperRegionQ :
    let y : EuclideanSpace ℝ (Fin 2) := !₂[750, 750]
    y ∈ paperRegionS ∧
      ¬ ConvexOn ℝ paperRegionQ (fun x ↦ Real.logb 10 ‖x - groundLift y‖) := by
  intro y
  refine ⟨by simp [mem_paperRegionS_iff, y]; norm_num, fun hconv ↦ ?_⟩
  let x1 : EuclideanSpace ℝ (Fin 3) := !₂[750, 750, 100]
  let x2 : EuclideanSpace ℝ (Fin 3) := !₂[750, 750, 300]
  have hx1 : x1 ∈ paperRegionQ := by simp only [mem_paperRegionQ_iff, Set.mem_Ioo, x1]; norm_num
  have hx2 : x2 ∈ paperRegionQ := by simp only [mem_paperRegionQ_iff, Set.mem_Ioo, x2]; norm_num
  have hmid : (1 / 2 : ℝ) • x1 + (1 / 2 : ℝ) • x2 = !₂[750, 750, 200] := by
    ext i; fin_cases i <;> simp [x1, x2] <;> norm_num
  have hn1 : ‖x1 - groundLift y‖ = 100 := norm_sub_center_of_nonneg 100 (by norm_num)
  have hn2 : ‖x2 - groundLift y‖ = 300 := norm_sub_center_of_nonneg 300 (by norm_num)
  have hnm : ‖(!₂[750, 750, 200] : EuclideanSpace ℝ (Fin 3)) - groundLift y‖ = 200 :=
    norm_sub_center_of_nonneg 200 (by norm_num)
  have h2 := hconv.2
  have nineq := h2 hx1 hx2 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at nineq; rw [hmid, hn1, hn2, hnm] at nineq
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlog_prod : Real.log 100 + Real.log 300 = Real.log 30000 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlog_sq : Real.log 200 + Real.log 200 = Real.log 40000 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlt_log : Real.log 30000 < Real.log 40000 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlt_logb : (1 / 2 : ℝ) * Real.logb 10 100 + (1 / 2 : ℝ) * Real.logb 10 300 <
      Real.logb 10 200 := by
    rw [Real.logb, Real.logb, Real.logb]
    calc
      (1 / 2 : ℝ) * (Real.log 100 / Real.log 10) + (1 / 2 : ℝ) * (Real.log 300 / Real.log 10)
        = ((Real.log 100 + Real.log 300) / 2) / Real.log 10 := by ring
      _ < Real.log 200 / Real.log 10 := div_lt_div_of_pos_right (by linarith) hlog10
  simp only [smul_eq_mul] at nineq; linarith

/-- When all `\omega_{3,it} ≤ 0` and `lossLoS ≤ L`, `(P_2')` upper-bounds `(P_2)`. -/
theorem p2Obj_le_p2PrimeObj_of_nonpos {n T : ℕ}
    {L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ} {F eta B : ℝ} (p : ℝ)
    (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    {Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)} {X : Fin T → EuclideanSpace ℝ (Fin 3)}
    {lam theta delta : Fin n → Fin T → ℝ}
    (hw3 : ∀ i t, omega3 (lam i t) (theta i t) (delta i t) ≤ 0)
    (hLoS : ∀ i t, lossLoS F eta B (X t) (Y i t) ≤ L (X t) (Y i t)) :
    p2Obj L p g Y X lam theta delta ≤ p2PrimeObj F eta B p g Y X lam theta delta := by
  rw [p2Obj_def, p2PrimeObj_def]
  refine add_le_add le_rfl (Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_)
  exact mul_le_mul_of_nonpos_left (hLoS i t) (hw3 i t)

/-- When `0 ≤ omega3` and `lossLoS ≤ L` everywhere with at least one strict cell,
`p2PrimeObj < p2Obj`. -/
theorem p2PrimeObj_lt_p2Obj_of_pos {n T : ℕ}
    {L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ} {F eta B : ℝ} (p : ℝ)
    (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    {Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)} {X : Fin T → EuclideanSpace ℝ (Fin 3)}
    {lam theta delta : Fin n → Fin T → ℝ}
    (hw3 : ∀ i t, 0 ≤ omega3 (lam i t) (theta i t) (delta i t))
    (hLoS : ∀ i t, lossLoS F eta B (X t) (Y i t) ≤ L (X t) (Y i t))
    {i0 : Fin n} {t0 : Fin T} (hw3_pos : 0 < omega3 (lam i0 t0) (theta i0 t0) (delta i0 t0))
    (hLoS_lt : lossLoS F eta B (X t0) (Y i0 t0) < L (X t0) (Y i0 t0)) :
    p2PrimeObj F eta B p g Y X lam theta delta < p2Obj L p g Y X lam theta delta := by
  rw [p2PrimeObj_def, p2Obj_def, add_lt_add_iff_left]
  refine Finset.sum_lt_sum (fun t _ ↦ Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (hLoS i t) (hw3 i t)) ⟨t0, Finset.mem_univ t0, ?_⟩
  exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hLoS i t0) (hw3 i t0))
    ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left hLoS_lt hw3_pos⟩

/-- Bound-tracking iterate of the Lagrangian Decomposition Algorithm: outer iteration `iter`, best
upper bound `ub` in `WithTop ℝ`, and best primal lower bound `lb` in `WithBot ℝ`. -/
@[ext]
structure LDAIterate where
  /-- Current outer iteration index `k`. -/
  iter : ℕ
  /-- Best upper bound `\Omega_{\mathrm{UB}}` observed so far (`⊤` initially). -/
  ub : WithTop ℝ
  /-- Best primal lower bound `\Omega_{\mathrm{LB}}^\ast` observed so far (`⊥` initially). -/
  lb : WithBot ℝ

/-- Initial iterate of the Lagrangian decomposition loop: `iter = 0`, `ub = ⊤`, `lb = ⊥`. -/
def ldaInit : LDAIterate := ⟨0, ⊤, ⊥⟩

lemma ldaInit_def : ldaInit = ⟨0, ⊤, ⊥⟩ := by rfl

/-- Update of the running upper bound `\Omega_{\mathrm{UB}} \leftarrow \min(\Omega_{\mathrm{UB}},
\Omega_{\mathrm{LR}})`. -/
def ldaUpdateUB (st : LDAIterate) (lrVal : ℝ) : LDAIterate :=
  { st with ub := min st.ub (lrVal : WithTop ℝ) }

lemma ldaUpdateUB_def (st : LDAIterate) (lrVal : ℝ) :
    ldaUpdateUB st lrVal = { st with ub := min st.ub (lrVal : WithTop ℝ) } := by rfl

/-- Update of the tracked lower bound `\Omega_{\mathrm{LB}}^\ast \leftarrow
\max(\Omega_{\mathrm{LB}}^\ast, \Omega_D(X_k))`. -/
def ldaTrackLB (st : LDAIterate) (primalVal : ℝ) : LDAIterate :=
  { st with lb := max st.lb (primalVal : WithBot ℝ) }

lemma ldaTrackLB_def (st : LDAIterate) (primalVal : ℝ) :
    ldaTrackLB st primalVal = { st with lb := max st.lb (primalVal : WithBot ℝ) } := by rfl

/-- Combined single outer iteration updating `ub`, `lb`, and `iter`. -/
def ldaStep (st : LDAIterate) (lrVal primalVal : ℝ) : LDAIterate :=
  ⟨st.iter + 1, min st.ub (lrVal : WithTop ℝ), max st.lb (primalVal : WithBot ℝ)⟩

lemma ldaStep_def (st : LDAIterate) (lrVal primalVal : ℝ) : ldaStep st lrVal primalVal =
    ⟨st.iter + 1, min st.ub (lrVal : WithTop ℝ), max st.lb (primalVal : WithBot ℝ)⟩ := by rfl

@[simp] theorem ldaStep_iter (st : LDAIterate) (lrVal primalVal : ℝ) :
    (ldaStep st lrVal primalVal).iter = st.iter + 1 := by rfl

@[simp] theorem ldaStep_ub (st : LDAIterate) (lrVal primalVal : ℝ) :
    (ldaStep st lrVal primalVal).ub = min st.ub (lrVal : WithTop ℝ) := by rfl

@[simp] theorem ldaStep_lb (st : LDAIterate) (lrVal primalVal : ℝ) :
    (ldaStep st lrVal primalVal).lb = max st.lb (primalVal : WithBot ℝ) := by rfl

/-- Projected subgradient multiplier update `μ_{it}^+ = max(0, μ_{it} + step * g_{it})`. -/
noncomputable def ldaSubgradProject {n T : ℕ} (step : ℝ) (mu subgrad : Fin n → Fin T → ℝ) :
    Fin n → Fin T → ℝ :=
  fun i t ↦ max 0 (mu i t + step * subgrad i t)

lemma ldaSubgradProject_def {n T : ℕ} (step : ℝ) (mu subgrad : Fin n → Fin T → ℝ) :
    ldaSubgradProject step mu subgrad = fun i t ↦ max 0 (mu i t + step * subgrad i t) := by rfl

/-- Projected subgradient updates preserve dual multiplier nonnegativity. -/
theorem isDualNonneg_ldaSubgradProject {n T : ℕ} (step : ℝ)
    (lam theta delta gLam gTheta gDelta : Fin n → Fin T → ℝ) :
    IsDualNonneg (ldaSubgradProject step lam gLam) (ldaSubgradProject step theta gTheta)
      (ldaSubgradProject step delta gDelta) := by
  rw [isDualNonneg_iff]
  intro i t
  simp only [ldaSubgradProject_def]
  exact ⟨le_max_left 0 _, le_max_left 0 _, le_max_left 0 _⟩

/-- `ldaUpdateUB` is monotonically non-increasing in `ub`. -/
theorem ldaUpdateUB_ub_le (st : LDAIterate) (lrVal : ℝ) : (ldaUpdateUB st lrVal).ub ≤ st.ub := by
  rw [ldaUpdateUB_def]; exact min_le_left _ _

/-- After `ldaUpdateUB st lrVal`, `ub ≤ lrVal`. -/
theorem ldaUpdateUB_ub_le_val (st : LDAIterate) (lrVal : ℝ) :
    (ldaUpdateUB st lrVal).ub ≤ (lrVal : WithTop ℝ) := by
  rw [ldaUpdateUB_def]; exact min_le_right _ _

/-- If `v ≤ st.ub` and `v ≤ lrVal`, then `v ≤ (ldaUpdateUB st lrVal).ub`. -/
theorem ldaUpdateUB_preserves_bound {st : LDAIterate} {lrVal v : ℝ}
    (hst : (v : WithTop ℝ) ≤ st.ub) (hval : v ≤ lrVal) :
    (v : WithTop ℝ) ≤ (ldaUpdateUB st lrVal).ub := by
  rw [ldaUpdateUB_def]; exact le_min hst (WithTop.coe_le_coe.mpr hval)

/-- `ldaTrackLB` is monotonically non-decreasing in `lb`. -/
theorem ldaTrackLB_le_lb (st : LDAIterate) (primalVal : ℝ) :
    st.lb ≤ (ldaTrackLB st primalVal).lb := by
  rw [ldaTrackLB_def]; exact le_max_left _ _

/-- After `ldaTrackLB st primalVal`, `primalVal ≤ lb`. -/
theorem ldaTrackLB_val_le (st : LDAIterate) (primalVal : ℝ) :
    (primalVal : WithBot ℝ) ≤ (ldaTrackLB st primalVal).lb := by
  rw [ldaTrackLB_def]; exact le_max_right _ _

/-- `ldaTrackLB` preserves any global upper bound `opt` on primal objective values. -/
theorem ldaTrackLB_le_opt {st : LDAIterate} {primalVal opt : ℝ}
    (hst : st.lb ≤ (opt : WithBot ℝ)) (hval : primalVal ≤ opt) :
    (ldaTrackLB st primalVal).lb ≤ (opt : WithBot ℝ) := by
  rw [ldaTrackLB_def]; exact max_le hst (WithBot.coe_le_coe.mpr hval)

/-- Global optimality under the stopping criterion `st.ub = discreteObj ... Xk` when `st.ub`
upper-bounds `discreteObj` across `Q^T`. -/
theorem lda_stopping_optimal {n T : ℕ}
    {L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ} {Lmin p : ℝ}
    {g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ} {w : Fin n → ℝ}
    {Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)} {D : Fin n → Fin T → ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin 3))} {st : LDAIterate} {Xk : Fin T → EuclideanSpace ℝ (Fin 3)}
    (hub : ∀ X : Fin T → EuclideanSpace ℝ (Fin 3), (∀ t, X t ∈ Q) →
      (discreteObj L Lmin p g w Y D X : WithTop ℝ) ≤ st.ub)
    (heq : st.ub = (discreteObj L Lmin p g w Y D Xk : WithTop ℝ))
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) (hXQ : ∀ t, X t ∈ Q) :
    discreteObj L Lmin p g w Y D X ≤ discreteObj L Lmin p g w Y D Xk :=
  WithTop.coe_le_coe.mp (heq ▸ hub X hXQ)

/-- Valid one-step Lagrangian upper bound when `(ZOpt, SOpt)` solves `(P_1)` and `XOpt`
maximizes `(P_2)` over `Q^T`. -/
theorem lagrangianObj_ge_discreteObj_of_p2_opt {n T : ℕ}
    {L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ} {Lmin M p : ℝ}
    {g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ} (w : Fin n → ℝ)
    {Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)} {D : Fin n → Fin T → ℝ}
    (hD : ∀ i t, Lmin < D i t) {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hL0 : ∀ X : Fin T → EuclideanSpace ℝ (Fin 3), (∀ t, X t ∈ Q) → ∀ i t, 0 ≤ L (X t) (Y i t))
    (hLM : ∀ X : Fin T → EuclideanSpace ℝ (Fin 3), (∀ t, X t ∈ Q) → ∀ i t, L (X t) (Y i t) ≤ M)
    (hLDM : ∀ X : Fin T → EuclideanSpace ℝ (Fin 3), (∀ t, X t ∈ Q) →
      ∀ i t, L (X t) (Y i t) - D i t ≤ M)
    {XOpt : Fin T → EuclideanSpace ℝ (Fin 3)} {ZOpt SOpt lam theta delta : Fin n → Fin T → ℝ}
    (hdual : IsDualNonneg lam theta delta) (hM0 : 0 ≤ M)
    (hP1 : ZOpt = p1OptZMat Lmin M w D lam theta delta ∧
      SOpt = p1OptSMat Lmin M w D lam theta delta)
    (hP2 : ∀ X : Fin T → EuclideanSpace ℝ (Fin 3), (∀ t, X t ∈ Q) →
      p2Obj L p g Y X lam theta delta ≤ p2Obj L p g Y XOpt lam theta delta)
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) (hXQ : ∀ t, X t ∈ Q) :
    discreteObj L Lmin p g w Y D X ≤
      lagrangianObj L Lmin M p g w Y D XOpt ZOpt SOpt lam theta delta := by
  have hcan := isLinearizedFeasible_canonical L Y D X (hL0 X hXQ) (hLM X hXQ) (hLDM X hXQ)
  have hobj : linearizedObj Lmin p g w D X (canonicalCoverZ L Y D X) (canonicalCoverS L Y D X) =
      discreteObj L Lmin p g w Y D X := by
    rw [linearizedObj_eq_binaryObj p g w (fun i t ↦ (hD i t).ne') hcan,
      binaryObj_canonicalCoverZ_eq_discreteObj L p g w Y hD X]
  rw [← hobj, lagrangianObj_eq_p1_add_p2_add_const]
  refine linearizedObj_le_p1_add_p2_add_const p g w hcan hdual ?_ (hP2 X hXQ)
  rw [hP1.1, hP1.2]
  exact p1Obj_le_p1Opt hM0 w D _ _ lam theta delta hcan.isP1Feasible

/-- End-to-end upper-bound and stopping theorem for `ldaUpdateUB` when each dual step maximizes
the exact subproblem `(P_2)` rather than `(P_2')`. -/
theorem lda_updateUB_stopping_optimal {n T : ℕ}
    {L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ} {Lmin M p : ℝ}
    {g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ} (w : Fin n → ℝ)
    {Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)} {D : Fin n → Fin T → ℝ}
    (hD : ∀ i t, Lmin < D i t) {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hL0 : ∀ X : Fin T → EuclideanSpace ℝ (Fin 3), (∀ t, X t ∈ Q) → ∀ i t, 0 ≤ L (X t) (Y i t))
    (hLM : ∀ X : Fin T → EuclideanSpace ℝ (Fin 3), (∀ t, X t ∈ Q) → ∀ i t, L (X t) (Y i t) ≤ M)
    (hLDM : ∀ X : Fin T → EuclideanSpace ℝ (Fin 3), (∀ t, X t ∈ Q) →
      ∀ i t, L (X t) (Y i t) - D i t ≤ M)
    {st : LDAIterate} (hst : ∀ X : Fin T → EuclideanSpace ℝ (Fin 3), (∀ t, X t ∈ Q) →
      (discreteObj L Lmin p g w Y D X : WithTop ℝ) ≤ st.ub)
    {XOpt Xk : Fin T → EuclideanSpace ℝ (Fin 3)} {ZOpt SOpt lam theta delta : Fin n → Fin T → ℝ}
    (hdual : IsDualNonneg lam theta delta) (hM0 : 0 ≤ M)
    (hP1 : ZOpt = p1OptZMat Lmin M w D lam theta delta ∧
      SOpt = p1OptSMat Lmin M w D lam theta delta)
    (hP2 : ∀ X : Fin T → EuclideanSpace ℝ (Fin 3), (∀ t, X t ∈ Q) →
      p2Obj L p g Y X lam theta delta ≤ p2Obj L p g Y XOpt lam theta delta)
    (heq : (ldaUpdateUB st
      (lagrangianObj L Lmin M p g w Y D XOpt ZOpt SOpt lam theta delta)).ub =
        (discreteObj L Lmin p g w Y D Xk : WithTop ℝ))
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) (hXQ : ∀ t, X t ∈ Q) :
    discreteObj L Lmin p g w Y D X ≤ discreteObj L Lmin p g w Y D Xk := by
  have hub : ∀ X' : Fin T → EuclideanSpace ℝ (Fin 3), (∀ t, X' t ∈ Q) →
      (discreteObj L Lmin p g w Y D X' : WithTop ℝ) ≤
        (ldaUpdateUB st
          (lagrangianObj L Lmin M p g w Y D XOpt ZOpt SOpt lam theta delta)).ub :=
    fun X' hX'Q ↦ ldaUpdateUB_preserves_bound (hst X' hX'Q)
      (lagrangianObj_ge_discreteObj_of_p2_opt w hD hL0 hLM hLDM hdual hM0 hP1 hP2 X' hX'Q)
  exact lda_stopping_optimal (Q := Q) hub heq X hXQ

/-- Corrected one-step Lagrangian upper bound when `XOpt` only maximizes the LoS-relaxed
subproblem `(P_2')` under `ω₃ ≤ 0` and `lossLoS ≤ L`: adding a bound `gap` on the relaxation
gap `p2PrimeObj XOpt - p2Obj XOpt` at `XOpt` compensates for evaluating `lagrangianObj` at a
`(P_2')`-maximizer rather than an exact `(P_2)`-maximizer. -/
theorem lagrangianObj_p2Prime_gap_ge_discreteObj {n T : ℕ}
    {L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℝ} {F eta B Lmin M p : ℝ}
    {g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ} (w : Fin n → ℝ)
    {Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)} {D : Fin n → Fin T → ℝ}
    (hD : ∀ i t, Lmin < D i t) {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hL0 : ∀ X : Fin T → EuclideanSpace ℝ (Fin 3), (∀ t, X t ∈ Q) → ∀ i t, 0 ≤ L (X t) (Y i t))
    (hLM : ∀ X : Fin T → EuclideanSpace ℝ (Fin 3), (∀ t, X t ∈ Q) → ∀ i t, L (X t) (Y i t) ≤ M)
    (hLDM : ∀ X : Fin T → EuclideanSpace ℝ (Fin 3), (∀ t, X t ∈ Q) →
      ∀ i t, L (X t) (Y i t) - D i t ≤ M)
    {XOpt : Fin T → EuclideanSpace ℝ (Fin 3)} {ZOpt SOpt lam theta delta : Fin n → Fin T → ℝ}
    (hdual : IsDualNonneg lam theta delta) (hM0 : 0 ≤ M)
    (hP1 : ZOpt = p1OptZMat Lmin M w D lam theta delta ∧
      SOpt = p1OptSMat Lmin M w D lam theta delta)
    (hP2' : ∀ X : Fin T → EuclideanSpace ℝ (Fin 3), (∀ t, X t ∈ Q) →
      p2PrimeObj F eta B p g Y X lam theta delta ≤
        p2PrimeObj F eta B p g Y XOpt lam theta delta)
    (hw3 : ∀ i t, omega3 (lam i t) (theta i t) (delta i t) ≤ 0)
    (hLoS : ∀ X : Fin T → EuclideanSpace ℝ (Fin 3), (∀ t, X t ∈ Q) →
      ∀ i t, lossLoS F eta B (X t) (Y i t) ≤ L (X t) (Y i t))
    {gap : ℝ} (hgap : p2PrimeObj F eta B p g Y XOpt lam theta delta -
      p2Obj L p g Y XOpt lam theta delta ≤ gap)
    (X : Fin T → EuclideanSpace ℝ (Fin 3)) (hXQ : ∀ t, X t ∈ Q) :
    discreteObj L Lmin p g w Y D X ≤
      lagrangianObj L Lmin M p g w Y D XOpt ZOpt SOpt lam theta delta + gap := by
  have hcan := isLinearizedFeasible_canonical L Y D X (hL0 X hXQ) (hLM X hXQ) (hLDM X hXQ)
  have hobj : linearizedObj Lmin p g w D X (canonicalCoverZ L Y D X) (canonicalCoverS L Y D X) =
      discreteObj L Lmin p g w Y D X := by
    rw [linearizedObj_eq_binaryObj p g w (fun i t ↦ (hD i t).ne') hcan,
      binaryObj_canonicalCoverZ_eq_discreteObj L p g w Y hD X]
  have hP1le : p1Obj Lmin M w D (canonicalCoverZ L Y D X)
      (canonicalCoverS L Y D X) lam theta delta ≤
      p1Obj Lmin M w D ZOpt SOpt lam theta delta := by
    rw [hP1.1, hP1.2]
    exact p1Obj_le_p1Opt hM0 w D _ _ lam theta delta hcan.isP1Feasible
  have hP2_X : p2Obj L p g Y X lam theta delta ≤
      p2PrimeObj F eta B p g Y X lam theta delta :=
    p2Obj_le_p2PrimeObj_of_nonpos p g hw3 (hLoS X hXQ)
  have hP2X' := hP2' X hXQ
  have hP2le : p2Obj L p g Y X lam theta delta ≤ p2Obj L p g Y XOpt lam theta delta + gap := by
    linarith [hP2_X, hP2X', hgap]
  have hlin_le : linearizedObj Lmin p g w D X
      (canonicalCoverZ L Y D X) (canonicalCoverS L Y D X) ≤
      lagrangianObj L Lmin M p g w Y D X
        (canonicalCoverZ L Y D X) (canonicalCoverS L Y D X) lam theta delta :=
    linearizedObj_le_lagrangianObj p g w hcan hdual
  rw [← hobj, lagrangianObj_eq_p1_add_p2_add_const]
  rw [lagrangianObj_eq_p1_add_p2_add_const] at hlin_le
  linarith [hP1le, hP2le]

end P2RelaxationAndLDA

/-! ### 4. Physical suburban instantiations and Section 4.1 errata witnesses -/

section SuburbanLagrangianInstantiation

/-- Physical suburban instantiation of `lagrangianObj_ge_discreteObj_of_p2_opt` with
`pathLoss suburbanChannel`, `relocDist`, `paperRegionQ`, `paperRegionS`, `Lmin = 70`, and
`M = 131`. -/
theorem suburban_lagrangian_upper_bound {n T : ℕ} (p : ℝ) (x0 xEnd : EuclideanSpace ℝ (Fin 3))
    (w : Fin n → ℝ) {Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)}
    (hY : ∀ i t, Y i t ∈ paperRegionS) {D : Fin n → Fin T → ℝ} (hD : ∀ i t, 70 < D i t)
    {XOpt : Fin T → EuclideanSpace ℝ (Fin 3)} {ZOpt SOpt lam theta delta : Fin n → Fin T → ℝ}
    (hdual : IsDualNonneg lam theta delta)
    (hP1 : ZOpt = p1OptZMat 70 131 w D lam theta delta ∧
      SOpt = p1OptSMat 70 131 w D lam theta delta)
    (hP2 : ∀ X : Fin T → EuclideanSpace ℝ (Fin 3), (∀ t, X t ∈ paperRegionQ) →
      p2Obj (pathLoss suburbanChannel) p (relocDist x0 xEnd) Y X lam theta delta ≤
        p2Obj (pathLoss suburbanChannel) p (relocDist x0 xEnd) Y XOpt lam theta delta)
    {X : Fin T → EuclideanSpace ℝ (Fin 3)} (hXQ : ∀ t, X t ∈ paperRegionQ) :
    discreteObj (pathLoss suburbanChannel) 70 p (relocDist x0 xEnd) w Y D X ≤
      lagrangianObj (pathLoss suburbanChannel) 70 131 p (relocDist x0 xEnd) w Y D XOpt ZOpt SOpt
        lam theta delta :=
  lagrangianObj_ge_discreteObj_of_p2_opt w hD (Q := paperRegionQ)
    (fun X' hX' i t ↦ by linarith [(suburban_pathLoss_bounds (hX' t) (hY i t)).1])
    (fun X' hX' i t ↦ (suburban_pathLoss_bounds (hX' t) (hY i t)).2.le)
    (fun X' hX' i t ↦ by linarith [(suburban_pathLoss_bounds (hX' t) (hY i t)).2, hD i t])
    hdual (by norm_num) hP1 hP2 X hXQ

/-- Whenever all `\omega_{3,it} ≥ 0` with at least one strictly positive multiplier and
`X t ≠ groundLift (Y i t)` everywhere, `p2PrimeObj` strictly underestimates
`p2Obj (pathLoss suburbanChannel)`. -/
theorem suburban_p2Prime_lt_p2_at_positive_omega3 {n T : ℕ} (p : ℝ)
    (g : (Fin T → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (Y : Fin n → Fin T → EuclideanSpace ℝ (Fin 2)) (X : Fin T → EuclideanSpace ℝ (Fin 3))
    (hXY : ∀ i t, X t ≠ groundLift (Y i t))
    {lam theta delta : Fin n → Fin T → ℝ}
    (hw3 : ∀ i t, 0 ≤ omega3 (lam i t) (theta i t) (delta i t))
    {i0 : Fin n} {t0 : Fin T} (hw3_pos : 0 < omega3 (lam i0 t0) (theta i0 t0) (delta i0 t0)) :
    p2PrimeObj suburbanChannel.freqConst suburbanChannel.eta suburbanChannel.losDiff
      p g Y X lam theta delta <
    p2Obj (pathLoss suburbanChannel) p g Y X lam theta delta := by
  have hlt : ∀ i t, lossLoS suburbanChannel.freqConst suburbanChannel.eta suburbanChannel.losDiff
      (X t) (Y i t) < pathLoss suburbanChannel (X t) (Y i t) :=
    fun i t ↦ lossLoS_lt_pathLoss suburbanChannel
      (by simp; norm_num) (by simp; norm_num) (hXY i t)
  exact p2PrimeObj_lt_p2Obj_of_pos p g hw3 (fun i t ↦ (hlt i t).le) hw3_pos (hlt i0 t0)

/-- Concrete 2-user, 2-interval suburban witness inside `paperRegionQ × paperRegionS` on
`pathLoss suburbanChannel` and `relocDist` showing `p2PrimeObj < p2Obj` under dual-nonnegative
multipliers (`\lambda = 1, \vartheta = 0, \delta = 0`). -/
theorem suburban_p2Prime_lt_p2_witness :
    let x0 : EuclideanSpace ℝ (Fin 3) := !₂[400, 400, 100]
    let xEnd : EuclideanSpace ℝ (Fin 3) := !₂[900, 900, 120]
    let X : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![!₂[500, 500, 100], !₂[800, 800, 100]]
    let Y : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![![!₂[500, 500], !₂[1200, 1200]], ![!₂[1200, 1200], !₂[800, 800]]]
    let lam : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let theta : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    let delta : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    (∀ t, X t ∈ paperRegionQ) ∧ (∀ i t, Y i t ∈ paperRegionS) ∧
      IsDualNonneg lam theta delta ∧
      p2PrimeObj suburbanChannel.freqConst suburbanChannel.eta suburbanChannel.losDiff
        0.5 (relocDist x0 xEnd) Y X lam theta delta <
      p2Obj (pathLoss suburbanChannel) 0.5 (relocDist x0 xEnd) Y X lam theta delta := by
  intro x0 xEnd X Y lam theta delta
  have hXQ : ∀ t, X t ∈ paperRegionQ := fun t ↦ by
    fin_cases t <;> simp [mem_paperRegionQ_iff, X] <;> norm_num
  have hYS : ∀ i t, Y i t ∈ paperRegionS := fun i t ↦ by
    fin_cases i <;> fin_cases t <;> simp [mem_paperRegionS_iff, Y] <;> norm_num
  have hXY : ∀ i t, X t ≠ groundLift (Y i t) := fun i t h ↦ by
    have h2 : (X t) 2 = 0 := by
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
      simpa [groundLift_apply_two] using hcoord
    have hx2 : (X t) 2 ∈ Set.Ioo (50 : ℝ) 500 := ((mem_paperRegionQ_iff _).mp (hXQ t)).2.2
    linarith [hx2.1]
  have hdual : IsDualNonneg lam theta delta := by
    rw [isDualNonneg_iff]; intro i t; norm_num [lam, theta, delta]
  refine ⟨hXQ, hYS, hdual, ?_⟩
  exact suburban_p2Prime_lt_p2_at_positive_omega3 0.5 (relocDist x0 xEnd) Y X hXY
    (fun i t ↦ by rw [omega3_def]; norm_num [lam, theta, delta])
    (i0 := 0) (t0 := 0) (by rw [omega3_def]; norm_num [lam, theta, delta])

/-- Counterexample inside `paperRegionQ × paperRegionS` on `pathLoss suburbanChannel` and
`relocDist` showing that replacing `(P_2)` with `(P_2')` in `ldaUpdateUB` fails to produce a
valid upper bound on `discreteObj` and triggers premature stopping strictly below optimum, even
when `\omega_{3,it} < 0` everywhere (`\lambda = 0`, `\vartheta = 1/70`, `\delta = 0`,
`w = 1`, `D = 140`, `Lmin = 70`, `M = 131`, `p = 45/100000`, `x0 = xEnd = (950, 500, 51)`,
`Y = (500, 500)`): `Xk = fun _ ↦ (950, 500, 51)` globally maximizes `p2PrimeObj` over
`paperRegionQ`, `(Zk, Sk)` maximizes `(P_1)`, `ub = (discreteObj ... Xk : WithTop ℝ)` stops
immediately, yet feasible `Xs = fun _ ↦ (950, 500, 187) ∈ paperRegionQ` has strictly higher
`discreteObj`. -/
theorem suburban_lda_p2Prime_ub_fails :
    let x0 : EuclideanSpace ℝ (Fin 3) := !₂[950, 500, 51]
    let Y : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ !₂[500, 500]
    let D : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 140
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let p : ℝ := 45 / 100000
    let lam : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let theta : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1 / 70
    let delta : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let Xk : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[950, 500, 51]
    let Xs : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[950, 500, 187]
    let Zk := p1OptZMat 70 131 w D lam theta delta
    let Sk := p1OptSMat 70 131 w D lam theta delta
    let lrVal := lagrangianObj (pathLoss suburbanChannel) 70 131 p (relocDist x0 x0)
      w Y D Xk Zk Sk lam theta delta
    let st₁ := ldaUpdateUB ldaInit lrVal
    (∀ t, Xk t ∈ paperRegionQ) ∧ (∀ t, Xs t ∈ paperRegionQ) ∧
      (∀ i t, Y i t ∈ paperRegionS) ∧ (∀ i, w i ∈ Set.Icc 0 1) ∧ (∀ i t, 70 < D i t) ∧
      IsDualNonneg lam theta delta ∧
      (∀ i t, omega3 (lam i t) (theta i t) (delta i t) < 0) ∧
      (∀ X : Fin 1 → EuclideanSpace ℝ (Fin 3), (∀ t, X t ∈ paperRegionQ) →
        p2PrimeObj suburbanChannel.freqConst suburbanChannel.eta suburbanChannel.losDiff
          p (relocDist x0 x0) Y X lam theta delta ≤
        p2PrimeObj suburbanChannel.freqConst suburbanChannel.eta suburbanChannel.losDiff
          p (relocDist x0 x0) Y Xk lam theta delta) ∧
      st₁.ub = (discreteObj (pathLoss suburbanChannel) 70 p (relocDist x0 x0) w Y D Xk :
        WithTop ℝ) ∧
      discreteObj (pathLoss suburbanChannel) 70 p (relocDist x0 x0) w Y D Xk <
        discreteObj (pathLoss suburbanChannel) 70 p (relocDist x0 x0) w Y D Xs := by
  intro x0 Y D w p lam theta delta Xk Xs Zk Sk lrVal st₁
  have hXkQ : ∀ t, Xk t ∈ paperRegionQ := fun _ ↦ by
    simp [mem_paperRegionQ_iff, Xk]; norm_num
  have hXsQ : ∀ t, Xs t ∈ paperRegionQ := fun _ ↦ by
    simp [mem_paperRegionQ_iff, Xs]; norm_num
  have hYS : ∀ i t, Y i t ∈ paperRegionS := fun _ _ ↦ by
    simp [mem_paperRegionS_iff, Y]; norm_num
  have hw : ∀ i, w i ∈ Set.Icc 0 1 := fun _ ↦ by simp [w]
  have hD : ∀ i t, (70 : ℝ) < D i t := fun _ _ ↦ by norm_num [D]
  have hdual : IsDualNonneg lam theta delta := by
    rw [isDualNonneg_iff]; intro _ _; norm_num [lam, theta, delta]
  have hw3_neg : ∀ i t, omega3 (lam i t) (theta i t) (delta i t) < 0 := fun _ _ ↦ by
    rw [omega3_def]; norm_num [lam, theta, delta]
  have hn_k : ‖Xk 0 - groundLift (Y 0 0)‖ = Real.sqrt 205101 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_groundLift_sq]; norm_num [Xk, Y]
  have hn_s : ‖Xs 0 - groundLift (Y 0 0)‖ = Real.sqrt 237469 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_groundLift_sq]; norm_num [Xs, Y]
  have hXk_x0 : Xk 0 = x0 := rfl
  have hreloc_k : relocDist x0 x0 Xk = 0 := relocDist_const_one x0
  have hp2Prime_opt : ∀ X : Fin 1 → EuclideanSpace ℝ (Fin 3), (∀ t, X t ∈ paperRegionQ) →
      p2PrimeObj suburbanChannel.freqConst suburbanChannel.eta suburbanChannel.losDiff
        p (relocDist x0 x0) Y X lam theta delta ≤
      p2PrimeObj suburbanChannel.freqConst suburbanChannel.eta suburbanChannel.losDiff
        p (relocDist x0 x0) Y Xk lam theta delta := by
    intro X hXQ
    rw [p2PrimeObj_eq_const_add, p2PrimeObj_eq_const_add]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hx0_mem : X 0 ∈ paperRegionQ := hXQ 0
    have hX_alt : 50 < (X 0) 2 := ((mem_paperRegionQ_iff _).mp hx0_mem).2.2.1
    have hnormX_gt : 50 < ‖X 0 - groundLift (Y 0 0)‖ := by
      have hsq : (50 : ℝ) ^ 2 < ‖X 0 - groundLift (Y 0 0)‖ ^ 2 := by
        rw [norm_sub_groundLift_sq]
        nlinarith [sq_nonneg ((X 0) 0 - (Y 0 0) 0), sq_nonneg ((X 0) 1 - (Y 0 0) 1)]
      nlinarith [norm_nonneg (X 0 - groundLift (Y 0 0))]
    have hn_k_pos : 0 < ‖Xk 0 - groundLift (Y 0 0)‖ := by rw [hn_k]; positivity
    have hrelocX : 2 * ‖X 0 - x0‖ ≤ relocDist x0 x0 X := by
      rw [relocDist_def, Fin.sum_univ_two]
      have h0 : trajExtend x0 x0 X (Fin.castSucc 0) = x0 := by simp [trajExtend_def]
      have h1 : trajExtend x0 x0 X (Fin.succ 0) = X 0 := by simp [trajExtend_def]
      have h1' : trajExtend x0 x0 X (Fin.castSucc 1) = X 0 := by simp [trajExtend_def]
      have h2 : trajExtend x0 x0 X (Fin.succ 1) = x0 := by simp [trajExtend_def]
      rw [h0, h1, h1', h2, norm_sub_rev x0 (X 0)]; linarith
    have hw5 : omega5 suburbanChannel.eta (omega3 (lam 0 0) (theta 0 0) (delta 0 0)) =
        -(2 / 7) := by
      rw [omega5_def, omega3_def, suburbanChannel_eta]; norm_num [lam, theta, delta]
    have hlog_bound : -(2 / 7 : ℝ) * Real.logb 10 ‖X 0 - groundLift (Y 0 0)‖ -
        (-(2 / 7 : ℝ) * Real.logb 10 ‖Xk 0 - groundLift (Y 0 0)‖) ≤
        2 * p * ‖X 0 - x0‖ := by
      rw [show -(2 / 7 : ℝ) * Real.logb 10 ‖X 0 - groundLift (Y 0 0)‖ -
          (-(2 / 7 : ℝ) * Real.logb 10 ‖Xk 0 - groundLift (Y 0 0)‖) =
          (2 / 7) * Real.logb 10 (‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖) by
        rw [Real.logb_div hn_k_pos.ne' (by linarith)]; ring]
      by_cases hdist : ‖Xk 0 - groundLift (Y 0 0)‖ ≤ ‖X 0 - groundLift (Y 0 0)‖
      · have hratio : ‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖ ≤ 1 :=
          (div_le_one (by linarith)).mpr hdist
        have hlog_nonpos :
            Real.logb 10 (‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖) ≤ 0 :=
          Real.logb_nonpos (by norm_num) (div_pos hn_k_pos (by linarith)).le hratio
        have hmul_nonpos : (2 / 7 : ℝ) *
            Real.logb 10 (‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by norm_num) hlog_nonpos
        have hp0 : 0 ≤ 2 * p * ‖X 0 - x0‖ := by positivity
        exact hmul_nonpos.trans hp0
      · push Not at hdist
        have htri : ‖Xk 0 - groundLift (Y 0 0)‖ - ‖X 0 - groundLift (Y 0 0)‖ ≤
            ‖X 0 - x0‖ := by
          rw [← hXk_x0]
          have hsub : Xk 0 - groundLift (Y 0 0) =
              (Xk 0 - X 0) + (X 0 - groundLift (Y 0 0)) := by abel
          have hle := norm_add_le (Xk 0 - X 0) (X 0 - groundLift (Y 0 0))
          rw [← hsub, norm_sub_rev (Xk 0) (X 0)] at hle
          linarith
        have hlog10_gt2302 : (2.302584 : ℝ) < Real.log 10 := by
          rw [Real.log_ten_eq]
          linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
        have hlog10_gt : (2 : ℝ) < Real.log 10 := by linarith
        have hlog_le : Real.log (‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖) ≤
            ‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖ - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hn_k_pos (by linarith))
        have hlogb_pos : 0 ≤ Real.logb 10
            (‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖) :=
          Real.logb_nonneg (by norm_num) ((one_le_div (by linarith)).mpr hdist.le)
        by_cases hlow : ‖X 0 - groundLift (Y 0 0)‖ ≤ 130
        · have hn_k_lt : ‖Xk 0 - groundLift (Y 0 0)‖ < 453 := by
            rw [hn_k]; exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
          have hlogb_lt : Real.logb 10
              (‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖) < 1 := by
            refine (Real.logb_lt_iff_lt_rpow (by norm_num) (div_pos hn_k_pos (by linarith))).mpr ?_
            rw [Real.rpow_one, div_lt_iff₀ (by linarith)]; linarith
          have hn_k_gt : (452 : ℝ) < ‖Xk 0 - groundLift (Y 0 0)‖ := by
            rw [hn_k]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
          have hdiff_gt : (322 : ℝ) < ‖X 0 - x0‖ := by linarith
          have h27_lt : (2 / 7 : ℝ) * Real.logb 10
              (‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖) < 2 / 7 := by
            linarith
          have hp_gt : (2 / 7 : ℝ) < 2 * p * ‖X 0 - x0‖ := by
            dsimp only [p]; linarith
          linarith
        · push Not at hlow
          by_cases hmid138 : ‖X 0 - groundLift (Y 0 0)‖ ≤ 138
          · have hn_k_lt : ‖Xk 0 - groundLift (Y 0 0)‖ < 453 := by
              rw [hn_k]; exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
            have hpow3 : (‖Xk 0 - groundLift (Y 0 0)‖ /
                ‖X 0 - groundLift (Y 0 0)‖) ^ 3 < (10 : ℝ) ^ 2 := by
              have hdiv_lt : ‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖ <
                  453 / 130 := by
                rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
                nlinarith
              calc
                (‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖) ^ 3
                  < (453 / 130 : ℝ) ^ 3 :=
                    pow_lt_pow_left₀ hdiv_lt (div_nonneg hn_k_pos.le (by linarith)) (by norm_num)
                _ < (10 : ℝ) ^ 2 := by norm_num
            have hlogb_lt : Real.logb 10
                (‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖) < 2 / 3 := by
              have hp3 : Real.logb 10
                  ((‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖) ^ 3) <
                  Real.logb 10 ((10 : ℝ) ^ 2) :=
                Real.logb_lt_logb (by norm_num)
                  (pow_pos (div_pos hn_k_pos (by linarith)) 3) hpow3
              rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hp3
              norm_num at hp3; linarith
            have hn_k_gt : (452 : ℝ) < ‖Xk 0 - groundLift (Y 0 0)‖ := by
              rw [hn_k]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
            have hdiff_gt : (314 : ℝ) < ‖X 0 - x0‖ := by linarith
            have hp_gt : (4 / 21 : ℝ) < 2 * p * ‖X 0 - x0‖ := by
              dsimp only [p]; linarith
            linarith
          · push Not at hmid138
            have hratio_sub : ‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖ - 1 =
                (‖Xk 0 - groundLift (Y 0 0)‖ - ‖X 0 - groundLift (Y 0 0)‖) /
                  ‖X 0 - groundLift (Y 0 0)‖ := by
              field_simp [show ‖X 0 - groundLift (Y 0 0)‖ ≠ 0 by linarith]
            have hdiv_le : (‖Xk 0 - groundLift (Y 0 0)‖ - ‖X 0 - groundLift (Y 0 0)‖) /
                ‖X 0 - groundLift (Y 0 0)‖ ≤ ‖X 0 - x0‖ / 138 := by
              calc
                (‖Xk 0 - groundLift (Y 0 0)‖ - ‖X 0 - groundLift (Y 0 0)‖) /
                    ‖X 0 - groundLift (Y 0 0)‖
                  ≤ ‖X 0 - x0‖ / ‖X 0 - groundLift (Y 0 0)‖ :=
                    div_le_div_of_nonneg_right htri (by linarith)
                _ ≤ ‖X 0 - x0‖ / 138 :=
                    div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hmid138.le
            have hlog_nonneg : 0 ≤ Real.log
                (‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖) :=
              Real.log_nonneg ((one_le_div (by linarith)).mpr hdist.le)
            have hlogb_le : Real.logb 10
                (‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖) ≤
                (‖X 0 - x0‖ / 138) / 2.302584 := by
              rw [Real.logb]
              have hdiv1 : Real.log (‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖) /
                  Real.log 10 ≤
                  Real.log (‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖) /
                    2.302584 :=
                div_le_div_of_nonneg_left hlog_nonneg (by norm_num) hlog10_gt2302.le
              have hlog_ub : Real.log (‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖) ≤
                  ‖X 0 - x0‖ / 138 := by
                calc
                  Real.log (‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖)
                    ≤ ‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖ - 1 := hlog_le
                  _ = (‖Xk 0 - groundLift (Y 0 0)‖ - ‖X 0 - groundLift (Y 0 0)‖) /
                        ‖X 0 - groundLift (Y 0 0)‖ := hratio_sub
                  _ ≤ ‖X 0 - x0‖ / 138 := hdiv_le
              have hdiv2 : Real.log (‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖) /
                  2.302584 ≤ (‖X 0 - x0‖ / 138) / 2.302584 :=
                div_le_div_of_nonneg_right hlog_ub (by norm_num)
              exact hdiv1.trans hdiv2
            have hbound : (2 / 7 : ℝ) * ((‖X 0 - x0‖ / 138) / 2.302584) ≤
                2 * p * ‖X 0 - x0‖ := by
              dsimp only [p]
              have hcoeff : (2 / 7 : ℝ) * (1 / 138 / 2.302584) ≤ 2 * (45 / 100000) := by norm_num
              have hrew : (2 / 7 : ℝ) * ((‖X 0 - x0‖ / 138) / 2.302584) =
                  ((2 / 7 : ℝ) * (1 / 138 / 2.302584)) * ‖X 0 - x0‖ := by ring
              rw [hrew]
              exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
            have hmul : (2 / 7 : ℝ) *
                Real.logb 10 (‖Xk 0 - groundLift (Y 0 0)‖ / ‖X 0 - groundLift (Y 0 0)‖) ≤
                (2 / 7 : ℝ) * ((‖X 0 - x0‖ / 138) / 2.302584) :=
              mul_le_mul_of_nonneg_left hlogb_le (by norm_num)
            exact hmul.trans hbound
    rw [hw5, hreloc_k]; nlinarith
  have hZk1 : Zk 0 0 = 1 := by
    change p1OptZ 131 (omega1 (w 0) (D 0 0) 70 131 (theta 0 0) (delta 0 0))
      (omega2 (w 0) (D 0 0) 70 (lam 0 0) (theta 0 0)) = 1
    rw [p1OptZ_def]
    have hw1 : (0 : ℝ) ≤ omega1 (w 0) (D 0 0) 70 131 (theta 0 0) (delta 0 0) := by
      rw [omega1_def, nuParam_def]; norm_num [w, D, theta, delta]
    simp [hw1]
  have hSk : Sk 0 0 = 131 := by
    change p1OptS 131 (omega1 (w 0) (D 0 0) 70 131 (theta 0 0) (delta 0 0))
      (omega2 (w 0) (D 0 0) 70 (lam 0 0) (theta 0 0)) = 131
    rw [p1OptS_def]
    have hw1 : (0 : ℝ) ≤ omega1 (w 0) (D 0 0) 70 131 (theta 0 0) (delta 0 0) := by
      rw [omega1_def, nuParam_def]; norm_num [w, D, theta, delta]
    have hw2 : (0 : ℝ) ≤ omega2 (w 0) (D 0 0) 70 (lam 0 0) (theta 0 0) := by
      rw [omega2_def, kappaParam_def]; norm_num [w, D, lam, theta]
    simp [hw1, hw2]
  have hlr_eq : lrVal =
      discreteObj (pathLoss suburbanChannel) 70 p (relocDist x0 x0) w Y D Xk := by
    have hL_k_le : pathLoss suburbanChannel (Xk 0) (Y 0 0) ≤ 140 := by
      have h131 := (suburban_pathLoss_bounds (hXkQ 0) (hYS 0 0)).2; linarith
    have hcov_k : coverageLevel (pathLoss suburbanChannel) 70 (Xk 0) (Y 0 0) (D 0 0) =
        (140 - pathLoss suburbanChannel (Xk 0) (Y 0 0)) / 70 := by
      rw [coverageLevel_eq_div_of_le (pathLoss suburbanChannel) (Xk 0) (Y 0 0)
        (by norm_num [D] : (70 : ℝ) < D 0 0) hL_k_le]
      norm_num [D]
    dsimp only [lrVal]
    rw [lagrangianObj_eq_omega_sum,
      discreteObj_eq_sum_coverageLevel (pathLoss suburbanChannel) p (relocDist x0 x0) w Y hD Xk]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [hreloc_k, hZk1, hSk, hcov_k, omega1_def, omega2_def, omega3_def, omega4_def,
      nuParam_def, kappaParam_def]
    norm_num [w, D, lam, theta, delta]; ring
  have hst₁ : st₁.ub =
      (discreteObj (pathLoss suburbanChannel) 70 p (relocDist x0 x0) w Y D Xk : WithTop ℝ) := by
    dsimp only [st₁]; rw [ldaUpdateUB_def, ldaInit_def, min_eq_right le_top, hlr_eq]
  have hreloc_s : relocDist x0 x0 Xs = 272 := by
    rw [relocDist_def, Fin.sum_univ_two]
    have hd1_vec : ‖Xs 0 - x0‖ = 136 := by
      have hsq : ‖Xs 0 - x0‖ ^ 2 = 136 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num [Xs, x0]
      nlinarith [norm_nonneg (Xs 0 - x0)]
    have hd1 : ‖trajExtend x0 x0 Xs (Fin.succ 0) -
        trajExtend x0 x0 Xs (Fin.castSucc 0)‖ = 136 := by
      simpa [trajExtend_def] using hd1_vec
    have hd2 : ‖trajExtend x0 x0 Xs (Fin.succ 1) -
        trajExtend x0 x0 Xs (Fin.castSucc 1)‖ = 136 := by
      have hrev : ‖x0 - Xs 0‖ = 136 := by rw [norm_sub_rev]; exact hd1_vec
      simpa [trajExtend_def] using hrev
    rw [hd1, hd2]; norm_num
  have hθk : elevAngleDeg (Xk 0) (Y 0 0) < 6.81 := by
    have hz : (Xk 0) 2 ≠ 0 := by norm_num [Xk]
    have hr : horizDist (Xk 0) (Y 0 0) = 450 := by
      have hsq : horizDist (Xk 0) (Y 0 0) ^ 2 = 450 ^ 2 := by
        rw [horizDist_sq]; norm_num [Xk, Y]
      nlinarith [horizDist_nonneg (Xk 0) (Y 0 0)]
    have hH : vertDist (Xk 0) = 51 := by norm_num [vertDist_def, Xk]
    rw [elevAngleDeg_eq_arctan_div hz (by rw [hr]; norm_num), hH, hr]
    have harc : Real.arctan ((51 : ℝ) / 450) ≤ 51 / 450 := Real.arctan_le_self (by norm_num)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hdiv : (180 : ℝ) / Real.pi < 60 := by rw [div_lt_iff₀ Real.pi_pos]; linarith
    calc
      (180 / Real.pi) * Real.arctan (51 / 450) ≤ (180 / Real.pi) * (51 / 450) :=
        mul_le_mul_of_nonneg_left harc (by positivity)
      _ < 60 * (51 / 450) := mul_lt_mul_of_pos_right hdiv (by norm_num)
      _ = 6.8 := by norm_num
      _ < 6.81 := by norm_num
  have hθs : 20 < elevAngleDeg (Xs 0) (Y 0 0) := by
    have hz : (Xs 0) 2 ≠ 0 := by norm_num [Xs]
    have hr : horizDist (Xs 0) (Y 0 0) = 450 := by
      have hsq : horizDist (Xs 0) (Y 0 0) ^ 2 = 450 ^ 2 := by
        rw [horizDist_sq]; norm_num [Xs, Y]
      nlinarith [horizDist_nonneg (Xs 0) (Y 0 0)]
    have hH : vertDist (Xs 0) = 187 := by norm_num [vertDist_def, Xs]
    rw [elevAngleDeg_eq_arctan_div hz (by rw [hr]; norm_num), hH, hr]
    have hpi8 : Real.tan (Real.pi / 8) < (187 : ℝ) / 450 := by
      have hhalf : 2 * Real.tan (Real.pi / 8) / (1 - Real.tan (Real.pi / 8) ^ 2) = 1 := by
        have h2 : (2 : ℝ) * (Real.pi / 8) = Real.pi / 4 := by ring
        rw [← Real.tan_two_mul, h2, Real.tan_pi_div_four]
      have hpos : 0 < Real.tan (Real.pi / 8) :=
        Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
      have hlt_pi4 : Real.tan (Real.pi / 8) < 1 := by
        rw [← Real.tan_pi_div_four]
        exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by positivity)
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hdenom : 0 < 1 - Real.tan (Real.pi / 8) ^ 2 := by nlinarith
      have hquad : Real.tan (Real.pi / 8) ^ 2 + 2 * Real.tan (Real.pi / 8) - 1 = 0 := by
        have := (div_eq_iff hdenom.ne').mp hhalf
        linarith
      nlinarith
    have harc : Real.pi / 8 < Real.arctan ((187 : ℝ) / 450) := by
      have hlt : Real.arctan (Real.tan (Real.pi / 8)) < Real.arctan ((187 : ℝ) / 450) :=
        Real.arctan_lt_arctan_iff.mpr hpi8
      rwa [Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hlt
    calc
      (20 : ℝ) < 22.5 := by norm_num
      _ = (180 / Real.pi) * (Real.pi / 8) := by field_simp [Real.pi_pos.ne']; norm_num
      _ < (180 / Real.pi) * Real.arctan ((187 : ℝ) / 450) :=
        mul_lt_mul_of_pos_left harc (by positivity)
  have hlog_ks : 10 * suburbanChannel.eta *
      (Real.logb 10 ‖Xs 0 - groundLift (Y 0 0)‖ - Real.logb 10 ‖Xk 0 - groundLift (Y 0 0)‖) <
      2 := by
    rw [hn_k, hn_s, suburbanChannel_eta]
    have hdiv : Real.logb 10 (Real.sqrt 237469) - Real.logb 10 (Real.sqrt 205101) =
        Real.logb 10 (Real.sqrt 237469 / Real.sqrt 205101) := by
      rw [← Real.logb_div (Real.sqrt_pos.mpr (by norm_num)).ne'
        (Real.sqrt_pos.mpr (by norm_num)).ne']
    have hpow10 : (Real.sqrt 237469 / Real.sqrt 205101) ^ 10 < (10 : ℝ) := by
      have hsq : (Real.sqrt 237469 / Real.sqrt 205101) ^ 2 = 237469 / 205101 := by
        rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, hsq]; norm_num
    have hlog_lt : Real.logb 10 (Real.sqrt 237469 / Real.sqrt 205101) < 1 / 10 := by
      have hp : Real.logb 10 ((Real.sqrt 237469 / Real.sqrt 205101) ^ 10) < Real.logb 10 (10 : ℝ) :=
        Real.logb_lt_logb (by norm_num) (pow_pos (div_pos (Real.sqrt_pos.mpr (by norm_num))
          (Real.sqrt_pos.mpr (by norm_num))) 10) hpow10
      rw [Real.logb_self_eq_one (by norm_num), Real.logb_pow] at hp
      norm_num at hp; linarith
    rw [hdiv]; linarith
  have hlos_k : -8.5 < suburbanChannel.losDiff /
      (1 + suburbanChannel.alpha *
        Real.exp (-suburbanChannel.beta *
          (elevAngleDeg (Xk 0) (Y 0 0) - suburbanChannel.alpha))) := by
    simp only [suburbanChannel_alpha, suburbanChannel_beta, suburbanChannel_losDiff]
    have hexp_arg : (-1 : ℝ) < -0.43 * (elevAngleDeg (Xk 0) (Y 0 0) - 4.88) := by linarith
    have hexp : (3 : ℝ)⁻¹ < Real.exp (-0.43 * (elevAngleDeg (Xk 0) (Y 0 0) - 4.88)) := by
      have h1 : (3 : ℝ)⁻¹ < Real.exp (-1 : ℝ) := by
        rw [Real.exp_neg]; exact inv_strictAnti₀ (Real.exp_pos 1) Real.exp_one_lt_three
      exact h1.trans (Real.exp_strictMono hexp_arg)
    have hden_gt : 2.6 <
        1 + 4.88 * Real.exp (-0.43 * (elevAngleDeg (Xk 0) (Y 0 0) - 4.88)) := by
      linarith [mul_lt_mul_of_pos_left hexp (by norm_num : (0 : ℝ) < 4.88)]
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hlos_s : suburbanChannel.losDiff /
      (1 + suburbanChannel.alpha *
        Real.exp (-suburbanChannel.beta * (elevAngleDeg (Xs 0) (Y 0 0) - suburbanChannel.alpha))) <
      -19.4 := by
    simp only [suburbanChannel_alpha, suburbanChannel_beta, suburbanChannel_losDiff]
    have hexp_lt : Real.exp (-0.43 * (elevAngleDeg (Xs 0) (Y 0 0) - 4.88)) < (64 : ℝ)⁻¹ := by
      have harg : -0.43 * (elevAngleDeg (Xs 0) (Y 0 0) - 4.88) < -6 := by linarith
      have hexp6 : Real.exp (-6 : ℝ) < (64 : ℝ)⁻¹ := by
        have h26 : (64 : ℝ) < Real.exp 6 := by
          have he6 : Real.exp (6 : ℝ) = (Real.exp 1) ^ 6 := by
            rw [← Real.exp_nat_mul]; norm_num
          have hpow : (2 : ℝ) ^ 6 < (Real.exp 1) ^ 6 :=
            pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
          norm_num at hpow; linarith
        rw [Real.exp_neg]; exact inv_strictAnti₀ (by norm_num) h26
      exact (Real.exp_strictMono harg).trans hexp6
    have hden_pos :
        0 < 1 + 4.88 * Real.exp (-0.43 * (elevAngleDeg (Xs 0) (Y 0 0) - 4.88)) := by positivity
    have hden_lt :
        1 + 4.88 * Real.exp (-0.43 * (elevAngleDeg (Xs 0) (Y 0 0) - 4.88)) < 1.077 := by
      linarith [mul_lt_mul_of_pos_left hexp_lt (by norm_num : (0 : ℝ) < 4.88)]
    rw [div_lt_iff₀ hden_pos]; linarith
  have hL_diff : 8.9 < pathLoss suburbanChannel (Xk 0) (Y 0 0) -
      pathLoss suburbanChannel (Xs 0) (Y 0 0) := by
    rw [pathLoss_def, pathLoss_def]; linarith
  have hLs_le : pathLoss suburbanChannel (Xs 0) (Y 0 0) ≤ 140 := by
    have h131 := (suburban_pathLoss_bounds (hXsQ 0) (hYS 0 0)).2; linarith
  have hLk_le : pathLoss suburbanChannel (Xk 0) (Y 0 0) ≤ 140 := by
    have h131 := (suburban_pathLoss_bounds (hXkQ 0) (hYS 0 0)).2; linarith
  have hobj_lt : discreteObj (pathLoss suburbanChannel) 70 p (relocDist x0 x0) w Y D Xk <
      discreteObj (pathLoss suburbanChannel) 70 p (relocDist x0 x0) w Y D Xs := by
    rw [discreteObj_eq_sum_coverageLevel (pathLoss suburbanChannel) p (relocDist x0 x0) w Y hD Xk,
      discreteObj_eq_sum_coverageLevel (pathLoss suburbanChannel) p (relocDist x0 x0) w Y hD Xs]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [hreloc_k, hreloc_s,
      coverageLevel_eq_div_of_le (pathLoss suburbanChannel) (Xk 0) (Y 0 0)
        (by norm_num [D] : (70 : ℝ) < D 0 0) hLk_le,
      coverageLevel_eq_div_of_le (pathLoss suburbanChannel) (Xs 0) (Y 0 0)
        (by norm_num [D] : (70 : ℝ) < D 0 0) hLs_le]
    dsimp only [w, D, p]; linarith
  exact ⟨hXkQ, hXsQ, hYS, hw, hD, hdual, hw3_neg, hp2Prime_opt, hst₁, hobj_lt⟩

/-- Non-degenerate 2-user, 2-interval physical suburban witness inside `paperRegionQ × paperRegionS`
showing joint satisfiability of the discrete, binary, linearized, Lagrangian, and `LDAIterate`
bound-tracking models on `pathLoss suburbanChannel` and `relocDist`. -/
theorem suburban_joint_inhabited :
    let x0 : EuclideanSpace ℝ (Fin 3) := !₂[400, 400, 100]
    let xEnd : EuclideanSpace ℝ (Fin 3) := !₂[900, 900, 120]
    let X : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![!₂[500, 500, 100], !₂[800, 800, 100]]
    let Y : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![![!₂[500, 500], !₂[1200, 1200]], ![!₂[1200, 1200], !₂[800, 800]]]
    let D : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 105
    let w : Fin 2 → ℝ := ![0.4, 0.6]
    let Z := canonicalCoverZ (pathLoss suburbanChannel) Y D X
    let S := canonicalCoverS (pathLoss suburbanChannel) Y D X
    let lam : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0.1
    let theta : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0.2
    let delta : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0.1
    let pVal := discreteObj (pathLoss suburbanChannel) 70 0.5 (relocDist x0 xEnd) w Y D X
    let lrVal := lagrangianObj (pathLoss suburbanChannel) 70 131 0.5 (relocDist x0 xEnd)
      w Y D X Z S lam theta delta
    let st₁ := ldaStep ldaInit lrVal pVal
    (∀ t, X t ∈ paperRegionQ) ∧ (∀ i t, Y i t ∈ paperRegionS) ∧
      (∀ i, w i ∈ Set.Icc 0 1) ∧ (∀ i t, 70 < D i t) ∧
      IsLinearizedFeasible (pathLoss suburbanChannel) 131 Y D X Z S ∧
      IsDualNonneg lam theta delta ∧
      linearizedObj 70 0.5 (relocDist x0 xEnd) w D X Z S = pVal ∧
      pVal ≤ lrVal ∧
      st₁.iter = 1 ∧ st₁.ub = (lrVal : WithTop ℝ) ∧ st₁.lb = (pVal : WithBot ℝ) := by
  intro x0 xEnd X Y D w Z S lam theta delta pVal lrVal st₁
  have hXQ : ∀ t, X t ∈ paperRegionQ := fun t ↦ by
    fin_cases t <;> simp [mem_paperRegionQ_iff, X] <;> norm_num
  have hYS : ∀ i t, Y i t ∈ paperRegionS := fun i t ↦ by
    fin_cases i <;> fin_cases t <;> simp [mem_paperRegionS_iff, Y] <;> norm_num
  have hw : ∀ i, w i ∈ Set.Icc 0 1 := fun i ↦ by fin_cases i <;> simp [w] <;> norm_num
  have hD : ∀ i t, (70 : ℝ) < D i t := fun _ _ ↦ by norm_num [D]
  have hlin := suburban_canonical_linearized_feasible hYS hD hXQ
  have hdual : IsDualNonneg lam theta delta := by
    rw [isDualNonneg_iff]; intro i t; norm_num [lam, theta, delta]
  have heq : linearizedObj 70 0.5 (relocDist x0 xEnd) w D X Z S = pVal := by
    dsimp only [pVal]
    rw [linearizedObj_eq_binaryObj 0.5 (relocDist x0 xEnd) w (fun i t ↦ (hD i t).ne') hlin,
      binaryObj_canonicalCoverZ_eq_discreteObj (pathLoss suburbanChannel) 0.5
        (relocDist x0 xEnd) w Y hD X]
  have hle : pVal ≤ lrVal := by
    rw [← heq]
    exact linearizedObj_le_lagrangianObj 0.5 (relocDist x0 xEnd) w hlin hdual
  refine ⟨hXQ, hYS, hw, hD, hlin, hdual, heq, hle, ?_, ?_, ?_⟩
  · simp [st₁, ldaInit_def]
  · simp [st₁, ldaInit_def]
  · simp [st₁, ldaInit_def]

end SuburbanLagrangianInstantiation

end Papers.arxiv_2012_04909
