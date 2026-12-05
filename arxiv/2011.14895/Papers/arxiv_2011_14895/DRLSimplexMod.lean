module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Hinz, Sara van de Geer, "Deep ReLU
   Programming", arXiv:2011.14895, https://arxiv.org/abs/2011.14895. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2011_14895.Applications
public import Papers.arxiv_2011_14895.DRLSimplex

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DRLSimplex Modifications, Witness Runs, and Source Discrepancy Counterexamples

This module formalizes the remaining §4.1.4 errata counterexamples, §4.1.5 algorithmic
modifications, end-to-end solver witnesses, and §4.3.5 LASSO exponent counterexample from Peter
Hinz and Sara van de Geer, *Deep ReLU Programming* (`arXiv:2011.14895`), proved under standard
Lean axioms.

## Main declarations

- `drlMain_sign_counterexample`, `drlMain_updateIndex_counterexample`: concrete counterexamples
  showing that the raw pseudocode of Algorithm 5 (`alg:main`) fails both in its `+∇_s` / `α < 0`
  descent sign convention (line 825–826) and in passing the deleted index `i` to
  `UpdateAxisNewRegion` (line 834).
- `correctPosition`, `correctPosition_subjReluArgs_eq_zero`, `correctAxes`,
  `correctAxes_isFullRankLeftPinv`, `exists_feasibleDirection_descent_of_isRegularPoint`:
  §4.1.5 position correction, full pseudoinverse axis correction, and regular-point non-vertex
  descent direction existence.
- `localMinWitnessNet_solveDRLSimplex`, `nonLocalMinWitnessNet_runDRLSimplex`: end-to-end
  verification of `solveDRLSimplex` and `runDRLSimplex` on genuine two-dimensional regular ReLU
  networks (terminating at the local minimum `(0, 0)` on `localMinWitnessNet` and certifying
  unboundedness on `nonLocalMinWitnessNet`).
- `lasso_unsquared_not_generalQuadDRPObj`: proof that the literal unsquared displayed formula
  `θ ↦ ‖Y - X θ‖₂ + λ ∑ i, |θ_i|` of §4.3.5 line 1229 cannot be represented as `q(θ, f(θ))` for
  any ReLU network `f` and any `2 × 2` matrix `A`.

## Source correspondence

Formalizes `DRLProgramming.tex`:
- §4.1.4 (`alg:main`, lines 825–843): `drlMain_sign_counterexample`,
  `drlMain_updateIndex_counterexample`, `localMinWitnessNet_solveDRLSimplex`,
  `nonLocalMinWitnessNet_runDRLSimplex`.
- §4.1.5 (lines 885–911): `correctPosition`, `correctPosition_subjReluArgs_eq_zero`,
  `correctAxes`, `correctAxes_isFullRankLeftPinv`,
  `exists_feasibleDirection_descent_of_isRegularPoint`.
- §4.3.5 (line 1229): `lasso_unsquared_not_generalQuadDRPObj`.

## Formalization Notes

- Algorithm 5 (`alg:main`, lines 825–826) uses `+∇_s` in `ChooseAxis` and tests `α < 0`, which
  fails to detect descent directions at saddle vertices (`drlMain_sign_counterexample`); line 834
  passes the removed row index `i` to `UpdateAxisNewRegion` rather than the newly appended
  column index (`drlMain_updateIndex_counterexample`).
- Section 4.3.5 line 1229 writes `‖Y - X θ‖₂ + λ ∑ |θ_i|` without the square exponent on
  `‖Y - X θ‖₂`; `lasso_unsquared_not_generalQuadDRPObj` proves that this literal unsquared loss
  cannot be written in the Quadratic Deep ReLU form `q(θ, f(θ))` even in dimension `p = 1`.
-/

public section

open Matrix

namespace Papers.arxiv_2011_14895

/-! ### Private Helpers -/

section Helpers

/-- Width tuple `(2, 2)` matching `localMinWitnessNet` / `nonLocalMinWitnessNet`. -/
private abbrev dsmWidths : Fin 2 → ℕ := ![2, 2]

/-- Standard 2D vector constructor typed at `Fin (dsmWidths 0)`. -/
private def dsmVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin (dsmWidths 0)) :=
  WithLp.toLp 2 (![a, b] : Fin 2 → ℝ)

/-- Inner product of two `dsmVec2` vectors. -/
private theorem inner_dsmVec2 (a₁ b₁ a₂ b₂ : ℝ) :
    inner ℝ (dsmVec2 a₁ b₁) (dsmVec2 a₂ b₂) = a₁ * a₂ + b₁ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change dotProduct (![a₂, b₂] : Fin 2 → ℝ) (![a₁, b₁] : Fin 2 → ℝ) = a₁ * a₂ + b₁ * b₂
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

/-- Nonlocal witness network normal vectors equal standard basis vectors for every `s`. -/
private theorem nonLocalMinWitnessNet_normalVec (s : ActivationPattern ![2, 2]) :
    nonLocalMinWitnessNet.normalVec s (0 : Fin 1) (0 : Fin 2) = dsmVec2 1 0 ∧
      nonLocalMinWitnessNet.normalVec s (0 : Fin 1) (1 : Fin 2) = dsmVec2 0 1 := by
  have hM : nonLocalMinWitnessNet.subjLayerMatrix s (0 : Fin 1).castSucc =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := nonLocalMinWitnessNet.subjLayerMatrix_zero s
  constructor <;> ext r
  · rw [nonLocalMinWitnessNet.normalVec_apply s (0 : Fin 1) (0 : Fin 2) r, hM,
      nonLocalMinWitnessNet_params.1]
    change (!![(1 : ℝ), 0; 0, 1] * (1 : Matrix (Fin 2) (Fin 2) ℝ)) (0 : Fin 2) r =
      (![(1 : ℝ), 0] : Fin 2 → ℝ) r
    rw [Matrix.mul_one]; fin_cases r <;> rfl
  · rw [nonLocalMinWitnessNet.normalVec_apply s (0 : Fin 1) (1 : Fin 2) r, hM,
      nonLocalMinWitnessNet_params.1]
    change (!![(1 : ℝ), 0; 0, 1] * (1 : Matrix (Fin 2) (Fin 2) ℝ)) (1 : Fin 2) r =
      (![(0 : ℝ), 1] : Fin 2 → ℝ) r
    rw [Matrix.mul_one]; fin_cases r <;> rfl

/-- Every activation pattern `s` on `![2, 2]` is compatible with `((±1), (±1))` and small
perturbations of size `≤ 1 / 2`. -/
private theorem nonLocalMin_compat_unit (s : ActivationPattern ![2, 2]) (a b : ℝ)
    (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
    let x := dsmVec2 (if s (0 : Fin 1) (0 : Fin 2) then 1 else -1)
      (if s (0 : Fin 1) (1 : Fin 2) then 1 else -1)
    s ∈ nonLocalMinWitnessNet.compatiblePatterns (x + dsmVec2 a b) := by
  intro x
  rw [ReLUNetwork.mem_compatiblePatterns_iff, isCompatible_iff]
  intro l j
  have hl : l = 0 := Subsingleton.elim l 0
  subst hl
  rw [nonLocalMinWitnessNet.hyperplanePattern_apply]
  have hArgs := nonLocalMinWitnessNet_reluArgs (x + dsmVec2 a b)
  fin_cases j
  · change 0 ≤ ((SignType.sign (nonLocalMinWitnessNet.reluArgs (x + dsmVec2 a b)
        (0 : Fin 1) (0 : Fin 2)) : ℤ) : ℝ) * (actVal (s (0 : Fin 1) (0 : Fin 2)) - 1 / 2)
    rw [hArgs.1]
    have hx0 : (x + dsmVec2 a b).ofLp (0 : Fin 2) =
        (if s (0 : Fin 1) (0 : Fin 2) then 1 else -1) + a := rfl
    rw [hx0]
    cases s (0 : Fin 1) (0 : Fin 2)
    · have hlt : (-1 : ℝ) + a < 0 := by linarith [(abs_le.mp ha).2]
      simp only [Bool.false_eq_true, ite_false, sign_neg hlt, actVal_false]; norm_num
    · have hgt : (0 : ℝ) < 1 + a := by linarith [(abs_le.mp ha).1]
      simp only [ite_true, sign_pos hgt, actVal_true]; norm_num
  · change 0 ≤ ((SignType.sign (nonLocalMinWitnessNet.reluArgs (x + dsmVec2 a b)
        (0 : Fin 1) (1 : Fin 2)) : ℤ) : ℝ) * (actVal (s (0 : Fin 1) (1 : Fin 2)) - 1 / 2)
    rw [hArgs.2]
    have hx1 : (x + dsmVec2 a b).ofLp (1 : Fin 2) =
        (if s (0 : Fin 1) (1 : Fin 2) then 1 else -1) + b := rfl
    rw [hx1]
    cases s (0 : Fin 1) (1 : Fin 2)
    · have hlt : (-1 : ℝ) + b < 0 := by linarith [(abs_le.mp hb).2]
      simp only [Bool.false_eq_true, ite_false, sign_neg hlt, actVal_false]; norm_num
    · have hgt : (0 : ℝ) < 1 + b := by linarith [(abs_le.mp hb).1]
      simp only [ite_true, sign_pos hgt, actVal_true]; norm_num

/-- Exact gradient of `nonLocalMinWitnessNet` under pattern `s`. -/
private theorem nonLocalMinWitnessNet_gradient (s : ActivationPattern ![2, 2]) :
    nonLocalMinWitnessNet.gradient s =
      dsmVec2 (actVal (s (0 : Fin 1) (0 : Fin 2))) (-actVal (s (0 : Fin 1) (1 : Fin 2))) := by
  let x := dsmVec2 (if s (0 : Fin 1) (0 : Fin 2) then 1 else -1)
    (if s (0 : Fin 1) (1 : Fin 2) then 1 else -1)
  have hx0_eq : x + dsmVec2 0 0 = x := by
    have h0 : dsmVec2 0 0 = 0 := by ext r; fin_cases r <;> rfl
    rw [h0, add_zero]
  have hx0 : s ∈ nonLocalMinWitnessNet.compatiblePatterns x := by
    rw [← hx0_eq]
    exact nonLocalMin_compat_unit s 0 0 (by norm_num) (by norm_num)
  have hx1 : s ∈ nonLocalMinWitnessNet.compatiblePatterns (x + dsmVec2 (1 / 2) 0) :=
    nonLocalMin_compat_unit s (1 / 2) 0 (by norm_num) (by norm_num)
  have hx2 : s ∈ nonLocalMinWitnessNet.compatiblePatterns (x + dsmVec2 0 (1 / 2)) :=
    nonLocalMin_compat_unit s 0 (1 / 2) (by norm_num) (by norm_num)
  have hd1 : inner ℝ (dsmVec2 (1 / 2) 0) (nonLocalMinWitnessNet.gradient s) =
      (1 / 2) * actVal (s (0 : Fin 1) (0 : Fin 2)) := by
    have h := nonLocalMinWitnessNet.subjEval_eq_eval_of_mem hx1
    rw [nonLocalMinWitnessNet.subjEval_add, nonLocalMinWitnessNet.subjEval_eq_eval_of_mem hx0,
      nonLocalMinWitnessNet_eval, nonLocalMinWitnessNet_eval] at h
    have hx00 : x.ofLp (0 : Fin 2) = if s (0 : Fin 1) (0 : Fin 2) then 1 else -1 := rfl
    have hx01 : x.ofLp (1 : Fin 2) = if s (0 : Fin 1) (1 : Fin 2) then 1 else -1 := rfl
    have h10 : (x + dsmVec2 (1 / 2) 0).ofLp (0 : Fin 2) = x.ofLp (0 : Fin 2) + 1 / 2 := rfl
    have h11 : (x + dsmVec2 (1 / 2) 0).ofLp (1 : Fin 2) = x.ofLp (1 : Fin 2) + 0 := rfl
    rw [h10, h11, hx00, hx01] at h
    cases hs0 : s (0 : Fin 1) (0 : Fin 2)
    · simp only [hs0, Bool.false_eq_true, ite_false, actVal_false, mul_zero, add_zero] at h ⊢
      rw [max_eq_right (by norm_num : (-1 : ℝ) + 1 / 2 ≤ 0),
        max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)] at h
      linarith
    · simp only [hs0, ite_true, actVal_true, mul_one, add_zero] at h ⊢
      rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2),
        max_eq_left (by norm_num : (0 : ℝ) ≤ 1)] at h
      linarith
  have hd2 : inner ℝ (dsmVec2 0 (1 / 2)) (nonLocalMinWitnessNet.gradient s) =
      -(1 / 2) * actVal (s (0 : Fin 1) (1 : Fin 2)) := by
    have h := nonLocalMinWitnessNet.subjEval_eq_eval_of_mem hx2
    rw [nonLocalMinWitnessNet.subjEval_add, nonLocalMinWitnessNet.subjEval_eq_eval_of_mem hx0,
      nonLocalMinWitnessNet_eval, nonLocalMinWitnessNet_eval] at h
    have hx00 : x.ofLp (0 : Fin 2) = if s (0 : Fin 1) (0 : Fin 2) then 1 else -1 := rfl
    have hx01 : x.ofLp (1 : Fin 2) = if s (0 : Fin 1) (1 : Fin 2) then 1 else -1 := rfl
    have h20 : (x + dsmVec2 0 (1 / 2)).ofLp (0 : Fin 2) = x.ofLp (0 : Fin 2) + 0 := rfl
    have h21 : (x + dsmVec2 0 (1 / 2)).ofLp (1 : Fin 2) = x.ofLp (1 : Fin 2) + 1 / 2 := rfl
    rw [h20, h21, hx00, hx01] at h
    cases hs1 : s (0 : Fin 1) (1 : Fin 2)
    · simp only [hs1, Bool.false_eq_true, ite_false, actVal_false, mul_zero, add_zero] at h ⊢
      rw [max_eq_right (by norm_num : (-1 : ℝ) + 1 / 2 ≤ 0),
        max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)] at h
      linarith
    · simp only [hs1, ite_true, actVal_true, mul_one, add_zero] at h ⊢
      rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2),
        max_eq_left (by norm_num : (0 : ℝ) ≤ 1)] at h
      linarith
  have hg_eq : nonLocalMinWitnessNet.gradient s =
      dsmVec2 ((nonLocalMinWitnessNet.gradient s).ofLp (0 : Fin 2))
        ((nonLocalMinWitnessNet.gradient s).ofLp (1 : Fin 2)) := by
    ext r; fin_cases r <;> rfl
  rw [hg_eq, inner_dsmVec2] at hd1 hd2
  ext r; fin_cases r
  · change (nonLocalMinWitnessNet.gradient s).ofLp (0 : Fin 2) = actVal (s (0 : Fin 1) (0 : Fin 2))
    linarith
  · change (nonLocalMinWitnessNet.gradient s).ofLp (1 : Fin 2) =
      -actVal (s (0 : Fin 1) (1 : Fin 2))
    linarith

/-- Every activation pattern `s` on `![2, 2]` is compatible with `(0, 0)` for
`nonLocalMinWitnessNet`. -/
private theorem origin_mem_compatiblePatterns_nonLocalMin (s : ActivationPattern ![2, 2]) :
    s ∈ nonLocalMinWitnessNet.compatiblePatterns localMinWitnessPoint := by
  rw [ReLUNetwork.mem_compatiblePatterns_iff_cases]
  intro l j
  have hl : l = 0 := Subsingleton.elim l 0
  subst hl
  have hl0 : nonLocalMinWitnessNet.subjLayerOut s localMinWitnessPoint (0 : Fin 1).castSucc =
      (0 : Fin 2 → ℝ) := by
    have hz : nonLocalMinWitnessNet.subjLayerOut s localMinWitnessPoint 0 =
        localMinWitnessPoint.ofLp := nonLocalMinWitnessNet.subjLayerOut_zero s localMinWitnessPoint
    have hpt : localMinWitnessPoint.ofLp = (0 : Fin 2 → ℝ) := by
      ext r; fin_cases r
      · exact localMinWitnessPoint_coord0
      · exact localMinWitnessPoint_coord1
    exact hz.trans hpt
  have hr0 : nonLocalMinWitnessNet.subjReluArgs s localMinWitnessPoint (0 : Fin 1) =
      !![(1 : ℝ), 0; 0, 1] *ᵥ (0 : Fin 2 → ℝ) + ![(0 : ℝ), 0] := by
    rw [nonLocalMinWitnessNet.subjReluArgs_def s localMinWitnessPoint (0 : Fin 1),
      nonLocalMinWitnessNet_params.1, nonLocalMinWitnessNet_params.2.1, hl0]
    rfl
  have hs0 : nonLocalMinWitnessNet.subjReluArgs s localMinWitnessPoint (0 : Fin 1) (0 : Fin 2) =
      0 := (congrFun hr0 (0 : Fin 2)).trans (by simp)
  have hs1 : nonLocalMinWitnessNet.subjReluArgs s localMinWitnessPoint (0 : Fin 1) (1 : Fin 2) =
      0 := (congrFun hr0 (1 : Fin 2)).trans (by simp)
  fin_cases j
  · change (s 0 (0 : Fin 2) = true →
        0 ≤ nonLocalMinWitnessNet.subjReluArgs s localMinWitnessPoint (0 : Fin 1) (0 : Fin 2)) ∧
      (s 0 (0 : Fin 2) = false →
        nonLocalMinWitnessNet.subjReluArgs s localMinWitnessPoint (0 : Fin 1) (0 : Fin 2) ≤ 0)
    rw [hs0]; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  · change (s 0 (1 : Fin 2) = true →
        0 ≤ nonLocalMinWitnessNet.subjReluArgs s localMinWitnessPoint (0 : Fin 1) (1 : Fin 2)) ∧
      (s 0 (1 : Fin 2) = false →
        nonLocalMinWitnessNet.subjReluArgs s localMinWitnessPoint (0 : Fin 1) (1 : Fin 2) ≤ 0)
    rw [hs1]; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

end Helpers

/-! ### §4.1.4 Pseudocode Errata Counterexamples (`alg:main`) -/

/-- Counterexample showing the `+∇_s` / `α < 0` discrepancy in Algorithm 5 (`alg:main`, lines
825–826): for `nonLocalMinWitnessNet` at regular saddle vertex `(0, 0)` with all-true pattern
`sₜ`, the feasible axes are `(1, 0)` and `(0, 1)`, so calling `chooseAxis` with `+∇_{sₜ} = (1, -1)`
returns `α = 1 > 0` (`¬ α < 0`) and never detects the descent direction `(0, 1)` even after
flipping neuron `(0, 0)`, whereas `-∇_{sₜ}` correctly detects `0 < α`. -/
theorem drlMain_sign_counterexample :
    nonLocalMinWitnessNet.IsRegularVertex localMinWitnessPoint ∧
      ¬ IsLocalMin nonLocalMinWitnessNet.eval localMinWitnessPoint ∧
      (let sT : ActivationPattern ![2, 2] := fun _ _ ↦ true
       let C : Fin (![2, 2] 0) → NeuronIdx ![2, 2] :=
         ![⟨(0 : Fin 1), (0 : Fin 2)⟩, ⟨(0 : Fin 1), (1 : Fin 2)⟩]
       let P : Matrix (Fin (![2, 2] 0)) (Fin (![2, 2] 0)) ℝ := 1
       IsFullRankLeftPinv (nonLocalMinWitnessNet.orientedNormalMatrix sT C) P ∧
         0 < (chooseAxis (by decide : 0 < (![2, 2] 0)) P
           (nonLocalMinWitnessNet.gradient sT)).2.1 ∧
         ¬ (chooseAxis (by decide : 0 < (![2, 2] 0)) P
           (nonLocalMinWitnessNet.gradient sT)).2.1 < 0 ∧
         0 < (chooseAxis (by decide : 0 < (![2, 2] 0)) P
           (-nonLocalMinWitnessNet.gradient sT)).2.1) := by
  refine ⟨nonLocalMinWitnessNet_not_isLocalMin.1, nonLocalMinWitnessNet_not_isLocalMin.2, ?_⟩
  let sT : ActivationPattern ![2, 2] := fun _ _ ↦ true
  let C : Fin (![2, 2] 0) → NeuronIdx ![2, 2] :=
    ![⟨(0 : Fin 1), (0 : Fin 2)⟩, ⟨(0 : Fin 1), (1 : Fin 2)⟩]
  let P : Matrix (Fin (![2, 2] 0)) (Fin (![2, 2] 0)) ℝ := 1
  have hnorm := nonLocalMinWitnessNet_normalVec sT
  have hmat : nonLocalMinWitnessNet.orientedNormalMatrix sT C =
      (1 : Matrix (Fin (![2, 2] 0)) (Fin (![2, 2] 0)) ℝ) := by
    ext r j
    rw [ReLUNetwork.orientedNormalMatrix_apply]
    fin_cases j
    · have ht0 : sT (0 : Fin 1) (0 : Fin 2) = true := rfl
      have ho0 : nonLocalMinWitnessNet.orientedNormalVec sT (0 : Fin 1) (0 : Fin 2) =
          dsmVec2 1 0 :=
        (nonLocalMinWitnessNet.orientedNormalVec_of_true ht0).trans hnorm.1
      change (nonLocalMinWitnessNet.orientedNormalVec sT (0 : Fin 1) (0 : Fin 2)).ofLp r =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) r (0 : Fin 2)
      rw [ho0]; fin_cases r <;> rfl
    · have ht1 : sT (0 : Fin 1) (1 : Fin 2) = true := rfl
      have ho1 : nonLocalMinWitnessNet.orientedNormalVec sT (0 : Fin 1) (1 : Fin 2) =
          dsmVec2 0 1 :=
        (nonLocalMinWitnessNet.orientedNormalVec_of_true ht1).trans hnorm.2
      change (nonLocalMinWitnessNet.orientedNormalVec sT (0 : Fin 1) (1 : Fin 2)).ofLp r =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) r (1 : Fin 2)
      rw [ho1]; fin_cases r <;> rfl
  have hP : IsFullRankLeftPinv (nonLocalMinWitnessNet.orientedNormalMatrix sT C) P := by
    rw [hmat, isFullRankLeftPinv_iff]
    refine ⟨Matrix.one_mul 1, fun i ↦ ?_⟩
    rw [Matrix.mem_colSubspace_iff]
    exact ⟨P i, (congrArg (WithLp.toLp 2) (Matrix.one_mulVec (P i))).symm⟩
  have hgrad : nonLocalMinWitnessNet.gradient sT = dsmVec2 1 (-1) := by
    rw [nonLocalMinWitnessNet_gradient]
    change dsmVec2 (actVal true) (-actVal true) = dsmVec2 1 (-1)
    rw [actVal_true]
  have hnz : ∀ i : Fin (![2, 2] 0), WithLp.toLp 2 (P i) ≠ 0 := fun i h ↦ by
    have hii := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) h
    fin_cases i <;> change (1 : ℝ) = 0 at hii <;> norm_num at hii
  have hpos_spec := chooseAxis_spec (by decide : 0 < (![2, 2] 0)) P
    (nonLocalMinWitnessNet.gradient sT)
  have hpos_val : 0 < (chooseAxis (by decide : 0 < (![2, 2] 0)) P
      (nonLocalMinWitnessNet.gradient sT)).2.1 := by
    rw [hpos_spec.2.2.2 hnz]
    refine ⟨(0 : Fin 2), ?_⟩
    rw [hgrad]
    change 0 < inner ℝ (dsmVec2 1 (-1)) (WithLp.toLp 2 (P (0 : Fin 2)))
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change 0 < dotProduct ((1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Fin 2)) (![1, -1] : Fin 2 → ℝ)
    simp [dotProduct]
  have hneg_spec := chooseAxis_spec (by decide : 0 < (![2, 2] 0)) P
    (-nonLocalMinWitnessNet.gradient sT)
  have hneg_val : 0 < (chooseAxis (by decide : 0 < (![2, 2] 0)) P
      (-nonLocalMinWitnessNet.gradient sT)).2.1 := by
    rw [hneg_spec.2.2.2 hnz]
    refine ⟨(1 : Fin 2), ?_⟩
    rw [hgrad]
    change 0 < inner ℝ (-(dsmVec2 1 (-1))) (WithLp.toLp 2 (P (1 : Fin 2)))
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change 0 < dotProduct ((1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Fin 2)) (-(![1, -1] : Fin 2 → ℝ))
    simp [dotProduct]
  exact ⟨hP, hpos_val, not_lt_of_gt hpos_val, hneg_val⟩

/-- Counterexample showing the `UpdateAxisNewRegion` column-index bug in Algorithm 5 (`alg:main`,
line 834): when row `i = 0` is removed, `c*` is appended at the end of `C' = ![cOld1, cNew]`
(index `Fin.last 1 = 1`), so calling `updateAxisNewRegion PPlus 0 C' s' cNew` violates
`P_bad * A(s', C') = 1`, whereas passing index `1` recovers the exact inverse `(A(s', C'))⁻¹`. -/
theorem drlMain_updateIndex_counterexample :
    let c0 : NeuronIdx ![2, 2] := ⟨(0 : Fin 1), (0 : Fin 2)⟩
    let c1 : NeuronIdx ![2, 2] := ⟨(0 : Fin 1), (1 : Fin 2)⟩
    let C' : Fin (![2, 2] 0) → NeuronIdx ![2, 2] := ![c1, c0]
    let s' : ActivationPattern ![2, 2] := flipPattern (fun _ _ ↦ true) c0
    let PPlus : Matrix (Fin (![2, 2] 0)) (Fin (![2, 2] 0)) ℝ := !![0, 1; 1, 0]
    let PBad := localMinWitnessNet.updateAxisNewRegion PPlus (0 : Fin 2) C' s' c0
    let PGood := localMinWitnessNet.updateAxisNewRegion PPlus (1 : Fin 2) C' s' c0
    PBad * localMinWitnessNet.orientedNormalMatrix s' C' ≠ 1 ∧
      IsFullRankLeftPinv (localMinWitnessNet.orientedNormalMatrix s' C') PGood := by
  let c0 : NeuronIdx ![2, 2] := ⟨(0 : Fin 1), (0 : Fin 2)⟩
  let c1 : NeuronIdx ![2, 2] := ⟨(0 : Fin 1), (1 : Fin 2)⟩
  let C' : Fin (![2, 2] 0) → NeuronIdx ![2, 2] := ![c1, c0]
  let s' : ActivationPattern ![2, 2] := flipPattern (fun _ _ ↦ true) c0
  let PPlus : Matrix (Fin (![2, 2] 0)) (Fin (![2, 2] 0)) ℝ := !![0, 1; 1, 0]
  let PBad := localMinWitnessNet.updateAxisNewRegion PPlus (0 : Fin 2) C' s' c0
  let PGood := localMinWitnessNet.updateAxisNewRegion PPlus (1 : Fin 2) C' s' c0
  have hnorm0 : localMinWitnessNet.normalVec s' c0.1 c0.2 = dsmVec2 1 0 := by
    ext r
    have hM : localMinWitnessNet.subjLayerMatrix s' (0 : Fin 1).castSucc =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := localMinWitnessNet.subjLayerMatrix_zero s'
    rw [localMinWitnessNet.normalVec_apply s' c0.1 c0.2 r, hM, localMinWitnessNet_weight_zero]
    change (!![(1 : ℝ), 0; 0, 1] * (1 : Matrix (Fin 2) (Fin 2) ℝ)) (0 : Fin 2) r =
      (![(1 : ℝ), 0] : Fin 2 → ℝ) r
    rw [Matrix.mul_one]; fin_cases r <;> rfl
  have hnorm1 : localMinWitnessNet.normalVec s' c1.1 c1.2 = dsmVec2 0 1 := by
    ext r
    have hM : localMinWitnessNet.subjLayerMatrix s' (0 : Fin 1).castSucc =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := localMinWitnessNet.subjLayerMatrix_zero s'
    rw [localMinWitnessNet.normalVec_apply s' c1.1 c1.2 r, hM, localMinWitnessNet_weight_zero]
    change (!![(1 : ℝ), 0; 0, 1] * (1 : Matrix (Fin 2) (Fin 2) ℝ)) (1 : Fin 2) r =
      (![(0 : ℝ), 1] : Fin 2 → ℝ) r
    rw [Matrix.mul_one]; fin_cases r <;> rfl
  have hu0 : localMinWitnessNet.orientedNormalVec s' c0.1 c0.2 = dsmVec2 (-1) 0 := by
    have hf : s' c0.1 c0.2 = false := flipPattern_self _ _
    rw [localMinWitnessNet.orientedNormalVec_of_false hf, hnorm0]
    ext r; fin_cases r
    · change -(1 : ℝ) = -1; rfl
    · change -(0 : ℝ) = 0; simp
  have hu1 : localMinWitnessNet.orientedNormalVec s' c1.1 c1.2 = dsmVec2 0 1 := by
    have ht : s' c1.1 c1.2 = true := flipPattern_ne _ (by decide)
    rw [localMinWitnessNet.orientedNormalVec_of_true ht, hnorm1]
  have hA : localMinWitnessNet.orientedNormalMatrix s' C' =
      (!![(0 : ℝ), -1; 1, 0] : Matrix (Fin (dsmWidths 0)) (Fin (dsmWidths 0)) ℝ) := by
    ext r j
    rw [ReLUNetwork.orientedNormalMatrix_apply]
    fin_cases j
    · change (localMinWitnessNet.orientedNormalVec s' c1.1 c1.2).ofLp r =
        (!![(0 : ℝ), -1; 1, 0]) r 0
      rw [hu1]; fin_cases r <;> rfl
    · change (localMinWitnessNet.orientedNormalVec s' c0.1 c0.2).ofLp r =
        (!![(0 : ℝ), -1; 1, 0]) r 1
      rw [hu0]; fin_cases r <;> rfl
  have hIndep : IsFullColRank (localMinWitnessNet.orientedNormalMatrix s' C') := by
    have hIndep' : IsFullColRank (!![(0 : ℝ), -1; 1, 0] :
        Matrix (Fin (dsmWidths 0)) (Fin (dsmWidths 0)) ℝ) := by
      rw [isFullColRank_def, Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp (0 : Fin 2)) hg
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp (1 : Fin 2)) hg
      simp only [Fin.sum_univ_two, PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] at h0 h1
      have h0' : g (0 : Fin 2) * 0 + g (1 : Fin 2) * (-1) = 0 := by simpa using h0
      have h1' : g (0 : Fin 2) * 1 + g (1 : Fin 2) * 0 = 0 := by simpa using h1
      have hgi : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by
        rcases i with ⟨val, hval⟩
        cases val with
        | zero => exact Or.inl rfl
        | succ k =>
          have hk : k = 0 := by omega
          subst hk; exact Or.inr rfl
      rcases hgi with rfl | rfl <;> linarith
    exact hA ▸ hIndep'
  have hDual : ∀ k : Fin (![2, 2] 0), k ≠ (1 : Fin 2) → ∀ j : Fin (![2, 2] 0),
      inner ℝ (WithLp.toLp 2 (PPlus k))
        (localMinWitnessNet.orientedNormalVec s' (C' j).1 (C' j).2) =
        if k = j then 1 else 0 := by
    intro k hk j
    have hk0 : k = (0 : Fin 2) := by fin_cases k <;> [rfl; exact absurd rfl hk]
    subst hk0
    have hrow : WithLp.toLp 2 (PPlus (0 : Fin 2)) = dsmVec2 0 1 := by
      ext r; fin_cases r <;> rfl
    fin_cases j
    · change inner ℝ (WithLp.toLp 2 (PPlus (0 : Fin 2)))
        (localMinWitnessNet.orientedNormalVec s' c1.1 c1.2) =
        if (0 : Fin 2) = 0 then 1 else 0
      rw [hrow, hu1, inner_dsmVec2]; norm_num
    · change inner ℝ (WithLp.toLp 2 (PPlus (0 : Fin 2)))
        (localMinWitnessNet.orientedNormalVec s' c0.1 c0.2) =
        if (0 : Fin 2) = 1 then 1 else 0
      rw [hrow, hu0, inner_dsmVec2]; norm_num
  have hGood : IsFullRankLeftPinv (localMinWitnessNet.orientedNormalMatrix s' C') PGood :=
    (localMinWitnessNet.updateAxisNewRegion_isFullRankLeftPinv
      (idx := (1 : Fin 2)) (c := c0) rfl hIndep hDual).1
  refine ⟨?_, hGood⟩
  intro hBad
  have h11 : (PBad * localMinWitnessNet.orientedNormalMatrix s' C') (1 : Fin 2) (1 : Fin 2) =
      (1 : Matrix (Fin (dsmWidths 0)) (Fin (dsmWidths 0)) ℝ) (1 : Fin 2) (1 : Fin 2) :=
    congrFun (congrFun hBad (1 : Fin 2)) (1 : Fin 2)
  have hrow1' : PBad (1 : Fin 2) = PPlus (1 : Fin 2) :=
    localMinWitnessNet.updateAxisNewRegion_row_ne PPlus (by decide : (1 : Fin 2) ≠ 0) C' s' c0
  have hmul11 : (PBad * localMinWitnessNet.orientedNormalMatrix s' C') (1 : Fin 2) (1 : Fin 2) =
      ∑ k : Fin (dsmWidths 0),
        PBad (1 : Fin 2) k * (localMinWitnessNet.orientedNormalMatrix s' C') k (1 : Fin 2) :=
    rfl
  have hrhs : (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Fin 2) (1 : Fin 2) = 1 :=
    Matrix.one_apply_eq (1 : Fin 2)
  change (PBad * localMinWitnessNet.orientedNormalMatrix s' C') (1 : Fin 2) (1 : Fin 2) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Fin 2) (1 : Fin 2) at h11
  rw [hmul11, hA, hrow1', hrhs] at h11
  change ∑ k : Fin 2, PPlus (1 : Fin 2) k *
      (!![(0 : ℝ), -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) k (1 : Fin 2) = 1 at h11
  rw [Fin.sum_univ_two] at h11
  norm_num [PPlus] at h11

/-! ### §4.1.5 Modifications: Position Correction, Axis Correction, Regular-Point Descent -/

/-- Position correction (§4.1.5): given current `(x, s, C, P)`, adjusts `x` along the rows of `Pᵀ`
by subtracting `∑ k, (Ã_s(x)_{C k} * orientSign(s_{C k})) • row k P`, driving the critical
subjective ReLU arguments `Ã_s(x')_{C j}` exactly to `0` when `P * A(s, C) = 1`. -/
noncomputable def correctPosition {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n) {m : ℕ}
    (x : EuclideanSpace ℝ (Fin (n 0))) (s : ActivationPattern n) (C : Fin m → NeuronIdx n)
    (P : Matrix (Fin m) (Fin (n 0)) ℝ) : EuclideanSpace ℝ (Fin (n 0)) :=
  x - ∑ k : Fin m,
    (f.subjReluArgs s x (C k).1 (C k).2 * (2 * (actVal (s (C k).1 (C k).2) - 1 / 2))) •
      WithLp.toLp 2 (P k)

/-- Definitional unfolding lemma for `correctPosition`. -/
theorem correctPosition_def {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n) {m : ℕ}
    (x : EuclideanSpace ℝ (Fin (n 0))) (s : ActivationPattern n) (C : Fin m → NeuronIdx n)
    (P : Matrix (Fin m) (Fin (n 0)) ℝ) :
    correctPosition f x s C P =
      x - ∑ k : Fin m,
        (f.subjReluArgs s x (C k).1 (C k).2 * (2 * (actVal (s (C k).1 (C k).2) - 1 / 2))) •
          WithLp.toLp 2 (P k) := by
  rfl

/-- Exactness of `correctPosition`: if `P * f.orientedNormalMatrix s C = 1`, then the corrected
position `x' = correctPosition f x s C P` satisfies `Ã_s(x')_{C j} = 0` for all `j : Fin m`. -/
theorem correctPosition_subjReluArgs_eq_zero {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n)
    {m : ℕ} (x : EuclideanSpace ℝ (Fin (n 0))) (s : ActivationPattern n)
    (C : Fin m → NeuronIdx n) (P : Matrix (Fin m) (Fin (n 0)) ℝ)
    (hPA : P * f.orientedNormalMatrix s C = 1) (j : Fin m) :
    f.subjReluArgs s (correctPosition f x s C P) (C j).1 (C j).2 = 0 := by
  have hsign_sq : ∀ b : Bool,
      (2 * (actVal b - 1 / 2)) * (2 * (actVal b - 1 / 2)) = 1 := by
    intro b; cases b <;> norm_num
  have hsign_ne : ∀ b : Bool, 2 * (actVal b - 1 / 2) ≠ 0 := by
    intro b; cases b <;> norm_num
  have hinner_Pk : ∀ k : Fin m,
      inner ℝ (WithLp.toLp 2 (P k)) (f.orientedNormalVec s (C j).1 (C j).2) =
        if k = j then 1 else 0 := by
    intro k
    have hmul := congrFun (congrFun hPA k) j
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    convert hmul using 1
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [f.orientedNormalMatrix_apply]
    exact mul_comm _ _
  have hinner_Pk_n : ∀ k : Fin m,
      inner ℝ (WithLp.toLp 2 (P k)) (f.normalVec s (C j).1 (C j).2) =
        if k = j then 2 * (actVal (s (C j).1 (C j).2) - 1 / 2) else 0 := by
    intro k
    have h := hinner_Pk k
    rw [f.inner_orientedNormalVec_eq] at h
    by_cases hkj : k = j
    · subst hkj
      simp only [ite_true] at h ⊢
      have hmul := congrArg (fun t ↦ (2 * (actVal (s (C k).1 (C k).2) - 1 / 2)) * t) h
      have hmul' :
          (2 * (actVal (s (C k).1 (C k).2) - 1 / 2)) *
            ((2 * (actVal (s (C k).1 (C k).2) - 1 / 2)) *
              inner ℝ (WithLp.toLp 2 (P k)) (f.normalVec s (C k).1 (C k).2)) =
            (2 * (actVal (s (C k).1 (C k).2) - 1 / 2)) * 1 := hmul
      rw [← mul_assoc, hsign_sq, one_mul, mul_one] at hmul'
      exact hmul'
    · simp only [hkj, ite_false] at h ⊢
      exact (mul_eq_zero.mp h).resolve_left (hsign_ne _)
  rw [correctPosition_def, sub_eq_add_neg, f.subjReluArgs_add, inner_neg_left, sum_inner]
  have hsum :
      ∑ k : Fin m,
        inner ℝ
          ((f.subjReluArgs s x (C k).1 (C k).2 * (2 * (actVal (s (C k).1 (C k).2) - 1 / 2))) •
            WithLp.toLp 2 (P k))
          (f.normalVec s (C j).1 (C j).2) =
      f.subjReluArgs s x (C j).1 (C j).2 := by
    have hterm : ∀ k : Fin m,
        inner ℝ
          ((f.subjReluArgs s x (C k).1 (C k).2 * (2 * (actVal (s (C k).1 (C k).2) - 1 / 2))) •
            WithLp.toLp 2 (P k))
          (f.normalVec s (C j).1 (C j).2) =
          if k = j then f.subjReluArgs s x (C j).1 (C j).2 else 0 := by
      intro k
      rw [inner_smul_left, RCLike.conj_to_real, hinner_Pk_n k]
      by_cases hkj : k = j
      · subst hkj
        simp only [ite_true]
        rw [mul_assoc, hsign_sq, mul_one]
      · simp [hkj]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsum, add_neg_cancel]

/-- Fresh pseudoinverse axis correction (§4.1.5): recomputes `A⁺ = (Aᵀ A)⁻¹ Aᵀ` directly from
`A = f.orientedNormalMatrix s C`. -/
noncomputable def correctAxes {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n) {m : ℕ}
    (s : ActivationPattern n) (C : Fin m → NeuronIdx n) : Matrix (Fin m) (Fin (n 0)) ℝ :=
  ((f.orientedNormalMatrix s C)ᵀ * f.orientedNormalMatrix s C)⁻¹ * (f.orientedNormalMatrix s C)ᵀ

/-- Freshly recomputed `correctAxes` is the exact full-rank left pseudoinverse whenever the
oriented normal vectors `C` are linearly independent (in particular at any regular point). -/
theorem correctAxes_isFullRankLeftPinv {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n) {m : ℕ}
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    {C : Fin m → NeuronIdx n} (hC_inj : Function.Injective C)
    (hC_sub : ∀ k : Fin m, C k ∈ f.criticalIndices x) :
    IsFullRankLeftPinv (f.orientedNormalMatrix s C) (correctAxes f s C) :=
  leftPinv_isFullRankLeftPinv
    (f.isFullColRank_orientedNormalMatrix_of_isRegularPoint hreg hs hC_inj hC_sub)

/-- Regular-point non-vertex descent direction existence (§4.1.5, lines 904–911): at any regular
point `x` and compatible pattern `s ∈ S^C(x)`, there exists a feasible descent direction
`v ∈ D̃_s(x)` with `⟨v, ∇_s⟩ < 0` if and only if either `∇_s` is not orthogonal to `Ker^C(x)` or
some feasible axis satisfies `⟨ã_{x,s,c}, ∇_s⟩ < 0`. -/
theorem exists_feasibleDirection_descent_of_isRegularPoint {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x) :
    (∃ v ∈ f.feasibleDirections s x, inner ℝ v (f.gradient s) < 0) ↔
      (∃ w ∈ f.criticalKernel x, inner ℝ w (f.gradient s) ≠ 0) ∨
        ∃ c ∈ f.criticalIndices x, inner ℝ (f.feasibleAxis x s c) (f.gradient s) < 0 := by
  constructor
  · rintro ⟨v, hv, hlt⟩
    obtain ⟨vPerp, hvPerp, α, hα, rfl⟩ :=
      (f.mem_feasibleDirections_iff_decomp_of_isRegularPoint hreg hs v).mp hv
    by_cases hw : inner ℝ vPerp (f.gradient s) = 0
    · right
      by_contra hall
      push Not at hall
      have hsum_nn : 0 ≤ ∑ c ∈ f.criticalIndices x,
          α c * inner ℝ (f.feasibleAxis x s c) (f.gradient s) :=
        Finset.sum_nonneg fun c hc ↦ mul_nonneg (hα c hc) (hall c hc)
      rw [inner_add_left, hw, zero_add, sum_inner] at hlt
      have hlin : ∑ c ∈ f.criticalIndices x,
          inner ℝ (α c • f.feasibleAxis x s c) (f.gradient s) =
          ∑ c ∈ f.criticalIndices x, α c * inner ℝ (f.feasibleAxis x s c) (f.gradient s) :=
        Finset.sum_congr rfl fun c _ ↦ by rw [inner_smul_left, RCLike.conj_to_real]
      linarith
    · exact Or.inl ⟨vPerp, hvPerp, hw⟩
  · rintro (⟨w, hw, hne⟩ | ⟨c, hc, hlt⟩)
    · have hv_eq : ∀ b : ℝ,
          b • w ∈ f.feasibleDirections s x := fun b ↦
        (f.mem_feasibleDirections_iff_decomp_of_isRegularPoint hreg hs (b • w)).mpr
          ⟨b • w, Submodule.smul_mem _ b hw, fun _ ↦ 0, fun _ _ ↦ le_rfl, by simp⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨w, by simpa using hv_eq 1, hlt⟩
      · exact ⟨-w, by simpa using hv_eq (-1), by rw [inner_neg_left]; linarith⟩
    · exact ⟨f.feasibleAxis x s c, f.feasibleAxis_mem_feasibleDirections hreg hs hc, hlt⟩

/-! ### End-to-End Witness Runs (`solveDRLSimplex` & `runDRLSimplex`) -/

/-- End-to-end witness execution: running `solveDRLSimplex` on `localMinWitnessNet` from any
initial point `x₀` terminates with `.localMin x` where `x = (0, 0)` is the regular vertex local
minimum with value `0`. -/
theorem localMinWitnessNet_solveDRLSimplex (x₀ : EuclideanSpace ℝ (Fin (![2, 2] 0))) :
    ∃ x : EuclideanSpace ℝ (Fin (![2, 2] 0)),
      solveDRLSimplex localMinWitnessNet localMinWitnessNet_isRegular
        ⟨localMinWitnessPoint, ((localMinWitnessNet.isRegularVertex_def _).mp
          localMinWitnessNet_isRegularVertex).1⟩ x₀ = .localMin x ∧
        x = localMinWitnessPoint ∧
        localMinWitnessNet.IsRegularVertex x ∧
        IsLocalMin localMinWitnessNet.eval x := by
  have hvert : ∃ y, localMinWitnessNet.IsVertex y :=
    ⟨localMinWitnessPoint,
      ((localMinWitnessNet.isRegularVertex_def _).mp localMinWitnessNet_isRegularVertex).1⟩
  have hspec := solveDRLSimplex_spec localMinWitnessNet localMinWitnessNet_isRegular hvert x₀
  cases hres : solveDRLSimplex localMinWitnessNet localMinWitnessNet_isRegular hvert x₀ with
  | unbounded =>
    rw [hres] at hspec
    obtain ⟨y, hy⟩ := hspec 0
    have hnn : 0 ≤ localMinWitnessNet.eval y := by
      rw [localMinWitnessNet_eval]; exact add_nonneg (le_max_right _ _) (le_max_right _ _)
    linarith
  | localMin x =>
    rw [hres] at hspec
    have hx_eq : x = localMinWitnessPoint := by
      let c0 : NeuronIdx ![2, 2] := ⟨(0 : Fin 1), (0 : Fin 2)⟩
      let c1 : NeuronIdx ![2, 2] := ⟨(0 : Fin 1), (1 : Fin 2)⟩
      have hcrit : localMinWitnessNet.criticalIndices x = {c0, c1} := by
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        have huniv : (Finset.univ : Finset (NeuronIdx ![2, 2])) = {c0, c1} := by
          ext ⟨l, j⟩
          have hl : l = 0 := Subsingleton.elim l 0
          subst hl
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, c0, c1]
          fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hcard : (localMinWitnessNet.criticalIndices x).card = 2 :=
          hspec.1.card_criticalIndices
        have huniv_card : (Finset.univ : Finset (NeuronIdx ![2, 2])).card = 2 := by
          rw [huniv, Finset.card_pair (by decide : c0 ≠ c1)]
        have hle : ({c0, c1} : Finset (NeuronIdx ![2, 2])).card ≤
            (localMinWitnessNet.criticalIndices x).card := by
          rw [← huniv, huniv_card, hcard]
        rw [← huniv] at hle
        exact hle
      have hc0 : c0 ∈ localMinWitnessNet.criticalIndices x := by
        rw [hcrit]; exact Finset.mem_insert_self c0 {c1}
      have hc1 : c1 ∈ localMinWitnessNet.criticalIndices x := by
        rw [hcrit]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self c1)
      have ha0 : localMinWitnessNet.reluArgs x (0 : Fin 1) (0 : Fin 2) = 0 :=
        localMinWitnessNet.reluArgs_eq_zero_of_mem_criticalIndices hc0
      have ha1 : localMinWitnessNet.reluArgs x (0 : Fin 1) (1 : Fin 2) = 0 :=
        localMinWitnessNet.reluArgs_eq_zero_of_mem_criticalIndices hc1
      rw [(localMinWitnessNet_reluArgs x).1] at ha0
      rw [(localMinWitnessNet_reluArgs x).2] at ha1
      ext r
      change x.ofLp r = localMinWitnessPoint.ofLp r
      fin_cases r
      · exact ha0.trans localMinWitnessPoint_coord0.symm
      · exact ha1.trans localMinWitnessPoint_coord1.symm
    exact ⟨x, rfl, hx_eq, hspec.1, hspec.2.1⟩

/-- End-to-end witness execution: running `runDRLSimplex` on `nonLocalMinWitnessNet` starting
from the regular saddle vertex `(0, 0)` with all-true pattern returns `.unbounded` and certifies
that `nonLocalMinWitnessNet.eval` is unbounded below. -/
theorem nonLocalMinWitnessNet_runDRLSimplex :
    ∃ hreg : nonLocalMinWitnessNet.IsRegular,
      ∃ (it : VertexIterate nonLocalMinWitnessNet) (hit : VertexInvariant it),
        it.x = localMinWitnessPoint ∧
        runDRLSimplex nonLocalMinWitnessNet hreg it hit = .unbounded ∧
        (∀ M : ℝ, ∃ y : EuclideanSpace ℝ (Fin (![2, 2] 0)),
          nonLocalMinWitnessNet.eval y < M) := by
  have hreg : nonLocalMinWitnessNet.IsRegular := by
    rw [ReLUNetwork.isRegular_def]
    intro x
    rw [ReLUNetwork.isRegularPoint_def]
    intro s _
    have hnorm := nonLocalMinWitnessNet_normalVec s
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let S := nonLocalMinWitnessNet.subjCriticalIndices s x
    let c0 : NeuronIdx ![2, 2] := ⟨(0 : Fin 1), (0 : Fin 2)⟩
    let c1 : NeuronIdx ![2, 2] := ⟨(0 : Fin 1), (1 : Fin 2)⟩
    let extendFn : NeuronIdx ![2, 2] → EuclideanSpace ℝ (Fin 2) := fun c ↦
      if h : c ∈ S then g ⟨c, h⟩ • nonLocalMinWitnessNet.normalVec s c.1 c.2 else 0
    have hsum1 : (∑ c : S, g c • nonLocalMinWitnessNet.normalVec s c.1.1 c.1.2) =
        ∑ c ∈ S, extendFn c := by
      rw [← Finset.sum_coe_sort S extendFn]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change g c • nonLocalMinWitnessNet.normalVec s c.1.1 c.1.2 =
        if h : c.1 ∈ S then g ⟨c.1, h⟩ • nonLocalMinWitnessNet.normalVec s c.1.1 c.1.2 else 0
      simp only [c.2, dite_true]; rfl
    have huniv : (Finset.univ : Finset (NeuronIdx ![2, 2])) = {c0, c1} := by
      ext ⟨l, j⟩
      have hl : l = 0 := Subsingleton.elim l 0
      subst hl
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, c0, c1]
      fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hsum2 : ∑ c ∈ S, extendFn c = ∑ c : NeuronIdx ![2, 2], extendFn c := by
      refine Finset.sum_subset (Finset.subset_univ S) fun c _ hcNot ↦ ?_
      change (if h : c ∈ S then g ⟨c, h⟩ • nonLocalMinWitnessNet.normalVec s c.1 c.2 else 0) = 0
      simp only [hcNot, dite_false]
    have hsum_pair : extendFn c0 + extendFn c1 = 0 := by
      rw [← Finset.sum_pair (by decide : c0 ≠ c1), ← huniv, ← hsum2, ← hsum1]
      exact hg
    have hex0 : ∃ a : ℝ, extendFn c0 = a • dsmVec2 1 0 ∧ ∀ h0 : c0 ∈ S, a = g ⟨c0, h0⟩ := by
      by_cases h0 : c0 ∈ S
      · refine ⟨g ⟨c0, h0⟩, ?_, fun _ ↦ rfl⟩
        have he0 : extendFn c0 = g ⟨c0, h0⟩ • nonLocalMinWitnessNet.normalVec s c0.1 c0.2 := by
          dsimp only [extendFn]
          simp [h0]
        rw [he0, hnorm.1]
      · refine ⟨0, ?_, fun h0' ↦ absurd h0' h0⟩
        have he0 : extendFn c0 = 0 := by
          dsimp only [extendFn]
          simp [h0]
        rw [he0]
        exact (zero_smul ℝ (dsmVec2 1 0)).symm
    have hex1 : ∃ b : ℝ, extendFn c1 = b • dsmVec2 0 1 ∧ ∀ h1 : c1 ∈ S, b = g ⟨c1, h1⟩ := by
      by_cases h1 : c1 ∈ S
      · refine ⟨g ⟨c1, h1⟩, ?_, fun _ ↦ rfl⟩
        have he1 : extendFn c1 = g ⟨c1, h1⟩ • nonLocalMinWitnessNet.normalVec s c1.1 c1.2 := by
          dsimp only [extendFn]
          simp [h1]
        rw [he1, hnorm.2]
      · refine ⟨0, ?_, fun h1' ↦ absurd h1' h1⟩
        have he1 : extendFn c1 = 0 := by
          dsimp only [extendFn]
          simp [h1]
        rw [he1]
        exact (zero_smul ℝ (dsmVec2 0 1)).symm
    rcases hex0 with ⟨a, haEq, haMem⟩
    rcases hex1 with ⟨b, hbEq, hbMem⟩
    rw [haEq, hbEq] at hsum_pair
    have hx0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp (0 : Fin 2)) hsum_pair
    have hx1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp (1 : Fin 2)) hsum_pair
    change a * 1 + b * 0 = 0 at hx0
    change a * 0 + b * 1 = 0 at hx1
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    rcases i with ⟨⟨l, j⟩, hi⟩
    have hl : l = 0 := Subsingleton.elim l 0
    subst hl
    fin_cases j
    · change g ⟨c0, hi⟩ = 0; rw [← haMem hi, ha0]
    · change g ⟨c1, hi⟩ = 0; rw [← hbMem hi, hb0]
  let sT : ActivationPattern ![2, 2] := fun _ _ ↦ true
  let C : Fin (![2, 2] 0) → NeuronIdx ![2, 2] :=
    ![⟨(0 : Fin 1), (0 : Fin 2)⟩, ⟨(0 : Fin 1), (1 : Fin 2)⟩]
  let P : Matrix (Fin (![2, 2] 0)) (Fin (![2, 2] 0)) ℝ := 1
  let it : VertexIterate nonLocalMinWitnessNet := ⟨localMinWitnessPoint, sT, C, P, 0⟩
  have hnorm := nonLocalMinWitnessNet_normalVec sT
  have hmat : nonLocalMinWitnessNet.orientedNormalMatrix sT C =
      (1 : Matrix (Fin (![2, 2] 0)) (Fin (![2, 2] 0)) ℝ) := by
    ext r j
    rw [ReLUNetwork.orientedNormalMatrix_apply]
    fin_cases j
    · have ht0 : sT (0 : Fin 1) (0 : Fin 2) = true := rfl
      have ho0 : nonLocalMinWitnessNet.orientedNormalVec sT (0 : Fin 1) (0 : Fin 2) =
          dsmVec2 1 0 :=
        (nonLocalMinWitnessNet.orientedNormalVec_of_true ht0).trans hnorm.1
      change (nonLocalMinWitnessNet.orientedNormalVec sT (0 : Fin 1) (0 : Fin 2)).ofLp r =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) r (0 : Fin 2)
      rw [ho0]; fin_cases r <;> rfl
    · have ht1 : sT (0 : Fin 1) (1 : Fin 2) = true := rfl
      have ho1 : nonLocalMinWitnessNet.orientedNormalVec sT (0 : Fin 1) (1 : Fin 2) =
          dsmVec2 0 1 :=
        (nonLocalMinWitnessNet.orientedNormalVec_of_true ht1).trans hnorm.2
      change (nonLocalMinWitnessNet.orientedNormalVec sT (0 : Fin 1) (1 : Fin 2)).ofLp r =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) r (1 : Fin 2)
      rw [ho1]; fin_cases r <;> rfl
  have hP : IsFullRankLeftPinv (nonLocalMinWitnessNet.orientedNormalMatrix sT C) P := by
    rw [hmat, isFullRankLeftPinv_iff]
    refine ⟨Matrix.one_mul 1, fun i ↦ ?_⟩
    rw [Matrix.mem_colSubspace_iff]
    exact ⟨P i, (congrArg (WithLp.toLp 2) (Matrix.one_mulVec (P i))).symm⟩
  have hC_inj : Function.Injective C := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | cases h
  have hC_range : Set.range C =
      (nonLocalMinWitnessNet.criticalIndices localMinWitnessPoint : Set (NeuronIdx ![2, 2])) := by
    let c0 : NeuronIdx ![2, 2] := ⟨(0 : Fin 1), (0 : Fin 2)⟩
    let c1 : NeuronIdx ![2, 2] := ⟨(0 : Fin 1), (1 : Fin 2)⟩
    have hcrit : nonLocalMinWitnessNet.criticalIndices localMinWitnessPoint = {c0, c1} := by
      have hreg_p := (nonLocalMinWitnessNet.isRegular_def).mp hreg localMinWitnessPoint
      rw [hreg_p.criticalIndices_eq_subj (origin_mem_compatiblePatterns_nonLocalMin sT)]
      ext ⟨l, j⟩
      have hl : l = 0 := Subsingleton.elim l 0
      subst hl
      rw [nonLocalMinWitnessNet.mem_subjCriticalIndices_iff_eq_zero_and_ne_zero,
        Finset.mem_insert, Finset.mem_singleton]
      have hl0 : nonLocalMinWitnessNet.subjLayerOut sT localMinWitnessPoint
          (0 : Fin 1).castSucc = (0 : Fin 2 → ℝ) := by
        have hz : nonLocalMinWitnessNet.subjLayerOut sT localMinWitnessPoint 0 =
            localMinWitnessPoint.ofLp :=
          nonLocalMinWitnessNet.subjLayerOut_zero sT localMinWitnessPoint
        have hpt : localMinWitnessPoint.ofLp = (0 : Fin 2 → ℝ) := by
          ext r; fin_cases r
          · exact localMinWitnessPoint_coord0
          · exact localMinWitnessPoint_coord1
        exact hz.trans hpt
      have hr0 : nonLocalMinWitnessNet.subjReluArgs sT localMinWitnessPoint (0 : Fin 1) =
          !![(1 : ℝ), 0; 0, 1] *ᵥ (0 : Fin 2 → ℝ) + ![(0 : ℝ), 0] := by
        rw [nonLocalMinWitnessNet.subjReluArgs_def sT localMinWitnessPoint (0 : Fin 1),
          nonLocalMinWitnessNet_params.1, nonLocalMinWitnessNet_params.2.1, hl0]
        rfl
      have h0 : nonLocalMinWitnessNet.subjReluArgs sT localMinWitnessPoint (0 : Fin 1) (0 : Fin 2) =
          0 := (congrFun hr0 (0 : Fin 2)).trans (by simp)
      have h1 : nonLocalMinWitnessNet.subjReluArgs sT localMinWitnessPoint (0 : Fin 1) (1 : Fin 2) =
          0 := (congrFun hr0 (1 : Fin 2)).trans (by simp)
      fin_cases j
      · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨?_, ?_⟩⟩
        · exact h0
        · change nonLocalMinWitnessNet.normalVec sT (0 : Fin 1) (0 : Fin 2) ≠ 0
          rw [hnorm.1]; intro hn0
          have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp (0 : Fin 2)) hn0
          change (1 : ℝ) = 0 at hz; norm_num at hz
      · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨?_, ?_⟩⟩
        · exact h1
        · change nonLocalMinWitnessNet.normalVec sT (0 : Fin 1) (1 : Fin 2) ≠ 0
          rw [hnorm.2]; intro hn0
          have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp (1 : Fin 2)) hn0
          change (1 : ℝ) = 0 at hz; norm_num at hz
    rw [hcrit]
    ext c
    simp only [Set.mem_range, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl)
      · exact ⟨(0 : Fin 2), rfl⟩
      · exact ⟨(1 : Fin 2), rfl⟩
  have hit : VertexInvariant it :=
    (vertexInvariant_def it).mpr
      ⟨Nat.zero_le _, origin_mem_compatiblePatterns_nonLocalMin sT, hC_inj, hC_range, hP,
        fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  have hrun_spec := runDRLSimplex_spec nonLocalMinWitnessNet hreg it hit
  refine ⟨hreg, it, hit, rfl, ?_⟩
  cases hres : runDRLSimplex nonLocalMinWitnessNet hreg it hit with
  | unbounded =>
    rw [hres] at hrun_spec
    exact ⟨rfl, hrun_spec⟩
  | localMin x =>
    exfalso
    rw [hres] at hrun_spec
    have hno_min : ∀ y : EuclideanSpace ℝ (Fin (![2, 2] 0)),
        ¬ (nonLocalMinWitnessNet.IsRegularVertex y ∧ IsLocalMin nonLocalMinWitnessNet.eval y) := by
      intro y ⟨hy_vtx, hy⟩
      have hmin_ball : ∃ ε > 0, ∀ z ∈ Metric.ball y ε,
          nonLocalMinWitnessNet.eval y ≤ nonLocalMinWitnessNet.eval z :=
        (nonLocalMinWitnessNet.isLocalMin_iff_exists_ball_isLeast y).mp hy |>.imp fun ε h ↦
          ⟨h.1, fun z hz ↦ h.2.2 ⟨z, hz, rfl⟩⟩
      obtain ⟨ε, hε, hball⟩ := hmin_ball
      by_cases hy1 : 0 ≤ y.ofLp (1 : Fin 2)
      · let z : EuclideanSpace ℝ (Fin (![2, 2] 0)) :=
          dsmVec2 (y.ofLp (0 : Fin 2)) (y.ofLp (1 : Fin 2) + min (ε / 2) (1 / 2))
        have hz_ball : z ∈ Metric.ball y ε := by
          rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
          have hsq : ∑ i : Fin (![2, 2] 0), ‖(z - y).ofLp i‖ ^ 2 =
              (min (ε / 2) (1 / 2)) ^ 2 := by
            change ∑ i : Fin 2, ‖(z - y).ofLp i‖ ^ 2 = (min (ε / 2) (1 / 2)) ^ 2
            rw [Fin.sum_univ_two]
            have hz0' : z.ofLp (0 : Fin 2) = y.ofLp (0 : Fin 2) := by
              simp [z, dsmVec2]
            have hz1' : z.ofLp (1 : Fin 2) = y.ofLp (1 : Fin 2) + min (ε / 2) (1 / 2) := by
              simp [z, dsmVec2]
            have h0' : (z - y).ofLp (0 : Fin 2) = 0 := by
              change z.ofLp (0 : Fin 2) - y.ofLp (0 : Fin 2) = 0; rw [hz0']; ring
            have h1' : (z - y).ofLp (1 : Fin 2) = min (ε / 2) (1 / 2) := by
              change z.ofLp (1 : Fin 2) - y.ofLp (1 : Fin 2) = min (ε / 2) (1 / 2); rw [hz1']; ring
            rw [h0', h1', norm_zero, zero_pow two_ne_zero, zero_add,
              Real.norm_of_nonneg (by positivity)]
          rw [hsq, Real.sqrt_sq (by positivity)]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hle := hball z hz_ball
        rw [nonLocalMinWitnessNet_eval, nonLocalMinWitnessNet_eval] at hle
        have hmin_pos : 0 < min (ε / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
        have hz1 : z.ofLp (1 : Fin 2) = y.ofLp (1 : Fin 2) + min (ε / 2) (1 / 2) := by
          simp [z, dsmVec2]
        have hz0 : z.ofLp (0 : Fin 2) = y.ofLp (0 : Fin 2) := by simp [z, dsmVec2]
        rw [hz0, hz1, max_eq_left hy1,
          max_eq_left (by linarith : 0 ≤ y.ofLp (1 : Fin 2) + min (ε / 2) (1 / 2))] at hle
        linarith
      · push Not at hy1
        by_cases hy0 : 0 < y.ofLp (0 : Fin 2)
        · let δ : ℝ := min (ε / 2) (y.ofLp (0 : Fin 2) / 2)
          have hδ : 0 < δ := lt_min (by positivity) (by positivity)
          let z : EuclideanSpace ℝ (Fin (![2, 2] 0)) :=
            dsmVec2 (y.ofLp (0 : Fin 2) - δ) (y.ofLp (1 : Fin 2))
          have hz_ball : z ∈ Metric.ball y ε := by
            rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
            have hsq : ∑ i : Fin (![2, 2] 0), ‖(z - y).ofLp i‖ ^ 2 = δ ^ 2 := by
              change ∑ i : Fin 2, ‖(z - y).ofLp i‖ ^ 2 = δ ^ 2
              rw [Fin.sum_univ_two]
              have hz0' : z.ofLp (0 : Fin 2) = y.ofLp (0 : Fin 2) - δ := by simp [z, dsmVec2]
              have hz1' : z.ofLp (1 : Fin 2) = y.ofLp (1 : Fin 2) := by simp [z, dsmVec2]
              have h0' : (z - y).ofLp (0 : Fin 2) = -δ := by
                change z.ofLp (0 : Fin 2) - y.ofLp (0 : Fin 2) = -δ; rw [hz0']; ring
              have h1' : (z - y).ofLp (1 : Fin 2) = 0 := by
                change z.ofLp (1 : Fin 2) - y.ofLp (1 : Fin 2) = 0; rw [hz1']; ring
              rw [h0', h1', norm_zero, zero_pow two_ne_zero, add_zero, norm_neg,
                Real.norm_of_nonneg hδ.le]
            rw [hsq, Real.sqrt_sq hδ.le]
            exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
          have hle := hball z hz_ball
          rw [nonLocalMinWitnessNet_eval, nonLocalMinWitnessNet_eval] at hle
          have hz0 : z.ofLp (0 : Fin 2) = y.ofLp (0 : Fin 2) - δ := by simp [z, dsmVec2]
          have hz1 : z.ofLp (1 : Fin 2) = y.ofLp (1 : Fin 2) := by simp [z, dsmVec2]
          have hy0' : 0 ≤ y.ofLp (0 : Fin 2) - δ := by
            linarith [show δ ≤ y.ofLp (0 : Fin 2) / 2 from min_le_right _ _]
          rw [hz0, hz1, max_eq_right hy1.le, max_eq_left hy0.le, max_eq_left hy0'] at hle
          linarith
        · push Not at hy0
          have hcrit_card := hy_vtx.card_criticalIndices
          have hsub : nonLocalMinWitnessNet.criticalIndices y ⊆
              {⟨(0 : Fin 1), (0 : Fin 2)⟩} := by
            intro ⟨l, j⟩ hj
            have hl : l = 0 := Subsingleton.elim l 0
            subst hl
            fin_cases j
            · exact Finset.mem_singleton.mpr rfl
            · exfalso
              have ha := nonLocalMinWitnessNet.reluArgs_eq_zero_of_mem_criticalIndices hj
              have ha1 : nonLocalMinWitnessNet.reluArgs y (0 : Fin 1) (1 : Fin 2) =
                  y.ofLp (1 : Fin 2) := (nonLocalMinWitnessNet_reluArgs y).2
              have ha0' : nonLocalMinWitnessNet.reluArgs y (0 : Fin 1) (1 : Fin 2) = 0 := ha
              linarith
          have hle1 : (nonLocalMinWitnessNet.criticalIndices y).card ≤ 1 :=
            (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
          change (nonLocalMinWitnessNet.criticalIndices y).card = 2 at hcrit_card
          omega
    exact hno_min x ⟨hrun_spec.1, hrun_spec.2.1⟩

/-! ### §4.3.5 LASSO Missing-Square Exponent Counterexample -/

/-- Closed cover of a nonempty open interval `(a, b)` by finitely many closed sets must contain a
nonempty open subinterval `(c, d)` inside one of the sets. -/
private theorem exists_open_subinterval_of_finite_closed_cover {ι : Type*} (S : Finset ι)
    (F : ι → Set ℝ) (hF : ∀ i ∈ S, IsClosed (F i)) :
    ∀ a b : ℝ, a < b → Set.Ioo a b ⊆ (⋃ i ∈ S, F i) →
      ∃ i ∈ S, ∃ c d : ℝ, c < d ∧ Set.Ioo c d ⊆ F i ∩ Set.Ioo a b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro a b hab hsub
    have hmem : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    simpa using hsub hmem
  | insert i S hi_not ih =>
    intro a b hab hsub
    have hFi_closed : IsClosed (F i) := hF i (Finset.mem_insert_self i S)
    by_cases hsub_i : Set.Ioo a b ⊆ F i
    · exact ⟨i, Finset.mem_insert_self i S, a, b, hab, Set.subset_inter hsub_i Set.Subset.rfl⟩
    · rw [Set.not_subset] at hsub_i
      obtain ⟨t, ht_ab, ht_not⟩ := hsub_i
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
        (hFi_closed.isOpen_compl.inter isOpen_Ioo) t ⟨ht_not, ht_ab⟩
      let c := t - δ / 2
      let d := t + δ / 2
      have hcd : c < d := by dsimp only [c, d]; linarith
      have hIcd_sub : Set.Ioo c d ⊆ (F i)ᶜ ∩ Set.Ioo a b := fun z hz ↦
        hball (by
          dsimp only [c, d] at hz
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      have hcov_S : Set.Ioo c d ⊆ ⋃ j ∈ S, F j := by
        intro z hz
        have hz_ab : z ∈ Set.Ioo a b := (hIcd_sub hz).2
        have hz_not : z ∉ F i := (hIcd_sub hz).1
        have hz_mem := hsub hz_ab
        simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop] at hz_mem ⊢
        rcases hz_mem with ⟨j, rfl | hjS, hzj⟩
        · exact absurd hzj hz_not
        · exact ⟨j, hjS, hzj⟩
      obtain ⟨j, hjS, c', d', hc'd', hsub'⟩ :=
        ih (fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)) c d hcd hcov_S
      exact ⟨j, Finset.mem_insert_of_mem hjS, c', d', hc'd', fun z hz ↦
        ⟨(hsub' hz).1, (hIcd_sub (hsub' hz).2).2⟩⟩

/-- If `a * t^2 + b * t + c = √(2 * t^2 - 2 * t + 1) + t` holds on a nonempty open interval
`(c₀, d₀) ⊆ (0, 1)`, no real coefficients `(a, b, c)` exist. -/
private theorem not_eq_quadratic_add_t_on_Ioo {c₀ d₀ : ℝ} (hc₀d₀ : c₀ < d₀)
    {a b c : ℝ}
    (hq : ∀ t ∈ Set.Ioo c₀ d₀,
      a * t ^ 2 + b * t + c = Real.sqrt (2 * t ^ 2 - 2 * t + 1) + t) :
    False := by
  have hpoly : ∀ t ∈ Set.Ioo c₀ d₀,
      (a * t ^ 2 + (b - 1) * t + c) ^ 2 - (2 * t ^ 2 - 2 * t + 1) = 0 := by
    intro t ht
    have hsq_eq : a * t ^ 2 + (b - 1) * t + c = Real.sqrt (2 * t ^ 2 - 2 * t + 1) := by
      linarith [hq t ht]
    have hrad_nn : 0 ≤ 2 * t ^ 2 - 2 * t + 1 := by nlinarith
    rw [hsq_eq, Real.sq_sqrt hrad_nn, sub_self]
  let p : Polynomial ℝ :=
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C (b - 1) * Polynomial.X + Polynomial.C c) ^ 2 -
      (Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X + Polynomial.C 1)
  have hp_zero_on : ∀ t ∈ Set.Ioo c₀ d₀, p.eval t = 0 := by
    intro t ht
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change (a * t ^ 2 + (b - 1) * t + c) ^ 2 - (2 * t ^ 2 - 2 * t + 1) = 0
    exact hpoly t ht
  have hp_inf : (Set.Ioo c₀ d₀).Infinite := Set.Ioo_infinite hc₀d₀
  have hp_zero : p = 0 := by
    by_contra hp_ne
    have hfin : {t : ℝ | p.eval t = 0}.Finite :=
      (p.roots.toFinset.finite_toSet).subset fun t ht ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset]
        exact (Polynomial.mem_roots hp_ne).mpr ht
    exact hp_inf (hfin.subset fun t ht ↦ hp_zero_on t ht)
  have hc4 : p.coeff 4 = 0 := by rw [hp_zero, Polynomial.coeff_zero]
  have hp_expand : p =
      Polynomial.C (a ^ 2) * Polynomial.X ^ 4 +
      Polynomial.C (2 * a * (b - 1)) * Polynomial.X ^ 3 +
      Polynomial.C ((b - 1) ^ 2 + 2 * a * c - 2) * Polynomial.X ^ 2 +
      Polynomial.C (2 * (b - 1) * c + 2) * Polynomial.X +
      Polynomial.C (c ^ 2 - 1) := by
    dsimp only [p]
    simp only [Polynomial.C_sub, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow,
      map_ofNat, map_one]
    ring
  have ha0 : a = 0 := by
    have h4 := congrArg (fun q : Polynomial ℝ ↦ q.coeff 4) hp_expand
    rw [hc4] at h4
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h4
    norm_num at h4
    exact sq_eq_zero_iff.mp h4.symm
  subst ha0
  have hc2 : p.coeff 2 = 0 := by rw [hp_zero, Polynomial.coeff_zero]
  have hc1 : p.coeff 1 = 0 := by rw [hp_zero, Polynomial.coeff_zero]
  have hc0' : p.coeff 0 = 0 := by rw [hp_zero, Polynomial.coeff_zero]
  have h2 := congrArg (fun q : Polynomial ℝ ↦ q.coeff 2) hp_expand
  have h1 := congrArg (fun q : Polynomial ℝ ↦ q.coeff 1) hp_expand
  have h0 := congrArg (fun q : Polynomial ℝ ↦ q.coeff 0) hp_expand
  rw [hc2] at h2; rw [hc1] at h1; rw [hc0'] at h0
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C] at h2 h1 h0
  norm_num at h2 h1 h0
  have hsq : ((b - 1) ^ 2) * (c ^ 2) = 2 * 1 := by
    have hb2 : (b - 1) ^ 2 = 2 := by linarith
    have hc2' : c ^ 2 = 1 := by linarith
    rw [hb2, hc2']
  have hcross : (b - 1) * c = -1 := by linarith
  have : ((b - 1) * c) ^ 2 = (-1 : ℝ) ^ 2 := by rw [hcross]
  nlinarith

/-- Counterexample showing that the literal unsquared displayed formula of §4.3.5 line 1229,
`θ ↦ ‖Y - X θ‖₂ + λ ∑ i, |θ_i|`, cannot be represented in the Quadratic Deep ReLU form
`q(θ, f(θ))` for *any* feed-forward ReLU network `f` and *any* `2 × 2` matrix `A`:
take `N = 2`, `p = 1`, `X = !![1; 1]`, `Y = ![1, 0]`, `λ = 1`. On `(0, 1)`, the objective equals
`√(2 θ² - 2 θ + 1) + θ`, which is not piecewise quadratic on any nonempty open subinterval `(a, b)`
inside any closed affine region `R_s`. -/
theorem lasso_unsquared_not_generalQuadDRPObj :
    let X : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let y : Fin 2 → ℝ := ![1, 0]
    let unsquaredLasso : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun θ ↦ ‖WithLp.toLp 2 (y - X *ᵥ θ.ofLp)‖ + ∑ j : Fin 1, |θ.ofLp j|
    ∀ (L : ℕ) (n : Fin (L + 1) → ℕ) (_hn0 : n 0 = 1) (f : ReLUNetwork n)
      (A : Matrix (Fin (n 0 + 1)) (Fin (n 0 + 1)) ℝ),
      ¬ (∀ θ : EuclideanSpace ℝ (Fin 1),
          generalQuadDRPObj f A (WithLp.toLp 2 (fun i : Fin (n 0) ↦ θ.ofLp ⟨i.val, by omega⟩)) =
            unsquaredLasso θ) := by
  intro X y unsquaredLasso L n hn0 f A heq
  let vec1 : ℝ → EuclideanSpace ℝ (Fin (n 0)) := fun t ↦ WithLp.toLp 2 fun _ ↦ t
  have hcont_vec1 : Continuous vec1 :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (n 0) ↦ ℝ)).comp
      (continuous_pi fun _ ↦ continuous_id)
  have hclosed : ∀ s ∈ (Finset.univ : Finset (ActivationPattern n)),
      IsClosed (vec1 ⁻¹' (f.affineRegion s)) := fun s _ ↦
    (f.isClosed_affineRegion s).preimage hcont_vec1
  have hcov : Set.Ioo (0 : ℝ) 1 ⊆
      ⋃ s ∈ (Finset.univ : Finset (ActivationPattern n)), vec1 ⁻¹' (f.affineRegion s) := by
    intro t _
    refine Set.mem_iUnion₂.mpr ⟨f.activationPattern (vec1 t), Finset.mem_univ _, ?_⟩
    rw [Set.mem_preimage, f.mem_affineRegion_iff]
    exact f.activationPattern_mem_compatiblePatterns (vec1 t)
  obtain ⟨s, _, c₀, d₀, hc₀d₀, hsub⟩ :=
    exists_open_subinterval_of_finite_closed_cover Finset.univ
      (fun s ↦ vec1 ⁻¹' (f.affineRegion s)) hclosed 0 1 zero_lt_one hcov
  have hcompat : ∀ t ∈ Set.Ioo c₀ d₀, s ∈ f.compatiblePatterns (vec1 t) := fun t ht ↦
    (f.mem_affineRegion_iff s (vec1 t)).mp (hsub ht).1
  have hIoo : ∀ t ∈ Set.Ioo c₀ d₀, t ∈ Set.Ioo (0 : ℝ) 1 := fun t ht ↦ (hsub ht).2
  let v1 : EuclideanSpace ℝ (Fin (n 0)) := vec1 1
  let e0 : EuclideanSpace ℝ (Fin (n 0)) := 0
  have hvec_eq : ∀ t : ℝ, vec1 t = e0 + t • v1 := fun t ↦ by
    ext i
    simp [vec1, e0, v1]
  let gSlope : ℝ := inner ℝ v1 (f.gradient s)
  let gOff : ℝ := f.subjBias s
  have hfeval : ∀ t ∈ Set.Ioo c₀ d₀, f.eval (vec1 t) = gSlope * t + gOff := by
    intro t ht
    rw [← f.subjEval_eq_eval_of_mem (hcompat t ht), f.subjEval_eq_inner_add, hvec_eq t,
      inner_add_left, inner_zero_left, zero_add, inner_smul_left, RCLike.conj_to_real]
    dsimp only [gSlope, gOff]
    ring
  let xExt : EuclideanSpace ℝ (Fin (n 0 + 1)) :=
    WithLp.toLp 2 (Fin.snoc (vec1 0).ofLp gOff)
  let vExt : EuclideanSpace ℝ (Fin (n 0 + 1)) :=
    WithLp.toLp 2 (Fin.snoc v1.ofLp gSlope)
  let a₂ : ℝ := Geometry.matrixQuadForm A vExt
  let b₁ : ℝ := dotProduct xExt.ofLp ((A + Aᵀ) *ᵥ vExt.ofLp)
  let c₀' : ℝ := Geometry.matrixQuadForm A xExt
  have hquad_on : ∀ t ∈ Set.Ioo c₀ d₀,
      generalQuadDRPObj f A (vec1 t) = a₂ * t ^ 2 + b₁ * t + c₀' := by
    intro t ht
    have hext : WithLp.toLp 2 (Fin.snoc (vec1 t).ofLp (f.eval (vec1 t))) = xExt + t • vExt := by
      ext i
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simp [xExt, vExt, hfeval t ht]
        ring
      · simp [xExt, vExt, vec1, v1]
    rw [generalQuadDRPObj_def, hext, geometry_matrixQuadForm_add_smul]
  refine not_eq_quadratic_add_t_on_Ioo hc₀d₀ (a := a₂) (b := b₁) (c := c₀') fun t ht ↦ ?_
  have ht01 := hIoo t ht
  let θ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ t
  have hmatch := heq θ
  have hvec_t : (WithLp.toLp 2 (fun i : Fin (n 0) ↦ θ.ofLp ⟨i.val, by omega⟩) :
      EuclideanSpace ℝ (Fin (n 0))) = vec1 t := by
    ext i; rfl
  rw [hvec_t, hquad_on t ht] at hmatch
  rw [hmatch]
  dsimp only [unsquaredLasso]
  have hnorm : ‖WithLp.toLp 2 (y - X *ᵥ θ.ofLp)‖ = Real.sqrt (2 * t ^ 2 - 2 * t + 1) := by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 2, ‖(y - X *ᵥ θ.ofLp) i‖ ^ 2 = 2 * t ^ 2 - 2 * t + 1 := by
      rw [Fin.sum_univ_two]
      have h0 : (y - X *ᵥ θ.ofLp) (0 : Fin 2) = 1 - t := by
        simp [y, X, θ, dotProduct]
      have h1 : (y - X *ᵥ θ.ofLp) (1 : Fin 2) = -t := by
        simp [y, X, θ, dotProduct]
      rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    rw [hsq]
  have habs : ∑ j : Fin 1, |θ.ofLp j| = t := by
    rw [Fin.sum_univ_one]
    exact abs_of_pos ht01.1
  rw [hnorm, habs]

end Papers.arxiv_2011_14895
