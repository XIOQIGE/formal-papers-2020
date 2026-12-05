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

public import PaperLib.Geometry.HyperplaneArrangement.Regions
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2011_14895.NetworkAndPatterns

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Programming Equivalence, Buck's Bound, and Montúfar's Region Bound

This module formalizes the exact penalty reduction from canonical linear programming to
one-hidden-layer deep ReLU programming, Buck's hyperplane arrangement region bound, and Montúfar's
upper bound on the number of affine regions of feed-forward ReLU neural networks from Peter Hinz
and Sara van de Geer, *Deep ReLU Programming* (`arXiv:2011.14895`), proved under standard Lean
axioms.

## Main declarations

- `IsCanonicalLPFeasible`, `IsCanonicalLPOptimal`, `isCanonicalLPFeasible_iff_isIneqPrimalFeasible`,
  `isCanonicalLPOptimal_iff_isIneqPrimalOptimal`: canonical linear program feasibility and
  optimality, bridged to `LinearProgramming.IsIneqPrimalFeasible` and
  `LinearProgramming.IsIneqPrimalOptimal`.
- `lpPenaltyNetwork`, `lpPenaltyNetwork_eval`, `lpPenaltyNetwork_eval_of_feasible`,
  `exists_penalty_exact_equivalence`, `exists_penalty_exact_equivalence_of_bddBelow`: explicit
  one-hidden-layer ReLU penalty network and exact penalty equivalence theorem via strong linear
  programming duality.
- `exampleLPMatrix`, `exampleLPRhs`, `exampleLPCost`, `exampleLPOpt`,
  `exampleLP_isCanonicalLPOptimal`, `exampleLP_penalty_exact_equivalence`: concrete coupled 2D
  linear program verifying exact penalty equivalence.
- `buck_region_bound`: Buck's upper bound on full-dimensional regions of a finite affine
  hyperplane arrangement in `EuclideanSpace ℝ (Fin d)`.
- `signPattern`, `card_signPattern_image_le`: sharp deletion--contraction upper bound on half-open
  sign patterns realized on an arbitrary convex subset of a finite-dimensional real vector space.
- `minPrefix`, `sum_choose_min_eq`, `ReLUNetwork.finrank_range_subjLayerMatrix_le`,
  `montufar_attained_bound_prev`, `montufar_attained_bound`, `montufar_piecewise_affine_partition`,
  `exampleActivationNet_montufar_bound`: Montúfar's upper bound on attained activation patterns and
  convex piecewise-affine partitions of feed-forward ReLU neural networks.

## Source correspondence

Formalizes `DRLProgramming.tex`:
- §1.2 (`eq:linearProgramming`, exact penalty network `f_α`): `IsCanonicalLPFeasible`,
  `IsCanonicalLPOptimal`, `lpPenaltyNetwork`, `lpPenaltyNetwork_eval`,
  `lpPenaltyNetwork_eval_of_feasible`, `exists_penalty_exact_equivalence`,
  `exists_penalty_exact_equivalence_of_bddBelow`.
- §5 (`lem:zaslavsky`): `buck_region_bound`.
- §1.1 (`eq:partition`) and §5 (`lem:counting`, `eq:Montufar`): `signPattern`,
  `card_signPattern_image_le`, `minPrefix`, `sum_choose_min_eq`, `montufar_attained_bound_prev`,
  `montufar_attained_bound`, `montufar_piecewise_affine_partition`.

## Formalization Notes

None.
-/

public section

open Matrix

namespace Papers.arxiv_2011_14895

/-! ### Canonical Linear Programming and Exact Penalty Deep ReLU Programs -/

/-- Feasibility for a canonical linear program: `0 ≤ x j` for all `j` and `(A *ᵥ x) i ≤ b i`
for all `i`. -/
def IsCanonicalLPFeasible {n n₀ : ℕ} (A : Matrix (Fin n) (Fin n₀) ℝ)
    (b : Fin n → ℝ) (x : Fin n₀ → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, (A *ᵥ x) i ≤ b i

/-- Definitional unfolding lemma for `IsCanonicalLPFeasible`. -/
theorem isCanonicalLPFeasible_def {n n₀ : ℕ} (A : Matrix (Fin n) (Fin n₀) ℝ)
    (b : Fin n → ℝ) (x : Fin n₀ → ℝ) :
    IsCanonicalLPFeasible A b x = ((∀ j, 0 ≤ x j) ∧ ∀ i, (A *ᵥ x) i ≤ b i) := by rfl

/-- Characterization of `IsCanonicalLPFeasible`. -/
@[simp, grind =]
theorem isCanonicalLPFeasible_iff {n n₀ : ℕ} (A : Matrix (Fin n) (Fin n₀) ℝ)
    (b : Fin n → ℝ) (x : Fin n₀ → ℝ) :
    IsCanonicalLPFeasible A b x ↔ (∀ j, 0 ≤ x j) ∧ ∀ i, (A *ᵥ x) i ≤ b i :=
  Iff.rfl

/-- Canonical LP feasibility `x ≥ 0, A x ≤ b` coincides with inequality-form primal feasibility
`(-A) x ≥ -b, x ≥ 0`. -/
theorem isCanonicalLPFeasible_iff_isIneqPrimalFeasible {n n₀ : ℕ}
    (A : Matrix (Fin n) (Fin n₀) ℝ) (b : Fin n → ℝ) (x : Fin n₀ → ℝ) :
    IsCanonicalLPFeasible A b x ↔ LinearProgramming.IsIneqPrimalFeasible (-A) (-b) x := by
  rw [isCanonicalLPFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff, and_comm]
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun i ↦ ?_
  simp only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff]

/-- Optimality for a canonical linear program: `x` is feasible and minimizes `c ⬝ᵥ x` over all
feasible vectors. -/
def IsCanonicalLPOptimal {n n₀ : ℕ} (A : Matrix (Fin n) (Fin n₀) ℝ)
    (b : Fin n → ℝ) (c x : Fin n₀ → ℝ) : Prop :=
  IsCanonicalLPFeasible A b x ∧ ∀ x', IsCanonicalLPFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x'

/-- Definitional unfolding lemma for `IsCanonicalLPOptimal`. -/
theorem isCanonicalLPOptimal_def {n n₀ : ℕ} (A : Matrix (Fin n) (Fin n₀) ℝ)
    (b : Fin n → ℝ) (c x : Fin n₀ → ℝ) :
    IsCanonicalLPOptimal A b c x =
      (IsCanonicalLPFeasible A b x ∧ ∀ x', IsCanonicalLPFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x') := by
  rfl

/-- Characterization of `IsCanonicalLPOptimal`. -/
@[simp, grind =]
theorem isCanonicalLPOptimal_iff {n n₀ : ℕ} (A : Matrix (Fin n) (Fin n₀) ℝ)
    (b : Fin n → ℝ) (c x : Fin n₀ → ℝ) :
    IsCanonicalLPOptimal A b c x ↔
      IsCanonicalLPFeasible A b x ∧ ∀ x', IsCanonicalLPFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x' :=
  Iff.rfl

/-- Canonical LP optimality coincides with inequality-form primal optimality for `(-A, -b, c)`. -/
theorem isCanonicalLPOptimal_iff_isIneqPrimalOptimal {n n₀ : ℕ}
    (A : Matrix (Fin n) (Fin n₀) ℝ) (b : Fin n → ℝ) (c x : Fin n₀ → ℝ) :
    IsCanonicalLPOptimal A b c x ↔ LinearProgramming.IsIneqPrimalOptimal (-A) (-b) c x := by
  rw [isCanonicalLPOptimal_iff, LinearProgramming.isIneqPrimalOptimal_iff]
  simp only [isCanonicalLPFeasible_iff_isIneqPrimalFeasible]

/-- One-hidden-layer ReLU neural network encoding the exact-penalty reformulation of a canonical
linear program `(A, b, c)` with penalty parameter `α`:
`f_α(x) = max ⟨c, x⟩ 0 - max ⟨-c, x⟩ 0 + α ∑_i max ((Ax)_i - b_i) 0 + α ∑_j max (-x_j) 0`. -/
def lpPenaltyNetwork {n n₀ : ℕ} (A : Matrix (Fin n) (Fin n₀) ℝ)
    (b : Fin n → ℝ) (c : Fin n₀ → ℝ) (α : ℝ) : ReLUNetwork ![n₀, 2 + n + n₀] where
  weight
    | ⟨0, _⟩ =>
      Fin.addCases
        (Fin.addCases (fun k r ↦ if k = 0 then c r else -c r) (fun i r ↦ A i r))
        (fun (j r : Fin n₀) ↦ if r = j then -1 else 0)
  bias
    | ⟨0, _⟩ =>
      Fin.addCases (Fin.addCases (fun _ ↦ 0) (fun i ↦ -b i)) (fun _ ↦ 0)
  outWeight :=
    Fin.addCases (Fin.addCases (fun k ↦ if k = 0 then 1 else -1) (fun _ ↦ α)) (fun _ ↦ α)
  outBias := 0

/-- Helper identity decomposing a real number into its positive and negative parts. -/
private theorem max_sub_max_neg (t : ℝ) : max t 0 - max (-t) 0 = t := by
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring

/-- Exact closed-form evaluation of `lpPenaltyNetwork A b c α`. -/
theorem lpPenaltyNetwork_eval {n n₀ : ℕ} (A : Matrix (Fin n) (Fin n₀) ℝ)
    (b : Fin n → ℝ) (c : Fin n₀ → ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n₀)) :
    (lpPenaltyNetwork A b c α).eval x =
      c ⬝ᵥ x.ofLp + α * (∑ i : Fin n, max ((A *ᵥ x.ofLp) i - b i) 0) +
        α * (∑ j : Fin n₀, max (-x.ofLp j) 0) := by
  let x' : EuclideanSpace ℝ (Fin (![n₀, 2 + n + n₀] 0)) := x
  let v0 : Fin (![n₀, 2 + n + n₀] (0 : Fin 1).castSucc) → ℝ := x.ofLp
  let W : Matrix (Fin (2 + n + n₀)) (Fin n₀) ℝ := (lpPenaltyNetwork A b c α).weight 0
  let B : Fin (2 + n + n₀) → ℝ := (lpPenaltyNetwork A b c α).bias 0
  let w : Fin (2 + n + n₀) → ℝ := (lpPenaltyNetwork A b c α).outWeight
  have h0out : (lpPenaltyNetwork A b c α).layerOut x' (0 : Fin 1).castSucc = v0 := by
    change (lpPenaltyNetwork A b c α).layerOut x' 0 = x'.ofLp
    exact ReLUNetwork.layerOut_zero _ _
  have hlayer : (lpPenaltyNetwork A b c α).layerOut x' (Fin.last 1) =
      fun k ↦ max (((lpPenaltyNetwork A b c α).weight 0 *ᵥ v0 +
        (lpPenaltyNetwork A b c α).bias 0) k) 0 := by
    change (lpPenaltyNetwork A b c α).layerOut x' (0 : Fin 1).succ = _
    rw [ReLUNetwork.layerOut_succ, h0out]
  have heval : (lpPenaltyNetwork A b c α).eval x =
      w ⬝ᵥ (fun k ↦ max ((W *ᵥ x.ofLp + B) k) 0) := by
    change (lpPenaltyNetwork A b c α).eval x' = _
    rw [ReLUNetwork.eval_def, hlayer]
    change w ⬝ᵥ (fun k ↦ max ((W *ᵥ x.ofLp + B) k) 0) + 0 = _
    rw [add_zero]
  rw [heval, dotProduct, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_two]
  have h0 :
      w (Fin.castAdd n₀ (Fin.castAdd n 0)) *
        max ((W *ᵥ x.ofLp + B) (Fin.castAdd n₀ (Fin.castAdd n 0))) 0 =
        max (c ⬝ᵥ x.ofLp) 0 := by
    simp [w, W, B, lpPenaltyNetwork, Matrix.mulVec, dotProduct]
  have h1 :
      w (Fin.castAdd n₀ (Fin.castAdd n 1)) *
        max ((W *ᵥ x.ofLp + B) (Fin.castAdd n₀ (Fin.castAdd n 1))) 0 =
        -max (-(c ⬝ᵥ x.ofLp)) 0 := by
    have hdot : (fun r ↦ -c r) ⬝ᵥ x.ofLp = -(c ⬝ᵥ x.ofLp) := by
      simp [dotProduct, Finset.sum_neg_distrib]
    simp [w, W, B, lpPenaltyNetwork, Matrix.mulVec, hdot]
  have h2 :
      (∑ i : Fin n,
        w (Fin.castAdd n₀ (Fin.natAdd 2 i)) *
          max ((W *ᵥ x.ofLp + B) (Fin.castAdd n₀ (Fin.natAdd 2 i))) 0) =
        α * ∑ i : Fin n, max ((A *ᵥ x.ofLp) i - b i) 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [w, W, B, lpPenaltyNetwork, Matrix.mulVec, sub_eq_add_neg]
  have h3 :
      (∑ j : Fin n₀,
        w (Fin.natAdd (2 + n) j) *
          max ((W *ᵥ x.ofLp + B) (Fin.natAdd (2 + n) j)) 0) =
        α * ∑ j : Fin n₀, max (-x.ofLp j) 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrow : (fun r : Fin n₀ ↦ if r = j then (-1 : ℝ) else 0) ⬝ᵥ x.ofLp = -x.ofLp j := by
      simp [dotProduct]
    simp [w, W, B, lpPenaltyNetwork, Matrix.mulVec, hrow]
  rw [h0, h1, h2, h3]
  have hlin := max_sub_max_neg (c ⬝ᵥ x.ofLp)
  linarith

/-- On any feasible point of the canonical LP, `lpPenaltyNetwork A b c α` agrees with the linear
objective `c ⬝ᵥ x`. -/
theorem lpPenaltyNetwork_eval_of_feasible {n n₀ : ℕ} (A : Matrix (Fin n) (Fin n₀) ℝ)
    (b : Fin n → ℝ) (c : Fin n₀ → ℝ) (α : ℝ) {x : EuclideanSpace ℝ (Fin n₀)}
    (hx : IsCanonicalLPFeasible A b x.ofLp) :
    (lpPenaltyNetwork A b c α).eval x = c ⬝ᵥ x.ofLp := by
  rw [lpPenaltyNetwork_eval]
  have h1 : ∑ i : Fin n, max ((A *ᵥ x.ofLp) i - b i) 0 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ max_eq_right (sub_nonpos.mpr (hx.2 i))
  have h2 : ∑ j : Fin n₀, max (-x.ofLp j) 0 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ max_eq_right (neg_nonpos.mpr (hx.1 j))
  rw [h1, h2]
  ring

/-- The penalty function realized by `lpPenaltyNetwork A b c α` belongs to the one-hidden-layer ReLU
network class `reluFunctionClass ![n₀, 2 + n + n₀]`. -/
theorem lpPenaltyNetwork_eval_mem_reluFunctionClass {n n₀ : ℕ} (A : Matrix (Fin n) (Fin n₀) ℝ)
    (b : Fin n → ℝ) (c : Fin n₀ → ℝ) (α : ℝ) :
    (lpPenaltyNetwork A b c α).eval ∈ reluFunctionClass ![n₀, 2 + n + n₀] :=
  (mem_reluFunctionClass_iff _).mpr ⟨lpPenaltyNetwork A b c α, rfl⟩

/-- Exact algebraic decomposition of the penalty excess
`(lpPenaltyNetwork A b c α).eval x - c ⬝ᵥ x*` using a dual multiplier `y*` with
`-(b ⬝ᵥ y*) = c ⬝ᵥ x*`. -/
private theorem lpPenaltyNetwork_eval_sub_eq {n n₀ : ℕ} (A : Matrix (Fin n) (Fin n₀) ℝ)
    (b : Fin n → ℝ) (c : Fin n₀ → ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n₀))
    (yStar : Fin n → ℝ) :
    (lpPenaltyNetwork A b c α).eval x + b ⬝ᵥ yStar =
      (∑ i : Fin n,
        (yStar i * max (b i - (A *ᵥ x.ofLp) i) 0 +
          (α - yStar i) * max ((A *ᵥ x.ofLp) i - b i) 0)) +
      (∑ j : Fin n₀,
        ((c j + (Aᵀ *ᵥ yStar) j) * max (x.ofLp j) 0 +
          (α - (c j + (Aᵀ *ᵥ yStar) j)) * max (-x.ofLp j) 0)) := by
  rw [lpPenaltyNetwork_eval]
  have hswap : (Aᵀ *ᵥ yStar) ⬝ᵥ x.ofLp = (A *ᵥ x.ofLp) ⬝ᵥ yStar := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  have hsum1 :
      ∑ i : Fin n,
        (yStar i * max (b i - (A *ᵥ x.ofLp) i) 0 +
          (α - yStar i) * max ((A *ᵥ x.ofLp) i - b i) 0) =
      b ⬝ᵥ yStar - (A *ᵥ x.ofLp) ⬝ᵥ yStar +
        α * ∑ i : Fin n, max ((A *ᵥ x.ofLp) i - b i) 0 := by
    have hpt : ∀ i : Fin n,
        yStar i * max (b i - (A *ᵥ x.ofLp) i) 0 +
          (α - yStar i) * max ((A *ᵥ x.ofLp) i - b i) 0 =
        b i * yStar i - (A *ᵥ x.ofLp) i * yStar i + α * max ((A *ᵥ x.ofLp) i - b i) 0 := by
      intro i
      have hm := max_sub_max_neg (b i - (A *ᵥ x.ofLp) i)
      have hneg : -(b i - (A *ᵥ x.ofLp) i) = (A *ᵥ x.ofLp) i - b i := by ring
      rw [hneg] at hm
      linear_combination yStar i * hm
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, dotProduct]
  have hsum2 :
      ∑ j : Fin n₀,
        ((c j + (Aᵀ *ᵥ yStar) j) * max (x.ofLp j) 0 +
          (α - (c j + (Aᵀ *ᵥ yStar) j)) * max (-x.ofLp j) 0) =
      c ⬝ᵥ x.ofLp + (Aᵀ *ᵥ yStar) ⬝ᵥ x.ofLp + α * ∑ j : Fin n₀, max (-x.ofLp j) 0 := by
    have hpt : ∀ j : Fin n₀,
        (c j + (Aᵀ *ᵥ yStar) j) * max (x.ofLp j) 0 +
          (α - (c j + (Aᵀ *ᵥ yStar) j)) * max (-x.ofLp j) 0 =
        c j * x.ofLp j + (Aᵀ *ᵥ yStar) j * x.ofLp j + α * max (-x.ofLp j) 0 := by
      intro j
      have hm := max_sub_max_neg (x.ofLp j)
      linear_combination (c j + (Aᵀ *ᵥ yStar) j) * hm
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct]
  rw [hsum1, hsum2, hswap]
  ring

/-- **Exact Penalty Equivalence Theorem**: whenever a canonical linear program `(A, b, c)` admits
an optimal solution `xStar`, there exists `α₀ > 0` such that for all `α > α₀`, the global
minimizers of the one-hidden-layer ReLU network `lpPenaltyNetwork A b c α` are precisely the
canonical LP optimal solutions and its global minimum value equals `c ⬝ᵥ xStar`. -/
theorem exists_penalty_exact_equivalence {n n₀ : ℕ} (A : Matrix (Fin n) (Fin n₀) ℝ)
    (b : Fin n → ℝ) (c xStar : Fin n₀ → ℝ) (hxStar : IsCanonicalLPOptimal A b c xStar) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, α₀ < α →
      (∀ x : EuclideanSpace ℝ (Fin n₀),
        (∀ x' : EuclideanSpace ℝ (Fin n₀),
          (lpPenaltyNetwork A b c α).eval x ≤ (lpPenaltyNetwork A b c α).eval x') ↔
          IsCanonicalLPOptimal A b c x.ofLp) ∧
      IsLeast (Set.range (lpPenaltyNetwork A b c α).eval) (c ⬝ᵥ xStar) ∧
      (⨅ x : EuclideanSpace ℝ (Fin n₀), (lpPenaltyNetwork A b c α).eval x) = c ⬝ᵥ xStar := by
  have hxIneq : LinearProgramming.IsIneqPrimalOptimal (-A) (-b) c xStar :=
    (isCanonicalLPOptimal_iff_isIneqPrimalOptimal A b c xStar).mp hxStar
  obtain ⟨yStar, hyOpt, hEq⟩ :=
    LinearProgramming.exists_isIneqDualOptimal_of_isIneqPrimalOptimal hxIneq
  have hy0 : ∀ i : Fin n, 0 ≤ yStar i := hyOpt.isIneqDualFeasible.nonneg
  have hs0 : ∀ j : Fin n₀, 0 ≤ c j + (Aᵀ *ᵥ yStar) j := by
    intro j
    have hj := hyOpt.isIneqDualFeasible.le j
    rw [Matrix.transpose_neg, Matrix.neg_mulVec, Pi.neg_apply] at hj
    linarith
  have hby : -(b ⬝ᵥ yStar) = c ⬝ᵥ xStar := by
    simpa [neg_dotProduct] using hEq
  let α₀ : ℝ := 1 + (∑ i : Fin n, yStar i) + (∑ j : Fin n₀, (c j + (Aᵀ *ᵥ yStar) j))
  have hα₀_pos : 0 < α₀ := by
    have h1 : 0 ≤ ∑ i : Fin n, yStar i := Finset.sum_nonneg fun i _ ↦ hy0 i
    have h2 : 0 ≤ ∑ j : Fin n₀, (c j + (Aᵀ *ᵥ yStar) j) := Finset.sum_nonneg fun j _ ↦ hs0 j
    linarith
  refine ⟨α₀, hα₀_pos, fun α hα ↦ ?_⟩
  have hαy : ∀ i : Fin n, 0 < α - yStar i := by
    intro i
    have hle : yStar i ≤ ∑ i' : Fin n, yStar i' :=
      Finset.single_le_sum (fun i' _ ↦ hy0 i') (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ j : Fin n₀, (c j + (Aᵀ *ᵥ yStar) j) := Finset.sum_nonneg fun j _ ↦ hs0 j
    linarith
  have hαs : ∀ j : Fin n₀, 0 < α - (c j + (Aᵀ *ᵥ yStar) j) := by
    intro j
    have hle : c j + (Aᵀ *ᵥ yStar) j ≤ ∑ j' : Fin n₀, (c j' + (Aᵀ *ᵥ yStar) j') :=
      Finset.single_le_sum (fun j' _ ↦ hs0 j') (Finset.mem_univ j)
    have h1 : 0 ≤ ∑ i : Fin n, yStar i := Finset.sum_nonneg fun i _ ↦ hy0 i
    linarith
  have hterm1 : ∀ (x : EuclideanSpace ℝ (Fin n₀)) (i : Fin n),
      0 ≤ yStar i * max (b i - (A *ᵥ x.ofLp) i) 0 +
        (α - yStar i) * max ((A *ᵥ x.ofLp) i - b i) 0 := fun x i ↦
    add_nonneg (mul_nonneg (hy0 i) (le_max_right _ _))
      (mul_nonneg (hαy i).le (le_max_right _ _))
  have hterm2 : ∀ (x : EuclideanSpace ℝ (Fin n₀)) (j : Fin n₀),
      0 ≤ (c j + (Aᵀ *ᵥ yStar) j) * max (x.ofLp j) 0 +
        (α - (c j + (Aᵀ *ᵥ yStar) j)) * max (-x.ofLp j) 0 := fun x j ↦
    add_nonneg (mul_nonneg (hs0 j) (le_max_right _ _))
      (mul_nonneg (hαs j).le (le_max_right _ _))
  have hlb : ∀ x : EuclideanSpace ℝ (Fin n₀), c ⬝ᵥ xStar ≤ (lpPenaltyNetwork A b c α).eval x := by
    intro x
    have hdecomp := lpPenaltyNetwork_eval_sub_eq A b c α x yStar
    have hnonneg : 0 ≤ (lpPenaltyNetwork A b c α).eval x + b ⬝ᵥ yStar := by
      rw [hdecomp]
      exact add_nonneg (Finset.sum_nonneg fun i _ ↦ hterm1 x i)
        (Finset.sum_nonneg fun j _ ↦ hterm2 x j)
    linarith
  have hvalStar : (lpPenaltyNetwork A b c α).eval (WithLp.toLp 2 xStar) = c ⬝ᵥ xStar :=
    lpPenaltyNetwork_eval_of_feasible A b c α hxStar.1
  have hleast : IsLeast (Set.range (lpPenaltyNetwork A b c α).eval) (c ⬝ᵥ xStar) :=
    ⟨⟨WithLp.toLp 2 xStar, hvalStar⟩, by rintro _ ⟨x, rfl⟩; exact hlb x⟩
  refine ⟨fun x ↦ ⟨fun hmin ↦ ?_, fun hxOpt x' ↦ ?_⟩, hleast, hleast.csInf_eq⟩
  · have heq : (lpPenaltyNetwork A b c α).eval x = c ⬝ᵥ xStar :=
      le_antisymm ((hmin (WithLp.toLp 2 xStar)).trans_eq hvalStar) (hlb x)
    have hzero : (lpPenaltyNetwork A b c α).eval x + b ⬝ᵥ yStar = 0 := by linarith
    rw [lpPenaltyNetwork_eval_sub_eq A b c α x yStar] at hzero
    have hsums := (add_eq_zero_iff_of_nonneg
      (Finset.sum_nonneg fun i _ ↦ hterm1 x i)
      (Finset.sum_nonneg fun j _ ↦ hterm2 x j)).mp hzero
    have hfeas : IsCanonicalLPFeasible A b x.ofLp := by
      refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · have hj0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j' _ ↦ hterm2 x j')).mp hsums.2 j (Finset.mem_univ j)
        have hpart := (add_eq_zero_iff_of_nonneg
          (mul_nonneg (hs0 j) (le_max_right _ _))
          (mul_nonneg (hαs j).le (le_max_right _ _))).mp hj0
        have hmax0 : max (-x.ofLp j) 0 = 0 :=
          (mul_eq_zero.mp hpart.2).resolve_left (hαs j).ne'
        have hle : -x.ofLp j ≤ 0 := max_eq_right_iff.mp hmax0
        linarith
      · have hi0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i' _ ↦ hterm1 x i')).mp hsums.1 i (Finset.mem_univ i)
        have hpart := (add_eq_zero_iff_of_nonneg
          (mul_nonneg (hy0 i) (le_max_right _ _))
          (mul_nonneg (hαy i).le (le_max_right _ _))).mp hi0
        have hmax0 : max ((A *ᵥ x.ofLp) i - b i) 0 = 0 :=
          (mul_eq_zero.mp hpart.2).resolve_left (hαy i).ne'
        have hle : (A *ᵥ x.ofLp) i - b i ≤ 0 := max_eq_right_iff.mp hmax0
        linarith
    refine ⟨hfeas, fun x' hx' ↦ ?_⟩
    have hcx : c ⬝ᵥ x.ofLp = c ⬝ᵥ xStar := by
      rw [← lpPenaltyNetwork_eval_of_feasible A b c α hfeas, heq]
    rw [hcx]
    exact hxStar.2 x' hx'
  · have hcx : c ⬝ᵥ x.ofLp = c ⬝ᵥ xStar :=
      le_antisymm (hxOpt.2 xStar hxStar.1) (hxStar.2 x.ofLp hxOpt.1)
    rw [lpPenaltyNetwork_eval_of_feasible A b c α hxOpt.1, hcx]
    exact hlb x'

/-- **Exact Penalty Equivalence from Feasibility and Boundedness Below**: if a canonical LP is
feasible and its objective is bounded below on the feasible set, then it attains an optimum `xStar`
and admits an exact penalty threshold `α₀ > 0` for `lpPenaltyNetwork A b c α`. -/
theorem exists_penalty_exact_equivalence_of_bddBelow {n n₀ : ℕ}
    (A : Matrix (Fin n) (Fin n₀) ℝ) (b : Fin n → ℝ) (c : Fin n₀ → ℝ)
    (hfeas : ∃ x, IsCanonicalLPFeasible A b x)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | IsCanonicalLPFeasible A b x})) :
    ∃ (xStar : Fin n₀ → ℝ) (α₀ : ℝ),
      IsCanonicalLPOptimal A b c xStar ∧ 0 < α₀ ∧ ∀ α : ℝ, α₀ < α →
        (∀ x : EuclideanSpace ℝ (Fin n₀),
          (∀ x' : EuclideanSpace ℝ (Fin n₀),
            (lpPenaltyNetwork A b c α).eval x ≤ (lpPenaltyNetwork A b c α).eval x') ↔
            IsCanonicalLPOptimal A b c x.ofLp) ∧
        (⨅ x : EuclideanSpace ℝ (Fin n₀), (lpPenaltyNetwork A b c α).eval x) = c ⬝ᵥ xStar ∧
        c ⬝ᵥ xStar = sInf ((c ⬝ᵥ ·) '' {x | IsCanonicalLPFeasible A b x}) := by
  have hfeas' : ∃ x, LinearProgramming.IsIneqPrimalFeasible (-A) (-b) x := by
    obtain ⟨x, hx⟩ := hfeas
    exact ⟨x, (isCanonicalLPFeasible_iff_isIneqPrimalFeasible A b x).mp hx⟩
  have hset : {x | LinearProgramming.IsIneqPrimalFeasible (-A) (-b) x} =
      {x | IsCanonicalLPFeasible A b x} := by
    ext x
    exact (isCanonicalLPFeasible_iff_isIneqPrimalFeasible A b x).symm
  have hbdd' :
      BddBelow ((c ⬝ᵥ ·) '' {x | LinearProgramming.IsIneqPrimalFeasible (-A) (-b) x}) := by
    rwa [hset]
  obtain ⟨xStar, _, hxOpt', _, _⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hfeas' hbdd'
  have hxOpt : IsCanonicalLPOptimal A b c xStar :=
    (isCanonicalLPOptimal_iff_isIneqPrimalOptimal A b c xStar).mpr hxOpt'
  obtain ⟨α₀, hα₀, hpen⟩ := exists_penalty_exact_equivalence A b c xStar hxOpt
  have hsInf : c ⬝ᵥ xStar = sInf ((c ⬝ᵥ ·) '' {x | IsCanonicalLPFeasible A b x}) := by
    rw [← hset]
    exact hxOpt'.dotProduct_eq_sInf
  exact ⟨xStar, α₀, hxOpt, hα₀, fun α hα ↦ ⟨(hpen α hα).1, (hpen α hα).2.2, hsInf⟩⟩

/-! ### Coupled 2D Linear Program Witness -/

/-- Constraint matrix for the coupled 2D LP witness: `x₀ + x₁ ≤ 4`, `x₀ + 2 x₁ ≤ 6`. -/
def exampleLPMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1; 1, 2]

/-- Right-hand side vector `![4, 6]` for the coupled 2D LP witness. -/
def exampleLPRhs : Fin 2 → ℝ :=
  ![4, 6]

/-- Objective vector `![-2, -3]` for the coupled 2D LP witness. -/
def exampleLPCost : Fin 2 → ℝ :=
  ![-2, -3]

/-- Unique optimal vertex `![2, 2]` of the coupled 2D LP witness. -/
def exampleLPOpt : Fin 2 → ℝ :=
  ![2, 2]

/-- The point `![2, 2]` is optimal for the coupled 2D LP witness, with objective value `-10`. -/
theorem exampleLP_isCanonicalLPOptimal :
    IsCanonicalLPOptimal exampleLPMatrix exampleLPRhs exampleLPCost exampleLPOpt := by
  refine ⟨⟨fun j ↦ ?_, fun i ↦ ?_⟩, fun x' hx' ↦ ?_⟩
  · fin_cases j <;> norm_num [exampleLPOpt]
  · fin_cases i <;>
      norm_num [exampleLPMatrix, exampleLPRhs, exampleLPOpt, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  · have h0 := hx'.2 0
    have h1 := hx'.2 1
    simp only [exampleLPMatrix, exampleLPRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    simp only [exampleLPCost, exampleLPOpt, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- Negative feasibility witness: `![3, 2]` violates both linear inequalities of the 2D LP. -/
theorem exampleLP_not_feasible_witness :
    ¬ IsCanonicalLPFeasible exampleLPMatrix exampleLPRhs ![3, 2] := by
  intro h
  have h0 := h.2 0
  norm_num [exampleLPMatrix, exampleLPRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0

/-- Negative optimality witness: `![4, 0]` is feasible for the 2D LP but strictly suboptimal. -/
theorem exampleLP_not_optimal_witness :
    IsCanonicalLPFeasible exampleLPMatrix exampleLPRhs ![4, 0] ∧
      ¬ IsCanonicalLPOptimal exampleLPMatrix exampleLPRhs exampleLPCost ![4, 0] := by
  refine ⟨⟨fun j ↦ ?_, fun i ↦ ?_⟩, fun h ↦ ?_⟩
  · fin_cases j <;> norm_num
  · fin_cases i <;>
      norm_num [exampleLPMatrix, exampleLPRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have hle := h.2 exampleLPOpt exampleLP_isCanonicalLPOptimal.1
    norm_num [exampleLPCost, exampleLPOpt, dotProduct, Fin.sum_univ_two] at hle

/-- Exact penalty equivalence instantiated on the coupled 2D LP witness: for all `α > α₀`,
`![2, 2]` is a global minimizer with minimum value `-10`, while neither the infeasible point
`![3, 2]` nor the suboptimal feasible point `![4, 0]` is a global minimizer. -/
theorem exampleLP_penalty_exact_equivalence :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, α₀ < α →
      (∀ x', (lpPenaltyNetwork exampleLPMatrix exampleLPRhs exampleLPCost α).eval
          (WithLp.toLp 2 exampleLPOpt) ≤
        (lpPenaltyNetwork exampleLPMatrix exampleLPRhs exampleLPCost α).eval x') ∧
      ¬ (∀ x', (lpPenaltyNetwork exampleLPMatrix exampleLPRhs exampleLPCost α).eval
          (WithLp.toLp 2 ![3, 2]) ≤
        (lpPenaltyNetwork exampleLPMatrix exampleLPRhs exampleLPCost α).eval x') ∧
      ¬ (∀ x', (lpPenaltyNetwork exampleLPMatrix exampleLPRhs exampleLPCost α).eval
          (WithLp.toLp 2 ![4, 0]) ≤
        (lpPenaltyNetwork exampleLPMatrix exampleLPRhs exampleLPCost α).eval x') ∧
      (⨅ x : EuclideanSpace ℝ (Fin 2),
        (lpPenaltyNetwork exampleLPMatrix exampleLPRhs exampleLPCost α).eval x) = -10 := by
  obtain ⟨α₀, hα₀, hpen⟩ := exists_penalty_exact_equivalence exampleLPMatrix exampleLPRhs
    exampleLPCost exampleLPOpt exampleLP_isCanonicalLPOptimal
  have hval : exampleLPCost ⬝ᵥ exampleLPOpt = -10 := by
    norm_num [exampleLPCost, exampleLPOpt, dotProduct, Fin.sum_univ_two]
  refine ⟨α₀, hα₀, fun α hα ↦ ?_⟩
  obtain ⟨hiff, _, hinf⟩ := hpen α hα
  refine ⟨(hiff (WithLp.toLp 2 exampleLPOpt)).mpr exampleLP_isCanonicalLPOptimal,
    fun h ↦ exampleLP_not_feasible_witness ((hiff (WithLp.toLp 2 ![3, 2])).mp h).1,
    fun h ↦ exampleLP_not_optimal_witness.2 ((hiff (WithLp.toLp 2 ![4, 0])).mp h),
    hinf.trans hval⟩

/-! ### Buck's Hyperplane Arrangement Region Bound -/

/-- **Buck's region bound** on `EuclideanSpace ℝ (Fin d)`: `N` affine hyperplanes cut `ℝ^d` into
at most `∑_{j = 0}^d \binom{N}{j}` full-dimensional regions. -/
theorem buck_region_bound {d N : ℕ}
    (A : Fin N → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ) :
    Fintype.card (HyperplaneArrangement.FaceOfDim A d) ≤
      ∑ j ∈ Finset.range (d + 1), N.choose j := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hN : @Fintype.card (Fin N) (Fintype.ofFinite (Fin N)) = N := by
    rw [Subsingleton.elim (Fintype.ofFinite (Fin N)) inferInstance, Fintype.card_fin]
  have h := HyperplaneArrangement.card_faceOfDim_top_le A
  simpa only [hd, hN] using h

/-! ### Half-Open Sign Patterns on Convex Sets -/

/-- Half-open sign pattern of `x : V` relative to a finite family of affine functionals
`x ↦ (A i).1 x + (A i).2`, recording `true` iff `0 < (A i).1 x + (A i).2`. -/
noncomputable def signPattern {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    (A : Fin N → (V →ₗ[ℝ] ℝ) × ℝ) (x : V) : Fin N → Bool :=
  fun i ↦ decide (0 < (A i).1 x + (A i).2)

/-- Definitional unfolding lemma for `signPattern`. -/
theorem signPattern_def {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    (A : Fin N → (V →ₗ[ℝ] ℝ) × ℝ) (x : V) :
    signPattern A x = fun i ↦ decide (0 < (A i).1 x + (A i).2) := by rfl

/-- Coordinatewise unfolding lemma for `signPattern`. -/
@[simp, grind =]
theorem signPattern_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    (A : Fin N → (V →ₗ[ℝ] ℝ) × ℝ) (x : V) (i : Fin N) :
    signPattern A x i = decide (0 < (A i).1 x + (A i).2) := by rfl

/-- Coordinate `i` of `signPattern A x` is `true` iff `(A i).1 x + (A i).2 > 0`. -/
theorem signPattern_eq_true_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    (A : Fin N → (V →ₗ[ℝ] ℝ) × ℝ) (x : V) (i : Fin N) :
    signPattern A x i = true ↔ 0 < (A i).1 x + (A i).2 := by
  simp [signPattern]

/-- Coordinate `i` of `signPattern A x` is `false` iff `(A i).1 x + (A i).2 ≤ 0`. -/
theorem signPattern_eq_false_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    (A : Fin N → (V →ₗ[ℝ] ℝ) × ℝ) (x : V) (i : Fin N) :
    signPattern A x i = false ↔ (A i).1 x + (A i).2 ≤ 0 := by
  simp [signPattern]

/-- Helper Pascal recurrence for Buck's binomial sum. -/
private theorem choose_sum_recurrence (N d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), N.choose j + ∑ j ∈ Finset.range d, N.choose j =
      ∑ j ∈ Finset.range (d + 1), (N + 1).choose j := by
  cases d with
  | zero => simp
  | succ d =>
    rw [Finset.sum_range_succ' (fun j ↦ (N + 1).choose j) (d + 1), Nat.choose_zero_right,
      Finset.sum_range_succ' (fun j ↦ N.choose j) (d + 1), Nat.choose_zero_right]
    simp_rw [Nat.choose_succ_succ]
    rw [Finset.sum_add_distrib]
    ring

/-- The kernel of any nonzero linear functional on a finite-dimensional real vector space has
codimension `1`. -/
private theorem finrank_ker_eq_pred {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    Module.finrank ℝ (LinearMap.ker f) + 1 = Module.finrank ℝ V := by
  obtain ⟨v, hv⟩ : ∃ v : V, f v ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.ext h)
  have htop : LinearMap.range f = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦
    ⟨(r / f v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [htop, finrank_top, Module.finrank_self] at hrn
  omega

/-- Affine combination identity for a pair `(f, c) : (V →ₗ[ℝ] ℝ) × ℝ`. -/
private theorem affine_pair_combo {V : Type*} [AddCommGroup V] [Module ℝ V]
    (h : (V →ₗ[ℝ] ℝ) × ℝ) {a b : ℝ} (hab : a + b = 1) (x y : V) :
    h.1 (a • x + b • y) + h.2 = a * (h.1 x + h.2) + b * (h.1 y + h.2) := by
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linear_combination h.2 * hab.symm

/-- Inductive deletion--contraction upper bound on half-open sign patterns over a convex set `K`
in a `d`-dimensional real vector space `V`. -/
private theorem card_signPattern_image_le_aux :
    ∀ (d N : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = d → ∀ (A : Fin N → (V →ₗ[ℝ] ℝ) × ℝ) (K : Set V),
        Convex ℝ K → (signPattern A '' K).ncard ≤ ∑ j ∈ Finset.range (d + 1), N.choose j
  | d, 0, V, _, _, _, _, A, K, _ => by
    have hcard : (signPattern A '' K).ncard ≤ 1 := by
      calc (signPattern A '' K).ncard
        _ ≤ (Set.univ : Set (Fin 0 → Bool)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
        _ = Fintype.card (Fin 0 → Bool) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        _ = 1 := by simp
    calc (signPattern A '' K).ncard
      _ ≤ 1 := hcard
      _ = ∑ j ∈ Finset.range 1, (0 : ℕ).choose j := by simp
      _ ≤ ∑ j ∈ Finset.range (d + 1), (0 : ℕ).choose j :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  | 0, N + 1, V, _, _, _, hd, A, K, _ => by
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd
    have himg : (signPattern A '' K).Subsingleton := by
      rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
      rw [Subsingleton.elim x y]
    calc (signPattern A '' K).ncard
      _ ≤ 1 := (Set.ncard_le_one_iff (hs := Set.toFinite _)).mpr fun ha hb ↦ himg ha hb
      _ = ∑ j ∈ Finset.range (0 + 1), (N + 1).choose j := by simp
  | d + 1, N + 1, V, _, _, _, hd, A, K, hK => by
    classical
    let A' : Fin N → (V →ₗ[ℝ] ℝ) × ℝ := Fin.init A
    let hLast : (V →ₗ[ℝ] ℝ) × ℝ := A (Fin.last N)
    let S : Finset (Fin (N + 1) → Bool) := (signPattern A '' K).toFinset
    let S' : Finset (Fin N → Bool) := (signPattern A' '' K).toFinset
    have hinit : ∀ x : V, Fin.init (signPattern A x) = signPattern A' x := fun x ↦ by
      funext i
      rfl
    have hmaps : ∀ b ∈ S, Fin.init b ∈ S' := by
      intro b hb
      rw [Set.mem_toFinset] at hb ⊢
      obtain ⟨x, hxK, rfl⟩ := hb
      exact ⟨x, hxK, hinit x⟩
    let splitS' : Finset (Fin N → Bool) :=
      S'.filter fun b' ↦ Fin.snoc b' false ∈ S ∧ Fin.snoc b' true ∈ S
    have hfib : S.card = ∑ b' ∈ S', (S.filter fun b ↦ Fin.init b = b').card := by
      rw [Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (g := Fin.init) hmaps]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hper : ∀ b' ∈ S',
        (S.filter fun b ↦ Fin.init b = b').card ≤ 1 + if b' ∈ splitS' then 1 else 0 := by
      intro b' hb'
      by_cases hsp : b' ∈ splitS'
      · simp only [hsp, ↓reduceIte]
        have hsub : (S.filter fun b ↦ Fin.init b = b') ⊆
            ({Fin.snoc b' false, Fin.snoc b' true} : Finset (Fin (N + 1) → Bool)) := by
          intro b hb
          have hbi : Fin.init b = b' := (Finset.mem_filter.mp hb).2
          have hsn : Fin.snoc b' (b (Fin.last N)) = b := by
            rw [← hbi]
            exact Fin.snoc_init_self b
          cases hlast : b (Fin.last N)
          · rw [hlast] at hsn
            exact Finset.mem_insert.mpr (Or.inl hsn.symm)
          · rw [hlast] at hsn
            exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hsn.symm)
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · simp only [hsp, ↓reduceIte, add_zero]
        have hnot : ¬ (Fin.snoc b' false ∈ S ∧ Fin.snoc b' true ∈ S) := fun h ↦
          hsp (Finset.mem_filter.mpr ⟨hb', h⟩)
        rw [not_and_or] at hnot
        rcases hnot with hnf | hnt
        · have hsub : (S.filter fun b ↦ Fin.init b = b') ⊆ {Fin.snoc b' true} := by
            intro b hb
            rcases Finset.mem_filter.mp hb with ⟨hbS, hbi⟩
            have hsn : Fin.snoc b' (b (Fin.last N)) = b := by
              rw [← hbi]
              exact Fin.snoc_init_self b
            cases hlast : b (Fin.last N)
            · rw [hlast] at hsn
              exact (hnf (hsn ▸ hbS)).elim
            · rw [hlast] at hsn
              exact Finset.mem_singleton.mpr hsn.symm
          exact (Finset.card_le_card hsub).trans (by simp)
        · have hsub : (S.filter fun b ↦ Fin.init b = b') ⊆ {Fin.snoc b' false} := by
            intro b hb
            rcases Finset.mem_filter.mp hb with ⟨hbS, hbi⟩
            have hsn : Fin.snoc b' (b (Fin.last N)) = b := by
              rw [← hbi]
              exact Fin.snoc_init_self b
            cases hlast : b (Fin.last N)
            · rw [hlast] at hsn
              exact Finset.mem_singleton.mpr hsn.symm
            · rw [hlast] at hsn
              exact (hnt (hsn ▸ hbS)).elim
          exact (Finset.card_le_card hsub).trans (by simp)
    have hcard_le : S.card ≤ S'.card + splitS'.card := by
      rw [hfib]
      calc ∑ b' ∈ S', (S.filter fun b ↦ Fin.init b = b').card
        _ ≤ ∑ b' ∈ S', (1 + if b' ∈ splitS' then 1 else 0) := Finset.sum_le_sum hper
        _ = (∑ _ ∈ S', 1) + ∑ b' ∈ S', if b' ∈ splitS' then 1 else 0 := Finset.sum_add_distrib
        _ = S'.card + splitS'.card := by
            have hsub : splitS' ⊆ S' := Finset.filter_subset _ _
            simp [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
    have hsplit_le : splitS'.card ≤ ∑ j ∈ Finset.range (d + 1), N.choose j := by
      by_cases hne : splitS'.Nonempty
      · have hzero_pt : ∀ b' ∈ splitS',
            ∃ x₀ ∈ K, signPattern A' x₀ = b' ∧ hLast.1 x₀ + hLast.2 = 0 := by
          intro b' hb'
          have hboth := (Finset.mem_filter.mp hb').2
          simp only [S, Set.mem_toFinset] at hboth
          obtain ⟨⟨x₁, hx₁K, hx₁⟩, ⟨x₂, hx₂K, hx₂⟩⟩ := hboth
          have h1' : signPattern A' x₁ = b' := by
            rw [← hinit x₁, hx₁, Fin.init_snoc]
          have h2' : signPattern A' x₂ = b' := by
            rw [← hinit x₂, hx₂, Fin.init_snoc]
          have hv₁ : hLast.1 x₁ + hLast.2 ≤ 0 := by
            have hl : signPattern A x₁ (Fin.last N) = false := by
              rw [hx₁, Fin.snoc_last]
            exact (signPattern_eq_false_iff A x₁ (Fin.last N)).mp hl
          have hv₂ : 0 < hLast.1 x₂ + hLast.2 := by
            have hl : signPattern A x₂ (Fin.last N) = true := by
              rw [hx₂, Fin.snoc_last]
            exact (signPattern_eq_true_iff A x₂ (Fin.last N)).mp hl
          set v₁ : ℝ := hLast.1 x₁ + hLast.2
          set v₂ : ℝ := hLast.1 x₂ + hLast.2
          have hden : 0 < v₂ - v₁ := by linarith
          let s : ℝ := v₂ / (v₂ - v₁)
          let t : ℝ := (-v₁) / (v₂ - v₁)
          have hs_pos : 0 < s := div_pos hv₂ hden
          have ht_nonneg : 0 ≤ t := div_nonneg (by linarith) hden.le
          have hst : s + t = 1 := by
            dsimp only [s, t]
            rw [← add_div, sub_eq_add_neg]
            exact div_self hden.ne'
          refine ⟨s • x₁ + t • x₂, hK hx₁K hx₂K hs_pos.le ht_nonneg hst, ?_, ?_⟩
          · funext i
            have hi1 : signPattern A' x₁ i = b' i := congrFun h1' i
            have hi2 : signPattern A' x₂ i = b' i := congrFun h2' i
            have hcombo := affine_pair_combo (A' i) hst x₁ x₂
            cases hbi : b' i
            · rw [hbi] at hi1 hi2
              have hu1 := (signPattern_eq_false_iff A' x₁ i).mp hi1
              have hu2 := (signPattern_eq_false_iff A' x₂ i).mp hi2
              exact (signPattern_eq_false_iff A' _ i).mpr (by rw [hcombo]; nlinarith)
            · rw [hbi] at hi1 hi2
              have hu1 := (signPattern_eq_true_iff A' x₁ i).mp hi1
              have hu2 := (signPattern_eq_true_iff A' x₂ i).mp hi2
              exact (signPattern_eq_true_iff A' _ i).mpr (by rw [hcombo]; nlinarith)
          · rw [affine_pair_combo hLast hst x₁ x₂]
            change s * v₁ + t * v₂ = 0
            dsimp only [s, t]
            field_simp [hden.ne']
            ring
        obtain ⟨b₀, hb₀⟩ := hne
        have hboth₀ := (Finset.mem_filter.mp hb₀).2
        simp only [S, Set.mem_toFinset] at hboth₀
        obtain ⟨⟨x₁, _, hx₁⟩, ⟨x₂, _, hx₂⟩⟩ := hboth₀
        have hv₁ : hLast.1 x₁ + hLast.2 ≤ 0 :=
          (signPattern_eq_false_iff A x₁ (Fin.last N)).mp (by rw [hx₁, Fin.snoc_last])
        have hv₂ : 0 < hLast.1 x₂ + hLast.2 :=
          (signPattern_eq_true_iff A x₂ (Fin.last N)).mp (by rw [hx₂, Fin.snoc_last])
        have hfne : hLast.1 ≠ 0 := by
          intro hf0
          rw [hf0, LinearMap.zero_apply] at hv₁ hv₂
          linarith
        have hker_dim : Module.finrank ℝ (LinearMap.ker hLast.1) = d := by
          have := finrank_ker_eq_pred hfne
          omega
        obtain ⟨xStar, hxStarK, _, hxStar0⟩ := hzero_pt b₀ hb₀
        let K' : Set (LinearMap.ker hLast.1) := {v | xStar + v.1 ∈ K}
        have hK' : Convex ℝ K' := by
          intro v₁ hv₁ v₂ hv₂ a b ha hb hab
          rw [Set.mem_ofPred_eq] at hv₁ hv₂ ⊢
          have hEq : xStar + (a • v₁ + b • v₂).1 = a • (xStar + v₁.1) + b • (xStar + v₂.1) := by
            simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add]
            calc xStar + (a • v₁.1 + b • v₂.1)
              _ = (1 : ℝ) • xStar + (a • v₁.1 + b • v₂.1) := by rw [one_smul]
              _ = (a + b) • xStar + (a • v₁.1 + b • v₂.1) := by rw [hab]
              _ = a • xStar + b • xStar + (a • v₁.1 + b • v₂.1) := by rw [add_smul]
              _ = a • xStar + a • v₁.1 + (b • xStar + b • v₂.1) := by abel
          rw [hEq]
          exact hK hv₁ hv₂ ha hb hab
        let B : Fin N → (LinearMap.ker hLast.1 →ₗ[ℝ] ℝ) × ℝ :=
          fun i ↦ ((A' i).1.comp (LinearMap.ker hLast.1).subtype, (A' i).1 xStar + (A' i).2)
        have hB : ∀ v : LinearMap.ker hLast.1, signPattern B v = signPattern A' (xStar + v.1) := by
          intro v
          funext i
          simp only [signPattern_apply, B, LinearMap.comp_apply, Submodule.coe_subtype, map_add]
          ring_nf
        have hsub : (↑splitS' : Set (Fin N → Bool)) ⊆ signPattern B '' K' := by
          intro b' hb'
          obtain ⟨x₀, hx₀K, hx₀pat, hx₀0⟩ := hzero_pt b' hb'
          have hmem : x₀ - xStar ∈ LinearMap.ker hLast.1 := by
            rw [LinearMap.mem_ker, map_sub]
            linarith
          refine ⟨⟨x₀ - xStar, hmem⟩, ?_, ?_⟩
          · rw [Set.mem_ofPred_eq]
            simpa [add_sub_cancel] using hx₀K
          · rw [hB]
            simpa [add_sub_cancel] using hx₀pat
        calc splitS'.card
          _ = (↑splitS' : Set (Fin N → Bool)).ncard := (Set.ncard_coe_finset splitS').symm
          _ ≤ (signPattern B '' K').ncard := Set.ncard_le_ncard hsub
          _ ≤ ∑ j ∈ Finset.range (d + 1), N.choose j :=
              card_signPattern_image_le_aux d N (LinearMap.ker hLast.1) hker_dim B K' hK'
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    have hS : (signPattern A '' K).ncard = S.card := Set.ncard_eq_toFinset_card' _
    have hS' : (signPattern A' '' K).ncard = S'.card := Set.ncard_eq_toFinset_card' _
    have ih := card_signPattern_image_le_aux (d + 1) N V hd A' K hK
    calc (signPattern A '' K).ncard
      _ = S.card := hS
      _ ≤ S'.card + splitS'.card := hcard_le
      _ = (signPattern A' '' K).ncard + splitS'.card := by rw [hS']
      _ ≤ ∑ j ∈ Finset.range (d + 2), N.choose j + ∑ j ∈ Finset.range (d + 1), N.choose j :=
          Nat.add_le_add ih hsplit_le
      _ = ∑ j ∈ Finset.range (d + 2), (N + 1).choose j := choose_sum_recurrence N (d + 1)

/-- **Half-open sign pattern bound on convex sets**: a family of `N` affine functionals on a
finite-dimensional real vector space `V` realizes at most
`∑_{j = 0}^{\dim V} \binom{N}{j}` distinct half-open sign patterns on any convex subset `K ⊆ V`.
-/
theorem card_signPattern_image_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {N : ℕ} (A : Fin N → (V →ₗ[ℝ] ℝ) × ℝ)
    {K : Set V} (hK : Convex ℝ K) :
    (signPattern A '' K).ncard ≤ ∑ j ∈ Finset.range (Module.finrank ℝ V + 1), N.choose j :=
  card_signPattern_image_le_aux (Module.finrank ℝ V) N V rfl A K hK

/-! ### Prefix Minimum Widths and Montúfar's Region Bound -/

/-- Minimum layer width `min (n 0, …, n k)` over all layers up to `k`. -/
def minPrefix {L : ℕ} (n : Fin (L + 1) → ℕ) : Fin (L + 1) → ℕ :=
  Fin.induction (n 0) (fun l m ↦ min m (n l.succ))

/-- At layer `0`, the prefix minimum width is `n 0`. -/
@[simp]
theorem minPrefix_zero {L : ℕ} (n : Fin (L + 1) → ℕ) : minPrefix n 0 = n 0 :=
  Fin.induction_zero ..

/-- Recursive formula for `minPrefix` at `l.succ`. -/
@[simp]
theorem minPrefix_succ {L : ℕ} (n : Fin (L + 1) → ℕ) (l : Fin L) :
    minPrefix n l.succ = min (minPrefix n l.castSucc) (n l.succ) :=
  Fin.induction_succ ..

/-- Lower-bound characterization of `minPrefix`: `m ≤ minPrefix n k` iff `m ≤ n r` for all `r ≤ k`.
-/
theorem le_minPrefix_iff {L : ℕ} (n : Fin (L + 1) → ℕ) (m : ℕ) (k : Fin (L + 1)) :
    m ≤ minPrefix n k ↔ ∀ r : Fin (L + 1), r ≤ k → m ≤ n r := by
  induction k using Fin.induction with
  | zero =>
    constructor
    · intro hm r hr
      have hr0 : r = 0 := le_antisymm hr (Fin.zero_le r)
      subst hr0
      simpa using hm
    · intro h
      simpa using h 0 le_rfl
  | succ l ih =>
    rw [minPrefix_succ, le_min_iff, ih]
    constructor
    · rintro ⟨hprev, hlast⟩ r hr
      rcases eq_or_lt_of_le hr with rfl | hlt
      · exact hlast
      · exact hprev r (Fin.le_castSucc_iff.mpr hlt)
    · intro h
      exact ⟨fun r hr ↦ h r (hr.trans (Fin.castSucc_le_succ l)), h l.succ le_rfl⟩

/-- Every layer width `n r` with `r ≤ k` is at least `minPrefix n k`. -/
theorem minPrefix_le {L : ℕ} (n : Fin (L + 1) → ℕ) {r k : Fin (L + 1)} (h : r ≤ k) :
    minPrefix n k ≤ n r :=
  (le_minPrefix_iff n (minPrefix n k) k).mp le_rfl r h

/-- Set-theoretic identification of `minPrefix n k` with `(Finset.Iic k).inf' _ n`. -/
theorem minPrefix_eq_inf' {L : ℕ} (n : Fin (L + 1) → ℕ) (k : Fin (L + 1)) :
    minPrefix n k =
      (Finset.Iic k).inf' Finset.nonempty_Iic n := by
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun r hr ↦ minPrefix_le n (Finset.mem_Iic.mp hr)
  · rw [le_minPrefix_iff]
    intro r hr
    exact Finset.inf'_le n (Finset.mem_Iic.mpr hr)

/-- Truncating the upper summation limit of `∑_{j = 0}^a \binom{b}{j}` at `min a b` leaves the sum
unchanged, because `\binom{b}{j} = 0` for `j > b`. -/
theorem sum_choose_min_eq (a b : ℕ) :
    ∑ j ∈ Finset.range (min a b + 1), b.choose j = ∑ j ∈ Finset.range (a + 1), b.choose j := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
  · rw [min_eq_right hba]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot ↦ ?_
    rw [Finset.mem_range] at hj hnot
    exact Nat.choose_eq_zero_of_lt (by omega)

/-- The cumulative linear transformation `f.subjLayerMatrix s k` has image dimension bounded by the
prefix minimum width `minPrefix n k`. -/
theorem ReLUNetwork.finrank_range_subjLayerMatrix_le {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) (s : ActivationPattern n) (k : Fin (L + 1)) :
    Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (f.subjLayerMatrix s k))) ≤
      minPrefix n k := by
  induction k using Fin.induction with
  | zero =>
    rw [minPrefix_zero]
    calc Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (f.subjLayerMatrix s 0)))
      _ ≤ Module.finrank ℝ (Fin (n 0) → ℝ) := Submodule.finrank_le _
      _ = n 0 := Module.finrank_fin_fun ℝ
  | succ l ih =>
    rw [minPrefix_succ, le_min_iff]
    refine ⟨?_, ?_⟩
    · rw [ReLUNetwork.subjLayerMatrix_succ, Matrix.mulVecLin_mul, LinearMap.range_comp]
      exact (Submodule.finrank_map_le _ _).trans ih
    · calc Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (f.subjLayerMatrix s l.succ)))
        _ ≤ Module.finrank ℝ (Fin (n l.succ) → ℝ) := Submodule.finrank_le _
        _ = n l.succ := Module.finrank_fin_fun ℝ

/-- Prefix activation patterns restricted to hidden layers strictly below `k`. -/
private abbrev PrefixPattern {L : ℕ} (n : Fin (L + 1) → ℕ) (k : Fin (L + 1)) :=
  (l : {l : Fin L // l.castSucc < k}) → Fin (n l.1.succ) → Bool

/-- Prefix activation pattern realized by `f` at input `x` up to layer `k`. -/
private noncomputable def prefixActivationPattern {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) (k : Fin (L + 1)) (x : EuclideanSpace ℝ (Fin (n 0))) :
    PrefixPattern n k :=
  fun l ↦ f.activationPattern x l.1

/-- Extension of a prefix activation pattern `p` to a full activation pattern by padding with
`false`. -/
private def extendPrefixPattern {L : ℕ} {n : Fin (L + 1) → ℕ} {k : Fin (L + 1)}
    (p : PrefixPattern n k) : ActivationPattern n :=
  fun l ↦ if h : l.castSucc < k then p ⟨l, h⟩ else fun _ ↦ false

/-- Agreement between objective and subjective layer outputs up to layer `m` whenever the
activation pattern agrees with `s` on all layers strictly below `m`. -/
private theorem layerOut_eq_subjLayerOut_of_prefix {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) (s : ActivationPattern n) (x : EuclideanSpace ℝ (Fin (n 0)))
    (m : Fin (L + 1)) (h : ∀ l : Fin L, l.castSucc < m → f.activationPattern x l = s l) :
    f.layerOut x m = f.subjLayerOut s x m := by
  induction m using Fin.induction with
  | zero => simp
  | succ l ih =>
    have hlt : l.castSucc < l.succ := Fin.castSucc_lt_succ
    have hprev : f.layerOut x l.castSucc = f.subjLayerOut s x l.castSucc :=
      ih fun l' hl' ↦ h l' (hl'.trans hlt)
    have harg : f.reluArgs x l = f.subjReluArgs s x l := by
      rw [ReLUNetwork.reluArgs_def, ReLUNetwork.subjReluArgs_def, hprev]
    funext j
    rw [ReLUNetwork.layerOut_succ_eq_max_reluArgs,
      ReLUNetwork.subjLayerOut_succ_eq_actDiag_subjReluArgs, actDiag_mulVec, ← harg]
    have hsl : f.activationPattern x l j = s l j := congrFun (h l hlt) j
    rw [← hsl]
    have hcompat := (isCompatible_iff _ _).mp
      ((f.mem_compatiblePatterns_iff x _).mp (f.activationPattern_mem_compatiblePatterns x)) l j
    rw [ReLUNetwork.hyperplanePattern_apply] at hcompat
    exact (actVal_mul_eq_max_of_compat hcompat).symm

/-- Characterization of prefix activation regions via subjective ReLU arguments. -/
private theorem prefixActivationPattern_eq_iff_subjReluArgs {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) (k : Fin (L + 1)) (p : PrefixPattern n k)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    prefixActivationPattern f k x = p ↔
      ∀ (l : Fin L) (_ : l.castSucc < k) (j : Fin (n l.succ)),
        (extendPrefixPattern p l j = true → 0 < f.subjReluArgs (extendPrefixPattern p) x l j) ∧
        (extendPrefixPattern p l j = false → f.subjReluArgs (extendPrefixPattern p) x l j ≤ 0) := by
  let s := extendPrefixPattern p
  have hs_eq : ∀ (l : Fin L) (hl : l.castSucc < k), s l = p ⟨l, hl⟩ := fun l hl ↦ by
    simp [s, extendPrefixPattern, hl]
  constructor
  · intro hp l hl j
    have hpref : ∀ l' : Fin L, l'.castSucc < l.castSucc → f.activationPattern x l' = s l' := by
      intro l' hl'
      have hl'k : l'.castSucc < k := hl'.trans hl
      rw [hs_eq l' hl'k]
      exact congrFun hp ⟨l', hl'k⟩
    have hlayer := layerOut_eq_subjLayerOut_of_prefix f s x l.castSucc hpref
    have harg : f.reluArgs x l j = f.subjReluArgs s x l j := by
      rw [ReLUNetwork.reluArgs_def, ReLUNetwork.subjReluArgs_def, hlayer]
    have hact : f.activationPattern x l j = s l j := by
      rw [hs_eq l hl]
      exact congrFun (congrFun hp ⟨l, hl⟩) j
    rw [← harg]
    exact ⟨fun ht ↦ (f.activationPattern_eq_true_iff x l j).mp (hact.trans ht),
      fun hf ↦ (f.activationPattern_eq_false_iff x l j).mp (hact.trans hf)⟩
  · intro h
    have hlayer_le : ∀ m : Fin (L + 1), m ≤ k → f.layerOut x m = f.subjLayerOut s x m := by
      intro m
      induction m using Fin.induction with
      | zero => intro _; simp
      | succ l ih =>
        intro hle
        have hlk : l.castSucc < k := lt_of_lt_of_le Fin.castSucc_lt_succ hle
        have hprev := ih ((Fin.castSucc_le_succ l).trans hle)
        have harg : f.reluArgs x l = f.subjReluArgs s x l := by
          rw [ReLUNetwork.reluArgs_def, ReLUNetwork.subjReluArgs_def, hprev]
        funext j
        rw [ReLUNetwork.layerOut_succ_eq_max_reluArgs,
          ReLUNetwork.subjLayerOut_succ_eq_actDiag_subjReluArgs, actDiag_mulVec, harg]
        have hcompat : 0 ≤ f.subjReluArgs s x l j * (actVal (s l j) - 1 / 2) :=
          mul_actVal_sub_half_nonneg_iff_cases.mpr
            ⟨fun ht ↦ ((h l hlk j).1 ht).le, (h l hlk j).2⟩
        exact (actVal_mul_eq_max_of_mul_nonneg hcompat).symm
    funext ⟨l, hl⟩ j
    have harg : f.reluArgs x l j = f.subjReluArgs s x l j := by
      rw [ReLUNetwork.reluArgs_def, ReLUNetwork.subjReluArgs_def, hlayer_le l.castSucc hl.le]
    have hlj : (s l j = true → 0 < f.subjReluArgs s x l j) ∧
        (s l j = false → f.subjReluArgs s x l j ≤ 0) := h l hl j
    rw [hs_eq l hl] at hlj
    cases hval : p ⟨l, hl⟩ j
    · exact (f.activationPattern_eq_false_iff x l j).mpr (harg.symm ▸ hlj.2 hval)
    · exact (f.activationPattern_eq_true_iff x l j).mpr (harg.symm ▸ hlj.1 hval)

/-- Every prefix activation region `{x | prefixActivationPattern f k x = p}` is convex. -/
private theorem convex_prefixActivationRegion {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) (k : Fin (L + 1)) (p : PrefixPattern n k) :
    Convex ℝ {x | prefixActivationPattern f k x = p} := by
  intro x hx y hy a b ha hb hab
  rw [Set.mem_ofPred_eq, prefixActivationPattern_eq_iff_subjReluArgs] at hx hy ⊢
  intro l hl j
  rw [f.subjReluArgs_combo (extendPrefixPattern p) hab x y l j]
  refine ⟨fun ht ↦ ?_, fun hf ↦ by nlinarith [(hx l hl j).2 hf, (hy l hl j).2 hf]⟩
  have h1 := (hx l hl j).1 ht
  have h2 := (hy l hl j).1 ht
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb_eq : b = 1 := by linarith
    rw [hb_eq]
    linarith
  · nlinarith

/-- On each prefix activation region up to layer `k.castSucc`, layer `k` realizes at most
`∑_{j = 0}^{minPrefix n k.castSucc} \binom{n_{k+1}}{j}` activation patterns. -/
private theorem card_layer_activationPattern_on_prefix_le {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) (k : Fin L) (p : PrefixPattern n k.castSucc) :
    ((fun x ↦ f.activationPattern x k) ''
        {x | prefixActivationPattern f k.castSucc x = p}).ncard ≤
      ∑ j ∈ Finset.range (minPrefix n k.castSucc + 1), (n k.succ).choose j := by
  let R : Set (EuclideanSpace ℝ (Fin (n 0))) := {x | prefixActivationPattern f k.castSucc x = p}
  have hR : Convex ℝ R := convex_prefixActivationRegion f k.castSucc p
  let s : ActivationPattern n := extendPrefixPattern p
  let T : EuclideanSpace ℝ (Fin (n 0)) →ₗ[ℝ] (Fin (n k.castSucc) → ℝ) :=
    (Matrix.mulVecLin (f.subjLayerMatrix s k.castSucc)).comp
      (WithLp.linearEquiv 2 ℝ (Fin (n 0) → ℝ)).toLinearMap
  have hrange : LinearMap.range T =
      LinearMap.range (Matrix.mulVecLin (f.subjLayerMatrix s k.castSucc)) := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  let W : Submodule ℝ (Fin (n k.castSucc) → ℝ) := LinearMap.range T
  have hW_dim : Module.finrank ℝ W ≤ minPrefix n k.castSucc := by
    change Module.finrank ℝ (LinearMap.range T) ≤ minPrefix n k.castSucc
    rw [hrange]
    exact f.finrank_range_subjLayerMatrix_le s k.castSucc
  let K : Set W := T.rangeRestrict '' R
  have hK : Convex ℝ K := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    exact ⟨a • x + b • y, hR hx hy ha hb hab, by simp [map_add, map_smul]⟩
  let A : Fin (n k.succ) → (W →ₗ[ℝ] ℝ) × ℝ :=
    fun j ↦
      ((LinearMap.proj j).comp ((Matrix.mulVecLin (f.weight k)).comp W.subtype),
        (f.weight k *ᵥ f.subjLayerBias s k.castSucc + f.bias k) j)
  have hEq_pat : ∀ x ∈ R, f.activationPattern x k = signPattern A (T.rangeRestrict x) := by
    intro x hx
    have hpref : ∀ l : Fin L, l.castSucc < k.castSucc → f.activationPattern x l = s l := by
      intro l hl
      have hxl : f.activationPattern x l = p ⟨l, hl⟩ := congrFun hx ⟨l, hl⟩
      simp [s, extendPrefixPattern, hl, hxl]
    have hlayer : f.layerOut x k.castSucc =
        f.subjLayerMatrix s k.castSucc *ᵥ x.ofLp + f.subjLayerBias s k.castSucc := by
      rw [layerOut_eq_subjLayerOut_of_prefix f s x k.castSucc hpref,
        f.subjLayerOut_eq_mulVec_add s x k.castSucc]
    funext j
    have hTx : (T.rangeRestrict x : Fin (n k.castSucc) → ℝ) =
        f.subjLayerMatrix s k.castSucc *ᵥ x.ofLp := rfl
    have hval : (A j).1 (T.rangeRestrict x) + (A j).2 = f.reluArgs x k j := by
      simp only [A, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_subtype,
        hTx, Matrix.mulVecLin_apply, ReLUNetwork.reluArgs_def, hlayer, Matrix.mulVec_add,
        Pi.add_apply]
      ring
    simp [ReLUNetwork.activationPattern_apply, signPattern_apply, hval]
  have himg : ((fun x ↦ f.activationPattern x k) '' R) = signPattern A '' K := by
    ext b
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨T.rangeRestrict x, ⟨x, hx, rfl⟩, (hEq_pat x hx).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, hEq_pat x hx⟩
  calc ((fun x ↦ f.activationPattern x k) '' R).ncard
    _ = (signPattern A '' K).ncard := by rw [himg]
    _ ≤ ∑ j ∈ Finset.range (Module.finrank ℝ W + 1), (n k.succ).choose j :=
        card_signPattern_image_le A hK
    _ ≤ ∑ j ∈ Finset.range (minPrefix n k.castSucc + 1), (n k.succ).choose j :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hW_dim 1))

/-- Inductive layer-by-layer upper bound on the number of attained prefix activation patterns up to
layer `k`. -/
private theorem card_prefixActivationPatterns_le {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) (k : Fin (L + 1)) :
    (Set.range (prefixActivationPattern f k)).ncard ≤
      ∏ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.castSucc < k),
        ∑ j ∈ Finset.range (minPrefix n i.castSucc + 1), (n i.succ).choose j := by
  classical
  induction k using Fin.induction with
  | zero =>
    have hfilt : Finset.univ.filter (fun i : Fin L ↦ i.castSucc < (0 : Fin (L + 1))) = ∅ := by
      ext i
      simp
    rw [hfilt, Finset.prod_empty]
    have hsub : (Set.range (prefixActivationPattern f 0)).Subsingleton := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      funext ⟨l, hl⟩
      exact (Nat.not_lt_zero _ hl).elim
    exact (Set.ncard_le_one_iff (hs := Set.toFinite _)).mpr fun ha hb ↦ hsub ha hb
  | succ k ih =>
    let proj : PrefixPattern n k.succ → PrefixPattern n k.castSucc :=
      fun q l ↦ q ⟨l.1, l.2.trans Fin.castSucc_lt_succ⟩
    let lastCoord : PrefixPattern n k.succ → (Fin (n k.succ) → Bool) :=
      fun q ↦ q ⟨k, Fin.castSucc_lt_succ⟩
    let Q : Finset (PrefixPattern n k.succ) :=
      (Set.range (prefixActivationPattern f k.succ)).toFinset
    let P : Finset (PrefixPattern n k.castSucc) :=
      (Set.range (prefixActivationPattern f k.castSucc)).toFinset
    have hmaps : ∀ q ∈ Q, proj q ∈ P := by
      intro q hq
      rw [Set.mem_toFinset] at hq ⊢
      obtain ⟨x, rfl⟩ := hq
      exact ⟨x, rfl⟩
    have hfib : Q.card = ∑ p ∈ P, (Q.filter fun q ↦ proj q = p).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := proj) hmaps]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hper : ∀ p ∈ P,
        (Q.filter fun q ↦ proj q = p).card ≤
          ∑ j ∈ Finset.range (minPrefix n k.castSucc + 1), (n k.succ).choose j := by
      intro p _
      have hinj : Set.InjOn lastCoord ↑(Q.filter fun q ↦ proj q = p) := by
        intro q₁ hq₁ q₂ hq₂ hlast
        have hp₁ : proj q₁ = p := (Finset.mem_filter.mp hq₁).2
        have hp₂ : proj q₂ = p := (Finset.mem_filter.mp hq₂).2
        funext ⟨l, hl⟩
        have hle : l.val ≤ k.val := Nat.lt_succ_iff.mp hl
        rcases eq_or_lt_of_le hle with hEq | hlt
        · have hlk : l = k := Fin.ext hEq
          subst hlk
          exact hlast
        · exact (congrFun hp₁ ⟨l, hlt⟩).trans (congrFun hp₂ ⟨l, hlt⟩).symm
      have himg : lastCoord '' ↑(Q.filter fun q ↦ proj q = p) ⊆
          (fun x ↦ f.activationPattern x k) ''
            {x | prefixActivationPattern f k.castSucc x = p} := by
        rintro b ⟨q, hq, rfl⟩
        rcases Finset.mem_filter.mp hq with ⟨hqQ, hqp⟩
        rw [Set.mem_toFinset] at hqQ
        obtain ⟨x, rfl⟩ := hqQ
        exact ⟨x, hqp, rfl⟩
      calc (Q.filter fun q ↦ proj q = p).card
        _ = (↑(Q.filter fun q ↦ proj q = p) : Set (PrefixPattern n k.succ)).ncard :=
            (Set.ncard_coe_finset _).symm
        _ = (lastCoord '' ↑(Q.filter fun q ↦ proj q = p)).ncard :=
            hinj.ncard_image.symm
        _ ≤ ((fun x ↦ f.activationPattern x k) ''
              {x | prefixActivationPattern f k.castSucc x = p}).ncard :=
            Set.ncard_le_ncard himg
        _ ≤ ∑ j ∈ Finset.range (minPrefix n k.castSucc + 1), (n k.succ).choose j :=
            card_layer_activationPattern_on_prefix_le f k p
    have hfilt :
        Finset.univ.filter (fun i : Fin L ↦ i.castSucc < k.succ) =
          insert k (Finset.univ.filter (fun i : Fin L ↦ i.castSucc < k.castSucc)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hi
        have hle : i.val ≤ k.val := Nat.lt_succ_iff.mp hi
        rcases eq_or_lt_of_le hle with hEq | hlt
        · exact Or.inl (Fin.ext hEq)
        · exact Or.inr hlt
      · rintro (rfl | hi)
        · exact Fin.castSucc_lt_succ
        · exact hi.trans Fin.castSucc_lt_succ
    have hk_notMem : k ∉ Finset.univ.filter (fun i : Fin L ↦ i.castSucc < k.castSucc) := by
      simp
    rw [hfilt, Finset.prod_insert hk_notMem, Set.ncard_eq_toFinset_card' _, hfib]
    have hP : P.card = (Set.range (prefixActivationPattern f k.castSucc)).ncard :=
      (Set.ncard_eq_toFinset_card' _).symm
    calc ∑ p ∈ P, (Q.filter fun q ↦ proj q = p).card
      _ ≤ ∑ _ ∈ P, ∑ j ∈ Finset.range (minPrefix n k.castSucc + 1), (n k.succ).choose j :=
          Finset.sum_le_sum hper
      _ = P.card * ∑ j ∈ Finset.range (minPrefix n k.castSucc + 1), (n k.succ).choose j := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (∑ j ∈ Finset.range (minPrefix n k.castSucc + 1), (n k.succ).choose j) *
            (Set.range (prefixActivationPattern f k.castSucc)).ncard := by
          rw [hP, mul_comm]
      _ ≤ (∑ j ∈ Finset.range (minPrefix n k.castSucc + 1), (n k.succ).choose j) *
            ∏ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.castSucc < k.castSucc),
              ∑ j ∈ Finset.range (minPrefix n i.castSucc + 1), (n i.succ).choose j :=
          Nat.mul_le_mul_left _ ih

/-- **Montúfar's region bound (previous-layer minimum form)**: the number of activation patterns
attained by `f : ReLUNetwork n` is bounded by
`∏_{i = 1}^L ∑_{j = 0}^{\min(n_0, …, n_{i - 1})} \binom{n_i}{j}`. -/
theorem montufar_attained_bound_prev {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n) :
    f.attainedActivationPatterns.ncard ≤
      ∏ i : Fin L, ∑ j ∈ Finset.range (minPrefix n i.castSucc + 1), (n i.succ).choose j := by
  let e : PrefixPattern n (Fin.last L) ≃ ActivationPattern n :=
    { toFun := fun p l ↦ p ⟨l, l.isLt⟩
      invFun := fun s l ↦ s l.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have himg : f.attainedActivationPatterns =
      e '' Set.range (prefixActivationPattern f (Fin.last L)) := by
    ext s
    rw [ReLUNetwork.mem_attainedActivationPatterns_iff]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨prefixActivationPattern f (Fin.last L) x, ⟨x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
  have hfilt : Finset.univ.filter (fun i : Fin L ↦ i.castSucc < Fin.last L) = Finset.univ := by
    ext i
    simp [Fin.lt_def]
  rw [himg, Set.ncard_image_of_injective _ e.injective]
  simpa only [hfilt] using card_prefixActivationPatterns_le f (Fin.last L)

/-- **Montúfar's region bound**: the number of activation patterns attained by `f : ReLUNetwork n`
is bounded by `∏_{i = 1}^L ∑_{j = 0}^{\min(n_0, …, n_i)} \binom{n_i}{j}`. -/
theorem montufar_attained_bound {L : ℕ} {n : Fin (L + 1) → ℕ} (f : ReLUNetwork n) :
    f.attainedActivationPatterns.ncard ≤
      ∏ i : Fin L, ∑ j ∈ Finset.range (minPrefix n i.succ + 1), (n i.succ).choose j := by
  have hprod :
      (∏ i : Fin L, ∑ j ∈ Finset.range (minPrefix n i.succ + 1), (n i.succ).choose j) =
        ∏ i : Fin L, ∑ j ∈ Finset.range (minPrefix n i.castSucc + 1), (n i.succ).choose j := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [minPrefix_succ, sum_choose_min_eq]
  rw [hprod]
  exact montufar_attained_bound_prev f

/-- **Montúfar piecewise-affine convex partition**: every feed-forward ReLU neural network `f`
induces a disjoint convex partition of `EuclideanSpace ℝ (Fin (n 0))` into
`M ≤ ∏_{i = 1}^L ∑_{j = 0}^{\min(n_0, …, n_i)} \binom{n_i}{j}` pieces on each of which `f.eval`
is affine and satisfies the indicator-sum representation. -/
theorem montufar_piecewise_affine_partition {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) :
    ∃ (M : ℕ) (A : Fin M → Set (EuclideanSpace ℝ (Fin (n 0))))
      (c : Fin M → EuclideanSpace ℝ (Fin (n 0))) (d : Fin M → ℝ),
      M ≤ ∏ i : Fin L, ∑ j ∈ Finset.range (minPrefix n i.succ + 1), (n i.succ).choose j ∧
      Pairwise (Function.onFun Disjoint A) ∧
      (⋃ m : Fin M, A m) = Set.univ ∧
      (∀ m : Fin M, Convex ℝ (A m)) ∧
      (∀ m : Fin M, ∀ x ∈ A m, f.eval x = inner ℝ x (c m) + d m) ∧
      (∀ x : EuclideanSpace ℝ (Fin (n 0)),
        f.eval x = ∑ m : Fin M, Set.indicator (A m) (fun y ↦ inner ℝ y (c m) + d m) x) := by
  classical
  let S : Finset (ActivationPattern n) := f.attainedActivationPatterns.toFinset
  let M : ℕ := S.card
  let e : Fin M ≃ S := S.equivFin.symm
  let A : Fin M → Set (EuclideanSpace ℝ (Fin (n 0))) :=
    fun m ↦ {x | f.activationPattern x = (e m).1}
  let c : Fin M → EuclideanSpace ℝ (Fin (n 0)) := fun m ↦ f.gradient (e m).1
  let d : Fin M → ℝ := fun m ↦ f.subjBias (e m).1
  have hM : M = f.attainedActivationPatterns.ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hpart := f.piecewise_affine_partition
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro m₁ m₂ hne
    have hsne : (e m₁).1 ≠ (e m₂).1 := fun h ↦ hne (e.injective (Subtype.ext h))
    exact hpart.1 (Set.mem_toFinset.mp (e m₁).2) (Set.mem_toFinset.mp (e m₂).2) hsne
  have hunion : (⋃ m : Fin M, A m) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hmem : f.activationPattern x ∈ S :=
      Set.mem_toFinset.mpr ((f.mem_attainedActivationPatterns_iff _).mpr ⟨x, rfl⟩)
    refine ⟨e.symm ⟨f.activationPattern x, hmem⟩, ?_⟩
    simp [A]
  have haff : ∀ m : Fin M, ∀ x ∈ A m, f.eval x = inner ℝ x (c m) + d m :=
    fun m x hx ↦ hpart.2.2.2 (e m).1 (Set.mem_toFinset.mp (e m).2) x hx
  refine ⟨M, A, c, d, hM ▸ montufar_attained_bound f, hdisj, hunion,
    fun m ↦ f.convex_activationRegion (e m).1, haff, fun x ↦ ?_⟩
  have hmem : f.activationPattern x ∈ S :=
    Set.mem_toFinset.mpr ((f.mem_attainedActivationPatterns_iff _).mpr ⟨x, rfl⟩)
  let m₀ : Fin M := e.symm ⟨f.activationPattern x, hmem⟩
  have hx0 : x ∈ A m₀ := by simp [A, m₀]
  rw [Finset.sum_eq_single m₀]
  · rw [Set.indicator_of_mem hx0, haff m₀ x hx0]
  · intro m _ hne
    exact Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hne.symm) hx0) _
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Concrete evaluation of Montúfar's bound on the two-hidden-layer example `exampleActivationNet`
of architecture `![2, 2, 1]`: the bound evaluates to `8`, strictly exceeding its `7` attained
activation regions. -/
theorem exampleActivationNet_montufar_bound :
    (∏ i : Fin 2,
      ∑ j ∈ Finset.range (minPrefix ![2, 2, 1] i.succ + 1), (![2, 2, 1] i.succ).choose j) = 8 ∧
    exampleActivationNet.attainedActivationPatterns.ncard < 8 := by
  have hbound :
      (∏ i : Fin 2,
        ∑ j ∈ Finset.range (minPrefix ![2, 2, 1] i.succ + 1),
          (![2, 2, 1] i.succ).choose j) = 8 := by
    rw [Fin.prod_univ_two]
    have hm1 : minPrefix ![2, 2, 1] (1 : Fin 3) = 2 := by
      change minPrefix ![2, 2, 1] (0 : Fin 2).succ = 2
      rw [minPrefix_succ, Fin.castSucc_zero, minPrefix_zero]
      decide
    have hm2 : minPrefix ![2, 2, 1] (2 : Fin 3) = 1 := by
      change minPrefix ![2, 2, 1] (1 : Fin 2).succ = 1
      rw [minPrefix_succ]
      change min (minPrefix ![2, 2, 1] (1 : Fin 3)) 1 = 1
      rw [hm1]
      decide
    have h1 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
    have h2 : (1 : Fin 2).succ = (2 : Fin 3) := rfl
    rw [h1, h2, hm1, hm2]
    decide
  exact ⟨hbound, by rw [exampleActivationNet_card_attained]; norm_num⟩

end Papers.arxiv_2011_14895
