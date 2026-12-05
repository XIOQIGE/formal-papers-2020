module

/- Source paper attribution (adapted work):
   Adapted from: Changjie Fang, Ruirui Zhang, and Shenglan Chen, "An inertial Tseng's
   extragradient method for solving multi-valued variational inequalities with one
   projection", arXiv:2011.12825 (v1), https://arxiv.org/abs/2011.12825.
   Copyright (c) 2020 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied. See
   README.md.
-/

public import Papers.arxiv_2011_12825.Preliminaries

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Subgradient Relaxation Procedure A and Kulikov–Fazylov Finite Termination

Formalization of the subgradient over-relaxation feasibility operator ("Procedure A") and its
finite-termination and Fejér-monotonicity properties on real inner product spaces, adapting the
opening of Section 3 (lines 207–229, together with the sublevel-set and subdifferential conventions
of Section 2, lines 122–130) of Fang, Zhang, and Chen, *An inertial Tseng's extragradient method
for solving multi-valued variational inequalities with one projection* (`arXiv:2011.12825v1`):

1. **One-step subgradient over-relaxation (`procedureAStep`)**: the Polyak over-relaxation step
   $y \mapsto y - \frac{2 g(y)}{\|w\|^2} w$, strict positivity of subgradient norms outside the
   sublevel set, exact squared-distance expansion, Fejér contraction toward `sublevelSet g`, step
   length identity, and strict squared-distance decrease toward interior balls of `sublevelSet g`.
2. **Procedure A trajectories and canonical operator (`IsProcedureASeq`, `procedureA`)**:
   relational specification for arbitrary subgradient selections, absorbing behavior after hitting
   `sublevelSet g`, Fejér monotonicity along iterates, and the canonical choice-based realization
   (`subdiffSelector`, `procedureAIter`, `procedureAStopTime`, `procedureA`).
3. **Kulikov–Fazylov finite termination under Slater's condition**: complete proof in Lean with
   standard axioms that every `IsProcedureASeq` trajectory on a finite-dimensional real inner
   product space reaches `sublevelSet g` in finitely many iterations whenever `g` is globally
   convex and strictly negative at some Slater point `z₀`.
4. **Feasibility and Fejér nonexpansiveness of `procedureA`**: membership `procedureA g x ∈
   sublevelSet g` and distance bound `‖procedureA g x - y‖ ≤ ‖x - y‖` for all `y ∈ sublevelSet g`.
5. **Sharpness of Slater's condition**: explicit 1-dimensional counterexample (`g x = |x 0|`,
   `A = ofFun 0`) satisfying all standing continuity, monotonicity, compactness, convexity, and
   Minty solution assumptions on `C = sublevelSet g = {0}` for which Procedure A oscillates
   forever between `e₀` and `-e₀` without reaching `C`.

## Main declarations

- `procedureAStep`, `procedureAStep_def`, `procedureAStep_apply`,
  `subgradient_ne_zero_of_notMem_sublevelSet`, `norm_procedureAStep_sub_sq_eq`,
  `norm_procedureAStep_sub_sq_le`, `norm_procedureAStep_sub_le`,
  `norm_procedureAStep_sub_self`, `norm_procedureAStep_sub_center_sq_le`.
- `IsProcedureASeq`, `isProcedureASeq_def`, `isProcedureASeq_iff`,
  `IsProcedureASeq.eq_of_mem_sublevelSet`, `IsProcedureASeq.mem_sublevelSet_of_le`,
  `IsProcedureASeq.norm_sub_le`, `subdiffSelector`, `subdiffSelector_def`,
  `subdiffSelector_mem`, `procedureAIter`, `procedureAIter_zero`, `procedureAIter_succ`,
  `procedureAIter_succ_of_mem`, `procedureAIter_succ_of_notMem`,
  `isProcedureASeq_procedureAIter`, `procedureAStopTime`, `procedureAStopTime_def`,
  `procedureAStopTime_of_mem`, `procedureA`, `procedureA_def`, `procedureA_of_mem`.
- `IsProcedureASeq.exists_mem_sublevelSet`, `exists_procedureAIter_mem_sublevelSet`.
- `procedureA_mem_sublevelSet`, `norm_procedureA_sub_le`, `procedureA_mem_and_norm_sub_le`.
- `procedureA_not_terminating_without_slater`.

## Source correspondence

Anchored to `An_inertial_Tseng_method.tex` (`arXiv:2011.12825v1`):

- Section 2 (lines 122–130) and Section 3, Procedure A (lines 209–221): `procedureAStep`,
  `procedureAStep_def`, `procedureAStep_apply`, `subgradient_ne_zero_of_notMem_sublevelSet`,
  `norm_procedureAStep_sub_sq_eq`, `norm_procedureAStep_sub_sq_le`, `norm_procedureAStep_sub_le`,
  `norm_procedureAStep_sub_self`, `norm_procedureAStep_sub_center_sq_le`, `IsProcedureASeq`,
  `isProcedureASeq_def`, `isProcedureASeq_iff`, `IsProcedureASeq.eq_of_mem_sublevelSet`,
  `IsProcedureASeq.mem_sublevelSet_of_le`, `IsProcedureASeq.norm_sub_le`, `subdiffSelector`,
  `subdiffSelector_def`, `subdiffSelector_mem`, `procedureAIter`, `procedureAIter_zero`,
  `procedureAIter_succ`, `procedureAIter_succ_of_mem`, `procedureAIter_succ_of_notMem`,
  `isProcedureASeq_procedureAIter`, `procedureAStopTime`, `procedureAStopTime_def`,
  `procedureAStopTime_of_mem`, `procedureA`, `procedureA_def`, `procedureA_of_mem`.
- Proposition 3.1 (lines 223–224, citing Kulikov and Fazylov, 1984):
  `IsProcedureASeq.exists_mem_sublevelSet`, `exists_procedureAIter_mem_sublevelSet`,
  `procedureA_not_terminating_without_slater`.
- Proposition 3.2 (lines 225–228, citing Konnov, 1998):
  `procedureA_mem_sublevelSet`, `norm_procedureA_sub_le`, `procedureA_mem_and_norm_sub_le`.
-/

@[expose] public section

open Filter MonotoneOperator Set Topology
open scoped InnerProductSpace

namespace Papers.«arxiv_2011_12825»

/-! ### 1. One-Step Subgradient Over-Relaxation (`procedureAStep`) -/

section ProcedureAStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step Polyak subgradient over-relaxation update
$y \mapsto y - \frac{2 g(y)}{\|w\|^2} w$ used in Procedure A for a scalar constraint function
`g : E → ℝ` and subgradient vector `w : E`. -/
noncomputable def procedureAStep (g : E → ℝ) (w y : E) : E :=
  y - (2 * g y / ‖w‖ ^ 2) • w

theorem procedureAStep_def (g : E → ℝ) (w y : E) :
    procedureAStep g w y = y - (2 * g y / ‖w‖ ^ 2) • w := rfl

@[simp, grind =] theorem procedureAStep_apply (g : E → ℝ) (w y : E) :
    procedureAStep g w y = y - (2 * g y / ‖w‖ ^ 2) • w := rfl

/-- If `y ∉ sublevelSet g`, `z ∈ sublevelSet g`, and `w ∈ convexSubdiff g y`, then
`g y - g z ≤ inner ℝ w (y - z)`, `w ≠ 0`, and `0 < ‖w‖`. -/
theorem subgradient_ne_zero_of_notMem_sublevelSet {g : E → ℝ} {y z w : E}
    (hy : y ∉ sublevelSet g) (hz : z ∈ sublevelSet g) (hw : w ∈ convexSubdiff g y) :
    g y - g z ≤ inner ℝ w (y - z) ∧ w ≠ 0 ∧ 0 < ‖w‖ := by
  have hy_pos : 0 < g y := not_le.mp (mem_sublevelSet_iff.not.mp hy)
  have hz_le : g z ≤ 0 := mem_sublevelSet_iff.mp hz
  have hsub := mem_convexSubdiff_iff.mp hw z
  have hinner : inner ℝ w (z - y) = -inner ℝ w (y - z) := by
    rw [← neg_sub y z, inner_neg_right]
  have hdiff : g y - g z ≤ inner ℝ w (y - z) := by linarith
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, inner_zero_left] at hdiff
    linarith
  exact ⟨hdiff, hw_ne, norm_pos_iff.mpr hw_ne⟩

/-- Exact squared-norm identity for a single subgradient over-relaxation step with `w ≠ 0`:
`‖procedureAStep g w y - z‖ ^ 2 = ‖y - z‖ ^ 2 - (4 * g y / ‖w‖ ^ 2) * (inner ℝ w (y - z) - g y)`. -/
theorem norm_procedureAStep_sub_sq_eq (g : E → ℝ) {w : E} (hw : w ≠ 0) (y z : E) :
    ‖procedureAStep g w y - z‖ ^ 2 =
      ‖y - z‖ ^ 2 - (4 * g y / ‖w‖ ^ 2) * (inner ℝ w (y - z) - g y) := by
  have hw_norm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hsub : procedureAStep g w y - z = (y - z) - (2 * g y / ‖w‖ ^ 2) • w := by
    rw [procedureAStep_apply, sub_right_comm]
  rw [hsub, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (y - z) w, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

/-- Squared-distance bound toward any feasible point `z ∈ sublevelSet g` from an infeasible point
`y ∉ sublevelSet g` with `w ∈ convexSubdiff g y`:
`‖procedureAStep g w y - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 + 4 * g y * g z / ‖w‖ ^ 2`. -/
theorem norm_procedureAStep_sub_sq_le {g : E → ℝ} {y w z : E}
    (hy : y ∉ sublevelSet g) (hw : w ∈ convexSubdiff g y) (hz : z ∈ sublevelSet g) :
    ‖procedureAStep g w y - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 + 4 * g y * g z / ‖w‖ ^ 2 := by
  obtain ⟨hdiff, hw_ne, hw_pos⟩ := subgradient_ne_zero_of_notMem_sublevelSet hy hz hw
  have hy_pos : 0 < g y := not_le.mp (mem_sublevelSet_iff.not.mp hy)
  have hcoef : 0 ≤ 4 * g y / ‖w‖ ^ 2 := by positivity
  have hmul : -g z * (4 * g y / ‖w‖ ^ 2) ≤ (inner ℝ w (y - z) - g y) * (4 * g y / ‖w‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hcoef
  rw [norm_procedureAStep_sub_sq_eq g hw_ne y z]
  have hring : -g z * (4 * g y / ‖w‖ ^ 2) = -(4 * g y * g z / ‖w‖ ^ 2) := by ring
  linarith

/-- Fejér nonexpansiveness of `procedureAStep` toward `sublevelSet g`: for `y ∉ sublevelSet g`,
`w ∈ convexSubdiff g y`, and `z ∈ sublevelSet g`, `‖procedureAStep g w y - z‖ ≤ ‖y - z‖`. -/
theorem norm_procedureAStep_sub_le {g : E → ℝ} {y w z : E}
    (hy : y ∉ sublevelSet g) (hw : w ∈ convexSubdiff g y) (hz : z ∈ sublevelSet g) :
    ‖procedureAStep g w y - z‖ ≤ ‖y - z‖ := by
  have hsq := norm_procedureAStep_sub_sq_le hy hw hz
  have hy_pos : 0 < g y := not_le.mp (mem_sublevelSet_iff.not.mp hy)
  have hz_le : g z ≤ 0 := mem_sublevelSet_iff.mp hz
  have hterm : 4 * g y * g z / ‖w‖ ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg ‖w‖)
  have hsq' : ‖procedureAStep g w y - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (procedureAStep g w y - z), norm_nonneg (y - z)]

/-- Exact step length of `procedureAStep` when `0 ≤ g y` and `w ≠ 0`:
`‖procedureAStep g w y - y‖ = 2 * g y / ‖w‖`. -/
theorem norm_procedureAStep_sub_self {g : E → ℝ} {y w : E}
    (hy : 0 ≤ g y) (hw : w ≠ 0) :
    ‖procedureAStep g w y - y‖ = 2 * g y / ‖w‖ := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hcoef : 0 ≤ 2 * g y / ‖w‖ ^ 2 := by positivity
  rw [procedureAStep_apply, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hcoef]
  field_simp

/-- Strict squared-distance decrease toward the center `c` of any closed ball
`Metric.closedBall c ρ ⊆ sublevelSet g` of positive radius `0 < ρ`: if `y ∉ sublevelSet g` and
`w ∈ convexSubdiff g y`, then
`‖procedureAStep g w y - c‖ ^ 2 ≤ ‖y - c‖ ^ 2 - 2 * ρ * ‖procedureAStep g w y - y‖`. -/
theorem norm_procedureAStep_sub_center_sq_le {g : E → ℝ} {y w c : E} {ρ : ℝ}
    (hy : y ∉ sublevelSet g) (hw : w ∈ convexSubdiff g y) (hρ : 0 < ρ)
    (hball : Metric.closedBall c ρ ⊆ sublevelSet g) :
    ‖procedureAStep g w y - c‖ ^ 2 ≤
      ‖y - c‖ ^ 2 - 2 * ρ * ‖procedureAStep g w y - y‖ := by
  have hy_pos : 0 < g y := not_le.mp (mem_sublevelSet_iff.not.mp hy)
  have hc : c ∈ sublevelSet g := hball (Metric.mem_closedBall_self hρ.le)
  obtain ⟨_, hw_ne, hw_pos⟩ := subgradient_ne_zero_of_notMem_sublevelSet hy hc hw
  set z : E := c + (ρ / ‖w‖) • w
  have hz_ball : z ∈ Metric.closedBall c ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hρ hw_pos), div_mul_cancel₀ ρ hw_pos.ne']
  have hz : z ∈ sublevelSet g := hball hz_ball
  have hz_le : g z ≤ 0 := mem_sublevelSet_iff.mp hz
  obtain ⟨hdiff, _, _⟩ := subgradient_ne_zero_of_notMem_sublevelSet hy hz hw
  have hyz : y - z = (y - c) - (ρ / ‖w‖) • w := by simp [z, sub_add_eq_sub_sub]
  have hinner : inner ℝ w (y - z) = inner ℝ w (y - c) - ρ * ‖w‖ := by
    rw [hyz, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hlow : ρ * ‖w‖ ≤ inner ℝ w (y - c) - g y := by linarith
  have hcoef : 0 ≤ 4 * g y / ‖w‖ ^ 2 := by positivity
  have hmul : (4 * g y / ‖w‖ ^ 2) * (ρ * ‖w‖) ≤
      (4 * g y / ‖w‖ ^ 2) * (inner ℝ w (y - c) - g y) :=
    mul_le_mul_of_nonneg_left hlow hcoef
  have hstep : (4 * g y / ‖w‖ ^ 2) * (ρ * ‖w‖) = 2 * ρ * ‖procedureAStep g w y - y‖ := by
    rw [norm_procedureAStep_sub_self hy_pos.le hw_ne]
    field_simp
    ring
  rw [norm_procedureAStep_sub_sq_eq g hw_ne y c]
  linarith

end ProcedureAStep

/-! ### 2. Procedure A Sequences (`IsProcedureASeq`) and Canonical `procedureA` -/

section ProcedureASeq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Relational specification of a Procedure A iterate/subgradient pair `(y, w)` started at `x` for
constraint function `g`: `y 0 = x`, `w k ∈ convexSubdiff g (y k)` for every `k`, and `y (k + 1)`
freezes at `y k` once `y k ∈ sublevelSet g` and otherwise takes `procedureAStep g (w k) (y k)`. -/
def IsProcedureASeq (g : E → ℝ) (x : E) (y w : ℕ → E) : Prop :=
  y 0 = x ∧ ∀ k, w k ∈ convexSubdiff g (y k) ∧
    y (k + 1) = @ite E (y k ∈ sublevelSet g) (Classical.propDecidable _)
      (y k) (procedureAStep g (w k) (y k))

theorem isProcedureASeq_def (g : E → ℝ) (x : E) (y w : ℕ → E) :
    IsProcedureASeq g x y w =
      (y 0 = x ∧ ∀ k, w k ∈ convexSubdiff g (y k) ∧
        y (k + 1) = @ite E (y k ∈ sublevelSet g) (Classical.propDecidable _)
          (y k) (procedureAStep g (w k) (y k))) := rfl

@[simp, grind =] theorem isProcedureASeq_iff {g : E → ℝ} {x : E} {y w : ℕ → E} :
    IsProcedureASeq g x y w ↔
      y 0 = x ∧ ∀ k, w k ∈ convexSubdiff g (y k) ∧
        y (k + 1) = @ite E (y k ∈ sublevelSet g) (Classical.propDecidable _)
          (y k) (procedureAStep g (w k) (y k)) := Iff.rfl

/-- Absorbing property of `IsProcedureASeq`: once `y k ∈ sublevelSet g`, all subsequent iterates
`y m` (`k ≤ m`) remain equal to `y k`. -/
theorem IsProcedureASeq.eq_of_mem_sublevelSet {g : E → ℝ} {x : E} {y w : ℕ → E}
    (h : IsProcedureASeq g x y w) {k m : ℕ} (hk : y k ∈ sublevelSet g) (hkm : k ≤ m) :
    y m = y k := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    rw [(h.2 m).2, ih, ite_eq_left hk]

/-- Forward invariance of `sublevelSet g` along an `IsProcedureASeq` trajectory: if
`y k ∈ sublevelSet g` and `k ≤ m`, then `y m ∈ sublevelSet g`. -/
theorem IsProcedureASeq.mem_sublevelSet_of_le {g : E → ℝ} {x : E} {y w : ℕ → E}
    (h : IsProcedureASeq g x y w) {k m : ℕ} (hk : y k ∈ sublevelSet g) (hkm : k ≤ m) :
    y m ∈ sublevelSet g :=
  h.eq_of_mem_sublevelSet hk hkm ▸ hk

/-- Fejér nonexpansiveness along any `IsProcedureASeq` trajectory: for every `z ∈ sublevelSet g`
and every `k : ℕ`, `‖y k - z‖ ≤ ‖x - z‖`. -/
theorem IsProcedureASeq.norm_sub_le {g : E → ℝ} {x : E} {y w : ℕ → E}
    (h : IsProcedureASeq g x y w) {z : E} (hz : z ∈ sublevelSet g) (k : ℕ) :
    ‖y k - z‖ ≤ ‖x - z‖ := by
  induction k with
  | zero => rw [h.1]
  | succ k ih =>
    rw [(h.2 k).2]
    split_ifs with hk
    · exact ih
    · exact (norm_procedureAStep_sub_le hk (h.2 k).1 hz).trans ih

/-- Canonical subgradient selector returning an element of `convexSubdiff g y` when nonempty and
`0` otherwise. -/
noncomputable def subdiffSelector (g : E → ℝ) (y : E) : E := by
  classical exact if h : (convexSubdiff g y).Nonempty then h.some else 0

theorem subdiffSelector_def (g : E → ℝ) (y : E) :
    subdiffSelector g y = @dite E (convexSubdiff g y).Nonempty (Classical.propDecidable _)
      (fun h ↦ h.some) (fun _ ↦ 0) := rfl

/-- On a finite-dimensional real inner product space, `subdiffSelector g y ∈ convexSubdiff g y`
whenever `g` is convex on `Set.univ`. -/
theorem subdiffSelector_mem [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (y : E) :
    subdiffSelector g y ∈ convexSubdiff g y := by
  have hne : (convexSubdiff g y).Nonempty := convexSubdiff_nonempty hg y
  rw [subdiffSelector_def, dite_eq_left hne]
  exact hne.some_mem

/-- Canonical Procedure A iterate sequence started at `x`, advancing via `procedureAStep` with
`subdiffSelector g` until hitting `sublevelSet g`. -/
noncomputable def procedureAIter (g : E → ℝ) (x : E) : ℕ → E
  | 0 => x
  | k + 1 => by
      classical exact
        if procedureAIter g x k ∈ sublevelSet g then procedureAIter g x k
        else procedureAStep g (subdiffSelector g (procedureAIter g x k)) (procedureAIter g x k)

@[simp, grind =] theorem procedureAIter_zero (g : E → ℝ) (x : E) :
    procedureAIter g x 0 = x := rfl

theorem procedureAIter_succ (g : E → ℝ) (x : E) (k : ℕ) :
    procedureAIter g x (k + 1) =
      @ite E (procedureAIter g x k ∈ sublevelSet g) (Classical.propDecidable _)
        (procedureAIter g x k)
        (procedureAStep g (subdiffSelector g (procedureAIter g x k)) (procedureAIter g x k)) := rfl

/-- When `procedureAIter g x k ∈ sublevelSet g`, the next iterate stays at
`procedureAIter g x k`. -/
theorem procedureAIter_succ_of_mem {g : E → ℝ} {x : E} {k : ℕ}
    (hk : procedureAIter g x k ∈ sublevelSet g) :
    procedureAIter g x (k + 1) = procedureAIter g x k := by
  rw [procedureAIter_succ, ite_eq_left hk]

/-- When `procedureAIter g x k ∉ sublevelSet g`, the next iterate applies `procedureAStep` with
`subdiffSelector g (procedureAIter g x k)`. -/
theorem procedureAIter_succ_of_notMem {g : E → ℝ} {x : E} {k : ℕ}
    (hk : procedureAIter g x k ∉ sublevelSet g) :
    procedureAIter g x (k + 1) =
      procedureAStep g (subdiffSelector g (procedureAIter g x k)) (procedureAIter g x k) := by
  rw [procedureAIter_succ, ite_eq_right hk]

/-- On a finite-dimensional real inner product space, `procedureAIter g x` paired with
`fun k ↦ subdiffSelector g (procedureAIter g x k)` forms a valid `IsProcedureASeq` whenever `g` is
convex on `Set.univ`. -/
theorem isProcedureASeq_procedureAIter [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (x : E) :
    IsProcedureASeq g x (procedureAIter g x) (fun k ↦ subdiffSelector g (procedureAIter g x k)) :=
  ⟨rfl, fun k ↦ ⟨subdiffSelector_mem hg (procedureAIter g x k), procedureAIter_succ g x k⟩⟩

/-- Canonical stopping index of `procedureAIter g x`: the least `k` with
`procedureAIter g x k ∈ sublevelSet g` if one exists, and `0` otherwise. -/
noncomputable def procedureAStopTime (g : E → ℝ) (x : E) : ℕ := by
  classical exact if h : ∃ k, procedureAIter g x k ∈ sublevelSet g then Nat.find h else 0

theorem procedureAStopTime_def (g : E → ℝ) (x : E) :
    procedureAStopTime g x =
      @dite ℕ (∃ k, procedureAIter g x k ∈ sublevelSet g) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := rfl

@[simp] theorem procedureAStopTime_of_mem {g : E → ℝ} {x : E} (hx : x ∈ sublevelSet g) :
    procedureAStopTime g x = 0 := by
  have hex : ∃ k, procedureAIter g x k ∈ sublevelSet g := ⟨0, by simpa using hx⟩
  rw [procedureAStopTime_def, dite_eq_left hex]
  exact @Nat.find_eq_zero _ (Classical.decPred _) hex |>.mpr (by simpa using hx)

/-- Canonical Procedure A feasibility operator $R(x)$ returning the iterate of `procedureAIter g x`
at `procedureAStopTime g x`. -/
noncomputable def procedureA (g : E → ℝ) (x : E) : E :=
  procedureAIter g x (procedureAStopTime g x)

theorem procedureA_def (g : E → ℝ) (x : E) :
    procedureA g x = procedureAIter g x (procedureAStopTime g x) := rfl

@[simp] theorem procedureA_of_mem {g : E → ℝ} {x : E} (hx : x ∈ sublevelSet g) :
    procedureA g x = x := by
  rw [procedureA_def, procedureAStopTime_of_mem hx, procedureAIter_zero]

end ProcedureASeq

/-! ### 3. Kulikov–Fazylov Finite Termination under Slater's Condition -/

section FiniteTerminationHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma step_tsum_bound {g : E → ℝ} {x : E} {y w : ℕ → E}
    (hseq : IsProcedureASeq g x y w) (hnot : ∀ k, y k ∉ sublevelSet g)
    {c : E} {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.closedBall c ρ ⊆ sublevelSet g) (k : ℕ) :
    Summable (fun j ↦ ‖y (k + j + 1) - y (k + j)‖) ∧
      2 * ρ * (∑' j, ‖y (k + j + 1) - y (k + j)‖) ≤ ‖y k - c‖ ^ 2 := by
  have hstep : ∀ m, 2 * ρ * ‖y (m + 1) - y m‖ ≤ ‖y m - c‖ ^ 2 - ‖y (m + 1) - c‖ ^ 2 := by
    intro m
    have hsucc : y (m + 1) = procedureAStep g (w m) (y m) := by
      rw [(hseq.2 m).2, ite_eq_right (hnot m)]
    have hm := norm_procedureAStep_sub_center_sq_le (hnot m) (hseq.2 m).1 hρ hball
    rw [← hsucc] at hm
    linarith
  have htel : ∀ N, 2 * ρ * (∑ j ∈ Finset.range N, ‖y (k + j + 1) - y (k + j)‖) ≤
      ‖y k - c‖ ^ 2 - ‖y (k + N) - c‖ ^ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hN := hstep (k + N)
      have hidx : k + (N + 1) = k + N + 1 := by omega
      rw [hidx]
      linarith
  have hsum_le : ∀ N, (∑ j ∈ Finset.range N, ‖y (k + j + 1) - y (k + j)‖) ≤
      ‖y k - c‖ ^ 2 / (2 * ρ) := by
    intro N
    rw [le_div_iff₀ (by positivity)]
    have hN := htel N
    have hsq : 0 ≤ ‖y (k + N) - c‖ ^ 2 := sq_nonneg _
    linarith
  have hsumm : Summable (fun j ↦ ‖y (k + j + 1) - y (k + j)‖) :=
    summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hsum_le
  have htsum : (∑' j, ‖y (k + j + 1) - y (k + j)‖) ≤ ‖y k - c‖ ^ 2 / (2 * ρ) :=
    hsumm.tsum_le_of_sum_range_le hsum_le
  rw [le_div_iff₀ (by positivity)] at htsum
  exact ⟨hsumm, by linarith⟩

private lemma norm_sub_limit_le_mul_tsum {g : E → ℝ} {x : E} {y w : ℕ → E}
    (hseq : IsProcedureASeq g x y w) (hnot : ∀ k, y k ∉ sublevelSet g)
    {yBar : E} (hyBar_eq : g yBar = 0) (hy_lim : Tendsto y atTop (𝓝 yBar))
    {c₀ ε : ℝ} (hc₀_pos : 0 < c₀) (hw_low : ∀ k, c₀ ≤ ‖w k‖) (hε_pos : 0 < ε)
    (hsumm : Summable (fun k ↦ ‖y (k + 1) - y k‖))
    {K₀ : ℕ} (hev : ∀ m ≥ K₀, ∃ wBar ∈ convexSubdiff g yBar, ‖w m - wBar‖ < c₀ * ε / 2)
    {k : ℕ} (hk : K₀ ≤ k) :
    ‖y k - yBar‖ ≤ ε * ∑' j, ‖y (k + j + 1) - y (k + j)‖ := by
  have hyBar_mem : yBar ∈ sublevelSet g := mem_sublevelSet_iff.mpr hyBar_eq.le
  have hone : ∀ m ≥ K₀, ‖y m - yBar‖ - ‖y (m + 1) - yBar‖ ≤ ε * ‖y (m + 1) - y m‖ := by
    intro m hm
    obtain ⟨wBar, hwBar_mem, hwBar_dist⟩ := hev m hm
    have hy_pos : 0 < g (y m) := not_le.mp (mem_sublevelSet_iff.not.mp (hnot m))
    have hw_mem : w m ∈ convexSubdiff g (y m) := (hseq.2 m).1
    have hsucc : y (m + 1) = procedureAStep g (w m) (y m) := by
      rw [(hseq.2 m).2, ite_eq_right (hnot m)]
    obtain ⟨_, hw_ne, hw_pos⟩ :=
      subgradient_ne_zero_of_notMem_sublevelSet (hnot m) hyBar_mem hw_mem
    have hsub_bar : inner ℝ wBar (y m - yBar) ≤ g (y m) := by
      have h := mem_convexSubdiff_iff.mp hwBar_mem (y m)
      linarith
    have hcs : inner ℝ (w m - wBar) (y m - yBar) ≤ (c₀ * ε / 2) * ‖y m - yBar‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hwBar_dist.le (norm_nonneg _))
    have hinner_bound : inner ℝ (w m) (y m - yBar) - g (y m) ≤ (c₀ * ε / 2) * ‖y m - yBar‖ := by
      have hsub_in : inner ℝ (w m - wBar) (y m - yBar) =
          inner ℝ (w m) (y m - yBar) - inner ℝ wBar (y m - yBar) := inner_sub_left _ _ _
      linarith
    have hstep_norm : ‖y (m + 1) - y m‖ = 2 * g (y m) / ‖w m‖ := by
      rw [hsucc, norm_procedureAStep_sub_self hy_pos.le hw_ne]
    have hcoef_eq : 4 * g (y m) / ‖w m‖ ^ 2 = (2 / ‖w m‖) * ‖y (m + 1) - y m‖ := by
      rw [hstep_norm]
      field_simp
      ring
    have hcoef_le : 4 * g (y m) / ‖w m‖ ^ 2 ≤ (2 / c₀) * ‖y (m + 1) - y m‖ := by
      rw [hcoef_eq]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) hc₀_pos (hw_low m)) (norm_nonneg _)
    have hsq_eq : ‖y m - yBar‖ ^ 2 - ‖y (m + 1) - yBar‖ ^ 2 =
        (4 * g (y m) / ‖w m‖ ^ 2) * (inner ℝ (w m) (y m - yBar) - g (y m)) := by
      rw [hsucc, norm_procedureAStep_sub_sq_eq g hw_ne (y m) yBar]
      ring
    have hcoef_nonneg : 0 ≤ 4 * g (y m) / ‖w m‖ ^ 2 := by positivity
    have hsq_le : ‖y m - yBar‖ ^ 2 - ‖y (m + 1) - yBar‖ ^ 2 ≤
        ε * ‖y (m + 1) - y m‖ * ‖y m - yBar‖ := by
      have h1 := mul_le_mul_of_nonneg_left hinner_bound hcoef_nonneg
      have h2 : (4 * g (y m) / ‖w m‖ ^ 2) * ((c₀ * ε / 2) * ‖y m - yBar‖) ≤
          ((2 / c₀) * ‖y (m + 1) - y m‖) * ((c₀ * ε / 2) * ‖y m - yBar‖) :=
        mul_le_mul_of_nonneg_right hcoef_le (by positivity)
      have h3 : ((2 / c₀) * ‖y (m + 1) - y m‖) * ((c₀ * ε / 2) * ‖y m - yBar‖) =
          ε * ‖y (m + 1) - y m‖ * ‖y m - yBar‖ := by field_simp
      linarith
    have hfejer : ‖y (m + 1) - yBar‖ ≤ ‖y m - yBar‖ := by
      rw [hsucc]
      exact norm_procedureAStep_sub_le (hnot m) hw_mem hyBar_mem
    have hym_ne : y m ≠ yBar := fun heq ↦ hnot m (heq ▸ hyBar_mem)
    have ha_pos : 0 < ‖y m - yBar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hym_ne)
    have hprod : (‖y m - yBar‖ - ‖y (m + 1) - yBar‖) * ‖y m - yBar‖ ≤
        (ε * ‖y (m + 1) - y m‖) * ‖y m - yBar‖ := by
      nlinarith [norm_nonneg (y (m + 1) - yBar)]
    exact le_of_mul_le_mul_right hprod ha_pos
  have hsumm_shift : Summable (fun j ↦ ‖y (k + j + 1) - y (k + j)‖) :=
    hsumm.comp_injective fun _ _ h ↦ Nat.add_left_cancel h
  have htel : ∀ N, ‖y k - yBar‖ - ‖y (k + N) - yBar‖ ≤
      ε * ∑' j, ‖y (k + j + 1) - y (k + j)‖ := by
    intro N
    have hsum_N : ‖y k - yBar‖ - ‖y (k + N) - yBar‖ ≤
        ε * ∑ j ∈ Finset.range N, ‖y (k + j + 1) - y (k + j)‖ := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, mul_add]
        have hstep := hone (k + N) (by omega)
        have hidx : k + (N + 1) = k + N + 1 := by omega
        rw [hidx]
        linarith
    exact hsum_N.trans (mul_le_mul_of_nonneg_left
      (hsumm_shift.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _) hε_pos.le)
  have hy_shift : Tendsto (fun N ↦ y (k + N)) atTop (𝓝 yBar) := by
    have h := (tendsto_add_atTop_iff_nat k).mpr hy_lim
    simpa only [Nat.add_comm] using h
  have hnorm_zero : Tendsto (fun N ↦ ‖y (k + N) - yBar‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hy_shift
  have hdiff_tendsto :
      Tendsto (fun N ↦ ‖y k - yBar‖ - ‖y (k + N) - yBar‖) atTop (𝓝 ‖y k - yBar‖) := by
    simpa using tendsto_const_nhds.sub hnorm_zero
  exact le_of_tendsto hdiff_tendsto (Eventually.of_forall htel)

private lemma closedBall_affine_subset_sublevelSet {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {yBar z₀ : E} {r t : ℝ} (hyBar : yBar ∈ sublevelSet g)
    (hball : Metric.closedBall z₀ r ⊆ sublevelSet g) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Metric.closedBall ((1 - t) • yBar + t • z₀) (t * r) ⊆ sublevelSet g := by
  intro u hu
  set zt : E := (1 - t) • yBar + t • z₀
  set v : E := z₀ + t⁻¹ • (u - zt)
  have hv_ball : v ∈ Metric.closedBall z₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
    rw [show v - z₀ = t⁻¹ • (u - zt) from add_sub_cancel_left _ _, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht0)]
    calc t⁻¹ * ‖u - zt‖ ≤ t⁻¹ * (t * r) := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr ht0.le)
      _ = r := inv_mul_cancel_left₀ ht0.ne' r
  have hu_eq : (1 - t) • yBar + t • v = u := by
    simp only [v, smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    rw [← add_assoc, add_sub_cancel]
  rw [← hu_eq]
  exact convex_sublevelSet hg hyBar (hball hv_ball) (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)

end FiniteTerminationHelpers

section FiniteTermination

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma eventually_exists_subgradient_approx {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {y w : ℕ → E} {yBar z₀ : E} {R₀ : ℝ}
    (hy_ball : ∀ k, y k ∈ Metric.closedBall z₀ R₀)
    (hw : ∀ k, w k ∈ convexSubdiff g (y k))
    (hy_lim : Tendsto y atTop (𝓝 yBar)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∃ wBar ∈ convexSubdiff g yBar, ‖w k - wBar‖ < η := by
  by_contra hnot_ev
  rw [Filter.not_eventually] at hnot_ev
  push Not at hnot_ev
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hnot_ev
  have hK : IsCompact (Metric.closedBall z₀ R₀) := isCompact_closedBall z₀ R₀
  have hW : IsCompact (⋃ z ∈ Metric.closedBall z₀ R₀, convexSubdiff g z) :=
    isCompact_biUnion_convexSubdiff hg hK
  have hwφ_mem : ∀ j, w (φ j) ∈ ⋃ z ∈ Metric.closedBall z₀ R₀, convexSubdiff g z :=
    fun j ↦ mem_biUnion (hy_ball (φ j)) (hw (φ j))
  obtain ⟨wStar, _, ψ, hψ_mono, hw_lim⟩ := hW.tendsto_subseq hwφ_mem
  have hy_sub : Tendsto (fun m ↦ y (φ (ψ m))) atTop (𝓝 yBar) :=
    hy_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hcl : IsClosed (graph (convexSubdiff g)) :=
    isClosed_graph_convexSubdiff (continuous_of_convexOn_univ hg)
  have hwStar : wStar ∈ convexSubdiff g yBar :=
    hcl.mem_of_tendsto (hy_sub.prodMk_nhds hw_lim) (Eventually.of_forall fun m ↦ hw (φ (ψ m)))
  have hnorm_zero : Tendsto (fun m ↦ ‖w (φ (ψ m)) - wStar‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hw_lim
  have hle : η ≤ 0 :=
    ge_of_tendsto hnorm_zero (Eventually.of_forall fun m ↦ hφ (ψ m) wStar hwStar)
  linarith

private lemma exists_boundary_limit_of_forall_notMem {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {z₀ x : E} {r R₀ : ℝ} {y w : ℕ → E} (hz₀_mem : z₀ ∈ sublevelSet g) (hr_pos : 0 < r)
    (hball₀ : Metric.closedBall z₀ r ⊆ sublevelSet g)
    (hy_ball : ∀ k, y k ∈ Metric.closedBall z₀ R₀) (hseq : IsProcedureASeq g x y w)
    (hnot : ∀ k, y k ∉ sublevelSet g) :
    Summable (fun k ↦ ‖y (k + 1) - y k‖) ∧
      ∃ yBar, Tendsto y atTop (𝓝 yBar) ∧ g yBar = 0 := by
  have hg_cont : Continuous g := continuous_of_convexOn_univ hg
  have hsumm : Summable (fun k ↦ ‖y (k + 1) - y k‖) := by
    simpa using (step_tsum_bound hseq hnot hr_pos hball₀ 0).1
  have hcauchy : CauchySeq y := by
    refine cauchySeq_of_summable_dist ?_
    convert hsumm using 1
    ext k
    rw [dist_eq_norm, norm_sub_rev]
  obtain ⟨yBar, hy_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨M, hM⟩ := exists_norm_le_of_mem_convexSubdiff hg (isCompact_closedBall z₀ R₀)
  have hg_zero : Tendsto (fun k ↦ g (y k)) atTop (𝓝 0) := by
    have hbound : ∀ k, g (y k) ≤ (|M| / 2) * ‖y (k + 1) - y k‖ := by
      intro k
      have hy_pos : 0 < g (y k) := not_le.mp (mem_sublevelSet_iff.not.mp (hnot k))
      have hsucc : y (k + 1) = procedureAStep g (w k) (y k) := by
        rw [(hseq.2 k).2, ite_eq_right (hnot k)]
      obtain ⟨_, hw_ne, _⟩ :=
        subgradient_ne_zero_of_notMem_sublevelSet (hnot k) hz₀_mem (hseq.2 k).1
      have hstep : ‖y (k + 1) - y k‖ = 2 * g (y k) / ‖w k‖ := by
        rw [hsucc, norm_procedureAStep_sub_self hy_pos.le hw_ne]
      have hwk_le : ‖w k‖ ≤ |M| := (hM (y k) (hy_ball k) (w k) (hseq.2 k).1).trans (le_abs_self M)
      have hgy_eq : g (y k) = (‖w k‖ / 2) * ‖y (k + 1) - y k‖ := by
        rw [hstep]
        field_simp
      rw [hgy_eq]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hzero_rhs : Tendsto (fun k ↦ (|M| / 2) * ‖y (k + 1) - y k‖) atTop (𝓝 0) := by
      simpa using hsumm.tendsto_atTop_zero.const_mul (|M| / 2)
    exact squeeze_zero (fun k ↦ (not_le.mp (mem_sublevelSet_iff.not.mp (hnot k))).le)
      hbound hzero_rhs
  exact ⟨hsumm, yBar, hy_lim,
    tendsto_nhds_unique (hg_cont.continuousAt.tendsto.comp hy_lim) hg_zero⟩

/-- Kulikov–Fazylov finite termination for Procedure A sequences: on a finite-dimensional real inner
product space, if `g : E → ℝ` is convex on `Set.univ` and satisfies Slater's strict feasibility
condition `∃ z₀, g z₀ < 0`, then every `IsProcedureASeq` trajectory reaches `sublevelSet g` in
finitely many steps. -/
theorem IsProcedureASeq.exists_mem_sublevelSet {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hslater : ∃ z₀ : E, g z₀ < 0)
    {x : E} {y w : ℕ → E} (hseq : IsProcedureASeq g x y w) :
    ∃ k, y k ∈ sublevelSet g := by
  by_contra! hnot
  obtain ⟨z₀, hz₀_lt⟩ := hslater
  have hz₀_mem : z₀ ∈ sublevelSet g := mem_sublevelSet_iff.mpr hz₀_lt.le
  have hg_cont : Continuous g := continuous_of_convexOn_univ hg
  -- Step 1: Interior ball around z₀, boundedness of y, and uniform positive lower bound on ‖w k‖.
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt hg_cont continuous_const) z₀ hz₀_lt
  set r : ℝ := ε₀ / 2
  have hr_pos : 0 < r := half_pos hε₀_pos
  have hball₀ : Metric.closedBall z₀ r ⊆ sublevelSet g := by
    intro z hz
    have hz_ball : z ∈ Metric.ball z₀ ε₀ :=
      Metric.closedBall_subset_ball (half_lt_self hε₀_pos) hz
    exact mem_sublevelSet_iff.mpr (le_of_lt (hε₀_sub hz_ball))
  set R₀ : ℝ := ‖y 0 - z₀‖
  have hy0_ne : y 0 ≠ z₀ := fun heq ↦ hnot 0 (heq ▸ hz₀_mem)
  have hR₀_pos : 0 < R₀ := norm_pos_iff.mpr (sub_ne_zero.mpr hy0_ne)
  have hy_norm_le : ∀ k, ‖y k - z₀‖ ≤ R₀ := fun k ↦ by
    dsimp only [R₀]
    rw [hseq.1]
    exact hseq.norm_sub_le hz₀_mem k
  have hy_ball : ∀ k, y k ∈ Metric.closedBall z₀ R₀ := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hy_norm_le k
  set c₀ : ℝ := (-g z₀) / R₀
  have hc₀_pos : 0 < c₀ := div_pos (neg_pos.mpr hz₀_lt) hR₀_pos
  have hw_low : ∀ k, c₀ ≤ ‖w k‖ := by
    intro k
    have hy_pos : 0 < g (y k) := not_le.mp (mem_sublevelSet_iff.not.mp (hnot k))
    obtain ⟨hdiff, _, hw_pos⟩ :=
      subgradient_ne_zero_of_notMem_sublevelSet (hnot k) hz₀_mem (hseq.2 k).1
    have hcs : inner ℝ (w k) (y k - z₀) ≤ ‖w k‖ * R₀ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hy_norm_le k) hw_pos.le)
    rw [div_le_iff₀ hR₀_pos]
    linarith
  -- Step 2: Summability of step lengths, convergence y k → yBar with g yBar = 0, and tail sums S k.
  obtain ⟨hsumm, yBar, hy_lim, hyBar_eq⟩ :=
    exists_boundary_limit_of_forall_notMem hg hz₀_mem hr_pos hball₀ hy_ball hseq hnot
  have hyBar_mem : yBar ∈ sublevelSet g := mem_sublevelSet_iff.mpr hyBar_eq.le
  have hyBar_ne : yBar ≠ z₀ := by
    intro heq
    rw [heq] at hyBar_eq
    linarith
  set D : ℝ := ‖yBar - z₀‖
  have hD_pos : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hyBar_ne)
  set S : ℕ → ℝ := fun k ↦ ∑' j, ‖y (k + j + 1) - y (k + j)‖
  have hS_pos : ∀ k, 0 < S k := by
    intro k
    have hy_pos : 0 < g (y k) := not_le.mp (mem_sublevelSet_iff.not.mp (hnot k))
    have hsucc : y (k + 1) = procedureAStep g (w k) (y k) := by
      rw [(hseq.2 k).2, ite_eq_right (hnot k)]
    obtain ⟨_, hw_ne, hw_pos⟩ :=
      subgradient_ne_zero_of_notMem_sublevelSet (hnot k) hz₀_mem (hseq.2 k).1
    have hd0_pos : 0 < ‖y (k + 0 + 1) - y (k + 0)‖ := by
      simp only [Nat.add_zero]
      rw [hsucc, norm_procedureAStep_sub_self hy_pos.le hw_ne]
      positivity
    have hsumm_k := (step_tsum_bound hseq hnot hr_pos hball₀ k).1
    exact hd0_pos.trans_le (hsumm_k.le_tsum 0 fun _ _ ↦ norm_nonneg _)
  have hS_tendsto : Tendsto S atTop (𝓝 0) := by
    have hS_eq : ∀ k, S k = (∑' i, ‖y (i + 1) - y i‖) -
        ∑ i ∈ Finset.range k, ‖y (i + 1) - y i‖ := by
      intro k
      have hsplit := hsumm.sum_add_tsum_nat_add k
      have hcomm : (∑' j, ‖y (j + k + 1) - y (j + k)‖) = S k := by
        dsimp only [S]
        congr 1
        ext j
        rw [Nat.add_comm j k]
      rw [hcomm] at hsplit
      linarith
    have hlim_sub : Tendsto (fun k ↦ (∑' i, ‖y (i + 1) - y i‖) -
        ∑ i ∈ Finset.range k, ‖y (i + 1) - y i‖) atTop
        (𝓝 ((∑' i, ‖y (i + 1) - y i‖) - ∑' i, ‖y (i + 1) - y i‖)) :=
      tendsto_const_nhds.sub hsumm.hasSum.tendsto_sum_nat
    rw [sub_self] at hlim_sub
    exact hlim_sub.congr fun k ↦ (hS_eq k).symm
  -- Step 3 & Step 4: Upper hemicontinuity / closed-graph bound ‖y k - yBar‖ ≤ ε * S k.
  set ε : ℝ := r / (4 * D)
  have hε_pos : 0 < ε := by positivity
  have hev := eventually_exists_subgradient_approx hg hy_ball (fun k ↦ (hseq.2 k).1) hy_lim
    (show 0 < c₀ * ε / 2 by positivity)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
  have hdist_le_S : ∀ k ≥ K₀, ‖y k - yBar‖ ≤ ε * S k := fun k hk ↦
    norm_sub_limit_le_mul_tsum hseq hnot hyBar_eq hy_lim hc₀_pos hw_low hε_pos hsumm hK₀ hk
  -- Step 5: Convex-cone ball around z_t contradicts ‖y k - yBar‖ ≤ (r / (4 * D)) * S k.
  have ht_tendsto : Tendsto (fun k ↦ (r / (2 * D ^ 2)) * S k) atTop (𝓝 0) := by
    simpa using hS_tendsto.const_mul (r / (2 * D ^ 2))
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (ht_tendsto.eventually (gt_mem_nhds zero_lt_one))
  set k : ℕ := max K₀ K₁
  have hk0 : K₀ ≤ k := le_max_left K₀ K₁
  have hk1 : K₁ ≤ k := le_max_right K₀ K₁
  set t : ℝ := (r / (2 * D ^ 2)) * S k
  have hSk_pos : 0 < S k := hS_pos k
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 := (hK₁ k hk1).le
  set zt : E := (1 - t) • yBar + t • z₀
  have hball_t : Metric.closedBall zt (t * r) ⊆ sublevelSet g :=
    closedBall_affine_subset_sublevelSet hg hyBar_mem hball₀ ht_pos ht_le
  have hlow_sq : 2 * (t * r) * S k ≤ ‖y k - zt‖ ^ 2 :=
    (step_tsum_bound hseq hnot (mul_pos ht_pos hr_pos) hball_t k).2
  have hyk_zt : y k - zt = (y k - yBar) + t • (yBar - z₀) := by
    simp only [zt, sub_smul, one_smul, smul_sub]
    abel
  have hnorm_zt : ‖y k - zt‖ ≤ (3 * r / (4 * D)) * S k := by
    have htri : ‖y k - zt‖ ≤ ‖y k - yBar‖ + t * D := by
      rw [hyk_zt]
      have hsmul : ‖t • (yBar - z₀)‖ = t * D := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      linarith [norm_add_le (y k - yBar) (t • (yBar - z₀))]
    have hyk_bar : ‖y k - yBar‖ ≤ (r / (4 * D)) * S k := hdist_le_S k hk0
    have htD : t * D = (r / (2 * D)) * S k := by
      dsimp only [t]
      have hD_ne : D ≠ 0 := hD_pos.ne'
      field_simp
    have hsum_coef : (r / (4 * D)) * S k + (r / (2 * D)) * S k = (3 * r / (4 * D)) * S k := by
      ring
    linarith
  have hup_sq : ‖y k - zt‖ ^ 2 ≤ (9 / 16) * (r ^ 2 / D ^ 2) * S k ^ 2 := by
    have hsq : ‖y k - zt‖ ^ 2 ≤ ((3 * r / (4 * D)) * S k) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_zt 2
    have hring : ((3 * r / (4 * D)) * S k) ^ 2 = (9 / 16) * (r ^ 2 / D ^ 2) * S k ^ 2 := by ring
    linarith
  have hlow_eq : 2 * (t * r) * S k = (r ^ 2 / D ^ 2) * S k ^ 2 := by
    dsimp only [t]
    ring
  have hpos_term : 0 < (r ^ 2 / D ^ 2) * S k ^ 2 := by positivity
  linarith

/-- On a finite-dimensional real inner product space, the canonical iterate sequence
`procedureAIter g x` reaches `sublevelSet g` in finitely many iterations whenever `g` is convex on
`Set.univ` and satisfies Slater's condition `∃ z₀, g z₀ < 0`. -/
theorem exists_procedureAIter_mem_sublevelSet {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hslater : ∃ z₀ : E, g z₀ < 0) (x : E) :
    ∃ k, procedureAIter g x k ∈ sublevelSet g :=
  (isProcedureASeq_procedureAIter hg x).exists_mem_sublevelSet hg hslater

end FiniteTermination

/-! ### 4. Feasibility and Fejér Nonexpansiveness of `procedureA` -/

section ProcedureAProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Under global convexity of `g` and Slater's condition `∃ z₀, g z₀ < 0` on a finite-dimensional
real inner product space, `procedureA g x ∈ sublevelSet g` for every `x : E`. -/
theorem procedureA_mem_sublevelSet {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hslater : ∃ z₀ : E, g z₀ < 0) (x : E) :
    procedureA g x ∈ sublevelSet g := by
  have hex : ∃ k, procedureAIter g x k ∈ sublevelSet g :=
    exists_procedureAIter_mem_sublevelSet hg hslater x
  rw [procedureA_def, procedureAStopTime_def, dite_eq_left hex]
  exact @Nat.find_spec _ (Classical.decPred _) hex

/-- Fejér nonexpansiveness of `procedureA`: on a finite-dimensional real inner product space, if
`g : E → ℝ` is convex on `Set.univ`, then `‖procedureA g x - y‖ ≤ ‖x - y‖` for every `x : E` and
every `y ∈ sublevelSet g`. -/
theorem norm_procedureA_sub_le {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (x : E) {y : E} (hy : y ∈ sublevelSet g) :
    ‖procedureA g x - y‖ ≤ ‖x - y‖ :=
  (isProcedureASeq_procedureAIter hg x).norm_sub_le hy (procedureAStopTime g x)

/-- Combined Fejér nonexpansiveness and feasibility of `procedureA` under global convexity of `g`
and Slater's condition `∃ z₀, g z₀ < 0` on a finite-dimensional real inner product space. -/
theorem procedureA_mem_and_norm_sub_le {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hslater : ∃ z₀ : E, g z₀ < 0) (x : E) :
    (∀ y ∈ sublevelSet g, ‖procedureA g x - y‖ ≤ ‖x - y‖) ∧ procedureA g x ∈ sublevelSet g :=
  ⟨fun _ hy ↦ norm_procedureA_sub_le hg x hy, procedureA_mem_sublevelSet hg hslater x⟩

end ProcedureAProperties

/-! ### 5. Non-Termination Counterexample Without Slater's Condition -/

section NonSlaterCounterexample

/-- Sharpness of Slater's condition (`∃ z₀, g z₀ < 0`) for finite termination and feasibility of
Procedure A: on `EuclideanSpace ℝ (Fin 1)` with convex function `g x = |x 0|`, nonempty closed
convex constraint set `C = sublevelSet g = {0}`, and constant zero operator `A = ofFun 0`
satisfying set-valued continuity, monotonicity on `C`, nonempty compact convex values, nonemptiness
of `mviSolutionSet C A`, and `HasMintySolutionProperty C A`, starting `procedureAIter g` at
`e₀ = EuclideanSpace.single 0 1` produces the period-2 orbit `procedureAIter g e₀ (2 * k) = e₀`
and `procedureAIter g e₀ (2 * k + 1) = -e₀`, so `procedureAIter g e₀ k ∉ sublevelSet g` for all
`k : ℕ`. -/
theorem procedureA_not_terminating_without_slater :
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ |x 0|
    let C : Set (EuclideanSpace ℝ (Fin 1)) := sublevelSet g
    let A : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := ofFun 0
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    ConvexOn ℝ Set.univ g ∧ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      IsSetValuedContinuous A ∧ IsSetMonotoneOn C A ∧
      (∀ z, (A z).Nonempty ∧ IsCompact (A z) ∧ Convex ℝ (A z)) ∧
      (mviSolutionSet C A).Nonempty ∧ HasMintySolutionProperty C A ∧
      (∀ k : ℕ, procedureAIter g e₀ (2 * k) = e₀ ∧ procedureAIter g e₀ (2 * k + 1) = -e₀) ∧
      ∀ k : ℕ, procedureAIter g e₀ k ∉ sublevelSet g := by
  dsimp only
  set g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ |x 0|
  set C : Set (EuclideanSpace ℝ (Fin 1)) := sublevelSet g
  set A : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := ofFun 0
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ C := by simp [C, g]
  have hC_closed : IsClosed C := isClosed_sublevelSet_of_convexOn_univ hg_conv
  have hC_conv : Convex ℝ C := convex_sublevelSet hg_conv
  have hA_cont : IsSetValuedContinuous A := by
    rw [isSetValuedContinuous_ofFun_iff]
    exact continuous_const
  have hA_mono : IsSetMonotoneOn C A := by
    rw [isSetMonotoneOn_ofFun_iff, GameTheory.isMonotoneOperatorOn_iff]
    intro _ _ _ _
    simp
  have hA_vals : ∀ z, (A z).Nonempty ∧ IsCompact (A z) ∧ Convex ℝ (A z) := fun _ ↦
    ⟨⟨0, rfl⟩, isCompact_singleton, convex_singleton 0⟩
  have hsol0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ mviSolutionSet C A := by
    rw [mem_mviSolutionSet_iff, isMVISolution_ofFun_iff, GameTheory.isVariationalInequalitySol_iff]
    exact ⟨h0_mem, fun _ _ ↦ by simp⟩
  have hminty : HasMintySolutionProperty C A :=
    hA_mono.isSetPseudomonotoneOn.hasMintySolutionProperty
  have hext : ∀ u v : EuclideanSpace ℝ (Fin 1), u 0 = v 0 → u = v := by
    intro u v huv
    ext i
    fin_cases i
    exact huv
  have hinner_1 : ∀ u v : EuclideanSpace ℝ (Fin 1), inner ℝ u v = u 0 * v 0 := by
    intro u v
    simp only [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      RCLike.inner_apply, conj_trivial]
    ring
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have hne₀_0 : (-e₀) 0 = -1 := by simp [e₀]
  have hge₀ : g e₀ = 1 := by simp [g, he₀_0]
  have hgne₀ : g (-e₀) = 1 := by simp [g, hne₀_0]
  have he₀_notMem : e₀ ∉ sublevelSet g := by simp [hge₀]
  have hne₀_notMem : -e₀ ∉ sublevelSet g := by simp [hgne₀]
  have hnorm_e₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hsub_e₀ : convexSubdiff g e₀ = {e₀} := by
    ext w
    rw [mem_convexSubdiff_iff, mem_singleton_iff]
    refine ⟨fun hw ↦ hext w e₀ ?_, fun hw y ↦ ?_⟩
    · have h1 := hw 0
      have h2 := hw ((2 : ℝ) • e₀)
      simp only [hinner_1, hge₀, g, PiLp.zero_apply, abs_zero, zero_sub, PiLp.neg_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he₀_0, mul_one] at h1 h2
      norm_num at h2
      linarith
    · rw [hw, hge₀, hinner_1, PiLp.sub_apply, he₀_0]
      have hy : y 0 ≤ |y 0| := le_abs_self (y 0)
      dsimp only [g]
      linarith
  have hsub_ne₀ : convexSubdiff g (-e₀) = {-e₀} := by
    ext w
    rw [mem_convexSubdiff_iff, mem_singleton_iff]
    refine ⟨fun hw ↦ hext w (-e₀) ?_, fun hw y ↦ ?_⟩
    · have h1 := hw 0
      have h2 := hw ((-2 : ℝ) • e₀)
      simp only [hinner_1, hgne₀, g, PiLp.zero_apply, abs_zero, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, he₀_0, hne₀_0, mul_one] at h1 h2
      norm_num at h2
      linarith
    · rw [hw, hgne₀, hinner_1, PiLp.sub_apply, hne₀_0]
      have hy : -y 0 ≤ |y 0| := neg_le_abs (y 0)
      dsimp only [g]
      linarith
  have hsel_e₀ : subdiffSelector g e₀ = e₀ := by
    have hmem := subdiffSelector_mem hg_conv e₀
    rwa [hsub_e₀, mem_singleton_iff] at hmem
  have hsel_ne₀ : subdiffSelector g (-e₀) = -e₀ := by
    have hmem := subdiffSelector_mem hg_conv (-e₀)
    rwa [hsub_ne₀, mem_singleton_iff] at hmem
  have hstep_e₀ : procedureAStep g e₀ e₀ = -e₀ := by
    apply hext
    rw [procedureAStep_apply, hge₀, hnorm_e₀]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he₀_0, hne₀_0]
    ring
  have hstep_ne₀ : procedureAStep g (-e₀) (-e₀) = e₀ := by
    apply hext
    rw [procedureAStep_apply, hgne₀, norm_neg, hnorm_e₀]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he₀_0, hne₀_0]
    ring
  have horbit : ∀ k : ℕ,
      procedureAIter g e₀ (2 * k) = e₀ ∧ procedureAIter g e₀ (2 * k + 1) = -e₀ := by
    intro k
    induction k with
    | zero =>
      refine ⟨rfl, ?_⟩
      have h0_not : procedureAIter g e₀ 0 ∉ sublevelSet g := by
        rw [procedureAIter_zero]
        exact he₀_notMem
      rw [show 2 * 0 + 1 = 0 + 1 from rfl, procedureAIter_succ_of_notMem h0_not,
        procedureAIter_zero, hsel_e₀, hstep_e₀]
    | succ k ih =>
      have hodd_not : procedureAIter g e₀ (2 * k + 1) ∉ sublevelSet g := by
        rw [ih.2]
        exact hne₀_notMem
      have heven : procedureAIter g e₀ (2 * (k + 1)) = e₀ := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
          procedureAIter_succ_of_notMem hodd_not, ih.2, hsel_ne₀, hstep_ne₀]
      have heven_not : procedureAIter g e₀ (2 * (k + 1)) ∉ sublevelSet g := by
        rw [heven]
        exact he₀_notMem
      refine ⟨heven, ?_⟩
      rw [procedureAIter_succ_of_notMem heven_not, heven, hsel_e₀, hstep_e₀]
  have hnever : ∀ k : ℕ, procedureAIter g e₀ k ∉ sublevelSet g := by
    intro k
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [(horbit m).1]
      exact he₀_notMem
    · rw [(horbit m).2]
      exact hne₀_notMem
  exact ⟨hg_conv, ⟨0, h0_mem⟩, hC_closed, hC_conv, hA_cont, hA_mono, hA_vals, ⟨0, hsol0⟩,
    hminty, horbit, hnever⟩

end NonSlaterCounterexample

end Papers.«arxiv_2011_12825»
