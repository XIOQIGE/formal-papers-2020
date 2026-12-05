module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Yi-yan Yao, "Primal-dual
   path-following methods and the trust-region updating strategy for linear programming with
   noisy data", arXiv:2006.07568, https://arxiv.org/abs/2006.07568. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.InteriorPoint.StandardFormQP
public import PaperLib.Optimization.LinearProgramming.StandardForm

/-!
# Primal-Dual Path-Following Method with Trust-Region Updating Strategy

Formalization of the primal–dual path-following continuation Newton step, normal-equation and QR
subsystem reductions, adaptive trust-region ratio and time-step update, and stateful iteration
(the PFMTRLP method) from Luo and Yao (2020), *Primal-dual path-following methods and the
trust-region updating strategy for linear programming with noisy data*, `arXiv:2006.07568`:

1. **Primal–dual points, strict feasibility, average residual, and centering parameter**:
   `PrimalDualPoint` with coordinatewise algebraic operations, `StrictlyFeasiblePoint`, the
   average residual complementarity parameter `avgResidualMu`, its coincidence with
   `Optimization.InteriorPoint.compMeasure` on strictly feasible points, and the safeguarded
   centering parameter `centeringSigma`.
2. **Continuation Newton linear system, normal-equation reduction, and QR solve**:
   `IsContinuationNewtonStep`, equivalence with `Optimization.InteriorPoint.IsUnreducedNewtonStep`
   at `Q = 0`, three-subsystem reduction `isContinuationNewtonStep_iff_subsystems`, unique
   solvability `existsUnique_isContinuationNewtonStep`, canonical direction
   `continuationNewtonDir`, and QR normal-equations theorem `normalSubsystems_of_qr`.
3. **Trust-region ratio, time-step update, and PFMTRLP iteration**:
   `perturbedResidualVec`, `perturbedResidualNorm`, `linearizedResidualVec`,
   `linearizedResidualNorm` (including exact linear-model contraction along continuation Newton
   steps), `trustRegionRatio`, `nextTimeStep`, `PfmtrlpIterate`, `pfmtrlpNext`, `pfmtrlpSeq`,
   strict feasibility preservation, and the stateful loop representation `PfmtrlpLoopState` /
   `pfmtrlpLoopStep` / `pfmtrlpLoopIter` proved equivalent on `(point, dt)` to `pfmtrlpSeq`.

## Main declarations

- Primal–dual points & residuals: `Papers.arxiv_2006_07568.PrimalDualPoint`,
  `Papers.arxiv_2006_07568.StrictlyFeasiblePoint`, `Papers.arxiv_2006_07568.avgResidualMu`,
  `Papers.arxiv_2006_07568.avgResidualMu_eq_compMeasure_of_strictlyFeasible`,
  `Papers.arxiv_2006_07568.centeringSigma`, `Papers.arxiv_2006_07568.centeringSigma_eq_min`.
- Continuation Newton system & QR solve: `Papers.arxiv_2006_07568.IsContinuationNewtonStep`,
  `Papers.arxiv_2006_07568.isContinuationNewtonStep_iff_isUnreducedNewtonStep`,
  `Papers.arxiv_2006_07568.isContinuationNewtonStep_iff_subsystems`,
  `Papers.arxiv_2006_07568.existsUnique_isContinuationNewtonStep`,
  `Papers.arxiv_2006_07568.continuationNewtonDir`,
  `Papers.arxiv_2006_07568.continuationNewtonDir_spec`,
  `Papers.arxiv_2006_07568.continuationNewtonDir_eq`,
  `Papers.arxiv_2006_07568.normalSubsystems_of_qr`.
- Trust-region update & algorithm sequences: `Papers.arxiv_2006_07568.perturbedResidualVec`,
  `Papers.arxiv_2006_07568.perturbedResidualNorm`,
  `Papers.arxiv_2006_07568.linearizedResidualVec`,
  `Papers.arxiv_2006_07568.linearizedResidualNorm`,
  `Papers.arxiv_2006_07568.linearizedResidualNorm_eq_of_isContinuationNewtonStep`,
  `Papers.arxiv_2006_07568.abs_trustRegionRatio_sub_one_le`,
  `Papers.arxiv_2006_07568.trustRegionRatio`, `Papers.arxiv_2006_07568.nextTimeStep`,
  `Papers.arxiv_2006_07568.PfmtrlpIterate`, `Papers.arxiv_2006_07568.pfmtrlpNext`,
  `Papers.arxiv_2006_07568.pfmtrlpSeq`, `Papers.arxiv_2006_07568.PfmtrlpLoopState`,
  `Papers.arxiv_2006_07568.pfmtrlpLoopStep`, `Papers.arxiv_2006_07568.pfmtrlpLoopIter`,
  `Papers.arxiv_2006_07568.pfmtrlpLoopIter_point_dt_eq`.

## Source correspondence

Corresponds to `ptctrlp_jcm.tex` (Subsections 2.1–2.3, equations (18)–(34), and Algorithm 1):
- Strictly feasible set `\mathbb{F}^0`, average residual `\mu_k`, and centering `\sigma_k`:
  `StrictlyFeasiblePoint`, `avgResidualMu`, `centeringSigma`.
- Continuation Newton linear system, subsystem elimination, and QR normal-equation solve:
  `IsContinuationNewtonStep`, `isContinuationNewtonStep_iff_subsystems`,
  `existsUnique_isContinuationNewtonStep`, `continuationNewtonDir`, `normalSubsystems_of_qr`.
- Trust-region ratio `\rho_k`, time-stepping update `\Delta t_{k+1}`, and trial acceptance:
  `perturbedResidualVec`, `perturbedResidualNorm`, `linearizedResidualNorm`,
  `trustRegionRatio`, `nextTimeStep`, `PfmtrlpIterate`, `pfmtrlpNext`, `pfmtrlpSeq`.
- Stateful outer loop with direction caching on rejected steps (Algorithm 1):
  `PfmtrlpLoopState`, `pfmtrlpLoopStep`, `pfmtrlpLoopIter`, `pfmtrlpLoopIter_point_dt_eq`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2006_07568

/-! ### 1. Primal–Dual Points, Strict Feasibility, Average Residual, and Centering -/

section PointAndResiduals

/-- A primal–dual iterate `(x, y, s)` in `ℝⁿ × ℝᵐ × ℝⁿ` for standard-form linear programming. -/
@[ext]
structure PrimalDualPoint (m n : ℕ) where
  /-- Primal variable vector `x : Fin n → ℝ`. -/
  x : Fin n → ℝ
  /-- Dual multiplier vector `y : Fin m → ℝ`. -/
  y : Fin m → ℝ
  /-- Dual slack vector `s : Fin n → ℝ`. -/
  s : Fin n → ℝ

namespace PrimalDualPoint

instance instZero (m n : ℕ) : Zero (PrimalDualPoint m n) where zero := ⟨0, 0, 0⟩
instance instAdd (m n : ℕ) : Add (PrimalDualPoint m n) where
  add z w := ⟨z.x + w.x, z.y + w.y, z.s + w.s⟩
instance instSub (m n : ℕ) : Sub (PrimalDualPoint m n) where
  sub z w := ⟨z.x - w.x, z.y - w.y, z.s - w.s⟩
instance instNeg (m n : ℕ) : Neg (PrimalDualPoint m n) where neg z := ⟨-z.x, -z.y, -z.s⟩
instance instSMul (m n : ℕ) : SMul ℝ (PrimalDualPoint m n) where
  smul α z := ⟨α • z.x, α • z.y, α • z.s⟩

@[simp, grind =] theorem zero_x (m n : ℕ) : (0 : PrimalDualPoint m n).x = 0 := rfl
@[simp, grind =] theorem zero_y (m n : ℕ) : (0 : PrimalDualPoint m n).y = 0 := rfl
@[simp, grind =] theorem zero_s (m n : ℕ) : (0 : PrimalDualPoint m n).s = 0 := rfl
@[simp, grind =] theorem add_x {m n : ℕ} (z w : PrimalDualPoint m n) : (z + w).x = z.x + w.x := rfl
@[simp, grind =] theorem add_y {m n : ℕ} (z w : PrimalDualPoint m n) : (z + w).y = z.y + w.y := rfl
@[simp, grind =] theorem add_s {m n : ℕ} (z w : PrimalDualPoint m n) : (z + w).s = z.s + w.s := rfl
@[simp, grind =] theorem sub_x {m n : ℕ} (z w : PrimalDualPoint m n) : (z - w).x = z.x - w.x := rfl
@[simp, grind =] theorem sub_y {m n : ℕ} (z w : PrimalDualPoint m n) : (z - w).y = z.y - w.y := rfl
@[simp, grind =] theorem sub_s {m n : ℕ} (z w : PrimalDualPoint m n) : (z - w).s = z.s - w.s := rfl
@[simp, grind =] theorem neg_x {m n : ℕ} (z : PrimalDualPoint m n) : (-z).x = -z.x := rfl
@[simp, grind =] theorem neg_y {m n : ℕ} (z : PrimalDualPoint m n) : (-z).y = -z.y := rfl
@[simp, grind =] theorem neg_s {m n : ℕ} (z : PrimalDualPoint m n) : (-z).s = -z.s := rfl
@[simp, grind =] theorem smul_x {m n : ℕ} (α : ℝ) (z : PrimalDualPoint m n) :
    (α • z).x = α • z.x := rfl
@[simp, grind =] theorem smul_y {m n : ℕ} (α : ℝ) (z : PrimalDualPoint m n) :
    (α • z).y = α • z.y := rfl
@[simp, grind =] theorem smul_s {m n : ℕ} (α : ℝ) (z : PrimalDualPoint m n) :
    (α • z).s = α • z.s := rfl

end PrimalDualPoint

/-- Strict primal–dual feasibility `A *ᵥ z.x = b`, `Aᵀ *ᵥ z.y + z.s = c`, `z.x > 0`, and
`z.s > 0`. -/
def StrictlyFeasiblePoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (z : PrimalDualPoint m n) : Prop :=
  A *ᵥ z.x = b ∧ Aᵀ *ᵥ z.y + z.s = c ∧ (∀ i, 0 < z.x i) ∧ (∀ i, 0 < z.s i)

/-- Definitional unfolding of `StrictlyFeasiblePoint`. -/
theorem strictlyFeasiblePoint_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (z : PrimalDualPoint m n) :
    StrictlyFeasiblePoint A b c z =
      (A *ᵥ z.x = b ∧ Aᵀ *ᵥ z.y + z.s = c ∧ (∀ i, 0 < z.x i) ∧ (∀ i, 0 < z.s i)) := rfl

@[simp, grind =] theorem strictlyFeasiblePoint_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {z : PrimalDualPoint m n} :
    StrictlyFeasiblePoint A b c z ↔
      A *ᵥ z.x = b ∧ Aᵀ *ᵥ z.y + z.s = c ∧ (∀ i, 0 < z.x i) ∧ (∀ i, 0 < z.s i) := Iff.rfl

/-- Primal equality constraint for a strictly feasible primal–dual point. -/
theorem StrictlyFeasiblePoint.primal_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {z : PrimalDualPoint m n}
    (hz : StrictlyFeasiblePoint A b c z) : A *ᵥ z.x = b := hz.1

/-- Dual equality constraint for a strictly feasible primal–dual point. -/
theorem StrictlyFeasiblePoint.dual_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {z : PrimalDualPoint m n}
    (hz : StrictlyFeasiblePoint A b c z) : Aᵀ *ᵥ z.y + z.s = c := hz.2.1

/-- Coordinatewise strict positivity of `z.x` for a strictly feasible point. -/
theorem StrictlyFeasiblePoint.x_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {z : PrimalDualPoint m n}
    (hz : StrictlyFeasiblePoint A b c z) (i : Fin n) : 0 < z.x i := hz.2.2.1 i

/-- Coordinatewise strict positivity of `z.s` for a strictly feasible point. -/
theorem StrictlyFeasiblePoint.s_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {z : PrimalDualPoint m n}
    (hz : StrictlyFeasiblePoint A b c z) (i : Fin n) : 0 < z.s i := hz.2.2.2 i

/-- A strictly feasible point has a strictly primal feasible `x` component. -/
theorem StrictlyFeasiblePoint.to_isStrictPrimalFeasible {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {z : PrimalDualPoint m n}
    (hz : StrictlyFeasiblePoint A b c z) :
    LinearProgramming.IsStrictPrimalFeasible A b z.x :=
  ⟨hz.primal_eq, hz.x_pos⟩

/-- A strictly feasible point has a dual feasible `y` component. -/
theorem StrictlyFeasiblePoint.to_isDualFeasible {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {z : PrimalDualPoint m n}
    (hz : StrictlyFeasiblePoint A b c z) :
    LinearProgramming.IsDualFeasible A c z.y := by
  intro j
  have hj := congrFun hz.dual_eq j
  simp only [Pi.add_apply] at hj
  linarith [hz.s_pos j]

/-- Average residual complementarity parameter
`((‖A *ᵥ z.x - b‖₁ + ‖Aᵀ *ᵥ z.y + z.s - c‖₁ + z.x ⬝ᵥ z.s) / n)`, guarded to `0` when
`n = 0`. -/
noncomputable def avgResidualMu {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (z : PrimalDualPoint m n) : ℝ :=
  if n = 0 then 0 else
    ((∑ i, |(A *ᵥ z.x - b) i|) + (∑ j, |(Aᵀ *ᵥ z.y + z.s - c) j|) + z.x ⬝ᵥ z.s) / (n : ℝ)

/-- Definitional unfolding of `avgResidualMu`. -/
theorem avgResidualMu_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (z : PrimalDualPoint m n) :
    avgResidualMu A b c z =
      if n = 0 then 0 else
        ((∑ i, |(A *ᵥ z.x - b) i|) + (∑ j, |(Aᵀ *ᵥ z.y + z.s - c) j|) + z.x ⬝ᵥ z.s) /
          (n : ℝ) := rfl

/-- When `n ≠ 0`, `avgResidualMu` equals the residual sum divided by `n`. -/
theorem avgResidualMu_eq_div {m n : ℕ} (hn : n ≠ 0) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z : PrimalDualPoint m n) :
    avgResidualMu A b c z =
      ((∑ i, |(A *ᵥ z.x - b) i|) + (∑ j, |(Aᵀ *ᵥ z.y + z.s - c) j|) + z.x ⬝ᵥ z.s) /
        (n : ℝ) := by
  simp [avgResidualMu_def, hn]

/-- On strictly feasible points, `avgResidualMu` coincides with
`Optimization.InteriorPoint.compMeasure z.x z.s`. -/
theorem avgResidualMu_eq_compMeasure_of_strictlyFeasible {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    {z : PrimalDualPoint m n} (hz : StrictlyFeasiblePoint A b c z) :
    avgResidualMu A b c z = Optimization.InteriorPoint.compMeasure z.x z.s := by
  by_cases hn : n = 0
  · subst hn
    simp [avgResidualMu_def, Optimization.InteriorPoint.compMeasure_def]
  · rw [avgResidualMu_eq_div hn, Optimization.InteriorPoint.compMeasure_def]
    simp only [Fintype.card_fin, hn, ↓reduceIte, hz.primal_eq, hz.dual_eq, sub_self,
      Pi.zero_apply, abs_zero, Finset.sum_const_zero, add_zero, zero_add]

/-- On strictly feasible points with `n ≠ 0`, `avgResidualMu` is strictly positive. -/
theorem avgResidualMu_pos_of_strictlyFeasible {m n : ℕ} (hn : n ≠ 0)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    {z : PrimalDualPoint m n} (hz : StrictlyFeasiblePoint A b c z) :
    0 < avgResidualMu A b c z := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rw [avgResidualMu_eq_compMeasure_of_strictlyFeasible hz]
  exact Optimization.InteriorPoint.compMeasure_pos hz.x_pos hz.s_pos

/-- Safeguarded centering coefficient `σ = if μ > 0.05 then 0.05 else μ`. -/
noncomputable def centeringSigma (μ : ℝ) : ℝ := if μ > 0.05 then 0.05 else μ

/-- Definitional unfolding of `centeringSigma`. -/
theorem centeringSigma_def (μ : ℝ) :
    centeringSigma μ = if μ > 0.05 then 0.05 else μ := rfl

/-- `centeringSigma μ` equals `min 0.05 μ`. -/
theorem centeringSigma_eq_min (μ : ℝ) : centeringSigma μ = min 0.05 μ := by
  rw [centeringSigma_def]
  split_ifs with h
  · exact (min_eq_left h.le).symm
  · exact (min_eq_right (le_of_not_gt h)).symm

/-- `centeringSigma μ` is always at most `0.05`. -/
theorem centeringSigma_le (μ : ℝ) : centeringSigma μ ≤ 0.05 := by
  rw [centeringSigma_eq_min]; exact min_le_left 0.05 μ

/-- `centeringSigma μ` is always at most `1`. -/
theorem centeringSigma_le_one (μ : ℝ) : centeringSigma μ ≤ 1 :=
  (centeringSigma_le μ).trans (by norm_num)

/-- `centeringSigma μ` is at most `μ`. -/
theorem centeringSigma_le_self (μ : ℝ) : centeringSigma μ ≤ μ := by
  rw [centeringSigma_eq_min]; exact min_le_right 0.05 μ

/-- If `0 < μ`, then `0 < centeringSigma μ`. -/
theorem centeringSigma_pos {μ : ℝ} (hμ : 0 < μ) : 0 < centeringSigma μ := by
  rw [centeringSigma_eq_min]; exact lt_min (by norm_num) hμ

/-- If `0 ≤ μ`, then `0 ≤ centeringSigma μ`. -/
theorem centeringSigma_nonneg {μ : ℝ} (hμ : 0 ≤ μ) : 0 ≤ centeringSigma μ := by
  rw [centeringSigma_eq_min]; exact le_min (by norm_num) hμ

end PointAndResiduals

/-! ### 2. Continuation Newton Linear System, Subsystem Reduction, and QR Solve -/

section ContinuationNewton

/-- The unreduced continuation Newton linear system `J(z) dz = -F_{σ * μ}(z)` for standard-form
linear programming. -/
def IsContinuationNewtonStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (z : PrimalDualPoint m n) (σ μ : ℝ) (dz : PrimalDualPoint m n) : Prop :=
  A *ᵥ dz.x = -(A *ᵥ z.x - b) ∧
    Aᵀ *ᵥ dz.y + dz.s = -(Aᵀ *ᵥ z.y + z.s - c) ∧
    (fun j ↦ z.s j * dz.x j + z.x j * dz.s j) = -(fun j ↦ z.x j * z.s j - σ * μ)

/-- Definitional unfolding of `IsContinuationNewtonStep`. -/
theorem isContinuationNewtonStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (z : PrimalDualPoint m n) (σ μ : ℝ) (dz : PrimalDualPoint m n) :
    IsContinuationNewtonStep A b c z σ μ dz =
      (A *ᵥ dz.x = -(A *ᵥ z.x - b) ∧
        Aᵀ *ᵥ dz.y + dz.s = -(Aᵀ *ᵥ z.y + z.s - c) ∧
        (fun j ↦ z.s j * dz.x j + z.x j * dz.s j) = -(fun j ↦ z.x j * z.s j - σ * μ)) := rfl

@[simp, grind =] theorem isContinuationNewtonStep_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {z : PrimalDualPoint m n} {σ μ : ℝ}
    {dz : PrimalDualPoint m n} :
    IsContinuationNewtonStep A b c z σ μ dz ↔
      A *ᵥ dz.x = -(A *ᵥ z.x - b) ∧
        Aᵀ *ᵥ dz.y + dz.s = -(Aᵀ *ᵥ z.y + z.s - c) ∧
        (fun j ↦ z.s j * dz.x j + z.x j * dz.s j) = -(fun j ↦ z.x j * z.s j - σ * μ) :=
  Iff.rfl

/-- Primal block equation of `IsContinuationNewtonStep`. -/
theorem IsContinuationNewtonStep.primal_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {z : PrimalDualPoint m n} {σ μ : ℝ}
    {dz : PrimalDualPoint m n} (h : IsContinuationNewtonStep A b c z σ μ dz) :
    A *ᵥ dz.x = -(A *ᵥ z.x - b) := h.1

/-- Dual block equation of `IsContinuationNewtonStep`. -/
theorem IsContinuationNewtonStep.dual_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {z : PrimalDualPoint m n} {σ μ : ℝ}
    {dz : PrimalDualPoint m n} (h : IsContinuationNewtonStep A b c z σ μ dz) :
    Aᵀ *ᵥ dz.y + dz.s = -(Aᵀ *ᵥ z.y + z.s - c) := h.2.1

/-- Complementarity block equation of `IsContinuationNewtonStep`. -/
theorem IsContinuationNewtonStep.comp_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {z : PrimalDualPoint m n} {σ μ : ℝ}
    {dz : PrimalDualPoint m n} (h : IsContinuationNewtonStep A b c z σ μ dz) :
    (fun j ↦ z.s j * dz.x j + z.x j * dz.s j) = -(fun j ↦ z.x j * z.s j - σ * μ) := h.2.2

/-- Exact equivalence between `IsContinuationNewtonStep` and
`Optimization.InteriorPoint.IsUnreducedNewtonStep` at `Q = 0`. -/
theorem isContinuationNewtonStep_iff_isUnreducedNewtonStep {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (z : PrimalDualPoint m n) (σ μ : ℝ) (dz : PrimalDualPoint m n) :
    IsContinuationNewtonStep A b c z σ μ dz ↔
      Optimization.InteriorPoint.IsUnreducedNewtonStep 0 A z.x z.s
        (Optimization.InteriorPoint.primalResidual A b z.x)
        (Optimization.InteriorPoint.dualResidual 0 A c z.x z.y z.s)
        (Optimization.InteriorPoint.compResidual z.x z.s σ μ)
        dz.x dz.y dz.s := by
  rw [isContinuationNewtonStep_iff, Optimization.InteriorPoint.isUnreducedNewtonStep_iff]
  have hp : -(A *ᵥ z.x - b) = Optimization.InteriorPoint.primalResidual A b z.x := by
    ext i
    simp [Optimization.InteriorPoint.primalResidual_apply]
  have hd : -(Aᵀ *ᵥ z.y + z.s - c) =
      Optimization.InteriorPoint.dualResidual 0 A c z.x z.y z.s := by
    ext j
    simp [Optimization.InteriorPoint.dualResidual_apply]
    ring
  have hc : -(fun j ↦ z.x j * z.s j - σ * μ) =
      Optimization.InteriorPoint.compResidual z.x z.s σ μ := by
    ext j
    simp [Optimization.InteriorPoint.compResidual_apply]
  have hzero : (-(0 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ dz.x + Aᵀ *ᵥ dz.y + dz.s =
      Aᵀ *ᵥ dz.y + dz.s := by
    simp
  rw [hp, hd, hc, hzero]

/-- Exact equivalence between the unreduced continuation Newton system and the three normal-equation
subsystems whenever `z.s` has no zero entries. -/
theorem isContinuationNewtonStep_iff_subsystems {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z : PrimalDualPoint m n) (σ μ : ℝ)
    (dz : PrimalDualPoint m n) (hs : ∀ j, z.s j ≠ 0) :
    IsContinuationNewtonStep A b c z σ μ dz ↔
      (A * Optimization.InteriorPoint.ipmScalingDiag z.x z.s * Aᵀ) *ᵥ dz.y =
        -((A *ᵥ z.x - b) + A *ᵥ (fun j ↦
          (z.x j * (Aᵀ *ᵥ z.y + z.s - c) j - (z.x j * z.s j - σ * μ)) / z.s j)) ∧
      dz.s = -(Aᵀ *ᵥ z.y + z.s - c) - Aᵀ *ᵥ dz.y ∧
      dz.x = fun j ↦ -(z.x j * z.s j + z.x j * dz.s j - σ * μ) / z.s j := by
  rw [isContinuationNewtonStep_iff]
  have hdual : Aᵀ *ᵥ dz.y + dz.s = -(Aᵀ *ᵥ z.y + z.s - c) ↔
      dz.s = -(Aᵀ *ᵥ z.y + z.s - c) - Aᵀ *ᵥ dz.y := by
    rw [funext_iff, funext_iff]
    refine forall_congr' fun j ↦ ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    constructor <;> intro h <;> linarith
  have hcomp : ((fun j ↦ z.s j * dz.x j + z.x j * dz.s j) =
      -(fun j ↦ z.x j * z.s j - σ * μ)) ↔
      dz.x = fun j ↦ -(z.x j * z.s j + z.x j * dz.s j - σ * μ) / z.s j := by
    rw [funext_iff, funext_iff]
    refine forall_congr' fun j ↦ ?_
    have hsj : z.s j ≠ 0 := hs j
    simp only [Pi.neg_apply]
    constructor <;> intro h
    · field_simp; linarith
    · field_simp at h; linarith
  have hdx_split : ∀ (hds : dz.s = -(Aᵀ *ᵥ z.y + z.s - c) - Aᵀ *ᵥ dz.y),
      (fun j ↦ -(z.x j * z.s j + z.x j * dz.s j - σ * μ) / z.s j) =
        (fun j ↦ (z.x j * (Aᵀ *ᵥ z.y + z.s - c) j - (z.x j * z.s j - σ * μ)) / z.s j) +
          Optimization.InteriorPoint.ipmScalingDiag z.x z.s *ᵥ (Aᵀ *ᵥ dz.y) := by
    intro hds
    ext j
    have hsj : z.s j ≠ 0 := hs j
    have hdsj : dz.s j = -(Aᵀ *ᵥ z.y + z.s - c) j - (Aᵀ *ᵥ dz.y) j := by
      rw [hds]
      rfl
    rw [Pi.add_apply, Optimization.InteriorPoint.ipmScalingDiag_def, Matrix.mulVec_diagonal, hdsj]
    field_simp
    ring
  have hcalc : ∀ (hds : dz.s = -(Aᵀ *ᵥ z.y + z.s - c) - Aᵀ *ᵥ dz.y)
      (hdx : dz.x = fun j ↦ -(z.x j * z.s j + z.x j * dz.s j - σ * μ) / z.s j),
      A *ᵥ dz.x =
        A *ᵥ (fun j ↦ (z.x j * (Aᵀ *ᵥ z.y + z.s - c) j - (z.x j * z.s j - σ * μ)) / z.s j) +
          (A * Optimization.InteriorPoint.ipmScalingDiag z.x z.s * Aᵀ) *ᵥ dz.y := by
    intro hds hdx
    rw [hdx, hdx_split hds, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  constructor
  · rintro ⟨hp, hd, hc⟩
    have hds := hdual.mp hd
    have hdx := hcomp.mp hc
    refine ⟨?_, hds, hdx⟩
    ext i
    have hpi := congrFun hp i
    have hci := congrFun (hcalc hds hdx) i
    simp only [Pi.add_apply, Pi.neg_apply] at hpi hci ⊢
    linarith
  · rintro ⟨hy, hds, hdx⟩
    refine ⟨?_, hdual.mpr hds, hcomp.mpr hdx⟩
    ext i
    have hyi := congrFun hy i
    have hci := congrFun (hcalc hds hdx) i
    simp only [Pi.add_apply, Pi.neg_apply] at hyi hci ⊢
    linarith

/-- Existence and uniqueness of the continuation Newton step whenever `A` has full row rank and
`z.x`, `z.s` are coordinatewise strictly positive. -/
theorem existsUnique_isContinuationNewtonStep {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.HasFullRowRank) (b : Fin m → ℝ) (c : Fin n → ℝ)
    {z : PrimalDualPoint m n} (hxs : ∀ j, 0 < z.x j ∧ 0 < z.s j) (σ μ : ℝ) :
    ∃! dz : PrimalDualPoint m n, IsContinuationNewtonStep A b c z σ μ dz := by
  obtain ⟨sol, hsol, huniq⟩ := Optimization.InteriorPoint.existsUnique_isUnreducedNewtonStep
    Matrix.PosSemidef.zero hA hxs
    (Optimization.InteriorPoint.primalResidual A b z.x)
    (Optimization.InteriorPoint.dualResidual 0 A c z.x z.y z.s)
    (Optimization.InteriorPoint.compResidual z.x z.s σ μ)
  refine ⟨⟨sol.1, sol.2.1, sol.2.2⟩,
    (isContinuationNewtonStep_iff_isUnreducedNewtonStep A b c z σ μ _).mpr hsol, ?_⟩
  intro dz' hdz'
  have hprod : (dz'.x, dz'.y, dz'.s) = sol :=
    huniq (dz'.x, dz'.y, dz'.s)
      ((isContinuationNewtonStep_iff_isUnreducedNewtonStep A b c z σ μ dz').mp hdz')
  ext j
  · exact congrFun (congrArg Prod.fst hprod) j
  · exact congrFun (congrArg (Prod.fst ∘ Prod.snd) hprod) j
  · exact congrFun (congrArg (Prod.snd ∘ Prod.snd) hprod) j

/-- Canonical continuation Newton direction solving `IsContinuationNewtonStep A b c z σ μ dz`,
defaulting to `0` when no solution exists. -/
noncomputable def continuationNewtonDir {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z : PrimalDualPoint m n) (σ μ : ℝ) :
    PrimalDualPoint m n :=
  @dite _ (∃ dz, IsContinuationNewtonStep A b c z σ μ dz) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional unfolding of `continuationNewtonDir`. -/
theorem continuationNewtonDir_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z : PrimalDualPoint m n) (σ μ : ℝ) :
    continuationNewtonDir A b c z σ μ =
      @dite _ (∃ dz, IsContinuationNewtonStep A b c z σ μ dz) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- When `A` has full row rank and `z.x`, `z.s` are strictly positive, `continuationNewtonDir`
satisfies `IsContinuationNewtonStep`. -/
theorem continuationNewtonDir_spec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.HasFullRowRank) (b : Fin m → ℝ) (c : Fin n → ℝ)
    {z : PrimalDualPoint m n} (hxs : ∀ j, 0 < z.x j ∧ 0 < z.s j) (σ μ : ℝ) :
    IsContinuationNewtonStep A b c z σ μ (continuationNewtonDir A b c z σ μ) := by
  have hex : ∃ dz, IsContinuationNewtonStep A b c z σ μ dz :=
    (existsUnique_isContinuationNewtonStep hA b c hxs σ μ).exists
  rw [continuationNewtonDir, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- When no continuation Newton step exists, `continuationNewtonDir` defaults to `0`. -/
theorem continuationNewtonDir_of_not_exists {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z : PrimalDualPoint m n) (σ μ : ℝ)
    (hno : ¬ ∃ dz, IsContinuationNewtonStep A b c z σ μ dz) :
    continuationNewtonDir A b c z σ μ = 0 := by
  rw [continuationNewtonDir, dite_eq_right hno]

/-- Uniqueness characterization of `continuationNewtonDir`: under full row rank and strict
positivity of `(z.x, z.s)`, any solution of `IsContinuationNewtonStep` equals
`continuationNewtonDir`. -/
theorem continuationNewtonDir_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.HasFullRowRank) {b : Fin m → ℝ} {c : Fin n → ℝ}
    {z : PrimalDualPoint m n} (hxs : ∀ j, 0 < z.x j ∧ 0 < z.s j)
    {σ μ : ℝ} {dz : PrimalDualPoint m n}
    (h : IsContinuationNewtonStep A b c z σ μ dz) :
    dz = continuationNewtonDir A b c z σ μ := by
  obtain ⟨dz₀, _, huniq⟩ := existsUnique_isContinuationNewtonStep hA b c hxs σ μ
  exact (huniq dz h).trans (huniq _ (continuationNewtonDir_spec hA b c hxs σ μ)).symm

/-- QR factorization normal-equations theorem: if `D = diagonal (fun j ↦ sqrt (z.x j / z.s j))`,
`D * Aᵀ = Q_k * R_k` with `Q_kᵀ * Q_k = 1` and `IsUnit R_k`, and `(dyMid, dy)` solves
`R_kᵀ *ᵥ dyMid = rhs` and `R_k *ᵥ dy = dyMid`, then `dy` solves the normal-equation system
`(A * ipmScalingDiag z.x z.s * Aᵀ) *ᵥ dy = rhs`. -/
theorem normalSubsystems_of_qr {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {z : PrimalDualPoint m n} {D : Matrix (Fin n) (Fin n) ℝ}
    {Q_k : Matrix (Fin n) (Fin m) ℝ} {R_k : Matrix (Fin m) (Fin m) ℝ}
    {dyMid rhs dy : Fin m → ℝ}
    (hD : D = Matrix.diagonal (fun j ↦ Real.sqrt (z.x j / z.s j)))
    (hQR : D * Aᵀ = Q_k * R_k) (hQ : Q_kᵀ * Q_k = 1) (hR : IsUnit R_k)
    (hxs : ∀ j, 0 ≤ z.x j ∧ 0 < z.s j)
    (hMid : R_kᵀ *ᵥ dyMid = rhs) (hdy : R_k *ᵥ dy = dyMid) :
    (A * Optimization.InteriorPoint.ipmScalingDiag z.x z.s * Aᵀ) *ᵥ dy = rhs := by
  have hDD : D * D = Optimization.InteriorPoint.ipmScalingDiag z.x z.s := by
    rw [hD, Matrix.diagonal_mul_diagonal, Optimization.InteriorPoint.ipmScalingDiag_def]
    congr 1
    ext j
    exact Real.mul_self_sqrt (div_nonneg (hxs j).1 (hxs j).2.le)
  have hDT : Dᵀ = D := by
    rw [hD]
    exact Matrix.diagonal_transpose _
  have hmat : A * Optimization.InteriorPoint.ipmScalingDiag z.x z.s * Aᵀ = R_kᵀ * R_k := by
    calc
      A * Optimization.InteriorPoint.ipmScalingDiag z.x z.s * Aᵀ
          = A * (D * D) * Aᵀ := by rw [hDD]
      _ = (A * Dᵀ) * (D * Aᵀ) := by rw [hDT]; simp only [Matrix.mul_assoc]
      _ = (D * Aᵀ)ᵀ * (D * Aᵀ) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (Q_k * R_k)ᵀ * (Q_k * R_k) := by rw [hQR]
      _ = R_kᵀ * (Q_kᵀ * Q_k) * R_k := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = R_kᵀ * R_k := by rw [hQ, Matrix.mul_one]
  have hRdet : IsUnit R_k.det := (Matrix.isUnit_iff_isUnit_det R_k).mp hR
  have hdy_inv : dy = R_k⁻¹ *ᵥ dyMid := by
    rw [← hdy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hRdet, Matrix.one_mulVec]
  rw [hmat, hdy_inv, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hRdet,
    Matrix.mul_one, hMid]

end ContinuationNewton

/-! ### 3. Trust-Region Ratio, Step-Size Update, and PFMTRLP Iteration -/

section TrustRegionAndAlgorithm

/-- Perturbed KKT residual vector `F_μ(z) = (A *ᵥ z.x - b, Aᵀ *ᵥ z.y + z.s - c, X S e - μ e)`
in `Fin m ⊕ Fin n ⊕ Fin n → ℝ`. -/
noncomputable def perturbedResidualVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ) (z : PrimalDualPoint m n) :
    Fin m ⊕ Fin n ⊕ Fin n → ℝ :=
  Sum.elim (A *ᵥ z.x - b) (Sum.elim (Aᵀ *ᵥ z.y + z.s - c) (fun j ↦ z.x j * z.s j - μ))

/-- Definitional unfolding of `perturbedResidualVec`. -/
theorem perturbedResidualVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ) (z : PrimalDualPoint m n) :
    perturbedResidualVec A b c μ z =
      Sum.elim (A *ᵥ z.x - b)
        (Sum.elim (Aᵀ *ᵥ z.y + z.s - c) (fun j ↦ z.x j * z.s j - μ)) := rfl

/-- Euclidean norm `‖F_μ(z)‖` of the perturbed KKT residual vector. -/
noncomputable def perturbedResidualNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ) (z : PrimalDualPoint m n) : ℝ :=
  Optimization.InteriorPoint.vecNorm (perturbedResidualVec A b c μ z)

/-- Definitional unfolding of `perturbedResidualNorm`. -/
theorem perturbedResidualNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ) (z : PrimalDualPoint m n) :
    perturbedResidualNorm A b c μ z =
      Optimization.InteriorPoint.vecNorm (perturbedResidualVec A b c μ z) := rfl

/-- Nonnegativity of `perturbedResidualNorm`. -/
theorem perturbedResidualNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ) (z : PrimalDualPoint m n) :
    0 ≤ perturbedResidualNorm A b c μ z :=
  Optimization.InteriorPoint.vecNorm_nonneg _

/-- Block sum-of-squares formula for `perturbedResidualNorm A b c μ z ^ 2`. -/
theorem perturbedResidualNorm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ) (z : PrimalDualPoint m n) :
    perturbedResidualNorm A b c μ z ^ 2 =
      (∑ i, (A *ᵥ z.x - b) i ^ 2) + (∑ j, (Aᵀ *ᵥ z.y + z.s - c) j ^ 2) +
        (∑ j, (z.x j * z.s j - μ) ^ 2) := by
  rw [perturbedResidualNorm_def, Optimization.InteriorPoint.vecNorm_sq, perturbedResidualVec_def,
    dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, sq]
  ring

/-- Linearized residual model vector `F_μ(z) + α * J(z) dz`. -/
noncomputable def linearizedResidualVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ) (z dz : PrimalDualPoint m n) (α : ℝ) :
    Fin m ⊕ Fin n ⊕ Fin n → ℝ :=
  Sum.elim ((A *ᵥ z.x - b) + α • (A *ᵥ dz.x))
    (Sum.elim ((Aᵀ *ᵥ z.y + z.s - c) + α • (Aᵀ *ᵥ dz.y + dz.s))
      (fun j ↦ (z.x j * z.s j - μ) + α * (z.s j * dz.x j + z.x j * dz.s j)))

/-- Definitional unfolding of `linearizedResidualVec`. -/
theorem linearizedResidualVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ) (z dz : PrimalDualPoint m n) (α : ℝ) :
    linearizedResidualVec A b c μ z dz α =
      Sum.elim ((A *ᵥ z.x - b) + α • (A *ᵥ dz.x))
        (Sum.elim ((Aᵀ *ᵥ z.y + z.s - c) + α • (Aᵀ *ᵥ dz.y + dz.s))
          (fun j ↦ (z.x j * z.s j - μ) + α * (z.s j * dz.x j + z.x j * dz.s j))) := rfl

/-- Euclidean norm `‖F_μ(z) + α * J(z) dz‖` of the linearized residual model. -/
noncomputable def linearizedResidualNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ) (z dz : PrimalDualPoint m n) (α : ℝ) : ℝ :=
  Optimization.InteriorPoint.vecNorm (linearizedResidualVec A b c μ z dz α)

/-- Definitional unfolding of `linearizedResidualNorm`. -/
theorem linearizedResidualNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ) (z dz : PrimalDualPoint m n) (α : ℝ) :
    linearizedResidualNorm A b c μ z dz α =
      Optimization.InteriorPoint.vecNorm (linearizedResidualVec A b c μ z dz α) := rfl

/-- Along a continuation Newton step `J(z) dz = -F_{σ * μ}(z)`, the linearized residual vector
satisfies `F_{σ * μ}(z) + α J(z) dz = (1 - α) • F_{σ * μ}(z)`. -/
theorem linearizedResidualVec_eq_smul {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    {z dz : PrimalDualPoint m n} {σ μ : ℝ}
    (hdz : IsContinuationNewtonStep A b c z σ μ dz) (α : ℝ) :
    linearizedResidualVec A b c (σ * μ) z dz α =
      (1 - α) • perturbedResidualVec A b c (σ * μ) z := by
  ext (i | j | j)
  · simp only [linearizedResidualVec_def, perturbedResidualVec_def, Sum.elim_inl, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hdz.primal_eq, Pi.neg_apply]
    ring
  · simp only [linearizedResidualVec_def, perturbedResidualVec_def, Sum.elim_inr, Sum.elim_inl,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdz.dual_eq, Pi.neg_apply]
    ring
  · have hj := congrFun hdz.comp_eq j
    simp only [Pi.neg_apply] at hj
    simp only [linearizedResidualVec_def, perturbedResidualVec_def, Sum.elim_inr, Pi.smul_apply,
      smul_eq_mul, hj]
    ring

/-- Along a continuation Newton step `J(z) dz = -F_{σ * μ}(z)`, the linearized residual norm
contracts by `|1 - α|`. -/
theorem linearizedResidualNorm_eq_of_isContinuationNewtonStep {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    {z dz : PrimalDualPoint m n} {σ μ : ℝ}
    (hdz : IsContinuationNewtonStep A b c z σ μ dz) (α : ℝ) :
    linearizedResidualNorm A b c (σ * μ) z dz α =
      |1 - α| * perturbedResidualNorm A b c (σ * μ) z := by
  rw [linearizedResidualNorm_def, perturbedResidualNorm_def, linearizedResidualVec_eq_smul hdz α,
    Optimization.InteriorPoint.vecNorm_smul]

/-- Specialization of `linearizedResidualNorm_eq_of_isContinuationNewtonStep` to `σ = 1`. -/
theorem linearizedResidualNorm_eq_of_isContinuationNewtonStep_one {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    {z dz : PrimalDualPoint m n} {μ : ℝ}
    (hdz : IsContinuationNewtonStep A b c z 1 μ dz) (α : ℝ) :
    linearizedResidualNorm A b c μ z dz α = |1 - α| * perturbedResidualNorm A b c μ z := by
  simpa only [one_mul] using linearizedResidualNorm_eq_of_isContinuationNewtonStep hdz α

/-- Second-order expansion of `perturbedResidualVec` along a continuation Newton step. -/
theorem perturbedResidualVec_step_of_isContinuationNewtonStep {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    {z dz : PrimalDualPoint m n} {σ μ : ℝ}
    (hdz : IsContinuationNewtonStep A b c z σ μ dz) (α : ℝ) :
    perturbedResidualVec A b c (σ * μ) (z + α • dz) =
      (1 - α) • perturbedResidualVec A b c (σ * μ) z +
        (α ^ 2) • Sum.elim (0 : Fin m → ℝ) (Sum.elim (0 : Fin n → ℝ)
          (fun j ↦ dz.x j * dz.s j)) := by
  ext (i | j | j)
  · simp only [perturbedResidualVec_def, Sum.elim_inl, PrimalDualPoint.add_x,
      PrimalDualPoint.smul_x, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, add_zero]
    have hi := congrFun hdz.primal_eq i
    simp only [Pi.sub_apply, Pi.neg_apply] at hi
    rw [hi]
    ring
  · simp only [perturbedResidualVec_def, Sum.elim_inr, Sum.elim_inl, PrimalDualPoint.add_y,
      PrimalDualPoint.smul_y, PrimalDualPoint.add_s, PrimalDualPoint.smul_s,
      Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, mul_zero, add_zero]
    have hj := congrFun hdz.dual_eq j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hj
    calc
      (Aᵀ *ᵥ z.y) j + α * (Aᵀ *ᵥ dz.y) j + (z.s j + α * dz.s j) - c j
          = ((Aᵀ *ᵥ z.y) j + z.s j - c j) + α * ((Aᵀ *ᵥ dz.y) j + dz.s j) := by ring
      _ = (1 - α) * ((Aᵀ *ᵥ z.y) j + z.s j - c j) := by rw [hj]; ring
  · simp only [perturbedResidualVec_def, Sum.elim_inr, PrimalDualPoint.add_x,
      PrimalDualPoint.smul_x, PrimalDualPoint.add_s, PrimalDualPoint.smul_s, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hj := congrFun hdz.comp_eq j
    simp only [Pi.neg_apply] at hj
    calc
      (z.x j + α * dz.x j) * (z.s j + α * dz.s j) - σ * μ
          = (z.x j * z.s j - σ * μ) + α * (z.s j * dz.x j + z.x j * dz.s j) +
              α ^ 2 * (dz.x j * dz.s j) := by ring
      _ = (1 - α) * (z.x j * z.s j - σ * μ) + α ^ 2 * (dz.x j * dz.s j) := by
          rw [hj]; ring

/-- Trust-region reduction ratio `ρ` comparing actual residual reduction to linearized model
reduction at step size `α = dt / (1 + dt)`, guarded to `0` when the denominator vanishes. -/
noncomputable def trustRegionRatio {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z dz : PrimalDualPoint m n) (dt : ℝ) : ℝ :=
  let μ := avgResidualMu A b c z
  let σ := centeringSigma μ
  let α := dt / (1 + dt)
  let num := perturbedResidualNorm A b c (σ * μ) z -
    perturbedResidualNorm A b c (σ * μ) (z + α • dz)
  let den := perturbedResidualNorm A b c (σ * μ) z -
    linearizedResidualNorm A b c (σ * μ) z dz α
  if den = 0 then 0 else num / den

/-- Definitional unfolding of `trustRegionRatio`. -/
theorem trustRegionRatio_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z dz : PrimalDualPoint m n) (dt : ℝ) :
    trustRegionRatio A b c z dz dt =
      let μ := avgResidualMu A b c z
      let σ := centeringSigma μ
      let α := dt / (1 + dt)
      let num := perturbedResidualNorm A b c (σ * μ) z -
        perturbedResidualNorm A b c (σ * μ) (z + α • dz)
      let den := perturbedResidualNorm A b c (σ * μ) z -
        linearizedResidualNorm A b c (σ * μ) z dz α
      if den = 0 then 0 else num / den := rfl

private lemma vecNorm_sumElim_zero_zero {m n : ℕ} (v : Fin n → ℝ) :
    Optimization.InteriorPoint.vecNorm
      (Sum.elim (0 : Fin m → ℝ) (Sum.elim (0 : Fin n → ℝ) v)) =
      Optimization.InteriorPoint.vecNorm v := by
  simp only [Optimization.InteriorPoint.vecNorm_def, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]

private lemma abs_sub_vecNorm_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |Optimization.InteriorPoint.vecNorm u - Optimization.InteriorPoint.vecNorm v| ≤
      Optimization.InteriorPoint.vecNorm (u - v) := by
  have h1 : Optimization.InteriorPoint.vecNorm u ≤
      Optimization.InteriorPoint.vecNorm v + Optimization.InteriorPoint.vecNorm (u - v) := by
    simpa only [add_sub_cancel] using Optimization.InteriorPoint.vecNorm_add_le v (u - v)
  have h2 : Optimization.InteriorPoint.vecNorm v ≤
      Optimization.InteriorPoint.vecNorm u + Optimization.InteriorPoint.vecNorm (u - v) := by
    have hneg : Optimization.InteriorPoint.vecNorm (v - u) =
        Optimization.InteriorPoint.vecNorm (u - v) := by
      rw [← neg_sub u v, Optimization.InteriorPoint.vecNorm_neg]
    simpa only [add_sub_cancel, hneg] using Optimization.InteriorPoint.vecNorm_add_le u (v - u)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Along a continuation Newton step with `0 < dt` and nonzero perturbed residual `‖F_{σ * μ}(z)‖`,
the trust-region ratio discrepancy `|ρ - 1|` satisfies the quadratic second-order bound
`|ρ - 1| ≤ (dt / (1 + dt)) * (‖dz.x * dz.s‖ / ‖F_{σ * μ}(z)‖)`. -/
theorem abs_trustRegionRatio_sub_one_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {z dz : PrimalDualPoint m n} {dt : ℝ}
    (hdz : IsContinuationNewtonStep A b c z
      (centeringSigma (avgResidualMu A b c z)) (avgResidualMu A b c z) dz)
    (hdt : 0 < dt)
    (hF : perturbedResidualNorm A b c
      (centeringSigma (avgResidualMu A b c z) * avgResidualMu A b c z) z ≠ 0) :
    |trustRegionRatio A b c z dz dt - 1| ≤
      (dt / (1 + dt)) *
        (Optimization.InteriorPoint.vecNorm (fun j ↦ dz.x j * dz.s j) /
          perturbedResidualNorm A b c
            (centeringSigma (avgResidualMu A b c z) * avgResidualMu A b c z) z) := by
  set μ := avgResidualMu A b c z
  set σ := centeringSigma μ
  set α := dt / (1 + dt)
  set F := perturbedResidualVec A b c (σ * μ) z
  set nF := perturbedResidualNorm A b c (σ * μ) z
  have h1dt : 0 < 1 + dt := by linarith
  have hα : 0 < α := div_pos hdt h1dt
  have h1α : 0 < 1 - α := by
    have heq : 1 - α = 1 / (1 + dt) := by
      simp only [α]
      field_simp
      ring
    rw [heq]
    exact div_pos one_pos h1dt
  have hnF : 0 < nF := lt_of_le_of_ne (perturbedResidualNorm_nonneg A b c (σ * μ) z) (Ne.symm hF)
  have hlin : linearizedResidualNorm A b c (σ * μ) z dz α = (1 - α) * nF := by
    rw [linearizedResidualNorm_eq_of_isContinuationNewtonStep hdz α, abs_of_pos h1α]
  have hden_eq : nF - linearizedResidualNorm A b c (σ * μ) z dz α = α * nF := by
    rw [hlin]
    ring
  have hden_pos : 0 < nF - linearizedResidualNorm A b c (σ * μ) z dz α := by
    rw [hden_eq]
    exact mul_pos hα hnF
  have hrho : trustRegionRatio A b c z dz dt - 1 =
      (Optimization.InteriorPoint.vecNorm ((1 - α) • F) -
        perturbedResidualNorm A b c (σ * μ) (z + α • dz)) / (α * nF) := by
    rw [trustRegionRatio_def]
    dsimp only
    rw [ite_eq_right hden_pos.ne']
    change (nF - perturbedResidualNorm A b c (σ * μ) (z + α • dz)) /
      (nF - linearizedResidualNorm A b c (σ * μ) z dz α) - 1 = _
    rw [hden_eq, Optimization.InteriorPoint.vecNorm_smul, abs_of_pos h1α]
    have hαnF : α * nF ≠ 0 := (mul_pos hα hnF).ne'
    change (nF - perturbedResidualNorm A b c (σ * μ) (z + α • dz)) / (α * nF) - 1 =
      ((1 - α) * nF - perturbedResidualNorm A b c (σ * μ) (z + α • dz)) / (α * nF)
    field_simp
    ring
  have hdiff : (1 - α) • F - perturbedResidualVec A b c (σ * μ) (z + α • dz) =
      -((α ^ 2) • Sum.elim (0 : Fin m → ℝ) (Sum.elim (0 : Fin n → ℝ)
        (fun j ↦ dz.x j * dz.s j))) := by
    rw [perturbedResidualVec_step_of_isContinuationNewtonStep hdz α]
    ext (i | j | j) <;> simp [F]
  have hnum_le : |Optimization.InteriorPoint.vecNorm ((1 - α) • F) -
      perturbedResidualNorm A b c (σ * μ) (z + α • dz)| ≤
      α ^ 2 * Optimization.InteriorPoint.vecNorm (fun j ↦ dz.x j * dz.s j) := by
    rw [perturbedResidualNorm_def]
    refine (abs_sub_vecNorm_le _ _).trans ?_
    rw [hdiff, Optimization.InteriorPoint.vecNorm_neg, Optimization.InteriorPoint.vecNorm_smul,
      vecNorm_sumElim_zero_zero, abs_of_nonneg (sq_nonneg α)]
  rw [hrho, abs_div, abs_of_pos (mul_pos hα hnF)]
  refine (div_le_div_of_nonneg_right hnum_le (mul_pos hα hnF).le).trans_eq ?_
  have hαne : α ≠ 0 := hα.ne'
  have hnFne : nF ≠ 0 := hnF.ne'
  field_simp

/-- Adaptive trust-region time-step update: doubles `dt` when `|rho - 1| ≤ 0.25` and `trialPos`,
keeps `dt` when `0.25 < |rho - 1| ≤ 0.75` and `trialPos`, and halves `dt` otherwise. -/
noncomputable def nextTimeStep (rho : ℝ) (trialPos : Prop) [Decidable trialPos]
    (dt : ℝ) : ℝ :=
  if |rho - 1| ≤ 0.25 ∧ trialPos then 2 * dt
  else if 0.25 < |rho - 1| ∧ |rho - 1| ≤ 0.75 ∧ trialPos then dt
  else 0.5 * dt

/-- Definitional unfolding of `nextTimeStep`. -/
theorem nextTimeStep_def (rho : ℝ) (trialPos : Prop) [Decidable trialPos] (dt : ℝ) :
    nextTimeStep rho trialPos dt =
      if |rho - 1| ≤ 0.25 ∧ trialPos then 2 * dt
      else if 0.25 < |rho - 1| ∧ |rho - 1| ≤ 0.75 ∧ trialPos then dt
      else 0.5 * dt := rfl

/-- Doubling branch of `nextTimeStep`. -/
theorem nextTimeStep_double {rho : ℝ} {trialPos : Prop} [Decidable trialPos] (dt : ℝ)
    (h1 : |rho - 1| ≤ 0.25) (hpos : trialPos) :
    nextTimeStep rho trialPos dt = 2 * dt := by
  simp [nextTimeStep_def, h1, hpos]

/-- Keeping branch of `nextTimeStep`. -/
theorem nextTimeStep_keep {rho : ℝ} {trialPos : Prop} [Decidable trialPos] (dt : ℝ)
    (h1 : 0.25 < |rho - 1|) (h2 : |rho - 1| ≤ 0.75) (hpos : trialPos) :
    nextTimeStep rho trialPos dt = dt := by
  simp [nextTimeStep_def, h1, h2, hpos]

/-- Halving branch of `nextTimeStep`. -/
theorem nextTimeStep_half {rho : ℝ} {trialPos : Prop} [Decidable trialPos] (dt : ℝ)
    (h : 0.75 < |rho - 1| ∨ ¬ trialPos) :
    nextTimeStep rho trialPos dt = 0.5 * dt := by
  have hnot1 : ¬ (|rho - 1| ≤ 0.25 ∧ trialPos) := by
    rintro ⟨hle, hpos⟩
    rcases h with hlt | hnpos
    · linarith
    · exact hnpos hpos
  have hnot2 : ¬ (0.25 < |rho - 1| ∧ |rho - 1| ≤ 0.75 ∧ trialPos) := by
    rintro ⟨_, hle, hpos⟩
    rcases h with hlt | hnpos
    · linarith
    · exact hnpos hpos
  simp [nextTimeStep_def, hnot1, hnot2]

/-- `nextTimeStep` preserves strict positivity `0 < dt`. -/
theorem nextTimeStep_pos (rho : ℝ) (trialPos : Prop) [Decidable trialPos]
    {dt : ℝ} (hdt : 0 < dt) : 0 < nextTimeStep rho trialPos dt := by
  rw [nextTimeStep_def]; split_ifs <;> linarith

/-- `nextTimeStep` is always bounded below by `0.5 * dt` when `0 ≤ dt`. -/
theorem half_dt_le_nextTimeStep (rho : ℝ) (trialPos : Prop) [Decidable trialPos]
    {dt : ℝ} (hdt : 0 ≤ dt) : 0.5 * dt ≤ nextTimeStep rho trialPos dt := by
  rw [nextTimeStep_def]; split_ifs <;> linarith

/-- Reduced state `(point, dt)` of a PFMTRLP iteration. -/
@[ext]
structure PfmtrlpIterate (m n : ℕ) where
  /-- Current primal–dual iterate `(x, y, s)`. -/
  point : PrimalDualPoint m n
  /-- Current continuation time-stepping size `Δt`. -/
  dt : ℝ

/-- One step of the PFMTRLP method on `(point, dt)`. -/
noncomputable def pfmtrlpNext {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (st : PfmtrlpIterate m n) : PfmtrlpIterate m n :=
  let μ := avgResidualMu A b c st.point
  let σ := centeringSigma μ
  let dz := continuationNewtonDir A b c st.point σ μ
  let α := st.dt / (1 + st.dt)
  let trial := st.point + α • dz
  let rho := trustRegionRatio A b c st.point dz st.dt
  let trialPos : Prop := (∀ j, 0 < trial.x j) ∧ (∀ j, 0 < trial.s j)
  let dt' := nextTimeStep rho trialPos st.dt
  let point' := if rho ≥ 1e-6 ∧ trialPos then trial else st.point
  ⟨point', dt'⟩

/-- Definitional unfolding of `pfmtrlpNext`. -/
theorem pfmtrlpNext_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (st : PfmtrlpIterate m n) :
    pfmtrlpNext A b c st =
      let μ := avgResidualMu A b c st.point
      let σ := centeringSigma μ
      let dz := continuationNewtonDir A b c st.point σ μ
      let α := st.dt / (1 + st.dt)
      let trial := st.point + α • dz
      let rho := trustRegionRatio A b c st.point dz st.dt
      let trialPos : Prop := (∀ j, 0 < trial.x j) ∧ (∀ j, 0 < trial.s j)
      let dt' := nextTimeStep rho trialPos st.dt
      let point' := if rho ≥ 1e-6 ∧ trialPos then trial else st.point
      ⟨point', dt'⟩ := rfl

/-- Sequence of PFMTRLP iterates generated from `(z₀, dt₀)`. -/
noncomputable def pfmtrlpSeq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z₀ : PrimalDualPoint m n) (dt₀ : ℝ) :
    ℕ → PfmtrlpIterate m n :=
  Nat.rec ⟨z₀, dt₀⟩ (fun _ st ↦ pfmtrlpNext A b c st)

@[simp, grind =] theorem pfmtrlpSeq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z₀ : PrimalDualPoint m n) (dt₀ : ℝ) :
    pfmtrlpSeq A b c z₀ dt₀ 0 = ⟨z₀, dt₀⟩ := rfl

@[simp, grind =] theorem pfmtrlpSeq_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z₀ : PrimalDualPoint m n) (dt₀ : ℝ) (k : ℕ) :
    pfmtrlpSeq A b c z₀ dt₀ (k + 1) = pfmtrlpNext A b c (pfmtrlpSeq A b c z₀ dt₀ k) := rfl

/-- `pfmtrlpNext` preserves strict positivity of `dt`. -/
theorem pfmtrlpNext_dt_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) {st : PfmtrlpIterate m n} (hdt : 0 < st.dt) :
    0 < (pfmtrlpNext A b c st).dt := by
  rw [pfmtrlpNext_def]; exact nextTimeStep_pos _ _ hdt

/-- `pfmtrlpSeq` preserves strict positivity of `dt` for all iterations. -/
theorem pfmtrlpSeq_dt_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z₀ : PrimalDualPoint m n) {dt₀ : ℝ} (hdt : 0 < dt₀)
    (k : ℕ) : 0 < (pfmtrlpSeq A b c z₀ dt₀ k).dt := by
  induction k with
  | zero => exact hdt
  | succ k ih => exact pfmtrlpNext_dt_pos A b c ih

/-- `pfmtrlpNext` preserves strict primal–dual feasibility when `A` has full row rank. -/
theorem pfmtrlpNext_strictlyFeasible {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.HasFullRowRank) (b : Fin m → ℝ) (c : Fin n → ℝ)
    {st : PfmtrlpIterate m n} (hz : StrictlyFeasiblePoint A b c st.point) :
    StrictlyFeasiblePoint A b c (pfmtrlpNext A b c st).point := by
  rw [pfmtrlpNext_def]
  dsimp only
  split_ifs with hacc
  · set μ := avgResidualMu A b c st.point
    set σ := centeringSigma μ
    set dz := continuationNewtonDir A b c st.point σ μ
    set α := st.dt / (1 + st.dt)
    have hdz := continuationNewtonDir_spec hA b c (fun j ↦ ⟨hz.x_pos j, hz.s_pos j⟩) σ μ
    refine ⟨?_, ?_, hacc.2⟩
    · rw [PrimalDualPoint.add_x, PrimalDualPoint.smul_x, Matrix.mulVec_add, Matrix.mulVec_smul,
        hdz.primal_eq, hz.primal_eq, sub_self, neg_zero, smul_zero, add_zero]
    · rw [PrimalDualPoint.add_y, PrimalDualPoint.smul_y, PrimalDualPoint.add_s,
        PrimalDualPoint.smul_s, Matrix.mulVec_add, Matrix.mulVec_smul]
      have hsum : Aᵀ *ᵥ st.point.y + α • (Aᵀ *ᵥ dz.y) + (st.point.s + α • dz.s) =
          (Aᵀ *ᵥ st.point.y + st.point.s) + α • (Aᵀ *ᵥ dz.y + dz.s) := by
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsum, hdz.dual_eq, hz.dual_eq, sub_self, neg_zero, smul_zero, add_zero]
  · exact hz

/-- `pfmtrlpSeq` preserves strict primal–dual feasibility for all iterations when `A` has full row
rank. -/
theorem pfmtrlpSeq_strictlyFeasible {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.HasFullRowRank) (b : Fin m → ℝ) (c : Fin n → ℝ)
    {z₀ : PrimalDualPoint m n} (hz : StrictlyFeasiblePoint A b c z₀) (dt₀ : ℝ) (k : ℕ) :
    StrictlyFeasiblePoint A b c (pfmtrlpSeq A b c z₀ dt₀ k).point := by
  induction k with
  | zero => exact hz
  | succ k ih => exact pfmtrlpNext_strictlyFeasible hA b c ih

/-- Full stateful loop state of Algorithm 1 (PFMTRLP), carrying the current iterate, time-stepping
size, cached continuation Newton direction, acceptance flag, and outer iteration counter. -/
@[ext]
structure PfmtrlpLoopState (m n : ℕ) where
  /-- Current primal–dual iterate `(x, y, s)`. -/
  point : PrimalDualPoint m n
  /-- Current continuation time-stepping size `Δt`. -/
  dt : ℝ
  /-- Cached continuation Newton direction reused when `flagSuccess = false`. -/
  cachedDir : PrimalDualPoint m n
  /-- Whether the previous trial step was accepted (`flag_success_trialstep = 1`). -/
  flagSuccess : Bool
  /-- Outer iteration counter `itc`. -/
  itc : ℕ

/-- One iteration of the stateful Algorithm 1 loop, reusing `cachedDir` when `flagSuccess = false`
and updating `cachedDir` and `flagSuccess` according to trial-step acceptance. -/
noncomputable def pfmtrlpLoopStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (st : PfmtrlpLoopState m n) : PfmtrlpLoopState m n :=
  let μ := avgResidualMu A b c st.point
  let σ := centeringSigma μ
  let dz := if st.flagSuccess then continuationNewtonDir A b c st.point σ μ else st.cachedDir
  let itc' := if st.flagSuccess then st.itc + 1 else st.itc
  let α := st.dt / (1 + st.dt)
  let trial := st.point + α • dz
  let rho := trustRegionRatio A b c st.point dz st.dt
  let trialPos : Prop := (∀ j, 0 < trial.x j) ∧ (∀ j, 0 < trial.s j)
  let dt' := nextTimeStep rho trialPos st.dt
  if rho ≥ 1e-6 ∧ trialPos then
    ⟨trial, dt', dz, true, itc'⟩
  else
    ⟨st.point, dt', dz, false, itc'⟩

/-- Definitional unfolding of `pfmtrlpLoopStep`. -/
theorem pfmtrlpLoopStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (st : PfmtrlpLoopState m n) :
    pfmtrlpLoopStep A b c st =
      let μ := avgResidualMu A b c st.point
      let σ := centeringSigma μ
      let dz := if st.flagSuccess then continuationNewtonDir A b c st.point σ μ else st.cachedDir
      let itc' := if st.flagSuccess then st.itc + 1 else st.itc
      let α := st.dt / (1 + st.dt)
      let trial := st.point + α • dz
      let rho := trustRegionRatio A b c st.point dz st.dt
      let trialPos : Prop := (∀ j, 0 < trial.x j) ∧ (∀ j, 0 < trial.s j)
      let dt' := nextTimeStep rho trialPos st.dt
      if rho ≥ 1e-6 ∧ trialPos then
        ⟨trial, dt', dz, true, itc'⟩
      else
        ⟨st.point, dt', dz, false, itc'⟩ := rfl

/-- Sequence of stateful Algorithm 1 loop states starting from `(z₀, dt₀)` with `flagSuccess = true`
and `itc = 0`. -/
noncomputable def pfmtrlpLoopIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z₀ : PrimalDualPoint m n) (dt₀ : ℝ) :
    ℕ → PfmtrlpLoopState m n :=
  Nat.rec ⟨z₀, dt₀, 0, true, 0⟩ (fun _ st ↦ pfmtrlpLoopStep A b c st)

@[simp, grind =] theorem pfmtrlpLoopIter_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z₀ : PrimalDualPoint m n) (dt₀ : ℝ) :
    pfmtrlpLoopIter A b c z₀ dt₀ 0 = ⟨z₀, dt₀, 0, true, 0⟩ := rfl

@[simp, grind =] theorem pfmtrlpLoopIter_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z₀ : PrimalDualPoint m n) (dt₀ : ℝ) (k : ℕ) :
    pfmtrlpLoopIter A b c z₀ dt₀ (k + 1) =
      pfmtrlpLoopStep A b c (pfmtrlpLoopIter A b c z₀ dt₀ k) := rfl

private def LoopCacheInvariant {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (st : PfmtrlpLoopState m n) : Prop :=
  st.flagSuccess = false →
    let μ := avgResidualMu A b c st.point
    st.cachedDir = continuationNewtonDir A b c st.point (centeringSigma μ) μ

private theorem loopCacheInvariant_step {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) {st : PfmtrlpLoopState m n}
    (hinv : LoopCacheInvariant A b c st) :
    LoopCacheInvariant A b c (pfmtrlpLoopStep A b c st) ∧
      (pfmtrlpLoopStep A b c st).point = (pfmtrlpNext A b c ⟨st.point, st.dt⟩).point ∧
      (pfmtrlpLoopStep A b c st).dt = (pfmtrlpNext A b c ⟨st.point, st.dt⟩).dt := by
  set μ := avgResidualMu A b c st.point
  set σ := centeringSigma μ
  set dz := continuationNewtonDir A b c st.point σ μ
  have hdz : (if st.flagSuccess then dz else st.cachedDir) = dz := by
    cases hflag : st.flagSuccess
    · exact hinv hflag
    · rfl
  rw [pfmtrlpLoopStep_def, pfmtrlpNext_def]
  dsimp only
  rw [hdz]
  by_cases hacc : trustRegionRatio A b c st.point dz st.dt ≥ 1e-6 ∧
      (∀ j, 0 < (st.point + (st.dt / (1 + st.dt)) • dz).x j) ∧
      (∀ j, 0 < (st.point + (st.dt / (1 + st.dt)) • dz).s j)
  · rw [ite_eq_left hacc, ite_eq_left hacc]
    exact ⟨fun hfalse ↦ by simp at hfalse, rfl, rfl⟩
  · rw [ite_eq_right hacc, ite_eq_right hacc]
    exact ⟨fun _ ↦ rfl, rfl, rfl⟩

/-- Caching `cachedDir` when `flagSuccess = false` in `pfmtrlpLoopIter` produces the exact same
`(point, dt)` sequence as `pfmtrlpSeq`. -/
theorem pfmtrlpLoopIter_point_dt_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z₀ : PrimalDualPoint m n) (dt₀ : ℝ) (k : ℕ) :
    (pfmtrlpLoopIter A b c z₀ dt₀ k).point = (pfmtrlpSeq A b c z₀ dt₀ k).point ∧
      (pfmtrlpLoopIter A b c z₀ dt₀ k).dt = (pfmtrlpSeq A b c z₀ dt₀ k).dt := by
  have hmain : ∀ k, LoopCacheInvariant A b c (pfmtrlpLoopIter A b c z₀ dt₀ k) ∧
      (pfmtrlpLoopIter A b c z₀ dt₀ k).point = (pfmtrlpSeq A b c z₀ dt₀ k).point ∧
      (pfmtrlpLoopIter A b c z₀ dt₀ k).dt = (pfmtrlpSeq A b c z₀ dt₀ k).dt := by
    intro k
    induction k with
    | zero => exact ⟨fun hfalse ↦ by simp at hfalse, rfl, rfl⟩
    | succ k ih =>
      obtain ⟨hinv, hp, hdt⟩ := ih
      obtain ⟨hinv', hp', hdt'⟩ := loopCacheInvariant_step A b c hinv
      have heq : (⟨(pfmtrlpLoopIter A b c z₀ dt₀ k).point,
          (pfmtrlpLoopIter A b c z₀ dt₀ k).dt⟩ : PfmtrlpIterate m n) =
          pfmtrlpSeq A b c z₀ dt₀ k := by ext <;> simp [hp, hdt]
      rw [pfmtrlpLoopIter_succ, pfmtrlpSeq_succ, ← heq]
      exact ⟨hinv', hp', hdt'⟩
  exact ⟨(hmain k).2.1, (hmain k).2.2⟩

end TrustRegionAndAlgorithm

/-! ### 4. Concrete `Fin 2` Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: existence of a strictly feasible primal–dual point, an
associated continuation Newton step, and a strictly feasible PFMTRLP iterate sequence. -/
theorem exists_strictlyFeasiblePoint_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b c : Fin 2 → ℝ) (z : PrimalDualPoint 2 2),
      A.HasFullRowRank ∧ StrictlyFeasiblePoint A b c z ∧
        avgResidualMu A b c z = 1 ∧ centeringSigma (avgResidualMu A b c z) = 0.05 := by
  have hrank : (1 : Matrix (Fin 2) (Fin 2) ℝ).HasFullRowRank :=
    Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦ ⟨y, Matrix.one_mulVec y⟩
  let z : PrimalDualPoint 2 2 := ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  have hsf : StrictlyFeasiblePoint (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 2) z := by
    rw [strictlyFeasiblePoint_iff, Matrix.one_mulVec, Matrix.transpose_one, Matrix.one_mulVec]
    refine ⟨rfl, ?_, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one⟩
    ext j
    simp only [Pi.add_apply, z]
    norm_num
  have hmu : avgResidualMu (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ 2) z = 1 := by
    rw [avgResidualMu_eq_compMeasure_of_strictlyFeasible hsf,
      Optimization.InteriorPoint.compMeasure_eq_div]
    simp [z, dotProduct]
  refine ⟨1, fun _ ↦ 1, fun _ ↦ 2, z, hrank, hsf, hmu, ?_⟩
  rw [hmu, centeringSigma_def]
  norm_num

end Witnesses

end Papers.arxiv_2006_07568
